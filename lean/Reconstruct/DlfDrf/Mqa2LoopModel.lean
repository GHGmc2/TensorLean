import Reconstruct.DlfDrf.MqaPipe

/-!
# General 2-Loop MQA Pipeline DLF Model (`Reconstruct.DlfDrf.Mqa2LoopModel`)

Pure `ProofCore`-only (zero `Check`, zero `HB`, zero `DRF`, zero SMT, zero `sorryAx`,
zero `native_decide`) general Deadlock-Freedom theorem for 640-thread warp-specialized
2-loop MQA pipelines (4 math warpgroups `0..511` + 1 TMA leader `512` + 31 TMA0 followers
`513..543` + 3 idle TMA warps `544..639`; 3-stage Q ring with peeled Q0 prefetch + 3-stage
shared KV ring across a parameterized inner loop `K : Nat → Nat`, plus 32-lane full-warp
collectives, WGMMA, and TMA copy objects).

Parameterized over ANY outer trip count `N : Nat`, ANY inner trip-count function `K : Nat → Nat`,
and ANY injective TMA copy-slot assignment `slots : Mqa2Slots N K`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

namespace PtxSem.Symbolic.Reconstruct.DlfDrf.Mqa2Loop

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend Relation
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

/-! ## 1. Prefix-Sum & 2D-to-Flat Indexing Combinatorics -/

/-- Prefix sum `∑_{j < i} K j` of inner KV loop trip counts. -/
def prefixSum (K : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => prefixSum K i + K i

theorem prefixSum_mono (K : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    prefixSum K a ≤ prefixSum K b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [prefixSum]; omega

theorem prefixSum_add_lt {K : Nat → Nat} {N i k : Nat} (hi : i < N) (hk : k < K i) :
    prefixSum K i + k < prefixSum K N := by
  have h1 : prefixSum K i + k < prefixSum K (i + 1) := by simp [prefixSum]; omega
  exact Nat.lt_of_lt_of_le h1 (prefixSum_mono K hi)

theorem prefixSum_inj {K : Nat → Nat} {i₁ k₁ i₂ k₂ : Nat}
    (hk₁ : k₁ < K i₁) (hk₂ : k₂ < K i₂)
    (heq : prefixSum K i₁ + k₁ = prefixSum K i₂ + k₂) :
    i₁ = i₂ ∧ k₁ = k₂ := by
  rcases Nat.lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have h1 : prefixSum K i₁ + k₁ < prefixSum K (i₁ + 1) := by simp [prefixSum]; omega
    have h2 : prefixSum K (i₁ + 1) ≤ prefixSum K i₂ := prefixSum_mono K hlt
    omega
  · exact ⟨rfl, by omega⟩
  · have h1 : prefixSum K i₂ + k₂ < prefixSum K (i₂ + 1) := by simp [prefixSum]; omega
    have h2 : prefixSum K (i₂ + 1) ≤ prefixSum K i₁ := prefixSum_mono K hgt
    omega

theorem prefixSum_lt_of_pair_lt {K : Nat → Nat} {i₁ k₁ i₂ k₂ : Nat}
    (hk₁ : k₁ < K i₁) (h : i₁ < i₂ ∨ (i₁ = i₂ ∧ k₁ < k₂)) :
    prefixSum K i₁ + k₁ < prefixSum K i₂ + k₂ := by
  rcases h with hlt | ⟨rfl, hkl⟩
  · have h1 : prefixSum K i₁ + k₁ < prefixSum K (i₁ + 1) := by simp [prefixSum]; omega
    have h2 : prefixSum K (i₁ + 1) ≤ prefixSum K i₂ := prefixSum_mono K hlt
    omega
  · omega

theorem pair_le_of_prefixSum_le {K : Nat → Nat} {i₁ k₁ i₂ k₂ : Nat}
    (hk₂ : k₂ < K i₂) (hle : prefixSum K i₁ + k₁ ≤ prefixSum K i₂ + k₂) :
    i₁ ≤ i₂ := by
  by_contra hgt
  have hlt : i₂ < i₁ := Nat.lt_of_not_ge hgt
  have h1 : prefixSum K i₂ + k₂ < prefixSum K (i₂ + 1) := by simp [prefixSum]; omega
  have h2 : prefixSum K (i₂ + 1) ≤ prefixSum K i₁ := prefixSum_mono K hlt
  omega

theorem pair_lt_of_prefixSum_lt {K : Nat → Nat} {i₁ k₁ i₂ k₂ : Nat}
    (hk₂ : k₂ < K i₂) (hlt : prefixSum K i₁ + k₁ < prefixSum K i₂ + k₂) :
    i₁ < i₂ ∨ (i₁ = i₂ ∧ k₁ < k₂) := by
  have hle := pair_le_of_prefixSum_le hk₂ (Nat.le_of_lt hlt)
  rcases Nat.lt_or_eq_of_le hle with h | rfl
  · exact Or.inl h
  · exact Or.inr ⟨rfl, by omega⟩

theorem exists_pair_of_lt_prefixSum {K : Nat → Nat} :
    ∀ {N g : Nat}, g < prefixSum K N →
      ∃ i < N, ∃ k < K i, prefixSum K i + k = g := by
  intro N
  induction N with
  | zero => intro g hg; simp [prefixSum] at hg
  | succ N ih =>
    intro g hg
    simp only [prefixSum] at hg
    by_cases hlt : g < prefixSum K N
    · obtain ⟨i, hi, k, hk, heq⟩ := ih hlt
      exact ⟨i, by omega, k, hk, heq⟩
    · exact ⟨N, by omega, g - prefixSum K N, by omega, by omega⟩

/-- Number of integers `x ∈ [0, M)` with `x % 3 = s` (`s < 3`). -/
@[inline] def stagePhases (M s : Nat) : Nat :=
  (M + 2 - s) / 3

theorem stagePhases_iff {M s p : Nat} (hs : s < 3) :
    p < stagePhases M s ↔ 3 * p + s < M := by
  unfold stagePhases; omega

theorem stagePhases_zero (s : Nat) (hs : s < 3) : stagePhases 0 s = 0 := by
  unfold stagePhases; omega

/-- Helper: flattening 4-unrolled blocks + remainder equals flat `List.range n`. -/
theorem flatMap_range_div4_mod4 {α : Type*} (f : Nat → List α) (n : Nat) :
    (List.range (n / 4)).flatMap (fun q =>
      f (4 * q) ++ f (4 * q + 1) ++ f (4 * q + 2) ++ f (4 * q + 3)) ++
    (if 0 < n % 4 then f (n / 4 * 4) else []) ++
    (if 1 < n % 4 then f (n / 4 * 4 + 1) else []) ++
    (if 2 < n % 4 then f (n / 4 * 4 + 2) else []) =
    (List.range n).flatMap f := by
  have hmain : ∀ q : Nat,
      (List.range q).flatMap (fun j =>
        f (4 * j) ++ f (4 * j + 1) ++ f (4 * j + 2) ++ f (4 * j + 3)) =
      (List.range (4 * q)).flatMap f := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih]
      have h4 : 4 * (q + 1) = (((4 * q) + 1) + 1 + 1) + 1 := by omega
      rw [h4]
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
  rw [hmain (n / 4)]
  have hmul : n / 4 * 4 = 4 * (n / 4) := Nat.mul_comm _ _
  rw [hmul]
  let q := n / 4
  let r := n % 4
  have hrem : n = 4 * q + r := by omega
  have hmod : r < 4 := Nat.mod_lt n (by decide)
  change (((List.range (4 * q)).flatMap f ++
    (if 0 < r then f (4 * q) else [])) ++
    (if 1 < r then f (4 * q + 1) else [])) ++
    (if 2 < r then f (4 * q + 2) else []) = (List.range n).flatMap f
  clear_value q r
  subst hrem
  interval_cases r <;> simp [List.range_succ, List.append_assoc]

/-! ## 2. Concrete Object IDs & Injective Copy-Slot Table -/

@[inline] def oBar0 : Nat := barObjId 0
@[inline] def oWarp (w : Nat) : Nat := warpObjId w 0
@[inline] def oQFull (s : Nat) : Nat := mbarObjId (152064 + 8 * s)
@[inline] def oQEmpty (s : Nat) : Nat := mbarObjId (152088 + 8 * s)
@[inline] def oKVFull (s : Nat) : Nat := mbarObjId (152112 + 8 * s)
@[inline] def oKVEmpty (s : Nat) : Nat := mbarObjId (152136 + 8 * s)
@[inline] def oWg (wg g : Nat) : Nat := wgObjId wg g
@[inline] def oCopySlot (sl : Nat) : Nat := copyObjId (2 * sl)

theorem oBar0_mod5 : oBar0 % 5 = 1 := by decide
theorem oWarp_mod5 (w : Nat) : oWarp w % 5 = 4 := by unfold oWarp warpObjId; omega
theorem oQFull_mod5 (s : Nat) : oQFull s % 5 = 0 := by unfold oQFull mbarObjId; omega
theorem oQEmpty_mod5 (s : Nat) : oQEmpty s % 5 = 0 := by unfold oQEmpty mbarObjId; omega
theorem oKVFull_mod5 (s : Nat) : oKVFull s % 5 = 0 := by unfold oKVFull mbarObjId; omega
theorem oKVEmpty_mod5 (s : Nat) : oKVEmpty s % 5 = 0 := by unfold oKVEmpty mbarObjId; omega
theorem oWg_mod5 (wg g : Nat) : oWg wg g % 5 = 3 := by unfold oWg wgObjId; omega
theorem oCopySlot_mod5 (sl : Nat) : oCopySlot sl % 5 = 2 := by unfold oCopySlot copyObjId; omega

theorem oWarp_inj {w₁ w₂ : Nat} (h : oWarp w₁ = oWarp w₂) : w₁ = w₂ := by
  unfold oWarp warpObjId at h; omega

theorem oWg_inj {w₁ g₁ w₂ g₂ : Nat} (h : oWg w₁ g₁ = oWg w₂ g₂) : w₁ = w₂ ∧ g₁ = g₂ := by
  unfold oWg wgObjId at h
  have hp : Nat.pair w₁ g₁ = Nat.pair w₂ g₂ := by omega
  have hu := congrArg Nat.unpair hp
  simpa [Nat.unpair_pair] using hu

theorem oCopySlot_inj {a b : Nat} (h : oCopySlot a = oCopySlot b) : a = b := by
  unfold oCopySlot copyObjId at h; omega

theorem oQFull_inj {s₁ s₂ : Nat} (h : oQFull s₁ = oQFull s₂) : s₁ = s₂ := by
  unfold oQFull mbarObjId at h; omega

theorem oQEmpty_inj {s₁ s₂ : Nat} (h : oQEmpty s₁ = oQEmpty s₂) : s₁ = s₂ := by
  unfold oQEmpty mbarObjId at h; omega

theorem oKVFull_inj {s₁ s₂ : Nat} (h : oKVFull s₁ = oKVFull s₂) : s₁ = s₂ := by
  unfold oKVFull mbarObjId at h; omega

theorem oKVEmpty_inj {s₁ s₂ : Nat} (h : oKVEmpty s₁ = oKVEmpty s₂) : s₁ = s₂ := by
  unfold oKVEmpty mbarObjId at h; omega

theorem mbar_disj_qf_qe {s₁ s₂ : Nat} (h1 : s₁ < 3) (h2 : s₂ < 3) : oQFull s₁ ≠ oQEmpty s₂ := by
  unfold oQFull oQEmpty mbarObjId; omega
theorem mbar_disj_qf_kf {s₁ s₂ : Nat} (h1 : s₁ < 3) (h2 : s₂ < 3) : oQFull s₁ ≠ oKVFull s₂ := by
  unfold oQFull oKVFull mbarObjId; omega
theorem mbar_disj_qf_ke {s₁ s₂ : Nat} (h1 : s₁ < 3) (h2 : s₂ < 3) : oQFull s₁ ≠ oKVEmpty s₂ := by
  unfold oQFull oKVEmpty mbarObjId; omega
theorem mbar_disj_qe_kf {s₁ s₂ : Nat} (h1 : s₁ < 3) (h2 : s₂ < 3) : oQEmpty s₁ ≠ oKVFull s₂ := by
  unfold oQEmpty oKVFull mbarObjId; omega
theorem mbar_disj_qe_ke {s₁ s₂ : Nat} (h1 : s₁ < 3) (h2 : s₂ < 3) : oQEmpty s₁ ≠ oKVEmpty s₂ := by
  unfold oQEmpty oKVEmpty mbarObjId; omega
theorem mbar_disj_kf_ke {s₁ s₂ : Nat} (h1 : s₁ < 3) (h2 : s₂ < 3) : oKVFull s₁ ≠ oKVEmpty s₂ := by
  unfold oKVFull oKVEmpty mbarObjId; omega

/-- Semantic identity tag of each TMA copy slot in the 2-loop MQA pipeline. -/
inductive Mqa2CopyTag where
  | q0A
  | q0B
  | qA (i : Nat)
  | qB (i : Nat)
  | kvA (i k : Nat)
  | kvB (i k : Nat)
  deriving DecidableEq

/-- Injective TMA copy-slot assignment parameterized over `(N, K)`. -/
structure Mqa2Slots (N : Nat) (K : Nat → Nat) where
  q0A : Nat
  q0B : Nat
  qA : Nat → Nat
  qB : Nat → Nat
  kvA : Nat → Nat → Nat
  kvB : Nat → Nat → Nat
  tagOf : Nat → Option Mqa2CopyTag
  tag_q0A : tagOf q0A = some .q0A
  tag_q0B : tagOf q0B = some .q0B
  tag_qA : ∀ i < N, tagOf (qA i) = some (.qA i)
  tag_qB : ∀ i < N, tagOf (qB i) = some (.qB i)
  tag_kvA : ∀ i < N, ∀ k < K i, tagOf (kvA i k) = some (.kvA i k)
  tag_kvB : ∀ i < N, ∀ k < K i, tagOf (kvB i k) = some (.kvB i k)

/-! ## 3. Ranked Synchronization Programs & Exact `SyncModel` / `SyncPlan` -/

/-- A ranked action `(act, phaseNum, rank)`. -/
abbrev RAct := SyncAct × ℤ × Nat

@[inline] def parNat (z : ℤ) : Nat := (z % 2).toNat

theorem parNat_cast (z : ℤ) : (parNat z : ℤ) = z % 2 := by
  unfold parNat
  have h0 : 0 ≤ z % 2 := Int.emod_nonneg z (by decide)
  exact Int.toNat_of_nonneg h0

@[inline] def mkWarpSync (w phase rk : Nat) : List RAct :=
  [(.contrib (oWarp w) 1, (phase : ℤ), rk), (.waitRound (oWarp w), (phase : ℤ), rk + 1)]

@[inline] def mkBar0 : List RAct :=
  [(.contrib oBar0 1, 0, 50), (.waitRound oBar0, 0, 51)]

/-- Base rank for outer iteration `i`. -/
@[inline] def outerRank (K : Nat → Nat) (i : Nat) : Nat :=
  1000 + 1000 * (i + prefixSum K i)

/-- Base rank for inner iteration `(i, k)` (`g = prefixSum K i + k`). -/
@[inline] def kvRank (K : Nat → Nat) (i k : Nat) : Nat :=
  outerRank K i + 200 + 1000 * k

theorem kvRank_eq (K : Nat → Nat) (i k : Nat) :
    kvRank K i k = 1200 + 1000 * i + 1000 * (prefixSum K i + k) := by
  unfold kvRank outerRank; omega

theorem outerRank_succ (K : Nat → Nat) (i : Nat) :
    outerRank K (i + 1) = outerRank K i + 1000 + 1000 * K i := by
  unfold outerRank; simp only [prefixSum]; omega

theorem outerRank_mono (K : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    outerRank K a ≤ outerRank K b := by
  unfold outerRank
  have := prefixSum_mono K h
  omega

/-- Math warpgroup (`tid < 512`, `wg = tid / 128`, `w = tid / 32`) inner iteration `(i, k)`. -/
def mathInner (K : Nat → Nat) (wg w i k : Nat) : List RAct :=
  let g := prefixSum K i + k
  let B := kvRank K i k
  let rKV : ℤ := ((g / 3 : Nat) : ℤ)
  [ (.waitParity (oKVFull (g % 3)) (parNat rKV), rKV, B + 50),
    (.contrib (oWg wg g) 1, 0, B + 60),
    (.waitParity (oWg wg g) 0, 0, B + 61),
    (.contrib (oKVEmpty (g % 3)) 1, rKV, B + 70) ] ++
  mkWarpSync w (2 + 8 * g + 0) (B + 80) ++
  mkWarpSync w (2 + 8 * g + 1) (B + 82) ++
  mkWarpSync w (2 + 8 * g + 2) (B + 84) ++
  mkWarpSync w (2 + 8 * g + 3) (B + 86) ++
  mkWarpSync w (2 + 8 * g + 4) (B + 88) ++
  mkWarpSync w (2 + 8 * g + 5) (B + 90) ++
  mkWarpSync w (2 + 8 * g + 6) (B + 92) ++
  mkWarpSync w (2 + 8 * g + 7) (B + 94)

theorem mathInner_len (K : Nat → Nat) (wg w i k : Nat) :
    (mathInner K wg w i k).length = 20 := by
  simp [mathInner, mkWarpSync]

/-- Math warpgroup outer iteration `i`. -/
def mathOuter (K : Nat → Nat) (wg w i : Nat) : List RAct :=
  let B := outerRank K i
  let rQ : ℤ := ((i / 3 : Nat) : ℤ)
  [(.waitParity (oQFull (i % 3)) (parNat rQ), rQ, B + 100)] ++
  (List.range (K i)).flatMap (mathInner K wg w i) ++
  [(.contrib (oQEmpty (i % 3)) 1, rQ, B + 200 + 1000 * K i + 10)]

theorem mathOuter_len (K : Nat → Nat) (wg w i : Nat) :
    (mathOuter K wg w i).length = 2 + 20 * K i := by
  unfold mathOuter
  have hfm : ((List.range (K i)).flatMap (mathInner K wg w i)).length = 20 * K i := by
    rw [List.length_flatMap]
    have hmap : (List.range (K i)).map (fun k => (mathInner K wg w i k).length) =
        List.replicate (K i) 20 := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2; simp [mathInner_len]
    rw [hmap, List.sum_replicate, smul_eq_mul]; omega
  simp [hfm]; omega

/-- Math thread (`tid < 512`) complete ranked program. -/
def mathProg (N : Nat) (K : Nat → Nat) (wg w : Nat) : List RAct :=
  mkWarpSync w 0 20 ++
  mkBar0 ++
  mkWarpSync w 1 60 ++
  (List.range N).flatMap (mathOuter K wg w)

/-- TMA leader (`tid = 512`) inner iteration `(i, k)`. -/
def tmaInner {N : Nat} (K : Nat → Nat) (slots : Mqa2Slots N K) (i k : Nat) : List RAct :=
  let g := prefixSum K i + k
  let B := kvRank K i k
  let rEmpty : ℤ := ((g / 3 : Nat) : ℤ) - 1
  let rFull : ℤ := ((g / 3 : Nat) : ℤ)
  [ (.waitParity (oKVEmpty (g % 3)) (parNat rEmpty), rEmpty, B + 10),
    (.contrib (oCopySlot (slots.kvA i k)) 1, 0, B + 20),
    (.contrib (oCopySlot (slots.kvB i k)) 1, 0, B + 21),
    (.contrib (oKVFull (g % 3)) 1, rFull, B + 22) ]

theorem tmaInner_len {N : Nat} (K : Nat → Nat) (slots : Mqa2Slots N K) (i k : Nat) :
    (tmaInner K slots i k).length = 4 := rfl

/-- TMA leader (`tid = 512`) outer iteration `i`. -/
def tmaOuter (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (i : Nat) : List RAct :=
  let B := outerRank K i
  let j := i + 1
  let rEmpty : ℤ := ((j / 3 : Nat) : ℤ) - 1
  let rFull : ℤ := ((j / 3 : Nat) : ℤ)
  [(.waitParity (oQEmpty (j % 3)) (parNat rEmpty), rEmpty, B + 10)] ++
  (if j < N then
    [ (.contrib (oCopySlot (slots.qA i)) 1, 0, B + 20),
      (.contrib (oCopySlot (slots.qB i)) 1, 0, B + 21),
      (.contrib (oQFull (j % 3)) 1, rFull, B + 22) ]
   else []) ++
  (List.range (K i)).flatMap (tmaInner K slots i)

/-- TMA leader (`tid = 512`) complete ranked program. -/
def tmaLeaderProg (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) : List RAct :=
  mkWarpSync 16 0 10 ++
  mkWarpSync 16 1 20 ++
  mkWarpSync 16 2 30 ++
  mkBar0 ++
  mkWarpSync 16 3 60 ++
  (if 0 < N then
    [ (.contrib (oCopySlot slots.q0A) 1, 0, 70),
      (.contrib (oCopySlot slots.q0B) 1, 0, 71),
      (.contrib (oQFull 0) 1, 0, 72) ]
   else []) ++
  mkWarpSync 16 4 80 ++
  (List.range N).flatMap (tmaOuter N K slots)

/-- TMA0 follower threads (`tid ∈ [513..543]`, `w = 16`). -/
def tma0FollowProg : List RAct :=
  mkWarpSync 16 0 10 ++
  mkWarpSync 16 1 20 ++
  mkWarpSync 16 2 30 ++
  mkBar0 ++
  mkWarpSync 16 3 60 ++
  mkWarpSync 16 4 80

/-- Idle TMA warps 1..3 (`tid ∈ [544..639]`, `w = tid / 32 ∈ {17, 18, 19}`). -/
def tmaOtherProg (w : Nat) : List RAct :=
  mkWarpSync w 0 20 ++ mkBar0

/-- Spawned TMA copy threads for inner iteration `(i, k)`. -/
def kvCopies {N : Nat} (K : Nat → Nat) (slots : Mqa2Slots N K) (i k : Nat) : List (List RAct) :=
  let g := prefixSum K i + k
  let B := kvRank K i k
  let rFull : ℤ := ((g / 3 : Nat) : ℤ)
  [ [(.waitParity (oCopySlot (slots.kvA i k)) 0, 0, B + 23),
     (.contrib (oKVFull (g % 3)) 32768, rFull, B + 25)],
    [(.waitParity (oCopySlot (slots.kvB i k)) 0, 0, B + 24),
     (.contrib (oKVFull (g % 3)) 1024, rFull, B + 26)] ]

/-- Spawned TMA copy threads for outer iteration `i`. -/
def outerCopies (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (i : Nat) : List (List RAct) :=
  let B := outerRank K i
  let j := i + 1
  let rFull : ℤ := ((j / 3 : Nat) : ℤ)
  (if j < N then
    [ [(.waitParity (oCopySlot (slots.qA i)) 0, 0, B + 23),
       (.contrib (oQFull (j % 3)) 16384, rFull, B + 25)],
      [(.waitParity (oCopySlot (slots.qB i)) 0, 0, B + 24),
       (.contrib (oQFull (j % 3)) 512, rFull, B + 26)] ]
   else []) ++
  (List.range (K i)).flatMap (kvCopies K slots i)

/-- All spawned TMA copy threads (from thread `512`). -/
def allCopies (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) : List (List RAct) :=
  (if 0 < N then
    [ [(.waitParity (oCopySlot slots.q0A) 0, 0, 73), (.contrib (oQFull 0) 16384, 0, 75)],
      [(.waitParity (oCopySlot slots.q0B) 0, 0, 74), (.contrib (oQFull 0) 512, 0, 76)] ]
   else []) ++
  (List.range N).flatMap (outerCopies N K slots)

/-- Ranked program of CTA thread `t < 640`. -/
def ctaProgR (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (t : Nat) : List RAct :=
  if t < 512 then mathProg N K (t / 128) (t / 32)
  else if t = 512 then tmaLeaderProg N K slots
  else if t < 544 then tma0FollowProg
  else tmaOtherProg (t / 32)

/-- All ranked threads: 640 CTA threads followed by all spawned TMA copy threads. -/
def allThreadsR (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) : Array (List RAct) :=
  ((List.range 640).map (ctaProgR N K slots) ++ allCopies N K slots).toArray

theorem size_allThreadsR_ge (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    640 ≤ (allThreadsR N K slots).size := by
  unfold allThreadsR; simp

theorem allThreadsR_cta {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {t : Nat} (ht : t < 640) :
    (allThreadsR N K slots)[t]'(Nat.lt_of_lt_of_le ht (size_allThreadsR_ge N K slots)) =
      ctaProgR N K slots t := by
  unfold allThreadsR
  simp [List.getElem_append_left (show t < ((List.range 640).map (ctaProgR N K slots)).length by simp; omega)]

/-- Exact `need` table of the 2-loop MQA pipeline model. -/
def mqa2Need (o _J : Nat) : Nat :=
  if o == oBar0 then 640
  else if o % 5 == 4 then 32
  else if o % 5 == 3 then 128
  else if o % 5 == 2 then 1
  else if o == oQFull 0 || o == oQFull 1 || o == oQFull 2 then 16897
  else if o == oQEmpty 0 || o == oQEmpty 1 || o == oQEmpty 2 then 512
  else if o == oKVFull 0 || o == oKVFull 1 || o == oKVFull 2 then 33793
  else if o == oKVEmpty 0 || o == oKVEmpty 1 || o == oKVEmpty 2 then 512
  else 1

theorem mqa2Need_pos (o J : Nat) : 0 < mqa2Need o J := by
  unfold mqa2Need; split_ifs <;> omega

/-- Exact `phases` table of the 2-loop MQA pipeline model. -/
def mqa2Phases (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (o : Nat) : Nat :=
  let G := prefixSum K N
  if o == oBar0 then 1
  else if o % 5 == 4 then
    let w := (o / 5) / 2 ^ 24
    if o == oWarp w then
      if w < 16 then 2 + 8 * G
      else if w == 16 then 5
      else if w < 20 then 1
      else 0
    else 0
  else if o % 5 == 3 then
    let p := Nat.unpair (o / 5)
    if o == oWg p.1 p.2 && p.1 < 4 && p.2 < G then 1 else 0
  else if o % 5 == 2 then
    let sl := (o / 5) / 2
    if o == oCopySlot sl then
      match slots.tagOf sl with
      | some .q0A => if sl == slots.q0A && decide (0 < N) then 1 else 0
      | some .q0B => if sl == slots.q0B && decide (0 < N) then 1 else 0
      | some (.qA i) => if sl == slots.qA i && decide (i + 1 < N) then 1 else 0
      | some (.qB i) => if sl == slots.qB i && decide (i + 1 < N) then 1 else 0
      | some (.kvA i k) => if sl == slots.kvA i k && decide (i < N ∧ k < K i) then 1 else 0
      | some (.kvB i k) => if sl == slots.kvB i k && decide (i < N ∧ k < K i) then 1 else 0
      | none => 0
    else 0
  else if o == oQFull 0 then stagePhases N 0
  else if o == oQFull 1 then stagePhases N 1
  else if o == oQFull 2 then stagePhases N 2
  else if o == oQEmpty 0 then stagePhases N 0
  else if o == oQEmpty 1 then stagePhases N 1
  else if o == oQEmpty 2 then stagePhases N 2
  else if o == oKVFull 0 then stagePhases G 0
  else if o == oKVFull 1 then stagePhases G 1
  else if o == oKVFull 2 then stagePhases G 2
  else if o == oKVEmpty 0 then stagePhases G 0
  else if o == oKVEmpty 1 then stagePhases G 1
  else if o == oKVEmpty 2 then stagePhases G 2
  else 0

/-- The exact 2-loop MQA `SyncModel`. -/
def mqa2Model (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    SyncModel (allThreadsR N K slots).size where
  prog t := ((allThreadsR N K slots)[t.1]'t.2).map Prod.fst
  need := mqa2Need

/-- The exact `SyncPlan` for `mqa2Model N K slots`. -/
def mqa2Plan (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    SyncPlan (allThreadsR N K slots).size where
  num e := match ((allThreadsR N K slots)[e.1.1]'e.1.2)[e.2]? with
    | some (_, n, _) => n
    | none => 0
  phases := mqa2Phases N K slots

/-- Rank of event `e` in `allThreadsR N K slots`. -/
def mqa2Rank (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K)
    (e : SyncEv (allThreadsR N K slots).size) : Nat :=
  match ((allThreadsR N K slots)[e.1.1]'e.1.2)[e.2]? with
  | some (_, _, r) => r
  | none => 0

/-! ## 4. Simplification Lemmas for `mqa2Need` and `mqa2Phases` -/

theorem mqa2Need_bar0 (J : Nat) : mqa2Need oBar0 J = 640 := rfl
theorem mqa2Need_warp (w J : Nat) : mqa2Need (oWarp w) J = 32 := by
  unfold mqa2Need; have h := oWarp_mod5 w
  have hb : oWarp w ≠ oBar0 := by have := oBar0_mod5; omega
  simp [hb, h]
theorem mqa2Need_wg (wg g J : Nat) : mqa2Need (oWg wg g) J = 128 := by
  unfold mqa2Need; have h := oWg_mod5 wg g
  have hb : oWg wg g ≠ oBar0 := by have := oBar0_mod5; omega
  simp [hb, h]
theorem mqa2Need_copy (sl J : Nat) : mqa2Need (oCopySlot sl) J = 1 := by
  unfold mqa2Need; have h := oCopySlot_mod5 sl
  have hb : oCopySlot sl ≠ oBar0 := by have := oBar0_mod5; omega
  simp [hb, h]
theorem mqa2Need_qFull {s : Nat} (hs : s < 3) (J : Nat) : mqa2Need (oQFull s) J = 16897 := by
  interval_cases s <;> rfl
theorem mqa2Need_qEmpty {s : Nat} (hs : s < 3) (J : Nat) : mqa2Need (oQEmpty s) J = 512 := by
  interval_cases s <;> rfl
theorem mqa2Need_kvFull {s : Nat} (hs : s < 3) (J : Nat) : mqa2Need (oKVFull s) J = 33793 := by
  interval_cases s <;> rfl
theorem mqa2Need_kvEmpty {s : Nat} (hs : s < 3) (J : Nat) : mqa2Need (oKVEmpty s) J = 512 := by
  interval_cases s <;> rfl

theorem mqa2Phases_bar0 (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    mqa2Phases N K slots oBar0 = 1 := rfl

theorem mqa2Phases_warp (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (w : Nat) :
    mqa2Phases N K slots (oWarp w) =
      if w < 16 then 2 + 8 * prefixSum K N else if w == 16 then 5 else if w < 20 then 1 else 0 := by
  unfold mqa2Phases
  have hm := oWarp_mod5 w
  have hb : oWarp w ≠ oBar0 := by have := oBar0_mod5; omega
  have hw : (oWarp w / 5) / 16777216 = w := by unfold oWarp warpObjId; omega
  simp [hb, hm, hw]

theorem mqa2Phases_wg (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) {wg g : Nat}
    (hw : wg < 4) (hg : g < prefixSum K N) :
    mqa2Phases N K slots (oWg wg g) = 1 := by
  unfold mqa2Phases
  have hm := oWg_mod5 wg g
  have hb : oWg wg g ≠ oBar0 := by have := oBar0_mod5; omega
  have hp : Nat.unpair (oWg wg g / 5) = (wg, g) := by
    have h1 : oWg wg g / 5 = Nat.pair wg g := by unfold oWg wgObjId; omega
    rw [h1, Nat.unpair_pair]
  simp [hb, hm, hp, hw, hg]

theorem mqa2Phases_copySlot (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (sl : Nat) :
    mqa2Phases N K slots (oCopySlot sl) =
      match slots.tagOf sl with
      | some .q0A => if sl == slots.q0A && decide (0 < N) then 1 else 0
      | some .q0B => if sl == slots.q0B && decide (0 < N) then 1 else 0
      | some (.qA i) => if sl == slots.qA i && decide (i + 1 < N) then 1 else 0
      | some (.qB i) => if sl == slots.qB i && decide (i + 1 < N) then 1 else 0
      | some (.kvA i k) => if sl == slots.kvA i k && decide (i < N ∧ k < K i) then 1 else 0
      | some (.kvB i k) => if sl == slots.kvB i k && decide (i < N ∧ k < K i) then 1 else 0
      | none => 0 := by
  unfold mqa2Phases
  have hm := oCopySlot_mod5 sl
  have hb : oCopySlot sl ≠ oBar0 := by have := oBar0_mod5; omega
  have hsl : (oCopySlot sl / 5) / 2 = sl := by unfold oCopySlot copyObjId; omega
  simp [hb, hm, hsl]

theorem mqa2Phases_qFull (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) {s : Nat} (hs : s < 3) :
    mqa2Phases N K slots (oQFull s) = stagePhases N s := by
  interval_cases s <;> (unfold mqa2Phases; simp [oQFull, oBar0, mbarObjId, barObjId])

theorem mqa2Phases_qEmpty (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) {s : Nat} (hs : s < 3) :
    mqa2Phases N K slots (oQEmpty s) = stagePhases N s := by
  interval_cases s <;> (unfold mqa2Phases; simp [oQEmpty, oQFull, oBar0, mbarObjId, barObjId])

theorem mqa2Phases_kvFull (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) {s : Nat} (hs : s < 3) :
    mqa2Phases N K slots (oKVFull s) = stagePhases (prefixSum K N) s := by
  interval_cases s <;> (unfold mqa2Phases; simp [oKVFull, oQEmpty, oQFull, oBar0, mbarObjId, barObjId])

theorem mqa2Phases_kvEmpty (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) {s : Nat} (hs : s < 3) :
    mqa2Phases N K slots (oKVEmpty s) = stagePhases (prefixSum K N) s := by
  interval_cases s <;> (unfold mqa2Phases; simp [oKVEmpty, oKVFull, oQEmpty, oQFull, oBar0, mbarObjId, barObjId])

/-! ## 5. General List Contribution Sum & Exactness Infrastructure -/

/-- Contribution sum to `(o, J)` inside a single ranked action list `xs`. -/
def listContribSum (o : Nat) (J : ℤ) : List RAct → Nat
  | [] => 0
  | (act, n, _) :: rest =>
    (match act with
     | .contrib o' amt => if o' = o ∧ n = J then amt else 0
     | _ => 0) + listContribSum o J rest

theorem listContribSum_append (o : Nat) (J : ℤ) (xs ys : List RAct) :
    listContribSum o J (xs ++ ys) = listContribSum o J xs + listContribSum o J ys := by
  induction xs with
  | nil => simp [listContribSum]
  | cons x xs ih =>
    rcases x with ⟨act, n, r⟩
    simp [listContribSum, ih, Nat.add_assoc]

theorem listContribSum_flatMap {α : Type*} (o : Nat) (J : ℤ) (l : List α) (f : α → List RAct) :
    listContribSum o J (l.flatMap f) = (l.map (fun x => listContribSum o J (f x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, listContribSum_append, ih]

theorem listContribSum_eq_zero_of_forall {o : Nat} {J : ℤ} {xs : List RAct}
    (h : ∀ x ∈ xs, ∀ o' amt, x.1 = .contrib o' amt → o' ≠ o ∨ x.2.1 ≠ J) :
    listContribSum o J xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨act, n, r⟩
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [listContribSum, hrest, Nat.add_zero]
    cases act with
    | contrib o' amt =>
      have := h (.contrib o' amt, n, r) (List.mem_cons_self ..) o' amt rfl
      simp only [ite_eq_right_iff]
      rintro ⟨rfl, rfl⟩
      rcases this with hne | hne <;> exact absurd rfl hne
    | waitParity _ _ => rfl
    | waitRound _ => rfl

/-- Total contribution sum across a list of threads. -/
def threadsContribSum (o : Nat) (J : ℤ) (ts : List (List RAct)) : Nat :=
  (ts.map (listContribSum o J)).sum

theorem threadsContribSum_append (o : Nat) (J : ℤ) (a b : List (List RAct)) :
    threadsContribSum o J (a ++ b) = threadsContribSum o J a + threadsContribSum o J b := by
  simp [threadsContribSum, List.map_append, List.sum_append]

theorem threadsContribSum_flatMap {α : Type*} (o : Nat) (J : ℤ) (l : List α)
    (f : α → List (List RAct)) :
    threadsContribSum o J (l.flatMap f) = (l.map (fun x => threadsContribSum o J (f x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, threadsContribSum_append, ih]

/-- Bridge between `SyncModel` Finset sum and `threadsContribSum`. -/
theorem finset_sum_eq_threadsContribSum (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K)
    (o : Nat) (J : Nat) :
    ∑ e ∈ (mqa2Model N K slots).events.filter
        (fun e => (mqa2Model N K slots).contribObj? e = some o ∧
          (mqa2Plan N K slots).num e = (J : ℤ)),
      (mqa2Model N K slots).amount e =
    threadsContribSum o (J : ℤ) (allThreadsR N K slots).toList := by
  have hsingle : ∀ (xs : List RAct),
      ∑ i ∈ (Finset.range xs.length).filter (fun i =>
          (match xs[i]? with
           | some (SyncAct.contrib o' _, _, _) => some o'
           | _ => none) = some o ∧
          (match xs[i]? with | some (_, n, _) => n | none => 0) = (J : ℤ)),
        (match xs[i]? with
         | some (SyncAct.contrib _ a, _, _) => a
         | _ => 0) =
      listContribSum o (J : ℤ) xs := by
    intro xs
    rw [Finset.sum_filter]
    induction xs with
    | nil => simp [listContribSum]
    | cons x xs ih =>
      rcases x with ⟨act, n, r⟩
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [ih, Nat.add_comm]
      cases act with
      | contrib o' amt => simp [listContribSum]
      | waitParity _ _ => simp [listContribSum]
      | waitRound _ => simp [listContribSum]
  let M := mqa2Model N K slots
  let P := mqa2Plan N K slots
  let arr := allThreadsR N K slots
  let emb : (t : Fin arr.size) → ℕ ↪ Fin arr.size × ℕ :=
    fun t => ⟨fun i => (t, i), fun _ _ h => congrArg Prod.snd h⟩
  have hev : M.events = Finset.univ.biUnion (fun t : Fin arr.size =>
      (Finset.range (arr[t.1]'t.2).length).map (emb t)) := by
    ext ⟨t, i⟩
    simp only [M, mqa2Model, SyncModel.events, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_map, Finset.mem_range, emb, Function.Embedding.coeFn_mk,
      List.length_map, arr]
    constructor
    · rintro ⟨t', i', hi', heq⟩; cases heq; exact ⟨t, i, hi', rfl⟩
    · rintro ⟨t', i', hi', heq⟩; cases heq; exact ⟨t, i, hi', rfl⟩
  rw [hev, Finset.filter_biUnion, Finset.sum_biUnion]
  · have hper : ∀ t : Fin arr.size,
        ∑ e ∈ ((Finset.range (arr[t.1]'t.2).length).map (emb t)).filter
            (fun e => M.contribObj? e = some o ∧ P.num e = (J : ℤ)),
          M.amount e =
        listContribSum o (J : ℤ) (arr[t.1]'t.2) := by
      intro t
      rw [Finset.filter_map, Finset.sum_map]
      have hsub := hsingle (arr[t.1]'t.2)
      rw [← hsub, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply, emb, Function.Embedding.coeFn_mk, M, P, mqa2Model, mqa2Plan,
        SyncModel.contribObj?, SyncModel.amount, SyncModel.actAt, SyncModel.act, List.getElem?_map, arr]
      cases (allThreadsR N K slots)[t.1][i]? with
      | none => simp
      | some x => rcases x with ⟨act, n, r⟩; cases act <;> simp
    have hsum_eq :
        ∑ t : Fin arr.size,
          ∑ e ∈ ((Finset.range (arr[t.1]'t.2).length).map (emb t)).filter
              (fun e => M.contribObj? e = some o ∧ P.num e = (J : ℤ)), M.amount e =
        ∑ t : Fin arr.size, listContribSum o (J : ℤ) (arr[t.1]'t.2) :=
      Finset.sum_congr rfl (fun t _ => hper t)
    rw [hsum_eq]
    unfold threadsContribSum
    rw [← List.sum_ofFn (f := fun t : Fin arr.size => listContribSum o (J : ℤ) (arr[t.1]'t.2))]
    apply congrArg List.sum
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_map, Array.length_toList]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList]; rfl
  · intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have h1 := Finset.mem_map.mp (Finset.mem_filter.mp he₁).1
    have h2 := Finset.mem_map.mp (Finset.mem_filter.mp he₂).1
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

/-- `List.sum` of `List.range n` where at most one element `k₀` contributes `v`. -/
theorem sum_range_unique {n : Nat} {f : Nat → Nat} (k₀ v : Nat)
    (hk : k₀ < n) (h0 : f k₀ = v) (hother : ∀ k < n, k ≠ k₀ → f k = 0) :
    ((List.range n).map f).sum = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hkn : k₀ = n
    · subst hkn
      have hz : ((List.range k₀).map f).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
        exact hother j (by have := List.mem_range.mp hj; omega) (by have := List.mem_range.mp hj; omega)
      rw [hz, h0, Nat.zero_add]
    · have hlt : k₀ < n := by omega
      rw [ih hlt (fun j hj hne => hother j (by omega) hne), hother n (by omega) (Ne.symm hkn),
        Nat.add_zero]

theorem sum_range_zero {n : Nat} {f : Nat → Nat} (hz : ∀ k < n, f k = 0) :
    ((List.range n).map f).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
  exact hz j (List.mem_range.mp hj)

theorem sum_range_const (n c : Nat) : ((List.range n).map (fun _ => c)).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Nat.succ_mul]

theorem sum_range_interval_const (n a b c : Nat) (hab : a ≤ b) (hbn : b ≤ n) :
    ((List.range n).map (fun t => if a ≤ t ∧ t < b then c else 0)).sum = (b - a) * c := by
  induction n generalizing b with
  | zero =>
    have : b = 0 := by omega
    have : a = 0 := by omega
    subst_vars; simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases hlt : b ≤ n
    · rw [ih b hab hlt]
      have : ¬(a ≤ n ∧ n < b) := by omega
      simp [this]
    · have hbn' : b = n + 1 := by omega
      subst hbn'
      by_cases han : a ≤ n
      · have ih' := ih n han (Nat.le_refl n)
        have hstep : ((List.range n).map (fun t => if a ≤ t ∧ t < n + 1 then c else 0)) =
            ((List.range n).map (fun t => if a ≤ t ∧ t < n then c else 0)) := by
          apply List.map_congr_left
          intro t ht
          have htn := List.mem_range.mp ht
          have : (t < n + 1) ↔ (t < n) := by omega
          simp [this]
        rw [hstep, ih']
        have hcur : a ≤ n ∧ n < n + 1 := by omega
        simp only [hcur, and_self, ↓reduceIte]
        have : n + 1 - a = (n - a) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      · have ha' : a = n + 1 := by omega
        subst ha'
        have hz : ((List.range n).map (fun t => if n + 1 ≤ t ∧ t < n + 1 then c else 0)).sum = 0 :=
          sum_range_zero (fun t ht => by simp [show ¬(n + 1 ≤ t) by omega])
        rw [hz]; simp

/-! ## 6. Exactness Proof (`mqa2_exact`) -/

theorem listContribSum_mkWarpSync (w phase rk o : Nat) (J : ℤ) :
    listContribSum o J (mkWarpSync w phase rk) =
      if oWarp w = o ∧ (phase : ℤ) = J then 1 else 0 := by
  simp [mkWarpSync, listContribSum]

theorem listContribSum_mkBar0 (o : Nat) (J : ℤ) :
    listContribSum o J mkBar0 = if oBar0 = o ∧ (0 : ℤ) = J then 1 else 0 := by
  simp [mkBar0, listContribSum]

theorem contrib_amount_pos (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K)
    {t : Fin (allThreadsR N K slots).size} {idx o amt : Nat} {n : ℤ} {rk : Nat}
    (hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? = some (.contrib o amt, n, rk)) :
    0 < amt := by
  have hmem : (SyncAct.contrib o amt, n, rk) ∈ (allThreadsR N K slots)[t.1]'t.2 :=
    List.mem_of_getElem? hx
  by_cases hcta : t.1 < 640
  · rw [allThreadsR_cta hcta] at hmem
    unfold ctaProgR at hmem
    split_ifs at hmem
    · unfold mathProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm
      · cases h; decide
      · cases h
      · cases h; decide
      · cases h
      · cases h; decide
      · cases h
      · rcases List.mem_flatMap.mp hfm with ⟨i, _, hi⟩
        unfold mathOuter at hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (h | hfm2) | h
        · cases h
        · rcases List.mem_flatMap.mp hfm2 with ⟨k, _, hk⟩
          unfold mathInner mkWarpSync at hk
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
            (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
            first | (cases h; decide) | cases h
        · cases h; decide
    · unfold tmaLeaderProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
      · cases h; decide
      · cases h
      · cases h; decide
      · cases h
      · cases h; decide
      · cases h
      · cases h; decide
      · cases h
      · cases h; decide
      · cases h
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h | h <;> (cases h; decide)
        · cases hq0
      · cases h; decide
      · cases h
      · rcases List.mem_flatMap.mp hfm with ⟨i, _, hi⟩
        unfold tmaOuter at hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (h | hq) | hfm2
        · cases h
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h | h <;> (cases h; decide)
          · cases hq
        · rcases List.mem_flatMap.mp hfm2 with ⟨k, _, hk⟩
          unfold tmaInner at hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with h | h | h | h <;> first | (cases h; decide) | cases h
    · unfold tma0FollowProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
        first | (cases h; decide) | cases h
    · unfold tmaOtherProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h | h) | (h | h) <;> first | (cases h; decide) | cases h
  · have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
      have hge : ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 := by simp; omega
      have heq : ((allThreadsR N K slots)[t.1]'t.2) =
          (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
        unfold allThreadsR
        simp [List.getElem_append_right hge]
      rw [heq]; exact List.getElem_mem _
    unfold allCopies at hcp
    rcases List.mem_append.mp hcp with hq0 | hfm
    · split_ifs at hq0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
        rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1; try decide))
      · cases hq0
    · rcases List.mem_flatMap.mp hfm with ⟨i, _, hi⟩
      unfold outerCopies at hi
      rcases List.mem_append.mp hi with hq | hkv
      · split_ifs at hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1; try decide))
        · cases hq
      · rcases List.mem_flatMap.mp hkv with ⟨k, _, hk⟩
        unfold kvCopies at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1; try decide))

theorem threadsContribSum_split (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (o J : Nat) :
    threadsContribSum o (J : ℤ) (allThreadsR N K slots).toList =
      ((List.range 640).map (fun t => listContribSum o (J : ℤ) (ctaProgR N K slots t))).sum +
      threadsContribSum o (J : ℤ) (allCopies N K slots) := by
  unfold allThreadsR threadsContribSum
  simp only [List.toList_toArray, List.map_append, List.sum_append, List.map_map]; rfl

private theorem threadsContribSum_mod0 (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (o J : Nat)
    (hm0 : o % 5 = 0) :
    threadsContribSum o (J : ℤ) (allThreadsR N K slots).toList =
      if J < mqa2Phases N K slots o then mqa2Need o J else 0 := by
        rw [threadsContribSum_split]
        -- o % 5 = 0: mbarrier objects (oQFull, oQEmpty, oKVFull, oKVEmpty, or unused)
        have hne_bar : oBar0 ≠ o := by have := oBar0_mod5; omega
        have hne_warp : ∀ w, oWarp w ≠ o := fun w => by have := oWarp_mod5 w; omega
        have hne_wg : ∀ wg g, oWg wg g ≠ o := fun wg g => by have := oWg_mod5 wg g; omega
        have hne_cp : ∀ sl, oCopySlot sl ≠ o := fun sl => by have := oCopySlot_mod5 sl; omega
        -- Math thread contribution
        have hmath : ∀ wg w,
            listContribSum o (J : ℤ) (mathProg N K wg w) =
              ((List.range N).map (fun i =>
                ((List.range (K i)).map (fun k =>
                  if oKVEmpty ((prefixSum K i + k) % 3) = o ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                  then 1 else 0)).sum +
                (if oQEmpty (i % 3) = o ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0))).sum := by
          intro wg w
          simp only [mathProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
            hne_warp, hne_bar, false_and, ↓reduceIte, Nat.zero_add, listContribSum_flatMap]
          apply congrArg List.sum; apply List.map_congr_left; intro i _
          simp only [mathOuter, listContribSum_append, listContribSum, listContribSum_flatMap,
            Nat.zero_add, Nat.add_zero]
          apply congrArg (· + _); apply congrArg List.sum; apply List.map_congr_left; intro k _
          simp only [mathInner, listContribSum_append, listContribSum_mkWarpSync, listContribSum,
            hne_warp, hne_wg, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        -- TMA leader contribution
        have htma :
            listContribSum o (J : ℤ) (tmaLeaderProg N K slots) =
              (if 0 < N then (if oQFull 0 = o ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) else 0) +
              ((List.range N).map (fun i =>
                (if i + 1 < N then (if oQFull ((i + 1) % 3) = o ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0) else 0) +
                ((List.range (K i)).map (fun k =>
                  if oKVFull ((prefixSum K i + k) % 3) = o ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                  then 1 else 0)).sum)).sum := by
          simp only [tmaLeaderProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
            hne_warp, hne_bar, false_and, ↓reduceIte, Nat.zero_add, listContribSum_flatMap]
          apply congrArg₂ (· + ·)
          · by_cases hN : 0 < N <;> simp only [hN, ↓reduceIte, listContribSum, hne_cp, false_and, Nat.zero_add, Nat.add_zero]
          · apply congrArg List.sum; apply List.map_congr_left; intro i _
            simp only [tmaOuter, listContribSum_append, listContribSum, listContribSum_flatMap,
              Nat.zero_add]
            apply congrArg₂ (· + ·)
            · by_cases hi1 : i + 1 < N <;> simp only [hi1, ↓reduceIte, listContribSum, hne_cp, false_and, Nat.zero_add, Nat.add_zero]
            · apply congrArg List.sum; apply List.map_congr_left; intro k _
              simp only [tmaInner, listContribSum, hne_cp, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        -- TMA followers & other warps contribute 0
        have hfol : listContribSum o (J : ℤ) tma0FollowProg = 0 := by
          simp [tma0FollowProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
            hne_warp, hne_bar]
        have hoth : ∀ w, listContribSum o (J : ℤ) (tmaOtherProg w) = 0 := fun w => by
          simp [tmaOtherProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
            hne_warp, hne_bar]
        -- Copies contribution
        have hcp : threadsContribSum o (J : ℤ) (allCopies N K slots) =
            (if 0 < N then (if oQFull 0 = o ∧ (0 : ℤ) = (J : ℤ) then 16896 else 0) else 0) +
            ((List.range N).map (fun i =>
              (if i + 1 < N then (if oQFull ((i + 1) % 3) = o ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then 16896 else 0) else 0) +
              ((List.range (K i)).map (fun k =>
                if oKVFull ((prefixSum K i + k) % 3) = o ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                then 33792 else 0)).sum)).sum := by
          simp only [allCopies, threadsContribSum_append, threadsContribSum_flatMap]
          apply congrArg₂ (· + ·)
          · by_cases hN : 0 < N
            · simp only [hN, ↓reduceIte, threadsContribSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                listContribSum, Nat.zero_add, Nat.add_zero]
              split_ifs <;> omega
            · simp only [hN, ↓reduceIte, threadsContribSum, List.map_nil, List.sum_nil]
          · apply congrArg List.sum; apply List.map_congr_left; intro i _
            simp only [outerCopies, threadsContribSum_append, threadsContribSum_flatMap]
            apply congrArg₂ (· + ·)
            · by_cases hlt : i + 1 < N
              · simp only [hlt, ↓reduceIte, threadsContribSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  listContribSum, Nat.zero_add, Nat.add_zero]
                split_ifs <;> omega
              · simp only [hlt, ↓reduceIte, threadsContribSum, List.map_nil, List.sum_nil]
            · apply congrArg List.sum; apply List.map_congr_left; intro k _
              simp only [kvCopies, threadsContribSum, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, listContribSum, Nat.zero_add, Nat.add_zero]
              by_cases hcond : oKVFull ((prefixSum K i + k) % 3) = o ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ) <;>
                simp only [hcond, ↓reduceIte] <;> decide
        -- Combine CTA sum: 512 * math + tma
        have hctaSum : ((List.range 640).map (fun t => listContribSum o (J : ℤ) (ctaProgR N K slots t))).sum =
            512 * listContribSum o (J : ℤ) (mathProg N K 0 0) +
            listContribSum o (J : ℤ) (tmaLeaderProg N K slots) := by
          have hfn : ∀ t ∈ List.range 640,
              listContribSum o (J : ℤ) (ctaProgR N K slots t) =
                (if 0 ≤ t ∧ t < 512 then listContribSum o (J : ℤ) (mathProg N K 0 0) else 0) +
                (if t = 512 then listContribSum o (J : ℤ) (tmaLeaderProg N K slots) else 0) := by
            intro t ht
            have h640 := List.mem_range.mp ht
            unfold ctaProgR
            by_cases h1 : t < 512
            · simp [h1, hmath, show t ≠ 512 by omega]
            · by_cases h2 : t = 512
              · subst h2; simp
              · by_cases h3 : t < 544
                · simp [h1, h2, h3, hfol]
                · simp [h1, h2, h3, hoth]
          rw [List.map_congr_left hfn]
          have hadd : ∀ (l : List Nat) (f g : Nat → Nat),
              (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
            intro l f g; induction l with | nil => rfl | cons x xs ih => simp [ih]; omega
          rw [hadd]
          apply congrArg₂ (· + ·)
          · rw [sum_range_interval_const 640 0 512 _ (by decide) (by decide)]
          · exact sum_range_unique 512 _ (by decide) (by simp) (fun k _ hne => by simp [hne])
        rw [hctaSum, hmath 0 0, htma, hcp]
        -- Helper: 2D sum over (i < N, k < K i) matching a unique g₀ = 3 * J + s
        have h2d : ∀ (s : Nat) (hs : s < 3) (v : Nat),
            ((List.range N).map (fun i =>
              ((List.range (K i)).map (fun k =>
                if (prefixSum K i + k) % 3 = s ∧ (prefixSum K i + k) / 3 = J then v else 0)).sum)).sum =
            if J < stagePhases (prefixSum K N) s then v else 0 := by
          intro s hs v
          by_cases hlt : J < stagePhases (prefixSum K N) s
          · rw [if_pos hlt]
            have hg : 3 * J + s < prefixSum K N := (stagePhases_iff hs).mp hlt
            obtain ⟨i₀, hi₀, k₀, hk₀, heq₀⟩ := exists_pair_of_lt_prefixSum hg
            apply sum_range_unique i₀ v hi₀
            · apply sum_range_unique k₀ v hk₀
              · have hm : (prefixSum K i₀ + k₀) % 3 = s := by omega
                have hd : (prefixSum K i₀ + k₀) / 3 = J := by omega
                simp [hm, hd]
              · intro k hk hne
                have : ¬((prefixSum K i₀ + k) % 3 = s ∧ (prefixSum K i₀ + k) / 3 = J) := by omega
                simp [this]
            · intro i hi hne
              apply sum_range_zero; intro k hk
              have : ¬((prefixSum K i + k) % 3 = s ∧ (prefixSum K i + k) / 3 = J) := by
                rintro ⟨hm, hd⟩
                have hsame : prefixSum K i + k = prefixSum K i₀ + k₀ := by omega
                exact hne (prefixSum_inj hk hk₀ hsame).1
              simp [this]
          · rw [if_neg hlt]
            have hge : prefixSum K N ≤ 3 * J + s := by
              have := (stagePhases_iff (M := prefixSum K N) (p := J) hs).not.mp hlt; omega
            apply sum_range_zero; intro i hi
            apply sum_range_zero; intro k hk
            have hltg := prefixSum_add_lt hi hk
            have : ¬((prefixSum K i + k) % 3 = s ∧ (prefixSum K i + k) / 3 = J) := by omega
            simp [this]
        -- Helper: Q-full sum (q0 + loop i+1 < N)
        have hqfull_sum : ∀ (s : Nat) (hs : s < 3) (v : Nat),
            (if 0 < N then (if 0 = s ∧ 0 = J then v else 0) else 0) +
            ((List.range N).map (fun i =>
              if i + 1 < N then (if (i + 1) % 3 = s ∧ (i + 1) / 3 = J then v else 0) else 0)).sum =
            if J < stagePhases N s then v else 0 := by
          intro s hs v
          by_cases hlt : J < stagePhases N s
          · rw [if_pos hlt]
            have hj : 3 * J + s < N := (stagePhases_iff hs).mp hlt
            by_cases hj0 : 3 * J + s = 0
            · have hs0 : s = 0 := by omega
              have hJ0 : J = 0 := by omega
              subst hs0 hJ0
              have hN : 0 < N := by omega
              rw [if_pos hN, if_pos ⟨rfl, rfl⟩]
              have hz : ((List.range N).map (fun i =>
                  if i + 1 < N then (if (i + 1) % 3 = 0 ∧ (i + 1) / 3 = 0 then v else 0) else 0)).sum = 0 :=
                sum_range_zero (fun i _ => by split_ifs <;> omega)
              rw [hz, Nat.add_zero]
            · have hq0 : (if 0 < N then (if 0 = s ∧ 0 = J then v else 0) else 0) = 0 := by
                split_ifs <;> omega
              rw [hq0, Nat.zero_add]
              apply sum_range_unique (3 * J + s - 1) v (by omega)
              · have h1 : 3 * J + s - 1 + 1 < N := by omega
                have h2 : (3 * J + s - 1 + 1) % 3 = s := by omega
                have h3 : (3 * J + s - 1 + 1) / 3 = J := by omega
                simp [h1, h2, h3]
              · intro i hi hne
                split_ifs <;> omega
          · rw [if_neg hlt]
            have hge : N ≤ 3 * J + s := by
              have := (stagePhases_iff (M := N) (p := J) hs).not.mp hlt; omega
            have hq0 : (if 0 < N then (if 0 = s ∧ 0 = J then v else 0) else 0) = 0 := by
              split_ifs <;> omega
            rw [hq0, Nat.zero_add]
            apply sum_range_zero; intro i hi; split_ifs <;> omega
        -- Case split on which of the 12 mbarriers `o` is (or none)
        by_cases hqf : ∃ s < 3, o = oQFull s
        · rcases hqf with ⟨s, hs, rfl⟩
          rw [mqa2Phases_qFull N K slots hs, mqa2Need_qFull hs]
          have hmath0 : ((List.range N).map (fun i =>
              ((List.range (K i)).map (fun k =>
                if oKVEmpty ((prefixSum K i + k) % 3) = oQFull s ∧
                  (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0)).sum +
              (if oQEmpty (i % 3) = oQFull s ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0))).sum = 0 := by
            apply sum_range_zero; intro i _
            have h1 : ((List.range (K i)).map (fun k =>
                if oKVEmpty ((prefixSum K i + k) % 3) = oQFull s ∧
                  (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0)).sum = 0 :=
              sum_range_zero (fun k _ => by
                have hne := (mbar_disj_qf_ke hs (Nat.mod_lt (prefixSum K i + k) (by decide))).symm; simp [hne])
            have h2 := (mbar_disj_qf_qe hs (Nat.mod_lt i (by decide))).symm
            rw [h1, Nat.zero_add]; simp [h2]
          rw [hmath0, Nat.mul_zero, Nat.zero_add]
          have hsimp_qf : ∀ (v1 v2 : Nat),
              (if 0 < N then (if oQFull 0 = oQFull s ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) +
              ((List.range N).map (fun i =>
                (if i + 1 < N then (if oQFull ((i + 1) % 3) = oQFull s ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                ((List.range (K i)).map (fun k =>
                  if oKVFull ((prefixSum K i + k) % 3) = oQFull s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                  then v2 else 0)).sum)).sum =
              if J < stagePhases N s then v1 else 0 := by
            intro v1 v2
            have hkv0 : ∀ i, ((List.range (K i)).map (fun k =>
                if oKVFull ((prefixSum K i + k) % 3) = oQFull s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                then v2 else 0)).sum = 0 := fun i =>
              sum_range_zero (fun k _ => by
                have hne := (mbar_disj_qf_kf hs (Nat.mod_lt (prefixSum K i + k) (by decide))).symm; simp [hne])
            rw [← hqfull_sum s hs v1]
            apply congrArg₂ (· + ·)
            · by_cases hN : 0 < N
              · simp only [hN, ↓reduceIte]
                have heq : (oQFull 0 = oQFull s ∧ (0 : ℤ) = (J : ℤ)) ↔ (0 = s ∧ 0 = J) :=
                  ⟨fun ⟨h1, h2⟩ => ⟨oQFull_inj h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], by omega⟩⟩
                simp only [heq]
              · simp only [hN, ↓reduceIte]
            · apply congrArg List.sum; apply List.map_congr_left; intro i _
              rw [hkv0 i, Nat.add_zero]
              by_cases hlt : i + 1 < N
              · simp only [hlt, ↓reduceIte]
                have heq : (oQFull ((i + 1) % 3) = oQFull s ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ)) ↔
                    ((i + 1) % 3 = s ∧ (i + 1) / 3 = J) :=
                  ⟨fun ⟨h1, h2⟩ => ⟨oQFull_inj h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], by omega⟩⟩
                simp only [heq]
              · simp only [hlt, ↓reduceIte]
          rw [hsimp_qf 1 1, hsimp_qf 16896 33792]; split_ifs <;> omega
        · by_cases hqe : ∃ s < 3, o = oQEmpty s
          · rcases hqe with ⟨s, hs, rfl⟩
            rw [mqa2Phases_qEmpty N K slots hs, mqa2Need_qEmpty hs]
            have ht0 : ∀ (v1 v2 : Nat),
                (if 0 < N then (if oQFull 0 = oQEmpty s ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                ((List.range N).map (fun i =>
                  (if i + 1 < N then (if oQFull ((i + 1) % 3) = oQEmpty s ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                  ((List.range (K i)).map (fun k =>
                    if oKVFull ((prefixSum K i + k) % 3) = oQEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                    then v2 else 0)).sum)).sum = 0 := by
              intro v1 v2
              have hq0 : (if 0 < N then (if oQFull 0 = oQEmpty s ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) = 0 := by
                have hne := mbar_disj_qf_qe (by decide : 0 < 3) hs; by_cases hN : 0 < N <;> simp [hN, hne]
              rw [hq0, Nat.zero_add]
              apply sum_range_zero; intro i _
              have h1 : (if i + 1 < N then (if oQFull ((i + 1) % 3) = oQEmpty s ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) = 0 := by
                have hne := mbar_disj_qf_qe (Nat.mod_lt (i + 1) (by decide)) hs; by_cases hi1 : i + 1 < N <;> simp [hi1, hne]
              have h2 : ((List.range (K i)).map (fun k =>
                  if oKVFull ((prefixSum K i + k) % 3) = oQEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                  then v2 else 0)).sum = 0 :=
                sum_range_zero (fun k _ => by
                  have hne := (mbar_disj_qe_kf hs (Nat.mod_lt (prefixSum K i + k) (by decide))).symm; simp [hne])
              omega
            rw [ht0 1 1, ht0 16896 33792]; simp only [Nat.add_zero]
            have hm : ((List.range N).map (fun i =>
                ((List.range (K i)).map (fun k =>
                  if oKVEmpty ((prefixSum K i + k) % 3) = oQEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                  then 1 else 0)).sum +
                (if oQEmpty (i % 3) = oQEmpty s ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0))).sum =
                if J < stagePhases N s then 1 else 0 := by
              have hcongr : ∀ i ∈ List.range N,
                  ((List.range (K i)).map (fun k =>
                    if oKVEmpty ((prefixSum K i + k) % 3) = oQEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                    then 1 else 0)).sum +
                  (if oQEmpty (i % 3) = oQEmpty s ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0) =
                  if i % 3 = s ∧ i / 3 = J then 1 else 0 := by
                intro i _
                have hk0 : ((List.range (K i)).map (fun k =>
                    if oKVEmpty ((prefixSum K i + k) % 3) = oQEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                    then 1 else 0)).sum = 0 :=
                  sum_range_zero (fun k _ => by
                    have hne := (mbar_disj_qe_ke hs (Nat.mod_lt (prefixSum K i + k) (by decide))).symm; simp [hne])
                rw [hk0, Nat.zero_add]
                have heq : (oQEmpty (i % 3) = oQEmpty s ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ)) ↔
                    (i % 3 = s ∧ i / 3 = J) :=
                  ⟨fun ⟨h1, h2⟩ => ⟨oQEmpty_inj h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], by omega⟩⟩
                simp only [heq]
              rw [List.map_congr_left hcongr]
              by_cases hlt : J < stagePhases N s
              · rw [if_pos hlt]
                have hi : 3 * J + s < N := (stagePhases_iff hs).mp hlt
                exact sum_range_unique (3 * J + s) 1 hi (by simp [show (3 * J + s) % 3 = s by omega, show (3 * J + s) / 3 = J by omega])
                  (fun i _ hne => by simp [show ¬(i % 3 = s ∧ i / 3 = J) by omega])
              · rw [if_neg hlt]
                have hge : N ≤ 3 * J + s := by
                  have := (stagePhases_iff (M := N) (p := J) hs).not.mp hlt; omega
                exact sum_range_zero (fun i hi => by simp [show ¬(i % 3 = s ∧ i / 3 = J) by omega])
            rw [hm]; split_ifs <;> omega
          · by_cases hkf : ∃ s < 3, o = oKVFull s
            · rcases hkf with ⟨s, hs, rfl⟩
              rw [mqa2Phases_kvFull N K slots hs, mqa2Need_kvFull hs]
              have hm0 : ((List.range N).map (fun i =>
                  ((List.range (K i)).map (fun k =>
                    if oKVEmpty ((prefixSum K i + k) % 3) = oKVFull s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                    then 1 else 0)).sum +
                  (if oQEmpty (i % 3) = oKVFull s ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0))).sum = 0 := by
                apply sum_range_zero; intro i _
                have h1 : ((List.range (K i)).map (fun k =>
                    if oKVEmpty ((prefixSum K i + k) % 3) = oKVFull s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                    then 1 else 0)).sum = 0 :=
                  sum_range_zero (fun k _ => by
                    have hne := (mbar_disj_kf_ke hs (Nat.mod_lt (prefixSum K i + k) (by decide))).symm; simp [hne])
                have h2 := mbar_disj_qe_kf (Nat.mod_lt i (by decide)) hs
                rw [h1, Nat.zero_add]; simp [h2]
              rw [hm0, Nat.mul_zero, Nat.zero_add]
              have hkv_branch : ∀ (v1 v2 : Nat),
                  (if 0 < N then (if oQFull 0 = oKVFull s ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                  ((List.range N).map (fun i =>
                    (if i + 1 < N then (if oQFull ((i + 1) % 3) = oKVFull s ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      if oKVFull ((prefixSum K i + k) % 3) = oKVFull s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                      then v2 else 0)).sum)).sum =
                  if J < stagePhases (prefixSum K N) s then v2 else 0 := by
                intro v1 v2
                have hq0 : (if 0 < N then (if oQFull 0 = oKVFull s ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) = 0 := by
                  have hne := mbar_disj_qf_kf (by decide : 0 < 3) hs; by_cases hN : 0 < N <;> simp [hN, hne]
                rw [hq0, Nat.zero_add, ← h2d s hs v2]
                apply congrArg List.sum; apply List.map_congr_left; intro i _
                have hq1 : (if i + 1 < N then (if oQFull ((i + 1) % 3) = oKVFull s ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) = 0 := by
                  have hne := mbar_disj_qf_kf (Nat.mod_lt (i + 1) (by decide)) hs; by_cases hi1 : i + 1 < N <;> simp [hi1, hne]
                rw [hq1, Nat.zero_add]
                apply congrArg List.sum; apply List.map_congr_left; intro k _
                have heq : (oKVFull ((prefixSum K i + k) % 3) = oKVFull s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)) ↔
                    ((prefixSum K i + k) % 3 = s ∧ (prefixSum K i + k) / 3 = J) :=
                  ⟨fun ⟨h1, h2⟩ => ⟨oKVFull_inj h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], by omega⟩⟩
                simp only [heq]
              rw [hkv_branch 1 1, hkv_branch 16896 33792]; split_ifs <;> omega
            · by_cases hke : ∃ s < 3, o = oKVEmpty s
              · rcases hke with ⟨s, hs, rfl⟩
                rw [mqa2Phases_kvEmpty N K slots hs, mqa2Need_kvEmpty hs]
                have ht0 : ∀ (v1 v2 : Nat),
                    (if 0 < N then (if oQFull 0 = oKVEmpty s ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                    ((List.range N).map (fun i =>
                      (if i + 1 < N then (if oQFull ((i + 1) % 3) = oKVEmpty s ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                      ((List.range (K i)).map (fun k =>
                        if oKVFull ((prefixSum K i + k) % 3) = oKVEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                        then v2 else 0)).sum)).sum = 0 := by
                  intro v1 v2
                  have hq0 : (if 0 < N then (if oQFull 0 = oKVEmpty s ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) = 0 := by
                    have hne := mbar_disj_qf_ke (by decide : 0 < 3) hs; by_cases hN : 0 < N <;> simp [hN, hne]
                  rw [hq0, Nat.zero_add]
                  apply sum_range_zero; intro i _
                  have h1 : (if i + 1 < N then (if oQFull ((i + 1) % 3) = oKVEmpty s ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) = 0 := by
                    have hne := mbar_disj_qf_ke (Nat.mod_lt (i + 1) (by decide)) hs; by_cases hi1 : i + 1 < N <;> simp [hi1, hne]
                  have h2 : ((List.range (K i)).map (fun k =>
                      if oKVFull ((prefixSum K i + k) % 3) = oKVEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                      then v2 else 0)).sum = 0 :=
                    sum_range_zero (fun k _ => by
                      have hne := mbar_disj_kf_ke (Nat.mod_lt (prefixSum K i + k) (by decide)) hs; simp [hne])
                  omega
                rw [ht0 1 1, ht0 16896 33792]; simp only [Nat.add_zero]
                have hm : ((List.range N).map (fun i =>
                    ((List.range (K i)).map (fun k =>
                      if oKVEmpty ((prefixSum K i + k) % 3) = oKVEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                      then 1 else 0)).sum +
                    (if oQEmpty (i % 3) = oKVEmpty s ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0))).sum =
                    if J < stagePhases (prefixSum K N) s then 1 else 0 := by
                  rw [← h2d s hs 1]
                  apply congrArg List.sum; apply List.map_congr_left; intro i _
                  have hqe0 : (if oQEmpty (i % 3) = oKVEmpty s ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0) = 0 := by
                    have hne := mbar_disj_qe_ke (Nat.mod_lt i (by decide)) hs; simp [hne]
                  rw [hqe0, Nat.add_zero]
                  apply congrArg List.sum; apply List.map_congr_left; intro k _
                  have heq : (oKVEmpty ((prefixSum K i + k) % 3) = oKVEmpty s ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)) ↔
                      ((prefixSum K i + k) % 3 = s ∧ (prefixSum K i + k) / 3 = J) :=
                    ⟨fun ⟨h1, h2⟩ => ⟨oKVEmpty_inj h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], by omega⟩⟩
                  simp only [heq]
                rw [hm]; split_ifs <;> omega
              · -- Unused mbarrier object: phases = 0, sum = 0
                have hno_qf : ∀ s < 3, oQFull s ≠ o := fun s hs heq => hqf ⟨s, hs, heq.symm⟩
                have hno_qe : ∀ s < 3, oQEmpty s ≠ o := fun s hs heq => hqe ⟨s, hs, heq.symm⟩
                have hno_kf : ∀ s < 3, oKVFull s ≠ o := fun s hs heq => hkf ⟨s, hs, heq.symm⟩
                have hno_ke : ∀ s < 3, oKVEmpty s ≠ o := fun s hs heq => hke ⟨s, hs, heq.symm⟩
                have hph0 : mqa2Phases N K slots o = 0 := by
                  unfold mqa2Phases
                  simp [hne_bar.symm, hm0,
                    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 2 by decide,
                    (hno_qf 0 (by decide)).symm, (hno_qf 1 (by decide)).symm, (hno_qf 2 (by decide)).symm,
                    (hno_qe 0 (by decide)).symm, (hno_qe 1 (by decide)).symm, (hno_qe 2 (by decide)).symm,
                    (hno_kf 0 (by decide)).symm, (hno_kf 1 (by decide)).symm, (hno_kf 2 (by decide)).symm,
                    (hno_ke 0 (by decide)).symm, (hno_ke 1 (by decide)).symm, (hno_ke 2 (by decide)).symm]
                rw [hph0]; simp only [Nat.not_lt_zero, ↓reduceIte]
                have hm0' : ((List.range N).map (fun i =>
                    ((List.range (K i)).map (fun k =>
                      if oKVEmpty ((prefixSum K i + k) % 3) = o ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                      then 1 else 0)).sum +
                    (if oQEmpty (i % 3) = o ∧ ((i / 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0))).sum = 0 := by
                  apply sum_range_zero; intro i _
                  have h1 : ((List.range (K i)).map (fun k =>
                      if oKVEmpty ((prefixSum K i + k) % 3) = o ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                      then 1 else 0)).sum = 0 :=
                    sum_range_zero (fun k _ => by
                      have hne := hno_ke _ (Nat.mod_lt (prefixSum K i + k) (by decide)); simp [hne])
                  have h2 := hno_qe _ (Nat.mod_lt i (by decide))
                  rw [h1, Nat.zero_add]; simp [h2]
                have ht0 : ∀ (v1 v2 : Nat),
                    (if 0 < N then (if oQFull 0 = o ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                    ((List.range N).map (fun i =>
                      (if i + 1 < N then (if oQFull ((i + 1) % 3) = o ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) +
                      ((List.range (K i)).map (fun k =>
                        if oKVFull ((prefixSum K i + k) % 3) = o ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                        then v2 else 0)).sum)).sum = 0 := by
                  intro v1 v2
                  have hq0 : (if 0 < N then (if oQFull 0 = o ∧ (0 : ℤ) = (J : ℤ) then v1 else 0) else 0) = 0 := by
                    by_cases hN : 0 < N <;> simp [hN, hno_qf 0 (by decide)]
                  rw [hq0, Nat.zero_add]
                  apply sum_range_zero; intro i _
                  have h1 : (if i + 1 < N then (if oQFull ((i + 1) % 3) = o ∧ (((i + 1) / 3 : Nat) : ℤ) = (J : ℤ) then v1 else 0) else 0) = 0 := by
                    by_cases hi1 : i + 1 < N <;> simp [hi1, hno_qf _ (Nat.mod_lt (i + 1) (by decide))]
                  have h2 : ((List.range (K i)).map (fun k =>
                      if oKVFull ((prefixSum K i + k) % 3) = o ∧ (((prefixSum K i + k) / 3 : Nat) : ℤ) = (J : ℤ)
                      then v2 else 0)).sum = 0 :=
                    sum_range_zero (fun k _ => by
                      have hne := hno_kf _ (Nat.mod_lt (prefixSum K i + k) (by decide)); simp [hne])
                  omega
                rw [hm0', ht0 1 1, ht0 16896 33792]

private theorem threadsContribSum_mod1 (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (o J : Nat)
    (hm1 : o % 5 = 1) :
    threadsContribSum o (J : ℤ) (allThreadsR N K slots).toList =
      if J < mqa2Phases N K slots o then mqa2Need o J else 0 := by
        rw [threadsContribSum_split]
        -- o % 5 = 1: oBar0 or unused
        have hne_warp : ∀ w, oWarp w ≠ o := fun w => by have := oWarp_mod5 w; omega
        have hne_wg : ∀ wg g, oWg wg g ≠ o := fun wg g => by have := oWg_mod5 wg g; omega
        have hne_cp : ∀ sl, oCopySlot sl ≠ o := fun sl => by have := oCopySlot_mod5 sl; omega
        have hne_qf : ∀ s, oQFull s ≠ o := fun s => by have := oQFull_mod5 s; omega
        have hne_qe : ∀ s, oQEmpty s ≠ o := fun s => by have := oQEmpty_mod5 s; omega
        have hne_kf : ∀ s, oKVFull s ≠ o := fun s => by have := oKVFull_mod5 s; omega
        have hne_ke : ∀ s, oKVEmpty s ≠ o := fun s => by have := oKVEmpty_mod5 s; omega
        have hcp0 : threadsContribSum o (J : ℤ) (allCopies N K slots) = 0 := by
          simp only [allCopies, threadsContribSum_append, threadsContribSum_flatMap]
          have h1 : threadsContribSum o (J : ℤ)
              (if 0 < N then
                [[(.waitParity (oCopySlot slots.q0A) 0, 0, 73), (.contrib (oQFull 0) 16384, 0, 75)],
                 [(.waitParity (oCopySlot slots.q0B) 0, 0, 74), (.contrib (oQFull 0) 512, 0, 76)]]
               else []) = 0 := by
            split_ifs <;> simp [threadsContribSum, listContribSum, hne_qf]
          have h2 : ((List.range N).map (fun i => threadsContribSum o (J : ℤ) (outerCopies N K slots i))).sum = 0 := by
            apply sum_range_zero; intro i _
            simp only [outerCopies, threadsContribSum_append, threadsContribSum_flatMap]
            have ha : threadsContribSum o (J : ℤ)
                (if i + 1 < N then
                  [[(.waitParity (oCopySlot (slots.qA i)) 0, 0, outerRank K i + 23),
                    (.contrib (oQFull ((i + 1) % 3)) 16384, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 25)],
                   [(.waitParity (oCopySlot (slots.qB i)) 0, 0, outerRank K i + 24),
                    (.contrib (oQFull ((i + 1) % 3)) 512, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 26)]]
                 else []) = 0 := by
              split_ifs <;> simp [threadsContribSum, listContribSum, hne_qf]
            have hb : ((List.range (K i)).map (fun k => threadsContribSum o (J : ℤ) (kvCopies K slots i k))).sum = 0 :=
              sum_range_zero (fun k _ => by simp [kvCopies, threadsContribSum, listContribSum, hne_kf])
            omega
          omega
        have hcta : ∀ t ∈ List.range 640,
            listContribSum o (J : ℤ) (ctaProgR N K slots t) = if oBar0 = o ∧ J = 0 then 1 else 0 := by
          intro t _
          have hJ0 : ((0 : ℤ) = (J : ℤ)) ↔ (J = 0) := by omega
          unfold ctaProgR
          by_cases h1 : t < 512
          · simp only [h1, ↓reduceIte, mathProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
              hne_warp, false_and, Nat.zero_add, listContribSum_flatMap]
            have hfm0 : ((List.range N).map (fun i => listContribSum o (J : ℤ) (mathOuter K (t / 128) (t / 32) i))).sum = 0 := by
              apply sum_range_zero; intro i _
              simp only [mathOuter, listContribSum_append, listContribSum, listContribSum_flatMap,
                hne_qe, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
              exact sum_range_zero (fun k _ => by
                simp [mathInner, listContribSum_append, listContribSum_mkWarpSync, listContribSum,
                  hne_warp, hne_wg, hne_ke])
            rw [hfm0, Nat.add_zero]; simp only [hJ0]
          · by_cases h2 : t = 512
            · subst h2
              simp only [show ¬(512 < 512) by decide, ↓reduceIte, tmaLeaderProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
                hne_warp, false_and, Nat.zero_add, listContribSum_flatMap]
              have hq0 : listContribSum o (J : ℤ) (if 0 < N then [(.contrib (oCopySlot slots.q0A) 1, 0, 70),
                  (.contrib (oCopySlot slots.q0B) 1, 0, 71), (.contrib (oQFull 0) 1, 0, 72)] else []) = 0 := by
                by_cases hN : 0 < N <;> simp [hN, listContribSum, hne_cp, hne_qf]
              have hfm0 : ((List.range N).map (fun i => listContribSum o (J : ℤ) (tmaOuter N K slots i))).sum = 0 := by
                apply sum_range_zero; intro i _
                simp only [tmaOuter, listContribSum_append, listContribSum, listContribSum_flatMap, Nat.zero_add]
                have hq1 : listContribSum o (J : ℤ) (if i + 1 < N then
                    [(.contrib (oCopySlot (slots.qA i)) 1, 0, outerRank K i + 20),
                     (.contrib (oCopySlot (slots.qB i)) 1, 0, outerRank K i + 21),
                     (.contrib (oQFull ((i + 1) % 3)) 1, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 22)]
                  else []) = 0 := by by_cases hi1 : i + 1 < N <;> simp [hi1, listContribSum, hne_cp, hne_qf]
                have hkv1 : ((List.range (K i)).map (fun k => listContribSum o (J : ℤ) (tmaInner K slots i k))).sum = 0 :=
                  sum_range_zero (fun k _ => by simp [tmaInner, listContribSum, hne_cp, hne_kf])
                omega
              rw [hq0, hfm0]; simp only [Nat.add_zero, hJ0]
            · by_cases h3 : t < 544
              · simp only [h1, h2, h3, ↓reduceIte, tma0FollowProg, listContribSum_append, listContribSum_mkWarpSync,
                  listContribSum_mkBar0, hne_warp, false_and, Nat.zero_add, Nat.add_zero, hJ0]
              · simp only [h1, h2, h3, ↓reduceIte, tmaOtherProg, listContribSum_append, listContribSum_mkWarpSync,
                  listContribSum_mkBar0, hne_warp, false_and, Nat.zero_add, Nat.add_zero, hJ0]
        rw [List.map_congr_left hcta, sum_range_const, hcp0, Nat.add_zero]
        by_cases hbar : o = oBar0
        · subst hbar; rw [mqa2Phases_bar0, mqa2Need_bar0]; by_cases hJ : J = 0 <;> simp [hJ]
        · have hph0 : mqa2Phases N K slots o = 0 := by
            unfold mqa2Phases
            simp [hbar, hm1, (hne_qf 0).symm, (hne_qf 1).symm, (hne_qf 2).symm,
              (hne_qe 0).symm, (hne_qe 1).symm, (hne_qe 2).symm,
              (hne_kf 0).symm, (hne_kf 1).symm, (hne_kf 2).symm,
              (hne_ke 0).symm, (hne_ke 1).symm, (hne_ke 2).symm]
          rw [hph0]; simp [Ne.symm hbar]
private theorem threadsContribSum_mod2 (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (o J : Nat)
    (hm2 : o % 5 = 2) :
    threadsContribSum o (J : ℤ) (allThreadsR N K slots).toList =
      if J < mqa2Phases N K slots o then mqa2Need o J else 0 := by
        rw [threadsContribSum_split]
        -- o % 5 = 2: copy objects `oCopySlot sl`
        have hne_bar : oBar0 ≠ o := by have := oBar0_mod5; omega
        have hne_warp : ∀ w, oWarp w ≠ o := fun w => by have := oWarp_mod5 w; omega
        have hne_wg : ∀ wg g, oWg wg g ≠ o := fun wg g => by have := oWg_mod5 wg g; omega
        have hne_qf : ∀ s, oQFull s ≠ o := fun s => by have := oQFull_mod5 s; omega
        have hne_qe : ∀ s, oQEmpty s ≠ o := fun s => by have := oQEmpty_mod5 s; omega
        have hne_kf : ∀ s, oKVFull s ≠ o := fun s => by have := oKVFull_mod5 s; omega
        have hne_ke : ∀ s, oKVEmpty s ≠ o := fun s => by have := oKVEmpty_mod5 s; omega
        have hcp0 : threadsContribSum o (J : ℤ) (allCopies N K slots) = 0 := by
          simp only [allCopies, threadsContribSum_append, threadsContribSum_flatMap]
          have h1 : threadsContribSum o (J : ℤ)
              (if 0 < N then
                [[(.waitParity (oCopySlot slots.q0A) 0, 0, 73), (.contrib (oQFull 0) 16384, 0, 75)],
                 [(.waitParity (oCopySlot slots.q0B) 0, 0, 74), (.contrib (oQFull 0) 512, 0, 76)]]
               else []) = 0 := by
            split_ifs <;> simp [threadsContribSum, listContribSum, hne_qf]
          have h2 : ((List.range N).map (fun i => threadsContribSum o (J : ℤ) (outerCopies N K slots i))).sum = 0 := by
            apply sum_range_zero; intro i _
            simp only [outerCopies, threadsContribSum_append, threadsContribSum_flatMap]
            have ha : threadsContribSum o (J : ℤ)
                (if i + 1 < N then
                  [[(.waitParity (oCopySlot (slots.qA i)) 0, 0, outerRank K i + 23),
                    (.contrib (oQFull ((i + 1) % 3)) 16384, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 25)],
                   [(.waitParity (oCopySlot (slots.qB i)) 0, 0, outerRank K i + 24),
                    (.contrib (oQFull ((i + 1) % 3)) 512, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 26)]]
                 else []) = 0 := by
              split_ifs <;> simp [threadsContribSum, listContribSum, hne_qf]
            have hb : ((List.range (K i)).map (fun k => threadsContribSum o (J : ℤ) (kvCopies K slots i k))).sum = 0 :=
              sum_range_zero (fun k _ => by simp [kvCopies, threadsContribSum, listContribSum, hne_kf])
            omega
          omega
        -- Only tid = 512 contributes to copy objects
        have hctaSum : ((List.range 640).map (fun t => listContribSum o (J : ℤ) (ctaProgR N K slots t))).sum =
            listContribSum o (J : ℤ) (tmaLeaderProg N K slots) := by
          apply sum_range_unique 512 _ (by decide)
          · rfl
          · intro t ht hne
            unfold ctaProgR
            by_cases h1 : t < 512
            · simp only [h1, ↓reduceIte, mathProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
                hne_warp, hne_bar, false_and, Nat.zero_add, listContribSum_flatMap]
              apply sum_range_zero; intro i _
              simp only [mathOuter, listContribSum_append, listContribSum, listContribSum_flatMap,
                hne_qe, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
              exact sum_range_zero (fun k _ => by
                simp [mathInner, listContribSum_append, listContribSum_mkWarpSync, listContribSum,
                  hne_warp, hne_wg, hne_ke])
            · by_cases h2 : t = 512
              · exact absurd h2 hne
              · by_cases h3 : t < 544
                · simp [h1, h2, h3, tma0FollowProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
                    hne_warp, hne_bar]
                · simp [h1, h2, h3, tmaOtherProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
                    hne_warp, hne_bar]
        rw [hctaSum, hcp0, Nat.add_zero]
        have htma : listContribSum o (J : ℤ) (tmaLeaderProg N K slots) =
            (if 0 < N then
              (if oCopySlot slots.q0A = o ∧ J = 0 then 1 else 0) +
              (if oCopySlot slots.q0B = o ∧ J = 0 then 1 else 0)
             else 0) +
            ((List.range N).map (fun i =>
              (if i + 1 < N then
                (if oCopySlot (slots.qA i) = o ∧ J = 0 then 1 else 0) +
                (if oCopySlot (slots.qB i) = o ∧ J = 0 then 1 else 0)
               else 0) +
              ((List.range (K i)).map (fun k =>
                (if oCopySlot (slots.kvA i k) = o ∧ J = 0 then 1 else 0) +
                (if oCopySlot (slots.kvB i k) = o ∧ J = 0 then 1 else 0))).sum)).sum := by
          have hJ0 : ((0 : ℤ) = (J : ℤ)) ↔ (J = 0) := by omega
          simp only [tmaLeaderProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
            hne_warp, hne_bar, false_and, ↓reduceIte, Nat.zero_add, listContribSum_flatMap]
          apply congrArg₂ (· + ·)
          · by_cases hN : 0 < N <;> simp only [hN, ↓reduceIte, listContribSum, hne_qf, false_and, Nat.add_zero, hJ0]
          · apply congrArg List.sum; apply List.map_congr_left; intro i _
            simp only [tmaOuter, listContribSum_append, listContribSum, listContribSum_flatMap, Nat.zero_add]
            apply congrArg₂ (· + ·)
            · by_cases hi1 : i + 1 < N <;> simp only [hi1, ↓reduceIte, listContribSum, hne_qf, false_and, Nat.add_zero, hJ0]
            · apply congrArg List.sum; apply List.map_congr_left; intro k _
              simp only [tmaInner, listContribSum, hne_kf, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero, hJ0]
        rw [htma]
        by_cases hsl : o = oCopySlot ((o / 5) / 2)
        · let sl := (o / 5) / 2
          have ho_eq : o = oCopySlot sl := hsl
          rw [ho_eq, mqa2Need_copy, mqa2Phases_copySlot]
          have hinj : ∀ x, (oCopySlot x = oCopySlot sl) ↔ (x = sl) :=
            fun x => ⟨oCopySlot_inj, fun h => by rw [h]⟩
          simp only [hinj]
          have hq0_zero : slots.q0A ≠ sl → slots.q0B ≠ sl →
              (if 0 < N then (if slots.q0A = sl ∧ J = 0 then 1 else 0) + (if slots.q0B = sl ∧ J = 0 then 1 else 0) else 0) = 0 :=
            fun hA hB => by by_cases hN : 0 < N <;> simp [hN, hA, hB]
          have hq_zero : ∀ i, slots.qA i ≠ sl → slots.qB i ≠ sl →
              (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) = 0 :=
            fun i hA hB => by by_cases hi1 : i + 1 < N <;> simp [hi1, hA, hB]
          have hkv_zero : ∀ i, (∀ k < K i, slots.kvA i k ≠ sl) → (∀ k < K i, slots.kvB i k ≠ sl) →
              ((List.range (K i)).map (fun k =>
                (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum = 0 :=
            fun i hA hB => sum_range_zero (fun k hk => by simp [hA k hk, hB k hk])
          cases htag : slots.tagOf sl with
          | none =>
            simp only [Nat.not_lt_zero, ↓reduceIte]
            have hneq_q0A : slots.q0A ≠ sl := fun h => by have h0 := slots.tag_q0A; rw [h, htag] at h0; cases h0
            have hneq_q0B : slots.q0B ≠ sl := fun h => by have h0 := slots.tag_q0B; rw [h, htag] at h0; cases h0
            rw [hq0_zero hneq_q0A hneq_q0B, Nat.zero_add]
            apply sum_range_zero; intro i hi
            have hA : slots.qA i ≠ sl := fun h => by have := slots.tag_qA i hi; rw [h, htag] at this; cases this
            have hB : slots.qB i ≠ sl := fun h => by have := slots.tag_qB i hi; rw [h, htag] at this; cases this
            rw [hq_zero i hA hB, hkv_zero i
              (fun k hk h => by have := slots.tag_kvA i hi k hk; rw [h, htag] at this; cases this)
              (fun k hk h => by have := slots.tag_kvB i hi k hk; rw [h, htag] at this; cases this)]
          | some tg =>
            have hdiff : ∀ x tg', slots.tagOf x = some tg' → tg' ≠ tg → x ≠ sl := by
              intro x tg' htx hne hxeq; rw [hxeq, htag] at htx; exact hne (Option.some.inj htx).symm
            cases tg with
            | q0A =>
              have hq0B := hdiff slots.q0B .q0B slots.tag_q0B (by intro h; cases h)
              have hfm0 : ((List.range N).map (fun i =>
                  (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                  ((List.range (K i)).map (fun k =>
                    (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum = 0 := by
                apply sum_range_zero; intro i hi
                rw [hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h))
                      (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h)),
                    hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h))
                      (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h))]
              rw [hfm0, Nat.add_zero]
              by_cases hEq : sl = slots.q0A
              · rw [hEq]; by_cases hN : 0 < N <;> by_cases hJ : J = 0 <;> simp [hEq ▸ hq0B, hN, hJ]
              · have hEq' : ¬(slots.q0A = sl) := Ne.symm hEq
                by_cases hN : 0 < N <;> by_cases hJ : J = 0 <;> simp [hEq, hEq', hq0B, hN, hJ]
            | q0B =>
              have hq0A := hdiff slots.q0A .q0A slots.tag_q0A (by intro h; cases h)
              have hfm0 : ((List.range N).map (fun i =>
                  (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                  ((List.range (K i)).map (fun k =>
                    (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum = 0 := by
                apply sum_range_zero; intro i hi
                rw [hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h))
                      (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h)),
                    hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h))
                      (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h))]
              rw [hfm0, Nat.add_zero]
              by_cases hEq : sl = slots.q0B
              · rw [hEq]; by_cases hN : 0 < N <;> by_cases hJ : J = 0 <;> simp [hEq ▸ hq0A, hN, hJ]
              · have hEq' : ¬(slots.q0B = sl) := Ne.symm hEq
                by_cases hN : 0 < N <;> by_cases hJ : J = 0 <;> simp [hEq, hEq', hq0A, hN, hJ]
            | qA i₀ =>
              rw [hq0_zero (hdiff _ _ slots.tag_q0A (by intro h; cases h)) (hdiff _ _ slots.tag_q0B (by intro h; cases h)), Nat.zero_add]
              by_cases hi₀ : i₀ + 1 < N
              · have hsum : ((List.range N).map (fun i =>
                    (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum =
                    if slots.qA i₀ = sl ∧ J = 0 then 1 else 0 :=
                  sum_range_unique i₀ _ (by omega)
                    (by
                      have hB := hdiff _ _ (slots.tag_qB i₀ (by omega)) (by intro h; cases h)
                      rw [hkv_zero i₀ (fun k hk => hdiff _ _ (slots.tag_kvA i₀ (by omega) k hk) (by intro h; cases h))
                        (fun k hk => hdiff _ _ (slots.tag_kvB i₀ (by omega) k hk) (by intro h; cases h)),
                        Nat.add_zero, if_pos hi₀]; simp [hB])
                    (fun i hi hne => by
                      rw [hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h; exact hne rfl))
                            (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h)),
                          hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h))
                            (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h))])
                rw [hsum]
                by_cases hEq : sl = slots.qA i₀
                · rw [hEq]; by_cases hJ : J = 0 <;> simp [hi₀, hJ]
                · have hEq' : ¬(slots.qA i₀ = sl) := Ne.symm hEq
                  by_cases hJ : J = 0 <;> simp [hEq, hEq', hi₀, hJ]
              · have hsum : ((List.range N).map (fun i =>
                    (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum = 0 := by
                  apply sum_range_zero; intro i hi
                  rw [hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h))
                        (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h)), Nat.add_zero]
                  by_cases hi1 : i + 1 < N
                  · exact hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h; omega))
                      (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h))
                  · simp [hi1]
                rw [hsum]; simp [hi₀]
            | qB i₀ =>
              rw [hq0_zero (hdiff _ _ slots.tag_q0A (by intro h; cases h)) (hdiff _ _ slots.tag_q0B (by intro h; cases h)), Nat.zero_add]
              by_cases hi₀ : i₀ + 1 < N
              · have hsum : ((List.range N).map (fun i =>
                    (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum =
                    if slots.qB i₀ = sl ∧ J = 0 then 1 else 0 :=
                  sum_range_unique i₀ _ (by omega)
                    (by
                      have hA := hdiff _ _ (slots.tag_qA i₀ (by omega)) (by intro h; cases h)
                      rw [hkv_zero i₀ (fun k hk => hdiff _ _ (slots.tag_kvA i₀ (by omega) k hk) (by intro h; cases h))
                        (fun k hk => hdiff _ _ (slots.tag_kvB i₀ (by omega) k hk) (by intro h; cases h)),
                        Nat.add_zero, if_pos hi₀]; simp [hA])
                    (fun i hi hne => by
                      rw [hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h))
                            (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h; exact hne rfl)),
                          hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h))
                            (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h))])
                rw [hsum]
                by_cases hEq : sl = slots.qB i₀
                · rw [hEq]; by_cases hJ : J = 0 <;> simp [hi₀, hJ]
                · have hEq' : ¬(slots.qB i₀ = sl) := Ne.symm hEq
                  by_cases hJ : J = 0 <;> simp [hEq, hEq', hi₀, hJ]
              · have hsum : ((List.range N).map (fun i =>
                    (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum = 0 := by
                  apply sum_range_zero; intro i hi
                  rw [hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h))
                        (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h)), Nat.add_zero]
                  by_cases hi1 : i + 1 < N
                  · exact hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h))
                      (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h; omega))
                  · simp [hi1]
                rw [hsum]; simp [hi₀]
            | kvA i₀ k₀ =>
              rw [hq0_zero (hdiff _ _ slots.tag_q0A (by intro h; cases h)) (hdiff _ _ slots.tag_q0B (by intro h; cases h)), Nat.zero_add]
              by_cases hok : i₀ < N ∧ k₀ < K i₀
              · have hsum : ((List.range N).map (fun i =>
                    (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum =
                    if slots.kvA i₀ k₀ = sl ∧ J = 0 then 1 else 0 :=
                  sum_range_unique i₀ _ hok.1
                    (by
                      rw [hq_zero i₀ (hdiff _ _ (slots.tag_qA i₀ hok.1) (by intro h; cases h))
                            (hdiff _ _ (slots.tag_qB i₀ hok.1) (by intro h; cases h)), Nat.zero_add]
                      exact sum_range_unique k₀ _ hok.2
                        (by have hB := hdiff _ _ (slots.tag_kvB i₀ hok.1 k₀ hok.2) (by intro h; cases h); simp [hB])
                        (fun k hk hne => by
                          have hA := hdiff _ _ (slots.tag_kvA i₀ hok.1 k hk) (by intro h; cases h; exact hne rfl)
                          have hB := hdiff _ _ (slots.tag_kvB i₀ hok.1 k hk) (by intro h; cases h)
                          simp [hA, hB]))
                    (fun i hi hne => by
                      rw [hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h))
                            (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h)),
                          hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h; exact hne rfl))
                            (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h))])
                rw [hsum]
                by_cases hEq : sl = slots.kvA i₀ k₀
                · rw [hEq]; by_cases hJ : J = 0 <;> simp [hok, hJ]
                · have hEq' : ¬(slots.kvA i₀ k₀ = sl) := Ne.symm hEq
                  by_cases hJ : J = 0 <;> simp [hEq, hEq', hok, hJ]
              · have hsum : ((List.range N).map (fun i =>
                    (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum = 0 := by
                  apply sum_range_zero; intro i hi
                  rw [hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h))
                        (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h)),
                      hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h; exact hok ⟨hi, hk⟩))
                        (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h))]
                rw [hsum]; simp [hok]
            | kvB i₀ k₀ =>
              rw [hq0_zero (hdiff _ _ slots.tag_q0A (by intro h; cases h)) (hdiff _ _ slots.tag_q0B (by intro h; cases h)), Nat.zero_add]
              by_cases hok : i₀ < N ∧ k₀ < K i₀
              · have hsum : ((List.range N).map (fun i =>
                    (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum =
                    if slots.kvB i₀ k₀ = sl ∧ J = 0 then 1 else 0 :=
                  sum_range_unique i₀ _ hok.1
                    (by
                      rw [hq_zero i₀ (hdiff _ _ (slots.tag_qA i₀ hok.1) (by intro h; cases h))
                            (hdiff _ _ (slots.tag_qB i₀ hok.1) (by intro h; cases h)), Nat.zero_add]
                      exact sum_range_unique k₀ _ hok.2
                        (by have hA := hdiff _ _ (slots.tag_kvA i₀ hok.1 k₀ hok.2) (by intro h; cases h); simp [hA])
                        (fun k hk hne => by
                          have hA := hdiff _ _ (slots.tag_kvA i₀ hok.1 k hk) (by intro h; cases h)
                          have hB := hdiff _ _ (slots.tag_kvB i₀ hok.1 k hk) (by intro h; cases h; exact hne rfl)
                          simp [hA, hB]))
                    (fun i hi hne => by
                      rw [hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h))
                            (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h)),
                          hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h))
                            (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h; exact hne rfl))])
                rw [hsum]
                by_cases hEq : sl = slots.kvB i₀ k₀
                · rw [hEq]; by_cases hJ : J = 0 <;> simp [hok, hJ]
                · have hEq' : ¬(slots.kvB i₀ k₀ = sl) := Ne.symm hEq
                  by_cases hJ : J = 0 <;> simp [hEq, hEq', hok, hJ]
              · have hsum : ((List.range N).map (fun i =>
                    (if i + 1 < N then (if slots.qA i = sl ∧ J = 0 then 1 else 0) + (if slots.qB i = sl ∧ J = 0 then 1 else 0) else 0) +
                    ((List.range (K i)).map (fun k =>
                      (if slots.kvA i k = sl ∧ J = 0 then 1 else 0) + (if slots.kvB i k = sl ∧ J = 0 then 1 else 0))).sum)).sum = 0 := by
                  apply sum_range_zero; intro i hi
                  rw [hq_zero i (hdiff _ _ (slots.tag_qA i hi) (by intro h; cases h))
                        (hdiff _ _ (slots.tag_qB i hi) (by intro h; cases h)),
                      hkv_zero i (fun k hk => hdiff _ _ (slots.tag_kvA i hi k hk) (by intro h; cases h))
                        (fun k hk => hdiff _ _ (slots.tag_kvB i hi k hk) (by intro h; cases h; exact hok ⟨hi, hk⟩))]
                rw [hsum]; simp [hok]
        · have hph0 : mqa2Phases N K slots o = 0 := by
            unfold mqa2Phases
            simp [hne_bar.symm, hm2, hsl, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 3 by decide]
          rw [hph0]; simp only [Nat.not_lt_zero, ↓reduceIte]
          have hno : ∀ x, oCopySlot x ≠ o := fun x h =>
            hsl (by rw [← h]; apply congrArg oCopySlot; unfold oCopySlot copyObjId; omega)
          have h1 : (if 0 < N then (if oCopySlot slots.q0A = o ∧ J = 0 then 1 else 0) + (if oCopySlot slots.q0B = o ∧ J = 0 then 1 else 0) else 0) = 0 := by
            by_cases hN : 0 < N <;> simp [hN, hno]
          rw [h1, Nat.zero_add]
          apply sum_range_zero; intro i _
          have hq : (if i + 1 < N then (if oCopySlot (slots.qA i) = o ∧ J = 0 then 1 else 0) + (if oCopySlot (slots.qB i) = o ∧ J = 0 then 1 else 0) else 0) = 0 := by
            by_cases hi1 : i + 1 < N <;> simp [hi1, hno]
          have hkv : ((List.range (K i)).map (fun k =>
              (if oCopySlot (slots.kvA i k) = o ∧ J = 0 then 1 else 0) +
              (if oCopySlot (slots.kvB i k) = o ∧ J = 0 then 1 else 0))).sum = 0 :=
            sum_range_zero (fun k _ => by simp [hno])
          omega
private theorem threadsContribSum_mod3 (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (o J : Nat)
    (hm3 : o % 5 = 3) :
    threadsContribSum o (J : ℤ) (allThreadsR N K slots).toList =
      if J < mqa2Phases N K slots o then mqa2Need o J else 0 := by
        rw [threadsContribSum_split]
        -- o % 5 = 3: WGMMA objects `oWg wg g`
        have hne_bar : oBar0 ≠ o := by have := oBar0_mod5; omega
        have hne_warp : ∀ w, oWarp w ≠ o := fun w => by have := oWarp_mod5 w; omega
        have hne_cp : ∀ sl, oCopySlot sl ≠ o := fun sl => by have := oCopySlot_mod5 sl; omega
        have hne_qf : ∀ s, oQFull s ≠ o := fun s => by have := oQFull_mod5 s; omega
        have hne_qe : ∀ s, oQEmpty s ≠ o := fun s => by have := oQEmpty_mod5 s; omega
        have hne_kf : ∀ s, oKVFull s ≠ o := fun s => by have := oKVFull_mod5 s; omega
        have hne_ke : ∀ s, oKVEmpty s ≠ o := fun s => by have := oKVEmpty_mod5 s; omega
        have hcp0 : threadsContribSum o (J : ℤ) (allCopies N K slots) = 0 := by
          simp only [allCopies, threadsContribSum_append, threadsContribSum_flatMap]
          have h1 : threadsContribSum o (J : ℤ)
              (if 0 < N then
                [[(.waitParity (oCopySlot slots.q0A) 0, 0, 73), (.contrib (oQFull 0) 16384, 0, 75)],
                 [(.waitParity (oCopySlot slots.q0B) 0, 0, 74), (.contrib (oQFull 0) 512, 0, 76)]]
               else []) = 0 := by split_ifs <;> simp [threadsContribSum, listContribSum, hne_qf]
          have h2 : ((List.range N).map (fun i => threadsContribSum o (J : ℤ) (outerCopies N K slots i))).sum = 0 := by
            apply sum_range_zero; intro i _
            simp only [outerCopies, threadsContribSum_append, threadsContribSum_flatMap]
            have ha : threadsContribSum o (J : ℤ)
                (if i + 1 < N then
                  [[(.waitParity (oCopySlot (slots.qA i)) 0, 0, outerRank K i + 23),
                    (.contrib (oQFull ((i + 1) % 3)) 16384, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 25)],
                   [(.waitParity (oCopySlot (slots.qB i)) 0, 0, outerRank K i + 24),
                    (.contrib (oQFull ((i + 1) % 3)) 512, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 26)]]
                 else []) = 0 := by split_ifs <;> simp [threadsContribSum, listContribSum, hne_qf]
            have hb : ((List.range (K i)).map (fun k => threadsContribSum o (J : ℤ) (kvCopies K slots i k))).sum = 0 :=
              sum_range_zero (fun k _ => by simp [kvCopies, threadsContribSum, listContribSum, hne_kf])
            omega
          omega
        rw [hcp0, Nat.add_zero]
        have htma0 : listContribSum o (J : ℤ) (tmaLeaderProg N K slots) = 0 := by
          simp only [tmaLeaderProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
            hne_warp, hne_bar, false_and, ↓reduceIte, Nat.zero_add, listContribSum_flatMap]
          have hq0 : listContribSum o (J : ℤ) (if 0 < N then [(.contrib (oCopySlot slots.q0A) 1, 0, 70),
              (.contrib (oCopySlot slots.q0B) 1, 0, 71), (.contrib (oQFull 0) 1, 0, 72)] else []) = 0 := by
            split_ifs <;> simp [listContribSum, hne_cp, hne_qf]
          have hfm0 : ((List.range N).map (fun i => listContribSum o (J : ℤ) (tmaOuter N K slots i))).sum = 0 := by
            apply sum_range_zero; intro i _
            simp only [tmaOuter, listContribSum_append, listContribSum, listContribSum_flatMap, Nat.zero_add]
            have hq1 : listContribSum o (J : ℤ) (if i + 1 < N then
                [(.contrib (oCopySlot (slots.qA i)) 1, 0, outerRank K i + 20),
                 (.contrib (oCopySlot (slots.qB i)) 1, 0, outerRank K i + 21),
                 (.contrib (oQFull ((i + 1) % 3)) 1, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 22)]
              else []) = 0 := by split_ifs <;> simp [listContribSum, hne_cp, hne_qf]
            have hkv1 : ((List.range (K i)).map (fun k => listContribSum o (J : ℤ) (tmaInner K slots i k))).sum = 0 :=
              sum_range_zero (fun k _ => by simp [tmaInner, listContribSum, hne_cp, hne_kf])
            omega
          omega
        let p := Nat.unpair (o / 5)
        have ho_eq : o = oWg p.1 p.2 := by
          unfold oWg wgObjId
          have hpair : Nat.pair p.1 p.2 = o / 5 := Nat.pair_unpair (o / 5)
          omega
        have hmath : ∀ wg w,
            listContribSum o (J : ℤ) (mathProg N K wg w) =
              if wg = p.1 ∧ p.2 < prefixSum K N ∧ J = 0 then 1 else 0 := by
          intro wg w
          simp only [mathProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
            hne_warp, hne_bar, false_and, ↓reduceIte, Nat.zero_add, listContribSum_flatMap]
          have hcongr : ∀ i ∈ List.range N,
              listContribSum o (J : ℤ) (mathOuter K wg w i) =
                ((List.range (K i)).map (fun k =>
                  if wg = p.1 ∧ prefixSum K i + k = p.2 ∧ J = 0 then 1 else 0)).sum := by
            intro i _
            simp only [mathOuter, listContribSum_append, listContribSum, listContribSum_flatMap,
              hne_qe, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
            apply congrArg List.sum; apply List.map_congr_left; intro k _
            simp only [mathInner, listContribSum_append, listContribSum_mkWarpSync, listContribSum,
              hne_warp, hne_ke, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
            rw [ho_eq]
            have heq : (oWg wg (prefixSum K i + k) = oWg p.1 p.2 ∧ (0 : ℤ) = (J : ℤ)) ↔
                (wg = p.1 ∧ prefixSum K i + k = p.2 ∧ J = 0) :=
              ⟨fun ⟨h1, h2⟩ => let ⟨ha, hb⟩ := oWg_inj h1; ⟨ha, hb, by omega⟩,
               fun ⟨ha, hb, hc⟩ => ⟨by rw [ha, hb], by omega⟩⟩
            simp [heq]
          rw [List.map_congr_left hcongr]
          by_cases hcond : wg = p.1 ∧ p.2 < prefixSum K N ∧ J = 0
          · rw [if_pos hcond]
            obtain ⟨i₀, hi₀, k₀, hk₀, heq₀⟩ := exists_pair_of_lt_prefixSum hcond.2.1
            apply sum_range_unique i₀ 1 hi₀
            · apply sum_range_unique k₀ 1 hk₀
              · simp [hcond.1, heq₀, hcond.2.2]
              · intro k hk hne; simp [show prefixSum K i₀ + k ≠ p.2 by omega]
            · intro i hi hne
              apply sum_range_zero; intro k hk
              have : prefixSum K i + k ≠ p.2 := fun h => hne (prefixSum_inj hk hk₀ (h.trans heq₀.symm)).1
              simp [this]
          · rw [if_neg hcond]
            apply sum_range_zero; intro i hi
            apply sum_range_zero; intro k hk
            have : ¬(wg = p.1 ∧ prefixSum K i + k = p.2 ∧ J = 0) := by
              rintro ⟨h1, h2, h3⟩
              exact hcond ⟨h1, h2 ▸ prefixSum_add_lt hi hk, h3⟩
            simp [this]
        have hcta : ∀ t ∈ List.range 640,
            listContribSum o (J : ℤ) (ctaProgR N K slots t) =
              if 128 * p.1 ≤ t ∧ t < 128 * (p.1 + 1) ∧ p.1 < 4 ∧ p.2 < prefixSum K N ∧ J = 0 then 1 else 0 := by
          intro t ht
          have h640 := List.mem_range.mp ht
          unfold ctaProgR
          by_cases h1 : t < 512
          · simp only [h1, ↓reduceIte, hmath]
            have heq : (t / 128 = p.1 ∧ p.2 < prefixSum K N ∧ J = 0) ↔
                (128 * p.1 ≤ t ∧ t < 128 * (p.1 + 1) ∧ p.1 < 4 ∧ p.2 < prefixSum K N ∧ J = 0) := by omega
            simp [heq]
          · by_cases h2 : t = 512
            · subst h2; simp only [show ¬(512 < 512) by decide, ↓reduceIte, htma0]
              have : ¬(128 * p.1 ≤ 512 ∧ 512 < 128 * (p.1 + 1) ∧ p.1 < 4 ∧ p.2 < prefixSum K N ∧ J = 0) := by omega
              simp [this]
            · by_cases h3 : t < 544
              · have hfol : listContribSum o (J : ℤ) tma0FollowProg = 0 := by
                  simp [tma0FollowProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0, hne_warp, hne_bar]
                simp only [h1, h2, h3, ↓reduceIte, hfol]
                have : ¬(128 * p.1 ≤ t ∧ t < 128 * (p.1 + 1) ∧ p.1 < 4 ∧ p.2 < prefixSum K N ∧ J = 0) := by omega
                simp [this]
              · have hoth : listContribSum o (J : ℤ) (tmaOtherProg (t / 32)) = 0 := by
                  simp [tmaOtherProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0, hne_warp, hne_bar]
                simp only [h1, h2, h3, ↓reduceIte, hoth]
                have : ¬(128 * p.1 ≤ t ∧ t < 128 * (p.1 + 1) ∧ p.1 < 4 ∧ p.2 < prefixSum K N ∧ J = 0) := by omega
                simp [this]
        rw [List.map_congr_left hcta, ho_eq, mqa2Need_wg]
        by_cases hwg : p.1 < 4 ∧ p.2 < prefixSum K N
        · rw [mqa2Phases_wg N K slots hwg.1 hwg.2]
          by_cases hJ : J = 0
          · subst hJ
            have hstep : ((List.range 640).map (fun t =>
                if 128 * p.1 ≤ t ∧ t < 128 * (p.1 + 1) ∧ p.1 < 4 ∧ p.2 < prefixSum K N ∧ (0 : Nat) = 0 then 1 else 0)) =
                ((List.range 640).map (fun t => if 128 * p.1 ≤ t ∧ t < 128 * (p.1 + 1) then 1 else 0)) := by
              apply List.map_congr_left; intro t _; simp [hwg.1, hwg.2]
            rw [hstep, sum_range_interval_const 640 (128 * p.1) (128 * (p.1 + 1)) 1 (by omega) (by omega)]
            simp; omega
          · rw [if_neg (by omega)]
            exact sum_range_zero (fun t _ => by simp [hJ])
        · have hph0 : mqa2Phases N K slots (oWg p.1 p.2) = 0 := by
            unfold mqa2Phases
            have hm' := oWg_mod5 p.1 p.2
            have hb' : oWg p.1 p.2 ≠ oBar0 := by have := oBar0_mod5; omega
            have hu' : Nat.unpair (oWg p.1 p.2 / 5) = (p.1, p.2) := by
              have : oWg p.1 p.2 / 5 = Nat.pair p.1 p.2 := by unfold oWg wgObjId; omega
              rw [this, Nat.unpair_pair]
            simp only [beq_iff_eq, hb', ↓reduceIte, hm', show (3 : Nat) ≠ 4 by decide, show (3 : Nat) = 3 from rfl,
              hu', Bool.and_eq_true, decide_eq_true_eq, true_and, hwg]
          rw [hph0, if_neg (by omega)]
          exact sum_range_zero (fun t _ => by
            have : ¬(128 * p.1 ≤ t ∧ t < 128 * (p.1 + 1) ∧ p.1 < 4 ∧ p.2 < prefixSum K N ∧ J = 0) :=
              fun h => hwg ⟨h.2.2.1, h.2.2.2.1⟩
            simp [this])
private theorem sum8_ite_eq (a J : Nat) :
    (if ((a + 0 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((a + 1 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((a + 2 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((a + 3 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((a + 4 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((a + 5 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((a + 6 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((a + 7 : Nat) : ℤ) = (J : ℤ) then 1 else 0) =
    if a ≤ J ∧ J < a + 8 then 1 else 0 := by
  by_cases h : a ≤ J ∧ J < a + 8
  · rw [if_pos h]
    have hd : J - a < 8 := by omega
    have hJ : J = a + (J - a) := by omega
    generalize J - a = d at hd hJ; subst hJ
    interval_cases d <;> simp
  · rw [if_neg h]
    have hne : ∀ d < 8, ¬(((a + d : Nat) : ℤ) = (J : ℤ)) := fun d hd => by omega
    have h0 : ¬((a : ℤ) = (J : ℤ)) := by omega
    simp only [Nat.add_zero, h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide), ↓reduceIte]

private theorem sum5_ite_eq (J : Nat) :
    (if ((0 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((1 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((2 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((3 : Nat) : ℤ) = (J : ℤ) then 1 else 0) +
    (if ((4 : Nat) : ℤ) = (J : ℤ) then 1 else 0) =
    if J < 5 then 1 else 0 := by
  by_cases h : J < 5
  · rw [if_pos h]; interval_cases J <;> simp
  · rw [if_neg h]
    have hne : ∀ d < 5, ¬(((d : Nat) : ℤ) = (J : ℤ)) := fun d hd => by omega
    simp only [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide),
      ↓reduceIte, Nat.add_zero]

private theorem threadsContribSum_mod4 (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (o J : Nat)
    (hm4 : o % 5 = 4) :
    threadsContribSum o (J : ℤ) (allThreadsR N K slots).toList =
      if J < mqa2Phases N K slots o then mqa2Need o J else 0 := by
        rw [threadsContribSum_split]
        -- o % 5 = 4: Warp collective barriers `oWarp w`
        have hne_bar : oBar0 ≠ o := by have := oBar0_mod5; omega
        have hne_wg : ∀ wg g, oWg wg g ≠ o := fun wg g => by have := oWg_mod5 wg g; omega
        have hne_cp : ∀ sl, oCopySlot sl ≠ o := fun sl => by have := oCopySlot_mod5 sl; omega
        have hne_qf : ∀ s, oQFull s ≠ o := fun s => by have := oQFull_mod5 s; omega
        have hne_qe : ∀ s, oQEmpty s ≠ o := fun s => by have := oQEmpty_mod5 s; omega
        have hne_kf : ∀ s, oKVFull s ≠ o := fun s => by have := oKVFull_mod5 s; omega
        have hne_ke : ∀ s, oKVEmpty s ≠ o := fun s => by have := oKVEmpty_mod5 s; omega
        have hcp0 : threadsContribSum o (J : ℤ) (allCopies N K slots) = 0 := by
          simp only [allCopies, threadsContribSum_append, threadsContribSum_flatMap]
          have h1 : threadsContribSum o (J : ℤ)
              (if 0 < N then
                [[(.waitParity (oCopySlot slots.q0A) 0, 0, 73), (.contrib (oQFull 0) 16384, 0, 75)],
                 [(.waitParity (oCopySlot slots.q0B) 0, 0, 74), (.contrib (oQFull 0) 512, 0, 76)]]
               else []) = 0 := by split_ifs <;> simp [threadsContribSum, listContribSum, hne_qf]
          have h2 : ((List.range N).map (fun i => threadsContribSum o (J : ℤ) (outerCopies N K slots i))).sum = 0 := by
            apply sum_range_zero; intro i _
            simp only [outerCopies, threadsContribSum_append, threadsContribSum_flatMap]
            have ha : threadsContribSum o (J : ℤ)
                (if i + 1 < N then
                  [[(.waitParity (oCopySlot (slots.qA i)) 0, 0, outerRank K i + 23),
                    (.contrib (oQFull ((i + 1) % 3)) 16384, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 25)],
                   [(.waitParity (oCopySlot (slots.qB i)) 0, 0, outerRank K i + 24),
                    (.contrib (oQFull ((i + 1) % 3)) 512, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 26)]]
                 else []) = 0 := by split_ifs <;> simp [threadsContribSum, listContribSum, hne_qf]
            have hb : ((List.range (K i)).map (fun k => threadsContribSum o (J : ℤ) (kvCopies K slots i k))).sum = 0 :=
              sum_range_zero (fun k _ => by simp [kvCopies, threadsContribSum, listContribSum, hne_kf])
            omega
          omega
        rw [hcp0, Nat.add_zero]
        by_cases hw : o = oWarp ((o / 5) / 2 ^ 24)
        · let w := (o / 5) / 2 ^ 24
          have ho_eq : o = oWarp w := hw
          rw [ho_eq, mqa2Need_warp, mqa2Phases_warp]
          have hmath : ∀ wg w',
              listContribSum (oWarp w) (J : ℤ) (mathProg N K wg w') =
                if w' = w ∧ J < 2 + 8 * prefixSum K N then 1 else 0 := by
            intro wg w'
            simp only [mathProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
              hne_bar, false_and, ↓reduceIte, Nat.zero_add, listContribSum_flatMap]
            have hinj : (oWarp w' = oWarp w) ↔ (w' = w) := ⟨oWarp_inj, fun h => by rw [h]⟩
            have hloop : ((List.range N).map (fun i =>
                listContribSum (oWarp w) (J : ℤ) (mathOuter K wg w' i))).sum =
                if w' = w ∧ 2 ≤ J ∧ J < 2 + 8 * prefixSum K N then 1 else 0 := by
              have hcongr : ∀ i ∈ List.range N,
                  listContribSum (oWarp w) (J : ℤ) (mathOuter K wg w' i) =
                    ((List.range (K i)).map (fun k =>
                      if w' = w ∧ 2 + 8 * (prefixSum K i + k) ≤ J ∧ J < 2 + 8 * (prefixSum K i + k) + 8
                      then 1 else 0)).sum := by
                intro i _
                simp only [mathOuter, listContribSum_append, listContribSum, listContribSum_flatMap,
                  Nat.zero_add, Nat.add_zero]
                have hqe : oQEmpty (i % 3) ≠ oWarp w := by rw [← ho_eq]; exact hne_qe _
                simp only [hqe, false_and, ↓reduceIte, Nat.add_zero]
                apply congrArg List.sum; apply List.map_congr_left; intro k _
                have hwg' : oWg wg (prefixSum K i + k) ≠ oWarp w := by rw [← ho_eq]; exact hne_wg _ _
                have hke' : oKVEmpty ((prefixSum K i + k) % 3) ≠ oWarp w := by rw [← ho_eq]; exact hne_ke _
                simp only [mathInner, listContribSum_append, listContribSum_mkWarpSync, listContribSum,
                  hwg', hke', false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero, hinj]
                by_cases hww : w' = w
                · subst hww; simp only [true_and]; exact sum8_ite_eq (2 + 8 * (prefixSum K i + k)) J
                · simp [hww]
              rw [List.map_congr_left hcongr]
              by_cases hcond : w' = w ∧ 2 ≤ J ∧ J < 2 + 8 * prefixSum K N
              · rw [if_pos hcond]
                have hg : (J - 2) / 8 < prefixSum K N := by omega
                obtain ⟨i₀, hi₀, k₀, hk₀, heq₀⟩ := exists_pair_of_lt_prefixSum hg
                apply sum_range_unique i₀ 1 hi₀
                · apply sum_range_unique k₀ 1 hk₀
                  · simp [hcond.1, show 2 + 8 * (prefixSum K i₀ + k₀) ≤ J ∧ J < 2 + 8 * (prefixSum K i₀ + k₀) + 8 by omega]
                  · intro k hk hne
                    have : ¬(2 + 8 * (prefixSum K i₀ + k) ≤ J ∧ J < 2 + 8 * (prefixSum K i₀ + k) + 8) := by omega
                    simp [this]
                · intro i hi hne
                  apply sum_range_zero; intro k hk
                  have hneG : prefixSum K i + k ≠ (J - 2) / 8 := fun h =>
                    hne (prefixSum_inj hk hk₀ (h.trans heq₀.symm)).1
                  have : ¬(2 + 8 * (prefixSum K i + k) ≤ J ∧ J < 2 + 8 * (prefixSum K i + k) + 8) := by omega
                  simp [this]
              · rw [if_neg hcond]
                apply sum_range_zero; intro i hi
                apply sum_range_zero; intro k hk
                have hltG := prefixSum_add_lt hi hk
                have : ¬(w' = w ∧ 2 + 8 * (prefixSum K i + k) ≤ J ∧ J < 2 + 8 * (prefixSum K i + k) + 8) := by omega
                simp [this]
            rw [hloop]
            have h0 : (oWarp w' = oWarp w ∧ ((0 : Nat) : ℤ) = (J : ℤ)) ↔ (w' = w ∧ J = 0) :=
              ⟨fun ⟨h1, h2⟩ => ⟨oWarp_inj h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], by omega⟩⟩
            have h1 : (oWarp w' = oWarp w ∧ ((1 : Nat) : ℤ) = (J : ℤ)) ↔ (w' = w ∧ J = 1) :=
              ⟨fun ⟨h1, h2⟩ => ⟨oWarp_inj h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], by omega⟩⟩
            have hbar' : oBar0 ≠ oWarp w := by rw [← ho_eq]; exact hne_bar
            simp only [hbar', false_and, ↓reduceIte, Nat.add_zero, h0, h1]
            by_cases hww : w' = w <;> by_cases hJ0 : J = 0 <;> by_cases hJ1 : J = 1 <;>
              by_cases hJlt : J < 2 + 8 * prefixSum K N <;> simp [hww, hJ0, hJ1, hJlt] <;> omega
          have htmaL : listContribSum (oWarp w) (J : ℤ) (tmaLeaderProg N K slots) =
              if w = 16 ∧ J < 5 then 1 else 0 := by
            have hbar' : oBar0 ≠ oWarp w := by rw [← ho_eq]; exact hne_bar
            simp only [tmaLeaderProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
              hbar', false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero, listContribSum_flatMap]
            have hq0 : listContribSum (oWarp w) (J : ℤ) (if 0 < N then [(.contrib (oCopySlot slots.q0A) 1, 0, 70),
                (.contrib (oCopySlot slots.q0B) 1, 0, 71), (.contrib (oQFull 0) 1, 0, 72)] else []) = 0 := by
              split_ifs <;> simp [listContribSum, ← ho_eq, hne_cp, hne_qf]
            have hfm0 : ((List.range N).map (fun i => listContribSum (oWarp w) (J : ℤ) (tmaOuter N K slots i))).sum = 0 := by
              apply sum_range_zero; intro i _
              simp only [tmaOuter, listContribSum_append, listContribSum, listContribSum_flatMap, Nat.zero_add]
              have hq1 : listContribSum (oWarp w) (J : ℤ) (if i + 1 < N then
                  [(.contrib (oCopySlot (slots.qA i)) 1, 0, outerRank K i + 20),
                   (.contrib (oCopySlot (slots.qB i)) 1, 0, outerRank K i + 21),
                   (.contrib (oQFull ((i + 1) % 3)) 1, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 22)]
                else []) = 0 := by split_ifs <;> simp [listContribSum, ← ho_eq, hne_cp, hne_qf]
              have hkv1 : ((List.range (K i)).map (fun k => listContribSum (oWarp w) (J : ℤ) (tmaInner K slots i k))).sum = 0 :=
                sum_range_zero (fun k _ => by simp [tmaInner, listContribSum, ← ho_eq, hne_cp, hne_kf])
              omega
            rw [hq0, hfm0, Nat.add_zero, Nat.add_zero]
            have hinj : (oWarp 16 = oWarp w) ↔ (w = 16) := ⟨fun h => (oWarp_inj h).symm, fun h => by rw [h]⟩
            simp only [hinj]
            by_cases hw16 : w = 16
            · simp only [hw16, true_and]; exact sum5_ite_eq J
            · simp only [hw16, false_and, ↓reduceIte, Nat.add_zero]
          have hfol : listContribSum (oWarp w) (J : ℤ) tma0FollowProg =
              if w = 16 ∧ J < 5 then 1 else 0 := by
            have hbar' : oBar0 ≠ oWarp w := by rw [← ho_eq]; exact hne_bar
            simp only [tma0FollowProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
              hbar', false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
            have hinj : (oWarp 16 = oWarp w) ↔ (w = 16) := ⟨fun h => (oWarp_inj h).symm, fun h => by rw [h]⟩
            simp only [hinj]
            by_cases hw16 : w = 16
            · simp only [hw16, true_and]; exact sum5_ite_eq J
            · simp only [hw16, false_and, ↓reduceIte, Nat.add_zero]
          have hoth : ∀ w', listContribSum (oWarp w) (J : ℤ) (tmaOtherProg w') =
              if w' = w ∧ J = 0 then 1 else 0 := by
            intro w'
            have hbar' : oBar0 ≠ oWarp w := by rw [← ho_eq]; exact hne_bar
            simp only [tmaOtherProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
              hbar', false_and, ↓reduceIte, Nat.add_zero]
            have heq : (oWarp w' = oWarp w ∧ (0 : ℤ) = (J : ℤ)) ↔ (w' = w ∧ J = 0) :=
              ⟨fun ⟨h1, h2⟩ => ⟨oWarp_inj h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨by rw [h1], by omega⟩⟩
            simp [heq]
          have hcta : ∀ t ∈ List.range 640,
              listContribSum (oWarp w) (J : ℤ) (ctaProgR N K slots t) =
                if 32 * w ≤ t ∧ t < 32 * (w + 1) ∧
                   J < (if w < 16 then 2 + 8 * prefixSum K N else if w == 16 then 5 else if w < 20 then 1 else 0)
                then 1 else 0 := by
            intro t ht
            have h640 := List.mem_range.mp ht
            unfold ctaProgR
            by_cases h1 : t < 512
            · simp only [h1, ↓reduceIte, hmath]
              have : (t / 32 = w ∧ J < 2 + 8 * prefixSum K N) ↔
                  (32 * w ≤ t ∧ t < 32 * (w + 1) ∧
                   J < (if w < 16 then 2 + 8 * prefixSum K N else if w == 16 then 5 else if w < 20 then 1 else 0)) := by
                by_cases hw16 : w < 16 <;> simp [hw16] <;> omega
              simp [this]
            · by_cases h2 : t = 512
              · subst h2; simp only [show ¬(512 < 512) by decide, ↓reduceIte, htmaL]
                have : (w = 16 ∧ J < 5) ↔
                    (32 * w ≤ 512 ∧ 512 < 32 * (w + 1) ∧
                     J < (if w < 16 then 2 + 8 * prefixSum K N else if w == 16 then 5 else if w < 20 then 1 else 0)) := by
                  by_cases hw16 : w = 16 <;> simp [hw16] <;> omega
                simp [this]
              · by_cases h3 : t < 544
                · simp only [h1, h2, h3, ↓reduceIte, hfol]
                  have : (w = 16 ∧ J < 5) ↔
                      (32 * w ≤ t ∧ t < 32 * (w + 1) ∧
                       J < (if w < 16 then 2 + 8 * prefixSum K N else if w == 16 then 5 else if w < 20 then 1 else 0)) := by
                    by_cases hw16 : w = 16 <;> simp [hw16] <;> omega
                  simp [this]
                · simp only [h1, h2, h3, ↓reduceIte, hoth]
                  have : (t / 32 = w ∧ J = 0) ↔
                      (32 * w ≤ t ∧ t < 32 * (w + 1) ∧
                       J < (if w < 16 then 2 + 8 * prefixSum K N else if w == 16 then 5 else if w < 20 then 1 else 0)) := by
                    by_cases hw16 : w < 16
                    · simp [hw16]; omega
                    · by_cases hweq : w = 16
                      · rw [hweq]; simp; omega
                      · by_cases hw20 : w < 20 <;> simp [hw16, hweq, hw20] <;> omega
                  simp [this]
          rw [List.map_congr_left hcta]
          by_cases hJlt : J < (if w < 16 then 2 + 8 * prefixSum K N else if w == 16 then 5 else if w < 20 then 1 else 0)
          · have hw20 : w < 20 := by
              have hJlt' := hJlt; simp only [beq_iff_eq] at hJlt'; split_ifs at hJlt' <;> omega
            have hstep : ((List.range 640).map (fun t =>
                if 32 * w ≤ t ∧ t < 32 * (w + 1) ∧
                   J < (if w < 16 then 2 + 8 * prefixSum K N else if w == 16 then 5 else if w < 20 then 1 else 0)
                then 1 else 0)) =
                ((List.range 640).map (fun t => if 32 * w ≤ t ∧ t < 32 * (w + 1) then 1 else 0)) := by
              apply List.map_congr_left; intro t _; simp only [hJlt, and_true]
            rw [hstep, sum_range_interval_const 640 (32 * w) (32 * (w + 1)) 1 (by omega) (by omega), if_pos hJlt]
            omega
          · rw [if_neg hJlt]
            exact sum_range_zero (fun t _ => by simp only [hJlt, and_false, ↓reduceIte])
        · have hph0 : mqa2Phases N K slots o = 0 := by
            have hw' : o ≠ oWarp (o / 5 / 16777216) := hw
            unfold mqa2Phases; simp [hne_bar.symm, hm4, hw']
          rw [hph0, if_neg (by omega)]
          have hno : ∀ w, oWarp w ≠ o := fun w h => hw (by rw [← h]; unfold oWarp warpObjId; congr 1; omega)
          apply sum_range_zero; intro t _
          unfold ctaProgR
          split_ifs
          · simp only [mathProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
              hno, hne_bar, false_and, ↓reduceIte, Nat.zero_add, listContribSum_flatMap]
            apply sum_range_zero; intro i _
            simp only [mathOuter, listContribSum_append, listContribSum, listContribSum_flatMap,
              hne_qe, false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
            exact sum_range_zero (fun k _ => by
              simp [mathInner, listContribSum_append, listContribSum_mkWarpSync, listContribSum,
                hno, hne_wg, hne_ke])
          · simp only [tmaLeaderProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
              hno, hne_bar, false_and, ↓reduceIte, Nat.zero_add, listContribSum_flatMap]
            have hq0 : listContribSum o (J : ℤ) (if 0 < N then [(.contrib (oCopySlot slots.q0A) 1, 0, 70),
                (.contrib (oCopySlot slots.q0B) 1, 0, 71), (.contrib (oQFull 0) 1, 0, 72)] else []) = 0 := by
              split_ifs <;> simp [listContribSum, hne_cp, hne_qf]
            have hfm0 : ((List.range N).map (fun i => listContribSum o (J : ℤ) (tmaOuter N K slots i))).sum = 0 := by
              apply sum_range_zero; intro i _
              simp only [tmaOuter, listContribSum_append, listContribSum, listContribSum_flatMap, Nat.zero_add]
              have hq1 : listContribSum o (J : ℤ) (if i + 1 < N then
                  [(.contrib (oCopySlot (slots.qA i)) 1, 0, outerRank K i + 20),
                   (.contrib (oCopySlot (slots.qB i)) 1, 0, outerRank K i + 21),
                   (.contrib (oQFull ((i + 1) % 3)) 1, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 22)]
                else []) = 0 := by split_ifs <;> simp [listContribSum, hne_cp, hne_qf]
              have hkv1 : ((List.range (K i)).map (fun k => listContribSum o (J : ℤ) (tmaInner K slots i k))).sum = 0 :=
                sum_range_zero (fun k _ => by simp [tmaInner, listContribSum, hne_cp, hne_kf])
              omega
            omega
          · simp [tma0FollowProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0, hno, hne_bar]
          · simp [tmaOtherProg, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0, hno, hne_bar]

theorem threadsContribSum_total (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (o J : Nat) :
    threadsContribSum o (J : ℤ) (allThreadsR N K slots).toList =
      if J < mqa2Phases N K slots o then mqa2Need o J else 0 := by
  have hmod : o % 5 = 0 ∨ o % 5 = 1 ∨ o % 5 = 2 ∨ o % 5 = 3 ∨ o % 5 = 4 := by omega
  rcases hmod with hm0 | hm1 | hm2 | hm3 | hm4
  · exact threadsContribSum_mod0 N K slots o J hm0
  · exact threadsContribSum_mod1 N K slots o J hm1
  · exact threadsContribSum_mod2 N K slots o J hm2
  · exact threadsContribSum_mod3 N K slots o J hm3
  · exact threadsContribSum_mod4 N K slots o J hm4

/-! ## 7. `Enough` & `NoCircularWait` (Strict Rank Order) -/

/-- Strict rank order inside a single list `xs`. -/
def ListStrictRank (xs : List RAct) : Prop :=
  ∀ (i j : Nat) (a b : RAct), i < j → xs[i]? = some a → xs[j]? = some b → a.2.2 < b.2.2

/-- Strict rank order with explicit `[lo, hi]` bounds. -/
def ListBoundedRank (lo hi : Nat) (xs : List RAct) : Prop :=
  lo ≤ hi ∧ ListStrictRank xs ∧ ∀ x ∈ xs, lo ≤ x.2.2 ∧ x.2.2 ≤ hi

theorem listStrictRank_lt_of_rank_lt {xs : List RAct} (hs : ListStrictRank xs)
    {i j : Nat} {a b : RAct} (hi : xs[i]? = some a) (hj : xs[j]? = some b)
    (hlt : a.2.2 < b.2.2) : i < j := by
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hji
  · rw [hi, Option.some.injEq] at hj; subst hj; omega
  · have := hs j i b a hji hj hi; omega

theorem listStrictRank_append {xs ys : List RAct}
    (hx : ListStrictRank xs) (hy : ListStrictRank ys)
    (hxy : ∀ x ∈ xs, ∀ y ∈ ys, x.2.2 < y.2.2) : ListStrictRank (xs ++ ys) := by
  intro i j a b hij hi hj
  by_cases hi1 : i < xs.length
  · rw [List.getElem?_append_left hi1] at hi
    by_cases hj1 : j < xs.length
    · rw [List.getElem?_append_left hj1] at hj
      exact hx i j a b hij hi hj
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj1)] at hj
      exact hxy a (List.mem_of_getElem? hi) b (List.mem_of_getElem? hj)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi1)] at hi
    rw [List.getElem?_append_right (by omega)] at hj
    exact hy (i - xs.length) (j - xs.length) a b (by omega) hi hj

theorem listBoundedRank_append {l1 h1 l2 h2 : Nat} {xs ys : List RAct}
    (hx : ListBoundedRank l1 h1 xs) (hy : ListBoundedRank l2 h2 ys) (h12 : h1 < l2) :
    ListBoundedRank l1 h2 (xs ++ ys) := by
  refine ⟨by have := hx.1; have := hy.1; omega,
    listStrictRank_append hx.2.1 hy.2.1 (fun x hx' y hy' => by
      have := hx.2.2 x hx'; have := hy.2.2 y hy'; omega), ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz1 | hz2
  · have := hx.2.2 z hz1; have := hy.1; omega
  · have := hy.2.2 z hz2; have := hx.1; omega

theorem listBoundedRank_weaken {l1 h1 l2 h2 : Nat} {xs : List RAct}
    (hx : ListBoundedRank l1 h1 xs) (hl : l2 ≤ l1) (hh : h1 ≤ h2) :
    ListBoundedRank l2 h2 xs :=
  ⟨by have := hx.1; omega, hx.2.1, fun x hx' => by have := hx.2.2 x hx'; omega⟩

theorem listBoundedRank_nil (lo hi : Nat) (h : lo ≤ hi) : ListBoundedRank lo hi [] :=
  ⟨h, fun _ _ _ _ _ h => by simp at h, fun _ h => by cases h⟩

theorem listBoundedRank_singleton (act : SyncAct) (n : ℤ) (r : Nat) :
    ListBoundedRank r r [(act, n, r)] := by
  refine ⟨le_rfl, fun i j a b hij hi hj => ?_, fun y hy => by simp at hy; subst hy; exact ⟨le_rfl, le_rfl⟩⟩
  cases i with
  | zero => cases j with | zero => omega | succ j' => simp at hj
  | succ i' => simp at hi

theorem listBoundedRank_mkWarpSync (w p r : Nat) :
    ListBoundedRank r (r + 1) (mkWarpSync w p r) := by
  unfold mkWarpSync
  have h1 := listBoundedRank_singleton (.contrib (oWarp w) 1) (p : ℤ) r
  have h2 := listBoundedRank_singleton (.waitRound (oWarp w)) (p : ℤ) (r + 1)
  exact listBoundedRank_append h1 h2 (by omega)

theorem listBoundedRank_mkBar0 : ListBoundedRank 50 51 mkBar0 := by
  unfold mkBar0
  exact listBoundedRank_append (listBoundedRank_singleton _ _ 50) (listBoundedRank_singleton _ _ 51) (by decide)

theorem listBoundedRank_flatMap_range {n : Nat} {f : Nat → List RAct} {lo hi : Nat → Nat}
    (hn : 0 < n)
    (hf : ∀ k < n, ListBoundedRank (lo k) (hi k) (f k))
    (hstep : ∀ k, k + 1 < n → hi k < lo (k + 1)) :
    ListBoundedRank (lo 0) (hi (n - 1)) ((List.range n).flatMap f) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hm : m = 0
    · subst hm; simpa using hf 0 (by decide)
    · have ih' := ih (by omega) (fun k hk => hf k (by omega)) (fun k hk => hstep k (by omega))
      have hlink : hi (m - 1) < lo m := by
        have hm1 : m - 1 + 1 = m := by omega
        have := hstep (m - 1) (by omega)
        rwa [hm1] at this
      simpa [Nat.add_sub_cancel] using listBoundedRank_append ih' (hf m (by omega)) hlink

theorem listBoundedRank_mathInner (K : Nat → Nat) (wg w i k : Nat) :
    ListBoundedRank (kvRank K i k + 50) (kvRank K i k + 95) (mathInner K wg w i k) := by
  unfold mathInner
  have h0 := listBoundedRank_singleton (.waitParity (oKVFull ((prefixSum K i + k) % 3)) (parNat ((prefixSum K i + k) / 3 : Nat))) ((prefixSum K i + k) / 3 : Nat) (kvRank K i k + 50)
  have h1 := listBoundedRank_singleton (.contrib (oWg wg (prefixSum K i + k)) 1) 0 (kvRank K i k + 60)
  have h2 := listBoundedRank_singleton (.waitParity (oWg wg (prefixSum K i + k)) 0) 0 (kvRank K i k + 61)
  have h3 := listBoundedRank_singleton (.contrib (oKVEmpty ((prefixSum K i + k) % 3)) 1) ((prefixSum K i + k) / 3 : Nat) (kvRank K i k + 70)
  have hpre : ListBoundedRank (kvRank K i k + 50) (kvRank K i k + 70)
      [(.waitParity (oKVFull ((prefixSum K i + k) % 3)) (parNat ((prefixSum K i + k) / 3 : Nat)), ((prefixSum K i + k) / 3 : Nat), kvRank K i k + 50),
       (.contrib (oWg wg (prefixSum K i + k)) 1, 0, kvRank K i k + 60),
       (.waitParity (oWg wg (prefixSum K i + k)) 0, 0, kvRank K i k + 61),
       (.contrib (oKVEmpty ((prefixSum K i + k) % 3)) 1, ((prefixSum K i + k) / 3 : Nat), kvRank K i k + 70)] := by
    have ha := listBoundedRank_append h0 h1 (by omega)
    have hb := listBoundedRank_append ha h2 (by omega)
    exact listBoundedRank_append hb h3 (by omega)
  have hw0 := listBoundedRank_append hpre (listBoundedRank_mkWarpSync w (2 + 8 * (prefixSum K i + k) + 0) (kvRank K i k + 80)) (by omega)
  have hw1 := listBoundedRank_append hw0 (listBoundedRank_mkWarpSync w (2 + 8 * (prefixSum K i + k) + 1) (kvRank K i k + 82)) (by omega)
  have hw2 := listBoundedRank_append hw1 (listBoundedRank_mkWarpSync w (2 + 8 * (prefixSum K i + k) + 2) (kvRank K i k + 84)) (by omega)
  have hw3 := listBoundedRank_append hw2 (listBoundedRank_mkWarpSync w (2 + 8 * (prefixSum K i + k) + 3) (kvRank K i k + 86)) (by omega)
  have hw4 := listBoundedRank_append hw3 (listBoundedRank_mkWarpSync w (2 + 8 * (prefixSum K i + k) + 4) (kvRank K i k + 88)) (by omega)
  have hw5 := listBoundedRank_append hw4 (listBoundedRank_mkWarpSync w (2 + 8 * (prefixSum K i + k) + 5) (kvRank K i k + 90)) (by omega)
  have hw6 := listBoundedRank_append hw5 (listBoundedRank_mkWarpSync w (2 + 8 * (prefixSum K i + k) + 6) (kvRank K i k + 92)) (by omega)
  exact listBoundedRank_append hw6 (listBoundedRank_mkWarpSync w (2 + 8 * (prefixSum K i + k) + 7) (kvRank K i k + 94)) (by omega)

theorem listBoundedRank_mathOuter (K : Nat → Nat) (wg w i : Nat) :
    ListBoundedRank (outerRank K i + 100) (outerRank K i + 200 + 1000 * K i + 10)
      (mathOuter K wg w i) := by
  unfold mathOuter
  have hhead := listBoundedRank_singleton (.waitParity (oQFull (i % 3)) (parNat ((i / 3 : Nat) : ℤ))) ((i / 3 : Nat) : ℤ) (outerRank K i + 100)
  have htail := listBoundedRank_singleton (.contrib (oQEmpty (i % 3)) 1) ((i / 3 : Nat) : ℤ) (outerRank K i + 200 + 1000 * K i + 10)
  by_cases hK : K i = 0
  · rw [hK] at htail ⊢; simp only [List.range_zero, List.flatMap_nil, List.append_nil]
    exact listBoundedRank_append hhead htail (by omega)
  · have hmid := listBoundedRank_flatMap_range (n := K i) (f := mathInner K wg w i)
      (lo := fun k => kvRank K i k + 50) (hi := fun k => kvRank K i k + 95)
      (by omega)
      (fun k _ => listBoundedRank_mathInner K wg w i k)
      (fun k _ => by unfold kvRank; omega)
    have h1 := listBoundedRank_append hhead hmid (by unfold kvRank; omega)
    exact listBoundedRank_append h1 htail (by unfold kvRank; omega)

theorem listStrictRank_mathProg (N : Nat) (K : Nat → Nat) (wg w : Nat) :
    ListStrictRank (mathProg N K wg w) := by
  unfold mathProg
  have h01 := listBoundedRank_append (listBoundedRank_mkWarpSync w 0 20) listBoundedRank_mkBar0 (by decide)
  have hpre := listBoundedRank_append h01 (listBoundedRank_mkWarpSync w 1 60) (by decide)
  by_cases hN : N = 0
  · rw [hN]; simp only [List.range_zero, List.flatMap_nil, List.append_nil]; exact hpre.2.1
  · have hlp := listBoundedRank_flatMap_range (n := N) (f := mathOuter K wg w)
      (lo := fun i => outerRank K i + 100) (hi := fun i => outerRank K i + 200 + 1000 * K i + 10)
      (by omega)
      (fun i _ => listBoundedRank_mathOuter K wg w i)
      (fun i _ => by rw [outerRank_succ]; omega)
    exact (listBoundedRank_append hpre hlp (by unfold outerRank; omega)).2.1

theorem listBoundedRank_tmaInner {N : Nat} (K : Nat → Nat) (slots : Mqa2Slots N K) (i k : Nat) :
    ListBoundedRank (kvRank K i k + 10) (kvRank K i k + 22) (tmaInner K slots i k) := by
  unfold tmaInner
  have h0 := listBoundedRank_singleton (.waitParity (oKVEmpty ((prefixSum K i + k) % 3)) (parNat (((prefixSum K i + k) / 3 : Nat) - 1))) ((((prefixSum K i + k) / 3 : Nat) : ℤ) - 1) (kvRank K i k + 10)
  have h1 := listBoundedRank_singleton (.contrib (oCopySlot (slots.kvA i k)) 1) 0 (kvRank K i k + 20)
  have h2 := listBoundedRank_singleton (.contrib (oCopySlot (slots.kvB i k)) 1) 0 (kvRank K i k + 21)
  have h3 := listBoundedRank_singleton (.contrib (oKVFull ((prefixSum K i + k) % 3)) 1) ((prefixSum K i + k) / 3 : Nat) (kvRank K i k + 22)
  have ha := listBoundedRank_append h0 h1 (by omega)
  have hb := listBoundedRank_append ha h2 (by omega)
  exact listBoundedRank_append hb h3 (by omega)

theorem listBoundedRank_tmaOuter (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) (i : Nat) :
    ListBoundedRank (outerRank K i + 10) (outerRank K i + 200 + 1000 * K i)
      (tmaOuter N K slots i) := by
  unfold tmaOuter
  have hhead := listBoundedRank_singleton (.waitParity (oQEmpty ((i + 1) % 3)) (parNat ((((i + 1) / 3 : Nat) : ℤ) - 1))) ((((i + 1) / 3 : Nat) : ℤ) - 1) (outerRank K i + 10)
  have hq : ListBoundedRank (outerRank K i + 10) (outerRank K i + 22)
      ([(.waitParity (oQEmpty ((i + 1) % 3)) (parNat ((((i + 1) / 3 : Nat) : ℤ) - 1)), (((i + 1) / 3 : Nat) : ℤ) - 1, outerRank K i + 10)] ++
       (if i + 1 < N then
         [(.contrib (oCopySlot (slots.qA i)) 1, 0, outerRank K i + 20),
          (.contrib (oCopySlot (slots.qB i)) 1, 0, outerRank K i + 21),
          (.contrib (oQFull ((i + 1) % 3)) 1, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 22)]
        else [])) := by
    split_ifs
    · have ha := listBoundedRank_append (listBoundedRank_singleton (.contrib (oCopySlot (slots.qA i)) 1) 0 (outerRank K i + 20))
        (listBoundedRank_singleton (.contrib (oCopySlot (slots.qB i)) 1) 0 (outerRank K i + 21)) (by omega)
      have hb := listBoundedRank_append ha
        (listBoundedRank_singleton (.contrib (oQFull ((i + 1) % 3)) 1) (((i + 1) / 3 : Nat) : ℤ) (outerRank K i + 22)) (by omega)
      exact listBoundedRank_append hhead hb (by omega)
    · rw [List.append_nil]; exact listBoundedRank_weaken hhead le_rfl (by omega)
  by_cases hK : K i = 0
  · rw [hK]; simp only [List.range_zero, List.flatMap_nil, List.append_nil]
    exact listBoundedRank_weaken hq le_rfl (by omega)
  · have hmid := listBoundedRank_flatMap_range (n := K i) (f := tmaInner K slots i)
      (lo := fun k => kvRank K i k + 10) (hi := fun k => kvRank K i k + 22)
      (by omega)
      (fun k _ => listBoundedRank_tmaInner K slots i k)
      (fun k _ => by unfold kvRank; omega)
    have hres := listBoundedRank_append hq hmid (by unfold kvRank; omega)
    exact listBoundedRank_weaken hres le_rfl (by unfold kvRank; omega)

theorem listStrictRank_tmaLeaderProg (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    ListStrictRank (tmaLeaderProg N K slots) := by
  unfold tmaLeaderProg
  have h01 := listBoundedRank_append (listBoundedRank_mkWarpSync 16 0 10) (listBoundedRank_mkWarpSync 16 1 20) (by decide)
  have h02 := listBoundedRank_append h01 (listBoundedRank_mkWarpSync 16 2 30) (by decide)
  have h03 := listBoundedRank_append h02 listBoundedRank_mkBar0 (by decide)
  have h04 := listBoundedRank_append h03 (listBoundedRank_mkWarpSync 16 3 60) (by decide)
  have h05 : ListBoundedRank 10 72
      (mkWarpSync 16 0 10 ++ mkWarpSync 16 1 20 ++ mkWarpSync 16 2 30 ++ mkBar0 ++ mkWarpSync 16 3 60 ++
       (if 0 < N then
         [(.contrib (oCopySlot slots.q0A) 1, 0, 70),
          (.contrib (oCopySlot slots.q0B) 1, 0, 71),
          (.contrib (oQFull 0) 1, 0, 72)]
        else [])) := by
    split_ifs
    · have ha := listBoundedRank_append (listBoundedRank_singleton (.contrib (oCopySlot slots.q0A) 1) 0 70)
        (listBoundedRank_singleton (.contrib (oCopySlot slots.q0B) 1) 0 71) (by decide)
      have hb := listBoundedRank_append ha (listBoundedRank_singleton (.contrib (oQFull 0) 1) 0 72) (by decide)
      exact listBoundedRank_append h04 hb (by decide)
    · rw [List.append_nil]; exact listBoundedRank_weaken h04 le_rfl (by decide)
  have hpre := listBoundedRank_append h05 (listBoundedRank_mkWarpSync 16 4 80) (by decide)
  by_cases hN : N = 0
  · subst hN; simp only [List.range_zero, List.flatMap_nil, List.append_nil]; exact hpre.2.1
  · have hlp := listBoundedRank_flatMap_range (n := N) (f := tmaOuter N K slots)
      (lo := fun i => outerRank K i + 10) (hi := fun i => outerRank K i + 200 + 1000 * K i)
      (by omega)
      (fun i _ => listBoundedRank_tmaOuter N K slots i)
      (fun i _ => by rw [outerRank_succ]; omega)
    exact (listBoundedRank_append hpre hlp (by unfold outerRank; omega)).2.1

theorem listStrictRank_tma0FollowProg : ListStrictRank tma0FollowProg := by
  unfold tma0FollowProg
  have h01 := listBoundedRank_append (listBoundedRank_mkWarpSync 16 0 10) (listBoundedRank_mkWarpSync 16 1 20) (by decide)
  have h02 := listBoundedRank_append h01 (listBoundedRank_mkWarpSync 16 2 30) (by decide)
  have h03 := listBoundedRank_append h02 listBoundedRank_mkBar0 (by decide)
  have h04 := listBoundedRank_append h03 (listBoundedRank_mkWarpSync 16 3 60) (by decide)
  exact (listBoundedRank_append h04 (listBoundedRank_mkWarpSync 16 4 80) (by decide)).2.1

theorem listStrictRank_tmaOtherProg (w : Nat) : ListStrictRank (tmaOtherProg w) := by
  unfold tmaOtherProg
  exact (listBoundedRank_append (listBoundedRank_mkWarpSync w 0 20) listBoundedRank_mkBar0 (by decide)).2.1

theorem allThreadsR_strictRank (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K)
    (t : Fin (allThreadsR N K slots).size) :
    ListStrictRank ((allThreadsR N K slots)[t.1]'t.2) := by
  by_cases hcta : t.1 < 640
  · rw [allThreadsR_cta hcta]
    unfold ctaProgR
    split_ifs
    · exact listStrictRank_mathProg N K _ _
    · exact listStrictRank_tmaLeaderProg N K slots
    · exact listStrictRank_tma0FollowProg
    · exact listStrictRank_tmaOtherProg _
  · have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
      have hge : ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 := by simp; omega
      have heq : (allThreadsR N K slots)[t.1]'t.2 =
          (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
        unfold allThreadsR; simp [List.getElem_append_right hge]
      rw [heq]; exact List.getElem_mem _
    unfold allCopies at hcp
    rcases List.mem_append.mp hcp with hq0 | hfm
    · split_ifs at hq0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
        rcases hq0 with h | h <;> (rw [h]; exact (listBoundedRank_append (listBoundedRank_singleton _ _ _) (listBoundedRank_singleton _ _ _) (by decide)).2.1)
      · cases hq0
    · rcases List.mem_flatMap.mp hfm with ⟨i, _, hi⟩
      unfold outerCopies at hi
      rcases List.mem_append.mp hi with hq | hkv
      · split_ifs at hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with h | h <;> (rw [h]; exact (listBoundedRank_append (listBoundedRank_singleton _ _ _) (listBoundedRank_singleton _ _ _) (by omega)).2.1)
        · cases hq
      · rcases List.mem_flatMap.mp hkv with ⟨k, _, hk⟩
        unfold kvCopies at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with h | h <;> (rw [h]; exact (listBoundedRank_append (listBoundedRank_singleton _ _ _) (listBoundedRank_singleton _ _ _) (by omega)).2.1)

/-- Canonical warp barrier rank for `(w, phase)` across all 32 lanes of warp `w`. -/
def warpRank (K : Nat → Nat) (w phase : Nat) : Nat :=
  if w < 16 then
    if phase = 0 then 20
    else if phase = 1 then 60
    else 1000 -- placeholder; exact formula given via `(i, k, d)` below
  else if w = 16 then
    if phase = 0 then 10
    else if phase = 1 then 20
    else if phase = 2 then 30
    else if phase = 3 then 60
    else 80
  else 20

/-- Classify every `.contrib o amt` event in `allThreadsR N K slots`. -/
theorem classify_contrib (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K)
    {t : Fin (allThreadsR N K slots).size} {idx o amt : Nat} {n : ℤ} {rk : Nat}
    (hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? = some (.contrib o amt, n, rk)) :
    (o = oBar0 ∧ n = 0 ∧ rk = 50) ∨
    (∃ w < 16, o = oWarp w ∧
      ((n = 0 ∧ rk = 20) ∨ (n = 1 ∧ rk = 60) ∨
       ∃ i < N, ∃ k < K i, ∃ d < 8,
         n = ((2 + 8 * (prefixSum K i + k) + d : Nat) : ℤ) ∧ rk = kvRank K i k + 80 + 2 * d)) ∨
    (o = oWarp 16 ∧
      ((n = 0 ∧ rk = 10) ∨ (n = 1 ∧ rk = 20) ∨ (n = 2 ∧ rk = 30) ∨
       (n = 3 ∧ rk = 60) ∨ (n = 4 ∧ rk = 80))) ∨
    (∃ w, 17 ≤ w ∧ w < 20 ∧ o = oWarp w ∧ n = 0 ∧ rk = 20) ∨
    (∃ wg < 4, ∃ i < N, ∃ k < K i, o = oWg wg (prefixSum K i + k) ∧ n = 0 ∧ rk = kvRank K i k + 60) ∨
    (0 < N ∧ o = oCopySlot slots.q0A ∧ n = 0 ∧ rk = 70) ∨
    (0 < N ∧ o = oCopySlot slots.q0B ∧ n = 0 ∧ rk = 71) ∨
    (∃ i, i + 1 < N ∧ o = oCopySlot (slots.qA i) ∧ n = 0 ∧ rk = outerRank K i + 20) ∨
    (∃ i, i + 1 < N ∧ o = oCopySlot (slots.qB i) ∧ n = 0 ∧ rk = outerRank K i + 21) ∨
    (∃ i < N, ∃ k < K i, o = oCopySlot (slots.kvA i k) ∧ n = 0 ∧ rk = kvRank K i k + 20) ∨
    (∃ i < N, ∃ k < K i, o = oCopySlot (slots.kvB i k) ∧ n = 0 ∧ rk = kvRank K i k + 21) ∨
    (0 < N ∧ o = oQFull 0 ∧ n = 0 ∧ rk ≤ 76) ∨
    (∃ i, i + 1 < N ∧ o = oQFull ((i + 1) % 3) ∧ n = (((i + 1) / 3 : Nat) : ℤ) ∧ rk ≤ outerRank K i + 26) ∨
    (∃ i < N, o = oQEmpty (i % 3) ∧ n = ((i / 3 : Nat) : ℤ) ∧ rk = outerRank K i + 200 + 1000 * K i + 10) ∨
    (∃ i < N, ∃ k < K i, o = oKVFull ((prefixSum K i + k) % 3) ∧
      n = (((prefixSum K i + k) / 3 : Nat) : ℤ) ∧ rk ≤ kvRank K i k + 26) ∨
    (∃ i < N, ∃ k < K i, o = oKVEmpty ((prefixSum K i + k) % 3) ∧
      n = (((prefixSum K i + k) / 3 : Nat) : ℤ) ∧ rk = kvRank K i k + 70) := by
  have hmem : (SyncAct.contrib o amt, n, rk) ∈ (allThreadsR N K slots)[t.1]'t.2 := List.mem_of_getElem? hx
  by_cases hcta : t.1 < 640
  · rw [allThreadsR_cta hcta] at hmem
    unfold ctaProgR at hmem
    split_ifs at hmem with h512 h512eq h544
    · unfold mathProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm
      · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · cases h
      · cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
      · cases h
      · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
      · cases h
      · rcases List.mem_flatMap.mp hfm with ⟨i, hiR, hi⟩
        have hiN := List.mem_range.mp hiR
        unfold mathOuter at hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (h | hfm2) | h
        · cases h
        · rcases List.mem_flatMap.mp hfm2 with ⟨k, hkR, hk⟩
          have hkK := List.mem_range.mp hkR
          unfold mathInner mkWarpSync at hk
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
            (h | h)) | (h | h)) | (h | h)) | (h | h)
          · cases h
          · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t.1 / 128, by omega, i, hiN, k, hkK, rfl, rfl, rfl⟩))))
          · cases h
          · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hiN, k, hkK, rfl, rfl, rfl⟩))))))))))))))
          · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 0, by decide, rfl, by omega⟩)⟩)
          · cases h
          · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 1, by decide, rfl, by omega⟩)⟩)
          · cases h
          · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 2, by decide, rfl, by omega⟩)⟩)
          · cases h
          · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 3, by decide, rfl, by omega⟩)⟩)
          · cases h
          · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 4, by decide, rfl, by omega⟩)⟩)
          · cases h
          · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 5, by decide, rfl, by omega⟩)⟩)
          · cases h
          · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 6, by decide, rfl, by omega⟩)⟩)
          · cases h
          · cases h; exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 7, by decide, rfl, by omega⟩)⟩)
          · cases h
        · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, rfl, rfl, rfl⟩)))))))))))))
    · unfold tmaLeaderProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
      · cases h
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
      · cases h
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
      · cases h
      · cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
      · cases h
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
      · cases h
      · split_ifs at hq0 with hN
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h | h
          · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, rfl, rfl, rfl⟩)))))
          · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, rfl, rfl, rfl⟩))))))
          · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, rfl, rfl, by decide⟩)))))))))))
        · cases hq0
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))
      · cases h
      · rcases List.mem_flatMap.mp hfm with ⟨i, hiR, hi⟩
        have hiN := List.mem_range.mp hiR
        unfold tmaOuter at hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (h | hq) | hfm2
        · cases h
        · split_ifs at hq with hi1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h | h
            · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, rfl, rfl, rfl⟩)))))))
            · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, rfl, rfl, rfl⟩))))))))
            · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, rfl, rfl, by omega⟩))))))))))))
          · cases hq
        · rcases List.mem_flatMap.mp hfm2 with ⟨k, hkR, hk⟩
          have hkK := List.mem_range.mp hkR
          unfold tmaInner at hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with h | h | h | h
          · cases h
          · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, k, hkK, rfl, rfl, rfl⟩)))))))))
          · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, k, hkK, rfl, rfl, rfl⟩))))))))))
          · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, k, hkK, rfl, rfl, by omega⟩))))))))))))))
    · unfold tma0FollowProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h)
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
      · cases h
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
      · cases h
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
      · cases h
      · cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
      · cases h
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
      · cases h
      · cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))
      · cases h
    · unfold tmaOtherProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h | h) | (h | h)
      · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t.1 / 32, by omega, by omega, rfl, rfl, rfl⟩)))
      · cases h
      · cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
      · cases h
  · have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
      have hge : ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 := by simp; omega
      have heq : (allThreadsR N K slots)[t.1]'t.2 =
          (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
        unfold allThreadsR; simp [List.getElem_append_right hge]
      rw [heq]; exact List.getElem_mem _
    unfold allCopies at hcp
    rcases List.mem_append.mp hcp with hq0 | hfm
    · split_ifs at hq0 with hN
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
        rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> cases h1)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, rfl, rfl, by decide⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, rfl, rfl, by decide⟩)))))))))))
      · cases hq0
    · rcases List.mem_flatMap.mp hfm with ⟨i, hiR, hi⟩
      have hiN := List.mem_range.mp hiR
      unfold outerCopies at hi
      rcases List.mem_append.mp hi with hq | hkv
      · split_ifs at hq with hi1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> cases h1)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, rfl, rfl, by omega⟩))))))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, rfl, rfl, by omega⟩))))))))))))
        · cases hq
      · rcases List.mem_flatMap.mp hkv with ⟨k, hkR, hk⟩
        have hkK := List.mem_range.mp hkR
        unfold kvCopies at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> cases h1)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, k, hkK, rfl, rfl, by omega⟩))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, k, hkK, rfl, rfl, by omega⟩))))))))))))))

theorem mqa2_exact (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (mqa2Model N K slots).Exact (mqa2Plan N K slots) := by
  refine ⟨mqa2Need_pos, ?_, ?_, ?_⟩
  · intro o e hc
    rcases e with ⟨t, idx⟩
    simp only [mqa2Model, mqa2Plan, SyncModel.contribObj?, SyncModel.amount, SyncModel.actAt,
      SyncModel.act, List.getElem?_map] at hc ⊢
    cases hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? with
    | none => simp [hx] at hc
    | some x =>
      rcases x with ⟨act, n, rk⟩
      cases act with
      | waitParity _ _ => simp [hx] at hc
      | waitRound _ => simp [hx] at hc
      | contrib o' amt =>
        simp only [hx, Option.map_some, Option.some.injEq] at hc ⊢
        subst hc
        refine ⟨contrib_amount_pos N K slots hx, ?_⟩
        rcases classify_contrib N K slots hx with
          ⟨rfl, rfl, _⟩ |
          ⟨w, hw16, rfl, hcases⟩ |
          ⟨rfl, hcases⟩ |
          ⟨w, hw17, hw20, rfl, rfl, _⟩ |
          ⟨wg, hwg, i, hi, k, hk, rfl, rfl, _⟩ |
          ⟨hN, rfl, rfl, _⟩ |
          ⟨hN, rfl, rfl, _⟩ |
          ⟨i, hi1, rfl, rfl, _⟩ |
          ⟨i, hi1, rfl, rfl, _⟩ |
          ⟨i, hi, k, hk, rfl, rfl, _⟩ |
          ⟨i, hi, k, hk, rfl, rfl, _⟩ |
          ⟨hN, rfl, rfl, _⟩ |
          ⟨i, hi1, rfl, rfl, _⟩ |
          ⟨i, hi, rfl, rfl, _⟩ |
          ⟨i, hi, k, hk, rfl, rfl, _⟩ |
          ⟨i, hi, k, hk, rfl, rfl, _⟩
        · rw [mqa2Phases_bar0]; omega
        · rw [mqa2Phases_warp]; simp only [hw16, ↓reduceIte]
          rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, hi, k, hk, d, hd, rfl, _⟩
          · omega
          · omega
          · have := prefixSum_add_lt hi hk; omega
        · rw [mqa2Phases_warp]; simp only [show ¬(16 < 16) by decide, beq_self_eq_true, ↓reduceIte]
          rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        · rw [mqa2Phases_warp]; split_ifs <;> omega
        · rw [mqa2Phases_wg N K slots hwg (prefixSum_add_lt hi hk)]; omega
        · rw [mqa2Phases_copySlot, slots.tag_q0A]; simp [hN]
        · rw [mqa2Phases_copySlot, slots.tag_q0B]; simp [hN]
        · rw [mqa2Phases_copySlot, slots.tag_qA i (by omega)]; simp [hi1]
        · rw [mqa2Phases_copySlot, slots.tag_qB i (by omega)]; simp [hi1]
        · rw [mqa2Phases_copySlot, slots.tag_kvA i hi k hk]; simp [hi, hk]
        · rw [mqa2Phases_copySlot, slots.tag_kvB i hi k hk]; simp [hi, hk]
        · rw [mqa2Phases_qFull N K slots (by decide)]; omega
        · rw [mqa2Phases_qFull N K slots (Nat.mod_lt _ (by decide))]
          have : (i + 1) / 3 < stagePhases N ((i + 1) % 3) :=
            (stagePhases_iff (Nat.mod_lt _ (by decide))).mpr (by omega)
          omega
        · rw [mqa2Phases_qEmpty N K slots (Nat.mod_lt _ (by decide))]
          have : i / 3 < stagePhases N (i % 3) :=
            (stagePhases_iff (Nat.mod_lt _ (by decide))).mpr (by omega)
          omega
        · rw [mqa2Phases_kvFull N K slots (Nat.mod_lt _ (by decide))]
          have hg := prefixSum_add_lt hi hk
          have : (prefixSum K i + k) / 3 < stagePhases (prefixSum K N) ((prefixSum K i + k) % 3) :=
            (stagePhases_iff (Nat.mod_lt _ (by decide))).mpr (by omega)
          omega
        · rw [mqa2Phases_kvEmpty N K slots (Nat.mod_lt _ (by decide))]
          have hg := prefixSum_add_lt hi hk
          have : (prefixSum K i + k) / 3 < stagePhases (prefixSum K N) ((prefixSum K i + k) % 3) :=
            (stagePhases_iff (Nat.mod_lt _ (by decide))).mpr (by omega)
          omega
  · intro o J hJ
    change J < mqa2Phases N K slots o at hJ
    rw [finset_sum_eq_threadsContribSum, threadsContribSum_total N K slots o J, if_pos hJ]; rfl
  · intro o
    rw [finset_sum_eq_threadsContribSum]
    change threadsContribSum o ((mqa2Phases N K slots o : Nat) : ℤ) (allThreadsR N K slots).toList <
      mqa2Need o (mqa2Phases N K slots o)
    rw [threadsContribSum_total N K slots o (mqa2Phases N K slots o), if_neg (Nat.lt_irrefl _)]
    exact mqa2Need_pos o _

/-- Classify every wait event (`waitParity o p` or `waitRound o`) in `allThreadsR N K slots`. -/
theorem classify_wait (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K)
    {t : Fin (allThreadsR N K slots).size} {idx o : Nat} {act : SyncAct} {n : ℤ} {rk : Nat}
    (hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? = some (act, n, rk))
    (hw : (∃ p, act = .waitParity o p) ∨ act = .waitRound o) :
    (o = oBar0 ∧ n = 0 ∧ rk = 51) ∨
    (∃ w < 16, o = oWarp w ∧
      ((n = 0 ∧ rk = 21) ∨ (n = 1 ∧ rk = 61) ∨
       ∃ i < N, ∃ k < K i, ∃ d < 8,
         n = ((2 + 8 * (prefixSum K i + k) + d : Nat) : ℤ) ∧ rk = kvRank K i k + 81 + 2 * d)) ∨
    (o = oWarp 16 ∧
      ((n = 0 ∧ rk = 11) ∨ (n = 1 ∧ rk = 21) ∨ (n = 2 ∧ rk = 31) ∨
       (n = 3 ∧ rk = 61) ∨ (n = 4 ∧ rk = 81))) ∨
    (∃ w, 17 ≤ w ∧ w < 20 ∧ o = oWarp w ∧ n = 0 ∧ rk = 21) ∨
    (∃ wg < 4, ∃ i < N, ∃ k < K i, o = oWg wg (prefixSum K i + k) ∧ n = 0 ∧ rk = kvRank K i k + 61) ∨
    (0 < N ∧ o = oCopySlot slots.q0A ∧ n = 0 ∧ rk = 73) ∨
    (0 < N ∧ o = oCopySlot slots.q0B ∧ n = 0 ∧ rk = 74) ∨
    (∃ i, i + 1 < N ∧ o = oCopySlot (slots.qA i) ∧ n = 0 ∧ rk = outerRank K i + 23) ∨
    (∃ i, i + 1 < N ∧ o = oCopySlot (slots.qB i) ∧ n = 0 ∧ rk = outerRank K i + 24) ∨
    (∃ i < N, ∃ k < K i, o = oCopySlot (slots.kvA i k) ∧ n = 0 ∧ rk = kvRank K i k + 23) ∨
    (∃ i < N, ∃ k < K i, o = oCopySlot (slots.kvB i k) ∧ n = 0 ∧ rk = kvRank K i k + 24) ∨
    (∃ i < N, o = oQFull (i % 3) ∧ n = ((i / 3 : Nat) : ℤ) ∧ rk = outerRank K i + 100) ∨
    (∃ i < N, o = oQEmpty ((i + 1) % 3) ∧ n = (((i + 1) / 3 : Nat) : ℤ) - 1 ∧ rk = outerRank K i + 10) ∨
    (∃ i < N, ∃ k < K i, o = oKVFull ((prefixSum K i + k) % 3) ∧
      n = (((prefixSum K i + k) / 3 : Nat) : ℤ) ∧ rk = kvRank K i k + 50) ∨
    (∃ i < N, ∃ k < K i, o = oKVEmpty ((prefixSum K i + k) % 3) ∧
      n = (((prefixSum K i + k) / 3 : Nat) : ℤ) - 1 ∧ rk = kvRank K i k + 10) := by
  have hmem : (act, n, rk) ∈ (allThreadsR N K slots)[t.1]'t.2 := List.mem_of_getElem? hx
  have hnc : ∀ o' a, act ≠ .contrib o' a := by
    intro o' a h; rcases hw with ⟨p, h1⟩ | h1 <;> (rw [h] at h1; cases h1)
  have hwp : ∀ o' p, act = .waitParity o' p → o = o' := by
    intro o' p h; rcases hw with ⟨_, h1⟩ | h1 <;> (rw [h] at h1; cases h1; try rfl)
  have hwr : ∀ o', act = .waitRound o' → o = o' := by
    intro o' h; rcases hw with ⟨_, h1⟩ | h1 <;> (rw [h] at h1; cases h1; try rfl)
  by_cases hcta : t.1 < 640
  · rw [allThreadsR_cta hcta] at hmem
    unfold ctaProgR at hmem
    split_ifs at hmem with h512 h512eq h544
    · unfold mathProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
        exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
        exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
      · rcases List.mem_flatMap.mp hfm with ⟨i, hiR, hi⟩
        have hiN := List.mem_range.mp hiR
        unfold mathOuter at hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (h | hfm2) | h
        · have ho := hwp _ _ (congrArg Prod.fst h); subst ho; cases h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, rfl, rfl, rfl⟩)))))))))))
        · rcases List.mem_flatMap.mp hfm2 with ⟨k, hkR, hk⟩
          have hkK := List.mem_range.mp hkR
          unfold mathInner mkWarpSync at hk
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
            (h | h)) | (h | h)) | (h | h)) | (h | h)
          · have ho := hwp _ _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, k, hkK, rfl, rfl, rfl⟩)))))))))))))
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwp _ _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t.1 / 128, by omega, i, hiN, k, hkK, rfl, rfl, rfl⟩))))
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 0, by decide, rfl, by omega⟩)⟩)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 1, by decide, rfl, by omega⟩)⟩)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 2, by decide, rfl, by omega⟩)⟩)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 3, by decide, rfl, by omega⟩)⟩)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 4, by decide, rfl, by omega⟩)⟩)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 5, by decide, rfl, by omega⟩)⟩)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 6, by decide, rfl, by omega⟩)⟩)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inl ⟨t.1 / 32, by omega, rfl, Or.inr (Or.inr ⟨i, hiN, k, hkK, 7, by decide, rfl, by omega⟩)⟩)
        · exact absurd (congrArg Prod.fst h) (hnc _ _)
    · unfold tmaLeaderProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h | h <;> exact absurd (congrArg Prod.fst h) (hnc _ _)
        · cases hq0
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))
      · rcases List.mem_flatMap.mp hfm with ⟨i, hiR, hi⟩
        have hiN := List.mem_range.mp hiR
        unfold tmaOuter at hi
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (h | hq) | hfm2
        · have ho := hwp _ _ (congrArg Prod.fst h); subst ho; cases h
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, rfl, rfl, rfl⟩))))))))))))
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h | h <;> exact absurd (congrArg Prod.fst h) (hnc _ _)
          · cases hq
        · rcases List.mem_flatMap.mp hfm2 with ⟨k, hkR, hk⟩
          have hkK := List.mem_range.mp hkR
          unfold tmaInner at hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with h | h | h | h
          · have ho := hwp _ _ (congrArg Prod.fst h); subst ho; cases h
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hiN, k, hkK, rfl, rfl, rfl⟩)))))))))))))
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
          · exact absurd (congrArg Prod.fst h) (hnc _ _)
    · unfold tma0FollowProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h)
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩))
    · unfold tmaOtherProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h | h) | (h | h)
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t.1 / 32, by omega, by omega, rfl, rfl, rfl⟩)))
      · exact absurd (congrArg Prod.fst h) (hnc _ _)
      · have ho := hwr _ (congrArg Prod.fst h); subst ho; cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
      have hge : ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 := by simp; omega
      have heq : (allThreadsR N K slots)[t.1]'t.2 =
          (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
        unfold allThreadsR; simp [List.getElem_append_right hge]
      rw [heq]; exact List.getElem_mem _
    unfold allCopies at hcp
    rcases List.mem_append.mp hcp with hq0 | hfm
    · split_ifs at hq0 with hN
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
        rcases hq0 with h | h
        · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
          · have ho := hwp _ _ (congrArg Prod.fst h1); subst ho; cases h1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, rfl, rfl, rfl⟩)))))
          · exact absurd (congrArg Prod.fst h1) (hnc _ _)
        · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
          · have ho := hwp _ _ (congrArg Prod.fst h1); subst ho; cases h1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hN, rfl, rfl, rfl⟩))))))
          · exact absurd (congrArg Prod.fst h1) (hnc _ _)
      · cases hq0
    · rcases List.mem_flatMap.mp hfm with ⟨i, hiR, hi⟩
      have hiN := List.mem_range.mp hiR
      unfold outerCopies at hi
      rcases List.mem_append.mp hi with hq | hkv
      · split_ifs at hq with hi1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with h | h
          · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
            · have ho := hwp _ _ (congrArg Prod.fst h1); subst ho; cases h1
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, rfl, rfl, rfl⟩)))))))
            · exact absurd (congrArg Prod.fst h1) (hnc _ _)
          · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
            · have ho := hwp _ _ (congrArg Prod.fst h1); subst ho; cases h1
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi1, rfl, rfl, rfl⟩))))))))
            · exact absurd (congrArg Prod.fst h1) (hnc _ _)
        · cases hq
      · rcases List.mem_flatMap.mp hkv with ⟨k, hkR, hk⟩
        have hkK := List.mem_range.mp hkR
        unfold kvCopies at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with h | h
        · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
          · have ho := hwp _ _ (congrArg Prod.fst h1); subst ho; cases h1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, k, hkK, rfl, rfl, rfl⟩)))))))))
          · exact absurd (congrArg Prod.fst h1) (hnc _ _)
        · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
          · have ho := hwp _ _ (congrArg Prod.fst h1); subst ho; cases h1
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hiN, k, hkK, rfl, rfl, rfl⟩))))))))))
          · exact absurd (congrArg Prod.fst h1) (hnc _ _)

theorem mqa2_enough (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (mqa2Model N K slots).Enough (mqa2Plan N K slots) := by
  intro o e hw
  rcases e with ⟨t, idx⟩
  simp only [mqa2Model, mqa2Plan, SyncModel.waitObj?, SyncModel.actAt, SyncModel.act,
    List.getElem?_map] at hw ⊢
  cases hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? with
  | none => simp [hx] at hw
  | some x =>
    rcases x with ⟨act, n, rk⟩
    simp only [hx] at hw ⊢
    have hact : (∃ p, act = .waitParity o p) ∨ act = .waitRound o := by
      cases act with
      | contrib _ _ => simp at hw
      | waitParity o' p => simp at hw; subst hw; exact Or.inl ⟨p, rfl⟩
      | waitRound o' => simp at hw; subst hw; exact Or.inr rfl
    rcases classify_wait N K slots hx hact with
      ⟨rfl, rfl, _⟩ |
      ⟨w, hw16, rfl, hcases⟩ |
      ⟨rfl, hcases⟩ |
      ⟨w, hw17, hw20, rfl, rfl, _⟩ |
      ⟨wg, hwg, i, hi, k, hk, rfl, rfl, _⟩ |
      ⟨hN, rfl, rfl, _⟩ |
      ⟨hN, rfl, rfl, _⟩ |
      ⟨i, hi1, rfl, rfl, _⟩ |
      ⟨i, hi1, rfl, rfl, _⟩ |
      ⟨i, hi, k, hk, rfl, rfl, _⟩ |
      ⟨i, hi, k, hk, rfl, rfl, _⟩ |
      ⟨i, hi, rfl, rfl, _⟩ |
      ⟨i, hi, rfl, rfl, _⟩ |
      ⟨i, hi, k, hk, rfl, rfl, _⟩ |
      ⟨i, hi, k, hk, rfl, rfl, _⟩
    · rw [mqa2Phases_bar0]; omega
    · rw [mqa2Phases_warp]; simp only [hw16, ↓reduceIte]
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨i, hi, k, hk, d, hd, rfl, _⟩
      · omega
      · omega
      · have hg := prefixSum_add_lt hi hk; omega
    · rw [mqa2Phases_warp]; simp only [show ¬(16 < 16) by decide, beq_self_eq_true, ↓reduceIte]
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · rw [mqa2Phases_warp]; split_ifs <;> omega
    · rw [mqa2Phases_wg N K slots hwg (prefixSum_add_lt hi hk)]; omega
    · rw [mqa2Phases_copySlot, slots.tag_q0A]; simp [hN]
    · rw [mqa2Phases_copySlot, slots.tag_q0B]; simp [hN]
    · rw [mqa2Phases_copySlot, slots.tag_qA i (by omega)]; simp [hi1]
    · rw [mqa2Phases_copySlot, slots.tag_qB i (by omega)]; simp [hi1]
    · rw [mqa2Phases_copySlot, slots.tag_kvA i hi k hk]; simp [hi, hk]
    · rw [mqa2Phases_copySlot, slots.tag_kvB i hi k hk]; simp [hi, hk]
    · rw [mqa2Phases_qFull N K slots (Nat.mod_lt i (by decide))]
      have : i / 3 < stagePhases N (i % 3) := (stagePhases_iff (Nat.mod_lt i (by decide))).mpr (by omega)
      omega
    · rw [mqa2Phases_qEmpty N K slots (Nat.mod_lt (i + 1) (by decide))]
      by_cases h0 : (i + 1) / 3 = 0
      · rw [h0]; omega
      · have : (i + 1) / 3 - 1 < stagePhases N ((i + 1) % 3) :=
          (stagePhases_iff (Nat.mod_lt (i + 1) (by decide))).mpr (by omega)
        omega
    · rw [mqa2Phases_kvFull N K slots (Nat.mod_lt _ (by decide))]
      have hg := prefixSum_add_lt hi hk
      have : (prefixSum K i + k) / 3 < stagePhases (prefixSum K N) ((prefixSum K i + k) % 3) :=
        (stagePhases_iff (Nat.mod_lt _ (by decide))).mpr (by omega)
      omega
    · rw [mqa2Phases_kvEmpty N K slots (Nat.mod_lt _ (by decide))]
      have hg := prefixSum_add_lt hi hk
      by_cases h0 : (prefixSum K i + k) / 3 = 0
      · rw [h0]; omega
      · have : (prefixSum K i + k) / 3 - 1 < stagePhases (prefixSum K N) ((prefixSum K i + k) % 3) :=
          (stagePhases_iff (Nat.mod_lt _ (by decide))).mpr (by omega)
        omega

theorem mqa2_noCircularWait (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (mqa2Model N K slots).NoCircularWait (mqa2Plan N K slots) := by
  refine ⟨mqa2Rank N K slots, ?_⟩
  intro a b hedge
  cases hedge with
  | @prog t i hjlen =>
    simp only [mqa2Model, List.length_map] at hjlen
    have hilen : i < ((allThreadsR N K slots)[t.1]'t.2).length := Nat.lt_trans (Nat.lt_succ_self i) hjlen
    have ha : ((allThreadsR N K slots)[t.1]'t.2)[i]? = some ((allThreadsR N K slots)[t.1]'t.2)[i] :=
      List.getElem?_eq_getElem hilen
    have hb : ((allThreadsR N K slots)[t.1]'t.2)[i + 1]? = some ((allThreadsR N K slots)[t.1]'t.2)[i + 1] :=
      List.getElem?_eq_getElem hjlen
    unfold mqa2Rank
    rw [ha, hb]
    exact allThreadsR_strictRank N K slots t i (i + 1) _ _ (Nat.lt_succ_self i) ha hb
  | @phase a b o hc hw hnm =>
    rcases a with ⟨ta, ia⟩
    rcases b with ⟨tb, ib⟩
    simp only [mqa2Model, mqa2Plan, SyncModel.contribObj?, SyncModel.waitObj?, SyncModel.actAt,
      SyncModel.act, List.getElem?_map] at hc hw hnm
    cases hxa : ((allThreadsR N K slots)[ta.1]'ta.2)[ia]? with
    | none => simp [hxa] at hc
    | some xa =>
      cases hxb : ((allThreadsR N K slots)[tb.1]'tb.2)[ib]? with
      | none => simp [hxb] at hw
      | some xb =>
        rcases xa with ⟨acta, na, rka⟩
        rcases xb with ⟨actb, nb, rkb⟩
        simp only [hxa, hxb] at hc hw hnm
        have hca : ∃ amt, acta = .contrib o amt := by
          cases acta with
          | contrib o' amt => simp at hc; subst hc; exact ⟨amt, rfl⟩
          | waitParity _ _ => simp at hc
          | waitRound _ => simp at hc
        obtain ⟨amt, rfl⟩ := hca
        have hwb : (∃ p, actb = .waitParity o p) ∨ actb = .waitRound o := by
          cases actb with
          | contrib _ _ => simp at hw
          | waitParity o' p => simp at hw; subst hw; exact Or.inl ⟨p, rfl⟩
          | waitRound o' => simp at hw; subst hw; exact Or.inr rfl
        unfold mqa2Rank; rw [hxa, hxb]; dsimp only
        have hC := classify_contrib N K slots hxa
        have hW := classify_wait N K slots hxb hwb
        -- Eliminate impossible cross-class pairings by `o % 5`!
        have hmod_bar := oBar0_mod5
        have hmod_w := oWarp_mod5
        have hmod_wg := oWg_mod5
        have hmod_cp := oCopySlot_mod5
        have hmod_qf := oQFull_mod5
        have hmod_qe := oQEmpty_mod5
        have hmod_kf := oKVFull_mod5
        have hmod_ke := oKVEmpty_mod5
        -- Helper: extract copy slot tag contradiction
        rcases hC with
          ⟨ho, hna, hrka⟩ |
          ⟨w1, hw1, ho, h1⟩ |
          ⟨ho, h1⟩ |
          ⟨w1, hw1a, hw1b, ho, hna, hrka⟩ |
          ⟨wg1, hwg1, i1, hi1, k1, hk1, ho, hna, hrka⟩ |
          ⟨hN1, ho, hna, hrka⟩ |
          ⟨hN1, ho, hna, hrka⟩ |
          ⟨i1, hi1, ho, hna, hrka⟩ |
          ⟨i1, hi1, ho, hna, hrka⟩ |
          ⟨i1, hi1, k1, hk1, ho, hna, hrka⟩ |
          ⟨i1, hi1, k1, hk1, ho, hna, hrka⟩ |
          ⟨hN1, ho, hna, hrka⟩ |
          ⟨i1, hi1, ho, hna, hrka⟩ |
          ⟨i1, hi1, ho, hna, hrka⟩ |
          ⟨i1, hi1, k1, hk1, ho, hna, hrka⟩ |
          ⟨i1, hi1, k1, hk1, ho, hna, hrka⟩ <;>
        rcases hW with
          ⟨ho2, hnb, hrkb⟩ |
          ⟨w2, hw2, ho2, h2⟩ |
          ⟨ho2, h2⟩ |
          ⟨w2, hw2a, hw2b, ho2, hnb, hrkb⟩ |
          ⟨wg2, hwg2, i2, hi2, k2, hk2, ho2, hnb, hrkb⟩ |
          ⟨hN2, ho2, hnb, hrkb⟩ |
          ⟨hN2, ho2, hnb, hrkb⟩ |
          ⟨i2, hi2, ho2, hnb, hrkb⟩ |
          ⟨i2, hi2, ho2, hnb, hrkb⟩ |
          ⟨i2, hi2, k2, hk2, ho2, hnb, hrkb⟩ |
          ⟨i2, hi2, k2, hk2, ho2, hnb, hrkb⟩ |
          ⟨i2, hi2, ho2, hnb, hrkb⟩ |
          ⟨i2, hi2, ho2, hnb, hrkb⟩ |
          ⟨i2, hi2, k2, hk2, ho2, hnb, hrkb⟩ |
          ⟨i2, hi2, k2, hk2, ho2, hnb, hrkb⟩ <;>
        -- First dismiss all cross-mod-5 pairs
        try (exfalso; rw [ho] at ho2; have := congrArg (· % 5) ho2; simp only [hmod_bar, hmod_w, hmod_wg, hmod_cp, hmod_qf, hmod_qe, hmod_kf, hmod_ke] at this; omega)
        -- Remaining same-mod-5 pairs:
        -- 1. oBar0
        · omega
        -- 2. oWarp (< 16) vs oWarp (< 16, 16, 17..19)
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i1, hi1, k1, hk1, d1, hd1, rfl, rfl⟩ <;>
          rcases h2 with ⟨hnb, rfl⟩ | ⟨hnb, rfl⟩ | ⟨i2, hi2, k2, hk2, d2, hd2, hnb, rfl⟩ <;>
          try omega
          · have hgEq : prefixSum K i1 + k1 = prefixSum K i2 + k2 := by omega
            have hdEq : d1 = d2 := by omega
            obtain ⟨rfl, rfl⟩ := prefixSum_inj hk1 hk2 hgEq
            omega
        · exfalso; rw [ho] at ho2; have := oWarp_inj ho2; omega
        · exfalso; rw [ho] at ho2; have := oWarp_inj ho2; omega
        -- 3. oWarp 16 vs oWarp (< 16, 16, 17..19)
        · exfalso; rw [ho] at ho2; have := oWarp_inj ho2; omega
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h2 with ⟨hnb, rfl⟩ | ⟨hnb, rfl⟩ | ⟨hnb, rfl⟩ | ⟨hnb, rfl⟩ | ⟨hnb, rfl⟩ <;> omega
        · exfalso; rw [ho] at ho2; have := oWarp_inj ho2; omega
        -- 4. oWarp (17..19) vs oWarp (< 16, 16, 17..19)
        · exfalso; rw [ho] at ho2; have := oWarp_inj ho2; omega
        · exfalso; rw [ho] at ho2; have := oWarp_inj ho2; omega
        · omega
        -- 5. oWg vs oWg
        · rw [ho] at ho2
          obtain ⟨_, hgEq⟩ := oWg_inj ho2
          obtain ⟨rfl, rfl⟩ := prefixSum_inj hk1 hk2 hgEq
          omega
        -- 6..11. oCopySlot (6 × 6 = 36 cases, handled uniformly by `slots.tagOf`!)
        all_goals
          try (
            rw [ho] at ho2
            have hsl := oCopySlot_inj ho2
            have htg := congrArg slots.tagOf hsl
            try rw [slots.tag_q0A] at htg
            try rw [slots.tag_q0B] at htg
            try rw [slots.tag_qA _ (by omega)] at htg
            try rw [slots.tag_qA _ (by omega)] at htg
            try rw [slots.tag_qB _ (by omega)] at htg
            try rw [slots.tag_qB _ (by omega)] at htg
            try rw [slots.tag_kvA _ (by omega) _ (by omega)] at htg
            try rw [slots.tag_kvA _ (by omega) _ (by omega)] at htg
            try rw [slots.tag_kvB _ (by omega) _ (by omega)] at htg
            try rw [slots.tag_kvB _ (by omega) _ (by omega)] at htg
            injection htg with htg
            cases htg <;> omega)
        -- 12..15. mbarrier pairs (QFull, QEmpty, KVFull, KVEmpty)
        -- QFull(0) vs QFull/QEmpty/KVFull/KVEmpty
        · rw [ho] at ho2
          have hs := oQFull_inj ho2
          have hi2z : i2 = 0 := by omega
          subst hi2z; rw [hrkb]; unfold outerRank; omega
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_qe (by decide) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_kf (by decide) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_ke (by decide) (Nat.mod_lt _ (by decide)) ho2
        -- QFull(i1+1) vs QFull/QEmpty/KVFull/KVEmpty
        · rw [ho] at ho2
          have hs := oQFull_inj ho2
          have heq : i1 + 1 = i2 := by omega
          subst heq
          have hstep := outerRank_succ K i1
          omega
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_qe (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        -- QEmpty(i1) vs QFull/QEmpty/KVFull/KVEmpty
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qf_qe (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · rw [ho] at ho2
          have hs := oQEmpty_inj ho2
          have hi_eq : i1 + 2 = i2 := by omega
          have h1 := outerRank_succ K i1
          have h2 := outerRank_mono K (show i1 + 1 ≤ i2 by omega)
          omega
        · exfalso; rw [ho] at ho2; exact mbar_disj_qe_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qe_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        -- KVFull(i1, k1) vs QFull/QEmpty/KVFull/KVEmpty
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qe_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · rw [ho] at ho2
          have hs := oKVFull_inj ho2
          have hgEq : prefixSum K i1 + k1 = prefixSum K i2 + k2 := by omega
          obtain ⟨rfl, rfl⟩ := prefixSum_inj hk1 hk2 hgEq
          omega
        · exfalso; rw [ho] at ho2; exact mbar_disj_kf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        -- KVEmpty(i1, k1) vs QFull/QEmpty/KVFull/KVEmpty
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qe_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · exfalso; rw [ho] at ho2; exact (mbar_disj_kf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · rw [ho] at ho2
          have hs := oKVEmpty_inj ho2
          have hgEq : prefixSum K i1 + k1 + 3 = prefixSum K i2 + k2 := by omega
          have hi_le : i1 ≤ i2 := pair_le_of_prefixSum_le hk2 (show prefixSum K i1 + k1 ≤ prefixSum K i2 + k2 by omega)
          rw [hrka, hrkb, kvRank_eq, kvRank_eq]
          omega

/-! ## 8. Event Membership Lookup & `Before` Chain Helpers -/

theorem mem_mathProg_waitQ {N : Nat} {K : Nat → Nat} {wg w i : Nat} (hi : i < N) :
    (.waitParity (oQFull (i % 3)) (parNat ((i / 3 : Nat) : ℤ)), ((i / 3 : Nat) : ℤ), outerRank K i + 100) ∈
      mathProg N K wg w := by
  unfold mathProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp [mathOuter]

theorem mem_mathProg_arrQ {N : Nat} {K : Nat → Nat} {wg w i : Nat} (hi : i < N) :
    (.contrib (oQEmpty (i % 3)) 1, ((i / 3 : Nat) : ℤ), outerRank K i + 200 + 1000 * K i + 10) ∈
      mathProg N K wg w := by
  unfold mathProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp [mathOuter]

theorem mem_mathProg_waitKV {N : Nat} {K : Nat → Nat} {wg w i k : Nat} (hi : i < N) (hk : k < K i) :
    (.waitParity (oKVFull ((prefixSum K i + k) % 3)) (parNat (((prefixSum K i + k) / 3 : Nat) : ℤ)),
      (((prefixSum K i + k) / 3 : Nat) : ℤ), kvRank K i k + 50) ∈
      mathProg N K wg w := by
  unfold mathProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold mathOuter; apply List.mem_append_left; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  simp [mathInner]

theorem mem_mathProg_arrKV {N : Nat} {K : Nat → Nat} {wg w i k : Nat} (hi : i < N) (hk : k < K i) :
    (.contrib (oKVEmpty ((prefixSum K i + k) % 3)) 1,
      (((prefixSum K i + k) / 3 : Nat) : ℤ), kvRank K i k + 70) ∈
      mathProg N K wg w := by
  unfold mathProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold mathOuter; apply List.mem_append_left; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  simp [mathInner]

theorem mem_tmaLeader_waitQ {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {i : Nat} (hi : i < N) :
    (.waitParity (oQEmpty ((i + 1) % 3)) (parNat ((((i + 1) / 3 : Nat) : ℤ) - 1)),
      (((i + 1) / 3 : Nat) : ℤ) - 1, outerRank K i + 10) ∈
      tmaLeaderProg N K slots := by
  unfold tmaLeaderProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp [tmaOuter]

theorem mem_tmaLeader_arrQ {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {i : Nat} (hi1 : i + 1 < N) :
    (.contrib (oQFull ((i + 1) % 3)) 1, (((i + 1) / 3 : Nat) : ℤ), outerRank K i + 22) ∈
      tmaLeaderProg N K slots := by
  unfold tmaLeaderProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
  unfold tmaOuter; apply List.mem_append_left; apply List.mem_append_right
  simp [hi1]

theorem mem_tmaLeader_copyQA {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {i : Nat} (hi1 : i + 1 < N) :
    (.contrib (oCopySlot (slots.qA i)) 1, 0, outerRank K i + 20) ∈ tmaLeaderProg N K slots := by
  unfold tmaLeaderProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
  unfold tmaOuter; apply List.mem_append_left; apply List.mem_append_right
  simp [hi1]

theorem mem_tmaLeader_copyQB {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {i : Nat} (hi1 : i + 1 < N) :
    (.contrib (oCopySlot (slots.qB i)) 1, 0, outerRank K i + 21) ∈ tmaLeaderProg N K slots := by
  unfold tmaLeaderProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
  unfold tmaOuter; apply List.mem_append_left; apply List.mem_append_right
  simp [hi1]

theorem mem_tmaLeader_waitKV {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {i k : Nat}
    (hi : i < N) (hk : k < K i) :
    (.waitParity (oKVEmpty ((prefixSum K i + k) % 3)) (parNat ((((prefixSum K i + k) / 3 : Nat) : ℤ) - 1)),
      (((prefixSum K i + k) / 3 : Nat) : ℤ) - 1, kvRank K i k + 10) ∈
      tmaLeaderProg N K slots := by
  unfold tmaLeaderProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold tmaOuter; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  simp [tmaInner]

theorem mem_tmaLeader_arrKV {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {i k : Nat}
    (hi : i < N) (hk : k < K i) :
    (.contrib (oKVFull ((prefixSum K i + k) % 3)) 1,
      (((prefixSum K i + k) / 3 : Nat) : ℤ), kvRank K i k + 22) ∈
      tmaLeaderProg N K slots := by
  unfold tmaLeaderProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold tmaOuter; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  simp [tmaInner]

theorem mem_tmaLeader_copyKVA {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {i k : Nat}
    (hi : i < N) (hk : k < K i) :
    (.contrib (oCopySlot (slots.kvA i k)) 1, 0, kvRank K i k + 20) ∈ tmaLeaderProg N K slots := by
  unfold tmaLeaderProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold tmaOuter; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  simp [tmaInner]

theorem mem_tmaLeader_copyKVB {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K} {i k : Nat}
    (hi : i < N) (hk : k < K i) :
    (.contrib (oCopySlot (slots.kvB i k)) 1, 0, kvRank K i k + 21) ∈ tmaLeaderProg N K slots := by
  unfold tmaLeaderProg; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  unfold tmaOuter; apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  simp [tmaInner]

/-- Program-order `Before` from two events on the same thread with strictly ordered ranks. -/
theorem before_of_same_thread_rank {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {t : Fin (allThreadsR N K slots).size} {i₁ i₂ : Nat} {x₁ x₂ : RAct}
    (h₁ : ((allThreadsR N K slots)[t.1]'t.2)[i₁]? = some x₁)
    (h₂ : ((allThreadsR N K slots)[t.1]'t.2)[i₂]? = some x₂)
    (hrk : x₁.2.2 < x₂.2.2) :
    (mqa2Model N K slots).Before (mqa2Plan N K slots) (t, i₁) (t, i₂) := by
  have hlt := listStrictRank_lt_of_rank_lt (allThreadsR_strictRank N K slots t) h₁ h₂ hrk
  have hlen : i₂ < ((mqa2Model N K slots).prog t).length := by
    simp only [mqa2Model, List.length_map]
    exact (List.getElem?_eq_some_iff.mp h₂).1
  exact SyncModel.Before.of_prog hlt hlen

/-- Phase-edge `Before` between a contrib event and a wait event on the same `(o, n)`. -/
theorem before_of_phase_same {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {t₁ t₂ : Fin (allThreadsR N K slots).size} {i₁ i₂ o amt : Nat} {act₂ : SyncAct} {n : ℤ} {r₁ r₂ : Nat}
    (h₁ : ((allThreadsR N K slots)[t₁.1]'t₁.2)[i₁]? = some (.contrib o amt, n, r₁))
    (h₂ : ((allThreadsR N K slots)[t₂.1]'t₂.2)[i₂]? = some (act₂, n, r₂))
    (hw : (∃ p, act₂ = .waitParity o p) ∨ act₂ = .waitRound o) :
    (mqa2Model N K slots).Before (mqa2Plan N K slots) (t₁, i₁) (t₂, i₂) := by
  have hc : (mqa2Model N K slots).contribObj? (t₁, i₁) = some o := by
    simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, h₁]
  have hw' : (mqa2Model N K slots).waitObj? (t₂, i₂) = some o := by
    rcases hw with ⟨p, rfl⟩ | rfl <;>
      simp [mqa2Model, SyncModel.waitObj?, SyncModel.actAt, SyncModel.act, h₂]
  have hn : (mqa2Plan N K slots).num (t₁, i₁) = (mqa2Plan N K slots).num (t₂, i₂) := by
    simp [mqa2Plan, h₁, h₂]
  exact SyncModel.Before.of_edge (.phase hc hw' hn)

/-- Helper: every warp sync action in `ctaProgR` has a matching `waitRound` right after `contrib` at rank `r + 1`. -/
theorem exists_warp_waitRound {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {t : Fin (allThreadsR N K slots).size} {i w : Nat} {n : ℤ} {rk : Nat}
    (h : ((allThreadsR N K slots)[t.1]'t.2)[i]? = some (.contrib (oWarp w) 1, n, rk)) :
    ∃ (j : Nat), ((allThreadsR N K slots)[t.1]'t.2)[j]? = some (SyncAct.waitRound (oWarp w), n, rk + 1) := by
  -- Every `oWarp w` contrib in the model came from `mkWarpSync w p rk`.
  have hmem : (SyncAct.contrib (oWarp w) 1, n, rk) ∈ (allThreadsR N K slots)[t.1]'t.2 := List.mem_of_getElem? h
  have hmem_wr : (SyncAct.waitRound (oWarp w), n, rk + 1) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
    by_cases hcta : t.1 < 640
    · rw [allThreadsR_cta hcta] at hmem ⊢
      unfold ctaProgR at hmem ⊢
      split_ifs at hmem ⊢
      · unfold mathProg mkWarpSync mkBar0 at hmem ⊢
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with (((h1 | h1) | (h1 | h1)) | (h1 | h1)) | hfm
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1
          obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1
          have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oBar0_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1
          obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · right; rcases List.mem_flatMap.mp hfm with ⟨i₀, hiR, hi⟩
          refine List.mem_flatMap.mpr ⟨i₀, hiR, ?_⟩
          unfold mathOuter at hi ⊢
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
          rcases hi with (h1 | hfm2) | h1
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
          · left; right; rcases List.mem_flatMap.mp hfm2 with ⟨k₀, hkR, hk⟩
            refine List.mem_flatMap.mpr ⟨k₀, hkR, ?_⟩
            unfold mathInner mkWarpSync at hk ⊢
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
            rcases hk with ((((((((h1 | h1 | h1 | h1) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) |
              (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1) <;>
              (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oWg_mod5, oKVEmpty_mod5] at this; done) | (obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp)))
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1
            have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oQEmpty_mod5] at this
      · unfold tmaLeaderProg mkWarpSync mkBar0 at hmem ⊢
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with (((((((h1 | h1) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | hq0) | (h1 | h1)) | hfm
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oBar0_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · split_ifs at hq0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
            rcases hq0 with h1 | h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oCopySlot_mod5, oQFull_mod5] at this)
          · cases hq0
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · exfalso; rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
          unfold tmaOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (h1 | hq) | hfm2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
          · split_ifs at hq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with h1 | h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oCopySlot_mod5, oQFull_mod5] at this)
            · cases hq
          · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
            unfold tmaInner at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with h1 | h1 | h1 | h1 <;>
              (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oCopySlot_mod5, oKVFull_mod5] at this; done)))
      · unfold tma0FollowProg mkWarpSync mkBar0 at hmem ⊢
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with (((((h1 | h1) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1) <;>
          (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oBar0_mod5] at this; done) | (obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp)))
      · unfold tmaOtherProg mkWarpSync mkBar0 at hmem ⊢
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with (h1 | h1) | (h1 | h1) <;>
          (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oBar0_mod5] at this; done) | (obtain ⟨⟨hw', _⟩, rfl, rfl⟩ := h1; rw [oWarp_inj hw']; simp)))
    · exfalso
      have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
        have hge : ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 := by simp; omega
        have heq : (allThreadsR N K slots)[t.1]'t.2 =
            (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
          unfold allThreadsR; simp [List.getElem_append_right hge]
        rw [heq]; exact List.getElem_mem _
      unfold allCopies at hcp
      rcases List.mem_append.mp hcp with hq0 | hfm
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h1 | h1 <;> (rw [h1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h2 | h2 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h2 <;> (first | exact False.elim h2 | exact False.elim h2.1 | (have := congrArg (· % 5) h2.1.1; simp [oWarp_mod5, oQFull_mod5] at this; done))))
        · cases hq0
      · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
        unfold outerCopies at hi; rcases List.mem_append.mp hi with hq | hkv
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h1 | h1 <;> (rw [h1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h2 | h2 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h2 <;> (first | exact False.elim h2 | exact False.elim h2.1 | (have := congrArg (· % 5) h2.1.1; simp [oWarp_mod5, oQFull_mod5] at this; done))))
          · cases hq
        · rcases List.mem_flatMap.mp hkv with ⟨k₀, _, hk⟩
          unfold kvCopies at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with h1 | h1 <;> (rw [h1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h2 | h2 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h2 <;> (first | exact False.elim h2 | exact False.elim h2.1 | (have := congrArg (· % 5) h2.1.1; simp [oWarp_mod5, oKVFull_mod5] at this; done))))
  exact List.mem_iff_getElem?.mp hmem_wr

/-- Every thread `t` that contributes to `oWarp w` at phase `n₂` also contributes to `oWarp w` at any earlier phase `0 ≤ n₁ < n₂`,
and has its `waitRound` at rank strictly less than `n₂`'s contrib rank. -/
theorem exists_warp_waitRound_lt {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {t : Fin (allThreadsR N K slots).size} {idx w : Nat} {n₁ n₂ : ℤ} {rk₂ : Nat}
    (hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? = some (.contrib (oWarp w) 1, n₂, rk₂))
    (h0 : 0 ≤ n₁) (h12 : n₁ < n₂) :
    ∃ (j rk₁ : Nat), ((allThreadsR N K slots)[t.1]'t.2)[j]? = some (SyncAct.waitRound (oWarp w), n₁, rk₁) ∧ rk₁ < rk₂ := by
  have hmem : (SyncAct.contrib (oWarp w) 1, n₂, rk₂) ∈ (allThreadsR N K slots)[t.1]'t.2 := List.mem_of_getElem? hx
  by_cases hcta : t.1 < 640
  · rw [allThreadsR_cta hcta] at hmem
    unfold ctaProgR at hmem
    split_ifs at hmem with h512 h512eq h544
    · -- Math thread: w = t.1 / 32 < 16
      have hC := classify_contrib N K slots hx
      have hwEq : w = t.1 / 32 := by
        unfold mathProg mkWarpSync mkBar0 at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((h1 | h1) | (h1 | h1)) | (h1 | h1)) | hfm
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact oWarp_inj h1.1.1
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oBar0_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact oWarp_inj h1.1.1
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
          unfold mathOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (h1 | hfm2) | h1
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
          · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
            unfold mathInner mkWarpSync at hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with ((((((((h1 | h1 | h1 | h1) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) |
              (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1) <;>
              (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oWg_mod5, oKVEmpty_mod5] at this; done) | exact oWarp_inj h1.1.1))
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oQEmpty_mod5] at this
      have hprog : (allThreadsR N K slots)[t.1]'t.2 = mathProg N K (t.1 / 128) w := by
        rw [allThreadsR_cta hcta]; unfold ctaProgR; simp [h512, hwEq]
      have hn2_rk : (n₂ = 0 ∧ rk₂ = 20) ∨ (n₂ = 1 ∧ rk₂ = 60) ∨
          (∃ i₂ < N, ∃ k₂ < K i₂, ∃ d₂ < 8,
            n₂ = ((2 + 8 * (prefixSum K i₂ + k₂) + d₂ : Nat) : ℤ) ∧ rk₂ = kvRank K i₂ k₂ + 80 + 2 * d₂) := by
        rcases hC with ⟨ho, _⟩ | ⟨w', _, ho, hc⟩ | ⟨ho, _⟩ | ⟨w', _, _, ho, _⟩ |
          ⟨_, _, _, _, _, _, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, ho, _⟩ | ⟨_, _, ho, _⟩ |
          ⟨_, _, _, _, ho, _⟩ | ⟨_, _, _, _, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, ho, _⟩ | ⟨_, _, ho, _⟩ |
          ⟨_, _, _, _, ho, _⟩ | ⟨_, _, _, _, ho, _⟩ <;>
          try (exfalso; have := congrArg (· % 5) ho; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at this; omega)
        · exact hc
        · exfalso; have := oWarp_inj ho; omega
      by_cases hn1_0 : n₁ = 0
      · subst hn1_0
        have hm : (.waitRound (oWarp w), (0 : ℤ), 21) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold mathProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 21, hj, ?_⟩
        rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i₂, _, k₂, _, d₂, _, rfl, rfl⟩
        · omega
        · omega
        · unfold kvRank outerRank; omega
      · by_cases hn1_1 : n₁ = 1
        · subst hn1_1
          have hm : (.waitRound (oWarp w), (1 : ℤ), 61) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
            rw [hprog]; unfold mathProg mkWarpSync; simp
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
          refine ⟨j, 61, hj, ?_⟩
          rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i₂, _, k₂, _, d₂, _, rfl, rfl⟩
          · omega
          · omega
          · unfold kvRank outerRank; omega
        · rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i₂, hi₂, k₂, hk₂, d₂, hd₂, rfl, rfl⟩
          · omega
          · omega
          · have hg₁ : (n₁.toNat - 2) / 8 < prefixSum K N := by
              have := prefixSum_add_lt hi₂ hk₂; omega
            obtain ⟨i₁, hi₁, k₁, hk₁, heq₁⟩ := exists_pair_of_lt_prefixSum hg₁
            let d₁ := (n₁.toNat - 2) % 8
            have hd₁ : d₁ < 8 := Nat.mod_lt _ (by decide)
            have hge2 : 2 ≤ n₁.toNat := by
              have htn := Int.toNat_of_nonneg h0
              clear * - h0 hn1_0 hn1_1 htn; omega
            have hn1_nat : n₁.toNat = 2 + 8 * (prefixSum K i₁ + k₁) + d₁ := by
              rw [heq₁]; dsimp only [d₁]
              have hdm := Nat.div_add_mod (n₁.toNat - 2) 8
              clear * - hge2 hdm; omega
            have hn1_eq : n₁ = ((2 + 8 * (prefixSum K i₁ + k₁) + d₁ : Nat) : ℤ) := by
              rw [← hn1_nat]; exact (Int.toNat_of_nonneg h0).symm
            have hm : (.waitRound (oWarp w), n₁, kvRank K i₁ k₁ + 81 + 2 * d₁) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
              rw [hprog, hn1_eq]; unfold mathProg; apply List.mem_append_right
              refine List.mem_flatMap.mpr ⟨i₁, List.mem_range.mpr hi₁, ?_⟩
              unfold mathOuter; apply List.mem_append_left; apply List.mem_append_right
              refine List.mem_flatMap.mpr ⟨k₁, List.mem_range.mpr hk₁, ?_⟩
              unfold mathInner mkWarpSync
              interval_cases d₁ <;> simp [Nat.add_assoc]
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
            refine ⟨j, kvRank K i₁ k₁ + 81 + 2 * d₁, hj, ?_⟩
            have hle_g : prefixSum K i₁ + k₁ ≤ prefixSum K i₂ + k₂ := by omega
            have hi_le : i₁ ≤ i₂ := pair_le_of_prefixSum_le hk₂ hle_g
            rw [kvRank_eq, kvRank_eq]
            by_cases hgeq : prefixSum K i₁ + k₁ = prefixSum K i₂ + k₂
            · obtain ⟨rfl, rfl⟩ := prefixSum_inj hk₁ hk₂ hgeq; omega
            · omega
    · -- TMA leader: w = 16
      have hC := classify_contrib N K slots hx
      have hw16 : w = 16 := by
        unfold tmaLeaderProg mkWarpSync mkBar0 at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((((((h1 | h1) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | hq0) | (h1 | h1)) | hfm
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact oWarp_inj h1.1.1
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact oWarp_inj h1.1.1
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact oWarp_inj h1.1.1
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oBar0_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact oWarp_inj h1.1.1
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · split_ifs at hq0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
            rcases hq0 with h1 | h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oCopySlot_mod5, oQFull_mod5] at this)
          · cases hq0
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact oWarp_inj h1.1.1
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · exfalso; rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
          unfold tmaOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (h1 | hq) | hfm2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
          · split_ifs at hq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with h1 | h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oCopySlot_mod5, oQFull_mod5] at this)
            · cases hq
          · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
            unfold tmaInner at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with h1 | h1 | h1 | h1 <;>
              (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oCopySlot_mod5, oKVFull_mod5] at this; done)))
      subst hw16
      have hprog : (allThreadsR N K slots)[t.1]'t.2 = tmaLeaderProg N K slots := by
        rw [allThreadsR_cta hcta]; unfold ctaProgR; simp [h512, h512eq]
      have hn2_rk : (n₂ = 0 ∧ rk₂ = 10) ∨ (n₂ = 1 ∧ rk₂ = 20) ∨ (n₂ = 2 ∧ rk₂ = 30) ∨
          (n₂ = 3 ∧ rk₂ = 60) ∨ (n₂ = 4 ∧ rk₂ = 80) := by
        rcases hC with ⟨ho, _⟩ | ⟨w', hw', ho, _⟩ | ⟨_, hc⟩ | ⟨w', hw'a, _, ho, _⟩ |
          ⟨_, _, _, _, _, _, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, ho, _⟩ | ⟨_, _, ho, _⟩ |
          ⟨_, _, _, _, ho, _⟩ | ⟨_, _, _, _, ho, _⟩ | ⟨_, ho, _⟩ | ⟨_, _, ho, _⟩ | ⟨_, _, ho, _⟩ |
          ⟨_, _, _, _, ho, _⟩ | ⟨_, _, _, _, ho, _⟩ <;>
          try (exfalso; have := congrArg (· % 5) ho; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at this; omega)
        · exfalso; have := oWarp_inj ho; omega
        · exact hc
      have hn1_cases : n₁ = 0 ∨ n₁ = 1 ∨ n₁ = 2 ∨ n₁ = 3 := by
        rcases hn2_rk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      rcases hn1_cases with rfl | rfl | rfl | rfl
      · have hm : (.waitRound (oWarp 16), (0 : ℤ), 11) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold tmaLeaderProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 11, hj, ?_⟩; rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hm : (.waitRound (oWarp 16), (1 : ℤ), 21) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold tmaLeaderProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 21, hj, ?_⟩; rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hm : (.waitRound (oWarp 16), (2 : ℤ), 31) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold tmaLeaderProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 31, hj, ?_⟩; rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hm : (.waitRound (oWarp 16), (3 : ℤ), 61) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold tmaLeaderProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 61, hj, ?_⟩; rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · -- TMA0 followers: w = 16
      have hprog : (allThreadsR N K slots)[t.1]'t.2 = tma0FollowProg := by
        rw [allThreadsR_cta hcta]; unfold ctaProgR; simp [h512, h512eq, h544]
      unfold tma0FollowProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hinfo : w = 16 ∧ ((n₂ = 0 ∧ rk₂ = 10) ∨ (n₂ = 1 ∧ rk₂ = 20) ∨ (n₂ = 2 ∧ rk₂ = 30) ∨ (n₂ = 3 ∧ rk₂ = 60) ∨ (n₂ = 4 ∧ rk₂ = 80)) := by
        rcases hmem with (((((h1 | h1) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)) | (h1 | h1)
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact ⟨oWarp_inj h1.1.1, Or.inl ⟨h1.2.1, h1.2.2⟩⟩
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact ⟨oWarp_inj h1.1.1, Or.inr (Or.inl ⟨h1.2.1, h1.2.2⟩)⟩
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact ⟨oWarp_inj h1.1.1, Or.inr (Or.inr (Or.inl ⟨h1.2.1, h1.2.2⟩))⟩
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oBar0_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact ⟨oWarp_inj h1.1.1, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.2.1, h1.2.2⟩)))⟩
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1; exact ⟨oWarp_inj h1.1.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨h1.2.1, h1.2.2⟩)))⟩
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
      obtain ⟨rfl, hn2_rk⟩ := hinfo
      have hn1_cases : n₁ = 0 ∨ n₁ = 1 ∨ n₁ = 2 ∨ n₁ = 3 := by
        rcases hn2_rk with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      rcases hn1_cases with rfl | rfl | rfl | rfl
      · have hm : (.waitRound (oWarp 16), (0 : ℤ), 11) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold tma0FollowProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 11, hj, ?_⟩; rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hm : (.waitRound (oWarp 16), (1 : ℤ), 21) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold tma0FollowProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 21, hj, ?_⟩; rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hm : (.waitRound (oWarp 16), (2 : ℤ), 31) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold tma0FollowProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 31, hj, ?_⟩; rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · have hm : (.waitRound (oWarp 16), (3 : ℤ), 61) ∈ (allThreadsR N K slots)[t.1]'t.2 := by
          rw [hprog]; unfold tma0FollowProg mkWarpSync; simp
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨j, 61, hj, ?_⟩; rcases hn2_rk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · -- Idle TMA warps: only phase 0, contradicting 0 ≤ n₁ < n₂ = 0
      unfold tmaOtherProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h1 | h1) | (h1 | h1) <;>
        (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1.1 | omega))
  · exfalso
    have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
      have hge : ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 := by simp; omega
      have heq : (allThreadsR N K slots)[t.1]'t.2 =
          (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
        unfold allThreadsR; simp [List.getElem_append_right hge]
      rw [heq]; exact List.getElem_mem _
    unfold allCopies at hcp
    rcases List.mem_append.mp hcp with hq0 | hfm
    · split_ifs at hq0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
        rcases hq0 with h1 | h1 <;> (rw [h1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h2 | h2 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h2 <;> (first | exact False.elim h2 | exact False.elim h2.1 | (have := congrArg (· % 5) h2.1.1; simp [oWarp_mod5, oQFull_mod5] at this; done))))
      · cases hq0
    · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
      unfold outerCopies at hi; rcases List.mem_append.mp hi with hq | hkv
      · split_ifs at hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with h1 | h1 <;> (rw [h1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h2 | h2 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h2 <;> (first | exact False.elim h2 | exact False.elim h2.1 | (have := congrArg (· % 5) h2.1.1; simp [oWarp_mod5, oQFull_mod5] at this; done))))
        · cases hq
      · rcases List.mem_flatMap.mp hkv with ⟨k₀, _, hk⟩
        unfold kvCopies at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with h1 | h1 <;> (rw [h1] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h2 | h2 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h2 <;> (first | exact False.elim h2 | exact False.elim h2.1 | (have := congrArg (· % 5) h2.1.1; simp [oWarp_mod5, oKVFull_mod5] at this; done))))

/-! ## 9. `NoEarlyArrival`, `NoLapping`, `WellNumbered` & Master Theorem -/

/-- Helper: TMA leader thread `⟨512, _⟩` is in bounds and has `tmaLeaderProg`. -/
theorem tma512_eq (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (allThreadsR N K slots)[512]'(Nat.lt_of_lt_of_le (by decide) (size_allThreadsR_ge N K slots)) =
      tmaLeaderProg N K slots := by
  rw [allThreadsR_cta (by decide)]; rfl

/-- Helper: math thread `⟨0, _⟩` is in bounds and has `mathProg N K 0 0`. -/
theorem math0_eq (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (allThreadsR N K slots)[0]'(Nat.lt_of_lt_of_le (by decide) (size_allThreadsR_ge N K slots)) =
      mathProg N K 0 0 := by
  rw [allThreadsR_cta (by decide)]; rfl

/-- Helper: any contrib `y` to `oQFull ((i₂+1)%3)` at phase `(i₂+1)/3` (`i₂ + 1 < N`) is preceded by
the TMA leader's `wait(oQEmpty ((i₁+2+1)%3))` at iter `i₁ + 2 ≤ i₂`! -/
theorem tma_waitQ_before_qFull_contrib {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {ty : Fin (allThreadsR N K slots).size} {iy amt i₁ i₂ : Nat} {rky : Nat}
    (hy : ((allThreadsR N K slots)[ty.1]'ty.2)[iy]? =
      some (.contrib (oQFull ((i₂ + 1) % 3)) amt, (((i₂ + 1) / 3 : Nat) : ℤ), rky))
    (hi₂ : i₂ + 1 < N) (hle : i₁ + 2 ≤ i₂) :
    let t512 : Fin (allThreadsR N K slots).size := ⟨512, Nat.lt_of_lt_of_le (by decide) (size_allThreadsR_ge N K slots)⟩
    ∀ iw, ((allThreadsR N K slots)[t512.1]'t512.2)[iw]? =
      some (.waitParity (oQEmpty ((i₁ + 3) % 3)) (parNat ((((i₁ + 3) / 3 : Nat) : ℤ) - 1)),
        (((i₁ + 3) / 3 : Nat) : ℤ) - 1, outerRank K (i₁ + 2) + 10) →
      (mqa2Model N K slots).Before (mqa2Plan N K slots) (t512, iw) (ty, iy) := by
  intro t512 iw hiw
  by_cases hty : ty = t512
  · subst hty
    have hrky : rky = outerRank K i₂ + 22 := by
      have hmem : (SyncAct.contrib (oQFull ((i₂ + 1) % 3)) amt, (((i₂ + 1) / 3 : Nat) : ℤ), rky) ∈
          tmaLeaderProg N K slots := by rw [← tma512_eq]; exact List.mem_of_getElem? hy
      unfold tmaLeaderProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oBar0_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h | h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oCopySlot_mod5] at this
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oCopySlot_mod5] at this
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := oQFull_inj h.1.1; omega
        · cases hq0
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · rcases List.mem_flatMap.mp hfm with ⟨j', _, hj'⟩
        unfold tmaOuter at hj'; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj'
        rcases hj' with (h | hq) | hfm2
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h | h
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oCopySlot_mod5] at this
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oCopySlot_mod5] at this
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h
              have h1 := oQFull_inj h.1.1
              have hjj' : j' = i₂ := by omega
              rw [← hjj']; exact h.2.2
          · cases hq
        · exfalso; rcases List.mem_flatMap.mp hfm2 with ⟨k', _, hk'⟩
          unfold tmaInner at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with h | h | h | h
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oCopySlot_mod5] at this
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oCopySlot_mod5] at this
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1.1
    have hmo := outerRank_mono K hle
    exact before_of_same_thread_rank hiw hy (by dsimp; omega)
  · -- Copy thread `ty`: its element `0` is `.waitParity (oCopySlot (slots.qA i₂ or slots.qB i₂)) 0`!
    have hge : 640 ≤ ty.1 := by
      by_contra hlt
      have h640 : ty.1 < 640 := Nat.lt_of_not_ge hlt
      have hmem : (SyncAct.contrib (oQFull ((i₂ + 1) % 3)) amt, (((i₂ + 1) / 3 : Nat) : ℤ), rky) ∈
          ctaProgR N K slots ty.1 := by rw [← allThreadsR_cta h640]; exact List.mem_of_getElem? hy
      unfold ctaProgR at hmem
      split_ifs at hmem with h512 h512eq h544
      · unfold mathProg mkWarpSync mkBar0 at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oBar0_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
          unfold mathOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (h | hfm2) | h
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
            unfold mathInner mkWarpSync at hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
              (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
              (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | (have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWg_mod5, oWarp_mod5] at this; done) | exact mbar_disj_qf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1.1))
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h
            exact mbar_disj_qf_qe (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1.1
      · exact hty (Fin.ext h512eq)
      · unfold tma0FollowProg mkWarpSync mkBar0 at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
          (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | (have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5, oBar0_mod5] at this; done)))
      · unfold tmaOtherProg mkWarpSync mkBar0 at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (h | h) | (h | h) <;>
          (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | (have := congrArg (· % 5) h.1.1; simp [oQFull_mod5, oWarp_mod5, oBar0_mod5] at this; done)))
    have hcp : (allThreadsR N K slots)[ty.1]'ty.2 ∈ allCopies N K slots := by
      have heq : (allThreadsR N K slots)[ty.1]'ty.2 =
          (allCopies N K slots)[ty.1 - 640]'(by unfold allThreadsR at ty; have := ty.2; simp at this; omega) := by
        unfold allThreadsR; simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ ty.1 by simp; omega)]
      rw [heq]; exact List.getElem_mem _
    have hmem : (.contrib (oQFull ((i₂ + 1) % 3)) amt, (((i₂ + 1) / 3 : Nat) : ℤ), rky) ∈
        (allThreadsR N K slots)[ty.1]'ty.2 := List.mem_of_getElem? hy
    -- Identify the exact copy thread as qA i₂ or qB i₂!
    have hpair : ((allThreadsR N K slots)[ty.1]'ty.2 =
        [(.waitParity (oCopySlot (slots.qA i₂)) 0, 0, outerRank K i₂ + 23),
         (.contrib (oQFull ((i₂ + 1) % 3)) 16384, (((i₂ + 1) / 3 : Nat) : ℤ), outerRank K i₂ + 25)]) ∨
      ((allThreadsR N K slots)[ty.1]'ty.2 =
        [(.waitParity (oCopySlot (slots.qB i₂)) 0, 0, outerRank K i₂ + 24),
         (.contrib (oQFull ((i₂ + 1) % 3)) 512, (((i₂ + 1) / 3 : Nat) : ℤ), outerRank K i₂ + 26)]) := by
      unfold allCopies at hcp
      rcases List.mem_append.mp hcp with hq0 | hfm
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | (have := oQFull_inj h1.1.1; omega))))
        · cases hq0
      · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
        unfold outerCopies at hj; rcases List.mem_append.mp hj with hq | hkv
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h
            · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
              · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
              · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1
                have hs := oQFull_inj h1.1.1
                have hji : j = i₂ := by omega
                subst hji; exact Or.inl h
            · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
              · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
              · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1
                have hs := oQFull_inj h1.1.1
                have hji : j = i₂ := by omega
                subst hji; exact Or.inr h
          · cases hq
        · exfalso; rcases List.mem_flatMap.mp hkv with ⟨k', _, hk'⟩
          unfold kvCopies at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1.1.1 | exact mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1.1.1.symm)))
    have hmo := outerRank_mono K hle
    rcases hpair with hA | hB
    · have hcp0 : ((allThreadsR N K slots)[ty.1]'ty.2)[0]? =
          some (.waitParity (oCopySlot (slots.qA i₂)) 0, 0, outerRank K i₂ + 23) := by rw [hA]; rfl
      have hcp1 : iy = 1 := by
        rw [hA] at hy; cases iy with | zero => simp at hy | succ j => cases j with | zero => rfl | succ _ => simp at hy
      subst hcp1
      have htm : (.contrib (oCopySlot (slots.qA i₂)) 1, 0, outerRank K i₂ + 20) ∈
          (allThreadsR N K slots)[t512.1]'t512.2 := by rw [tma512_eq]; exact mem_tmaLeader_copyQA hi₂
      obtain ⟨ic, hic⟩ := List.mem_iff_getElem?.mp htm
      have hb1 := before_of_same_thread_rank hiw hic (by dsimp; omega)
      have hb2 := before_of_phase_same hic hcp0 (Or.inl ⟨0, rfl⟩)
      have hb3 := before_of_same_thread_rank hcp0 hy (by rw [hA] at hy; simp at hy; rcases hy with ⟨_, _, rfl⟩; dsimp; omega)
      exact hb1.trans (hb2.trans hb3)
    · have hcp0 : ((allThreadsR N K slots)[ty.1]'ty.2)[0]? =
          some (.waitParity (oCopySlot (slots.qB i₂)) 0, 0, outerRank K i₂ + 24) := by rw [hB]; rfl
      have hcp1 : iy = 1 := by
        rw [hB] at hy; cases iy with | zero => simp at hy | succ j => cases j with | zero => rfl | succ _ => simp at hy
      subst hcp1
      have htm : (.contrib (oCopySlot (slots.qB i₂)) 1, 0, outerRank K i₂ + 21) ∈
          (allThreadsR N K slots)[t512.1]'t512.2 := by rw [tma512_eq]; exact mem_tmaLeader_copyQB hi₂
      obtain ⟨ic, hic⟩ := List.mem_iff_getElem?.mp htm
      have hb1 := before_of_same_thread_rank hiw hic (by dsimp; omega)
      have hb2 := before_of_phase_same hic hcp0 (Or.inl ⟨0, rfl⟩)
      have hb3 := before_of_same_thread_rank hcp0 hy (by rw [hB] at hy; simp at hy; rcases hy with ⟨_, _, rfl⟩; dsimp; omega)
      exact hb1.trans (hb2.trans hb3)

/-- Helper: any contrib `y` to `oKVFull (g₂ % 3)` at phase `g₂ / 3` (`g₂ = prefixSum K i₂ + k₂`) is preceded by
the TMA leader's `wait(oKVEmpty (g₁' % 3))` at `(i₁', k₁')` with `g₁' ≤ g₂`! -/
theorem tma_waitKV_before_kvFull_contrib {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {ty : Fin (allThreadsR N K slots).size} {iy amt i₁ k₁ i₂ k₂ : Nat} {rky : Nat}
    (hy : ((allThreadsR N K slots)[ty.1]'ty.2)[iy]? =
      some (.contrib (oKVFull ((prefixSum K i₂ + k₂) % 3)) amt,
        (((prefixSum K i₂ + k₂) / 3 : Nat) : ℤ), rky))
    (hi₁ : i₁ < N) (hk₁ : k₁ < K i₁) (hi₂ : i₂ < N) (hk₂ : k₂ < K i₂)
    (hle : prefixSum K i₁ + k₁ ≤ prefixSum K i₂ + k₂) :
    let t512 : Fin (allThreadsR N K slots).size := ⟨512, Nat.lt_of_lt_of_le (by decide) (size_allThreadsR_ge N K slots)⟩
    ∀ iw, ((allThreadsR N K slots)[t512.1]'t512.2)[iw]? =
      some (.waitParity (oKVEmpty ((prefixSum K i₁ + k₁) % 3)) (parNat ((((prefixSum K i₁ + k₁) / 3 : Nat) : ℤ) - 1)),
        (((prefixSum K i₁ + k₁) / 3 : Nat) : ℤ) - 1, kvRank K i₁ k₁ + 10) →
      (mqa2Model N K slots).Before (mqa2Plan N K slots) (t512, iw) (ty, iy) := by
  intro t512 iw hiw
  have hi_le : i₁ ≤ i₂ := pair_le_of_prefixSum_le hk₂ hle
  have hkv_le : kvRank K i₁ k₁ ≤ kvRank K i₂ k₂ := by rw [kvRank_eq, kvRank_eq]; omega
  by_cases hty : ty = t512
  · subst hty
    have hrky : rky = kvRank K i₂ k₂ + 22 := by
      have hmem : (SyncAct.contrib (oKVFull ((prefixSum K i₂ + k₂) % 3)) amt,
          (((prefixSum K i₂ + k₂) / 3 : Nat) : ℤ), rky) ∈
          tmaLeaderProg N K slots := by rw [← tma512_eq]; exact List.mem_of_getElem? hy
      unfold tmaLeaderProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oBar0_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h | h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oCopySlot_mod5] at this
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oCopySlot_mod5] at this
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact absurd h.1.1.symm (mbar_disj_qf_kf (by decide) (Nat.mod_lt _ (by decide)))
        · cases hq0
      · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5] at this
      · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · rcases List.mem_flatMap.mp hfm with ⟨j, hjR, hj⟩
        have hjN := List.mem_range.mp hjR
        unfold tmaOuter at hj; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with (h | hq) | hfm2
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h | h
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oCopySlot_mod5] at this
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oCopySlot_mod5] at this
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact absurd h.1.1.symm (mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))
          · cases hq
        · rcases List.mem_flatMap.mp hfm2 with ⟨k', hkR, hk'⟩
          have hk'K := List.mem_range.mp hkR
          unfold tmaInner at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with h | h | h | h
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oCopySlot_mod5] at this
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oCopySlot_mod5] at this
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h
            have hs := oKVFull_inj h.1.1
            have hgEq : prefixSum K j + k' = prefixSum K i₂ + k₂ := by omega
            obtain ⟨rfl, rfl⟩ := prefixSum_inj hk'K hk₂ hgEq
            exact h.2.2
    exact before_of_same_thread_rank hiw hy (by dsimp; omega)
  · have hge : 640 ≤ ty.1 := by
      by_contra hlt
      have h640 : ty.1 < 640 := Nat.lt_of_not_ge hlt
      have hmem : (SyncAct.contrib (oKVFull ((prefixSum K i₂ + k₂) % 3)) amt,
          (((prefixSum K i₂ + k₂) / 3 : Nat) : ℤ), rky) ∈ ctaProgR N K slots ty.1 := by
        rw [← allThreadsR_cta h640]; exact List.mem_of_getElem? hy
      unfold ctaProgR at hmem
      split_ifs at hmem with h512 h512eq h544
      · unfold mathProg mkWarpSync mkBar0 at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oBar0_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5] at this
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
          unfold mathOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (h | hfm2) | h
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
            unfold mathInner mkWarpSync at hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
              (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
              (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | (have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWg_mod5, oWarp_mod5] at this; done) | exact mbar_disj_kf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1.1))
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h
            exact mbar_disj_qe_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1.1.symm
      · exact hty (Fin.ext h512eq)
      · unfold tma0FollowProg mkWarpSync mkBar0 at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
          (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | (have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5, oBar0_mod5] at this; done)))
      · unfold tmaOtherProg mkWarpSync mkBar0 at hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (h | h) | (h | h) <;>
          (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | (have := congrArg (· % 5) h.1.1; simp [oKVFull_mod5, oWarp_mod5, oBar0_mod5] at this; done)))
    have hcp : (allThreadsR N K slots)[ty.1]'ty.2 ∈ allCopies N K slots := by
      have heq : (allThreadsR N K slots)[ty.1]'ty.2 =
          (allCopies N K slots)[ty.1 - 640]'(by unfold allThreadsR at ty; have := ty.2; simp at this; omega) := by
        unfold allThreadsR; simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ ty.1 by simp; omega)]
      rw [heq]; exact List.getElem_mem _
    have hmem : (.contrib (oKVFull ((prefixSum K i₂ + k₂) % 3)) amt,
        (((prefixSum K i₂ + k₂) / 3 : Nat) : ℤ), rky) ∈
        (allThreadsR N K slots)[ty.1]'ty.2 := List.mem_of_getElem? hy
    have hpair : ((allThreadsR N K slots)[ty.1]'ty.2 =
        [(.waitParity (oCopySlot (slots.kvA i₂ k₂)) 0, 0, kvRank K i₂ k₂ + 23),
         (.contrib (oKVFull ((prefixSum K i₂ + k₂) % 3)) 32768, (((prefixSum K i₂ + k₂) / 3 : Nat) : ℤ), kvRank K i₂ k₂ + 25)]) ∨
      ((allThreadsR N K slots)[ty.1]'ty.2 =
        [(.waitParity (oCopySlot (slots.kvB i₂ k₂)) 0, 0, kvRank K i₂ k₂ + 24),
         (.contrib (oKVFull ((prefixSum K i₂ + k₂) % 3)) 1024, (((prefixSum K i₂ + k₂) / 3 : Nat) : ℤ), kvRank K i₂ k₂ + 26)]) := by
      unfold allCopies at hcp
      rcases List.mem_append.mp hcp with hq0 | hfm
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact False.elim (mbar_disj_qf_kf (by decide) (Nat.mod_lt _ (by decide)) h1.1.1) | exact False.elim (mbar_disj_qf_kf (by decide) (Nat.mod_lt _ (by decide)) h1.1.1.symm))))
        · cases hq0
      · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
        unfold outerCopies at hj; rcases List.mem_append.mp hj with hq | hkv
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact False.elim (mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1.1.1) | exact False.elim (mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1.1.1.symm))))
          · cases hq
        · rcases List.mem_flatMap.mp hkv with ⟨k', hkR, hk'⟩
          have hk'K := List.mem_range.mp hkR
          unfold kvCopies at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with h | h
          · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
            · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1
              have hs := oKVFull_inj h1.1.1
              have hgEq : prefixSum K j + k' = prefixSum K i₂ + k₂ := by omega
              obtain ⟨rfl, rfl⟩ := prefixSum_inj hk'K hk₂ hgEq
              exact Or.inl h
          · rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1
            · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h1
              have hs := oKVFull_inj h1.1.1
              have hgEq : prefixSum K j + k' = prefixSum K i₂ + k₂ := by omega
              obtain ⟨rfl, rfl⟩ := prefixSum_inj hk'K hk₂ hgEq
              exact Or.inr h
    rcases hpair with hA | hB
    · have hcp0 : ((allThreadsR N K slots)[ty.1]'ty.2)[0]? =
          some (.waitParity (oCopySlot (slots.kvA i₂ k₂)) 0, 0, kvRank K i₂ k₂ + 23) := by rw [hA]; rfl
      have hcp1 : iy = 1 := by
        rw [hA] at hy; cases iy with | zero => simp at hy | succ j => cases j with | zero => rfl | succ _ => simp at hy
      subst hcp1
      have htm : (.contrib (oCopySlot (slots.kvA i₂ k₂)) 1, 0, kvRank K i₂ k₂ + 20) ∈
          (allThreadsR N K slots)[t512.1]'t512.2 := by rw [tma512_eq]; exact mem_tmaLeader_copyKVA hi₂ hk₂
      obtain ⟨ic, hic⟩ := List.mem_iff_getElem?.mp htm
      have hb1 := before_of_same_thread_rank hiw hic (by dsimp; omega)
      have hb2 := before_of_phase_same hic hcp0 (Or.inl ⟨0, rfl⟩)
      have hb3 := before_of_same_thread_rank hcp0 hy (by rw [hA] at hy; simp at hy; rcases hy with ⟨_, _, rfl⟩; dsimp; omega)
      exact hb1.trans (hb2.trans hb3)
    · have hcp0 : ((allThreadsR N K slots)[ty.1]'ty.2)[0]? =
          some (.waitParity (oCopySlot (slots.kvB i₂ k₂)) 0, 0, kvRank K i₂ k₂ + 24) := by rw [hB]; rfl
      have hcp1 : iy = 1 := by
        rw [hB] at hy; cases iy with | zero => simp at hy | succ j => cases j with | zero => rfl | succ _ => simp at hy
      subst hcp1
      have htm : (.contrib (oCopySlot (slots.kvB i₂ k₂)) 1, 0, kvRank K i₂ k₂ + 21) ∈
          (allThreadsR N K slots)[t512.1]'t512.2 := by rw [tma512_eq]; exact mem_tmaLeader_copyKVB hi₂ hk₂
      obtain ⟨ic, hic⟩ := List.mem_iff_getElem?.mp htm
      have hb1 := before_of_same_thread_rank hiw hic (by dsimp; omega)
      have hb2 := before_of_phase_same hic hcp0 (Or.inl ⟨0, rfl⟩)
      have hb3 := before_of_same_thread_rank hcp0 hy (by rw [hB] at hy; simp at hy; rcases hy with ⟨_, _, rfl⟩; dsimp; omega)
      exact hb1.trans (hb2.trans hb3)

private theorem mbar_ne_empty_of_mod5 {o : Nat}
    (hEmpty : (∃ s < 3, o = oQEmpty s) ∨ (∃ s < 3, o = oKVEmpty s))
    (hmod : o % 5 ≠ 0) : False := by
  rcases hEmpty with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
  · exact hmod (oQEmpty_mod5 s)
  · exact hmod (oKVEmpty_mod5 s)

private theorem mbar_ne_empty_of_qf {o s' : Nat} (hs' : s' < 3)
    (hEmpty : (∃ s < 3, o = oQEmpty s) ∨ (∃ s < 3, o = oKVEmpty s))
    (heq : o = oQFull s') : False := by
  rcases hEmpty with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact mbar_disj_qf_qe hs' hs heq.symm
  · exact mbar_disj_qf_ke hs' hs heq.symm

private theorem mbar_ne_empty_of_kf {o s' : Nat} (hs' : s' < 3)
    (hEmpty : (∃ s < 3, o = oQEmpty s) ∨ (∃ s < 3, o = oKVEmpty s))
    (heq : o = oKVFull s') : False := by
  rcases hEmpty with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact mbar_disj_qe_kf hs hs' heq
  · exact mbar_disj_kf_ke hs' hs heq.symm

private theorem contrib_mbarEmpty_lt_512 {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {t : Fin (allThreadsR N K slots).size} {idx o amt : Nat} {n : ℤ} {rk : Nat}
    (hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? = some (.contrib o amt, n, rk))
    (hEmpty : (∃ s < 3, o = oQEmpty s) ∨ (∃ s < 3, o = oKVEmpty s)) :
    t.1 < 512 := by
  by_contra hge
  have hmem := List.mem_of_getElem? hx
  by_cases h640 : t.1 < 640
  · rw [allThreadsR_cta h640] at hmem; unfold ctaProgR at hmem
    simp only [show ¬(t.1 < 512) from hge, ↓reduceIte] at hmem
    split_ifs at hmem
    · unfold tmaLeaderProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
      all_goals try (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact mbar_ne_empty_of_mod5 hEmpty (by rw [h.1.1]; simp [oWarp_mod5, oBar0_mod5])))
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h | h <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h <;> (first | exact mbar_ne_empty_of_qf (by decide) hEmpty h.1.1 | exact mbar_ne_empty_of_mod5 hEmpty (by rw [h.1.1]; simp [oCopySlot_mod5])))
        · cases hq0
      · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
        unfold tmaOuter at hj; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with (h | hq) | hfm2
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h | h <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h <;> (first | exact mbar_ne_empty_of_qf (Nat.mod_lt _ (by decide)) hEmpty h.1.1 | exact mbar_ne_empty_of_mod5 hEmpty (by rw [h.1.1]; simp [oCopySlot_mod5])))
          · cases hq
        · rcases List.mem_flatMap.mp hfm2 with ⟨k', _, hk'⟩
          unfold tmaInner at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with h | h | h | h <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact mbar_ne_empty_of_kf (Nat.mod_lt _ (by decide)) hEmpty h.1.1 | exact mbar_ne_empty_of_mod5 hEmpty (by rw [h.1.1]; simp [oCopySlot_mod5])))
    · unfold tma0FollowProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact mbar_ne_empty_of_mod5 hEmpty (by rw [h.1.1]; simp [oWarp_mod5, oBar0_mod5])))
    · unfold tmaOtherProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h | h) | (h | h) <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact mbar_ne_empty_of_mod5 hEmpty (by rw [h.1.1]; simp [oWarp_mod5, oBar0_mod5])))
  · have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
      have heq : (allThreadsR N K slots)[t.1]'t.2 =
          (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
        unfold allThreadsR; simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 by simp; omega)]
      rw [heq]; exact List.getElem_mem _
    unfold allCopies at hcp
    rcases List.mem_append.mp hcp with hq0 | hfm
    · split_ifs at hq0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
        rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact mbar_ne_empty_of_qf (by decide) hEmpty h1.1.1)))
      · cases hq0
    · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
      unfold outerCopies at hj; rcases List.mem_append.mp hj with hq | hkv
      · split_ifs at hq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact mbar_ne_empty_of_qf (Nat.mod_lt _ (by decide)) hEmpty h1.1.1)))
        · cases hq
      · rcases List.mem_flatMap.mp hkv with ⟨k', _, hk'⟩
        unfold kvCopies at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact mbar_ne_empty_of_kf (Nat.mod_lt _ (by decide)) hEmpty h1.1.1)))

theorem mqa2_noEarlyArrival (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (mqa2Model N K slots).NoEarlyArrival (mqa2Plan N K slots) := by
  intro o x y hx hy hxy
  rcases x with ⟨tx, ix⟩
  rcases y with ⟨ty, iy⟩
  simp only [mqa2Model, mqa2Plan, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act,
    List.getElem?_map] at hx hy hxy
  cases hxa : ((allThreadsR N K slots)[tx.1]'tx.2)[ix]? with
  | none => simp [hxa] at hx
  | some xa =>
    cases hya : ((allThreadsR N K slots)[ty.1]'ty.2)[iy]? with
    | none => simp [hya] at hy
    | some ya =>
      rcases xa with ⟨actx, nx, rkx⟩
      rcases ya with ⟨acty, ny, rky⟩
      simp only [hxa, hya] at hx hy hxy
      obtain ⟨amtx, rfl⟩ : ∃ a, actx = .contrib o a := by
        cases actx with | contrib o' a => simp at hx; subst hx; exact ⟨a, rfl⟩ | _ => simp at hx
      obtain ⟨amty, rfl⟩ : ∃ a, acty = .contrib o a := by
        cases acty with | contrib o' a => simp at hy; subst hy; exact ⟨a, rfl⟩ | _ => simp at hy
      have hCx := classify_contrib N K slots hxa
      have hCy := classify_contrib N K slots hya
      let t0 : Fin (allThreadsR N K slots).size := ⟨0, Nat.lt_of_lt_of_le (by decide) (size_allThreadsR_ge N K slots)⟩
      let t512 : Fin (allThreadsR N K slots).size := ⟨512, Nat.lt_of_lt_of_le (by decide) (size_allThreadsR_ge N K slots)⟩
      have hcta_amt1 : ∀ (t : Nat) (o' amt' : Nat) (n' : ℤ) (rk' : Nat),
          (SyncAct.contrib o' amt', n', rk') ∈ ctaProgR N K slots t → amt' = 1 := by
        intro t o' amt' n' rk' hmem
        unfold ctaProgR at hmem
        split_ifs at hmem
        · unfold mathProg mkWarpSync mkBar0 at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
            unfold mathOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with (h | hfm2) | h
            · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
            · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
              unfold mathInner mkWarpSync at hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
                (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
                (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> exact h.1.2)
            · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
        · unfold tmaLeaderProg mkWarpSync mkBar0 at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · split_ifs at hq0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
              rcases hq0 with h | h | h <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2)
            · cases hq0
          · simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
            unfold tmaOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with (h | hq) | hfm2
            · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
            · split_ifs at hq
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with h | h | h <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq] at h; exact h.1.2)
              · cases hq
            · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
              unfold tmaInner at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with h | h | h | h <;>
                (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> exact h.1.2)
        · unfold tma0FollowProg mkWarpSync mkBar0 at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
            (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> exact h.1.2)
        · unfold tmaOtherProg mkWarpSync mkBar0 at hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with (h | h) | (h | h) <;>
            (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h <;> exact h.1.2)
      -- Handle `oWarp` cleanly in one shot!
      have handleWarp : ∀ w, o = oWarp w → 0 ≤ nx → (mqa2Model N K slots).Before (mqa2Plan N K slots) (tx, ix) (ty, iy) := by
        intro w rfl h0
        have hamty : amty = 1 := by
          have hmem := List.mem_of_getElem? hya
          by_cases hcta : ty.1 < 640
          · rw [allThreadsR_cta hcta] at hmem; exact hcta_amt1 ty.1 _ _ _ _ hmem
          · exfalso
            have hcp : (allThreadsR N K slots)[ty.1]'ty.2 ∈ allCopies N K slots := by
              have heq : (allThreadsR N K slots)[ty.1]'ty.2 =
                  (allCopies N K slots)[ty.1 - 640]'(by unfold allThreadsR at ty; have := ty.2; simp at this; omega) := by
                unfold allThreadsR; simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ ty.1 by simp; omega)]
              rw [heq]; exact List.getElem_mem _
            unfold allCopies at hcp
            rcases List.mem_append.mp hcp with hq0 | hfm
            · split_ifs at hq0
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
                rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oQFull_mod5] at this; done))))
              · cases hq0
            · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
              unfold outerCopies at hi; rcases List.mem_append.mp hi with hq | hkv
              · split_ifs at hq
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oQFull_mod5] at this; done))))
                · cases hq
              · rcases List.mem_flatMap.mp hkv with ⟨k₀, _, hk⟩
                unfold kvCopies at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | (have := congrArg (· % 5) h1.1.1; simp [oWarp_mod5, oKVFull_mod5] at this; done))))
        subst hamty
        obtain ⟨j, rk₁, hj, hlt⟩ := exists_warp_waitRound_lt hya h0 (by omega)
        exact (before_of_phase_same hxa hj (Or.inr rfl)).trans (before_of_same_thread_rank hj hya hlt)
      have hsingle : nx = 0 → (o % 5 = 2 ∨ o % 5 = 3) → False := by
        intro hnx0 hmod
        rcases hCy with ⟨ho2, hny, _⟩ | ⟨_, _, ho2, _⟩ | ⟨ho2, _⟩ | ⟨_, _, _, ho2, _⟩ |
          ⟨_, _, _, _, _, _, ho2, hny, _⟩ | ⟨_, ho2, hny, _⟩ | ⟨_, ho2, hny, _⟩ | ⟨_, _, ho2, hny, _⟩ |
          ⟨_, _, ho2, hny, _⟩ | ⟨_, _, _, _, ho2, hny, _⟩ | ⟨_, _, _, _, ho2, hny, _⟩ | ⟨_, ho2, _⟩ |
          ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩
        all_goals
          first
          | omega
          | (rw [ho2] at hmod; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at hmod; omega)
      -- Now dispatch on `hCx`: all single-phase objects contradict `nx < ny` immediately!
      rcases hCx with
        ⟨ho, hnx, _⟩ |
        ⟨w1, hw1, ho, h1⟩ |
        ⟨ho, h1⟩ |
        ⟨w1, _, _, ho, hnx, _⟩ |
        ⟨wg1, _, _, _, _, _, ho, hnx, _⟩ |
        ⟨_, ho, hnx, _⟩ |
        ⟨_, ho, hnx, _⟩ |
        ⟨_, _, ho, hnx, _⟩ |
        ⟨_, _, ho, hnx, _⟩ |
        ⟨_, _, _, _, ho, hnx, _⟩ |
        ⟨_, _, _, _, ho, hnx, _⟩ |
        ⟨hN1, ho, hnx, _⟩ |
        ⟨i1, hi1, ho, hnx, _⟩ |
        ⟨i1, hi1, ho, hnx, _⟩ |
        ⟨i1, hi1, k1, hk1, ho, hnx, _⟩ |
        ⟨i1, hi1, k1, hk1, ho, hnx, _⟩
      -- 1. oBar0: ny = 0, contradicts nx = 0 < ny
      · rcases hCy with ⟨_, hny, _⟩ | ⟨_, _, ho2, _⟩ | ⟨ho2, _⟩ | ⟨_, _, _, ho2, _⟩ |
          ⟨_, _, _, _, _, _, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ <;>
          try (exfalso; rw [ho] at ho2; have := congrArg (· % 5) ho2; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at this; omega)
        omega
      -- 2. oWarp (< 16)
      · exact handleWarp w1 ho (by rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;> omega)
      -- 3. oWarp 16
      · exact handleWarp 16 ho (by rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
      -- 4. oWarp (17..19)
      · exact handleWarp w1 ho (by omega)
      -- 5..11. oWg and oCopySlot (all phase 0 only!)
      · exact False.elim (hsingle hnx (Or.inr (by rw [ho]; exact oWg_mod5 _ _)))
      · exact False.elim (hsingle hnx (Or.inl (by rw [ho]; exact oCopySlot_mod5 _)))
      · exact False.elim (hsingle hnx (Or.inl (by rw [ho]; exact oCopySlot_mod5 _)))
      · exact False.elim (hsingle hnx (Or.inl (by rw [ho]; exact oCopySlot_mod5 _)))
      · exact False.elim (hsingle hnx (Or.inl (by rw [ho]; exact oCopySlot_mod5 _)))
      · exact False.elim (hsingle hnx (Or.inl (by rw [ho]; exact oCopySlot_mod5 _)))
      · exact False.elim (hsingle hnx (Or.inl (by rw [ho]; exact oCopySlot_mod5 _)))
      -- 12. oQFull 0 (j₁ = 0) → y is oQFull 0 at iter i₂ (`i₂ + 1 ≥ 3`, so `2 ≤ i₂`)
      · rcases hCy with ⟨ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨ho2, _⟩ | ⟨_, _, _, ho2, _⟩ |
          ⟨_, _, _, _, _, _, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, ho2, hny, _⟩ | ⟨i2, hi2, ho2, hny, _⟩ |
          ⟨_, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ <;>
          try (exfalso; rw [ho] at ho2; have := congrArg (· % 5) ho2; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at this; omega)
        · rw [ho] at ho2; have hs := oQFull_inj ho2
          have hi2_ge : 2 ≤ i2 := by omega
          obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by rw [math0_eq]; exact mem_mathProg_waitQ hN1)
          obtain ⟨ia0, hia0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by rw [math0_eq]; exact mem_mathProg_arrQ hN1)
          obtain ⟨iwt, hiwt⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by rw [tma512_eq]; exact mem_tmaLeader_waitQ (show 2 < N by omega))
          have hb1 := before_of_phase_same (by rw [ho, hnx] at hxa; exact hxa) hiw0 (Or.inl ⟨_, rfl⟩)
          have hb2 := before_of_same_thread_rank hiw0 hia0 (by dsimp; omega)
          have hb3 := before_of_phase_same hia0 hiwt (Or.inl ⟨_, rfl⟩)
          have hb4 := tma_waitQ_before_qFull_contrib (i₁ := 0) (i₂ := i2) (by rw [ho, ho2, hny] at hya; exact hya) hi2 (by omega) iwt hiwt
          exact hb1.trans (hb2.trans (hb3.trans hb4))
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_qe (by decide) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_kf (by decide) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_ke (by decide) (Nat.mod_lt _ (by decide)) ho2
      -- 13. oQFull ((i1 + 1) % 3) → y is oQFull ((i2 + 1) % 3) with i1 + 3 ≤ i2
      · rcases hCy with ⟨ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨ho2, _⟩ | ⟨_, _, _, ho2, _⟩ |
          ⟨_, _, _, _, _, _, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, ho2, hny, _⟩ | ⟨i2, hi2, ho2, hny, _⟩ |
          ⟨_, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ <;>
          try (exfalso; rw [ho] at ho2; have := congrArg (· % 5) ho2; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at this; omega)
        · rw [ho] at ho2; have hs := oQFull_inj ho2
          have hle : i1 + 3 ≤ i2 := by omega
          obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by rw [math0_eq]; exact mem_mathProg_waitQ hi1)
          obtain ⟨ia0, hia0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by rw [math0_eq]; exact mem_mathProg_arrQ hi1)
          obtain ⟨iwt, hiwt⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by rw [tma512_eq]; exact mem_tmaLeader_waitQ (show i1 + 3 < N by omega))
          have hb1 := before_of_phase_same (by rw [ho, hnx] at hxa; exact hxa) hiw0 (Or.inl ⟨_, rfl⟩)
          have hb2 := before_of_same_thread_rank hiw0 hia0 (by dsimp; omega)
          have hmod_eq : (i1 + 1) % 3 = (i1 + 3 + 1) % 3 := by omega
          have hph_eq : (((i1 + 1) / 3 : Nat) : ℤ) = (((i1 + 3 + 1) / 3 : Nat) : ℤ) - 1 := by omega
          have hiwt' : ((allThreadsR N K slots)[t512.1]'t512.2)[iwt]? =
              some (.waitParity (oQEmpty ((i1 + 1) % 3)) (parNat (((i1 + 1) / 3 : Nat) : ℤ)),
                (((i1 + 1) / 3 : Nat) : ℤ), outerRank K (i1 + 3) + 10) := by
            rw [← hmod_eq, ← hph_eq] at hiwt; exact hiwt
          have hb3 := before_of_phase_same hia0 hiwt' (Or.inl ⟨_, rfl⟩)
          have hb4 := tma_waitQ_before_qFull_contrib (i₁ := i1 + 1) (i₂ := i2)
            (by rw [ho, ho2, hny] at hya; exact hya) hi2 (by omega) iwt (by simpa [show i1 + 1 + 3 = i1 + 3 + 1 by omega, show i1 + 1 + 2 = i1 + 3 by omega] using hiwt)
          exact hb1.trans (hb2.trans (hb3.trans hb4))
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_qe (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
      -- 14. oQEmpty (i1 % 3) → y is oQEmpty (i2 % 3) on math thread `ty` (`i1 + 3 ≤ i2`)
      · rcases hCy with ⟨ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨ho2, _⟩ | ⟨_, _, _, ho2, _⟩ |
          ⟨_, _, _, _, _, _, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, ho2, hny, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨i2, hi2, ho2, hny, hrky⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ <;>
          try (exfalso; rw [ho] at ho2; have := congrArg (· % 5) ho2; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at this; omega)
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qf_qe (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · rw [ho] at ho2; have hs := oQEmpty_inj ho2
          have hle : i1 + 2 ≤ i2 - 1 := by omega
          have hi2_pos : 0 < i2 := by omega
          -- `ty` must be a math thread (`ty.1 < 512`)
          have hty512 : ty.1 < 512 :=
            contrib_mbarEmpty_lt_512 hya (Or.inl ⟨i2 % 3, Nat.mod_lt _ (by decide), by rw [ho, ho2]⟩)
          obtain ⟨iwt, hiwt⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by rw [tma512_eq]; exact mem_tmaLeader_waitQ (show i1 + 2 < N by omega))
          obtain ⟨iat, hiat⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by rw [tma512_eq]; exact mem_tmaLeader_arrQ (i := i2 - 1) (by omega))
          obtain ⟨iwy, hiwy⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[ty.1]'ty.2 by rw [allThreadsR_cta (by omega)]; unfold ctaProgR; simp only [hty512, ↓reduceIte]; exact mem_mathProg_waitQ hi2)
          have hmod1 : (i1 + 2 + 1) % 3 = i1 % 3 := by omega
          have hph1 : (((i1 + 2 + 1) / 3 : Nat) : ℤ) - 1 = ((i1 / 3 : Nat) : ℤ) := by omega
          have hiwt' : ((allThreadsR N K slots)[t512.1]'t512.2)[iwt]? =
              some (.waitParity (oQEmpty (i1 % 3)) (parNat ((i1 / 3 : Nat) : ℤ)),
                ((i1 / 3 : Nat) : ℤ), outerRank K (i1 + 2) + 10) := by
            rw [hmod1, hph1] at hiwt; exact hiwt
          have hb1 := before_of_phase_same (by rw [ho, hnx] at hxa; exact hxa) hiwt' (Or.inl ⟨_, rfl⟩)
          have hmo := outerRank_mono K hle
          have hb2 := before_of_same_thread_rank hiwt hiat (by dsimp; omega)
          have hiat' : ((allThreadsR N K slots)[t512.1]'t512.2)[iat]? =
              some (.contrib (oQFull (i2 % 3)) 1, ((i2 / 3 : Nat) : ℤ), outerRank K (i2 - 1) + 22) := by
            simpa [show i2 - 1 + 1 = i2 by omega] using hiat
          have hb3 := before_of_phase_same hiat' hiwy (Or.inl ⟨_, rfl⟩)
          have hb4 := before_of_same_thread_rank hiwy hya (by dsimp; omega)
          exact hb1.trans (hb2.trans (hb3.trans hb4))
        · exfalso; rw [ho] at ho2; exact mbar_disj_qe_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
        · exfalso; rw [ho] at ho2; exact mbar_disj_qe_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
      -- 15. oKVFull (g1 % 3) → y is oKVFull (g2 % 3) with g1 + 3 ≤ g2
      · rcases hCy with ⟨ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨ho2, _⟩ | ⟨_, _, _, ho2, _⟩ |
          ⟨_, _, _, _, _, _, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, ho2, hny, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨i2, hi2, k2, hk2, ho2, hny, _⟩ | ⟨_, _, _, _, ho2, _⟩ <;>
          try (exfalso; rw [ho] at ho2; have := congrArg (· % 5) ho2; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at this; omega)
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qf_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qe_kf (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · rw [ho] at ho2; have hs := oKVFull_inj ho2
          have hle : prefixSum K i1 + k1 + 3 ≤ prefixSum K i2 + k2 := by omega
          have hg1' : prefixSum K i1 + k1 + 3 < prefixSum K N :=
            Nat.lt_of_le_of_lt hle (prefixSum_add_lt hi2 hk2)
          obtain ⟨i1', hi1', k1', hk1', heq1'⟩ := exists_pair_of_lt_prefixSum hg1'
          obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by rw [math0_eq]; exact mem_mathProg_waitKV hi1 hk1)
          obtain ⟨ia0, hia0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by rw [math0_eq]; exact mem_mathProg_arrKV hi1 hk1)
          obtain ⟨iwt, hiwt⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by rw [tma512_eq]; exact mem_tmaLeader_waitKV hi1' hk1')
          have hb1 := before_of_phase_same (by rw [ho, hnx] at hxa; exact hxa) hiw0 (Or.inl ⟨_, rfl⟩)
          have hb2 := before_of_same_thread_rank hiw0 hia0 (by dsimp; omega)
          have hmod1 : (prefixSum K i1' + k1') % 3 = (prefixSum K i1 + k1) % 3 := by omega
          have hph1 : (((prefixSum K i1' + k1') / 3 : Nat) : ℤ) - 1 = (((prefixSum K i1 + k1) / 3 : Nat) : ℤ) := by omega
          have hiwt' : ((allThreadsR N K slots)[t512.1]'t512.2)[iwt]? =
              some (.waitParity (oKVEmpty ((prefixSum K i1 + k1) % 3)) (parNat (((prefixSum K i1 + k1) / 3 : Nat) : ℤ)),
                (((prefixSum K i1 + k1) / 3 : Nat) : ℤ), kvRank K i1' k1' + 10) := by
            rw [hmod1, hph1] at hiwt; exact hiwt
          have hb3 := before_of_phase_same hia0 hiwt' (Or.inl ⟨_, rfl⟩)
          have hb4 := tma_waitKV_before_kvFull_contrib (by rw [ho, ho2, hny] at hya; exact hya) hi1' hk1' hi2 hk2 (by omega) iwt hiwt
          exact hb1.trans (hb2.trans (hb3.trans hb4))
        · exfalso; rw [ho] at ho2; exact mbar_disj_kf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ho2
      -- 16. oKVEmpty (g1 % 3) → y is oKVEmpty (g2 % 3) on math thread `ty` (`g1 + 3 ≤ g2`)
      · rcases hCy with ⟨ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨ho2, _⟩ | ⟨_, _, _, ho2, _⟩ |
          ⟨_, _, _, _, _, _, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, ho2, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨_, _, _, _, ho2, _⟩ | ⟨_, _, _, _, ho2, _⟩ | ⟨_, ho2, hny, _⟩ | ⟨_, _, ho2, _⟩ | ⟨_, _, ho2, _⟩ |
          ⟨_, _, _, _, ho2, _⟩ | ⟨i2, hi2, k2, hk2, ho2, hny, hrky⟩ <;>
          try (exfalso; rw [ho] at ho2; have := congrArg (· % 5) ho2; simp only [oBar0_mod5, oWarp_mod5, oWg_mod5, oCopySlot_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5, oKVEmpty_mod5] at this; omega)
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · exfalso; rw [ho] at ho2; exact (mbar_disj_qe_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · exfalso; rw [ho] at ho2; exact (mbar_disj_kf_ke (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).symm ho2
        · rw [ho] at ho2; have hs := oKVEmpty_inj ho2
          have hle : prefixSum K i1 + k1 + 3 ≤ prefixSum K i2 + k2 := by omega
          have hg1' : prefixSum K i1 + k1 + 3 < prefixSum K N :=
            Nat.lt_of_le_of_lt hle (prefixSum_add_lt hi2 hk2)
          obtain ⟨i1', hi1', k1', hk1', heq1'⟩ := exists_pair_of_lt_prefixSum hg1'
          -- `ty` must be a math thread (`ty.1 < 512`)
          have hty512 : ty.1 < 512 :=
            contrib_mbarEmpty_lt_512 hya (Or.inr ⟨(prefixSum K i2 + k2) % 3, Nat.mod_lt _ (by decide), by rw [ho, ho2]⟩)
          obtain ⟨iwt, hiwt⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by rw [tma512_eq]; exact mem_tmaLeader_waitKV hi1' hk1')
          obtain ⟨iat, hiat⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by rw [tma512_eq]; exact mem_tmaLeader_arrKV hi2 hk2)
          obtain ⟨iwy, hiwy⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[ty.1]'ty.2 by rw [allThreadsR_cta (by omega)]; unfold ctaProgR; simp only [hty512, ↓reduceIte]; exact mem_mathProg_waitKV hi2 hk2)
          have hmod1 : (prefixSum K i1' + k1') % 3 = (prefixSum K i1 + k1) % 3 := by omega
          have hph1 : (((prefixSum K i1' + k1') / 3 : Nat) : ℤ) - 1 = (((prefixSum K i1 + k1) / 3 : Nat) : ℤ) := by omega
          have hiwt' : ((allThreadsR N K slots)[t512.1]'t512.2)[iwt]? =
              some (.waitParity (oKVEmpty ((prefixSum K i1 + k1) % 3)) (parNat (((prefixSum K i1 + k1) / 3 : Nat) : ℤ)),
                (((prefixSum K i1 + k1) / 3 : Nat) : ℤ), kvRank K i1' k1' + 10) := by
            rw [hmod1, hph1] at hiwt; exact hiwt
          have hb1 := before_of_phase_same (by rw [ho, hnx] at hxa; exact hxa) hiwt' (Or.inl ⟨_, rfl⟩)
          have hi_le := pair_le_of_prefixSum_le hk2 (by omega : prefixSum K i1' + k1' ≤ prefixSum K i2 + k2)
          have hkv_le : kvRank K i1' k1' ≤ kvRank K i2 k2 := by rw [kvRank_eq, kvRank_eq]; omega
          have hb2 := before_of_same_thread_rank hiwt hiat (by dsimp; omega)
          have hb3 := before_of_phase_same hiat hiwy (Or.inl ⟨_, rfl⟩)
          have hb4 := before_of_same_thread_rank hiwy hya (by dsimp; omega)
          exact hb1.trans (hb2.trans (hb3.trans hb4))

private theorem wait_owner_of_mem {N : Nat} {K : Nat → Nat} {slots : Mqa2Slots N K}
    {tw : Fin (allThreadsR N K slots).size} {iw o : Nat} {actw : SyncAct} {nw : ℤ} {rkw : Nat}
    (hxw : ((allThreadsR N K slots)[tw.1]'tw.2)[iw]? = some (actw, nw, rkw))
    (hact : (∃ p, actw = .waitParity o p) ∨ actw = .waitRound o) :
    (tw.1 < 512 ∧ (o = oBar0 ∨ o = oWarp (tw.1 / 32) ∨ (∃ s < 3, o = oQFull s) ∨
      (∃ s < 3, o = oKVFull s) ∨ (∃ wg < 4, ∃ g, o = oWg wg g))) ∨
    (tw.1 = 512 ∧ (o = oBar0 ∨ o = oWarp 16 ∨ (∃ s < 3, o = oQEmpty s) ∨
      (∃ s < 3, o = oKVEmpty s))) ∨
    (512 < tw.1 ∧ tw.1 < 544 ∧ (o = oBar0 ∨ o = oWarp 16)) ∨
    (544 ≤ tw.1 ∧ tw.1 < 640 ∧ (o = oBar0 ∨ o = oWarp (tw.1 / 32))) ∨
    (640 ≤ tw.1 ∧ ∃ c, o = oCopySlot c) := by
  have hmem := List.mem_of_getElem? hxw
  by_cases h640 : tw.1 < 640
  · rw [allThreadsR_cta h640] at hmem; unfold ctaProgR at hmem
    split_ifs at hmem with h512 h512eq h544
    · left; refine ⟨h512, ?_⟩
      unfold mathProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hact with ⟨p, rfl⟩ | rfl
      · rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm
        all_goals try (simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h)
        rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
        unfold mathOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (h | hfm2) | h
        · simp only [Prod.mk.injEq, SyncAct.waitParity.injEq] at h
          exact Or.inr (Or.inr (Or.inl ⟨i₀ % 3, Nat.mod_lt _ (by decide), h.1.1⟩))
        · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
          unfold mathInner mkWarpSync at hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
            (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
            (simp only [Prod.mk.injEq, SyncAct.waitParity.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(prefixSum K i₀ + k₀) % 3, Nat.mod_lt _ (by decide), h.1.1⟩))) | exact Or.inr (Or.inr (Or.inr (Or.inr ⟨tw.1 / 128, by omega, prefixSum K i₀ + k₀, h.1.1⟩)))))
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm
        all_goals try (simp only [Prod.mk.injEq, SyncAct.waitRound.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact Or.inl h.1 | exact Or.inr (Or.inl h.1)))
        rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
        unfold mathOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (h | hfm2) | h
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
        · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
          unfold mathInner mkWarpSync at hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
            (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
            (simp only [Prod.mk.injEq, SyncAct.waitRound.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact Or.inr (Or.inl h.1)))
        · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
    · right; left; refine ⟨h512eq, ?_⟩
      unfold tmaLeaderProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hact with ⟨p, rfl⟩ | rfl
      · rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
        all_goals try (simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h)
        · split_ifs at hq0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
            rcases hq0 with h | h | h <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · cases hq0
        · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
          unfold tmaOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (h | hq) | hfm2
          · simp only [Prod.mk.injEq, SyncAct.waitParity.injEq] at h
            exact Or.inr (Or.inr (Or.inl ⟨(i₀ + 1) % 3, Nat.mod_lt _ (by decide), h.1.1⟩))
          · split_ifs at hq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with h | h | h <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
            · cases hq
          · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
            unfold tmaInner at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with h | h | h | h <;>
              (simp only [Prod.mk.injEq, SyncAct.waitParity.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact Or.inr (Or.inr (Or.inr ⟨(prefixSum K i₀ + k₀) % 3, Nat.mod_lt _ (by decide), h.1.1⟩))))
      · rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm
        all_goals try (simp only [Prod.mk.injEq, SyncAct.waitRound.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact Or.inl h.1 | exact Or.inr (Or.inl h.1)))
        · split_ifs at hq0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
            rcases hq0 with h | h | h <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · cases hq0
        · rcases List.mem_flatMap.mp hfm with ⟨i₀, _, hi⟩
          unfold tmaOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (h | hq) | hfm2
          · simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
          · split_ifs at hq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with h | h | h <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
            · cases hq
          · rcases List.mem_flatMap.mp hfm2 with ⟨k₀, _, hk⟩
            unfold tmaInner at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with h | h | h | h <;> simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
    · right; right; left; refine ⟨by omega, h544, ?_⟩
      unfold tma0FollowProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hact with ⟨p, rfl⟩ | rfl
      · rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
          simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;>
          (simp only [Prod.mk.injEq, SyncAct.waitRound.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact Or.inl h.1 | exact Or.inr h.1))
    · right; right; right; left; refine ⟨by omega, h640, ?_⟩
      unfold tmaOtherProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hact with ⟨p, rfl⟩ | rfl
      · rcases hmem with (h | h) | (h | h) <;>
          simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      · rcases hmem with (h | h) | (h | h) <;>
          (simp only [Prod.mk.injEq, SyncAct.waitRound.injEq, reduceCtorEq, false_and, and_false] at h <;> (first | exact False.elim h | exact False.elim h.1 | exact Or.inl h.1 | exact Or.inr h.1))
  · right; right; right; right; refine ⟨by omega, ?_⟩
    have hcp : (allThreadsR N K slots)[tw.1]'tw.2 ∈ allCopies N K slots := by
      have heq : (allThreadsR N K slots)[tw.1]'tw.2 =
          (allCopies N K slots)[tw.1 - 640]'(by unfold allThreadsR at tw; have := tw.2; simp at this; omega) := by
        unfold allThreadsR; simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ tw.1 by simp; omega)]
      rw [heq]; exact List.getElem_mem _
    unfold allCopies at hcp
    rcases hact with ⟨p, rfl⟩ | rfl
    · rcases List.mem_append.mp hcp with hq0 | hfm
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.waitParity.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact ⟨_, h1.1.1⟩)))
        · cases hq0
      · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
        unfold outerCopies at hj; rcases List.mem_append.mp hj with hq | hkv
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.waitParity.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact ⟨_, h1.1.1⟩)))
          · cases hq
        · rcases List.mem_flatMap.mp hkv with ⟨k', _, hk'⟩
          unfold kvCopies at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (simp only [Prod.mk.injEq, SyncAct.waitParity.injEq, reduceCtorEq, false_and, and_false] at h1 <;> (first | exact False.elim h1 | exact False.elim h1.1 | exact ⟨_, h1.1.1⟩)))
    · exfalso
      rcases List.mem_append.mp hcp with hq0 | hfm
      · split_ifs at hq0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
          rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;>
            simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1)
        · cases hq0
      · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
        unfold outerCopies at hj; rcases List.mem_append.mp hj with hq | hkv
        · split_ifs at hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;>
              simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1)
          · cases hq
        · rcases List.mem_flatMap.mp hkv with ⟨k', _, hk'⟩
          unfold kvCopies at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
          rcases hk' with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;>
            simp only [Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h1)

theorem mqa2_noLapping (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (mqa2Model N K slots).NoLapping (mqa2Plan N K slots) := by
  intro o w hw hph
  rcases w with ⟨tw, iw⟩
  simp only [mqa2Model, mqa2Plan, SyncModel.waitObj?, SyncModel.actAt, SyncModel.act,
    List.getElem?_map] at hw hph
  cases hxw : ((allThreadsR N K slots)[tw.1]'tw.2)[iw]? with
  | none => simp [hxw] at hw
  | some xw =>
    rcases xw with ⟨actw, nw, rkw⟩
    simp only [hxw] at hw hph
    have hact : (∃ p, actw = .waitParity o p) ∨ actw = .waitRound o := by
      cases actw with
      | contrib _ _ => simp at hw
      | waitParity o' p => simp at hw; subst hw; exact Or.inl ⟨p, rfl⟩
      | waitRound o' => simp at hw; subst hw; exact Or.inr rfl
    have hown := wait_owner_of_mem hxw hact
    let t0 : Fin (allThreadsR N K slots).size := ⟨0, Nat.lt_of_lt_of_le (by decide) (size_allThreadsR_ge N K slots)⟩
    let t512 : Fin (allThreadsR N K slots).size := ⟨512, Nat.lt_of_lt_of_le (by decide) (size_allThreadsR_ge N K slots)⟩
    rcases classify_wait N K slots hxw hact with
      ⟨rfl, rfl, rfl⟩ |
      ⟨w0, hw16, rfl, hcases⟩ |
      ⟨rfl, hcases⟩ |
      ⟨w0, hw17, hw20, rfl, rfl, rfl⟩ |
      ⟨wg, hwg, i, hi, k, hk, rfl, rfl, rfl⟩ |
      ⟨hN, rfl, rfl, rfl⟩ |
      ⟨hN, rfl, rfl, rfl⟩ |
      ⟨i, hi1, rfl, rfl, rfl⟩ |
      ⟨i, hi1, rfl, rfl, rfl⟩ |
      ⟨i, hi, k, hk, rfl, rfl, rfl⟩ |
      ⟨i, hi, k, hk, rfl, rfl, rfl⟩ |
      ⟨i, hi, rfl, rfl, rfl⟩ |
      ⟨i, hi, rfl, rfl, rfl⟩ |
      ⟨i, hi, k, hk, rfl, rfl, rfl⟩ |
      ⟨i, hi, k, hk, rfl, rfl, rfl⟩
    -- 1. oBar0: phases = 1, impossible
    · rw [mqa2Phases_bar0] at hph; omega
    -- 2. oWarp (< 16): next phase contrib is in the same thread `tw`!
    · rw [mqa2Phases_warp] at hph; simp only [hw16, ↓reduceIte] at hph
      have htw512 : tw.1 < 512 ∧ tw.1 / 32 = w0 := by
        rcases hown with ⟨h512, ho⟩ | ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨h544, _, ho⟩ | ⟨_, c, hc⟩
        · rcases ho with ho | ho | ⟨s, _, ho⟩ | ⟨s, _, ho⟩ | ⟨wg, _, g, ho⟩
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oBar0_mod5] at this
          · exact ⟨h512, (oWarp_inj ho).symm⟩
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oQFull_mod5] at this
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oKVFull_mod5] at this
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oWg_mod5] at this
        · exfalso; rcases ho with ho | ho | ⟨s, _, ho⟩ | ⟨s, _, ho⟩
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oBar0_mod5] at this
          · have := oWarp_inj ho; omega
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oQEmpty_mod5] at this
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oKVEmpty_mod5] at this
        · exfalso; rcases ho with ho | ho
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oBar0_mod5] at this
          · have := oWarp_inj ho; omega
        · exfalso; rcases ho with ho | ho
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oBar0_mod5] at this
          · have := oWarp_inj ho; omega
        · exfalso; have := congrArg (· % 5) hc; simp [oWarp_mod5, oCopySlot_mod5] at this
      have hprog : (allThreadsR N K slots)[tw.1]'tw.2 = mathProg N K (tw.1 / 128) w0 := by
        rw [allThreadsR_cta (by omega)]; unfold ctaProgR; simp [htw512.1, htw512.2]
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, k, hk, d, hd, rfl, rfl⟩
      · have hm : (.contrib (oWarp w0) 1, (1 : ℤ), 60) ∈ (allThreadsR N K slots)[tw.1]'tw.2 := by
          rw [hprog]; unfold mathProg mkWarpSync; simp
        obtain ⟨iy, hiy⟩ := List.mem_iff_getElem?.mp hm
        exact ⟨(tw, iy), by simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiy],
          by simp [mqa2Plan, hxw, hiy], before_of_same_thread_rank hxw hiy (by dsimp; omega)⟩
      · have hG : 0 < prefixSum K N := by omega
        obtain ⟨i₀, hi₀, k₀, hk₀, heq₀⟩ := exists_pair_of_lt_prefixSum hG
        have hm : (.contrib (oWarp w0) 1, (2 : ℤ), kvRank K i₀ k₀ + 80) ∈ (allThreadsR N K slots)[tw.1]'tw.2 := by
          rw [hprog]; unfold mathProg; apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨i₀, List.mem_range.mpr hi₀, ?_⟩
          unfold mathOuter; apply List.mem_append_left; apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨k₀, List.mem_range.mpr hk₀, ?_⟩
          unfold mathInner mkWarpSync; simp [heq₀]
        obtain ⟨iy, hiy⟩ := List.mem_iff_getElem?.mp hm
        exact ⟨(tw, iy), by simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiy],
          by simp [mqa2Plan, hxw, hiy], before_of_same_thread_rank hxw hiy (by dsimp; unfold kvRank outerRank; omega)⟩
      · have hnext : (2 + 8 * (prefixSum K i + k) + d + 1 - 2) / 8 < prefixSum K N := by omega
        obtain ⟨i', hi', k', hk', heq'⟩ := exists_pair_of_lt_prefixSum hnext
        let d' := (d + 1) % 8
        have hd' : d' < 8 := Nat.mod_lt _ (by decide)
        have hph' : ((2 + 8 * (prefixSum K i' + k') + d' : Nat) : ℤ) = ((2 + 8 * (prefixSum K i + k) + d : Nat) : ℤ) + 1 := by omega
        have hm : (.contrib (oWarp w0) 1, ((2 + 8 * (prefixSum K i' + k') + d' : Nat) : ℤ), kvRank K i' k' + 80 + 2 * d') ∈
            (allThreadsR N K slots)[tw.1]'tw.2 := by
          rw [hprog]; unfold mathProg; apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨i', List.mem_range.mpr hi', ?_⟩
          unfold mathOuter; apply List.mem_append_left; apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨k', List.mem_range.mpr hk', ?_⟩
          unfold mathInner mkWarpSync; interval_cases d' <;> simp [Nat.add_assoc]
        obtain ⟨iy, hiy⟩ := List.mem_iff_getElem?.mp hm
        refine ⟨(tw, iy), by simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiy],
          by simp [mqa2Plan, hxw, hiy, hph'], before_of_same_thread_rank hxw hiy ?_⟩
        dsimp only
        have hi_le := pair_le_of_prefixSum_le hk' (show prefixSum K i + k ≤ prefixSum K i' + k' by omega)
        rw [kvRank_eq, kvRank_eq]
        by_cases hgeq : prefixSum K i + k = prefixSum K i' + k'
        · obtain ⟨rfl, rfl⟩ := prefixSum_inj hk hk' hgeq; omega
        · omega
    -- 3. oWarp 16: next phase contrib is in the same thread `tw` (leader or follower)!
    · rw [mqa2Phases_warp] at hph; simp only [show ¬(16 < 16) by decide, beq_self_eq_true, ↓reduceIte] at hph
      have htw16 : (allThreadsR N K slots)[tw.1]'tw.2 = tmaLeaderProg N K slots ∨
          (allThreadsR N K slots)[tw.1]'tw.2 = tma0FollowProg := by
        rcases hown with ⟨h512, ho⟩ | ⟨h512eq, _⟩ | ⟨hgt, h544, _⟩ | ⟨h544, _, ho⟩ | ⟨_, c, hc⟩
        · exfalso; rcases ho with ho | ho | ⟨s, _, ho⟩ | ⟨s, _, ho⟩ | ⟨wg, _, g, ho⟩
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oBar0_mod5] at this
          · have := oWarp_inj ho; omega
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oQFull_mod5] at this
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oKVFull_mod5] at this
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oWg_mod5] at this
        · left; rw [allThreadsR_cta (by omega)]; unfold ctaProgR; simp [h512eq]
        · right; rw [allThreadsR_cta (by omega)]; unfold ctaProgR
          simp only [show ¬(tw.1 < 512) by omega, show ¬(tw.1 = 512) by omega, h544, ↓reduceIte]
        · exfalso; rcases ho with ho | ho
          · have := congrArg (· % 5) ho; simp [oWarp_mod5, oBar0_mod5] at this
          · have := oWarp_inj ho; omega
        · exfalso; have := congrArg (· % 5) hc; simp [oWarp_mod5, oCopySlot_mod5] at this
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm : (.contrib (oWarp 16) 1, (1 : ℤ), 20) ∈ (allThreadsR N K slots)[tw.1]'tw.2 := by
          rcases htw16 with h | h <;> (rw [h]; simp [tmaLeaderProg, tma0FollowProg, mkWarpSync])
        obtain ⟨iy, hiy⟩ := List.mem_iff_getElem?.mp hm
        exact ⟨(tw, iy), by simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiy],
          by simp [mqa2Plan, hxw, hiy], before_of_same_thread_rank hxw hiy (by dsimp; omega)⟩
      · have hm : (.contrib (oWarp 16) 1, (2 : ℤ), 30) ∈ (allThreadsR N K slots)[tw.1]'tw.2 := by
          rcases htw16 with h | h <;> (rw [h]; simp [tmaLeaderProg, tma0FollowProg, mkWarpSync])
        obtain ⟨iy, hiy⟩ := List.mem_iff_getElem?.mp hm
        exact ⟨(tw, iy), by simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiy],
          by simp [mqa2Plan, hxw, hiy], before_of_same_thread_rank hxw hiy (by dsimp; omega)⟩
      · have hm : (.contrib (oWarp 16) 1, (3 : ℤ), 60) ∈ (allThreadsR N K slots)[tw.1]'tw.2 := by
          rcases htw16 with h | h <;> (rw [h]; simp [tmaLeaderProg, tma0FollowProg, mkWarpSync])
        obtain ⟨iy, hiy⟩ := List.mem_iff_getElem?.mp hm
        exact ⟨(tw, iy), by simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiy],
          by simp [mqa2Plan, hxw, hiy], before_of_same_thread_rank hxw hiy (by dsimp; omega)⟩
      · have hm : (.contrib (oWarp 16) 1, (4 : ℤ), 80) ∈ (allThreadsR N K slots)[tw.1]'tw.2 := by
          rcases htw16 with h | h <;> (rw [h]; simp [tmaLeaderProg, tma0FollowProg, mkWarpSync])
        obtain ⟨iy, hiy⟩ := List.mem_iff_getElem?.mp hm
        exact ⟨(tw, iy), by simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiy],
          by simp [mqa2Plan, hxw, hiy], before_of_same_thread_rank hxw hiy (by dsimp; omega)⟩
      · omega
    -- 4..11. oWarp(17..19), oWg, oCopySlot: phases = 1, impossible
    · rw [mqa2Phases_warp] at hph; simp only [beq_iff_eq] at hph; split_ifs at hph <;> omega
    · rw [mqa2Phases_wg N K slots hwg (prefixSum_add_lt hi hk)] at hph; omega
    · rw [mqa2Phases_copySlot, slots.tag_q0A] at hph; simp [hN] at hph
    · rw [mqa2Phases_copySlot, slots.tag_q0B] at hph; simp [hN] at hph
    · rw [mqa2Phases_copySlot, slots.tag_qA i (by omega)] at hph; simp [hi1] at hph
    · rw [mqa2Phases_copySlot, slots.tag_qB i (by omega)] at hph; simp [hi1] at hph
    · rw [mqa2Phases_copySlot, slots.tag_kvA i hi k hk] at hph; simp [hi, hk] at hph
    · rw [mqa2Phases_copySlot, slots.tag_kvB i hi k hk] at hph; simp [hi, hk] at hph
    -- 12. oQFull (i % 3): math `tw` iter `i` → arrQ `tw` iter `i` → tma512 waitQ iter `i+2` → tma512 arrQ iter `i+2`
    · rw [mqa2Phases_qFull N K slots (Nat.mod_lt i (by decide))] at hph
      have hi3 : i + 3 < N := by
        have hlt : i / 3 + 1 < stagePhases N (i % 3) := by omega
        have := (stagePhases_iff (Nat.mod_lt i (by decide))).mp hlt; omega
      have htw512 : tw.1 < 512 := by
        rcases hown with ⟨h512, _⟩ | ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨_, _, ho⟩ | ⟨_, c, hc⟩
        · exact h512
        · exfalso; rcases ho with ho | ho | ⟨s, hs, ho⟩ | ⟨s, hs, ho⟩
          · have := congrArg (· % 5) ho; simp [oQFull_mod5, oBar0_mod5] at this
          · have := congrArg (· % 5) ho; simp [oQFull_mod5, oWarp_mod5] at this
          · exact mbar_disj_qf_qe (Nat.mod_lt _ (by decide)) hs ho
          · exact mbar_disj_qf_ke (Nat.mod_lt _ (by decide)) hs ho
        · exfalso; rcases ho with ho | ho <;> (have := congrArg (· % 5) ho; simp [oQFull_mod5, oBar0_mod5, oWarp_mod5] at this)
        · exfalso; rcases ho with ho | ho <;> (have := congrArg (· % 5) ho; simp [oQFull_mod5, oBar0_mod5, oWarp_mod5] at this)
        · exfalso; have := congrArg (· % 5) hc; simp [oQFull_mod5, oCopySlot_mod5] at this
      obtain ⟨ia, hia⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[tw.1]'tw.2 by
        rw [allThreadsR_cta (by omega)]; unfold ctaProgR; simp only [htw512, ↓reduceIte]; exact mem_mathProg_arrQ hi)
      obtain ⟨iwt, hiwt⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by
        rw [tma512_eq]; exact mem_tmaLeader_waitQ (i := i + 2) (by omega))
      obtain ⟨iat, hiat⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by
        rw [tma512_eq]; exact mem_tmaLeader_arrQ (i := i + 2) (by omega))
      have hb1 := before_of_same_thread_rank hxw hia (by dsimp; omega)
      have hmod1 : (i + 2 + 1) % 3 = i % 3 := by omega
      have hph1 : (((i + 2 + 1) / 3 : Nat) : ℤ) - 1 = ((i / 3 : Nat) : ℤ) := by omega
      have hiwt' : ((allThreadsR N K slots)[t512.1]'t512.2)[iwt]? =
          some (.waitParity (oQEmpty (i % 3)) (parNat ((i / 3 : Nat) : ℤ)),
            ((i / 3 : Nat) : ℤ), outerRank K (i + 2) + 10) := by
        rw [hmod1, hph1] at hiwt; exact hiwt
      have hb2 := before_of_phase_same hia hiwt' (Or.inl ⟨_, rfl⟩)
      have hb3 := before_of_same_thread_rank hiwt hiat (by dsimp; omega)
      refine ⟨(t512, iat), ?_, ?_, hb1.trans (hb2.trans hb3)⟩
      · simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiat,
          show (i + 2 + 1) % 3 = i % 3 by omega]
      · simp [mqa2Plan, hxw, hiat]; omega
    -- 13. oQEmpty ((i+1)%3): tma512 iter `i` → tma512 arrQ iter `i` → math0 waitQ iter `i+1` → math0 arrQ iter `i+1`
    · rw [mqa2Phases_qEmpty N K slots (Nat.mod_lt (i + 1) (by decide))] at hph
      have hi1 : i + 1 < N := by
        have hlt : (i + 1) / 3 < stagePhases N ((i + 1) % 3) := by omega
        have := (stagePhases_iff (Nat.mod_lt (i + 1) (by decide))).mp hlt; omega
      have htw512 : tw = t512 := by
        apply Fin.ext
        rcases hown with ⟨_, ho⟩ | ⟨h512eq, _⟩ | ⟨_, _, ho⟩ | ⟨_, _, ho⟩ | ⟨_, c, hc⟩
        · exfalso; rcases ho with ho | ho | ⟨s, hs, ho⟩ | ⟨s, hs, ho⟩ | ⟨wg, _, g, ho⟩
          · have := congrArg (· % 5) ho; simp [oQEmpty_mod5, oBar0_mod5] at this
          · have := congrArg (· % 5) ho; simp [oQEmpty_mod5, oWarp_mod5] at this
          · exact mbar_disj_qf_qe hs (Nat.mod_lt _ (by decide)) ho.symm
          · exact mbar_disj_qe_kf (Nat.mod_lt _ (by decide)) hs ho
          · have := congrArg (· % 5) ho; simp [oQEmpty_mod5, oWg_mod5] at this
        · exact h512eq
        · exfalso; rcases ho with ho | ho <;> (have := congrArg (· % 5) ho; simp [oQEmpty_mod5, oBar0_mod5, oWarp_mod5] at this)
        · exfalso; rcases ho with ho | ho <;> (have := congrArg (· % 5) ho; simp [oQEmpty_mod5, oBar0_mod5, oWarp_mod5] at this)
        · exfalso; have := congrArg (· % 5) hc; simp [oQEmpty_mod5, oCopySlot_mod5] at this
      subst htw512
      obtain ⟨iat, hiat⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by
        rw [tma512_eq]; exact mem_tmaLeader_arrQ hi1)
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by
        rw [math0_eq]; exact mem_mathProg_waitQ hi1)
      obtain ⟨ia0, hia0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by
        rw [math0_eq]; exact mem_mathProg_arrQ hi1)
      have hb1 := before_of_same_thread_rank hxw hiat (by dsimp; omega)
      have hb2 := before_of_phase_same hiat hiw0 (Or.inl ⟨_, rfl⟩)
      have hb3 := before_of_same_thread_rank hiw0 hia0 (by dsimp; omega)
      refine ⟨(t0, ia0), ?_, ?_, hb1.trans (hb2.trans hb3)⟩
      · simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hia0]
      · simp [mqa2Plan, hxw, hia0]
    -- 14. oKVFull (g % 3): math `tw` at `(i, k)` → arrKV `tw` at `(i, k)` → tma512 waitKV at `g+3` → tma512 arrKV at `g+3`
    · rw [mqa2Phases_kvFull N K slots (Nat.mod_lt _ (by decide))] at hph
      have hg3 : prefixSum K i + k + 3 < prefixSum K N := by
        have hlt : (prefixSum K i + k) / 3 + 1 < stagePhases (prefixSum K N) ((prefixSum K i + k) % 3) := by omega
        have := (stagePhases_iff (Nat.mod_lt (prefixSum K i + k) (by decide))).mp hlt; omega
      obtain ⟨i', hi', k', hk', heq'⟩ := exists_pair_of_lt_prefixSum hg3
      have htw512 : tw.1 < 512 := by
        rcases hown with ⟨h512, _⟩ | ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨_, _, ho⟩ | ⟨_, c, hc⟩
        · exact h512
        · exfalso; rcases ho with ho | ho | ⟨s, hs, ho⟩ | ⟨s, hs, ho⟩
          · have := congrArg (· % 5) ho; simp [oKVFull_mod5, oBar0_mod5] at this
          · have := congrArg (· % 5) ho; simp [oKVFull_mod5, oWarp_mod5] at this
          · exact mbar_disj_qe_kf hs (Nat.mod_lt _ (by decide)) ho.symm
          · exact mbar_disj_kf_ke (Nat.mod_lt _ (by decide)) hs ho
        · exfalso; rcases ho with ho | ho <;> (have := congrArg (· % 5) ho; simp [oKVFull_mod5, oBar0_mod5, oWarp_mod5] at this)
        · exfalso; rcases ho with ho | ho <;> (have := congrArg (· % 5) ho; simp [oKVFull_mod5, oBar0_mod5, oWarp_mod5] at this)
        · exfalso; have := congrArg (· % 5) hc; simp [oKVFull_mod5, oCopySlot_mod5] at this
      obtain ⟨ia, hia⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[tw.1]'tw.2 by
        rw [allThreadsR_cta (by omega)]; unfold ctaProgR; simp only [htw512, ↓reduceIte]; exact mem_mathProg_arrKV hi hk)
      obtain ⟨iwt, hiwt⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by
        rw [tma512_eq]; exact mem_tmaLeader_waitKV hi' hk')
      obtain ⟨iat, hiat⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by
        rw [tma512_eq]; exact mem_tmaLeader_arrKV hi' hk')
      have hb1 := before_of_same_thread_rank hxw hia (by dsimp; omega)
      have hmod1 : (prefixSum K i' + k') % 3 = (prefixSum K i + k) % 3 := by omega
      have hph1 : (((prefixSum K i' + k') / 3 : Nat) : ℤ) - 1 = (((prefixSum K i + k) / 3 : Nat) : ℤ) := by omega
      have hiwt' : ((allThreadsR N K slots)[t512.1]'t512.2)[iwt]? =
          some (.waitParity (oKVEmpty ((prefixSum K i + k) % 3)) (parNat (((prefixSum K i + k) / 3 : Nat) : ℤ)),
            (((prefixSum K i + k) / 3 : Nat) : ℤ), kvRank K i' k' + 10) := by
        rw [hmod1, hph1] at hiwt; exact hiwt
      have hb2 := before_of_phase_same hia hiwt' (Or.inl ⟨_, rfl⟩)
      have hb3 := before_of_same_thread_rank hiwt hiat (by dsimp; omega)
      refine ⟨(t512, iat), ?_, ?_, hb1.trans (hb2.trans hb3)⟩
      · simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hiat,
          show (prefixSum K i' + k') % 3 = (prefixSum K i + k) % 3 by omega]
      · simp [mqa2Plan, hxw, hiat]; omega
    -- 15. oKVEmpty (g % 3): tma512 at `(i, k)` → tma512 arrKV at `(i, k)` → math0 waitKV at `(i, k)` → math0 arrKV at `(i, k)`
    · have htw512 : tw = t512 := by
        apply Fin.ext
        rcases hown with ⟨_, ho⟩ | ⟨h512eq, _⟩ | ⟨_, _, ho⟩ | ⟨_, _, ho⟩ | ⟨_, c, hc⟩
        · exfalso; rcases ho with ho | ho | ⟨s, hs, ho⟩ | ⟨s, hs, ho⟩ | ⟨wg, _, g, ho⟩
          · have := congrArg (· % 5) ho; simp [oKVEmpty_mod5, oBar0_mod5] at this
          · have := congrArg (· % 5) ho; simp [oKVEmpty_mod5, oWarp_mod5] at this
          · exact mbar_disj_qf_ke hs (Nat.mod_lt _ (by decide)) ho.symm
          · exact mbar_disj_kf_ke hs (Nat.mod_lt _ (by decide)) ho.symm
          · have := congrArg (· % 5) ho; simp [oKVEmpty_mod5, oWg_mod5] at this
        · exact h512eq
        · exfalso; rcases ho with ho | ho <;> (have := congrArg (· % 5) ho; simp [oKVEmpty_mod5, oBar0_mod5, oWarp_mod5] at this)
        · exfalso; rcases ho with ho | ho <;> (have := congrArg (· % 5) ho; simp [oKVEmpty_mod5, oBar0_mod5, oWarp_mod5] at this)
        · exfalso; have := congrArg (· % 5) hc; simp [oKVEmpty_mod5, oCopySlot_mod5] at this
      subst htw512
      obtain ⟨iat, hiat⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t512.1]'t512.2 by
        rw [tma512_eq]; exact mem_tmaLeader_arrKV hi hk)
      obtain ⟨iw0, hiw0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by
        rw [math0_eq]; exact mem_mathProg_waitKV hi hk)
      obtain ⟨ia0, hia0⟩ := List.mem_iff_getElem?.mp (show _ ∈ (allThreadsR N K slots)[t0.1]'t0.2 by
        rw [math0_eq]; exact mem_mathProg_arrKV hi hk)
      have hb1 := before_of_same_thread_rank hxw hiat (by dsimp; omega)
      have hb2 := before_of_phase_same hiat hiw0 (Or.inl ⟨_, rfl⟩)
      have hb3 := before_of_same_thread_rank hiw0 hia0 (by dsimp; omega)
      refine ⟨(t0, ia0), ?_, ?_, hb1.trans (hb2.trans hb3)⟩
      · simp [mqa2Model, SyncModel.contribObj?, SyncModel.actAt, SyncModel.act, hia0]
      · simp [mqa2Plan, hxw, hia0]

/-- Well-paired `waitRound` predicate on a ranked action list: every `waitRound o` at index `i`
has `0 < i` and `contrib o a` at index `i - 1` with the same phase number. -/
def ListWellPairedRound (xs : List RAct) : Prop :=
  ∀ i o n r, xs[i]? = some (.waitRound o, n, r) →
    0 < i ∧ ∃ a r', xs[i - 1]? = some (.contrib o a, n, r')

theorem listWellPairedRound_nil : ListWellPairedRound [] := by
  intro _ _ _ _ h; simp at h

theorem listWellPairedRound_of_no_round {xs : List RAct}
    (h : ∀ x ∈ xs, ∀ o, x.1 ≠ .waitRound o) : ListWellPairedRound xs := by
  intro i o n r hx
  exact absurd rfl (h _ (List.mem_of_getElem? hx) o)

theorem listWellPairedRound_pair (o a : Nat) (n : ℤ) (r₁ r₂ : Nat) :
    ListWellPairedRound [(.contrib o a, n, r₁), (.waitRound o, n, r₂)] := by
  intro i o' n' r hx
  cases i with
  | zero => simp at hx
  | succ i' =>
    cases i' with
    | zero => simp at hx; rcases hx with ⟨rfl, rfl, rfl⟩; exact ⟨by decide, a, r₁, rfl⟩
    | succ _ => simp at hx

theorem listWellPairedRound_append {xs ys : List RAct}
    (hx : ListWellPairedRound xs) (hy : ListWellPairedRound ys) :
    ListWellPairedRound (xs ++ ys) := by
  intro i o n r h
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h
    obtain ⟨hpos, a, r', hprev⟩ := hx i o n r h
    refine ⟨hpos, a, r', ?_⟩
    rw [List.getElem?_append_left (by omega)]; exact hprev
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    obtain ⟨hpos, a, r', hprev⟩ := hy (i - xs.length) o n r h
    refine ⟨by omega, a, r', ?_⟩
    rw [List.getElem?_append_right (by omega), show i - 1 - xs.length = i - xs.length - 1 by omega]
    exact hprev

theorem listWellPairedRound_flatMap {α : Type*} {l : List α} {f : α → List RAct}
    (hf : ∀ x ∈ l, ListWellPairedRound (f x)) : ListWellPairedRound (l.flatMap f) := by
  induction l with
  | nil => exact listWellPairedRound_nil
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact listWellPairedRound_append (hf x (List.mem_cons_self ..))
      (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)))

theorem mqa2_wellNumbered (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (mqa2Model N K slots).WellNumbered (mqa2Plan N K slots) := by
  refine ⟨?_, ?_⟩
  · -- parity
    intro t idx o p ha
    simp only [mqa2Model, mqa2Plan, SyncModel.act, List.getElem?_map] at ha ⊢
    cases hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? with
    | none => simp [hx] at ha
    | some x =>
      rcases x with ⟨act, n, rk⟩
      simp only [hx, Option.map_some, Option.some.injEq] at ha
      subst ha
      simp only [hx]
      have hpar : (p : ℤ) = n % 2 := by
        have hmem := List.mem_of_getElem? hx
        by_cases hcta : t.1 < 640
        · rw [allThreadsR_cta hcta] at hmem; unfold ctaProgR at hmem
          split_ifs at hmem
          · unfold mathProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm <;> try cases h
            rcases List.mem_flatMap.mp hfm with ⟨i, _, hi⟩
            unfold mathOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with (h | hfm2) | h
            · cases h; exact parNat_cast _
            · rcases List.mem_flatMap.mp hfm2 with ⟨k, _, hk⟩
              unfold mathInner mkWarpSync at hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
                (h | h)) | (h | h)) | (h | h)) | (h | h) <;> (cases h <;> (first | exact parNat_cast _ | rfl))
            · cases h
          · unfold tmaLeaderProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm <;> try cases h
            · split_ifs at hq0
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0; rcases hq0 with h | h | h <;> cases h
              · cases hq0
            · rcases List.mem_flatMap.mp hfm with ⟨i, _, hi⟩
              unfold tmaOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with (h | hq) | hfm2
              · cases h; exact parNat_cast _
              · split_ifs at hq
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with h | h | h <;> cases h
                · cases hq
              · rcases List.mem_flatMap.mp hfm2 with ⟨k, _, hk⟩
                unfold tmaInner at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with h | h | h | h <;> (cases h <;> exact parNat_cast _)
          · unfold tma0FollowProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;> cases h
          · unfold tmaOtherProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with (h | h) | (h | h) <;> cases h
        · have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
            have heq : (allThreadsR N K slots)[t.1]'t.2 =
                (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
              unfold allThreadsR; simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 by simp; omega)]
            rw [heq]; exact List.getElem_mem _
          unfold allCopies at hcp
          rcases List.mem_append.mp hcp with hq0 | hfm
          · split_ifs at hq0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
              rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1 <;> rfl))
            · cases hq0
          · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
            unfold outerCopies at hj; rcases List.mem_append.mp hj with hq | hkv
            · split_ifs at hq
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1 <;> rfl))
              · cases hq
            · rcases List.mem_flatMap.mp hkv with ⟨k', _, hk'⟩
              unfold kvCopies at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
              rcases hk' with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1 <;> rfl))
      refine ⟨hpar, ?_⟩
      by_cases hle0 : n ≤ 0
      · exact Or.inl hle0
      · right
        have hpos : 0 < n := by omega
        have hmem := List.mem_of_getElem? hx
        -- Only mathProg (QFull, KVFull) and tmaLeaderProg (QEmpty, KVEmpty) have waitParity with n > 0!
        have hprev : ∃ p' n' rk', (.waitParity o p', n', rk') ∈ (allThreadsR N K slots)[t.1]'t.2 ∧
            rk' < rk ∧ n ≤ n' + 1 := by
          by_cases hcta : t.1 < 640
          · rw [allThreadsR_cta hcta] at hmem ⊢; unfold ctaProgR at hmem ⊢
            split_ifs at hmem ⊢
            · unfold mathProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (((h | h) | (h | h)) | (h | h)) | hfm <;> try cases h
              rcases List.mem_flatMap.mp hfm with ⟨i, hiR, hi⟩
              have hiN := List.mem_range.mp hiR
              unfold mathOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with (h | hfm2) | h
              · cases h
                have hi3 : 3 ≤ i := by omega
                refine ⟨parNat (((i - 3) / 3 : Nat) : ℤ), (((i - 3) / 3 : Nat) : ℤ), outerRank K (i - 3) + 100, ?_, ?_, by omega⟩
                · have hsub := mem_mathProg_waitQ (N := N) (K := K) (wg := t.1 / 128) (w := t.1 / 32) (i := i - 3) (by omega)
                  simpa [show (i - 3) % 3 = i % 3 by omega] using hsub
                · have h1 := outerRank_succ K (i - 3)
                  have h2 := outerRank_mono K (show i - 3 + 1 ≤ i by omega)
                  omega
              · rcases List.mem_flatMap.mp hfm2 with ⟨k, hkR, hk⟩
                have hkK := List.mem_range.mp hkR
                unfold mathInner mkWarpSync at hk; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with ((((((((h | h | h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) |
                  (h | h)) | (h | h)) | (h | h)) | (h | h) <;> (cases h <;> try omega)
                have hg3 : 3 ≤ prefixSum K i + k := by omega
                have hglt : prefixSum K i + k - 3 < prefixSum K N := by
                  have := prefixSum_add_lt hiN hkK; omega
                obtain ⟨i', hi', k', hk', heq'⟩ := exists_pair_of_lt_prefixSum hglt
                refine ⟨parNat ((((prefixSum K i' + k') / 3 : Nat) : ℤ)), (((prefixSum K i' + k') / 3 : Nat) : ℤ), kvRank K i' k' + 50, ?_, ?_, by omega⟩
                · have hsub := mem_mathProg_waitKV (N := N) (K := K) (wg := t.1 / 128) (w := t.1 / 32) hi' hk'
                  simpa [show (prefixSum K i' + k') % 3 = (prefixSum K i + k) % 3 by omega] using hsub
                · have hi_le := pair_le_of_prefixSum_le hkK (by omega : prefixSum K i' + k' ≤ prefixSum K i + k)
                  rw [kvRank_eq, kvRank_eq]; omega
              · cases h
            · unfold tmaLeaderProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (((((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | hq0) | (h | h)) | hfm <;> try cases h
              · split_ifs at hq0
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0; rcases hq0 with h | h | h <;> cases h
                · cases hq0
              · rcases List.mem_flatMap.mp hfm with ⟨i, hiR, hi⟩
                have hiN := List.mem_range.mp hiR
                unfold tmaOuter at hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with (h | hq) | hfm2
                · cases h
                  have hi3 : 3 ≤ i := by omega
                  refine ⟨parNat ((((i - 3 + 1) / 3 : Nat) : ℤ) - 1), (((i - 3 + 1) / 3 : Nat) : ℤ) - 1, outerRank K (i - 3) + 10, ?_, ?_, by omega⟩
                  · have hsub := mem_tmaLeader_waitQ (N := N) (K := K) (slots := slots) (i := i - 3) (by omega)
                    simpa [show (i - 3 + 1) % 3 = (i + 1) % 3 by omega] using hsub
                  · have h1 := outerRank_succ K (i - 3)
                    have h2 := outerRank_mono K (show i - 3 + 1 ≤ i by omega)
                    omega
                · split_ifs at hq
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with h | h | h <;> cases h
                  · cases hq
                · rcases List.mem_flatMap.mp hfm2 with ⟨k, hkR, hk⟩
                  have hkK := List.mem_range.mp hkR
                  unfold tmaInner at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                  rcases hk with h | h | h | h <;> try cases h
                  have hg3 : 3 ≤ prefixSum K i + k := by omega
                  have hglt : prefixSum K i + k - 3 < prefixSum K N := by
                    have := prefixSum_add_lt hiN hkK; omega
                  obtain ⟨i', hi', k', hk', heq'⟩ := exists_pair_of_lt_prefixSum hglt
                  refine ⟨parNat ((((prefixSum K i' + k') / 3 : Nat) : ℤ) - 1), (((prefixSum K i' + k') / 3 : Nat) : ℤ) - 1, kvRank K i' k' + 10, ?_, ?_, by omega⟩
                  · have hsub := mem_tmaLeader_waitKV (slots := slots) hi' hk'
                    simpa [show (prefixSum K i' + k') % 3 = (prefixSum K i + k) % 3 by omega] using hsub
                  · have hi_le := pair_le_of_prefixSum_le hkK (by omega : prefixSum K i' + k' ≤ prefixSum K i + k)
                    rw [kvRank_eq, kvRank_eq]; omega
            · unfold tma0FollowProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (((((h | h) | (h | h)) | (h | h)) | (h | h)) | (h | h)) | (h | h) <;> cases h
            · unfold tmaOtherProg mkWarpSync mkBar0 at hmem; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (h | h) | (h | h) <;> cases h
          · exfalso
            have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
              have heq : (allThreadsR N K slots)[t.1]'t.2 =
                  (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
                unfold allThreadsR; simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 by simp; omega)]
              rw [heq]; exact List.getElem_mem _
            unfold allCopies at hcp
            rcases List.mem_append.mp hcp with hq0 | hfm
            · split_ifs at hq0
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
                rcases hq0 with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1 <;> omega))
              · cases hq0
            · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
              unfold outerCopies at hj; rcases List.mem_append.mp hj with hq | hkv
              · split_ifs at hq
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1 <;> omega))
                · cases hq
              · rcases List.mem_flatMap.mp hkv with ⟨k', _, hk'⟩
                unfold kvCopies at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
                rcases hk' with h | h <;> (rw [h] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with h1 | h1 <;> (cases h1 <;> omega))
        obtain ⟨p', n', rk', hpmem, hrklt, hle⟩ := hprev
        obtain ⟨idx', hidx'⟩ := List.mem_iff_getElem?.mp hpmem
        have hlt := listStrictRank_lt_of_rank_lt (allThreadsR_strictRank N K slots t) hidx' hx hrklt
        exact ⟨idx', hlt, p', by simp [hidx'], by simp [hidx', hle]⟩
  · -- round
    have hall : ∀ t : Fin (allThreadsR N K slots).size, ListWellPairedRound ((allThreadsR N K slots)[t.1]'t.2) := by
      intro t
      by_cases hcta : t.1 < 640
      · rw [allThreadsR_cta hcta]; unfold ctaProgR; split_ifs
        · unfold mathProg
          refine listWellPairedRound_append (listWellPairedRound_append
            (listWellPairedRound_append (listWellPairedRound_pair _ _ _ _ _) (listWellPairedRound_pair _ _ _ _ _))
            (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_flatMap fun i _ => ?_)
          unfold mathOuter
          refine listWellPairedRound_append (listWellPairedRound_append
            (listWellPairedRound_of_no_round (by simp))
            (listWellPairedRound_flatMap fun k _ => ?_))
            (listWellPairedRound_of_no_round (by simp))
          unfold mathInner
          refine listWellPairedRound_append (listWellPairedRound_append (listWellPairedRound_append
            (listWellPairedRound_append (listWellPairedRound_append (listWellPairedRound_append
            (listWellPairedRound_append (listWellPairedRound_append
              (listWellPairedRound_of_no_round (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
              (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _))
              (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _))
              (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _)
        · unfold tmaLeaderProg
          refine listWellPairedRound_append (listWellPairedRound_append (listWellPairedRound_append
            (listWellPairedRound_append (listWellPairedRound_append (listWellPairedRound_append
            (listWellPairedRound_append (listWellPairedRound_pair _ _ _ _ _) (listWellPairedRound_pair _ _ _ _ _))
              (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _))
            (by split_ifs; exact listWellPairedRound_of_no_round (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp); exact listWellPairedRound_nil))
            (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_flatMap fun i _ => ?_)
          unfold tmaOuter
          refine listWellPairedRound_append (listWellPairedRound_append
            (listWellPairedRound_of_no_round (by simp))
            (by split_ifs; exact listWellPairedRound_of_no_round (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> simp); exact listWellPairedRound_nil))
            (listWellPairedRound_flatMap fun k _ => listWellPairedRound_of_no_round (by intro x hx; unfold tmaInner at hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp))
        · unfold tma0FollowProg
          exact listWellPairedRound_append (listWellPairedRound_append (listWellPairedRound_append
            (listWellPairedRound_append (listWellPairedRound_append (listWellPairedRound_pair _ _ _ _ _)
              (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _))
              (listWellPairedRound_pair _ _ _ _ _)) (listWellPairedRound_pair _ _ _ _ _)
        · unfold tmaOtherProg
          exact listWellPairedRound_append (listWellPairedRound_pair _ _ _ _ _) (listWellPairedRound_pair _ _ _ _ _)
      · have hcp : (allThreadsR N K slots)[t.1]'t.2 ∈ allCopies N K slots := by
          have heq : (allThreadsR N K slots)[t.1]'t.2 =
              (allCopies N K slots)[t.1 - 640]'(by unfold allThreadsR at t; have := t.2; simp at this; omega) := by
            unfold allThreadsR; simp [List.getElem_append_right (show ((List.range 640).map (ctaProgR N K slots)).length ≤ t.1 by simp; omega)]
          rw [heq]; exact List.getElem_mem _
        unfold allCopies at hcp
        rcases List.mem_append.mp hcp with hq0 | hfm
        · split_ifs at hq0
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq0
            rcases hq0 with h | h <;> (rw [h]; exact listWellPairedRound_of_no_round (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp))
          · cases hq0
        · rcases List.mem_flatMap.mp hfm with ⟨j, _, hj⟩
          unfold outerCopies at hj; rcases List.mem_append.mp hj with hq | hkv
          · split_ifs at hq
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with h | h <;> (rw [h]; exact listWellPairedRound_of_no_round (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp))
            · cases hq
          · rcases List.mem_flatMap.mp hkv with ⟨k', _, hk'⟩
            unfold kvCopies at hk'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
            rcases hk' with h | h <;> (rw [h]; exact listWellPairedRound_of_no_round (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp))
    intro t idx o ha
    simp only [mqa2Model, mqa2Plan, SyncModel.act, List.getElem?_map] at ha ⊢
    cases hx : ((allThreadsR N K slots)[t.1]'t.2)[idx]? with
    | none => simp [hx] at ha
    | some x =>
      rcases x with ⟨act, n, rk⟩
      simp only [hx, Option.map_some, Option.some.injEq] at ha
      subst ha
      obtain ⟨hpos, a, r', hprev⟩ := hall t idx o n rk hx
      exact ⟨a, hpos, by simp [hprev], by simp [hx, hprev]⟩

/-- **Master General 2-Loop MQA Pipeline Deadlock-Freedom Theorem**:
For ANY outer trip count `N : Nat`, ANY inner trip-count function `K : Nat → Nat`, and ANY
injective TMA copy-slot assignment `slots : Mqa2Slots N K`, the 640-thread warp-specialized
2-loop MQA pipeline satisfies all six `SyncModel` conditions (`Exact`, `Enough`, `NoEarlyArrival`,
`NoLapping`, `NoCircularWait`, `WellNumbered`), and therefore is deadlock-free and terminating. -/
theorem mqa2Model_conditions (N : Nat) (K : Nat → Nat) (slots : Mqa2Slots N K) :
    (mqa2Model N K slots).Exact (mqa2Plan N K slots) ∧
    (mqa2Model N K slots).Enough (mqa2Plan N K slots) ∧
    (mqa2Model N K slots).NoEarlyArrival (mqa2Plan N K slots) ∧
    (mqa2Model N K slots).NoLapping (mqa2Plan N K slots) ∧
    (mqa2Model N K slots).NoCircularWait (mqa2Plan N K slots) ∧
    (mqa2Model N K slots).WellNumbered (mqa2Plan N K slots) :=
  ⟨mqa2_exact N K slots, mqa2_enough N K slots, mqa2_noEarlyArrival N K slots,
   mqa2_noLapping N K slots, mqa2_noCircularWait N K slots, mqa2_wellNumbered N K slots⟩

end PtxSem.Symbolic.Reconstruct.DlfDrf.Mqa2Loop


