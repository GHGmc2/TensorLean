import Reconstruct.DlfDrf.MqaPipe

/-!
# General Multi-Ring MQA Pipeline DLF Model (`Reconstruct.DlfDrf.MqaPipeModel`)

Pure `ProofCore`-only (zero `Check`, zero `HB`, zero `DRF`, zero SMT, zero `sorryAx`,
zero `native_decide`) general Deadlock-Freedom theorem for 640-thread warp-specialized
multi-ring MQA pipelines (4 math warpgroups + 4 TMA warps, 1 conditional 3-stage Q ring
with peeled pre-loop prefetch, 4 independent 3-stage KV rings, per-warp 32-lane collectives,
and per-iteration WGMMA + TMA async copy objects).

Parameterized over ANY task count `T : Nat` and ANY Q-transition indicator `qCh : Nat → Bool`
satisfying `0 < T → qCh 0 = true`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

namespace PtxSem.Symbolic.Reconstruct.DlfDrf.MqaPipe

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend Relation
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

/-! ## 1. Q-Transition Indexing & Combinatorics -/

/-- Number of Q-transitions in `[0, k)`. -/
def qCount (qCh : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => qCount qCh k + if qCh k then 1 else 0

theorem qCount_mono (qCh : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    qCount qCh a ≤ qCount qCh b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [qCount]; omega

theorem qCount_lt_of_qCh {qCh : Nat → Bool} {a b : Nat} (h : a < b) (ha : qCh a = true) :
    qCount qCh a < qCount qCh b := by
  have h1 : qCount qCh a < qCount qCh (a + 1) := by simp [qCount, ha]
  exact Nat.lt_of_lt_of_le h1 (qCount_mono qCh h)

theorem qCount_inj_of_qCh {qCh : Nat → Bool} {a b : Nat}
    (ha : qCh a = true) (hb : qCh b = true) (heq : qCount qCh a = qCount qCh b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := qCount_lt_of_qCh hlt ha; omega
  · have := qCount_lt_of_qCh hgt hb; omega

theorem exists_qCh_of_lt_qCount {qCh : Nat → Bool} :
    ∀ {n m : Nat}, m < qCount qCh n →
      ∃ k < n, qCh k = true ∧ qCount qCh k = m := by
  intro n
  induction n with
  | zero => intro m hm; simp [qCount] at hm
  | succ n ih =>
    intro m hm
    simp only [qCount] at hm
    cases hq : qCh n
    · rw [hq] at hm; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hm
      obtain ⟨k, hk, hqk, hcm⟩ := ih hm
      exact ⟨k, by omega, hqk, hcm⟩
    · rw [hq] at hm; simp only [↓reduceIte] at hm
      by_cases heq : m = qCount qCh n
      · exact ⟨n, by omega, hq, heq.symm⟩
      · obtain ⟨k, hk, hqk, hcm⟩ := ih (m := m) (by omega)
        exact ⟨k, by omega, hqk, hcm⟩

/-- Unique transition index `k < T` where `qCh k = true` and `qCount qCh k = m`. -/
def qIterOf (qCh : Nat → Bool) (T m : Nat) : Nat :=
  ((List.range T).find? fun k => qCh k && decide (qCount qCh k = m)).getD 0

theorem qIterOf_spec {qCh : Nat → Bool} {T m : Nat} (hm : m < qCount qCh T) :
    qIterOf qCh T m < T ∧ qCh (qIterOf qCh T m) = true ∧ qCount qCh (qIterOf qCh T m) = m := by
  obtain ⟨k, hk, hqk, hcm⟩ := exists_qCh_of_lt_qCount hm
  unfold qIterOf
  have hmem : k ∈ List.range T := List.mem_range.mpr hk
  have hpred : (qCh k && decide (qCount qCh k = m)) = true := by simp [hqk, hcm]
  have hsome : ((List.range T).find? fun j => qCh j && decide (qCount qCh j = m)).isSome = true :=
    List.find?_isSome.mpr ⟨k, hmem, hpred⟩
  cases hfind : (List.range T).find? fun j => qCh j && decide (qCount qCh j = m) with
  | none => rw [hfind] at hsome; cases hsome
  | some k' =>
    have hk'mem := List.mem_of_find?_eq_some hfind
    have hk'p := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk'p
    exact ⟨List.mem_range.mp hk'mem, hk'p.1, hk'p.2⟩

theorem qIterOf_eq_of {qCh : Nat → Bool} {T k m : Nat} (hk : k < T)
    (hqk : qCh k = true) (hcm : qCount qCh k = m) : qIterOf qCh T m = k := by
  have hm : m < qCount qCh T := hcm ▸ qCount_lt_of_qCh hk hqk
  obtain ⟨_, hq', hc'⟩ := qIterOf_spec hm
  exact qCount_inj_of_qCh hq' hqk (hc'.trans hcm.symm)

theorem qIterOf_strictMono {qCh : Nat → Bool} {T m₁ m₂ : Nat}
    (h12 : m₁ < m₂) (hm₂ : m₂ < qCount qCh T) :
    qIterOf qCh T m₁ < qIterOf qCh T m₂ := by
  obtain ⟨_, hq1, hc1⟩ := qIterOf_spec (Nat.lt_trans h12 hm₂)
  obtain ⟨_, hq2, hc2⟩ := qIterOf_spec hm₂
  by_contra hle
  have hge : qIterOf qCh T m₂ ≤ qIterOf qCh T m₁ := Nat.le_of_not_lt hle
  have := qCount_mono qCh hge
  omega

theorem qCount_pos_of_pos {qCh : Nat → Bool} {T : Nat} (hT : 0 < T) (hq0 : qCh 0 = true) :
    0 < qCount qCh T :=
  qCount_lt_of_qCh hT hq0

theorem qIterOf_zero {qCh : Nat → Bool} {T : Nat} (hT : 0 < T) (hq0 : qCh 0 = true) :
    qIterOf qCh T 0 = 0 :=
  qIterOf_eq_of hT hq0 rfl

/-- Number of integers `x ∈ [0, N)` with `x % 3 = s` (`s < 3`). -/
@[inline] def stagePhases (N s : Nat) : Nat :=
  (N + 2 - s) / 3

theorem stagePhases_spec {N s r : Nat} (hs : s < 3) :
    r < stagePhases N s ↔ 3 * r + s < N := by
  unfold stagePhases; omega

theorem stagePhases_zero (s : Nat) (hs : s < 3) : stagePhases 0 s = 0 := by
  unfold stagePhases; omega

/-- Parity bit `n % 2` as `Nat` for `n : ℤ`. -/
@[inline] def parNat (n : ℤ) : Nat := (n % 2).toNat

theorem parNat_cast (n : ℤ) : (parNat n : ℤ) = n % 2 := by
  unfold parNat
  have h0 : 0 ≤ n % 2 := Int.emod_nonneg n (by decide)
  exact Int.toNat_of_nonneg h0

/-- Producer Q-prefetch predicate at iteration `k`: `qCh k` and a next Q exists (`qCount k + 1 < Q`). -/
@[inline] def prefQ (qCh : Nat → Bool) (T k : Nat) : Bool :=
  qCh k && decide (qCount qCh k + 1 < qCount qCh T)

/-- Number of `prefQ` events in `[0, k)`. -/
def prefQCount (qCh : Nat → Bool) (T : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => prefQCount qCh T k + if prefQ qCh T k then 1 else 0

theorem prefQCount_mono (qCh : Nat → Bool) (T : Nat) {a b : Nat} (h : a ≤ b) :
    prefQCount qCh T a ≤ prefQCount qCh T b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [prefQCount]; omega

theorem prefQCount_eq_min {qCh : Nat → Bool} {T : Nat} (k : Nat) (hk : k ≤ T) :
    prefQCount qCh T k = min (qCount qCh k) (qCount qCh T - 1) := by
  induction k with
  | zero => simp [prefQCount, qCount]
  | succ k ih =>
    have ihk := ih (by omega)
    simp only [prefQCount, ihk]
    cases hq : qCh k
    · simp [prefQ, qCount, hq]
    · have hle : qCount qCh (k + 1) ≤ qCount qCh T := qCount_mono qCh hk
      simp only [qCount, hq, ↓reduceIte] at hle ⊢
      by_cases hlt : qCount qCh k + 1 < qCount qCh T
      · simp only [prefQ, hq, hlt, decide_true, Bool.and_self, ↓reduceIte]; omega
      · simp only [prefQ, hq, hlt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem prefQCount_T {qCh : Nat → Bool} {T : Nat} :
    prefQCount qCh T T = qCount qCh T - 1 := by
  rw [prefQCount_eq_min T (Nat.le_refl T)]; omega

/-! ## 2. Concrete Object IDs & Disjointness -/

@[inline] def oBar0 : Nat := barObjId 0
@[inline] def oWarp (w : Nat) : Nat := warpObjId w 0
@[inline] def oQFull (s : Nat) : Nat := mbarObjId (27648 + 8 * s)
@[inline] def oQEmpty (s : Nat) : Nat := mbarObjId (27672 + 8 * s)
@[inline] def oKVFull (g s : Nat) : Nat := mbarObjId (56320 + 28672 * g + 8 * s)
@[inline] def oKVEmpty (g s : Nat) : Nat := mbarObjId (56344 + 28672 * g + 8 * s)
@[inline] def oWg (g k : Nat) : Nat := wgObjId g k
@[inline] def oCopyQ0 : Nat := copyObjId (2 * (165888 + 512))
@[inline] def oCopyW0 : Nat := copyObjId (2 * (168960 + 512))
@[inline] def oCopyQ (k : Nat) : Nat := copyObjId (2 * (237568 + 512 + 67108864 * k))
@[inline] def oCopyW (k : Nat) : Nat := copyObjId (2 * (241664 + 512 + 67108864 * k))
@[inline] def oCopyKV (g k : Nat) : Nat := copyObjId (2 * (291840 + (512 + 32 * g) + 67108864 * k))
@[inline] def oCopyKVS (g k : Nat) : Nat := copyObjId (2 * (295936 + (512 + 32 * g) + 67108864 * k))

theorem oBar0_mod5 : oBar0 % 5 = 1 := by decide
theorem oWarp_mod5 (w : Nat) : oWarp w % 5 = 4 := by unfold oWarp warpObjId; omega
theorem oQFull_mod5 (s : Nat) : oQFull s % 5 = 0 := by unfold oQFull mbarObjId; omega
theorem oQEmpty_mod5 (s : Nat) : oQEmpty s % 5 = 0 := by unfold oQEmpty mbarObjId; omega
theorem oKVFull_mod5 (g s : Nat) : oKVFull g s % 5 = 0 := by unfold oKVFull mbarObjId; omega
theorem oKVEmpty_mod5 (g s : Nat) : oKVEmpty g s % 5 = 0 := by unfold oKVEmpty mbarObjId; omega
theorem oWg_mod5 (g k : Nat) : oWg g k % 5 = 3 := by unfold oWg wgObjId; omega
theorem oCopyQ0_mod5 : oCopyQ0 % 5 = 2 := by decide
theorem oCopyW0_mod5 : oCopyW0 % 5 = 2 := by decide
theorem oCopyQ_mod5 (k : Nat) : oCopyQ k % 5 = 2 := by unfold oCopyQ copyObjId; omega
theorem oCopyW_mod5 (k : Nat) : oCopyW k % 5 = 2 := by unfold oCopyW copyObjId; omega
theorem oCopyKV_mod5 (g k : Nat) : oCopyKV g k % 5 = 2 := by unfold oCopyKV copyObjId; omega
theorem oCopyKVS_mod5 (g k : Nat) : oCopyKVS g k % 5 = 2 := by unfold oCopyKVS copyObjId; omega

theorem oWarp_inj {w₁ w₂ : Nat} (h : oWarp w₁ = oWarp w₂) : w₁ = w₂ := by
  unfold oWarp warpObjId at h; omega

theorem oWg_inj {g₁ k₁ g₂ k₂ : Nat} (h : oWg g₁ k₁ = oWg g₂ k₂) : g₁ = g₂ ∧ k₁ = k₂ := by
  unfold oWg wgObjId at h
  have hp : Nat.pair g₁ k₁ = Nat.pair g₂ k₂ := by omega
  have hu := congrArg Nat.unpair hp
  simpa [Nat.unpair_pair] using hu

theorem oQFull_inj {s₁ s₂ : Nat} (h : oQFull s₁ = oQFull s₂) : s₁ = s₂ := by
  unfold oQFull mbarObjId at h; omega

theorem oQEmpty_inj {s₁ s₂ : Nat} (h : oQEmpty s₁ = oQEmpty s₂) : s₁ = s₂ := by
  unfold oQEmpty mbarObjId at h; omega

theorem oKVFull_inj {g₁ s₁ g₂ s₂ : Nat} (hs₁ : s₁ < 3) (hs₂ : s₂ < 3)
    (h : oKVFull g₁ s₁ = oKVFull g₂ s₂) : g₁ = g₂ ∧ s₁ = s₂ := by
  unfold oKVFull mbarObjId at h; omega

theorem oKVEmpty_inj {g₁ s₁ g₂ s₂ : Nat} (hs₁ : s₁ < 3) (hs₂ : s₂ < 3)
    (h : oKVEmpty g₁ s₁ = oKVEmpty g₂ s₂) : g₁ = g₂ ∧ s₁ = s₂ := by
  unfold oKVEmpty mbarObjId at h; omega

theorem oCopyQ_inj {k₁ k₂ : Nat} (h : oCopyQ k₁ = oCopyQ k₂) : k₁ = k₂ := by
  unfold oCopyQ copyObjId at h; omega

theorem oCopyW_inj {k₁ k₂ : Nat} (h : oCopyW k₁ = oCopyW k₂) : k₁ = k₂ := by
  unfold oCopyW copyObjId at h; omega

theorem oCopyKV_inj {g₁ k₁ g₂ k₂ : Nat} (hg₁ : g₁ < 4) (hg₂ : g₂ < 4)
    (h : oCopyKV g₁ k₁ = oCopyKV g₂ k₂) : g₁ = g₂ ∧ k₁ = k₂ := by
  unfold oCopyKV copyObjId at h; omega

theorem oCopyKVS_inj {g₁ k₁ g₂ k₂ : Nat} (hg₁ : g₁ < 4) (hg₂ : g₂ < 4)
    (h : oCopyKVS g₁ k₁ = oCopyKVS g₂ k₂) : g₁ = g₂ ∧ k₁ = k₂ := by
  unfold oCopyKVS copyObjId at h; omega

/-- Ranked synchronization action `(act, num, rank)`. -/
abbrev RAct := SyncAct × ℤ × Nat

@[inline] def mkWarpSync (w r rk : Nat) : List RAct :=
  [(.contrib (oWarp w) 1, (r : ℤ), rk), (.waitRound (oWarp w), (r : ℤ), rk + 1)]

@[inline] def mkBar0 : List RAct :=
  [(.contrib oBar0 1, 0, 100), (.waitRound oBar0, 0, 101)]

/-- Base rank of loop iteration `k`. -/
@[inline] def iterRank (k : Nat) : Nat := 200 + 100 * k

/-! ## 3. Per-Role Ranked Programs & Spawned Copy Threads -/

/-- Math thread (warpgroup `g = tid / 128 < 4`, warp `w = tid / 32 < 16`) body at iteration `k`. -/
def mathIter (qCh : Nat → Bool) (g w k : Nat) : List RAct :=
  let B := iterRank k
  let m := qCount qCh k
  let qRel : List RAct :=
    if qCh k && decide (0 < m) then
      [(.contrib (oQEmpty ((m - 1) % 3)) 1, (((m - 1) / 3 : Nat) : ℤ), B + 55)]
    else []
  let qWait : List RAct :=
    if qCh k then
      [(.waitParity (oQFull (m % 3)) (parNat ((m / 3 : Nat) : ℤ)), ((m / 3 : Nat) : ℤ), B + 60)]
    else []
  let kvTail : List RAct :=
    [ (.waitParity (oKVFull g (k % 3)) (parNat ((k / 3 : Nat) : ℤ)), ((k / 3 : Nat) : ℤ), B + 65),
      (.contrib (oWg g k) 1, 0, B + 70),
      (.waitParity (oWg g k) 0, 0, B + 75),
      (.contrib (oKVEmpty g (k % 3)) 1, ((k / 3 : Nat) : ℤ), B + 80) ] ++
    mkWarpSync w (3 + 4 * k) (B + 82) ++
    mkWarpSync w (3 + 4 * k + 1) (B + 84) ++
    mkWarpSync w (3 + 4 * k + 2) (B + 86) ++
    mkWarpSync w (3 + 4 * k + 3) (B + 88)
  qRel ++ qWait ++ kvTail

def mathProg (T : Nat) (qCh : Nat → Bool) (g w : Nat) : List RAct :=
  mkWarpSync w 0 10 ++ mkWarpSync w 1 20 ++ mkWarpSync w 2 30 ++
  mkBar0 ++
  (List.range T).flatMap (mathIter qCh g w)

/-- TMA warp 0 (`g = 0`, `w = 16`, `isLeader = (tid == 512)`) body at iteration `k`. -/
def tma0Iter (T : Nat) (qCh : Nat → Bool) (isLeader : Bool) (k : Nat) : List RAct :=
  let B := iterRank k
  let m := qCount qCh k
  let pBefore := prefQCount qCh T k
  let wBase := 6 + 2 * k + pBefore
  let qPart : List RAct :=
    if prefQ qCh T k then
      let m' := m + 1
      let rEmpty : ℤ := ((m' / 3 : Nat) : ℤ) - 1
      let rFull : ℤ := ((m' / 3 : Nat) : ℤ)
      [(.waitParity (oQEmpty (m' % 3)) (parNat rEmpty), rEmpty, B + 10)] ++
      mkWarpSync 16 wBase (B + 15) ++
      (if isLeader then
        [ (.contrib (oCopyQ k) 1, 0, B + 20),
          (.contrib (oCopyW k) 1, 0, B + 23),
          (.contrib (oQFull (m' % 3)) 1, rFull, B + 28) ]
       else [])
    else []
  let wMid := wBase + if prefQ qCh T k then 1 else 0
  let rKVEmpty : ℤ := ((k / 3 : Nat) : ℤ) - 1
  let rKVFull : ℤ := ((k / 3 : Nat) : ℤ)
  let kvPart : List RAct :=
    mkWarpSync 16 wMid (B + 30) ++
    [(.waitParity (oKVEmpty 0 (k % 3)) (parNat rKVEmpty), rKVEmpty, B + 35)] ++
    mkWarpSync 16 (wMid + 1) (B + 40) ++
    (if isLeader then
      [ (.contrib (oCopyKV 0 k) 1, 0, B + 45),
        (.contrib (oCopyKVS 0 k) 1, 0, B + 48),
        (.contrib (oKVFull 0 (k % 3)) 1, rKVFull, B + 52) ]
     else [])
  qPart ++ kvPart

def tma0Prog (T : Nat) (qCh : Nat → Bool) (isLeader : Bool) : List RAct :=
  mkWarpSync 16 0 10 ++ mkWarpSync 16 1 20 ++ mkWarpSync 16 2 30 ++
  mkWarpSync 16 3 40 ++ mkWarpSync 16 4 50 ++
  mkBar0 ++
  (if 0 < T then
    mkWarpSync 16 5 110 ++
    (if isLeader then
      [ (.contrib oCopyQ0 1, 0, 120),
        (.contrib oCopyW0 1, 0, 125),
        (.contrib (oQFull 0) 1, 0, 130) ]
     else []) ++
    (List.range T).flatMap (tma0Iter T qCh isLeader)
   else [])

/-- TMA warps `g ∈ {1, 2, 3}` (`w = 16 + g`, `isLeader = (tid % 32 == 0)`) body at iteration `k`. -/
def tmaGIter (T : Nat) (qCh : Nat → Bool) (g : Nat) (isLeader : Bool) (k : Nat) : List RAct :=
  let B := iterRank k
  let m := qCount qCh k
  let w := 16 + g
  let wBase := 4 + 2 * k
  let qPart : List RAct :=
    if prefQ qCh T k then
      let m' := m + 1
      let rEmpty : ℤ := ((m' / 3 : Nat) : ℤ) - 1
      [(.waitParity (oQEmpty (m' % 3)) (parNat rEmpty), rEmpty, B + 10)]
    else []
  let rKVEmpty : ℤ := ((k / 3 : Nat) : ℤ) - 1
  let rKVFull : ℤ := ((k / 3 : Nat) : ℤ)
  let kvPart : List RAct :=
    mkWarpSync w wBase (B + 30) ++
    [(.waitParity (oKVEmpty g (k % 3)) (parNat rKVEmpty), rKVEmpty, B + 35)] ++
    mkWarpSync w (wBase + 1) (B + 40) ++
    (if isLeader then
      [ (.contrib (oCopyKV g k) 1, 0, B + 45),
        (.contrib (oCopyKVS g k) 1, 0, B + 48),
        (.contrib (oKVFull g (k % 3)) 1, rKVFull, B + 52) ]
     else [])
  qPart ++ kvPart

def tmaGProg (T : Nat) (qCh : Nat → Bool) (g : Nat) (isLeader : Bool) : List RAct :=
  let w := 16 + g
  mkWarpSync w 0 10 ++ mkWarpSync w 1 20 ++ mkWarpSync w 2 30 ++ mkWarpSync w 3 40 ++
  mkBar0 ++
  (if 0 < T then (List.range T).flatMap (tmaGIter T qCh g isLeader) else [])

/-- Spawned copy threads for TMA warp 0 leader (`tid = 512`). -/
def tma0Copies (T : Nat) (qCh : Nat → Bool) : List (List RAct) :=
  if 0 < T then
    [ [(.waitParity oCopyQ0 0, 0, 121), (.contrib (oQFull 0) 8192, 0, 122)],
      [(.waitParity oCopyW0 0, 0, 126), (.contrib (oQFull 0) 256, 0, 127)] ] ++
    (List.range T).flatMap fun k =>
      let B := iterRank k
      let m := qCount qCh k
      let qCps : List (List RAct) :=
        if prefQ qCh T k then
          let m' := m + 1
          let rFull : ℤ := ((m' / 3 : Nat) : ℤ)
          [ [(.waitParity (oCopyQ k) 0, 0, B + 21), (.contrib (oQFull (m' % 3)) 8192, rFull, B + 22)],
            [(.waitParity (oCopyW k) 0, 0, B + 24), (.contrib (oQFull (m' % 3)) 256, rFull, B + 25)] ]
        else []
      let rKVFull : ℤ := ((k / 3 : Nat) : ℤ)
      let kvCps : List (List RAct) :=
        [ [(.waitParity (oCopyKV 0 k) 0, 0, B + 46), (.contrib (oKVFull 0 (k % 3)) 8192, rKVFull, B + 47)],
          [(.waitParity (oCopyKVS 0 k) 0, 0, B + 49), (.contrib (oKVFull 0 (k % 3)) 256, rKVFull, B + 50)] ]
      qCps ++ kvCps
  else []

/-- Spawned copy threads for TMA warp `g ∈ {1, 2, 3}` leader (`tid = 512 + 32 * g`). -/
def tmaGCopies (T : Nat) (g : Nat) : List (List RAct) :=
  if 0 < T then
    (List.range T).flatMap fun k =>
      let B := iterRank k
      let rKVFull : ℤ := ((k / 3 : Nat) : ℤ)
      [ [(.waitParity (oCopyKV g k) 0, 0, B + 46), (.contrib (oKVFull g (k % 3)) 8192, rKVFull, B + 47)],
        [(.waitParity (oCopyKVS g k) 0, 0, B + 49), (.contrib (oKVFull g (k % 3)) 256, rKVFull, B + 50)] ]
  else []

/-- Ranked program of CTA thread `t < 640`. -/
def ctaProgR (T : Nat) (qCh : Nat → Bool) (t : Nat) : List RAct :=
  if t < 512 then
    mathProg T qCh (t / 128) (t / 32)
  else if t < 544 then
    tma0Prog T qCh (t == 512)
  else
    tmaGProg T qCh ((t - 512) / 32) (t % 32 == 0)

/-- All ranked threads: 640 CTA threads followed by all spawned TMA copy threads. -/
def allThreadsR (T : Nat) (qCh : Nat → Bool) : Array (List RAct) :=
  let cta := (List.range 640).map (ctaProgR T qCh)
  let copies :=
    tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3
  (cta ++ copies).toArray

theorem size_allThreadsR_ge (T : Nat) (qCh : Nat → Bool) :
    640 ≤ (allThreadsR T qCh).size := by
  unfold allThreadsR; simp

theorem allThreadsR_cta {T : Nat} {qCh : Nat → Bool} {t : Nat} (ht : t < 640) :
    (allThreadsR T qCh)[t]'(Nat.lt_of_lt_of_le ht (size_allThreadsR_ge T qCh)) = ctaProgR T qCh t := by
  unfold allThreadsR
  simp [List.getElem_append_left (show t < ((List.range 640).map (ctaProgR T qCh)).length by simp; omega)]

/-- Exact `need` table of the MQA pipeline model. -/
def mqaNeed (o _J : Nat) : Nat :=
  if o == oBar0 then 640
  else if o % 5 == 4 then 32
  else if o % 5 == 3 then 128
  else if o % 5 == 2 then 1
  else if o == oQFull 0 || o == oQFull 1 || o == oQFull 2 then 8449
  else if o == oQEmpty 0 || o == oQEmpty 1 || o == oQEmpty 2 then 512
  else if (List.range 4).any (fun g => o == oKVFull g 0 || o == oKVFull g 1 || o == oKVFull g 2) then 8449
  else if (List.range 4).any (fun g => o == oKVEmpty g 0 || o == oKVEmpty g 1 || o == oKVEmpty g 2) then 128
  else 1

theorem mqaNeed_pos (o J : Nat) : 0 < mqaNeed o J := by
  unfold mqaNeed; split_ifs <;> omega

/-- Exact `phases` table of the MQA pipeline model. -/
def mqaPhases (T : Nat) (qCh : Nat → Bool) (o : Nat) : Nat :=
  let Q := qCount qCh T
  if o == oBar0 then 1
  else if o % 5 == 4 then
    let w := (o / 5) / 2 ^ 24
    if o == oWarp w then
      if w < 16 then 3 + 4 * T
      else if w == 16 then if 0 < T then 6 + 2 * T + (Q - 1) else 5
      else if w < 20 then if 0 < T then 4 + 2 * T else 4
      else 0
    else 0
  else if o == oQFull 0 then stagePhases Q 0
  else if o == oQFull 1 then stagePhases Q 1
  else if o == oQFull 2 then stagePhases Q 2
  else if o == oQEmpty 0 then stagePhases (Q - 1) 0
  else if o == oQEmpty 1 then stagePhases (Q - 1) 1
  else if o == oQEmpty 2 then stagePhases (Q - 1) 2
  else if o % 5 == 0 then
    match (List.range 4).find? (fun g => o == oKVFull g 0 || o == oKVFull g 1 || o == oKVFull g 2 ||
                                         o == oKVEmpty g 0 || o == oKVEmpty g 1 || o == oKVEmpty g 2) with
    | some g =>
      if o == oKVFull g 0 || o == oKVEmpty g 0 then stagePhases T 0
      else if o == oKVFull g 1 || o == oKVEmpty g 1 then stagePhases T 1
      else stagePhases T 2
    | none => 0
  else if o % 5 == 3 then
    if (List.range 4).any (fun g => (List.range T).any (fun k => o == oWg g k)) then 1 else 0
  else if o % 5 == 2 then
    if 0 < T &&
      (o == oCopyQ0 || o == oCopyW0 ||
       (List.range T).any (fun k => prefQ qCh T k && (o == oCopyQ k || o == oCopyW k)) ||
       (List.range 4).any (fun g => (List.range T).any (fun k => o == oCopyKV g k || o == oCopyKVS g k)))
    then 1 else 0
  else 0

/-- Canonical `SyncModel` for the 640-thread multi-ring MQA pipeline. -/
def mqaModel (T : Nat) (qCh : Nat → Bool) : SyncModel (allThreadsR T qCh).size where
  prog := fun t => ((allThreadsR T qCh)[t.1]'t.2).map (·.1)
  need := mqaNeed

/-- Canonical `SyncPlan` for the 640-thread multi-ring MQA pipeline. -/
def mqaPlan (T : Nat) (qCh : Nat → Bool) : SyncPlan (allThreadsR T qCh).size where
  num := fun e => ((((allThreadsR T qCh)[e.1.1]'e.1.2)[e.2]?).map (·.2.1)).getD 0
  phases := mqaPhases T qCh

/-- Explicit topological rank witness extracted directly from `allThreadsR`. -/
def mqaRank (T : Nat) (qCh : Nat → Bool) (e : SyncEv (allThreadsR T qCh).size) : Nat :=
  ((((allThreadsR T qCh)[e.1.1]'e.1.2)[e.2]?).map (·.2.2)).getD 0

/-! ## 4. Exact `mqaNeed` and `mqaPhases` Evaluation Lemmas -/

theorem mqaNeed_bar0 (J : Nat) : mqaNeed oBar0 J = 640 := rfl
theorem mqaNeed_warp (w J : Nat) : mqaNeed (oWarp w) J = 32 := by
  unfold mqaNeed; rw [show (oWarp w == oBar0) = false by
    have := oWarp_mod5 w; have := oBar0_mod5; simp; omega,
    show (oWarp w % 5 == 4) = true by rw [oWarp_mod5]; rfl]; rfl
theorem mqaNeed_wg (g k J : Nat) : mqaNeed (oWg g k) J = 128 := by
  unfold mqaNeed
  have h5 := oWg_mod5 g k
  have h1 : (oWg g k == oBar0) = false := by have := oBar0_mod5; simp; omega
  have h4 : (oWg g k % 5 == 4) = false := by rw [h5]; rfl
  have h3 : (oWg g k % 5 == 3) = true := by rw [h5]; rfl
  simp [h1, h4, h3]
theorem mqaNeed_copy {o : Nat} (ho : o % 5 = 2) (J : Nat) : mqaNeed o J = 1 := by
  unfold mqaNeed
  have h1 : (o == oBar0) = false := by have := oBar0_mod5; simp; omega
  simp [h1, ho]
theorem mqaNeed_qFull {s : Nat} (hs : s < 3) (J : Nat) : mqaNeed (oQFull s) J = 8449 := by
  interval_cases s <;> rfl
theorem mqaNeed_qEmpty {s : Nat} (hs : s < 3) (J : Nat) : mqaNeed (oQEmpty s) J = 512 := by
  interval_cases s <;> rfl
theorem mqaNeed_kvFull {g s : Nat} (hg : g < 4) (hs : s < 3) (J : Nat) :
    mqaNeed (oKVFull g s) J = 8449 := by
  interval_cases g <;> interval_cases s <;> rfl
theorem mqaNeed_kvEmpty {g s : Nat} (hg : g < 4) (hs : s < 3) (J : Nat) :
    mqaNeed (oKVEmpty g s) J = 128 := by
  interval_cases g <;> interval_cases s <;> rfl

theorem mqaPhases_bar0 (T : Nat) (qCh : Nat → Bool) : mqaPhases T qCh oBar0 = 1 := by
  unfold mqaPhases; simp

theorem mqaPhases_warp (T : Nat) (qCh : Nat → Bool) (w : Nat) :
    mqaPhases T qCh (oWarp w) =
      if w < 16 then 3 + 4 * T
      else if w == 16 then if 0 < T then 6 + 2 * T + (qCount qCh T - 1) else 5
      else if w < 20 then if 0 < T then 4 + 2 * T else 4
      else 0 := by
  unfold mqaPhases
  have h5 := oWarp_mod5 w
  have hb : (oWarp w == oBar0) = false := by have := oBar0_mod5; simp; omega
  have hw : oWarp w / 5 / 16777216 = w := by unfold oWarp warpObjId; omega
  simp [hb, h5, hw]

theorem mqaPhases_qFull (T : Nat) (qCh : Nat → Bool) {s : Nat} (hs : s < 3) :
    mqaPhases T qCh (oQFull s) = stagePhases (qCount qCh T) s := by
  interval_cases s <;> unfold mqaPhases <;> simp [oBar0, oQFull, barObjId, mbarObjId]

theorem mqaPhases_qEmpty (T : Nat) (qCh : Nat → Bool) {s : Nat} (hs : s < 3) :
    mqaPhases T qCh (oQEmpty s) = stagePhases (qCount qCh T - 1) s := by
  interval_cases s <;> unfold mqaPhases <;> simp [oBar0, oQFull, oQEmpty, barObjId, mbarObjId]

theorem mqaPhases_kvFull (T : Nat) (qCh : Nat → Bool) {g s : Nat} (hg : g < 4) (hs : s < 3) :
    mqaPhases T qCh (oKVFull g s) = stagePhases T s := by
  interval_cases g <;> interval_cases s <;> unfold mqaPhases <;>
    simp [oBar0, oQFull, oQEmpty, oKVFull, oKVEmpty, barObjId, mbarObjId, List.range_succ]

theorem mqaPhases_kvEmpty (T : Nat) (qCh : Nat → Bool) {g s : Nat} (hg : g < 4) (hs : s < 3) :
    mqaPhases T qCh (oKVEmpty g s) = stagePhases T s := by
  interval_cases g <;> interval_cases s <;> unfold mqaPhases <;>
    simp [oBar0, oQFull, oQEmpty, oKVFull, oKVEmpty, barObjId, mbarObjId, List.range_succ]

private theorem ne_q_of_mod5 {o : Nat} (h : o % 5 ≠ 0) :
    (o == oQFull 0) = false ∧ (o == oQFull 1) = false ∧ (o == oQFull 2) = false ∧
    (o == oQEmpty 0) = false ∧ (o == oQEmpty 1) = false ∧ (o == oQEmpty 2) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    simp only [beq_eq_false_iff_ne]
    intro heq; subst heq
    simp [oQFull_mod5, oQEmpty_mod5] at h)

theorem mqaPhases_wg (T : Nat) (qCh : Nat → Bool) {g k : Nat} (hg : g < 4) (hk : k < T) :
    mqaPhases T qCh (oWg g k) = 1 := by
  unfold mqaPhases
  have h5 := oWg_mod5 g k
  have hb : (oWg g k == oBar0) = false := by have := oBar0_mod5; simp; omega
  have hq := ne_q_of_mod5 (o := oWg g k) (by omega)
  have hany : (List.range 4).any (fun g' => (List.range T).any (fun k' => oWg g k == oWg g' k')) = true :=
    List.any_eq_true.mpr ⟨g, List.mem_range.mpr hg,
      List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, beq_self_eq_true _⟩⟩
  simp [hb, h5, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hany]

theorem mqaPhases_copyQ0 {T : Nat} (hT : 0 < T) (qCh : Nat → Bool) :
    mqaPhases T qCh oCopyQ0 = 1 := by
  unfold mqaPhases
  have h5 := oCopyQ0_mod5
  have hq := ne_q_of_mod5 (o := oCopyQ0) (by omega)
  have hb : (oCopyQ0 == oBar0) = false := by decide
  simp [hb, h5, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hT]

theorem mqaPhases_copyW0 {T : Nat} (hT : 0 < T) (qCh : Nat → Bool) :
    mqaPhases T qCh oCopyW0 = 1 := by
  unfold mqaPhases
  have h5 := oCopyW0_mod5
  have hq := ne_q_of_mod5 (o := oCopyW0) (by omega)
  have hb : (oCopyW0 == oBar0) = false := by decide
  simp [hb, h5, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hT]

theorem mqaPhases_copyQ {T k : Nat} (qCh : Nat → Bool) (hk : k < T) (hp : prefQ qCh T k = true) :
    mqaPhases T qCh (oCopyQ k) = 1 := by
  unfold mqaPhases
  have hT : 0 < T := by omega
  have h5 := oCopyQ_mod5 k
  have hb : (oCopyQ k == oBar0) = false := by have := oBar0_mod5; simp; omega
  have hq := ne_q_of_mod5 (o := oCopyQ k) (by omega)
  have hany : (List.range T).any (fun k' => prefQ qCh T k' && (oCopyQ k == oCopyQ k' || oCopyQ k == oCopyW k')) = true :=
    List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, by simp [hp]⟩
  simp [hb, h5, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hT, hany]

theorem mqaPhases_copyW {T k : Nat} (qCh : Nat → Bool) (hk : k < T) (hp : prefQ qCh T k = true) :
    mqaPhases T qCh (oCopyW k) = 1 := by
  unfold mqaPhases
  have hT : 0 < T := by omega
  have h5 := oCopyW_mod5 k
  have hb : (oCopyW k == oBar0) = false := by have := oBar0_mod5; simp; omega
  have hq := ne_q_of_mod5 (o := oCopyW k) (by omega)
  have hany : (List.range T).any (fun k' => prefQ qCh T k' && (oCopyW k == oCopyQ k' || oCopyW k == oCopyW k')) = true :=
    List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, by simp [hp]⟩
  simp [hb, h5, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hT, hany]

theorem mqaPhases_copyKV {T g k : Nat} (qCh : Nat → Bool) (hg : g < 4) (hk : k < T) :
    mqaPhases T qCh (oCopyKV g k) = 1 := by
  unfold mqaPhases
  have hT : 0 < T := by omega
  have h5 := oCopyKV_mod5 g k
  have hb : (oCopyKV g k == oBar0) = false := by have := oBar0_mod5; simp; omega
  have hq := ne_q_of_mod5 (o := oCopyKV g k) (by omega)
  have hany : (List.range 4).any (fun g' => (List.range T).any (fun k' =>
      oCopyKV g k == oCopyKV g' k' || oCopyKV g k == oCopyKVS g' k')) = true :=
    List.any_eq_true.mpr ⟨g, List.mem_range.mpr hg,
      List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, by simp⟩⟩
  simp [hb, h5, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hT, hany]

theorem mqaPhases_copyKVS {T g k : Nat} (qCh : Nat → Bool) (hg : g < 4) (hk : k < T) :
    mqaPhases T qCh (oCopyKVS g k) = 1 := by
  unfold mqaPhases
  have hT : 0 < T := by omega
  have h5 := oCopyKVS_mod5 g k
  have hb : (oCopyKVS g k == oBar0) = false := by have := oBar0_mod5; simp; omega
  have hq := ne_q_of_mod5 (o := oCopyKVS g k) (by omega)
  have hany : (List.range 4).any (fun g' => (List.range T).any (fun k' =>
      oCopyKVS g k == oCopyKV g' k' || oCopyKVS g k == oCopyKVS g' k')) = true :=
    List.any_eq_true.mpr ⟨g, List.mem_range.mpr hg,
      List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, by simp⟩⟩
  simp [hb, h5, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2, hT, hany]

/-! ## 5. Strict Rank Monotonicity (`RanksBounded`) & `NoCircularWait` -/

/-- Every element of `xs` has strictly increasing `.2.2` (rank) inside `(lo, hi]`. -/
def RanksBounded (lo hi : Nat) (xs : List RAct) : Prop :=
  (∀ x ∈ xs, lo < x.2.2 ∧ x.2.2 ≤ hi) ∧
  (∀ i j, (hij : i < j) → (hj : j < xs.length) →
    (xs[i]'(Nat.lt_trans hij hj)).2.2 < (xs[j]'hj).2.2)

theorem ranksBounded_nil (lo hi : Nat) : RanksBounded lo hi [] :=
  ⟨(fun _ h => by cases h), (fun _ _ _ hj => by simp at hj)⟩

theorem ranksBounded_singleton {lo hi : Nat} {x : RAct} (hlo : lo < x.2.2) (hhi : x.2.2 ≤ hi) :
    RanksBounded lo hi [x] := by
  refine ⟨fun y hy => ?_, fun i j hij hj => ?_⟩
  · simp at hy; subst hy; exact ⟨hlo, hhi⟩
  · simp at hj; omega

theorem ranksBounded_weaken {lo₁ lo₂ hi₁ hi₂ : Nat} {xs : List RAct}
    (h : RanksBounded lo₁ hi₁ xs) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    RanksBounded lo₂ hi₂ xs :=
  ⟨fun x hx => ⟨Nat.lt_of_le_of_lt hlo (h.1 x hx).1, Nat.le_trans (h.1 x hx).2 hhi⟩, h.2⟩

theorem ranksBounded_append {lo mid hi : Nat} {xs ys : List RAct}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi)
    (hx : RanksBounded lo mid xs) (hy : RanksBounded mid hi ys) :
    RanksBounded lo hi (xs ++ ys) := by
  refine ⟨?_, ?_⟩
  · intro x hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact ⟨(hx.1 x h1).1, Nat.le_trans (hx.1 x h1).2 hhi⟩
    · exact ⟨Nat.lt_of_le_of_lt hlo (hy.1 x h2).1, (hy.1 x h2).2⟩
  · intro i j hij hj
    by_cases hjm : j < xs.length
    · have him : i < xs.length := Nat.lt_trans hij hjm
      rw [List.getElem_append_left him, List.getElem_append_left hjm]
      exact hx.2 i j hij hjm
    · have hjge : xs.length ≤ j := Nat.le_of_not_lt hjm
      rw [List.getElem_append_right hjge]
      by_cases him : i < xs.length
      · rw [List.getElem_append_left him]
        have hx1 := (hx.1 (xs[i]'him) (List.getElem_mem him)).2
        have hy1 := (hy.1 (ys[j - xs.length]'(by simp at hj; omega)) (List.getElem_mem _)).1
        exact Nat.lt_of_le_of_lt hx1 hy1
      · have hige : xs.length ≤ i := Nat.le_of_not_lt him
        rw [List.getElem_append_right hige]
        exact hy.2 (i - xs.length) (j - xs.length) (by omega) (by simp at hj; omega)

theorem ranksBounded_flatMap_range {f : Nat → List RAct} {base step : Nat} (hstep : 0 < step)
    (hf : ∀ k, RanksBounded (base + k * step) (base + (k + 1) * step) (f k)) :
    ∀ n, RanksBounded base (base + n * step) ((List.range n).flatMap f) := by
  intro n
  induction n with
  | zero => simpa using ranksBounded_nil base base
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have h1 := ranksBounded_append (lo := base) (mid := base + n * step) (hi := base + (n + 1) * step)
      (by omega) (by rw [Nat.add_mul, one_mul]; omega) ih (hf n)
    exact h1

theorem ranksBounded_mkWarpSync (w r rk : Nat) {lo hi : Nat} (hlo : lo < rk) (hhi : rk + 1 ≤ hi) :
    RanksBounded lo hi (mkWarpSync w r rk) := by
  unfold mkWarpSync
  refine ⟨fun x hx => ?_, fun i j hij hj => ?_⟩
  · simp at hx; rcases hx with rfl | rfl <;> dsimp <;> omega
  · simp at hj
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; dsimp; omega

theorem ranksBounded_mathIter (qCh : Nat → Bool) (g w k : Nat) :
    RanksBounded (200 + k * 100) (200 + (k + 1) * 100) (mathIter qCh g w k) := by
  unfold mathIter iterRank
  have h1 : RanksBounded (200 + k * 100) (200 + k * 100 + 56)
      (if qCh k && decide (0 < qCount qCh k) then
        [(.contrib (oQEmpty ((qCount qCh k - 1) % 3)) 1, ((qCount qCh k - 1) / 3 : Nat), 200 + 100 * k + 55)]
       else []) := by
    split_ifs
    · exact ranksBounded_singleton (by dsimp; omega) (by dsimp; omega)
    · exact ranksBounded_nil _ _
  have h2 : RanksBounded (200 + k * 100 + 56) (200 + k * 100 + 62)
      (if qCh k then
        [(.waitParity (oQFull (qCount qCh k % 3)) (parNat ((qCount qCh k / 3 : Nat) : ℤ)), ((qCount qCh k / 3 : Nat) : ℤ), 200 + 100 * k + 60)]
       else []) := by
    split_ifs
    · exact ranksBounded_singleton (by dsimp; omega) (by dsimp; omega)
    · exact ranksBounded_nil _ _
  have h3a : RanksBounded (200 + k * 100 + 62) (200 + k * 100 + 81)
      [ (.waitParity (oKVFull g (k % 3)) (parNat ((k / 3 : Nat) : ℤ)), ((k / 3 : Nat) : ℤ), 200 + 100 * k + 65),
        (.contrib (oWg g k) 1, 0, 200 + 100 * k + 70),
        (.waitParity (oWg g k) 0, 0, 200 + 100 * k + 75),
        (.contrib (oKVEmpty g (k % 3)) 1, ((k / 3 : Nat) : ℤ), 200 + 100 * k + 80) ] := by
    refine ⟨fun x hx => ?_, fun i j hij hj => ?_⟩
    · simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> dsimp <;> omega
    · simp at hj; have hi : i < 4 := by omega
      interval_cases i <;> interval_cases j <;> dsimp <;> omega
  have h3b := ranksBounded_append (mid := 200 + k * 100 + 81) (by omega) (by omega) h3a
    (ranksBounded_mkWarpSync w (3 + 4 * k) (200 + 100 * k + 82)
      (lo := 200 + k * 100 + 81) (hi := 200 + k * 100 + 83) (by omega) (by omega))
  have h3c := ranksBounded_append (mid := 200 + k * 100 + 83) (by omega) (by omega) h3b
    (ranksBounded_mkWarpSync w (3 + 4 * k + 1) (200 + 100 * k + 84)
      (lo := 200 + k * 100 + 83) (hi := 200 + k * 100 + 85) (by omega) (by omega))
  have h3d := ranksBounded_append (mid := 200 + k * 100 + 85) (by omega) (by omega) h3c
    (ranksBounded_mkWarpSync w (3 + 4 * k + 2) (200 + 100 * k + 86)
      (lo := 200 + k * 100 + 85) (hi := 200 + k * 100 + 87) (by omega) (by omega))
  have h3 := ranksBounded_append (mid := 200 + k * 100 + 87) (by omega) (by rw [Nat.add_mul]; omega) h3d
    (ranksBounded_mkWarpSync w (3 + 4 * k + 3) (200 + 100 * k + 88)
      (lo := 200 + k * 100 + 87) (hi := 200 + (k + 1) * 100) (by omega) (by rw [Nat.add_mul]; omega))
  exact ranksBounded_append (mid := 200 + k * 100 + 62) (by omega) (by rw [Nat.add_mul]; omega)
    (ranksBounded_append (mid := 200 + k * 100 + 56) (by omega) (by omega) h1 h2) h3

theorem ranksBounded_tma0Iter (T : Nat) (qCh : Nat → Bool) (isLeader : Bool) (k : Nat) :
    RanksBounded (200 + k * 100) (200 + (k + 1) * 100) (tma0Iter T qCh isLeader k) := by
  unfold tma0Iter iterRank
  have hq : RanksBounded (200 + k * 100) (200 + k * 100 + 29)
      (if prefQ qCh T k then
        [(.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (((qCount qCh k + 1) / 3 : Nat) - 1)),
          (((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1, 200 + 100 * k + 10)] ++
        mkWarpSync 16 (6 + 2 * k + prefQCount qCh T k) (200 + 100 * k + 15) ++
        (if isLeader then
          [ (.contrib (oCopyQ k) 1, 0, 200 + 100 * k + 20),
            (.contrib (oCopyW k) 1, 0, 200 + 100 * k + 23),
            (.contrib (oQFull ((qCount qCh k + 1) % 3)) 1, (((qCount qCh k + 1) / 3 : Nat) : ℤ), 200 + 100 * k + 28) ]
         else [])
       else []) := by
    split_ifs
    · have ha := ranksBounded_singleton (lo := 200 + k * 100) (hi := 200 + k * 100 + 12)
        (x := (.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (((qCount qCh k + 1) / 3 : Nat) - 1)),
          (((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1, 200 + 100 * k + 10)) (by dsimp; omega) (by dsimp; omega)
      have hb := ranksBounded_append (mid := 200 + k * 100 + 12) (by omega) (by omega) ha
        (ranksBounded_mkWarpSync 16 (6 + 2 * k + prefQCount qCh T k) (200 + 100 * k + 15)
          (lo := 200 + k * 100 + 12) (hi := 200 + k * 100 + 17) (by omega) (by omega))
      have hc : RanksBounded (200 + k * 100 + 17) (200 + k * 100 + 29)
          [ (.contrib (oCopyQ k) 1, 0, 200 + 100 * k + 20),
            (.contrib (oCopyW k) 1, 0, 200 + 100 * k + 23),
            (.contrib (oQFull ((qCount qCh k + 1) % 3)) 1, (((qCount qCh k + 1) / 3 : Nat) : ℤ), 200 + 100 * k + 28) ] := by
        refine ⟨fun x hx => ?_, fun i j hij hj => ?_⟩
        · simp at hx; rcases hx with rfl | rfl | rfl <;> dsimp <;> omega
        · simp at hj; have hi : i < 3 := by omega
          interval_cases i <;> interval_cases j <;> dsimp <;> omega
      exact ranksBounded_append (mid := 200 + k * 100 + 17) (by omega) (by omega) hb hc
    · have ha := ranksBounded_singleton (lo := 200 + k * 100) (hi := 200 + k * 100 + 12)
        (x := (.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (((qCount qCh k + 1) / 3 : Nat) - 1)),
          (((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1, 200 + 100 * k + 10)) (by dsimp; omega) (by dsimp; omega)
      have hb := ranksBounded_append (mid := 200 + k * 100 + 12) (by omega) (by omega) ha
        (ranksBounded_mkWarpSync 16 (6 + 2 * k + prefQCount qCh T k) (200 + 100 * k + 15)
          (lo := 200 + k * 100 + 12) (hi := 200 + k * 100 + 17) (by omega) (by omega))
      exact ranksBounded_append (mid := 200 + k * 100 + 17) (by omega) (by omega) hb (ranksBounded_nil _ _)
    · exact ranksBounded_nil _ _
  have hkv1 := ranksBounded_mkWarpSync 16 (6 + 2 * k + prefQCount qCh T k + if prefQ qCh T k then 1 else 0)
    (200 + 100 * k + 30) (lo := 200 + k * 100 + 29) (hi := 200 + k * 100 + 32) (by omega) (by omega)
  have hkv2 := ranksBounded_append (mid := 200 + k * 100 + 32) (by omega) (by omega) hkv1
    (ranksBounded_singleton (lo := 200 + k * 100 + 32) (hi := 200 + k * 100 + 37)
      (x := (.waitParity (oKVEmpty 0 (k % 3)) (parNat (((k / 3 : Nat) : ℤ) - 1)),
        (((k / 3 : Nat) : ℤ) - 1), 200 + 100 * k + 35)) (by dsimp; omega) (by dsimp; omega))
  have hkv3 := ranksBounded_append (mid := 200 + k * 100 + 37) (by omega) (by omega) hkv2
    (ranksBounded_mkWarpSync 16 (6 + 2 * k + prefQCount qCh T k + (if prefQ qCh T k then 1 else 0) + 1)
      (200 + 100 * k + 40) (hi := 200 + k * 100 + 42) (by omega) (by omega))
  have hkv4 : RanksBounded (200 + k * 100 + 42) (200 + (k + 1) * 100)
      (if isLeader then
        [ (.contrib (oCopyKV 0 k) 1, 0, 200 + 100 * k + 45),
          (.contrib (oCopyKVS 0 k) 1, 0, 200 + 100 * k + 48),
          (.contrib (oKVFull 0 (k % 3)) 1, ((k / 3 : Nat) : ℤ), 200 + 100 * k + 52) ]
       else []) := by
    split_ifs
    · refine ⟨fun x hx => ?_, fun i j hij hj => ?_⟩
      · simp at hx; rcases hx with rfl | rfl | rfl <;> dsimp <;> rw [Nat.add_mul] <;> omega
      · simp at hj; have hi : i < 3 := by omega
        interval_cases i <;> interval_cases j <;> dsimp <;> omega
    · exact ranksBounded_nil _ _
  have hkv := ranksBounded_append (mid := 200 + k * 100 + 42) (by omega) (by rw [Nat.add_mul]; omega) hkv3 hkv4
  exact ranksBounded_append (mid := 200 + k * 100 + 29) (by omega) (by rw [Nat.add_mul]; omega) hq hkv

theorem ranksBounded_tmaGIter (T : Nat) (qCh : Nat → Bool) (g : Nat) (isLeader : Bool) (k : Nat) :
    RanksBounded (200 + k * 100) (200 + (k + 1) * 100) (tmaGIter T qCh g isLeader k) := by
  unfold tmaGIter iterRank
  have hq : RanksBounded (200 + k * 100) (200 + k * 100 + 29)
      (if prefQ qCh T k then
        [(.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (((qCount qCh k + 1) / 3 : Nat) - 1)),
          (((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1, 200 + 100 * k + 10)]
       else []) := by
    split_ifs
    · exact ranksBounded_singleton (by dsimp; omega) (by dsimp; omega)
    · exact ranksBounded_nil _ _
  have hkv1 := ranksBounded_mkWarpSync (16 + g) (4 + 2 * k)
    (200 + 100 * k + 30) (lo := 200 + k * 100 + 29) (hi := 200 + k * 100 + 32) (by omega) (by omega)
  have hkv2 := ranksBounded_append (mid := 200 + k * 100 + 32) (by omega) (by omega) hkv1
    (ranksBounded_singleton (lo := 200 + k * 100 + 32) (hi := 200 + k * 100 + 37)
      (x := (.waitParity (oKVEmpty g (k % 3)) (parNat (((k / 3 : Nat) : ℤ) - 1)),
        (((k / 3 : Nat) : ℤ) - 1), 200 + 100 * k + 35)) (by dsimp; omega) (by dsimp; omega))
  have hkv3 := ranksBounded_append (mid := 200 + k * 100 + 37) (by omega) (by omega) hkv2
    (ranksBounded_mkWarpSync (16 + g) (4 + 2 * k + 1)
      (200 + 100 * k + 40) (hi := 200 + k * 100 + 42) (by omega) (by omega))
  have hkv4 : RanksBounded (200 + k * 100 + 42) (200 + (k + 1) * 100)
      (if isLeader then
        [ (.contrib (oCopyKV g k) 1, 0, 200 + 100 * k + 45),
          (.contrib (oCopyKVS g k) 1, 0, 200 + 100 * k + 48),
          (.contrib (oKVFull g (k % 3)) 1, ((k / 3 : Nat) : ℤ), 200 + 100 * k + 52) ]
       else []) := by
    split_ifs
    · refine ⟨fun x hx => ?_, fun i j hij hj => ?_⟩
      · simp at hx; rcases hx with rfl | rfl | rfl <;> dsimp <;> rw [Nat.add_mul] <;> omega
      · simp at hj; have hi : i < 3 := by omega
        interval_cases i <;> interval_cases j <;> dsimp <;> omega
    · exact ranksBounded_nil _ _
  have hkv := ranksBounded_append (mid := 200 + k * 100 + 42) (by omega) (by rw [Nat.add_mul]; omega) hkv3 hkv4
  exact ranksBounded_append (mid := 200 + k * 100 + 29) (by omega) (by rw [Nat.add_mul]; omega) hq hkv

theorem ranksBounded_mkBar0 {lo hi : Nat} (hlo : lo < 100) (hhi : 101 ≤ hi) :
    RanksBounded lo hi mkBar0 := by
  unfold mkBar0
  refine ⟨fun x hx => ?_, fun i j hij hj => ?_⟩
  · simp at hx; rcases hx with rfl | rfl <;> dsimp <;> omega
  · simp at hj; have : i = 0 := by omega
    have : j = 1 := by omega
    subst_vars; dsimp; omega

private theorem allThreadsR_mem (T : Nat) (qCh : Nat → Bool) (t : Fin (allThreadsR T qCh).size) :
    (allThreadsR T qCh)[t.1]'t.2 ∈
      (List.range 640).map (ctaProgR T qCh) ++
      (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3) := by
  have h : (allThreadsR T qCh)[t.1]'t.2 ∈ (allThreadsR T qCh).toList := by
    rw [← Array.getElem_toList]; exact List.getElem_mem _
  exact h

/-- Every thread's action list in `allThreadsR T qCh` has strictly increasing ranks. -/
theorem allThreadsR_strictRanks (T : Nat) (qCh : Nat → Bool) (t : Fin (allThreadsR T qCh).size) :
    ∀ i j, (hij : i < j) → (hj : j < ((allThreadsR T qCh)[t.1]'t.2).length) →
      (((allThreadsR T qCh)[t.1]'t.2)[i]'(Nat.lt_trans hij hj)).2.2 <
      (((allThreadsR T qCh)[t.1]'t.2)[j]'hj).2.2 := by
  have hmem := allThreadsR_mem T qCh t
  rcases List.mem_append.mp hmem with hcta | hcp
  · rcases List.mem_map.mp hcta with ⟨tid, _, htid⟩
    rw [← htid]
    unfold ctaProgR
    split_ifs
    · -- mathProg
      have hpre := ranksBounded_append (mid := 40) (by omega) (by omega)
        (ranksBounded_append (mid := 25) (by omega) (by omega)
          (ranksBounded_append (mid := 15) (by omega) (by omega)
            (ranksBounded_mkWarpSync (tid / 32) 0 10 (lo := 0) (hi := 15) (by omega) (by omega))
            (ranksBounded_mkWarpSync (tid / 32) 1 20 (hi := 25) (by omega) (by omega)))
          (ranksBounded_mkWarpSync (tid / 32) 2 30 (hi := 40) (by omega) (by omega)))
        (ranksBounded_mkBar0 (lo := 40) (hi := 200) (by omega) (by omega))
      have hloop := ranksBounded_flatMap_range (by omega : 0 < 100) (ranksBounded_mathIter qCh (tid / 128) (tid / 32)) T
      exact (ranksBounded_append (mid := 200) (by omega) (by omega) hpre hloop).2
    · -- tma0Prog
      have hpre0 := ranksBounded_append (mid := 60) (by omega) (by omega)
        (ranksBounded_append (mid := 45) (by omega) (by omega)
          (ranksBounded_append (mid := 35) (by omega) (by omega)
            (ranksBounded_append (mid := 25) (by omega) (by omega)
              (ranksBounded_append (mid := 15) (by omega) (by omega)
                (ranksBounded_mkWarpSync 16 0 10 (lo := 0) (hi := 15) (by omega) (by omega))
                (ranksBounded_mkWarpSync 16 1 20 (hi := 25) (by omega) (by omega)))
              (ranksBounded_mkWarpSync 16 2 30 (hi := 35) (by omega) (by omega)))
            (ranksBounded_mkWarpSync 16 3 40 (hi := 45) (by omega) (by omega)))
          (ranksBounded_mkWarpSync 16 4 50 (hi := 60) (by omega) (by omega)))
        (ranksBounded_mkBar0 (lo := 60) (hi := 105) (by omega) (by omega))
      unfold tma0Prog
      by_cases hT : 0 < T
      · simp only [hT, ↓reduceIte]
        have hpeel1 := ranksBounded_mkWarpSync 16 5 110 (lo := 105) (hi := 115) (by omega) (by omega)
        have hpeel2 : RanksBounded 115 200
            (if (tid == 512) = true then
              [(.contrib oCopyQ0 1, 0, 120), (.contrib oCopyW0 1, 0, 125), (.contrib (oQFull 0) 1, 0, 130)]
             else []) := by
          by_cases hl : (tid == 512) = true
          · simp only [hl, ↓reduceIte]
            refine ⟨fun x hx => ?_, fun i j hij hj => ?_⟩
            · simp at hx; rcases hx with rfl | rfl | rfl <;> dsimp <;> omega
            · simp at hj; have hi : i < 3 := by omega
              interval_cases i <;> interval_cases j <;> dsimp <;> omega
          · simp only [hl, ↓reduceIte]; exact ranksBounded_nil _ _
        have hpeel := ranksBounded_append (mid := 115) (by omega) (by omega) hpeel1 hpeel2
        have hloop := ranksBounded_flatMap_range (by omega : 0 < 100) (ranksBounded_tma0Iter T qCh (tid == 512)) T
        simpa only [List.append_assoc] using (ranksBounded_append (mid := 105) (by omega) (by omega) hpre0
          (ranksBounded_append (mid := 200) (by omega) (by omega) hpeel hloop)).2
      · simp only [hT, ↓reduceIte]
        simpa only [List.append_assoc] using (ranksBounded_append (mid := 105) (by omega) (by omega) hpre0 (ranksBounded_nil 105 105)).2
    · -- tmaGProg
      let g := (tid - 512) / 32
      have hpre0 := ranksBounded_append (mid := 60) (by omega) (by omega)
        (ranksBounded_append (mid := 35) (by omega) (by omega)
          (ranksBounded_append (mid := 25) (by omega) (by omega)
            (ranksBounded_append (mid := 15) (by omega) (by omega)
              (ranksBounded_mkWarpSync (16 + g) 0 10 (lo := 0) (hi := 15) (by omega) (by omega))
              (ranksBounded_mkWarpSync (16 + g) 1 20 (hi := 25) (by omega) (by omega)))
            (ranksBounded_mkWarpSync (16 + g) 2 30 (hi := 35) (by omega) (by omega)))
          (ranksBounded_mkWarpSync (16 + g) 3 40 (hi := 60) (by omega) (by omega)))
        (ranksBounded_mkBar0 (lo := 60) (hi := 200) (by omega) (by omega))
      unfold tmaGProg
      split_ifs with hT
      · have hloop := ranksBounded_flatMap_range (by omega : 0 < 100)
          (ranksBounded_tmaGIter T qCh g (tid % 32 == 0)) T
        exact (ranksBounded_append (mid := 200) (by omega) (by omega) hpre0 hloop).2
      · exact (ranksBounded_append (mid := 200) (by omega) (by omega) hpre0 (ranksBounded_nil 200 200)).2
  · -- copy threads: every copy thread is a 2-element list with rk0 + 1 = rk1
    have h2 : ∀ xs ∈ tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3,
        ∃ a b n₁ n₂ rk, xs = [(a, n₁, rk), (b, n₂, rk + 1)] := by
      intro xs hxs
      have hG : ∀ g, xs ∈ tmaGCopies T g → ∃ a b n₁ n₂ rk, xs = [(a, n₁, rk), (b, n₂, rk + 1)] := by
        intro g hg
        unfold tmaGCopies at hg
        split_ifs at hg with hT
        · rcases List.mem_flatMap.mp hg with ⟨k, _, hk⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
        · cases hg
      rcases List.mem_append.mp hxs with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2'
          · unfold tma0Copies at h1
            split_ifs at h1 with hT
            · rcases List.mem_append.mp h1 with hpre | hlp
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
                rcases hpre with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
              · rcases List.mem_flatMap.mp hlp with ⟨k, _, hk⟩
                rcases List.mem_append.mp hk with hqc | hkvc
                · split_ifs at hqc
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqc
                    rcases hqc with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
                  · cases hqc
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkvc
                  rcases hkvc with rfl | rfl <;> exact ⟨_, _, _, _, _, rfl⟩
            · cases h1
          · exact hG 1 h2'
        · exact hG 2 h3
      · exact hG 3 h4
    obtain ⟨a, b, n₁, n₂, rk, heq⟩ := h2 _ hcp
    rw [heq]
    intro i j hij hj
    simp at hj
    have : i = 0 := by omega
    have : j = 1 := by omega
    subst_vars; dsimp; omega

/-! ## 6. Exact Classification of Every `contrib` and `wait` in `allThreadsR` -/

/-- Exact canonical rank of warp `w`'s round `r` `warpSync` (`contrib` at `warpRank`, `waitRound` at `warpRank + 1`). -/
def warpRank (T : Nat) (qCh : Nat → Bool) (w r : Nat) : Nat :=
  if w < 16 then
    if r == 0 then 10 else if r == 1 then 20 else if r == 2 then 30
    else iterRank ((r - 3) / 4) + 82 + 2 * ((r - 3) % 4)
  else if w == 16 then
    if r == 0 then 10 else if r == 1 then 20 else if r == 2 then 30
    else if r == 3 then 40 else if r == 4 then 50 else if r == 5 then 110
    else
      -- Inside loop: each iteration `k` uses rounds `wBase = 6 + 2*k + prefQCount k`,
      -- optionally `wBase` at `B+15`, then `wMid` at `B+30`, `wMid+1` at `B+40`.
      match (List.range T).find? (fun k =>
        let wb := 6 + 2 * k + prefQCount qCh T k
        let wm := wb + if prefQ qCh T k then 1 else 0
        (prefQ qCh T k && r == wb) || r == wm || r == wm + 1) with
      | some k =>
        let wb := 6 + 2 * k + prefQCount qCh T k
        let wm := wb + if prefQ qCh T k then 1 else 0
        if prefQ qCh T k && r == wb then iterRank k + 15
        else if r == wm then iterRank k + 30
        else iterRank k + 40
      | none => 0
  else
    if r == 0 then 10 else if r == 1 then 20 else if r == 2 then 30 else if r == 3 then 40
    else iterRank ((r - 4) / 2) + if (r - 4) % 2 == 0 then 30 else 40

/-- Every `(act, n, rk)` belonging to `mkWarpSync w r rk₀` gives exact round and rank. -/
private theorem warp0_round_unique {T : Nat} {qCh : Nat → Bool} {k₁ k₂ r : Nat}
    (hk₁ : k₁ < T) (hk₂ : k₂ < T)
    (h1 : let wb := 6 + 2 * k₁ + prefQCount qCh T k₁
          let wm := wb + if prefQ qCh T k₁ then 1 else 0
          (prefQ qCh T k₁ = true ∧ r = wb) ∨ r = wm ∨ r = wm + 1)
    (h2 : let wb := 6 + 2 * k₂ + prefQCount qCh T k₂
          let wm := wb + if prefQ qCh T k₂ then 1 else 0
          (prefQ qCh T k₂ = true ∧ r = wb) ∨ r = wm ∨ r = wm + 1) :
    k₁ = k₂ := by
  by_contra hne
  have step : ∀ a b, a < b →
      6 + 2 * a + prefQCount qCh T a + (if prefQ qCh T a then 1 else 0) + 1 <
      6 + 2 * b + prefQCount qCh T b := by
    intro a b hab
    have h1 : prefQCount qCh T a + (if prefQ qCh T a then 1 else 0) = prefQCount qCh T (a + 1) := rfl
    have h2 : prefQCount qCh T (a + 1) ≤ prefQCount qCh T b := prefQCount_mono qCh T hab
    omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hs := step k₁ k₂ hlt
    dsimp only at h1 h2; split_ifs at h1 h2 hs <;> omega
  · have hs := step k₂ k₁ hgt
    dsimp only at h1 h2; split_ifs at h1 h2 hs <;> omega

private theorem warpRank_math_iter {T w k d : Nat} {qCh : Nat → Bool} (hw : w < 16) (hd : d < 4) :
    warpRank T qCh w (3 + 4 * k + d) = iterRank k + 82 + 2 * d := by
  unfold warpRank
  simp only [hw, ↓reduceIte, beq_iff_eq,
    show 3 + 4 * k + d ≠ 0 by omega, show 3 + 4 * k + d ≠ 1 by omega, show 3 + 4 * k + d ≠ 2 by omega]
  have h1 : (3 + 4 * k + d - 3) / 4 = k := by omega
  have h2 : (3 + 4 * k + d - 3) % 4 = d := by omega
  rw [h1, h2]

private theorem warpRank_tmaG_iter {T g k d : Nat} {qCh : Nat → Bool} (hg : 1 ≤ g) (hd : d < 2) :
    warpRank T qCh (16 + g) (4 + 2 * k + d) = iterRank k + if d = 0 then 30 else 40 := by
  unfold warpRank
  have h16 : ¬ (16 + g < 16) := by omega
  have hn16 : (16 + g == 16) = false := by simp; omega
  simp only [h16, hn16, ↓reduceIte, Bool.false_eq_true, beq_iff_eq,
    show 4 + 2 * k + d ≠ 0 by omega, show 4 + 2 * k + d ≠ 1 by omega,
    show 4 + 2 * k + d ≠ 2 by omega, show 4 + 2 * k + d ≠ 3 by omega]
  have h1 : (4 + 2 * k + d - 4) / 2 = k := by omega
  have h2 : (4 + 2 * k + d - 4) % 2 = d := by omega
  rw [h1, h2]

private theorem warpRank_tma0_iter {T k : Nat} {qCh : Nat → Bool} (hk : k < T) :
    let wb := 6 + 2 * k + prefQCount qCh T k
    let wm := wb + if prefQ qCh T k then 1 else 0
    (prefQ qCh T k = true → warpRank T qCh 16 wb = iterRank k + 15) ∧
    warpRank T qCh 16 wm = iterRank k + 30 ∧
    warpRank T qCh 16 (wm + 1) = iterRank k + 40 := by
  intro wb wm
  have hge6 : ∀ r, (prefQ qCh T k = true ∧ r = wb) ∨ r = wm ∨ r = wm + 1 → 6 ≤ r := by
    intro r hr; dsimp only [wb, wm] at hr; rcases hr with ⟨_, rfl⟩ | rfl | rfl <;> omega
  have hfind : ∀ r, ((prefQ qCh T k = true ∧ r = wb) ∨ r = wm ∨ r = wm + 1) →
      ((List.range T).find? fun k' =>
        let wb' := 6 + 2 * k' + prefQCount qCh T k'
        let wm' := wb' + if prefQ qCh T k' then 1 else 0
        (prefQ qCh T k' && r == wb') || r == wm' || r == wm' + 1) = some k := by
    intro r hr
    have hpred : ((prefQ qCh T k && r == wb) || r == wm || r == wm + 1) = true := by
      rcases hr with ⟨hp, rfl⟩ | rfl | rfl
      · simp [hp]
      · simp
      · simp
    have hsome : ((List.range T).find? fun k' =>
        let wb' := 6 + 2 * k' + prefQCount qCh T k'
        let wm' := wb' + if prefQ qCh T k' then 1 else 0
        (prefQ qCh T k' && r == wb') || r == wm' || r == wm' + 1).isSome = true :=
      List.find?_isSome.mpr ⟨k, List.mem_range.mpr hk, hpred⟩
    cases hf : (List.range T).find? fun k' =>
        let wb' := 6 + 2 * k' + prefQCount qCh T k'
        let wm' := wb' + if prefQ qCh T k' then 1 else 0
        (prefQ qCh T k' && r == wb') || r == wm' || r == wm' + 1 with
    | none => rw [hf] at hsome; cases hsome
    | some k' =>
      have hk' := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hp' := List.find?_some hf
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp'
      have heq : k' = k := warp0_round_unique hk' hk
        (by rcases hp' with (⟨h1, h2⟩ | h2) | h2; exact Or.inl ⟨h1, h2⟩; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr h2))
        hr
      subst heq; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    have h6 := hge6 wb (Or.inl ⟨hp, rfl⟩)
    have hf := hfind wb (Or.inl ⟨hp, rfl⟩)
    unfold warpRank
    simp only [show ¬ (16 < 16) by omega, ↓reduceIte, beq_self_eq_true,
      show (wb == 0) = false by simp; omega, show (wb == 1) = false by simp; omega,
      show (wb == 2) = false by simp; omega, show (wb == 3) = false by simp; omega,
      show (wb == 4) = false by simp; omega, show (wb == 5) = false by simp; omega,
      Bool.false_eq_true]
    rw [hf]; simp [hp, wb]
  · have h6 := hge6 wm (Or.inr (Or.inl rfl))
    have hf := hfind wm (Or.inr (Or.inl rfl))
    unfold warpRank
    have hne : (prefQ qCh T k && wm == wb) = false := by
      cases hp : prefQ qCh T k
      · rfl
      · dsimp only [wm]; simp [hp]
    simp only [show ¬ (16 < 16) by omega, ↓reduceIte, beq_self_eq_true,
      show (wm == 0) = false by simp; omega, show (wm == 1) = false by simp; omega,
      show (wm == 2) = false by simp; omega, show (wm == 3) = false by simp; omega,
      show (wm == 4) = false by simp; omega, show (wm == 5) = false by simp; omega,
      Bool.false_eq_true]
    rw [hf]; simp [hne, wb, wm]
  · have h6 := hge6 (wm + 1) (Or.inr (Or.inr rfl))
    have hf := hfind (wm + 1) (Or.inr (Or.inr rfl))
    unfold warpRank
    have hne1 : (prefQ qCh T k && (wm + 1) == wb) = false := by
      cases hp : prefQ qCh T k
      · rfl
      · dsimp only [wm]; simp [hp]; omega
    have hne2 : ((wm + 1) == wm) = false := by simp
    simp only [show ¬ (16 < 16) by omega, ↓reduceIte, beq_self_eq_true,
      show (wm + 1 == 0) = false by simp, show (wm + 1 == 1) = false by simp; omega,
      show (wm + 1 == 2) = false by simp; omega, show (wm + 1 == 3) = false by simp; omega,
      show (wm + 1 == 4) = false by simp; omega, show (wm + 1 == 5) = false by simp; omega,
      Bool.false_eq_true]
    rw [hf]; simp [hne1, hne2, wb, wm]

/-- Complete characterization of every `.contrib o amt` occurring in `allThreadsR T qCh`. -/
theorem mem_allThreadsR_contrib {T : Nat} {qCh : Nat → Bool} (hq0 : 0 < T → qCh 0 = true)
    {t : Fin (allThreadsR T qCh).size} {o amt : Nat} {n : ℤ} {rk : Nat}
    (hmem : (SyncAct.contrib o amt, n, rk) ∈ (allThreadsR T qCh)[t.1]'t.2) :
    0 < amt ∧ 0 ≤ n ∧ n < (mqaPhases T qCh o : ℤ) ∧
    ( (o = oBar0 ∧ n = 0 ∧ rk = 100) ∨
      (∃ w < 20, o = oWarp w ∧ rk = warpRank T qCh w n.toNat) ∨
      (∃ s < 3, o = oQFull s ∧
        let m := 3 * n.toNat + s
        m < qCount qCh T ∧
        ((m = 0 ∧ rk ≤ 130) ∨ (0 < m ∧ rk ≤ iterRank (qIterOf qCh T (m - 1)) + 28))) ∨
      (∃ s < 3, o = oQEmpty s ∧
        let m := 3 * n.toNat + s
        m + 1 < qCount qCh T ∧ rk = iterRank (qIterOf qCh T (m + 1)) + 55) ∨
      (∃ g < 4, ∃ s < 3, o = oKVFull g s ∧
        3 * n.toNat + s < T ∧ rk ≤ iterRank (3 * n.toNat + s) + 52) ∨
      (∃ g < 4, ∃ s < 3, o = oKVEmpty g s ∧
        3 * n.toNat + s < T ∧ rk = iterRank (3 * n.toNat + s) + 80) ∨
      (∃ g < 4, ∃ k < T, o = oWg g k ∧ n = 0 ∧ rk = iterRank k + 70) ∨
      (0 < T ∧ o = oCopyQ0 ∧ n = 0 ∧ rk = 120) ∨
      (0 < T ∧ o = oCopyW0 ∧ n = 0 ∧ rk = 125) ∨
      (∃ k < T, prefQ qCh T k = true ∧ o = oCopyQ k ∧ n = 0 ∧ rk = iterRank k + 20) ∨
      (∃ k < T, prefQ qCh T k = true ∧ o = oCopyW k ∧ n = 0 ∧ rk = iterRank k + 23) ∨
      (∃ g < 4, ∃ k < T, o = oCopyKV g k ∧ n = 0 ∧ rk = iterRank k + 45) ∨
      (∃ g < 4, ∃ k < T, o = oCopyKVS g k ∧ n = 0 ∧ rk = iterRank k + 48) ) := by
  have htmem := allThreadsR_mem T qCh t
  rcases List.mem_append.mp htmem with hcta | hcp
  · rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
    have htid : tid < 640 := List.mem_range.mp htidR
    rw [← htidEq] at hmem
    unfold ctaProgR at hmem
    split_ifs at hmem with h512 h544
    · -- mathProg
      let g := tid / 128
      let w := tid / 32
      have hg : g < 4 := by omega
      have hw : w < 16 := by omega
      unfold mathProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
        Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hmem
      rcases hmem with ((((h | h) | h) | h) | hloop)
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨w, by omega, rfl, ?_⟩)⟩
        · rw [mqaPhases_warp]; simp [hw]; omega
        · unfold warpRank; simp [hw]
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨w, by omega, rfl, ?_⟩)⟩
        · rw [mqaPhases_warp]; simp [hw]; omega
        · unfold warpRank; simp [hw]
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨w, by omega, rfl, ?_⟩)⟩
        · rw [mqaPhases_warp]; simp [hw]; omega
        · unfold warpRank; simp [hw]
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨by omega, by omega, by rw [mqaPhases_bar0]; omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · rcases List.mem_flatMap.mp hloop with ⟨k, hkR, hkm⟩
        have hk : k < T := List.mem_range.mp hkR
        unfold mathIter mkWarpSync at hkm
        simp only [List.mem_append] at hkm
        rcases hkm with (hrel | hqw) | (((((htl | hw0) | hw1) | hw2) | hw3))
        · split_ifs at hrel with hc
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              SyncAct.contrib.injEq] at hrel
            rcases hrel with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            have hmLt : qCount qCh k < qCount qCh T := qCount_lt_of_qCh hk hc.1
            have hs : (qCount qCh k - 1) % 3 < 3 := by omega
            have hki : qIterOf qCh T (qCount qCh k) = k := qIterOf_eq_of hk hc.1 rfl
            refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs, rfl, ?_, ?_⟩)))⟩
            · rw [mqaPhases_qEmpty T qCh hs]
              have := (stagePhases_spec (N := qCount qCh T - 1) (r := (qCount qCh k - 1) / 3) hs).mpr (by omega)
              omega
            · dsimp; omega
            · dsimp; have : 3 * (((qCount qCh k - 1 : Nat) : ℤ) / 3).toNat + (qCount qCh k - 1) % 3 + 1 = qCount qCh k := by omega
              rw [this, hki]
          · cases hrel
        · split_ifs at hqw <;> simp at hqw
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq,
            SyncAct.contrib.injEq, reduceCtorEq, false_and] at htl
          rcases htl with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          · refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, k, hk, rfl, rfl, rfl⟩))))))⟩
            rw [mqaPhases_wg T qCh hg hk]; omega
          · have hs : k % 3 < 3 := by omega
            refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, _, hs, rfl, ?_, ?_⟩)))))⟩
            · rw [mqaPhases_kvEmpty T qCh hg hs]
              have := (stagePhases_spec (N := T) (r := k / 3) hs).mpr (by omega)
              omega
            · simp only [Int.toNat_natCast]; omega
            · simp only [Int.toNat_natCast]; rw [show 3 * (k / 3) + k % 3 = k by omega]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hw0
          rcases hw0 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨w, by omega, rfl, ?_⟩)⟩
          · rw [mqaPhases_warp]; simp [hw]; omega
          · simp only [Int.toNat_natCast]; first | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hw (by omega); simp only [Nat.add_zero] at this; omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hw (by omega); omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hw1
          rcases hw1 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨w, by omega, rfl, ?_⟩)⟩
          · rw [mqaPhases_warp]; simp [hw]; omega
          · simp only [Int.toNat_natCast]; first | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hw (by omega); simp only [Nat.add_zero] at this; omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hw (by omega); omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hw2
          rcases hw2 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨w, by omega, rfl, ?_⟩)⟩
          · rw [mqaPhases_warp]; simp [hw]; omega
          · simp only [Int.toNat_natCast]; first | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hw (by omega); simp only [Nat.add_zero] at this; omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hw (by omega); omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hw3
          rcases hw3 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
          refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨w, by omega, rfl, ?_⟩)⟩
          · rw [mqaPhases_warp]; simp [hw]; omega
          · simp only [Int.toNat_natCast]; first | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hw (by omega); simp only [Nat.add_zero] at this; omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hw (by omega); omega)
    · -- tma0Prog
      unfold tma0Prog mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
        Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hmem
      rcases hmem with ((((((h | h) | h) | h) | h) | h) | htail)
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, rfl⟩)⟩
        rw [mqaPhases_warp]; simp; split_ifs <;> omega
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, rfl⟩)⟩
        rw [mqaPhases_warp]; simp; split_ifs <;> omega
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, rfl⟩)⟩
        rw [mqaPhases_warp]; simp; split_ifs <;> omega
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, rfl⟩)⟩
        rw [mqaPhases_warp]; simp; split_ifs <;> omega
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, rfl⟩)⟩
        rw [mqaPhases_warp]; simp; split_ifs <;> omega
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨by omega, by omega, by rw [mqaPhases_bar0]; omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte, List.mem_append] at htail
          rcases htail with (hw5 | hpeel) | hloop
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hw5
            rcases hw5 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, rfl⟩)⟩
            rw [mqaPhases_warp]; simp [hT]; omega
          · by_cases hl : (tid == 512) = true
            · simp only [hl, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, SyncAct.contrib.injEq] at hpeel
              rcases hpeel with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              · exact ⟨by omega, by omega, by rw [mqaPhases_copyQ0 hT]; omega,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, rfl, rfl, rfl⟩)))))))⟩
              · exact ⟨by omega, by omega, by rw [mqaPhases_copyW0 hT]; omega,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, rfl, rfl, rfl⟩))))))))⟩
              · have hQpos := qCount_pos_of_pos hT (hq0 hT)
                refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inl ⟨0, by omega, rfl, ?_, Or.inl ⟨rfl, by omega⟩⟩))⟩
                · rw [mqaPhases_qFull T qCh (by omega)]; unfold stagePhases; omega
                · dsimp; omega
            · simp only [hl, ↓reduceIte] at hpeel; cases hpeel
          · rcases List.mem_flatMap.mp hloop with ⟨k, hkR, hkm⟩
            have hk : k < T := List.mem_range.mp hkR
            have hwr := warpRank_tma0_iter (qCh := qCh) hk
            have hpLe : prefQCount qCh T k + (if prefQ qCh T k then 1 else 0) ≤ qCount qCh T - 1 := by
              have h1 : prefQCount qCh T k + (if prefQ qCh T k then 1 else 0) = prefQCount qCh T (k + 1) := rfl
              rw [h1, ← prefQCount_T (qCh := qCh) (T := T)]
              exact prefQCount_mono qCh T hk
            unfold tma0Iter mkWarpSync at hkm
            simp only [List.mem_append] at hkm
            rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
            · by_cases hp : prefQ qCh T k = true
              · simp only [hp, ↓reduceIte, List.mem_append] at hqp
                rcases hqp with (hwq | hws0) | hqldr
                · simp at hwq
                · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hws0
                  rcases hws0 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                  refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, ?_⟩)⟩
                  · rw [mqaPhases_warp]; simp [hT, hp] at hpLe ⊢; omega
                  · simp only [Int.toNat_natCast]; exact (hwr.1 hp).symm
                · by_cases hl : (tid == 512) = true
                  · simp only [hl, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, SyncAct.contrib.injEq] at hqldr
                    rcases hqldr with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                    · exact ⟨by omega, by omega, by rw [mqaPhases_copyQ qCh hk hp]; omega,
                        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hp, rfl, rfl, rfl⟩)))))))))⟩
                    · exact ⟨by omega, by omega, by rw [mqaPhases_copyW qCh hk hp]; omega,
                        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hp, rfl, rfl, rfl⟩))))))))))⟩
                    · simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp
                      have hs : (qCount qCh k + 1) % 3 < 3 := by omega
                      have hki : qIterOf qCh T (qCount qCh k) = k := qIterOf_eq_of hk hp.1 rfl
                      refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inl ⟨_, hs, rfl, ?_, Or.inr ⟨?_, ?_⟩⟩))⟩
                      · rw [mqaPhases_qFull T qCh hs]
                        have := (stagePhases_spec (N := qCount qCh T) (r := (qCount qCh k + 1) / 3) hs).mpr (by omega)
                        omega
                      · dsimp; omega
                      · dsimp; omega
                      · dsimp; have : 3 * (((qCount qCh k : ℤ) + 1) / 3).toNat + (qCount qCh k + 1) % 3 - 1 = qCount qCh k := by omega
                        rw [this, hki]
                  · simp only [hl, ↓reduceIte] at hqldr; cases hqldr
              · simp only [hp, ↓reduceIte] at hqp; cases hqp
            · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hws1
              rcases hws1 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, ?_⟩)⟩
              · rw [mqaPhases_warp]; simp [hT]; have := hpLe; split_ifs at this ⊢ <;> omega
              · simp only [Int.toNat_natCast]; exact hwr.2.1.symm
            · simp at hwe
            · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hws2
              rcases hws2 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16, by omega, rfl, ?_⟩)⟩
              · rw [mqaPhases_warp]; simp [hT]; have := hpLe; split_ifs at this ⊢ <;> omega
              · simp only [Int.toNat_natCast]; exact hwr.2.2.symm
            · by_cases hl : (tid == 512) = true
              · simp only [hl, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, SyncAct.contrib.injEq] at hldr
                rcases hldr with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
                · exact ⟨by omega, by omega, by rw [mqaPhases_copyKV qCh (by omega) hk]; omega,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, k, hk, rfl, rfl, rfl⟩)))))))))))⟩
                · exact ⟨by omega, by omega, by rw [mqaPhases_copyKVS qCh (by omega) hk]; omega,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, k, hk, rfl, rfl, rfl⟩)))))))))))⟩
                · have hs : k % 3 < 3 := by omega
                  refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, _, hs, rfl, ?_, ?_⟩))))⟩
                  · rw [mqaPhases_kvFull T qCh (by omega) hs]
                    have := (stagePhases_spec (N := T) (r := k / 3) hs).mpr (by omega)
                    omega
                  · simp only [Int.toNat_natCast]; omega
                  · simp only [Int.toNat_natCast]; rw [show 3 * (k / 3) + k % 3 = k by omega]
              · simp only [hl, ↓reduceIte] at hldr; cases hldr
        · simp only [hT, ↓reduceIte] at htail; cases htail
    · -- tmaGProg
      let g := (tid - 512) / 32
      have hg1 : 1 ≤ g := by omega
      have hg4 : g < 4 := by omega
      have hw16 : ¬ (16 + g < 16) := by omega
      have hwn16 : (16 + g == 16) = false := by simp; omega
      have hw20 : 16 + g < 20 := by omega
      unfold tmaGProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
        Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hmem
      rcases hmem with (((((h | h) | h) | h) | h) | htail)
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16 + g, hw20, rfl, ?_⟩)⟩
        · rw [mqaPhases_warp]; simp [hw16, hwn16, hw20]; split_ifs <;> omega
        · unfold warpRank; simp [hw16, hwn16]
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16 + g, hw20, rfl, ?_⟩)⟩
        · rw [mqaPhases_warp]; simp [hw16, hwn16, hw20]; split_ifs <;> omega
        · unfold warpRank; simp [hw16, hwn16]
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16 + g, hw20, rfl, ?_⟩)⟩
        · rw [mqaPhases_warp]; simp [hw16, hwn16, hw20]; split_ifs <;> omega
        · unfold warpRank; simp [hw16, hwn16]
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16 + g, hw20, rfl, ?_⟩)⟩
        · rw [mqaPhases_warp]; simp [hw16, hwn16, hw20]; split_ifs <;> omega
        · unfold warpRank; simp [hw16, hwn16]
      · rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨by omega, by omega, by rw [mqaPhases_bar0]; omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · split_ifs at htail with hT
        · rcases List.mem_flatMap.mp htail with ⟨k, hkR, hkm⟩
          have hk : k < T := List.mem_range.mp hkR
          unfold tmaGIter mkWarpSync at hkm
          simp only [List.mem_append] at hkm
          rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
          · split_ifs at hqp <;> simp at hqp
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hws1
            rcases hws1 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16 + g, hw20, rfl, ?_⟩)⟩
            · rw [mqaPhases_warp]; simp [hw16, hwn16, hw20, hT]; omega
            · simp only [Int.toNat_natCast]; first | (have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 0) hg1 (by omega); simp at this; omega) | (have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 1) hg1 (by omega); simp at this; omega)
          · simp at hwe
          · simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq, SyncAct.contrib.injEq, reduceCtorEq, false_and] at hws2
            rcases hws2 with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            refine ⟨by omega, by omega, ?_, Or.inr (Or.inl ⟨16 + g, hw20, rfl, ?_⟩)⟩
            · rw [mqaPhases_warp]; simp [hw16, hwn16, hw20, hT]; omega
            · simp only [Int.toNat_natCast]; first | (have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 0) hg1 (by omega); simp at this; omega) | (have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 1) hg1 (by omega); simp at this; omega)
          · split_ifs at hldr
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, SyncAct.contrib.injEq] at hldr
              rcases hldr with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              · exact ⟨by omega, by omega, by rw [mqaPhases_copyKV qCh hg4 hk]; omega,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg4, k, hk, rfl, rfl, rfl⟩)))))))))))⟩
              · exact ⟨by omega, by omega, by rw [mqaPhases_copyKVS qCh hg4 hk]; omega,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g, hg4, k, hk, rfl, rfl, rfl⟩)))))))))))⟩
              · have hs : k % 3 < 3 := by omega
                refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg4, _, hs, rfl, ?_, ?_⟩))))⟩
                · rw [mqaPhases_kvFull T qCh hg4 hs]
                  have := (stagePhases_spec (N := T) (r := k / 3) hs).mpr (by omega)
                  omega
                · omega
                · simp only [Int.toNat_natCast]; rw [show 3 * (k / 3) + k % 3 = k by omega]
            · cases hldr
        · cases htail
  · -- copy threads
    have handleG : ∀ g < 4, (allThreadsR T qCh)[t.1]'t.2 ∈ tmaGCopies T g →
        0 < amt ∧ 0 ≤ n ∧ n < (mqaPhases T qCh o : ℤ) ∧
        ∃ g' < 4, ∃ s < 3, o = oKVFull g' s ∧ 3 * n.toNat + s < T ∧ rk ≤ iterRank (3 * n.toNat + s) + 52 := by
      intro g hg hgm
      unfold tmaGCopies at hgm
      split_ifs at hgm with hT
      · rcases List.mem_flatMap.mp hgm with ⟨k, hkR, hkm⟩
        have hk : k < T := List.mem_range.mp hkR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
        rcases hkm with heq | heq <;> rw [heq] at hmem <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq,
            SyncAct.contrib.injEq, reduceCtorEq, false_and] at hmem <;>
          rcases hmem with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> (
            have hs : k % 3 < 3 := by omega
            refine ⟨by omega, by omega, ?_, g, hg, _, hs, rfl, by omega, ?_⟩
            · rw [mqaPhases_kvFull T qCh hg hs]
              have := (stagePhases_spec (N := T) (r := k / 3) hs).mpr (by omega); omega
            · simp only [Int.toNat_natCast]; rw [show 3 * (k / 3) + k % 3 = k by omega]; omega)
      · cases hgm
    rcases List.mem_append.mp hcp with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h0 | h1
        · unfold tma0Copies at h0
          split_ifs at h0 with hT
          · rcases List.mem_append.mp h0 with hpre | hlp
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
              have hQpos := qCount_pos_of_pos hT (hq0 hT)
              rcases hpre with heq | heq <;> rw [heq] at hmem <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq,
                  SyncAct.contrib.injEq, reduceCtorEq, false_and] at hmem <;>
                rcases hmem with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> (
                  refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inl ⟨0, by omega, rfl, by dsimp; omega, Or.inl ⟨rfl, by omega⟩⟩))⟩
                  rw [mqaPhases_qFull T qCh (by omega)]; unfold stagePhases; omega)
            · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
              have hk : k < T := List.mem_range.mp hkR
              rcases List.mem_append.mp hkm with hqc | hkvc
              · split_ifs at hqc with hp
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqc
                  simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp
                  have hki : qIterOf qCh T (qCount qCh k) = k := qIterOf_eq_of hk hp.1 rfl
                  rcases hqc with heq | heq <;> rw [heq] at hmem <;>
                    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq,
                      SyncAct.contrib.injEq, reduceCtorEq, false_and] at hmem <;>
                    rcases hmem with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> (
                      have hs : (qCount qCh k + 1) % 3 < 3 := by omega
                      refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inl ⟨_, hs, rfl, by dsimp; omega, Or.inr ⟨by dsimp; omega, ?_⟩⟩))⟩
                      · rw [mqaPhases_qFull T qCh hs]
                        have := (stagePhases_spec (N := qCount qCh T) (r := (qCount qCh k + 1) / 3) hs).mpr (by omega); omega
                      · dsimp; have : 3 * (((qCount qCh k : ℤ) + 1) / 3).toNat + (qCount qCh k + 1) % 3 - 1 = qCount qCh k := by omega
                        rw [this, hki]; omega)
                · cases hqc
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkvc
                rcases hkvc with heq | heq <;> rw [heq] at hmem <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq,
                    SyncAct.contrib.injEq, reduceCtorEq, false_and] at hmem <;>
                  rcases hmem with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;> (
                    have hs : k % 3 < 3 := by omega
                    refine ⟨by omega, by omega, ?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, _, hs, rfl, by omega, ?_⟩))))⟩
                    · rw [mqaPhases_kvFull T qCh (by omega) hs]
                      have := (stagePhases_spec (N := T) (r := k / 3) hs).mpr (by omega); omega
                    · simp only [Int.toNat_natCast]; rw [show 3 * (k / 3) + k % 3 = k by omega]; omega)
          · cases h0
        · obtain ⟨h1', h2', h3', h4'⟩ := handleG 1 (by omega) h1
          exact ⟨h1', h2', h3', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4'))))⟩
      · obtain ⟨h1', h2', h3', h4'⟩ := handleG 2 (by omega) h3
        exact ⟨h1', h2', h3', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4'))))⟩
    · obtain ⟨h1', h2', h3', h4'⟩ := handleG 3 (by omega) h4
      exact ⟨h1', h2', h3', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4'))))⟩

/-- Complete characterization of every `.waitParity o p` and `.waitRound o` in `allThreadsR T qCh`. -/
theorem mem_allThreadsR_wait {T : Nat} {qCh : Nat → Bool} (hq0 : 0 < T → qCh 0 = true)
    {t : Fin (allThreadsR T qCh).size} {a : SyncAct} {o : Nat} {n : ℤ} {rk : Nat}
    (hmem : (a, n, rk) ∈ (allThreadsR T qCh)[t.1]'t.2)
    (hwa : (∃ p, a = .waitParity o p) ∨ a = .waitRound o) :
    n < (mqaPhases T qCh o : ℤ) ∧
    ( (o = oBar0 ∧ n = 0 ∧ rk = 101) ∨
      (∃ w < 20, o = oWarp w ∧ 0 ≤ n ∧ rk = warpRank T qCh w n.toNat + 1) ∨
      (∃ s < 3, o = oQFull s ∧ 0 ≤ n ∧
        let m := 3 * n.toNat + s
        m < qCount qCh T ∧ rk = iterRank (qIterOf qCh T m) + 60) ∨
      (∃ s < 3, o = oQEmpty s ∧
        (n < 0 ∨ (0 ≤ n ∧
          let m := 3 * n.toNat + s
          m + 3 < qCount qCh T ∧ rk = iterRank (qIterOf qCh T (m + 2)) + 10))) ∨
      (∃ g < 4, ∃ s < 3, o = oKVFull g s ∧ 0 ≤ n ∧
        3 * n.toNat + s < T ∧ rk = iterRank (3 * n.toNat + s) + 65) ∨
      (∃ g < 4, ∃ s < 3, o = oKVEmpty g s ∧
        (n < 0 ∨ (0 ≤ n ∧ 3 * n.toNat + s + 3 < T ∧ rk = iterRank (3 * n.toNat + s + 3) + 35))) ∨
      (∃ g < 4, ∃ k < T, o = oWg g k ∧ n = 0 ∧ rk = iterRank k + 75) ∨
      (0 < T ∧ o = oCopyQ0 ∧ n = 0 ∧ rk = 121) ∨
      (0 < T ∧ o = oCopyW0 ∧ n = 0 ∧ rk = 126) ∨
      (∃ k < T, prefQ qCh T k = true ∧ o = oCopyQ k ∧ n = 0 ∧ rk = iterRank k + 21) ∨
      (∃ k < T, prefQ qCh T k = true ∧ o = oCopyW k ∧ n = 0 ∧ rk = iterRank k + 24) ∨
      (∃ g < 4, ∃ k < T, o = oCopyKV g k ∧ n = 0 ∧ rk = iterRank k + 46) ∨
      (∃ g < 4, ∃ k < T, o = oCopyKVS g k ∧ n = 0 ∧ rk = iterRank k + 49) ) := by
  have hwa_nc : ∀ o' amt, a = .contrib o' amt → False := by
    intro o' amt ha; subst ha; rcases hwa with ⟨_, h⟩ | h <;> cases h
  have hwa_wp : ∀ o' p', a = .waitParity o' p' → o = o' := by
    intro o' p' ha; subst ha; rcases hwa with ⟨_, h⟩ | h <;> cases h; rfl
  have hwa_wr : ∀ o', a = .waitRound o' → o = o' := by
    intro o' ha; subst ha; rcases hwa with ⟨_, h⟩ | h <;> cases h; rfl
  have htmem := allThreadsR_mem T qCh t
  rcases List.mem_append.mp htmem with hcta | hcp
  · rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
    have htid : tid < 640 := List.mem_range.mp htidR
    rw [← htidEq] at hmem
    unfold ctaProgR at hmem
    split_ifs at hmem with h512 h544
    · -- mathProg
      let g := tid / 128
      let w := tid / 32
      have hg : g < 4 := by omega
      have hw : w < 16 := by omega
      unfold mathProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ((((h | h) | h) | h) | hloop)
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp [hw]; omega, Or.inr (Or.inl ⟨w, by omega, rfl, by omega, by unfold warpRank; simp [hw]⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp [hw]; omega, Or.inr (Or.inl ⟨w, by omega, rfl, by omega, by unfold warpRank; simp [hw]⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp [hw]; omega, Or.inr (Or.inl ⟨w, by omega, rfl, by omega, by unfold warpRank; simp [hw]⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          exact ⟨by rw [mqaPhases_bar0]; omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · rcases List.mem_flatMap.mp hloop with ⟨k, hkR, hkm⟩
        have hk : k < T := List.mem_range.mp hkR
        unfold mathIter mkWarpSync at hkm
        simp only [List.mem_append] at hkm
        rcases hkm with (hrel | hqw) | (((((htl | hw0) | hw1) | hw2) | hw3))
        · split_ifs at hrel
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrel
            exact absurd hrel.1 (hwa_nc _ _)
          · cases hrel
        · split_ifs at hqw with hqk
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hqw
            rcases hqw with ⟨rfl, rfl, rfl⟩
            have ho := hwa_wp _ _ rfl; subst ho
            have hmLt := qCount_lt_of_qCh hk hqk
            have hs : qCount qCh k % 3 < 3 := by omega
            have hki := qIterOf_eq_of hk hqk rfl
            refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨_, hs, rfl, by omega, by dsimp; omega, ?_⟩))⟩
            · rw [mqaPhases_qFull T qCh hs]
              have := (stagePhases_spec (N := qCount qCh T) (r := qCount qCh k / 3) hs).mpr (by omega); omega
            · dsimp; have : 3 * (((qCount qCh k : ℤ)) / 3).toNat + qCount qCh k % 3 = qCount qCh k := by omega
              rw [this, hki]
          · cases hqw
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htl
          rcases htl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have ho := hwa_wp _ _ rfl; subst ho
            have hs : k % 3 < 3 := by omega
            refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, _, hs, rfl, by omega, by omega, ?_⟩))))⟩
            · rw [mqaPhases_kvFull T qCh hg hs]
              have := (stagePhases_spec (N := T) (r := k / 3) hs).mpr (by omega); omega
            · simp only [Int.toNat_natCast]; rw [show 3 * (k / 3) + k % 3 = k by omega]
          · exact absurd rfl (hwa_nc _ _)
          · have ho := hwa_wp _ _ rfl; subst ho
            exact ⟨by rw [mqaPhases_wg T qCh hg hk]; omega,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, k, hk, rfl, rfl, rfl⟩))))))⟩
          · exact absurd rfl (hwa_nc _ _)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw0
          rcases hw0 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact absurd rfl (hwa_nc _ _)
          · have ho := hwa_wr _ rfl; subst ho
            refine ⟨by rw [mqaPhases_warp]; simp [hw]; omega, Or.inr (Or.inl ⟨w, by omega, rfl, by omega, ?_⟩)⟩
            simp only [Int.toNat_natCast]; first | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hw (by omega); simp only [Nat.add_zero] at this; omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hw (by omega); omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw1
          rcases hw1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact absurd rfl (hwa_nc _ _)
          · have ho := hwa_wr _ rfl; subst ho
            refine ⟨by rw [mqaPhases_warp]; simp [hw]; omega, Or.inr (Or.inl ⟨w, by omega, rfl, by omega, ?_⟩)⟩
            simp only [Int.toNat_natCast]; first | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hw (by omega); simp only [Nat.add_zero] at this; omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hw (by omega); omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw2
          rcases hw2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact absurd rfl (hwa_nc _ _)
          · have ho := hwa_wr _ rfl; subst ho
            refine ⟨by rw [mqaPhases_warp]; simp [hw]; omega, Or.inr (Or.inl ⟨w, by omega, rfl, by omega, ?_⟩)⟩
            simp only [Int.toNat_natCast]; first | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hw (by omega); simp only [Nat.add_zero] at this; omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hw (by omega); omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw3
          rcases hw3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact absurd rfl (hwa_nc _ _)
          · have ho := hwa_wr _ rfl; subst ho
            refine ⟨by rw [mqaPhases_warp]; simp [hw]; omega, Or.inr (Or.inl ⟨w, by omega, rfl, by omega, ?_⟩)⟩
            simp only [Int.toNat_natCast]; first | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hw (by omega); simp only [Nat.add_zero] at this; omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hw (by omega); omega) | (have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hw (by omega); omega)
    · -- tma0Prog
      unfold tma0Prog mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ((((((h | h) | h) | h) | h) | h) | htail)
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp; split_ifs <;> omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, rfl⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp; split_ifs <;> omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, rfl⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp; split_ifs <;> omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, rfl⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp; split_ifs <;> omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, rfl⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp; split_ifs <;> omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, rfl⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          exact ⟨by rw [mqaPhases_bar0]; omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte, List.mem_append] at htail
          rcases htail with (hw5 | hpeel) | hloop
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw5
            rcases hw5 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact absurd rfl (hwa_nc _ _)
            · have ho := hwa_wr _ rfl; subst ho
              refine ⟨by rw [mqaPhases_warp]; simp [hT]; omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, rfl⟩)⟩
          · by_cases hl : (tid == 512) = true
            · simp only [hl, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpeel
              rcases hpeel with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact absurd h (hwa_nc _ _)
            · simp only [hl, ↓reduceIte] at hpeel; cases hpeel
          · rcases List.mem_flatMap.mp hloop with ⟨k, hkR, hkm⟩
            have hk : k < T := List.mem_range.mp hkR
            have hwr := warpRank_tma0_iter (qCh := qCh) hk
            have hpLe : prefQCount qCh T k + (if prefQ qCh T k then 1 else 0) ≤ qCount qCh T - 1 := by
              have h1 : prefQCount qCh T k + (if prefQ qCh T k then 1 else 0) = prefQCount qCh T (k + 1) := rfl
              rw [h1, ← prefQCount_T (qCh := qCh) (T := T)]
              exact prefQCount_mono qCh T hk
            unfold tma0Iter mkWarpSync at hkm
            simp only [List.mem_append] at hkm
            rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
            · by_cases hp : prefQ qCh T k = true
              · simp only [hp, ↓reduceIte, List.mem_append] at hqp
                rcases hqp with (hwq | hws0) | hqldr
                · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hwq
                  rcases hwq with ⟨rfl, rfl, rfl⟩
                  have ho := hwa_wp _ _ rfl; subst ho
                  simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp
                  have hs : (qCount qCh k + 1) % 3 < 3 := by omega
                  refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs, rfl, ?_⟩)))⟩
                  · rw [mqaPhases_qEmpty T qCh hs]; unfold stagePhases; omega
                  · by_cases h3 : qCount qCh k + 1 < 3
                    · left; omega
                    · right
                      have hki := qIterOf_eq_of hk hp.1 rfl
                      have htn : ((((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1).toNat = (qCount qCh k + 1) / 3 - 1 := by omega
                      refine ⟨by omega, ?_, ?_⟩
                      · dsimp; omega
                      · dsimp; have : 3 * ((((qCount qCh k : ℤ) + 1) / 3 - 1)).toNat + (qCount qCh k + 1) % 3 + 2 = qCount qCh k := by omega
                        rw [this, hki]
                · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hws0
                  rcases hws0 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                  · exact absurd rfl (hwa_nc _ _)
                  · have ho := hwa_wr _ rfl; subst ho
                    refine ⟨by rw [mqaPhases_warp]; simp [hT, hp] at hpLe ⊢; omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, ?_⟩)⟩
                    simp only [Int.toNat_natCast]; exact (congrArg (· + 1) (hwr.1 hp)).symm
                · by_cases hl : (tid == 512) = true
                  · simp only [hl, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hqldr
                    rcases hqldr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact absurd h (hwa_nc _ _)
                  · simp only [hl, ↓reduceIte] at hqldr; cases hqldr
              · simp only [hp, ↓reduceIte] at hqp; cases hqp
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hws1
              rcases hws1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact absurd rfl (hwa_nc _ _)
              · have ho := hwa_wr _ rfl; subst ho
                refine ⟨by rw [mqaPhases_warp]; simp [hT]; have := hpLe; split_ifs at this ⊢ <;> omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, ?_⟩)⟩
                simp only [Int.toNat_natCast]; exact (congrArg (· + 1) hwr.2.1).symm
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hwe
              rcases hwe with ⟨rfl, rfl, rfl⟩
              have ho := hwa_wp _ _ rfl; subst ho
              have hs : k % 3 < 3 := by omega
              refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, _, hs, rfl, ?_⟩)))))⟩
              · rw [mqaPhases_kvEmpty T qCh (by omega) hs]; unfold stagePhases; omega
              · by_cases h3 : k < 3
                · left; omega
                · right
                  have htn : (((k / 3 : Nat) : ℤ) - 1).toNat = k / 3 - 1 := by omega
                  refine ⟨by omega, by rw [htn]; omega, ?_⟩
                  rw [htn, show 3 * (k / 3 - 1) + k % 3 + 3 = k by omega]
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hws2
              rcases hws2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact absurd rfl (hwa_nc _ _)
              · have ho := hwa_wr _ rfl; subst ho
                refine ⟨by rw [mqaPhases_warp]; simp [hT]; have := hpLe; split_ifs at this ⊢ <;> omega, Or.inr (Or.inl ⟨16, by omega, rfl, by omega, ?_⟩)⟩
                simp only [Int.toNat_natCast]; exact (congrArg (· + 1) hwr.2.2).symm
            · by_cases hl : (tid == 512) = true
              · simp only [hl, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hldr
                rcases hldr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact absurd h (hwa_nc _ _)
              · simp only [hl, ↓reduceIte] at hldr; cases hldr
        · simp only [hT, ↓reduceIte] at htail; cases htail
    · -- tmaGProg
      let g := (tid - 512) / 32
      have hg1 : 1 ≤ g := by omega
      have hg4 : g < 4 := by omega
      have hw16 : ¬ (16 + g < 16) := by omega
      have hwn16 : (16 + g == 16) = false := by simp; omega
      have hw20 : 16 + g < 20 := by omega
      unfold tmaGProg mkWarpSync mkBar0 at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with (((((h | h) | h) | h) | h) | htail)
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp [hw16, hwn16, hw20]; split_ifs <;> omega,
            Or.inr (Or.inl ⟨16 + g, hw20, rfl, by omega, by unfold warpRank; simp [hw16, hwn16]⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp [hw16, hwn16, hw20]; split_ifs <;> omega,
            Or.inr (Or.inl ⟨16 + g, hw20, rfl, by omega, by unfold warpRank; simp [hw16, hwn16]⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp [hw16, hwn16, hw20]; split_ifs <;> omega,
            Or.inr (Or.inl ⟨16 + g, hw20, rfl, by omega, by unfold warpRank; simp [hw16, hwn16]⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          refine ⟨by rw [mqaPhases_warp]; simp [hw16, hwn16, hw20]; split_ifs <;> omega,
            Or.inr (Or.inl ⟨16 + g, hw20, rfl, by omega, by unfold warpRank; simp [hw16, hwn16]⟩)⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact absurd rfl (hwa_nc _ _)
        · have ho := hwa_wr _ rfl; subst ho
          exact ⟨by rw [mqaPhases_bar0]; omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · split_ifs at htail with hT
        · rcases List.mem_flatMap.mp htail with ⟨k, hkR, hkm⟩
          have hk : k < T := List.mem_range.mp hkR
          unfold tmaGIter mkWarpSync at hkm
          simp only [List.mem_append] at hkm
          rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
          · split_ifs at hqp with hp
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hqp
              rcases hqp with ⟨rfl, rfl, rfl⟩
              have ho := hwa_wp _ _ rfl; subst ho
              simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp
              have hs : (qCount qCh k + 1) % 3 < 3 := by omega
              refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs, rfl, ?_⟩)))⟩
              · rw [mqaPhases_qEmpty T qCh hs]; unfold stagePhases; omega
              · by_cases h3 : qCount qCh k + 1 < 3
                · left; omega
                · right
                  have hki := qIterOf_eq_of hk hp.1 rfl
                  have htn : ((((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1).toNat = (qCount qCh k + 1) / 3 - 1 := by omega
                  refine ⟨by omega, ?_, ?_⟩
                  · dsimp; omega
                  · dsimp; have : 3 * ((((qCount qCh k : ℤ) + 1) / 3 - 1)).toNat + (qCount qCh k + 1) % 3 + 2 = qCount qCh k := by omega
                    rw [this, hki]
            · cases hqp
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hws1
            rcases hws1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact absurd rfl (hwa_nc _ _)
            · have ho := hwa_wr _ rfl; subst ho
              refine ⟨by rw [mqaPhases_warp]; simp [hw16, hwn16, hw20, hT]; omega, Or.inr (Or.inl ⟨16 + g, hw20, rfl, by omega, ?_⟩)⟩
              simp only [Int.toNat_natCast]; first | (have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 0) hg1 (by omega); simp at this; omega) | (have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 1) hg1 (by omega); simp at this; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hwe
            rcases hwe with ⟨rfl, rfl, rfl⟩
            have ho := hwa_wp _ _ rfl; subst ho
            have hs : k % 3 < 3 := by omega
            refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg4, _, hs, rfl, ?_⟩)))))⟩
            · rw [mqaPhases_kvEmpty T qCh hg4 hs]; unfold stagePhases; omega
            · by_cases h3 : k < 3
              · left; omega
              · right
                have htn : (((k / 3 : Nat) : ℤ) - 1).toNat = k / 3 - 1 := by omega
                refine ⟨by omega, by rw [htn]; omega, ?_⟩
                rw [htn, show 3 * (k / 3 - 1) + k % 3 + 3 = k by omega]
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hws2
            rcases hws2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact absurd rfl (hwa_nc _ _)
            · have ho := hwa_wr _ rfl; subst ho
              refine ⟨by rw [mqaPhases_warp]; simp [hw16, hwn16, hw20, hT]; omega, Or.inr (Or.inl ⟨16 + g, hw20, rfl, by omega, ?_⟩)⟩
              simp only [Int.toNat_natCast]; first | (have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 0) hg1 (by omega); simp at this; omega) | (have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 1) hg1 (by omega); simp at this; omega)
          · split_ifs at hldr
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hldr
              rcases hldr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact absurd h (hwa_nc _ _)
            · cases hldr
        · cases htail
  · -- copy threads
    have handleG : ∀ g < 4, (allThreadsR T qCh)[t.1]'t.2 ∈ tmaGCopies T g →
        n < (mqaPhases T qCh o : ℤ) ∧
        ((∃ g' < 4, ∃ k < T, o = oCopyKV g' k ∧ n = 0 ∧ rk = iterRank k + 46) ∨
         (∃ g' < 4, ∃ k < T, o = oCopyKVS g' k ∧ n = 0 ∧ rk = iterRank k + 49)) := by
      intro g hg hgm
      unfold tmaGCopies at hgm
      split_ifs at hgm with hT
      · rcases List.mem_flatMap.mp hgm with ⟨k, hkR, hkm⟩
        have hk : k < T := List.mem_range.mp hkR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
        rcases hkm with heq | heq <;> rw [heq] at hmem <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨h, _, _⟩
          · have ho := hwa_wp _ _ rfl; subst ho
            exact ⟨by rw [mqaPhases_copyKV qCh hg hk]; omega, Or.inl ⟨g, hg, k, hk, rfl, rfl, rfl⟩⟩
          · exact absurd h (hwa_nc _ _)
        · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨h, _, _⟩
          · have ho := hwa_wp _ _ rfl; subst ho
            exact ⟨by rw [mqaPhases_copyKVS qCh hg hk]; omega, Or.inr ⟨g, hg, k, hk, rfl, rfl, rfl⟩⟩
          · exact absurd h (hwa_nc _ _)
      · cases hgm
    rcases List.mem_append.mp hcp with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h0 | h1
        · unfold tma0Copies at h0
          split_ifs at h0 with hT
          · rcases List.mem_append.mp h0 with hpre | hlp
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
              rcases hpre with heq | heq <;> rw [heq] at hmem <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
              · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨h, _, _⟩
                · have ho := hwa_wp _ _ rfl; subst ho
                  exact ⟨by rw [mqaPhases_copyQ0 hT]; omega,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, rfl, rfl, rfl⟩)))))))⟩
                · exact absurd h (hwa_nc _ _)
              · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨h, _, _⟩
                · have ho := hwa_wp _ _ rfl; subst ho
                  exact ⟨by rw [mqaPhases_copyW0 hT]; omega,
                    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, rfl, rfl, rfl⟩))))))))⟩
                · exact absurd h (hwa_nc _ _)
            · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
              have hk : k < T := List.mem_range.mp hkR
              rcases List.mem_append.mp hkm with hqc | hkvc
              · split_ifs at hqc with hp
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqc
                  rcases hqc with heq | heq <;> rw [heq] at hmem <;>
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                  · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨h, _, _⟩
                    · have ho := hwa_wp _ _ rfl; subst ho
                      exact ⟨by rw [mqaPhases_copyQ qCh hk hp]; omega,
                        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hp, rfl, rfl, rfl⟩)))))))))⟩
                    · exact absurd h (hwa_nc _ _)
                  · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨h, _, _⟩
                    · have ho := hwa_wp _ _ rfl; subst ho
                      exact ⟨by rw [mqaPhases_copyW qCh hk hp]; omega,
                        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, hp, rfl, rfl, rfl⟩))))))))))⟩
                    · exact absurd h (hwa_nc _ _)
                · cases hqc
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkvc
                rcases hkvc with heq | heq <;> rw [heq] at hmem <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
                · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨h, _, _⟩
                  · have ho := hwa_wp _ _ rfl; subst ho
                    exact ⟨by rw [mqaPhases_copyKV qCh (by omega) hk]; omega,
                      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, k, hk, rfl, rfl, rfl⟩)))))))))))⟩
                  · exact absurd h (hwa_nc _ _)
                · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨h, _, _⟩
                  · have ho := hwa_wp _ _ rfl; subst ho
                    exact ⟨by rw [mqaPhases_copyKVS qCh (by omega) hk]; omega,
                      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, k, hk, rfl, rfl, rfl⟩)))))))))))⟩
                  · exact absurd h (hwa_nc _ _)
          · cases h0
        · obtain ⟨h1', h2'⟩ := handleG 1 (by omega) h1
          exact ⟨h1', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2'))))))))))⟩
      · obtain ⟨h1', h2'⟩ := handleG 2 (by omega) h3
        exact ⟨h1', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2'))))))))))⟩
    · obtain ⟨h1', h2'⟩ := handleG 3 (by omega) h4
      exact ⟨h1', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2'))))))))))⟩

/-! ## 7. `Enough` and `NoCircularWait` -/

theorem mqa_enough {T : Nat} {qCh : Nat → Bool} (hq0 : 0 < T → qCh 0 = true) :
    (mqaModel T qCh).Enough (mqaPlan T qCh) := by
  intro o ⟨t, i⟩ hw
  rcases SyncModel.waitObj?_eq.mp hw with ⟨p, ha⟩ | ha
  · simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map] at ha
    cases hg : ((allThreadsR T qCh)[t.1]'t.2)[i]? with
    | none => simp [hg] at ha
    | some x =>
      simp only [hg, Option.map_some, Option.some.injEq] at ha
      rcases x with ⟨act, n, rk⟩; dsimp only at ha; subst ha
      have hnum : (mqaPlan T qCh).num (t, i) = n := by simp [mqaPlan, hg]
      rw [hnum]
      exact (mem_allThreadsR_wait hq0 (List.mem_of_getElem? hg) (Or.inl ⟨p, rfl⟩)).1
  · simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map] at ha
    cases hg : ((allThreadsR T qCh)[t.1]'t.2)[i]? with
    | none => simp [hg] at ha
    | some x =>
      simp only [hg, Option.map_some, Option.some.injEq] at ha
      rcases x with ⟨act, n, rk⟩; dsimp only at ha; subst ha
      have hnum : (mqaPlan T qCh).num (t, i) = n := by simp [mqaPlan, hg]
      rw [hnum]
      exact (mem_allThreadsR_wait hq0 (List.mem_of_getElem? hg) (Or.inr rfl)).1

theorem mqa_noCircularWait {T : Nat} {qCh : Nat → Bool} (hq0 : 0 < T → qCh 0 = true) :
    (mqaModel T qCh).NoCircularWait (mqaPlan T qCh) := by
  refine ⟨mqaRank T qCh, ?_⟩
  intro a b hedge
  cases hedge with
  | @prog t i hlt =>
    simp only [mqaModel, List.length_map] at hlt
    have hi : i < ((allThreadsR T qCh)[t.1]'t.2).length := by omega
    unfold mqaRank
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt]
    simpa using allThreadsR_strictRanks T qCh t i (i + 1) (by omega) hlt
  | @phase a b o hc hw hnum =>
    rcases a with ⟨ta, ia⟩
    rcases b with ⟨tb, ib⟩
    obtain ⟨amt, hca⟩ := SyncModel.contribObj?_eq.mp hc
    simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map] at hca
    cases hga : ((allThreadsR T qCh)[ta.1]'ta.2)[ia]? with
    | none => simp [hga] at hca
    | some xa =>
      simp only [hga, Option.map_some, Option.some.injEq] at hca
      rcases xa with ⟨acta, na, rka⟩; dsimp only at hca; subst hca
      have hwa' : ∃ actb nb rkb, ((allThreadsR T qCh)[tb.1]'tb.2)[ib]? = some (actb, nb, rkb) ∧
          ((∃ p, actb = .waitParity o p) ∨ actb = .waitRound o) ∧
          (mqaPlan T qCh).num (tb, ib) = nb ∧ mqaRank T qCh (tb, ib) = rkb := by
        rcases SyncModel.waitObj?_eq.mp hw with ⟨p, hwb⟩ | hwb <;>
        · simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map] at hwb
          cases hgb : ((allThreadsR T qCh)[tb.1]'tb.2)[ib]? with
          | none => simp [hgb] at hwb
          | some xb =>
            simp only [hgb, Option.map_some, Option.some.injEq] at hwb
            rcases xb with ⟨actb, nb, rkb⟩; dsimp only at hwb; subst hwb
            exact ⟨_, nb, rkb, rfl, by first | exact Or.inl ⟨p, rfl⟩ | exact Or.inr rfl,
              by simp [mqaPlan, hgb], by simp [mqaRank, hgb]⟩
      obtain ⟨actb, nb, rkb, hgb, hwaB, hnumb, hrkb⟩ := hwa'
      have hnuma : (mqaPlan T qCh).num (ta, ia) = na := by simp [mqaPlan, hga]
      have hrka : mqaRank T qCh (ta, ia) = rka := by simp [mqaRank, hga]
      rw [hnuma, hnumb] at hnum; subst hnum
      rw [hrka, hrkb]
      obtain ⟨_, hna0, _, hcCls⟩ := mem_allThreadsR_contrib hq0 (List.mem_of_getElem? hga)
      obtain ⟨_, hwCls⟩ := mem_allThreadsR_wait hq0 (List.mem_of_getElem? hgb) hwaB
      -- Compare ranks by `o % 5` and object identity!
      have not_mod5 : ∀ {x y : Nat}, x % 5 ≠ y % 5 → x ≠ y := fun h heq => h (congrArg (· % 5) heq)
      rcases hcCls with ⟨rfl, rfl, rfl⟩ | ⟨w, hwLt, rfl, rfl⟩ | ⟨s, hs, rfl, hmLt, hmrk⟩ |
        ⟨s, hs, rfl, hmLt, rfl⟩ | ⟨g, hg, s, hs, rfl, hkLt, hrkaLe⟩ | ⟨g, hg, s, hs, rfl, hkLt, rfl⟩ |
        ⟨g, hg, k, hk, rfl, rfl, rfl⟩ | ⟨hT, rfl, rfl, rfl⟩ | ⟨hT, rfl, rfl, rfl⟩ |
        ⟨k, hk, hp, rfl, rfl, rfl⟩ | ⟨k, hk, hp, rfl, rfl, rfl⟩ | ⟨g, hg, k, hk, rfl, rfl, rfl⟩ |
        ⟨g, hg, k, hk, rfl, rfl, rfl⟩
      · -- oBar0
        rcases hwCls with ⟨_, _, rfl⟩ | ⟨w', _, he, _, _⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', _, k', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩
        · omega
        all_goals exfalso; apply not_mod5 _ he; simp [oBar0_mod5, oWarp_mod5, oQFull_mod5, oQEmpty_mod5,
          oKVFull_mod5, oKVEmpty_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5, oCopyQ_mod5, oCopyW_mod5,
          oCopyKV_mod5, oCopyKVS_mod5]
      · -- oWarp w
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, rfl⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', _, k', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oWarp_mod5, oBar0_mod5]
        · have := oWarp_inj he; subst this; omega
        all_goals exfalso; apply not_mod5 _ he; simp [oBar0_mod5, oWarp_mod5, oQFull_mod5, oQEmpty_mod5,
          oKVFull_mod5, oKVEmpty_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5, oCopyQ_mod5, oCopyW_mod5,
          oCopyKV_mod5, oCopyKVS_mod5]
      · -- oQFull s
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', hs', he, _, hmLt', rfl⟩ | ⟨s', hs', he, _⟩ |
          ⟨g', hg', s', hs', he, _, _, _⟩ | ⟨g', hg', s', hs', he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', _, k', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oQFull_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oQFull_mod5, oWarp_mod5]
        · have := oQFull_inj he; subst this
          rcases hmrk with ⟨hm0, hle⟩ | ⟨hmPos, hle⟩
          · unfold iterRank; omega
          · have hltI : qIterOf qCh T (3 * na.toNat + s - 1) < qIterOf qCh T (3 * na.toNat + s) :=
              qIterOf_strictMono (by omega) hmLt'
            unfold iterRank at hle ⊢; omega
        · exfalso; unfold oQFull oQEmpty mbarObjId at he; omega
        · exfalso; unfold oQFull oKVFull mbarObjId at he; omega
        · exfalso; unfold oQFull oKVEmpty mbarObjId at he; omega
        all_goals exfalso; apply not_mod5 _ he; simp [oQFull_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5,
          oCopyQ_mod5, oCopyW_mod5, oCopyKV_mod5, oCopyKVS_mod5]
      · -- oQEmpty s
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', hs', he, _, _, _⟩ | ⟨s', hs', he, hneg | ⟨_, hm3, rfl⟩⟩ |
          ⟨g', hg', s', hs', he, _, _, _⟩ | ⟨g', hg', s', hs', he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', _, k', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oQEmpty_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oQEmpty_mod5, oWarp_mod5]
        · exfalso; unfold oQEmpty oQFull mbarObjId at he; omega
        · omega
        · have := oQEmpty_inj he; subst this
          have hltI : qIterOf qCh T (3 * na.toNat + s + 1) < qIterOf qCh T (3 * na.toNat + s + 2) :=
            qIterOf_strictMono (by omega) (by omega)
          unfold iterRank; omega
        · exfalso; unfold oQEmpty oKVFull mbarObjId at he; omega
        · exfalso; unfold oQEmpty oKVEmpty mbarObjId at he; omega
        all_goals exfalso; apply not_mod5 _ he; simp [oQEmpty_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5,
          oCopyQ_mod5, oCopyW_mod5, oCopyKV_mod5, oCopyKVS_mod5]
      · -- oKVFull g s
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', hs', he, _, _, _⟩ | ⟨s', hs', he, _⟩ |
          ⟨g', hg', s', hs', he, _, _, rfl⟩ | ⟨g', hg', s', hs', he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', _, k', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oKVFull_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oKVFull_mod5, oWarp_mod5]
        · exfalso; unfold oKVFull oQFull mbarObjId at he; omega
        · exfalso; unfold oKVFull oQEmpty mbarObjId at he; omega
        · obtain ⟨rfl, rfl⟩ := oKVFull_inj hs hs' he; omega
        · exfalso; unfold oKVFull oKVEmpty mbarObjId at he; omega
        all_goals exfalso; apply not_mod5 _ he; simp [oKVFull_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5,
          oCopyQ_mod5, oCopyW_mod5, oCopyKV_mod5, oCopyKVS_mod5]
      · -- oKVEmpty g s
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', hs', he, _, _, _⟩ | ⟨s', hs', he, _⟩ |
          ⟨g', hg', s', hs', he, _, _, _⟩ | ⟨g', hg', s', hs', he, hneg | ⟨_, _, rfl⟩⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', _, k', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oKVEmpty_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oKVEmpty_mod5, oWarp_mod5]
        · exfalso; unfold oKVEmpty oQFull mbarObjId at he; omega
        · exfalso; unfold oKVEmpty oQEmpty mbarObjId at he; omega
        · exfalso; unfold oKVEmpty oKVFull mbarObjId at he; omega
        · omega
        · obtain ⟨rfl, rfl⟩ := oKVEmpty_inj hs hs' he; unfold iterRank; omega
        all_goals exfalso; apply not_mod5 _ he; simp [oKVEmpty_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5,
          oCopyQ_mod5, oCopyW_mod5, oCopyKV_mod5, oCopyKVS_mod5]
      · -- oWg g k
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, rfl⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', _, k', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oWg_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oWg_mod5, oWarp_mod5]
        · exfalso; apply not_mod5 _ he; simp [oWg_mod5, oQFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oWg_mod5, oQEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oWg_mod5, oKVFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oWg_mod5, oKVEmpty_mod5]
        · obtain ⟨rfl, rfl⟩ := oWg_inj he; omega
        all_goals exfalso; apply not_mod5 _ he; simp [oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5,
          oCopyQ_mod5, oCopyW_mod5, oCopyKV_mod5, oCopyKVS_mod5]
      · -- oCopyQ0
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, _, _, rfl⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', hg', k', _, he, _, _⟩ | ⟨g', hg', k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oCopyQ0_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ0_mod5, oWarp_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ0_mod5, oQFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ0_mod5, oQEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ0_mod5, oKVFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ0_mod5, oKVEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ0_mod5, oWg_mod5]
        · omega
        all_goals exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
      · -- oCopyW0
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, _, _, rfl⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', hg', k', _, he, _, _⟩ | ⟨g', hg', k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oCopyW0_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW0_mod5, oWarp_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW0_mod5, oQFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW0_mod5, oQEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW0_mod5, oKVFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW0_mod5, oKVEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW0_mod5, oWg_mod5]
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · omega
        all_goals exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
      · -- oCopyQ k
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, rfl⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', hg', k', _, he, _, _⟩ | ⟨g', hg', k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oCopyQ_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ_mod5, oWarp_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ_mod5, oQFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ_mod5, oQEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ_mod5, oKVFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ_mod5, oKVEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyQ_mod5, oWg_mod5]
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · have := oCopyQ_inj he; subst this; omega
        all_goals exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
      · -- oCopyW k
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, rfl⟩ |
          ⟨g', hg', k', _, he, _, _⟩ | ⟨g', hg', k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oCopyW_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW_mod5, oWarp_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW_mod5, oQFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW_mod5, oQEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW_mod5, oKVFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW_mod5, oKVEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyW_mod5, oWg_mod5]
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · have := oCopyW_inj he; subst this; omega
        all_goals exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
      · -- oCopyKV g k
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', hg', k', _, he, _, rfl⟩ | ⟨g', hg', k', _, he, _, _⟩
        · exfalso; apply not_mod5 _ he; simp [oCopyKV_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKV_mod5, oWarp_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKV_mod5, oQFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKV_mod5, oQEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKV_mod5, oKVFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKV_mod5, oKVEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKV_mod5, oWg_mod5]
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · obtain ⟨rfl, rfl⟩ := oCopyKV_inj hg hg' he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
      · -- oCopyKVS g k
        rcases hwCls with ⟨he, _, _⟩ | ⟨w', _, he, _, _⟩ | ⟨s', _, he, _, _, _⟩ | ⟨s', _, he, _⟩ |
          ⟨g', _, s', _, he, _, _, _⟩ | ⟨g', _, s', _, he, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
          ⟨g', hg', k', _, he, _, _⟩ | ⟨g', hg', k', _, he, _, rfl⟩
        · exfalso; apply not_mod5 _ he; simp [oCopyKVS_mod5, oBar0_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKVS_mod5, oWarp_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKVS_mod5, oQFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKVS_mod5, oQEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKVS_mod5, oKVFull_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKVS_mod5, oKVEmpty_mod5]
        · exfalso; apply not_mod5 _ he; simp [oCopyKVS_mod5, oWg_mod5]
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · exfalso; dsimp only [oCopyQ0, oCopyW0, oCopyQ, oCopyW, oCopyKV, oCopyKVS, copyObjId] at he; omega
        · obtain ⟨rfl, rfl⟩ := oCopyKVS_inj hg hg' he; omega

/-! ## 8. Exact Contribution Sums (`mqa_exact`) -/

private theorem ne_of_mod5 {a b : Nat} (h : a % 5 ≠ b % 5) : a ≠ b :=
  fun he => h (congrArg (· % 5) he)

/-- Amount contributed by one ranked action `r` to object `o` at phase `J`. -/
def actContribAmt (r : RAct) (o : Nat) (J : ℤ) : Nat :=
  match r.1 with
  | .contrib o' a => if o' = o ∧ r.2.1 = J then a else 0
  | _ => 0

/-- Total amount contributed by a list of ranked actions to object `o` at phase `J`. -/
def listContribSum (xs : List RAct) (o : Nat) (J : ℤ) : Nat :=
  (xs.map fun r => actContribAmt r o J).sum

@[simp] theorem listContribSum_nil (o : Nat) (J : ℤ) : listContribSum [] o J = 0 := rfl

@[simp] theorem listContribSum_cons (r : RAct) (xs : List RAct) (o : Nat) (J : ℤ) :
    listContribSum (r :: xs) o J = actContribAmt r o J + listContribSum xs o J := rfl

@[simp] theorem listContribSum_append (xs ys : List RAct) (o : Nat) (J : ℤ) :
    listContribSum (xs ++ ys) o J = listContribSum xs o J + listContribSum ys o J := by
  simp [listContribSum, List.map_append, List.sum_append]

theorem listContribSum_flatMap {α : Type} (l : List α) (f : α → List RAct) (o : Nat) (J : ℤ) :
    listContribSum (l.flatMap f) o J = (l.map fun x => listContribSum (f x) o J).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, listContribSum_append, ih]

theorem listContribSum_eq_zero_of {xs : List RAct} {o : Nat} {J : ℤ}
    (h : ∀ r ∈ xs, actContribAmt r o J = 0) : listContribSum xs o J = 0 := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [listContribSum_cons]
    rw [h r (by simp), ih (fun r' hr' => h r' (by simp [hr']))]

theorem listSum_map_eq_zero {α : Type} {l : List α} {f : α → Nat}
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_map_congr {α : Type} {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_range_add (a b : Nat) (f : Nat → Nat) :
    ((List.range (a + b)).map f).sum =
    ((List.range a).map f).sum + ((List.range b).map fun i => f (a + i)).sum := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp [Nat.add_assoc]

theorem listSum_range_const (n c : Nat) :
    ((List.range n).map fun _ => c).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Nat.succ_mul]

theorem listSum_range_ite_eq (n k c : Nat) :
    ((List.range n).map fun i => if i = k then c else 0).sum =
    if k < n then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    split_ifs <;> omega

theorem finset_sum_range_eq_listSum {α : Type} (xs : List α) (f : α → Nat) :
    ∑ i ∈ Finset.range xs.length, (match xs[i]? with | some x => f x | none => 0) =
    (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.map_cons, List.sum_cons]
    rw [ih, Nat.add_comm]

theorem fin_sum_eq_arraySum {α : Type} (arr : Array α) (f : α → Nat) :
    ∑ t : Fin arr.size, f (arr[t.1]'t.2) = (arr.toList.map f).sum := by
  have hlen : arr.size = arr.toList.length := by simp
  rw [← finset_sum_range_eq_listSum arr.toList f, ← hlen]
  have h1 := Fin.sum_univ_eq_sum_range (fun i => match arr.toList[i]? with | some x => f x | none => 0) arr.size
  rw [← h1]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : t.1 < arr.toList.length := by simpa using t.2
  rw [List.getElem?_eq_getElem ht]
  rfl

theorem mqa_sum_eq_listContribSum (T : Nat) (qCh : Nat → Bool) (o : Nat) (J : ℤ) :
    ∑ e ∈ (mqaModel T qCh).events.filter
      (fun e => (mqaModel T qCh).contribObj? e = some o ∧ (mqaPlan T qCh).num e = J),
      (mqaModel T qCh).amount e =
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs o J).sum := by
  set M := mqaModel T qCh
  set P := mqaPlan T qCh
  rw [Finset.sum_filter]
  unfold SyncModel.events
  rw [Finset.sum_biUnion]
  · rw [← fin_sum_eq_arraySum (allThreadsR T qCh) (fun xs => listContribSum xs o J)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
    have hlen : (M.prog t).length = ((allThreadsR T qCh)[t.1]'t.2).length := by
      simp [M, mqaModel]
    rw [hlen, listContribSum, ← finset_sum_range_eq_listSum ((allThreadsR T qCh)[t.1]'t.2) (fun r => actContribAmt r o J)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < ((allThreadsR T qCh)[t.1]'t.2).length := Finset.mem_range.mp hi
    rw [List.getElem?_eq_getElem hi']
    set r := ((allThreadsR T qCh)[t.1]'t.2)[i]'hi'
    have hact : M.actAt (t, i) = some r.1 := by
      simp only [SyncModel.actAt, SyncModel.act, M, mqaModel, List.getElem?_map,
        List.getElem?_eq_getElem hi', Option.map_some]
      rfl
    have hnum : P.num (t, i) = r.2.1 := by
      simp only [P, mqaPlan, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
      rfl
    rcases r with ⟨a, n, rk⟩
    cases a with
    | contrib o' amt =>
      simp only [SyncModel.contribObj?, SyncModel.amount, hact, hnum, actContribAmt, Option.some.injEq]
    | waitParity o' p =>
      simp only [SyncModel.contribObj?, hact, actContribAmt, reduceCtorEq, false_and, ↓reduceIte]
    | waitRound o' =>
      simp only [SyncModel.contribObj?, hact, actContribAmt, reduceCtorEq, false_and, ↓reduceIte]
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
    exact hne (Prod.mk.inj h2').1.symm

theorem allThreadsR_listSum_split (T : Nat) (qCh : Nat → Bool) (o : Nat) (J : ℤ) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs o J).sum =
    ((List.range 640).map fun tid => listContribSum (ctaProgR T qCh tid) o J).sum +
    ((tma0Copies T qCh).map fun xs => listContribSum xs o J).sum +
    ((tmaGCopies T 1).map fun xs => listContribSum xs o J).sum +
    ((tmaGCopies T 2).map fun xs => listContribSum xs o J).sum +
    ((tmaGCopies T 3).map fun xs => listContribSum xs o J).sum := by
  simp only [allThreadsR, List.map_append, List.sum_append, List.map_map, Function.comp_def, Nat.add_assoc]

theorem listContribSum_mkWarpSync (w r rk o : Nat) (J : ℤ) :
    listContribSum (mkWarpSync w r rk) o J =
    if oWarp w = o ∧ (r : ℤ) = J then 1 else 0 := by
  simp [mkWarpSync, listContribSum, actContribAmt]

theorem listContribSum_mkBar0 (o : Nat) (J : ℤ) :
    listContribSum mkBar0 o J = if oBar0 = o ∧ (0 : ℤ) = J then 1 else 0 := by
  simp [mkBar0, listContribSum, actContribAmt]

theorem sum_range_prefQ_eq (qCh : Nat → Bool) (T m c : Nat) (hm : 1 ≤ m) (hmQ : m < qCount qCh T) :
    ∀ n, n ≤ T →
      ((List.range n).map fun k =>
        if prefQ qCh T k = true ∧ qCount qCh k + 1 = m then c else 0).sum =
      if m ≤ qCount qCh n then c else 0 := by
  intro n
  induction n with
  | zero => intro _; simp [qCount]; omega
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, qCount, prefQ]
    by_cases hq : qCh n = true
    · simp only [hq, Bool.true_and, ↓reduceIte, decide_eq_true_eq]
      split_ifs <;> omega
    · have hqf : qCh n = false := Bool.eq_false_iff.mpr hq
      simp only [hqf, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]

theorem sum_range_qRel_eq (qCh : Nat → Bool) (m c : Nat) :
    ∀ n, ((List.range n).map fun k =>
      if qCh k = true ∧ 0 < qCount qCh k ∧ qCount qCh k - 1 = m then c else 0).sum =
      if m + 1 < qCount qCh n then c else 0 := by
  intro n
  induction n with
  | zero => simp [qCount]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, qCount]
    by_cases hq : qCh n = true
    · simp only [hq, true_and, ↓reduceIte]
      split_ifs <;> omega
    · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, false_and, ↓reduceIte, Nat.add_zero]

theorem sum_range_mathWarp (T J : Nat) :
    ((List.range T).map fun k =>
      (if 3 + 4 * k = J then 1 else 0) +
      (if 3 + 4 * k + 1 = J then 1 else 0) +
      (if 3 + 4 * k + 2 = J then 1 else 0) +
      (if 3 + 4 * k + 3 = J then 1 else 0)).sum =
    if 3 ≤ J ∧ J < 3 + 4 * T then 1 else 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    split_ifs <;> omega

theorem sum_range_tma0Warp (qCh : Nat → Bool) (T J : Nat) :
    ∀ n, ((List.range n).map fun k =>
      (if prefQ qCh T k = true then if 6 + 2 * k + prefQCount qCh T k = J then 1 else 0 else 0) +
      (if 6 + 2 * k + prefQCount qCh T k + (if prefQ qCh T k = true then 1 else 0) = J then 1 else 0) +
      (if 6 + 2 * k + prefQCount qCh T k + (if prefQ qCh T k = true then 1 else 0) + 1 = J then 1 else 0)).sum =
    if 6 ≤ J ∧ J < 6 + 2 * n + prefQCount qCh T n then 1 else 0 := by
  intro n
  induction n with
  | zero => simp [prefQCount]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, prefQCount]
    by_cases hp : prefQ qCh T n = true
    · simp only [hp, ↓reduceIte]; split_ifs <;> omega
    · simp only [hp, ↓reduceIte, Nat.zero_add, Nat.add_zero]; split_ifs <;> omega

theorem sum_range_tmaGWarp (T J : Nat) :
    ((List.range T).map fun k =>
      (if 4 + 2 * k = J then 1 else 0) +
      (if 4 + 2 * k + 1 = J then 1 else 0)).sum =
    if 4 ≤ J ∧ J < 4 + 2 * T then 1 else 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    split_ifs <;> omega

/-- Every object with `0 < mqaPhases T qCh o` belongs to one of the 13 object families. -/
theorem mqaPhases_pos_cases (T : Nat) (qCh : Nat → Bool) {o : Nat}
    (hpos : 0 < mqaPhases T qCh o) :
    o = oBar0 ∨
    (∃ w < 20, o = oWarp w) ∨
    (∃ s < 3, o = oQFull s) ∨
    (∃ s < 3, o = oQEmpty s) ∨
    (∃ g < 4, ∃ s < 3, o = oKVFull g s) ∨
    (∃ g < 4, ∃ s < 3, o = oKVEmpty g s) ∨
    (∃ g < 4, ∃ k < T, o = oWg g k) ∨
    (0 < T ∧ o = oCopyQ0) ∨
    (0 < T ∧ o = oCopyW0) ∨
    (∃ k < T, prefQ qCh T k = true ∧ o = oCopyQ k) ∨
    (∃ k < T, prefQ qCh T k = true ∧ o = oCopyW k) ∨
    (∃ g < 4, ∃ k < T, o = oCopyKV g k) ∨
    (∃ g < 4, ∃ k < T, o = oCopyKVS g k) := by
  unfold mqaPhases at hpos
  by_cases hb : (o == oBar0) = true
  · exact Or.inl (beq_iff_eq.mp hb)
  simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases h4 : (o % 5 == 4) = true
  · simp only [h4, ↓reduceIte] at hpos
    by_cases hw : (o == oWarp (o / 5 / 2 ^ 24)) = true
    · simp only [hw, ↓reduceIte] at hpos
      by_cases hlt16 : o / 5 / 2 ^ 24 < 16
      · exact Or.inr (Or.inl ⟨_, by omega, beq_iff_eq.mp hw⟩)
      · by_cases heq16 : (o / 5 / 2 ^ 24 == 16) = true
        · have : o / 5 / 2 ^ 24 = 16 := beq_iff_eq.mp heq16
          exact Or.inr (Or.inl ⟨_, by omega, beq_iff_eq.mp hw⟩)
        · by_cases hlt20 : o / 5 / 2 ^ 24 < 20
          · exact Or.inr (Or.inl ⟨_, hlt20, beq_iff_eq.mp hw⟩)
          · simp only [hlt16, heq16, hlt20, Bool.false_eq_true, ↓reduceIte] at hpos; omega
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hpos; omega
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases hqf0 : (o == oQFull 0) = true
  · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, beq_iff_eq.mp hqf0⟩))
  simp only [hqf0, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases hqf1 : (o == oQFull 1) = true
  · exact Or.inr (Or.inr (Or.inl ⟨1, by omega, beq_iff_eq.mp hqf1⟩))
  simp only [hqf1, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases hqf2 : (o == oQFull 2) = true
  · exact Or.inr (Or.inr (Or.inl ⟨2, by omega, beq_iff_eq.mp hqf2⟩))
  simp only [hqf2, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases hqe0 : (o == oQEmpty 0) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, beq_iff_eq.mp hqe0⟩)))
  simp only [hqe0, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases hqe1 : (o == oQEmpty 1) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by omega, beq_iff_eq.mp hqe1⟩)))
  simp only [hqe1, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases hqe2 : (o == oQEmpty 2) = true
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, by omega, beq_iff_eq.mp hqe2⟩)))
  simp only [hqe2, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases h0 : (o % 5 == 0) = true
  · simp only [h0, ↓reduceIte] at hpos
    cases hfind : (List.range 4).find? (fun g =>
        o == oKVFull g 0 || o == oKVFull g 1 || o == oKVFull g 2 ||
        o == oKVEmpty g 0 || o == oKVEmpty g 1 || o == oKVEmpty g 2) with
    | none => rw [hfind] at hpos; simp at hpos
    | some g =>
      have hg : g < 4 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hp := List.find?_some hfind
      simp only [Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, 0, by omega, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, 1, by omega, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, 2, by omega, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, 0, by omega, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, 1, by omega, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, hg, 2, by omega, rfl⟩)))))
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases h3 : (o % 5 == 3) = true
  · simp only [h3, ↓reduceIte] at hpos
    by_cases hany : ((List.range 4).any (fun g => (List.range T).any (fun k => o == oWg g k))) = true
    · obtain ⟨g, hgR, hkA⟩ := List.any_eq_true.mp hany
      obtain ⟨k, hkR, heq⟩ := List.any_eq_true.mp hkA
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨g, List.mem_range.mp hgR, k, List.mem_range.mp hkR, beq_iff_eq.mp heq⟩))))))
    · simp only [Bool.eq_false_iff.mpr hany, Bool.false_eq_true, ↓reduceIte] at hpos; omega
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hpos
  by_cases h2 : (o % 5 == 2) = true
  · simp only [h2, ↓reduceIte] at hpos
    split_ifs at hpos with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨hT, ((rfl | rfl) | hqA) | hkvA⟩ := hc
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, rfl⟩))))))))
      · obtain ⟨k, hkR, hpA⟩ := List.any_eq_true.mp hqA
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hpA
        rcases hpA with ⟨hp, rfl | rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨k, List.mem_range.mp hkR, hp, rfl⟩)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨k, List.mem_range.mp hkR, hp, rfl⟩))))))))))
      · obtain ⟨g, hgR, hkA⟩ := List.any_eq_true.mp hkvA
        obtain ⟨k, hkR, heq⟩ := List.any_eq_true.mp hkA
        simp only [Bool.or_eq_true, beq_iff_eq] at heq
        rcases heq with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨g, List.mem_range.mp hgR, k, List.mem_range.mp hkR, rfl⟩)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨g, List.mem_range.mp hgR, k, List.mem_range.mp hkR, rfl⟩)))))))))))
    · omega
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hpos
  omega

/-- Generic zero-contribution helper for copy thread lists when `o % 5 ≠ 0`. -/
theorem tma0Copies_sum_zero_of_mod5 {T : Nat} {qCh : Nat → Bool} {o : Nat} (h : o % 5 ≠ 0) (J : ℤ) :
    ((tma0Copies T qCh).map fun xs => listContribSum xs o J).sum = 0 := by
  refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
  unfold tma0Copies at hxs
  split_ifs at hxs with hT
  · rcases List.mem_append.mp hxs with hpre | hlp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;> simp [actContribAmt]
      · intro heq _; exfalso; subst heq; exact h (oQFull_mod5 0)
      · intro heq _; exfalso; subst heq; exact h (oQFull_mod5 0)
    · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
      rcases List.mem_append.mp hkm with hqc | hkvc
      · split_ifs at hqc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqc
          rcases hqc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
            rcases hr with rfl | rfl <;> simp [actContribAmt]
          · intro heq _; exfalso; subst heq; exact h (oQFull_mod5 _)
          · intro heq _; exfalso; subst heq; exact h (oQFull_mod5 _)
        · cases hqc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkvc
        rcases hkvc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
          rcases hr with rfl | rfl <;> simp [actContribAmt]
        · intro heq _; exfalso; subst heq; exact h (oKVFull_mod5 0 _)
        · intro heq _; exfalso; subst heq; exact h (oKVFull_mod5 0 _)
  · cases hxs

theorem tmaGCopies_sum_zero_of_mod5 {T g : Nat} {o : Nat} (h : o % 5 ≠ 0) (J : ℤ) :
    ((tmaGCopies T g).map fun xs => listContribSum xs o J).sum = 0 := by
  refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
  unfold tmaGCopies at hxs
  split_ifs at hxs with hT
  · rcases List.mem_flatMap.mp hxs with ⟨k, _, hkm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl <;> simp [actContribAmt]
    · intro heq _; exfalso; subst heq; exact h (oKVFull_mod5 g _)
    · intro heq _; exfalso; subst heq; exact h (oKVFull_mod5 g _)
  · cases hxs

theorem mathProg_sum_eq_zero_of {T g w : Nat} {qCh : Nat → Bool} {o : Nat} {J : ℤ}
    (hb : oBar0 ≠ o) (hw : oWarp w ≠ o) (hqe : ∀ s < 3, oQEmpty s ≠ o)
    (hwg : ∀ k < T, oWg g k ≠ o) (hkve : ∀ s < 3, oKVEmpty g s ≠ o) :
    listContribSum (mathProg T qCh g w) o J = 0 := by
  refine listContribSum_eq_zero_of fun r hr => ?_
  unfold mathProg mkBar0 mkWarpSync at hr
  simp only [List.mem_append] at hr
  rcases hr with ((((h0 | h1) | h2) | hb0) | hlp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0; rcases h0 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0; rcases hb0 with rfl | rfl <;> simp [actContribAmt, hb]
  · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
    have hk : k < T := List.mem_range.mp hkR
    unfold mathIter mkWarpSync at hkm
    simp only [List.mem_append] at hkm
    rcases hkm with (hrel | hqw) | (((((htl | hw0) | hw1) | hw2) | hw3))
    · split_ifs at hrel
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrel
        rcases hrel with rfl; simp [actContribAmt, hqe ((qCount qCh k - 1) % 3) (by omega)]
      · cases hrel
    · split_ifs at hqw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqw
        rcases hqw with rfl; simp [actContribAmt]
      · cases hqw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htl
      rcases htl with rfl | rfl | rfl | rfl <;>
        simp [actContribAmt, hwg k hk, hkve (k % 3) (by omega)]
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false] at *
      rcases ‹_ ∨ _› with rfl | rfl <;> simp [actContribAmt, hw]

theorem tma0Prog_sum_eq_zero_of {T : Nat} {qCh : Nat → Bool} {isL : Bool} {o : Nat} {J : ℤ}
    (hb : oBar0 ≠ o) (hw : oWarp 16 ≠ o)
    (hcq0 : oCopyQ0 ≠ o) (hcw0 : oCopyW0 ≠ o)
    (hqf : ∀ s < 3, oQFull s ≠ o)
    (hcq : ∀ k < T, oCopyQ k ≠ o) (hcw : ∀ k < T, oCopyW k ≠ o)
    (hckv : ∀ k < T, oCopyKV 0 k ≠ o) (hckvs : ∀ k < T, oCopyKVS 0 k ≠ o)
    (hkvf : ∀ s < 3, oKVFull 0 s ≠ o) :
    listContribSum (tma0Prog T qCh isL) o J = 0 := by
  refine listContribSum_eq_zero_of fun r hr => ?_
  unfold tma0Prog mkBar0 mkWarpSync at hr
  simp only [List.mem_append] at hr
  rcases hr with ((((((h0 | h1) | h2) | h3) | h4) | hb0) | htail)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0; rcases h0 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4; rcases h4 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0; rcases hb0 with rfl | rfl <;> simp [actContribAmt, hb]
  · by_cases hT : 0 < T
    · simp only [hT, ↓reduceIte] at htail
      rcases List.mem_append.mp htail with hpeel | hlp
      · rcases List.mem_append.mp hpeel with h5 | hld0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5; rcases h5 with rfl | rfl <;> simp [actContribAmt, hw]
        · by_cases hL : isL = true
          · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hld0
            rcases hld0 with rfl | rfl | rfl <;> simp [actContribAmt, hcq0, hcw0, hqf 0 (by omega)]
          · simp only [hL, ↓reduceIte] at hld0; cases hld0
      · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
        have hk : k < T := List.mem_range.mp hkR
        unfold tma0Iter mkWarpSync at hkm
        simp only [List.mem_append] at hkm
        rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
        · by_cases hp : prefQ qCh T k = true
          · simp only [hp, ↓reduceIte, List.mem_append] at hqp
            rcases hqp with (hwq | hws0) | hqld
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwq; rcases hwq with rfl; simp [actContribAmt]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws0; rcases hws0 with rfl | rfl <;> simp [actContribAmt, hw]
            · by_cases hL : isL = true
              · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqld
                rcases hqld with rfl | rfl | rfl <;>
                  simp [actContribAmt, hcq k hk, hcw k hk, hqf ((qCount qCh k + 1) % 3) (by omega)]
              · simp only [hL, ↓reduceIte] at hqld; cases hqld
          · simp only [hp, ↓reduceIte] at hqp; cases hqp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws1; rcases hws1 with rfl | rfl <;> simp [actContribAmt, hw]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; simp [actContribAmt]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws2; rcases hws2 with rfl | rfl <;> simp [actContribAmt, hw]
        · by_cases hL : isL = true
          · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hldr
            rcases hldr with rfl | rfl | rfl <;>
              simp [actContribAmt, hckv k hk, hckvs k hk, hkvf (k % 3) (by omega)]
          · simp only [hL, ↓reduceIte] at hldr; cases hldr
    · simp only [hT, ↓reduceIte] at htail; cases htail

theorem tmaGProg_sum_eq_zero_of {T g : Nat} {qCh : Nat → Bool} {isL : Bool} {o : Nat} {J : ℤ}
    (hb : oBar0 ≠ o) (hw : oWarp (16 + g) ≠ o)
    (hckv : ∀ k < T, oCopyKV g k ≠ o) (hckvs : ∀ k < T, oCopyKVS g k ≠ o)
    (hkvf : ∀ s < 3, oKVFull g s ≠ o) :
    listContribSum (tmaGProg T qCh g isL) o J = 0 := by
  refine listContribSum_eq_zero_of fun r hr => ?_
  unfold tmaGProg mkBar0 mkWarpSync at hr
  simp only [List.mem_append] at hr
  rcases hr with (((((h0 | h1) | h2) | h3) | hb0) | htail)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0; rcases h0 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0; rcases hb0 with rfl | rfl <;> simp [actContribAmt, hb]
  · by_cases hT : 0 < T
    · simp only [hT, ↓reduceIte] at htail
      rcases List.mem_flatMap.mp htail with ⟨k, hkR, hkm⟩
      have hk : k < T := List.mem_range.mp hkR
      unfold tmaGIter mkWarpSync at hkm
      simp only [List.mem_append] at hkm
      rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
      · by_cases hp : prefQ qCh T k = true
        · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqp; rcases hqp with rfl; simp [actContribAmt]
        · simp only [hp, ↓reduceIte] at hqp; cases hqp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws1; rcases hws1 with rfl | rfl <;> simp [actContribAmt, hw]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; simp [actContribAmt]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws2; rcases hws2 with rfl | rfl <;> simp [actContribAmt, hw]
      · by_cases hL : isL = true
        · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hldr
          rcases hldr with rfl | rfl | rfl <;>
            simp [actContribAmt, hckv k hk, hckvs k hk, hkvf (k % 3) (by omega)]
        · simp only [hL, ↓reduceIte] at hldr; cases hldr
    · simp only [hT, ↓reduceIte] at htail; cases htail

theorem listSum_map_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Nat) :
    ((l.flatMap g).map f).sum = (l.map fun x => ((g x).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem listSum_range_split5 (a b c d e : Nat) (f : Nat → Nat) :
    ((List.range (a + b + c + d + e)).map f).sum =
    ((List.range a).map f).sum +
    ((List.range b).map fun i => f (a + i)).sum +
    ((List.range c).map fun i => f (a + b + i)).sum +
    ((List.range d).map fun i => f (a + b + c + i)).sum +
    ((List.range e).map fun i => f (a + b + c + d + i)).sum := by
  rw [listSum_range_add (a + b + c + d) e f,
      listSum_range_add (a + b + c) d f,
      listSum_range_add (a + b) c f,
      listSum_range_add a b f]

private theorem listSum_range_split4 (a b c d : Nat) (f : Nat → Nat) :
    ((List.range (a + b + c + d)).map f).sum =
    ((List.range a).map f).sum +
    ((List.range b).map fun i => f (a + i)).sum +
    ((List.range c).map fun i => f (a + b + i)).sum +
    ((List.range d).map fun i => f (a + b + c + i)).sum := by
  rw [listSum_range_add (a + b + c) d f,
      listSum_range_add (a + b) c f,
      listSum_range_add a b f]

/-- Split `List.range 640` into 512 math + warp 16 (32) + warps 17..19 (3 × 32). -/
theorem sum_range_640_blocks (f : Nat → Nat) :
    ((List.range 640).map f).sum =
    ((List.range 512).map f).sum +
    ((List.range 32).map fun i => f (512 + i)).sum +
    ((List.range 32).map fun i => f (544 + i)).sum +
    ((List.range 32).map fun i => f (576 + i)).sum +
    ((List.range 32).map fun i => f (608 + i)).sum :=
  listSum_range_split5 512 32 32 32 32 f

/-- Split `List.range 512` into 4 math warpgroups of 128 threads each. -/
theorem sum_range_512_wgs (f : Nat → Nat) :
    ((List.range 512).map f).sum =
    ((List.range 128).map fun i => f i).sum +
    ((List.range 128).map fun i => f (128 + i)).sum +
    ((List.range 128).map fun i => f (256 + i)).sum +
    ((List.range 128).map fun i => f (384 + i)).sum :=
  listSum_range_split4 128 128 128 128 f

/-- Split `List.range 512` around a specific warp `w < 16`. -/
theorem sum_range_512_warp {w : Nat} (hw : w < 16) (f : Nat → Nat) :
    ((List.range 512).map f).sum =
    ((List.range (32 * w)).map f).sum +
    ((List.range 32).map fun i => f (32 * w + i)).sum +
    ((List.range (512 - 32 * w - 32)).map fun i => f (32 * w + 32 + i)).sum := by
  have h1 := listSum_range_add (32 * w) (512 - 32 * w) f
  have h2 := listSum_range_add 32 (512 - 32 * w - 32) (fun i => f (32 * w + i))
  have hc : (fun i => f (32 * w + (32 + i))) = (fun i => f (32 * w + 32 + i)) := by funext i; congr 1; omega
  rw [hc] at h2
  conv_lhs => rw [show (512 : Nat) = 32 * w + (512 - 32 * w) by omega]
  rw [h1]
  conv_lhs => rw [show 512 - 32 * w = 32 + (512 - 32 * w - 32) by omega]
  rw [h2, Nat.add_assoc]

/-- Split `List.range 32` into leader `0` and 31 followers `1..31`. -/
private theorem listSum_range_succ_left (n : Nat) (f : Nat → Nat) :
    ((List.range (1 + n)).map f).sum = f 0 + ((List.range n).map fun i => f (1 + i)).sum := by
  rw [listSum_range_add 1 n f]
  simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem sum_range_32_leader (f : Nat → Nat) :
    ((List.range 32).map f).sum = f 0 + ((List.range 31).map fun i => f (1 + i)).sum :=
  listSum_range_succ_left 31 f

/-- TMA warp 0 followers (`tid ∈ 513..543`) only contribute to `oBar0` and `oWarp 16`. -/
private theorem tma0_followers_sum_zero {T : Nat} {qCh : Nat → Bool} {o : Nat} {J : ℤ}
    (hb : oBar0 ≠ o) (hw : oWarp 16 ≠ o) :
    ((List.range 31).map fun i => listContribSum (ctaProgR T qCh (512 + (1 + i))) o J).sum = 0 := by
  refine listSum_map_eq_zero fun i hi => ?_
  have hi31 := List.mem_range.mp hi
  unfold ctaProgR
  rw [if_neg (by omega), if_pos (by omega), show (512 + (1 + i) == 512) = false by simp]
  refine listContribSum_eq_zero_of fun r hr => ?_
  unfold tma0Prog mkBar0 mkWarpSync at hr
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append] at hr
  rcases hr with ((((((h0 | h1) | h2) | h3) | h4) | hb0) | htail)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0; rcases h0 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4; rcases h4 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0; rcases hb0 with rfl | rfl <;> simp [actContribAmt, hb]
  · by_cases hT : 0 < T
    · simp only [hT, ↓reduceIte] at htail
      rcases List.mem_append.mp htail with h5 | hlp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5; rcases h5 with rfl | rfl <;> simp [actContribAmt, hw]
      · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
        unfold tma0Iter mkWarpSync at hkm
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append] at hkm
        rcases hkm with hqp | ((hws1 | hwe) | hws2)
        · by_cases hp : prefQ qCh T k = true
          · simp only [hp, ↓reduceIte, List.mem_append] at hqp
            rcases hqp with hwq | hws0
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwq; rcases hwq with rfl; simp [actContribAmt]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws0; rcases hws0 with rfl | rfl <;> simp [actContribAmt, hw]
          · simp only [hp, ↓reduceIte] at hqp; cases hqp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws1; rcases hws1 with rfl | rfl <;> simp [actContribAmt, hw]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; simp [actContribAmt]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws2; rcases hws2 with rfl | rfl <;> simp [actContribAmt, hw]
    · simp only [hT, ↓reduceIte] at htail; cases htail

/-- TMA warp `g ∈ {1,2,3}` followers only contribute to `oBar0` and `oWarp (16 + g)`. -/
private theorem tmaG_followers_sum_zero {T g : Nat} {qCh : Nat → Bool} {o : Nat} {J : ℤ}
    (hg1 : 1 ≤ g) (hg4 : g < 4) (hb : oBar0 ≠ o) (hw : oWarp (16 + g) ≠ o) :
    ((List.range 31).map fun i => listContribSum (ctaProgR T qCh (512 + 32 * g + (1 + i))) o J).sum = 0 := by
  refine listSum_map_eq_zero fun i hi => ?_
  have hi31 := List.mem_range.mp hi
  unfold ctaProgR
  rw [if_neg (by omega), if_neg (by omega),
      show (512 + 32 * g + (1 + i) - 512) / 32 = g by omega,
      show ((512 + 32 * g + (1 + i)) % 32 == 0) = false by simp; omega]
  refine listContribSum_eq_zero_of fun r hr => ?_
  unfold tmaGProg mkBar0 mkWarpSync at hr
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append] at hr
  rcases hr with (((((h0 | h1) | h2) | h3) | hb0) | htail)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0; rcases h0 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3; rcases h3 with rfl | rfl <;> simp [actContribAmt, hw]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0; rcases hb0 with rfl | rfl <;> simp [actContribAmt, hb]
  · by_cases hT : 0 < T
    · simp only [hT, ↓reduceIte] at htail
      rcases List.mem_flatMap.mp htail with ⟨k, _, hkm⟩
      unfold tmaGIter mkWarpSync at hkm
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append] at hkm
      rcases hkm with hqp | ((hws1 | hwe) | hws2)
      · by_cases hp : prefQ qCh T k = true
        · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqp; rcases hqp with rfl; simp [actContribAmt]
        · simp only [hp, ↓reduceIte] at hqp; cases hqp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws1; rcases hws1 with rfl | rfl <;> simp [actContribAmt, hw]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; simp [actContribAmt]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws2; rcases hws2 with rfl | rfl <;> simp [actContribAmt, hw]
    · simp only [hT, ↓reduceIte] at htail; cases htail

private theorem mqa_exact_bar0 (T : Nat) (qCh : Nat → Bool) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs oBar0 0).sum = 640 := by
  rw [allThreadsR_listSum_split,
      tma0Copies_sum_zero_of_mod5 (by simp [oBar0_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oBar0_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oBar0_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oBar0_mod5])]
  have hcta : ∀ tid ∈ List.range 640, listContribSum (ctaProgR T qCh tid) oBar0 0 = 1 := by
    intro tid htid; have ht : tid < 640 := List.mem_range.mp htid
    unfold ctaProgR
    split_ifs with h512 h544
    · unfold mathProg
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
        ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp (tid / 32) % 5 ≠ oBar0 % 5),
        false_and, ↓reduceIte, true_and]
      have hlp : listContribSum ((List.range T).flatMap (mathIter qCh (tid / 128) (tid / 32))) oBar0 0 = 0 := by
        refine listContribSum_eq_zero_of fun r hr => ?_
        rcases List.mem_flatMap.mp hr with ⟨k, _, hkm⟩
        unfold mathIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
        rcases hkm with (hrel | hqw) | (((((htl | hw0) | hw1) | hw2) | hw3))
        · split_ifs at hrel
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrel; rcases hrel with rfl
            simp [actContribAmt, ne_of_mod5 (by simp [oQEmpty_mod5, oBar0_mod5] : oQEmpty ((qCount qCh k - 1) % 3) % 5 ≠ oBar0 % 5)]
          · cases hrel
        · split_ifs at hqw
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqw; rcases hqw with rfl; simp [actContribAmt]
          · cases hqw
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at htl
          rcases htl with rfl | rfl | rfl | rfl <;>
            simp [actContribAmt,
              ne_of_mod5 (by simp [oWg_mod5, oBar0_mod5] : oWg (tid / 128) k % 5 ≠ oBar0 % 5),
              ne_of_mod5 (by simp [oKVEmpty_mod5, oBar0_mod5] : oKVEmpty (tid / 128) (k % 3) % 5 ≠ oBar0 % 5)]
        all_goals
          simp only [List.mem_cons, List.not_mem_nil, or_false] at *
          rcases ‹_ ∨ _› with rfl | rfl <;>
            simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp (tid / 32) % 5 ≠ oBar0 % 5)]
      rw [hlp]
    · unfold tma0Prog
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
        ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp 16 % 5 ≠ oBar0 % 5),
        false_and, ↓reduceIte, true_and]
      have htl : listContribSum (if 0 < T then mkWarpSync 16 5 110 ++ (if (tid == 512) = true then
          [(SyncAct.contrib oCopyQ0 1, 0, 120), (SyncAct.contrib oCopyW0 1, 0, 125),
           (SyncAct.contrib (oQFull 0) 1, 0, 130)] else []) ++
          (List.range T).flatMap (tma0Iter T qCh (tid == 512)) else []) oBar0 0 = 0 := by
        refine listContribSum_eq_zero_of fun r hr => ?_
        by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte] at hr
          rcases List.mem_append.mp hr with hpeel | hlp
          · rcases List.mem_append.mp hpeel with h5 | hld0
            · simp only [mkWarpSync, List.mem_cons, List.not_mem_nil, or_false] at h5
              rcases h5 with rfl | rfl <;> simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp 16 % 5 ≠ oBar0 % 5)]
            · by_cases hL : (tid == 512) = true
              · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hld0
                rcases hld0 with rfl | rfl | rfl <;> simp [actContribAmt,
                  ne_of_mod5 (by simp [oCopyQ0_mod5, oBar0_mod5] : oCopyQ0 % 5 ≠ oBar0 % 5),
                  ne_of_mod5 (by simp [oCopyW0_mod5, oBar0_mod5] : oCopyW0 % 5 ≠ oBar0 % 5),
                  ne_of_mod5 (by simp [oQFull_mod5, oBar0_mod5] : oQFull 0 % 5 ≠ oBar0 % 5)]
              · simp only [hL, ↓reduceIte] at hld0; cases hld0
          · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
            unfold tma0Iter mkWarpSync at hkm; simp only [List.mem_append] at hkm
            rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
            · by_cases hp : prefQ qCh T k = true
              · simp only [hp, ↓reduceIte, List.mem_append] at hqp
                rcases hqp with (hwq | hws0) | hqld
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwq; rcases hwq with rfl; simp [actContribAmt]
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws0; rcases hws0 with rfl | rfl <;>
                    simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp 16 % 5 ≠ oBar0 % 5)]
                · by_cases hL : (tid == 512) = true
                  · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqld
                    rcases hqld with rfl | rfl | rfl <;> simp [actContribAmt,
                      ne_of_mod5 (by simp [oCopyQ_mod5, oBar0_mod5] : oCopyQ k % 5 ≠ oBar0 % 5),
                      ne_of_mod5 (by simp [oCopyW_mod5, oBar0_mod5] : oCopyW k % 5 ≠ oBar0 % 5),
                      ne_of_mod5 (by simp [oQFull_mod5, oBar0_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oBar0 % 5)]
                  · simp only [hL, ↓reduceIte] at hqld; cases hqld
              · simp only [hp, ↓reduceIte] at hqp; cases hqp
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws1; rcases hws1 with rfl | rfl <;>
                simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp 16 % 5 ≠ oBar0 % 5)]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; simp [actContribAmt]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws2; rcases hws2 with rfl | rfl <;>
                simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp 16 % 5 ≠ oBar0 % 5)]
            · by_cases hL : (tid == 512) = true
              · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hldr
                rcases hldr with rfl | rfl | rfl <;> simp [actContribAmt,
                  ne_of_mod5 (by simp [oCopyKV_mod5, oBar0_mod5] : oCopyKV 0 k % 5 ≠ oBar0 % 5),
                  ne_of_mod5 (by simp [oCopyKVS_mod5, oBar0_mod5] : oCopyKVS 0 k % 5 ≠ oBar0 % 5),
                  ne_of_mod5 (by simp [oKVFull_mod5, oBar0_mod5] : oKVFull 0 (k % 3) % 5 ≠ oBar0 % 5)]
              · simp only [hL, ↓reduceIte] at hldr; cases hldr
        · simp only [hT, ↓reduceIte] at hr; cases hr
      rw [htl]
    · unfold tmaGProg
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
        ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp (16 + (tid - 512) / 32) % 5 ≠ oBar0 % 5),
        false_and, ↓reduceIte, true_and]
      have htl : listContribSum (if 0 < T then (List.range T).flatMap (tmaGIter T qCh ((tid - 512) / 32) (tid % 32 == 0)) else []) oBar0 0 = 0 := by
        refine listContribSum_eq_zero_of fun r hr => ?_
        by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte] at hr
          rcases List.mem_flatMap.mp hr with ⟨k, _, hkm⟩
          unfold tmaGIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
          rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
          · by_cases hp : prefQ qCh T k = true
            · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqp; rcases hqp with rfl; simp [actContribAmt]
            · simp only [hp, ↓reduceIte] at hqp; cases hqp
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws1; rcases hws1 with rfl | rfl <;>
              simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp (16 + (tid - 512) / 32) % 5 ≠ oBar0 % 5)]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; simp [actContribAmt]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws2; rcases hws2 with rfl | rfl <;>
              simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5] : oWarp (16 + (tid - 512) / 32) % 5 ≠ oBar0 % 5)]
          · by_cases hL : (tid % 32 == 0) = true
            · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hldr
              rcases hldr with rfl | rfl | rfl <;> simp [actContribAmt,
                ne_of_mod5 (by simp [oCopyKV_mod5, oBar0_mod5] : oCopyKV ((tid - 512) / 32) k % 5 ≠ oBar0 % 5),
                ne_of_mod5 (by simp [oCopyKVS_mod5, oBar0_mod5] : oCopyKVS ((tid - 512) / 32) k % 5 ≠ oBar0 % 5),
                ne_of_mod5 (by simp [oKVFull_mod5, oBar0_mod5] : oKVFull ((tid - 512) / 32) (k % 3) % 5 ≠ oBar0 % 5)]
            · simp only [hL, ↓reduceIte] at hldr; cases hldr
        · simp only [hT, ↓reduceIte] at hr; cases hr
      rw [htl]
  rw [listSum_map_congr hcta, listSum_range_const]

private theorem mqa_exact_warp (T : Nat) (qCh : Nat → Bool) {w J : Nat} (hw : w < 20)
    (hJ : J < mqaPhases T qCh (oWarp w)) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oWarp w) J).sum = 32 := by
  rw [allThreadsR_listSum_split,
      tma0Copies_sum_zero_of_mod5 (by simp [oWarp_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oWarp_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oWarp_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oWarp_mod5])]
  rw [mqaPhases_warp] at hJ
  rw [sum_range_640_blocks]
  have hother_math : ∀ tid < 512, tid / 32 ≠ w → listContribSum (ctaProgR T qCh tid) (oWarp w) J = 0 := by
    intro tid ht hne; unfold ctaProgR; rw [if_pos ht]
    exact mathProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5]))
      (fun h => hne (oWarp_inj h))
      (fun s _ => ne_of_mod5 (by simp [oQEmpty_mod5, oWarp_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oWg_mod5, oWarp_mod5]))
      (fun s _ => ne_of_mod5 (by simp [oKVEmpty_mod5, oWarp_mod5]))
  have hother_tma0 : w ≠ 16 → ∀ i < 32, listContribSum (ctaProgR T qCh (512 + i)) (oWarp w) J = 0 := by
    intro hne i hi; unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]
    exact tma0Prog_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5]))
      (fun h => hne (oWarp_inj h).symm)
      (ne_of_mod5 (by simp [oCopyQ0_mod5, oWarp_mod5]))
      (ne_of_mod5 (by simp [oCopyW0_mod5, oWarp_mod5]))
      (fun s _ => ne_of_mod5 (by simp [oQFull_mod5, oWarp_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyQ_mod5, oWarp_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyW_mod5, oWarp_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oWarp_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oWarp_mod5]))
      (fun s _ => ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5]))
  have hother_tmaG : ∀ g, 1 ≤ g → g < 4 → w ≠ 16 + g →
      ∀ i < 32, listContribSum (ctaProgR T qCh (512 + 32 * g + i)) (oWarp w) J = 0 := by
    intro g hg1 hg4 hne i hi; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega)]
    rw [show (512 + 32 * g + i - 512) / 32 = g by omega]
    exact tmaGProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5]))
      (fun h => hne (oWarp_inj h).symm)
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oWarp_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oWarp_mod5]))
      (fun s _ => ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5]))
  by_cases hw16 : w < 16
  · simp only [hw16, ↓reduceIte] at hJ
    rw [listSum_map_eq_zero (fun i hi => hother_tma0 (by omega) i (List.mem_range.mp hi)),
        listSum_map_eq_zero (fun i hi => hother_tmaG 1 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
        listSum_map_eq_zero (fun i hi => hother_tmaG 2 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
        listSum_map_eq_zero (fun i hi => hother_tmaG 3 (by omega) (by omega) (by omega) i (List.mem_range.mp hi))]
    rw [sum_range_512_warp hw16]
    rw [listSum_map_eq_zero (fun tid ht => hother_math tid (by have := List.mem_range.mp ht; omega) (by have := List.mem_range.mp ht; omega)),
        listSum_map_eq_zero (fun i hi => hother_math (32 * w + 32 + i) (by have := List.mem_range.mp hi; omega) (by have := List.mem_range.mp hi; omega))]
    have hmathW : ∀ i ∈ List.range 32, listContribSum (ctaProgR T qCh (32 * w + i)) (oWarp w) J = 1 := by
      intro i hi; have hi32 := List.mem_range.mp hi
      unfold ctaProgR; rw [if_pos (by omega), show (32 * w + i) / 32 = w by omega]
      unfold mathProg
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
        ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5] : oBar0 % 5 ≠ oWarp w % 5),
        false_and, ↓reduceIte, true_and, listContribSum_flatMap]
      have hiter : ∀ k ∈ List.range T,
          listContribSum (mathIter qCh ((32 * w + i) / 128) w k) (oWarp w) J =
          (if 3 + 4 * k = J then 1 else 0) + (if 3 + 4 * k + 1 = J then 1 else 0) +
          (if 3 + 4 * k + 2 = J then 1 else 0) + (if 3 + 4 * k + 3 = J then 1 else 0) := by
        intro k _; unfold mathIter
        simp only [listContribSum_append, listContribSum_mkWarpSync, true_and, Int.natCast_inj]
        have h1 : listContribSum (if qCh k && decide (0 < qCount qCh k) then
            [(SyncAct.contrib (oQEmpty ((qCount qCh k - 1) % 3)) 1, ↑((qCount qCh k - 1) / 3), iterRank k + 55)] else []) (oWarp w) J = 0 := by
          split_ifs <;> simp [listContribSum, actContribAmt,
            ne_of_mod5 (by simp [oQEmpty_mod5, oWarp_mod5] : oQEmpty ((qCount qCh k - 1) % 3) % 5 ≠ oWarp w % 5)]
        have h2 : listContribSum (if qCh k = true then
            [(SyncAct.waitParity (oQFull (qCount qCh k % 3)) (parNat ↑(qCount qCh k / 3)), ↑(qCount qCh k / 3), iterRank k + 60)] else []) (oWarp w) J = 0 := by
          split_ifs <;> simp [listContribSum, actContribAmt]
        have h3 : listContribSum [(SyncAct.waitParity (oKVFull ((32 * w + i) / 128) (k % 3)) (parNat ↑(k / 3)), ↑(k / 3), iterRank k + 65),
            (SyncAct.contrib (oWg ((32 * w + i) / 128) k) 1, 0, iterRank k + 70),
            (SyncAct.waitParity (oWg ((32 * w + i) / 128) k) 0, 0, iterRank k + 75),
            (SyncAct.contrib (oKVEmpty ((32 * w + i) / 128) (k % 3)) 1, ↑(k / 3), iterRank k + 80)] (oWarp w) J = 0 := by
          simp [listContribSum, actContribAmt,
            ne_of_mod5 (by simp [oWg_mod5, oWarp_mod5] : oWg ((32 * w + i) / 128) k % 5 ≠ oWarp w % 5),
            ne_of_mod5 (by simp [oKVEmpty_mod5, oWarp_mod5] : oKVEmpty ((32 * w + i) / 128) (k % 3) % 5 ≠ oWarp w % 5)]
        rw [h1, h2, h3]; omega
      rw [listSum_map_congr hiter, sum_range_mathWarp]
      split_ifs <;> omega
    rw [listSum_map_congr hmathW, listSum_range_const]
  · by_cases hwEq16 : w = 16
    · subst hwEq16
      simp only [show ¬(16 < 16) by omega, ↓reduceIte, beq_self_eq_true] at hJ
      rw [listSum_map_eq_zero (fun tid ht => hother_math tid (List.mem_range.mp ht) (by have := List.mem_range.mp ht; omega)),
          listSum_map_eq_zero (fun i hi => hother_tmaG 1 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
          listSum_map_eq_zero (fun i hi => hother_tmaG 2 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
          listSum_map_eq_zero (fun i hi => hother_tmaG 3 (by omega) (by omega) (by omega) i (List.mem_range.mp hi))]
      have ht0W : ∀ i ∈ List.range 32, listContribSum (ctaProgR T qCh (512 + i)) (oWarp 16) J = 1 := by
        intro i hi; have hi32 := List.mem_range.mp hi
        unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]
        unfold tma0Prog
        simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
          ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5] : oBar0 % 5 ≠ oWarp 16 % 5),
          false_and, ↓reduceIte, true_and]
        by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte] at hJ ⊢
          simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_flatMap, true_and]
          have hld0 : listContribSum (if (512 + i == 512) = true then
              [(SyncAct.contrib oCopyQ0 1, 0, 120), (SyncAct.contrib oCopyW0 1, 0, 125),
               (SyncAct.contrib (oQFull 0) 1, 0, 130)] else []) (oWarp 16) J = 0 := by
            split_ifs <;> simp [listContribSum, actContribAmt,
              ne_of_mod5 (by simp [oCopyQ0_mod5, oWarp_mod5] : oCopyQ0 % 5 ≠ oWarp 16 % 5),
              ne_of_mod5 (by simp [oCopyW0_mod5, oWarp_mod5] : oCopyW0 % 5 ≠ oWarp 16 % 5),
              ne_of_mod5 (by simp [oQFull_mod5, oWarp_mod5] : oQFull 0 % 5 ≠ oWarp 16 % 5)]
          rw [hld0]
          have hiter : ∀ k ∈ List.range T,
              listContribSum (tma0Iter T qCh (512 + i == 512) k) (oWarp 16) J =
              (if prefQ qCh T k = true then if 6 + 2 * k + prefQCount qCh T k = J then 1 else 0 else 0) +
              (if 6 + 2 * k + prefQCount qCh T k + (if prefQ qCh T k = true then 1 else 0) = J then 1 else 0) +
              (if 6 + 2 * k + prefQCount qCh T k + (if prefQ qCh T k = true then 1 else 0) + 1 = J then 1 else 0) := by
            intro k _; unfold tma0Iter
            simp only [listContribSum_append, listContribSum_mkWarpSync, true_and, Int.natCast_inj]
            have hwe : listContribSum [(SyncAct.waitParity (oKVEmpty 0 (k % 3)) (parNat (↑(k / 3) - 1)), ↑(k / 3) - 1, iterRank k + 35)] (oWarp 16) J = 0 := by
              simp [listContribSum, actContribAmt]
            have hldr : listContribSum (if (512 + i == 512) = true then
                [(SyncAct.contrib (oCopyKV 0 k) 1, 0, iterRank k + 45),
                 (SyncAct.contrib (oCopyKVS 0 k) 1, 0, iterRank k + 48),
                 (SyncAct.contrib (oKVFull 0 (k % 3)) 1, ↑(k / 3), iterRank k + 52)] else []) (oWarp 16) J = 0 := by
              split_ifs <;> simp [listContribSum, actContribAmt,
                ne_of_mod5 (by simp [oCopyKV_mod5, oWarp_mod5] : oCopyKV 0 k % 5 ≠ oWarp 16 % 5),
                ne_of_mod5 (by simp [oCopyKVS_mod5, oWarp_mod5] : oCopyKVS 0 k % 5 ≠ oWarp 16 % 5),
                ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5] : oKVFull 0 (k % 3) % 5 ≠ oWarp 16 % 5)]
            rw [hwe, hldr]
            by_cases hp : prefQ qCh T k = true
            · simp only [hp, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, true_and, Int.natCast_inj]
              have hwq : listContribSum [(SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (↑((qCount qCh k + 1) / 3) - 1)), ↑((qCount qCh k + 1) / 3) - 1, iterRank k + 10)] (oWarp 16) J = 0 := by
                simp [listContribSum, actContribAmt]
              have hqld : listContribSum (if (512 + i == 512) = true then
                  [(SyncAct.contrib (oCopyQ k) 1, 0, iterRank k + 20),
                   (SyncAct.contrib (oCopyW k) 1, 0, iterRank k + 23),
                   (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 1, ↑((qCount qCh k + 1) / 3), iterRank k + 28)] else []) (oWarp 16) J = 0 := by
                split_ifs <;> simp [listContribSum, actContribAmt,
                  ne_of_mod5 (by simp [oCopyQ_mod5, oWarp_mod5] : oCopyQ k % 5 ≠ oWarp 16 % 5),
                  ne_of_mod5 (by simp [oCopyW_mod5, oWarp_mod5] : oCopyW k % 5 ≠ oWarp 16 % 5),
                  ne_of_mod5 (by simp [oQFull_mod5, oWarp_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oWarp 16 % 5)]
              rw [hwq, hqld]; omega
            · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, listContribSum_nil, Nat.zero_add, Nat.add_zero]
          rw [listSum_map_congr hiter, sum_range_tma0Warp]
          have hpc : prefQCount qCh T T = qCount qCh T - 1 := by
            have := prefQCount_eq_min (qCh := qCh) (T := T) T (Nat.le_refl T); omega
          rw [hpc]; split_ifs <;> omega
        · simp only [hT, ↓reduceIte, listContribSum_nil] at hJ ⊢; split_ifs <;> omega
      rw [listSum_map_congr ht0W, listSum_range_const]
    · have hwG : w = 17 ∨ w = 18 ∨ w = 19 := by omega
      simp only [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega, Bool.false_eq_true, hw, ↓reduceIte] at hJ
      rw [listSum_map_eq_zero (fun tid ht => hother_math tid (List.mem_range.mp ht) (by have := List.mem_range.mp ht; omega)),
          listSum_map_eq_zero (fun i hi => hother_tma0 (by omega) i (List.mem_range.mp hi))]
      have htGW : ∀ g, 1 ≤ g → g < 4 → w = 16 + g →
          ∀ i ∈ List.range 32, listContribSum (ctaProgR T qCh (512 + 32 * g + i)) (oWarp w) J = 1 := by
        intro g hg1 hg4 hwg i hi; subst hwg; have hi32 := List.mem_range.mp hi
        unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g + i - 512) / 32 = g by omega]
        unfold tmaGProg
        simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
          ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5] : oBar0 % 5 ≠ oWarp (16 + g) % 5),
          false_and, ↓reduceIte, true_and]
        by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte] at hJ ⊢
          rw [listContribSum_flatMap]
          have hiter : ∀ k ∈ List.range T,
              listContribSum (tmaGIter T qCh g ((512 + 32 * g + i) % 32 == 0) k) (oWarp (16 + g)) J =
              (if 4 + 2 * k = J then 1 else 0) + (if 4 + 2 * k + 1 = J then 1 else 0) := by
            intro k _; unfold tmaGIter
            simp only [listContribSum_append, listContribSum_mkWarpSync, true_and, Int.natCast_inj]
            have hqp : listContribSum (if prefQ qCh T k = true then
                [(SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (↑((qCount qCh k + 1) / 3) - 1)), ↑((qCount qCh k + 1) / 3) - 1, iterRank k + 10)] else []) (oWarp (16 + g)) J = 0 := by
              split_ifs <;> simp [listContribSum, actContribAmt]
            have hwe : listContribSum [(SyncAct.waitParity (oKVEmpty g (k % 3)) (parNat (↑(k / 3) - 1)), ↑(k / 3) - 1, iterRank k + 35)] (oWarp (16 + g)) J = 0 := by
              simp [listContribSum, actContribAmt]
            have hldr : listContribSum (if ((512 + 32 * g + i) % 32 == 0) = true then
                [(SyncAct.contrib (oCopyKV g k) 1, 0, iterRank k + 45),
                 (SyncAct.contrib (oCopyKVS g k) 1, 0, iterRank k + 48),
                 (SyncAct.contrib (oKVFull g (k % 3)) 1, ↑(k / 3), iterRank k + 52)] else []) (oWarp (16 + g)) J = 0 := by
              split_ifs <;> simp [listContribSum, actContribAmt,
                ne_of_mod5 (by simp [oCopyKV_mod5, oWarp_mod5] : oCopyKV g k % 5 ≠ oWarp (16 + g) % 5),
                ne_of_mod5 (by simp [oCopyKVS_mod5, oWarp_mod5] : oCopyKVS g k % 5 ≠ oWarp (16 + g) % 5),
                ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5] : oKVFull g (k % 3) % 5 ≠ oWarp (16 + g) % 5)]
            rw [hqp, hwe, hldr]; omega
          rw [listSum_map_congr hiter, sum_range_tmaGWarp]
          split_ifs <;> omega
        · simp only [hT, ↓reduceIte, listContribSum_nil] at hJ ⊢; split_ifs <;> omega
      rcases hwG with rfl | rfl | rfl
      · rw [listSum_map_eq_zero (fun i hi => hother_tmaG 2 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
            listSum_map_eq_zero (fun i hi => hother_tmaG 3 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
            listSum_map_congr (htGW 1 (by omega) (by omega) rfl), listSum_range_const]
      · rw [listSum_map_eq_zero (fun i hi => hother_tmaG 1 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
            listSum_map_eq_zero (fun i hi => hother_tmaG 3 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
            listSum_map_congr (htGW 2 (by omega) (by omega) rfl), listSum_range_const]
      · rw [listSum_map_eq_zero (fun i hi => hother_tmaG 1 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
            listSum_map_eq_zero (fun i hi => hother_tmaG 2 (by omega) (by omega) (by omega) i (List.mem_range.mp hi)),
            listSum_map_congr (htGW 3 (by omega) (by omega) rfl), listSum_range_const]

private theorem mqa_exact_qFull (T : Nat) (qCh : Nat → Bool) {s J : Nat} (hs : s < 3)
    (hmLt : 3 * J + s < qCount qCh T) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oQFull s) J).sum = 8449 := by
  have hT : 0 < T := by by_contra hc; simp [show T = 0 by omega, qCount] at hmLt
  have hne_kv : ∀ g s', g < 4 → s' < 3 → oKVFull g s' ≠ oQFull s := by
    intro g s' hg hs' h; unfold oKVFull oQFull mbarObjId at h; omega
  have hne_qe : ∀ s', s' < 3 → oQEmpty s' ≠ oQFull s := by
    intro s' hs' h; unfold oQEmpty oQFull mbarObjId at h; omega
  have hne_kve : ∀ g s', g < 4 → s' < 3 → oKVEmpty g s' ≠ oQFull s := by
    intro g s' hg hs' h; unfold oKVEmpty oQFull mbarObjId at h; omega
  rw [allThreadsR_listSum_split]
  have hcpG : ∀ g, 1 ≤ g → g < 4 → ((tmaGCopies T g).map fun xs => listContribSum xs (oQFull s) J).sum = 0 := by
    intro g hg1 hg4; refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
    unfold tmaGCopies at hxs; rw [if_pos hT] at hxs
    rcases List.mem_flatMap.mp hxs with ⟨k, _, hkm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl <;> simp [actContribAmt, hne_kv g (k % 3) (by omega) (by omega)]
  rw [hcpG 1 (by omega) (by omega), hcpG 2 (by omega) (by omega), hcpG 3 (by omega) (by omega)]
  rw [sum_range_640_blocks]
  rw [listSum_map_eq_zero (fun tid ht => by
        have ht512 := List.mem_range.mp ht; unfold ctaProgR; rw [if_pos ht512]
        exact mathProg_sum_eq_zero_of
          (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
          (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
          (fun s' hs' => hne_qe s' hs')
          (fun k _ => ne_of_mod5 (by simp [oWg_mod5, oQFull_mod5]))
          (fun s' hs' => hne_kve _ s' (by omega) hs'))]
  have htzG : ∀ g, 1 ≤ g → g < 4 →
      ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + 32 * g + i)) (oQFull s) J).sum = 0 := by
    intro g hg1 hg4; refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g + i - 512) / 32 = g by omega]
    exact tmaGProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oQFull_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oQFull_mod5]))
      (fun s' hs' => hne_kv g s' (by omega) hs')
  rw [htzG 1 (by omega) (by omega), htzG 2 (by omega) (by omega), htzG 3 (by omega) (by omega)]
  rw [sum_range_32_leader,
      tma0_followers_sum_zero (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
        (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))]
  have h512 : listContribSum (ctaProgR T qCh (512 + 0)) (oQFull s) J = 1 := by
    unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 + 0 == 512) = true by rfl]
    unfold tma0Prog
    simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
      ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5] : oWarp 16 % 5 ≠ oQFull s % 5),
      ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5] : oBar0 % 5 ≠ oQFull s % 5),
      false_and, ↓reduceIte, listContribSum_cons, listContribSum_nil, actContribAmt,
      ne_of_mod5 (by simp [oCopyQ0_mod5, oQFull_mod5] : oCopyQ0 % 5 ≠ oQFull s % 5),
      ne_of_mod5 (by simp [oCopyW0_mod5, oQFull_mod5] : oCopyW0 % 5 ≠ oQFull s % 5),
      listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
    have hiter : ∀ k ∈ List.range T,
        listContribSum (tma0Iter T qCh true k) (oQFull s) J =
        if prefQ qCh T k = true ∧ qCount qCh k + 1 = 3 * J + s then 1 else 0 := by
      intro k _; unfold tma0Iter
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
        actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5] : oWarp 16 % 5 ≠ oQFull s % 5),
        ne_of_mod5 (by simp [oCopyKV_mod5, oQFull_mod5] : oCopyKV 0 k % 5 ≠ oQFull s % 5),
        ne_of_mod5 (by simp [oCopyKVS_mod5, oQFull_mod5] : oCopyKVS 0 k % 5 ≠ oQFull s % 5),
        hne_kv 0 (k % 3) (by omega) (by omega), false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      by_cases hp : prefQ qCh T k = true
      · simp only [hp, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons,
          listContribSum_nil, actContribAmt,
          ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5] : oWarp 16 % 5 ≠ oQFull s % 5),
          ne_of_mod5 (by simp [oCopyQ_mod5, oQFull_mod5] : oCopyQ k % 5 ≠ oQFull s % 5),
          ne_of_mod5 (by simp [oCopyW_mod5, oQFull_mod5] : oCopyW k % 5 ≠ oQFull s % 5),
          false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero, true_and]
        have hiff : (oQFull ((qCount qCh k + 1) % 3) = oQFull s ∧ ((qCount qCh k : ℤ) + 1) / 3 = (J : ℤ)) ↔
            qCount qCh k + 1 = 3 * J + s := by
          constructor
          · rintro ⟨h1, h2⟩; have := oQFull_inj h1; omega
          · intro h; refine ⟨congrArg oQFull (by omega), by omega⟩
        simp [hiff]
      · simp [hp]
    rw [listSum_map_congr hiter]
    by_cases h0 : 3 * J + s = 0
    · have hJ0 : J = 0 := by omega
      have hs0 : s = 0 := by omega
      subst hJ0 hs0
      rw [listSum_map_eq_zero (fun k _ => by simp)]
      simp
    · have hge1 : 1 ≤ 3 * J + s := by omega
      rw [sum_range_prefQ_eq qCh T (3 * J + s) 1 hge1 hmLt T (Nat.le_refl T)]
      have hpeel : (if oQFull 0 = oQFull s ∧ (0 : ℤ) = (J : ℤ) then 1 else 0) = 0 := by
        split_ifs with h
        · have := oQFull_inj h.1; omega
        · rfl
      rw [hpeel]; split_ifs <;> omega
  have hcp0 : ((tma0Copies T qCh).map fun xs => listContribSum xs (oQFull s) J).sum = 8448 := by
    unfold tma0Copies; rw [if_pos hT, List.map_append, List.sum_append, listSum_map_flatMap]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      listContribSum_cons, listContribSum_nil, actContribAmt, Nat.zero_add, Nat.add_zero]
    have hiter : ∀ k ∈ List.range T,
        ((((if prefQ qCh T k = true then
            [[(SyncAct.waitParity (oCopyQ k) 0, (0 : ℤ), iterRank k + 21),
              (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 8192, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 22)],
             [(SyncAct.waitParity (oCopyW k) 0, (0 : ℤ), iterRank k + 24),
              (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 256, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 25)]]
          else ([] : List (List RAct))) ++
          [[(SyncAct.waitParity (oCopyKV 0 k) 0, (0 : ℤ), iterRank k + 46),
            (SyncAct.contrib (oKVFull 0 (k % 3)) 8192, ((k / 3 : Nat) : ℤ), iterRank k + 47)],
           [(SyncAct.waitParity (oCopyKVS 0 k) 0, (0 : ℤ), iterRank k + 49),
            (SyncAct.contrib (oKVFull 0 (k % 3)) 256, ((k / 3 : Nat) : ℤ), iterRank k + 50)]]) : List (List RAct)).map
          (fun xs => listContribSum xs (oQFull s) J)).sum =
        if prefQ qCh T k = true ∧ qCount qCh k + 1 = 3 * J + s then 8448 else 0 := by
      intro k _
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        listContribSum_cons, listContribSum_nil, actContribAmt, hne_kv 0 (k % 3) (by omega) (by omega),
        false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      by_cases hp : prefQ qCh T k = true
      · simp only [hp, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          listContribSum_cons, listContribSum_nil, actContribAmt, Nat.zero_add, Nat.add_zero, true_and]
        have hiff : (oQFull ((qCount qCh k + 1) % 3) = oQFull s ∧ ((qCount qCh k : ℤ) + 1) / 3 = (J : ℤ)) ↔
            qCount qCh k + 1 = 3 * J + s := by
          constructor
          · rintro ⟨h1, h2⟩; have := oQFull_inj h1; omega
          · intro h; refine ⟨congrArg oQFull (by omega), by omega⟩
        simp [hiff]; split_ifs <;> omega
      · simp [hp]
    rw [listSum_map_congr hiter]
    by_cases h0 : 3 * J + s = 0
    · have hJ0 : J = 0 := by omega
      have hs0 : s = 0 := by omega
      subst hJ0 hs0
      rw [listSum_map_eq_zero (fun k _ => by simp)]
      simp
    · have hge1 : 1 ≤ 3 * J + s := by omega
      rw [sum_range_prefQ_eq qCh T (3 * J + s) 8448 hge1 hmLt T (Nat.le_refl T)]
      have hne0 : ¬(oQFull 0 = oQFull s ∧ (0 : ℤ) = (J : ℤ)) := by
        rintro ⟨h1, h2⟩; have := oQFull_inj h1; omega
      simp [hne0, show 3 * J + s ≤ qCount qCh T by omega]
  rw [h512, hcp0]

private theorem mqa_exact_qEmpty (T : Nat) (qCh : Nat → Bool) {s J : Nat} (hs : s < 3)
    (hmLt : 3 * J + s + 1 < qCount qCh T) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oQEmpty s) J).sum = 512 := by
  have hne_qf : ∀ s', s' < 3 → oQFull s' ≠ oQEmpty s := by
    intro s' hs' h; unfold oQFull oQEmpty mbarObjId at h; omega
  have hne_kv : ∀ g s', g < 4 → s' < 3 → oKVFull g s' ≠ oQEmpty s := by
    intro g s' hg hs' h; unfold oKVFull oQEmpty mbarObjId at h; omega
  have hne_kve : ∀ g s', g < 4 → s' < 3 → oKVEmpty g s' ≠ oQEmpty s := by
    intro g s' hg hs' h; unfold oKVEmpty oQEmpty mbarObjId at h; omega
  rw [allThreadsR_listSum_split]
  have hcp0 : ((tma0Copies T qCh).map fun xs => listContribSum xs (oQEmpty s) J).sum = 0 := by
    refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
    unfold tma0Copies at hxs; split_ifs at hxs with hT
    · rcases List.mem_append.mp hxs with hpre | hlp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
        rcases hpre with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
          rcases hr with rfl | rfl <;> simp [actContribAmt, hne_qf 0 (by omega)]
      · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
        rcases List.mem_append.mp hkm with hqc | hkvc
        · split_ifs at hqc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqc
            rcases hqc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
              rcases hr with rfl | rfl <;> simp [actContribAmt, hne_qf ((qCount qCh k + 1) % 3) (by omega)]
          · cases hqc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkvc
          rcases hkvc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
            rcases hr with rfl | rfl <;> simp [actContribAmt, hne_kv 0 (k % 3) (by omega) (by omega)]
    · cases hxs
  have hcpG : ∀ g, 1 ≤ g → g < 4 → ((tmaGCopies T g).map fun xs => listContribSum xs (oQEmpty s) J).sum = 0 := by
    intro g hg1 hg4; refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
    unfold tmaGCopies at hxs; split_ifs at hxs with hT
    · rcases List.mem_flatMap.mp hxs with ⟨k, _, hkm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;> simp [actContribAmt, hne_kv g (k % 3) (by omega) (by omega)]
    · cases hxs
  rw [hcp0, hcpG 1 (by omega) (by omega), hcpG 2 (by omega) (by omega), hcpG 3 (by omega) (by omega)]
  rw [sum_range_640_blocks]
  have ht0 : ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + i)) (oQEmpty s) J).sum = 0 := by
    refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]
    exact tma0Prog_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oQEmpty_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oQEmpty_mod5]))
      (ne_of_mod5 (by simp [oCopyQ0_mod5, oQEmpty_mod5]))
      (ne_of_mod5 (by simp [oCopyW0_mod5, oQEmpty_mod5]))
      (fun s' hs' => hne_qf s' hs')
      (fun k _ => ne_of_mod5 (by simp [oCopyQ_mod5, oQEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyW_mod5, oQEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oQEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oQEmpty_mod5]))
      (fun s' hs' => hne_kv 0 s' (by omega) hs')
  rw [ht0]
  have htzG : ∀ g, 1 ≤ g → g < 4 →
      ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + 32 * g + i)) (oQEmpty s) J).sum = 0 := by
    intro g hg1 hg4; refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g + i - 512) / 32 = g by omega]
    exact tmaGProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oQEmpty_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oQEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oQEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oQEmpty_mod5]))
      (fun s' hs' => hne_kv g s' (by omega) hs')
  rw [htzG 1 (by omega) (by omega), htzG 2 (by omega) (by omega), htzG 3 (by omega) (by omega)]
  have hmath : ∀ tid ∈ List.range 512, listContribSum (ctaProgR T qCh tid) (oQEmpty s) J = 1 := by
    intro tid htid; have ht512 := List.mem_range.mp htid
    unfold ctaProgR; rw [if_pos ht512]; unfold mathProg
    simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
      ne_of_mod5 (by simp [oWarp_mod5, oQEmpty_mod5] : oWarp (tid / 32) % 5 ≠ oQEmpty s % 5),
      ne_of_mod5 (by simp [oBar0_mod5, oQEmpty_mod5] : oBar0 % 5 ≠ oQEmpty s % 5),
      false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
    have hiter : ∀ k ∈ List.range T,
        listContribSum (mathIter qCh (tid / 128) (tid / 32) k) (oQEmpty s) J =
        if qCh k = true ∧ 0 < qCount qCh k ∧ qCount qCh k - 1 = 3 * J + s then 1 else 0 := by
      intro k _; unfold mathIter
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
        actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oQEmpty_mod5] : oWarp (tid / 32) % 5 ≠ oQEmpty s % 5),
        ne_of_mod5 (by simp [oWg_mod5, oQEmpty_mod5] : oWg (tid / 128) k % 5 ≠ oQEmpty s % 5),
        hne_kve (tid / 128) (k % 3) (by omega) (by omega), false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hqw : listContribSum (if qCh k = true then
          [(SyncAct.waitParity (oQFull (qCount qCh k % 3)) (parNat ↑(qCount qCh k / 3)), ↑(qCount qCh k / 3), iterRank k + 60)] else []) (oQEmpty s) J = 0 := by
        split_ifs <;> simp [listContribSum, actContribAmt]
      rw [hqw, Nat.add_zero]
      by_cases hc : (qCh k && decide (0 < qCount qCh k)) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [listContribSum_cons, listContribSum_nil, actContribAmt, Nat.add_zero, hc.1, hc.2, true_and]
        have hiff : (oQEmpty ((qCount qCh k - 1) % 3) = oQEmpty s ∧ ((qCount qCh k - 1 : Nat) : ℤ) / 3 = (J : ℤ)) ↔
            qCount qCh k - 1 = 3 * J + s := by
          constructor
          · rintro ⟨h1, h2⟩; have := oQEmpty_inj h1; omega
          · intro h; refine ⟨congrArg oQEmpty (by omega), by omega⟩
        simp [hiff]
      · rw [if_neg hc]; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
        simp only [listContribSum_nil]
        split_ifs with h
        · exact absurd h.2.1 (hc h.1)
        · rfl
    rw [listSum_map_congr hiter, sum_range_qRel_eq, if_pos hmLt]
  rw [listSum_map_congr hmath, listSum_range_const]

private theorem mqa_exact_kvFull (T : Nat) (qCh : Nat → Bool) {g s J : Nat} (hg : g < 4) (hs : s < 3)
    (hkLt : 3 * J + s < T) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oKVFull g s) J).sum = 8449 := by
  have hT : 0 < T := by omega
  have hne_qf : ∀ s', s' < 3 → oQFull s' ≠ oKVFull g s := by
    intro s' hs' h; unfold oQFull oKVFull mbarObjId at h; omega
  have hne_qe : ∀ s', s' < 3 → oQEmpty s' ≠ oKVFull g s := by
    intro s' hs' h; unfold oQEmpty oKVFull mbarObjId at h; omega
  have hne_kve : ∀ g' s', g' < 4 → s' < 3 → oKVEmpty g' s' ≠ oKVFull g s := by
    intro g' s' hg' hs' h; unfold oKVEmpty oKVFull mbarObjId at h; omega
  have hne_kv : ∀ g' s', g' ≠ g → s' < 3 → oKVFull g' s' ≠ oKVFull g s := by
    intro g' s' hne hs' h; exact hne (oKVFull_inj hs' hs h).1
  rw [allThreadsR_listSum_split, sum_range_640_blocks]
  rw [listSum_map_eq_zero (fun tid ht => by
        have ht512 := List.mem_range.mp ht; unfold ctaProgR; rw [if_pos ht512]
        exact mathProg_sum_eq_zero_of
          (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
          (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
          (fun s' hs' => hne_qe s' hs')
          (fun k _ => ne_of_mod5 (by simp [oWg_mod5, oKVFull_mod5]))
          (fun s' hs' => hne_kve _ s' (by omega) hs'))]
  have hcp0_ne : g ≠ 0 → ((tma0Copies T qCh).map fun xs => listContribSum xs (oKVFull g s) J).sum = 0 := by
    intro hne; refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
    unfold tma0Copies at hxs; rw [if_pos hT] at hxs
    rcases List.mem_append.mp hxs with hpre | hlp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;> simp [actContribAmt, hne_qf 0 (by omega)]
    · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
      rcases List.mem_append.mp hkm with hqc | hkvc
      · split_ifs at hqc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqc
          rcases hqc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
            rcases hr with rfl | rfl <;> simp [actContribAmt, hne_qf ((qCount qCh k + 1) % 3) (by omega)]
        · cases hqc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkvc
        rcases hkvc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
          rcases hr with rfl | rfl <;> simp [actContribAmt, hne_kv 0 (k % 3) hne.symm (by omega)]
  have hcpG_ne : ∀ g', g' ≠ g → ((tmaGCopies T g').map fun xs => listContribSum xs (oKVFull g s) J).sum = 0 := by
    intro g' hne; refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
    unfold tmaGCopies at hxs; rw [if_pos hT] at hxs
    rcases List.mem_flatMap.mp hxs with ⟨k, _, hkm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
    rcases hkm with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl <;> simp [actContribAmt, hne_kv g' (k % 3) hne (by omega)]
  have ht0_ne : g ≠ 0 → ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + i)) (oKVFull g s) J).sum = 0 := by
    intro hne; refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]
    exact tma0Prog_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
      (ne_of_mod5 (by simp [oCopyQ0_mod5, oKVFull_mod5]))
      (ne_of_mod5 (by simp [oCopyW0_mod5, oKVFull_mod5]))
      (fun s' hs' => hne_qf s' hs')
      (fun k _ => ne_of_mod5 (by simp [oCopyQ_mod5, oKVFull_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyW_mod5, oKVFull_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oKVFull_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oKVFull_mod5]))
      (fun s' hs' => hne_kv 0 s' hne.symm hs')
  have htG_ne : ∀ g', 1 ≤ g' → g' < 4 → g' ≠ g →
      ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + 32 * g' + i)) (oKVFull g s) J).sum = 0 := by
    intro g' hg1 hg4 hne; refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g' + i - 512) / 32 = g' by omega]
    exact tmaGProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oKVFull_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oKVFull_mod5]))
      (fun s' hs' => hne_kv g' s' hne hs')
  have hcpG_eq : ∀ g', g' = g → ((tmaGCopies T g').map fun xs => listContribSum xs (oKVFull g s) J).sum = 8448 := by
    intro g' hg'; subst hg'; unfold tmaGCopies; rw [if_pos hT]
    have hfm : ∀ (l : List Nat) (f : Nat → List (List RAct)),
        ((l.flatMap f).map fun xs => listContribSum xs (oKVFull g' s) J).sum =
        (l.map fun k => ((f k).map fun xs => listContribSum xs (oKVFull g' s) J).sum).sum := by
      intro l f; induction l with
      | nil => rfl
      | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
    rw [hfm]
    have hiter : ∀ k ∈ List.range T,
        ((([[(SyncAct.waitParity (oCopyKV g' k) 0, (0 : ℤ), iterRank k + 46),
            (SyncAct.contrib (oKVFull g' (k % 3)) 8192, ((k / 3 : Nat) : ℤ), iterRank k + 47)],
           [(SyncAct.waitParity (oCopyKVS g' k) 0, (0 : ℤ), iterRank k + 49),
            (SyncAct.contrib (oKVFull g' (k % 3)) 256, ((k / 3 : Nat) : ℤ), iterRank k + 50)]]) : List (List RAct)).map
          (fun xs => listContribSum xs (oKVFull g' s) J)).sum =
        if k = 3 * J + s then 8448 else 0 := by
      intro k _
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, listContribSum_cons,
        listContribSum_nil, actContribAmt, Nat.zero_add, Nat.add_zero]
      have hiff : (oKVFull g' (k % 3) = oKVFull g' s ∧ (k : ℤ) / 3 = (J : ℤ)) ↔ k = 3 * J + s := by
        constructor
        · rintro ⟨h1, h2⟩; have := (oKVFull_inj (by omega) hs h1).2; omega
        · intro h; refine ⟨congrArg (oKVFull g') (by omega), by omega⟩
      simp [hiff]; split_ifs <;> omega
    rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hkLt]
  have htG_eq : ∀ g', 1 ≤ g' → g' < 4 → g' = g →
      ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + 32 * g' + i)) (oKVFull g s) J).sum = 1 := by
    intro g' hg1 hg4 hg'; subst hg'
    rw [sum_range_32_leader,
        tmaG_followers_sum_zero hg1 hg4 (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
          (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5])), Nat.add_zero]
    unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega),
      show (512 + 32 * g' + 0 - 512) / 32 = g' by omega,
      show ((512 + 32 * g' + 0) % 32 == 0) = true by simp]
    unfold tmaGProg
    simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
      ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5] : oWarp (16 + g') % 5 ≠ oKVFull g' s % 5),
      ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5] : oBar0 % 5 ≠ oKVFull g' s % 5),
      false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
    have hiter : ∀ k ∈ List.range T,
        listContribSum (tmaGIter T qCh g' true k) (oKVFull g' s) J = if k = 3 * J + s then 1 else 0 := by
      intro k _; unfold tmaGIter
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
        actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5] : oWarp (16 + g') % 5 ≠ oKVFull g' s % 5),
        ne_of_mod5 (by simp [oCopyKV_mod5, oKVFull_mod5] : oCopyKV g' k % 5 ≠ oKVFull g' s % 5),
        ne_of_mod5 (by simp [oCopyKVS_mod5, oKVFull_mod5] : oCopyKVS g' k % 5 ≠ oKVFull g' s % 5),
        false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hqp : listContribSum (if prefQ qCh T k = true then
          [(SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (↑((qCount qCh k + 1) / 3) - 1)), ↑((qCount qCh k + 1) / 3) - 1, iterRank k + 10)] else []) (oKVFull g' s) J = 0 := by
        split_ifs <;> simp [listContribSum, actContribAmt]
      rw [hqp, Nat.zero_add]
      have hiff : (oKVFull g' (k % 3) = oKVFull g' s ∧ (k : ℤ) / 3 = (J : ℤ)) ↔ k = 3 * J + s := by
        constructor
        · rintro ⟨h1, h2⟩; have := (oKVFull_inj (by omega) hs h1).2; omega
        · intro h; refine ⟨congrArg (oKVFull g') (by omega), by omega⟩
      simp [hiff]
    rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hkLt]
  interval_cases g
  · rw [htG_ne 1 (by omega) (by omega) (by omega), htG_ne 2 (by omega) (by omega) (by omega),
        htG_ne 3 (by omega) (by omega) (by omega),
        hcpG_ne 1 (by omega), hcpG_ne 2 (by omega), hcpG_ne 3 (by omega),
        sum_range_32_leader,
        tma0_followers_sum_zero (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
          (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))]
    have h512 : listContribSum (ctaProgR T qCh (512 + 0)) (oKVFull 0 s) J = 1 := by
      unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 + 0 == 512) = true by rfl]
      unfold tma0Prog
      simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
        listContribSum_cons, listContribSum_nil, actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5] : oWarp 16 % 5 ≠ oKVFull 0 s % 5),
        ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5] : oBar0 % 5 ≠ oKVFull 0 s % 5),
        ne_of_mod5 (by simp [oCopyQ0_mod5, oKVFull_mod5] : oCopyQ0 % 5 ≠ oKVFull 0 s % 5),
        ne_of_mod5 (by simp [oCopyW0_mod5, oKVFull_mod5] : oCopyW0 % 5 ≠ oKVFull 0 s % 5),
        hne_qf 0 (by omega), false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
      have hiter : ∀ k ∈ List.range T,
          listContribSum (tma0Iter T qCh true k) (oKVFull 0 s) J = if k = 3 * J + s then 1 else 0 := by
        intro k _; unfold tma0Iter
        simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
          actContribAmt,
          ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5] : oWarp 16 % 5 ≠ oKVFull 0 s % 5),
          ne_of_mod5 (by simp [oCopyKV_mod5, oKVFull_mod5] : oCopyKV 0 k % 5 ≠ oKVFull 0 s % 5),
          ne_of_mod5 (by simp [oCopyKVS_mod5, oKVFull_mod5] : oCopyKVS 0 k % 5 ≠ oKVFull 0 s % 5),
          false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        have hqp : listContribSum (if prefQ qCh T k = true then
            ([(SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (↑((qCount qCh k + 1) / 3) - 1)), (↑((qCount qCh k + 1) / 3) - 1 : ℤ), iterRank k + 10)] : List RAct) ++
            mkWarpSync 16 (6 + 2 * k + prefQCount qCh T k) (iterRank k + 15) ++
            [(SyncAct.contrib (oCopyQ k) 1, (0 : ℤ), iterRank k + 20), (SyncAct.contrib (oCopyW k) 1, (0 : ℤ), iterRank k + 23),
             (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 1, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 28)] else []) (oKVFull 0 s) J = 0 := by
          split_ifs <;> simp [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil, actContribAmt,
            ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5] : oWarp 16 % 5 ≠ oKVFull 0 s % 5),
            ne_of_mod5 (by simp [oCopyQ_mod5, oKVFull_mod5] : oCopyQ k % 5 ≠ oKVFull 0 s % 5),
            ne_of_mod5 (by simp [oCopyW_mod5, oKVFull_mod5] : oCopyW k % 5 ≠ oKVFull 0 s % 5),
            hne_qf ((qCount qCh k + 1) % 3) (by omega)]
        rw [hqp, Nat.zero_add]
        have hiff : (oKVFull 0 (k % 3) = oKVFull 0 s ∧ (k : ℤ) / 3 = (J : ℤ)) ↔ k = 3 * J + s := by
          constructor
          · rintro ⟨h1, h2⟩; have := (oKVFull_inj (by omega) hs h1).2; omega
          · intro h; refine ⟨congrArg (oKVFull 0) (by omega), by omega⟩
        simp [hiff]
      rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hkLt]
    have hcp0 : ((tma0Copies T qCh).map fun xs => listContribSum xs (oKVFull 0 s) J).sum = 8448 := by
      unfold tma0Copies; rw [if_pos hT, List.map_append, List.sum_append, listSum_map_flatMap]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        listContribSum_cons, listContribSum_nil, actContribAmt, hne_qf 0 (by omega),
        false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hiter : ∀ k ∈ List.range T,
          ((((if prefQ qCh T k = true then
              [[(SyncAct.waitParity (oCopyQ k) 0, (0 : ℤ), iterRank k + 21),
                (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 8192, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 22)],
               [(SyncAct.waitParity (oCopyW k) 0, (0 : ℤ), iterRank k + 24),
                (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 256, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 25)]]
            else ([] : List (List RAct))) ++
            [[(SyncAct.waitParity (oCopyKV 0 k) 0, (0 : ℤ), iterRank k + 46),
              (SyncAct.contrib (oKVFull 0 (k % 3)) 8192, ((k / 3 : Nat) : ℤ), iterRank k + 47)],
             [(SyncAct.waitParity (oCopyKVS 0 k) 0, (0 : ℤ), iterRank k + 49),
              (SyncAct.contrib (oKVFull 0 (k % 3)) 256, ((k / 3 : Nat) : ℤ), iterRank k + 50)]]) : List (List RAct)).map
            (fun xs => listContribSum xs (oKVFull 0 s) J)).sum =
          if k = 3 * J + s then 8448 else 0 := by
        intro k _
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          listContribSum_cons, listContribSum_nil, actContribAmt, Nat.zero_add, Nat.add_zero]
        have hq0' : (((if prefQ qCh T k = true then
            [[(SyncAct.waitParity (oCopyQ k) 0, (0 : ℤ), iterRank k + 21),
              (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 8192, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 22)],
             [(SyncAct.waitParity (oCopyW k) 0, (0 : ℤ), iterRank k + 24),
              (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 256, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 25)]]
          else ([] : List (List RAct))) : List (List RAct)).map (fun xs => listContribSum xs (oKVFull 0 s) J)).sum = 0 := by
          split_ifs <;> simp [listContribSum, actContribAmt, hne_qf ((qCount qCh k + 1) % 3) (by omega)]
        rw [hq0', Nat.zero_add]
        have hiff : (oKVFull 0 (k % 3) = oKVFull 0 s ∧ (k : ℤ) / 3 = (J : ℤ)) ↔ k = 3 * J + s := by
          constructor
          · rintro ⟨h1, h2⟩; have := (oKVFull_inj (by omega) hs h1).2; omega
          · intro h; refine ⟨congrArg (oKVFull 0) (by omega), by omega⟩
        simp [hiff]; split_ifs <;> omega
      rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hkLt]
    rw [h512, hcp0]
  · rw [ht0_ne (by omega), htG_ne 2 (by omega) (by omega) (by omega), htG_ne 3 (by omega) (by omega) (by omega),
        hcp0_ne (by omega), hcpG_ne 2 (by omega), hcpG_ne 3 (by omega),
        htG_eq 1 (by omega) (by omega) rfl, hcpG_eq 1 rfl]
  · rw [ht0_ne (by omega), htG_ne 1 (by omega) (by omega) (by omega), htG_ne 3 (by omega) (by omega) (by omega),
        hcp0_ne (by omega), hcpG_ne 1 (by omega), hcpG_ne 3 (by omega),
        htG_eq 2 (by omega) (by omega) rfl, hcpG_eq 2 rfl]
  · rw [ht0_ne (by omega), htG_ne 1 (by omega) (by omega) (by omega), htG_ne 2 (by omega) (by omega) (by omega),
        hcp0_ne (by omega), hcpG_ne 1 (by omega), hcpG_ne 2 (by omega),
        htG_eq 3 (by omega) (by omega) rfl, hcpG_eq 3 rfl]

private theorem mqa_exact_kvEmpty (T : Nat) (qCh : Nat → Bool) {g s J : Nat} (hg : g < 4) (hs : s < 3)
    (hkLt : 3 * J + s < T) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oKVEmpty g s) J).sum = 128 := by
  have hne_qf : ∀ s', s' < 3 → oQFull s' ≠ oKVEmpty g s := by
    intro s' hs' h; unfold oQFull oKVEmpty mbarObjId at h; omega
  have hne_qe : ∀ s', s' < 3 → oQEmpty s' ≠ oKVEmpty g s := by
    intro s' hs' h; unfold oQEmpty oKVEmpty mbarObjId at h; omega
  have hne_kv : ∀ g' s', g' < 4 → s' < 3 → oKVFull g' s' ≠ oKVEmpty g s := by
    intro g' s' hg' hs' h; unfold oKVFull oKVEmpty mbarObjId at h; omega
  have hne_kve : ∀ g' s', g' ≠ g → s' < 3 → oKVEmpty g' s' ≠ oKVEmpty g s := by
    intro g' s' hne hs' h; exact hne (oKVEmpty_inj hs' hs h).1
  rw [allThreadsR_listSum_split]
  have hcp0 : ((tma0Copies T qCh).map fun xs => listContribSum xs (oKVEmpty g s) J).sum = 0 := by
    refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
    unfold tma0Copies at hxs; split_ifs at hxs with hT
    · rcases List.mem_append.mp hxs with hpre | hlp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
        rcases hpre with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
          rcases hr with rfl | rfl <;> simp [actContribAmt, hne_qf 0 (by omega)]
      · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
        rcases List.mem_append.mp hkm with hqc | hkvc
        · split_ifs at hqc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hqc
            rcases hqc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
              rcases hr with rfl | rfl <;> simp [actContribAmt, hne_qf ((qCount qCh k + 1) % 3) (by omega)]
          · cases hqc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkvc
          rcases hkvc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
            rcases hr with rfl | rfl <;> simp [actContribAmt, hne_kv 0 (k % 3) (by omega) (by omega)]
    · cases hxs
  have hcpG : ∀ g', 1 ≤ g' → g' < 4 → ((tmaGCopies T g').map fun xs => listContribSum xs (oKVEmpty g s) J).sum = 0 := by
    intro g' hg1 hg4; refine listSum_map_eq_zero fun xs hxs => listContribSum_eq_zero_of fun r hr => ?_
    unfold tmaGCopies at hxs; split_ifs at hxs with hT
    · rcases List.mem_flatMap.mp hxs with ⟨k, _, hkm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
      rcases hkm with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;>
        rcases hr with rfl | rfl <;> simp [actContribAmt, hne_kv g' (k % 3) (by omega) (by omega)]
    · cases hxs
  rw [hcp0, hcpG 1 (by omega) (by omega), hcpG 2 (by omega) (by omega), hcpG 3 (by omega) (by omega)]
  rw [sum_range_640_blocks]
  have ht0 : ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + i)) (oKVEmpty g s) J).sum = 0 := by
    refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]
    exact tma0Prog_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oKVEmpty_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oKVEmpty_mod5]))
      (ne_of_mod5 (by simp [oCopyQ0_mod5, oKVEmpty_mod5]))
      (ne_of_mod5 (by simp [oCopyW0_mod5, oKVEmpty_mod5]))
      (fun s' hs' => hne_qf s' hs')
      (fun k _ => ne_of_mod5 (by simp [oCopyQ_mod5, oKVEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyW_mod5, oKVEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oKVEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oKVEmpty_mod5]))
      (fun s' hs' => hne_kv 0 s' (by omega) hs')
  rw [ht0]
  have htzG : ∀ g', 1 ≤ g' → g' < 4 →
      ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + 32 * g' + i)) (oKVEmpty g s) J).sum = 0 := by
    intro g' hg1 hg4; refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g' + i - 512) / 32 = g' by omega]
    exact tmaGProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oKVEmpty_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oKVEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oKVEmpty_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oKVEmpty_mod5]))
      (fun s' hs' => hne_kv g' s' (by omega) hs')
  rw [htzG 1 (by omega) (by omega), htzG 2 (by omega) (by omega), htzG 3 (by omega) (by omega)]
  rw [sum_range_512_wgs]
  have hwg_ne : ∀ g', g' < 4 → g' ≠ g →
      ((List.range 128).map fun i => listContribSum (ctaProgR T qCh (128 * g' + i)) (oKVEmpty g s) J).sum = 0 := by
    intro g' hg' hne; refine listSum_map_eq_zero fun i hi => ?_
    have hi128 := List.mem_range.mp hi; unfold ctaProgR; rw [if_pos (by omega), show (128 * g' + i) / 128 = g' by omega]
    exact mathProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oKVEmpty_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oKVEmpty_mod5]))
      (fun s' hs' => hne_qe s' hs')
      (fun k _ => ne_of_mod5 (by simp [oWg_mod5, oKVEmpty_mod5]))
      (fun s' hs' => hne_kve g' s' hne hs')
  have hwg_eq : ∀ g', g' < 4 → g' = g →
      ((List.range 128).map fun i => listContribSum (ctaProgR T qCh (128 * g' + i)) (oKVEmpty g s) J).sum = 128 := by
    intro g' hg' heq; subst heq
    have h1 : ∀ i ∈ List.range 128, listContribSum (ctaProgR T qCh (128 * g' + i)) (oKVEmpty g' s) J = 1 := by
      intro i hi; have hi128 := List.mem_range.mp hi
      unfold ctaProgR; rw [if_pos (by omega), show (128 * g' + i) / 128 = g' by omega]
      unfold mathProg
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
        ne_of_mod5 (by simp [oWarp_mod5, oKVEmpty_mod5] : oWarp ((128 * g' + i) / 32) % 5 ≠ oKVEmpty g' s % 5),
        ne_of_mod5 (by simp [oBar0_mod5, oKVEmpty_mod5] : oBar0 % 5 ≠ oKVEmpty g' s % 5),
        false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
      have hiter : ∀ k ∈ List.range T,
          listContribSum (mathIter qCh g' ((128 * g' + i) / 32) k) (oKVEmpty g' s) J =
          if k = 3 * J + s then 1 else 0 := by
        intro k _; unfold mathIter
        simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
          actContribAmt,
          ne_of_mod5 (by simp [oWarp_mod5, oKVEmpty_mod5] : oWarp ((128 * g' + i) / 32) % 5 ≠ oKVEmpty g' s % 5),
          ne_of_mod5 (by simp [oWg_mod5, oKVEmpty_mod5] : oWg g' k % 5 ≠ oKVEmpty g' s % 5),
          false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        have h1' : listContribSum (if qCh k && decide (0 < qCount qCh k) then
            [(SyncAct.contrib (oQEmpty ((qCount qCh k - 1) % 3)) 1, ↑((qCount qCh k - 1) / 3), iterRank k + 55)] else []) (oKVEmpty g' s) J = 0 := by
          split_ifs <;> simp [listContribSum, actContribAmt, hne_qe ((qCount qCh k - 1) % 3) (by omega)]
        have h2' : listContribSum (if qCh k = true then
            [(SyncAct.waitParity (oQFull (qCount qCh k % 3)) (parNat ↑(qCount qCh k / 3)), ↑(qCount qCh k / 3), iterRank k + 60)] else []) (oKVEmpty g' s) J = 0 := by
          split_ifs <;> simp [listContribSum, actContribAmt]
        rw [h1', h2', Nat.zero_add]
        have hiff : (oKVEmpty g' (k % 3) = oKVEmpty g' s ∧ (((k / 3 : Nat) : ℤ) = (J : ℤ))) ↔ k = 3 * J + s := by
          constructor
          · rintro ⟨h1, h2⟩; have := (oKVEmpty_inj (by omega) hs h1).2; omega
          · intro h; refine ⟨congrArg (oKVEmpty g') (by omega), by omega⟩
        exact if_congr hiff rfl rfl
      rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hkLt]
    rw [listSum_map_congr h1, listSum_range_const]
  interval_cases g
  · have h0 := hwg_eq 0 (by omega) rfl; simp only [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hwg_ne 1 (by omega) (by omega), hwg_ne 2 (by omega) (by omega), hwg_ne 3 (by omega) (by omega)]
  · have h0 := hwg_ne 0 (by omega) (by omega); simp only [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hwg_eq 1 (by omega) rfl, hwg_ne 2 (by omega) (by omega), hwg_ne 3 (by omega) (by omega)]
  · have h0 := hwg_ne 0 (by omega) (by omega); simp only [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hwg_ne 1 (by omega) (by omega), hwg_eq 2 (by omega) rfl, hwg_ne 3 (by omega) (by omega)]
  · have h0 := hwg_ne 0 (by omega) (by omega); simp only [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hwg_ne 1 (by omega) (by omega), hwg_ne 2 (by omega) (by omega), hwg_eq 3 (by omega) rfl]

private theorem mqa_exact_wg (T : Nat) (qCh : Nat → Bool) {g k₀ : Nat} (hg : g < 4) (hk₀ : k₀ < T) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oWg g k₀) 0).sum = 128 := by
  rw [allThreadsR_listSum_split,
      tma0Copies_sum_zero_of_mod5 (by simp [oWg_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oWg_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oWg_mod5]),
      tmaGCopies_sum_zero_of_mod5 (by simp [oWg_mod5]),
      sum_range_640_blocks]
  have ht0 : ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + i)) (oWg g k₀) 0).sum = 0 := by
    refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]
    exact tma0Prog_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oWg_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oWg_mod5]))
      (ne_of_mod5 (by simp [oCopyQ0_mod5, oWg_mod5]))
      (ne_of_mod5 (by simp [oCopyW0_mod5, oWg_mod5]))
      (fun s' _ => ne_of_mod5 (by simp [oQFull_mod5, oWg_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyQ_mod5, oWg_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyW_mod5, oWg_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oWg_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oWg_mod5]))
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oWg_mod5]))
  rw [ht0]
  have htzG : ∀ g', 1 ≤ g' → g' < 4 →
      ((List.range 32).map fun i => listContribSum (ctaProgR T qCh (512 + 32 * g' + i)) (oWg g k₀) 0).sum = 0 := by
    intro g' hg1 hg4; refine listSum_map_eq_zero fun i hi => ?_
    have hi32 := List.mem_range.mp hi; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g' + i - 512) / 32 = g' by omega]
    exact tmaGProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oWg_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oWg_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKV_mod5, oWg_mod5]))
      (fun k _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oWg_mod5]))
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oWg_mod5]))
  rw [htzG 1 (by omega) (by omega), htzG 2 (by omega) (by omega), htzG 3 (by omega) (by omega), sum_range_512_wgs]
  have hwg_ne : ∀ g', g' < 4 → g' ≠ g →
      ((List.range 128).map fun i => listContribSum (ctaProgR T qCh (128 * g' + i)) (oWg g k₀) 0).sum = 0 := by
    intro g' hg' hne; refine listSum_map_eq_zero fun i hi => ?_
    have hi128 := List.mem_range.mp hi; unfold ctaProgR; rw [if_pos (by omega), show (128 * g' + i) / 128 = g' by omega]
    exact mathProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, oWg_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oWg_mod5]))
      (fun s' _ => ne_of_mod5 (by simp [oQEmpty_mod5, oWg_mod5]))
      (fun k _ h => hne (oWg_inj h).1)
      (fun s' _ => ne_of_mod5 (by simp [oKVEmpty_mod5, oWg_mod5]))
  have hwg_eq : ∀ g', g' < 4 → g' = g →
      ((List.range 128).map fun i => listContribSum (ctaProgR T qCh (128 * g' + i)) (oWg g k₀) 0).sum = 128 := by
    intro g' hg' heq; subst heq
    have h1 : ∀ i ∈ List.range 128, listContribSum (ctaProgR T qCh (128 * g' + i)) (oWg g' k₀) 0 = 1 := by
      intro i hi; have hi128 := List.mem_range.mp hi
      unfold ctaProgR; rw [if_pos (by omega), show (128 * g' + i) / 128 = g' by omega]
      unfold mathProg
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
        ne_of_mod5 (by simp [oWarp_mod5, oWg_mod5] : oWarp ((128 * g' + i) / 32) % 5 ≠ oWg g' k₀ % 5),
        ne_of_mod5 (by simp [oBar0_mod5, oWg_mod5] : oBar0 % 5 ≠ oWg g' k₀ % 5),
        false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
      have hiter : ∀ k ∈ List.range T,
          listContribSum (mathIter qCh g' ((128 * g' + i) / 32) k) (oWg g' k₀) 0 = if k = k₀ then 1 else 0 := by
        intro k _; unfold mathIter
        simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
          actContribAmt,
          ne_of_mod5 (by simp [oWarp_mod5, oWg_mod5] : oWarp ((128 * g' + i) / 32) % 5 ≠ oWg g' k₀ % 5),
          ne_of_mod5 (by simp [oKVEmpty_mod5, oWg_mod5] : oKVEmpty g' (k % 3) % 5 ≠ oWg g' k₀ % 5),
          false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        have h1' : listContribSum (if qCh k && decide (0 < qCount qCh k) then
            [(SyncAct.contrib (oQEmpty ((qCount qCh k - 1) % 3)) 1, ↑((qCount qCh k - 1) / 3), iterRank k + 55)] else []) (oWg g' k₀) 0 = 0 := by
          split_ifs <;> simp [listContribSum, actContribAmt,
            ne_of_mod5 (by simp [oQEmpty_mod5, oWg_mod5] : oQEmpty ((qCount qCh k - 1) % 3) % 5 ≠ oWg g' k₀ % 5)]
        have h2' : listContribSum (if qCh k = true then
            [(SyncAct.waitParity (oQFull (qCount qCh k % 3)) (parNat ↑(qCount qCh k / 3)), ↑(qCount qCh k / 3), iterRank k + 60)] else []) (oWg g' k₀) 0 = 0 := by
          split_ifs <;> simp [listContribSum, actContribAmt]
        rw [h1', h2', Nat.zero_add]
        have hiff : oWg g' k = oWg g' k₀ ↔ k = k₀ := by
          constructor
          · intro h; exact (oWg_inj h).2
          · intro h; subst h; rfl
        simp [hiff]
      rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hk₀]
    rw [listSum_map_congr h1, listSum_range_const]
  interval_cases g
  · have h0 := hwg_eq 0 (by omega) rfl; simp only [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hwg_ne 1 (by omega) (by omega), hwg_ne 2 (by omega) (by omega), hwg_ne 3 (by omega) (by omega)]
  · have h0 := hwg_ne 0 (by omega) (by omega); simp only [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hwg_eq 1 (by omega) rfl, hwg_ne 2 (by omega) (by omega), hwg_ne 3 (by omega) (by omega)]
  · have h0 := hwg_ne 0 (by omega) (by omega); simp only [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hwg_ne 1 (by omega) (by omega), hwg_eq 2 (by omega) rfl, hwg_ne 3 (by omega) (by omega)]
  · have h0 := hwg_ne 0 (by omega) (by omega); simp only [Nat.mul_zero, Nat.zero_add] at h0
    rw [h0, hwg_ne 1 (by omega) (by omega), hwg_ne 2 (by omega) (by omega), hwg_eq 3 (by omega) rfl]

/-- Shared reduction for copy objects (`o % 5 = 2`): strips all math threads, copy threads, and TMA followers. -/
private theorem copy_sum_eq_leaders (T : Nat) (qCh : Nat → Bool) {o : Nat} (ho : o % 5 = 2) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs o 0).sum =
    listContribSum (ctaProgR T qCh 512) o 0 +
    listContribSum (ctaProgR T qCh 544) o 0 +
    listContribSum (ctaProgR T qCh 576) o 0 +
    listContribSum (ctaProgR T qCh 608) o 0 := by
  rw [allThreadsR_listSum_split,
      tma0Copies_sum_zero_of_mod5 (by omega),
      tmaGCopies_sum_zero_of_mod5 (by omega),
      tmaGCopies_sum_zero_of_mod5 (by omega),
      tmaGCopies_sum_zero_of_mod5 (by omega),
      sum_range_640_blocks]
  have hmath : ((List.range 512).map fun tid => listContribSum (ctaProgR T qCh tid) o 0).sum = 0 := by
    refine listSum_map_eq_zero fun tid ht => ?_
    have ht512 := List.mem_range.mp ht; unfold ctaProgR; rw [if_pos ht512]
    exact mathProg_sum_eq_zero_of
      (ne_of_mod5 (by simp [oBar0_mod5, ho]))
      (ne_of_mod5 (by simp [oWarp_mod5, ho]))
      (fun s' _ => ne_of_mod5 (by simp [oQEmpty_mod5, ho]))
      (fun k _ => ne_of_mod5 (by simp [oWg_mod5, ho]))
      (fun s' _ => ne_of_mod5 (by simp [oKVEmpty_mod5, ho]))
  rw [hmath,
      sum_range_32_leader (fun i => listContribSum (ctaProgR T qCh (512 + i)) o 0),
      tma0_followers_sum_zero (ne_of_mod5 (by simp [oBar0_mod5, ho])) (ne_of_mod5 (by simp [oWarp_mod5, ho])),
      sum_range_32_leader (fun i => listContribSum (ctaProgR T qCh (544 + i)) o 0),
      show (fun i => listContribSum (ctaProgR T qCh (544 + (1 + i))) o 0) =
           (fun i => listContribSum (ctaProgR T qCh (512 + 32 * 1 + (1 + i))) o 0) by rfl,
      tmaG_followers_sum_zero (g := 1) (by omega) (by omega) (ne_of_mod5 (by simp [oBar0_mod5, ho])) (ne_of_mod5 (by simp [oWarp_mod5, ho])),
      sum_range_32_leader (fun i => listContribSum (ctaProgR T qCh (576 + i)) o 0),
      show (fun i => listContribSum (ctaProgR T qCh (576 + (1 + i))) o 0) =
           (fun i => listContribSum (ctaProgR T qCh (512 + 32 * 2 + (1 + i))) o 0) by rfl,
      tmaG_followers_sum_zero (g := 2) (by omega) (by omega) (ne_of_mod5 (by simp [oBar0_mod5, ho])) (ne_of_mod5 (by simp [oWarp_mod5, ho])),
      sum_range_32_leader (fun i => listContribSum (ctaProgR T qCh (608 + i)) o 0),
      show (fun i => listContribSum (ctaProgR T qCh (608 + (1 + i))) o 0) =
           (fun i => listContribSum (ctaProgR T qCh (512 + 32 * 3 + (1 + i))) o 0) by rfl,
      tmaG_followers_sum_zero (g := 3) (by omega) (by omega) (ne_of_mod5 (by simp [oBar0_mod5, ho])) (ne_of_mod5 (by simp [oWarp_mod5, ho]))]
  simp only [Nat.zero_add, Nat.add_zero]

private theorem mqa_exact_copyQ0 {T : Nat} (hT : 0 < T) (qCh : Nat → Bool) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs oCopyQ0 0).sum = 1 := by
  rw [copy_sum_eq_leaders T qCh oCopyQ0_mod5]
  have hG : ∀ g, 1 ≤ g → g < 4 → listContribSum (ctaProgR T qCh (512 + 32 * g)) oCopyQ0 0 = 0 := by
    intro g hg1 hg4; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g - 512) / 32 = g by omega]
    exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oCopyQ0_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oCopyQ0_mod5]))
      (fun k _ h => by unfold oCopyKV oCopyQ0 copyObjId at h; omega)
      (fun k _ h => by unfold oCopyKVS oCopyQ0 copyObjId at h; omega)
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oCopyQ0_mod5]))
  rw [show (544 : Nat) = 512 + 32 * 1 by rfl, hG 1 (by omega) (by omega),
      show (576 : Nat) = 512 + 32 * 2 by rfl, hG 2 (by omega) (by omega),
      show (608 : Nat) = 512 + 32 * 3 by rfl, hG 3 (by omega) (by omega)]
  unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
  unfold tma0Prog
  simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
    listContribSum_cons, listContribSum_nil, actContribAmt,
    ne_of_mod5 (by simp [oWarp_mod5, oCopyQ0_mod5] : oWarp 16 % 5 ≠ oCopyQ0 % 5),
    ne_of_mod5 (by simp [oBar0_mod5, oCopyQ0_mod5] : oBar0 % 5 ≠ oCopyQ0 % 5),
    show oCopyW0 ≠ oCopyQ0 by decide,
    ne_of_mod5 (by simp [oQFull_mod5, oCopyQ0_mod5] : oQFull 0 % 5 ≠ oCopyQ0 % 5),
    false_and, true_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
  rw [listSum_map_eq_zero (fun k _ => by
    refine listContribSum_eq_zero_of fun r hr => ?_
    unfold tma0Iter mkWarpSync at hr; simp only [List.mem_append] at hr
    rcases hr with hqp | (((hws1 | hwe) | hws2) | hldr)
    · by_cases hp : prefQ qCh T k = true
      · simp only [hp, ↓reduceIte, List.mem_append] at hqp
        rcases hqp with (hwq | hws0) | hqld
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwq; rcases hwq with rfl; simp [actContribAmt]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws0; rcases hws0 with rfl | rfl <;>
            simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oCopyQ0_mod5] : oWarp 16 % 5 ≠ oCopyQ0 % 5)]
        · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqld
          rcases hqld with rfl | rfl | rfl <;> simp [actContribAmt,
            show oCopyQ k ≠ oCopyQ0 from fun h => by unfold oCopyQ oCopyQ0 copyObjId at h; omega,
            show oCopyW k ≠ oCopyQ0 from fun h => by unfold oCopyW oCopyQ0 copyObjId at h; omega,
            ne_of_mod5 (by simp [oQFull_mod5, oCopyQ0_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oCopyQ0 % 5)]
      · simp only [hp, ↓reduceIte] at hqp; cases hqp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws1; rcases hws1 with rfl | rfl <;>
        simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oCopyQ0_mod5] : oWarp 16 % 5 ≠ oCopyQ0 % 5)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; simp [actContribAmt]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws2; rcases hws2 with rfl | rfl <;>
        simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oCopyQ0_mod5] : oWarp 16 % 5 ≠ oCopyQ0 % 5)]
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hldr
      rcases hldr with rfl | rfl | rfl <;> simp [actContribAmt,
        show oCopyKV 0 k ≠ oCopyQ0 from fun h => by unfold oCopyKV oCopyQ0 copyObjId at h; omega,
        show oCopyKVS 0 k ≠ oCopyQ0 from fun h => by unfold oCopyKVS oCopyQ0 copyObjId at h; omega,
        ne_of_mod5 (by simp [oKVFull_mod5, oCopyQ0_mod5] : oKVFull 0 (k % 3) % 5 ≠ oCopyQ0 % 5)])]

private theorem mqa_exact_copyW0 {T : Nat} (hT : 0 < T) (qCh : Nat → Bool) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs oCopyW0 0).sum = 1 := by
  rw [copy_sum_eq_leaders T qCh oCopyW0_mod5]
  have hG : ∀ g, 1 ≤ g → g < 4 → listContribSum (ctaProgR T qCh (512 + 32 * g)) oCopyW0 0 = 0 := by
    intro g hg1 hg4; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g - 512) / 32 = g by omega]
    exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oCopyW0_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oCopyW0_mod5]))
      (fun k _ h => by unfold oCopyKV oCopyW0 copyObjId at h; omega)
      (fun k _ h => by unfold oCopyKVS oCopyW0 copyObjId at h; omega)
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oCopyW0_mod5]))
  rw [show (544 : Nat) = 512 + 32 * 1 by rfl, hG 1 (by omega) (by omega),
      show (576 : Nat) = 512 + 32 * 2 by rfl, hG 2 (by omega) (by omega),
      show (608 : Nat) = 512 + 32 * 3 by rfl, hG 3 (by omega) (by omega)]
  unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
  unfold tma0Prog
  simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
    listContribSum_cons, listContribSum_nil, actContribAmt,
    ne_of_mod5 (by simp [oWarp_mod5, oCopyW0_mod5] : oWarp 16 % 5 ≠ oCopyW0 % 5),
    ne_of_mod5 (by simp [oBar0_mod5, oCopyW0_mod5] : oBar0 % 5 ≠ oCopyW0 % 5),
    show oCopyQ0 ≠ oCopyW0 by decide,
    ne_of_mod5 (by simp [oQFull_mod5, oCopyW0_mod5] : oQFull 0 % 5 ≠ oCopyW0 % 5),
    false_and, true_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
  rw [listSum_map_eq_zero (fun k _ => by
    refine listContribSum_eq_zero_of fun r hr => ?_
    unfold tma0Iter mkWarpSync at hr; simp only [List.mem_append] at hr
    rcases hr with hqp | (((hws1 | hwe) | hws2) | hldr)
    · by_cases hp : prefQ qCh T k = true
      · simp only [hp, ↓reduceIte, List.mem_append] at hqp
        rcases hqp with (hwq | hws0) | hqld
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwq; rcases hwq with rfl; simp [actContribAmt]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws0; rcases hws0 with rfl | rfl <;>
            simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oCopyW0_mod5] : oWarp 16 % 5 ≠ oCopyW0 % 5)]
        · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqld
          rcases hqld with rfl | rfl | rfl <;> simp [actContribAmt,
            show oCopyQ k ≠ oCopyW0 from fun h => by unfold oCopyQ oCopyW0 copyObjId at h; omega,
            show oCopyW k ≠ oCopyW0 from fun h => by unfold oCopyW oCopyW0 copyObjId at h; omega,
            ne_of_mod5 (by simp [oQFull_mod5, oCopyW0_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oCopyW0 % 5)]
      · simp only [hp, ↓reduceIte] at hqp; cases hqp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws1; rcases hws1 with rfl | rfl <;>
        simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oCopyW0_mod5] : oWarp 16 % 5 ≠ oCopyW0 % 5)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe; rcases hwe with rfl; simp [actContribAmt]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hws2; rcases hws2 with rfl | rfl <;>
        simp [actContribAmt, ne_of_mod5 (by simp [oWarp_mod5, oCopyW0_mod5] : oWarp 16 % 5 ≠ oCopyW0 % 5)]
    · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hldr
      rcases hldr with rfl | rfl | rfl <;> simp [actContribAmt,
        show oCopyKV 0 k ≠ oCopyW0 from fun h => by unfold oCopyKV oCopyW0 copyObjId at h; omega,
        show oCopyKVS 0 k ≠ oCopyW0 from fun h => by unfold oCopyKVS oCopyW0 copyObjId at h; omega,
        ne_of_mod5 (by simp [oKVFull_mod5, oCopyW0_mod5] : oKVFull 0 (k % 3) % 5 ≠ oCopyW0 % 5)])]

private theorem mqa_exact_copyQ {T k₀ : Nat} (qCh : Nat → Bool) (hk₀ : k₀ < T) (hp₀ : prefQ qCh T k₀ = true) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oCopyQ k₀) 0).sum = 1 := by
  have hT : 0 < T := by omega
  rw [copy_sum_eq_leaders T qCh (oCopyQ_mod5 k₀)]
  have hG : ∀ g, 1 ≤ g → g < 4 → listContribSum (ctaProgR T qCh (512 + 32 * g)) (oCopyQ k₀) 0 = 0 := by
    intro g hg1 hg4; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g - 512) / 32 = g by omega]
    exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oCopyQ_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oCopyQ_mod5]))
      (fun k _ h => by unfold oCopyKV oCopyQ copyObjId at h; omega)
      (fun k _ h => by unfold oCopyKVS oCopyQ copyObjId at h; omega)
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oCopyQ_mod5]))
  rw [show (544 : Nat) = 512 + 32 * 1 by rfl, hG 1 (by omega) (by omega),
      show (576 : Nat) = 512 + 32 * 2 by rfl, hG 2 (by omega) (by omega),
      show (608 : Nat) = 512 + 32 * 3 by rfl, hG 3 (by omega) (by omega)]
  simp only [Nat.add_zero]
  unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
  unfold tma0Prog
  simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
    listContribSum_cons, listContribSum_nil, actContribAmt,
    ne_of_mod5 (by simp [oWarp_mod5, oCopyQ_mod5] : oWarp 16 % 5 ≠ oCopyQ k₀ % 5),
    ne_of_mod5 (by simp [oBar0_mod5, oCopyQ_mod5] : oBar0 % 5 ≠ oCopyQ k₀ % 5),
    show oCopyQ0 ≠ oCopyQ k₀ from fun h => by unfold oCopyQ0 oCopyQ copyObjId at h; omega,
    show oCopyW0 ≠ oCopyQ k₀ from fun h => by unfold oCopyW0 oCopyQ copyObjId at h; omega,
    ne_of_mod5 (by simp [oQFull_mod5, oCopyQ_mod5] : oQFull 0 % 5 ≠ oCopyQ k₀ % 5),
    false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
  have hiter : ∀ k ∈ List.range T, listContribSum (tma0Iter T qCh true k) (oCopyQ k₀) 0 = if k = k₀ then 1 else 0 := by
    intro k _; unfold tma0Iter
    simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
      actContribAmt,
      ne_of_mod5 (by simp [oWarp_mod5, oCopyQ_mod5] : oWarp 16 % 5 ≠ oCopyQ k₀ % 5),
      show oCopyKV 0 k ≠ oCopyQ k₀ from fun h => by unfold oCopyKV oCopyQ copyObjId at h; omega,
      show oCopyKVS 0 k ≠ oCopyQ k₀ from fun h => by unfold oCopyKVS oCopyQ copyObjId at h; omega,
      ne_of_mod5 (by simp [oKVFull_mod5, oCopyQ_mod5] : oKVFull 0 (k % 3) % 5 ≠ oCopyQ k₀ % 5),
      false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
    by_cases hkEq : k = k₀
    · subst hkEq; simp [hp₀, listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil, actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oCopyQ_mod5] : oWarp 16 % 5 ≠ oCopyQ k % 5),
        show oCopyW k ≠ oCopyQ k from fun h => by unfold oCopyW oCopyQ copyObjId at h; omega,
        ne_of_mod5 (by simp [oQFull_mod5, oCopyQ_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oCopyQ k % 5)]
    · rw [if_neg hkEq]
      split_ifs <;> simp [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil, actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oCopyQ_mod5] : oWarp 16 % 5 ≠ oCopyQ k₀ % 5),
        show oCopyQ k ≠ oCopyQ k₀ from fun h => hkEq (oCopyQ_inj h),
        show oCopyW k ≠ oCopyQ k₀ from fun h => by unfold oCopyW oCopyQ copyObjId at h; omega,
        ne_of_mod5 (by simp [oQFull_mod5, oCopyQ_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oCopyQ k₀ % 5)]
  rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hk₀]

private theorem mqa_exact_copyW {T k₀ : Nat} (qCh : Nat → Bool) (hk₀ : k₀ < T) (hp₀ : prefQ qCh T k₀ = true) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oCopyW k₀) 0).sum = 1 := by
  have hT : 0 < T := by omega
  rw [copy_sum_eq_leaders T qCh (oCopyW_mod5 k₀)]
  have hG : ∀ g, 1 ≤ g → g < 4 → listContribSum (ctaProgR T qCh (512 + 32 * g)) (oCopyW k₀) 0 = 0 := by
    intro g hg1 hg4; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g - 512) / 32 = g by omega]
    exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oCopyW_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oCopyW_mod5]))
      (fun k _ h => by unfold oCopyKV oCopyW copyObjId at h; omega)
      (fun k _ h => by unfold oCopyKVS oCopyW copyObjId at h; omega)
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oCopyW_mod5]))
  rw [show (544 : Nat) = 512 + 32 * 1 by rfl, hG 1 (by omega) (by omega),
      show (576 : Nat) = 512 + 32 * 2 by rfl, hG 2 (by omega) (by omega),
      show (608 : Nat) = 512 + 32 * 3 by rfl, hG 3 (by omega) (by omega)]
  simp only [Nat.add_zero]
  unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
  unfold tma0Prog
  simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
    listContribSum_cons, listContribSum_nil, actContribAmt,
    ne_of_mod5 (by simp [oWarp_mod5, oCopyW_mod5] : oWarp 16 % 5 ≠ oCopyW k₀ % 5),
    ne_of_mod5 (by simp [oBar0_mod5, oCopyW_mod5] : oBar0 % 5 ≠ oCopyW k₀ % 5),
    show oCopyQ0 ≠ oCopyW k₀ from fun h => by unfold oCopyQ0 oCopyW copyObjId at h; omega,
    show oCopyW0 ≠ oCopyW k₀ from fun h => by unfold oCopyW0 oCopyW copyObjId at h; omega,
    ne_of_mod5 (by simp [oQFull_mod5, oCopyW_mod5] : oQFull 0 % 5 ≠ oCopyW k₀ % 5),
    false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
  have hiter : ∀ k ∈ List.range T, listContribSum (tma0Iter T qCh true k) (oCopyW k₀) 0 = if k = k₀ then 1 else 0 := by
    intro k _; unfold tma0Iter
    simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
      actContribAmt,
      ne_of_mod5 (by simp [oWarp_mod5, oCopyW_mod5] : oWarp 16 % 5 ≠ oCopyW k₀ % 5),
      show oCopyKV 0 k ≠ oCopyW k₀ from fun h => by unfold oCopyKV oCopyW copyObjId at h; omega,
      show oCopyKVS 0 k ≠ oCopyW k₀ from fun h => by unfold oCopyKVS oCopyW copyObjId at h; omega,
      ne_of_mod5 (by simp [oKVFull_mod5, oCopyW_mod5] : oKVFull 0 (k % 3) % 5 ≠ oCopyW k₀ % 5),
      false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
    by_cases hkEq : k = k₀
    · subst hkEq; simp [hp₀, listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil, actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oCopyW_mod5] : oWarp 16 % 5 ≠ oCopyW k % 5),
        show oCopyQ k ≠ oCopyW k from fun h => by unfold oCopyQ oCopyW copyObjId at h; omega,
        ne_of_mod5 (by simp [oQFull_mod5, oCopyW_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oCopyW k % 5)]
    · rw [if_neg hkEq]
      split_ifs <;> simp [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil, actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oCopyW_mod5] : oWarp 16 % 5 ≠ oCopyW k₀ % 5),
        show oCopyQ k ≠ oCopyW k₀ from fun h => by unfold oCopyQ oCopyW copyObjId at h; omega,
        show oCopyW k ≠ oCopyW k₀ from fun h => hkEq (oCopyW_inj h),
        ne_of_mod5 (by simp [oQFull_mod5, oCopyW_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oCopyW k₀ % 5)]
  rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hk₀]

private theorem mqa_exact_copyKV {T g k₀ : Nat} (qCh : Nat → Bool) (hg : g < 4) (hk₀ : k₀ < T) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oCopyKV g k₀) 0).sum = 1 := by
  have hT : 0 < T := by omega
  rw [copy_sum_eq_leaders T qCh (oCopyKV_mod5 g k₀)]
  have ht0_ne : g ≠ 0 → listContribSum (ctaProgR T qCh 512) (oCopyKV g k₀) 0 = 0 := by
    intro hne; unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]
    exact tma0Prog_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oCopyKV_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oCopyKV_mod5]))
      (fun h => by unfold oCopyQ0 oCopyKV copyObjId at h; omega)
      (fun h => by unfold oCopyW0 oCopyKV copyObjId at h; omega)
      (fun s' _ => ne_of_mod5 (by simp [oQFull_mod5, oCopyKV_mod5]))
      (fun k _ h => by unfold oCopyQ oCopyKV copyObjId at h; omega)
      (fun k _ h => by unfold oCopyW oCopyKV copyObjId at h; omega)
      (fun k _ h => hne (oCopyKV_inj (by omega) hg h).1.symm)
      (fun k _ h => by unfold oCopyKVS oCopyKV copyObjId at h; omega)
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oCopyKV_mod5]))
  have htG_ne : ∀ g', 1 ≤ g' → g' < 4 → g' ≠ g → listContribSum (ctaProgR T qCh (512 + 32 * g')) (oCopyKV g k₀) 0 = 0 := by
    intro g' hg1 hg4 hne; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g' - 512) / 32 = g' by omega]
    exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oCopyKV_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oCopyKV_mod5]))
      (fun k _ h => hne (oCopyKV_inj (by omega) hg h).1)
      (fun k _ h => by unfold oCopyKVS oCopyKV copyObjId at h; omega)
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oCopyKV_mod5]))
  have htG_eq : ∀ g', 1 ≤ g' → g' < 4 → g' = g → listContribSum (ctaProgR T qCh (512 + 32 * g')) (oCopyKV g k₀) 0 = 1 := by
    intro g' hg1 hg4 hg'; subst hg'
    unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega),
      show (512 + 32 * g' - 512) / 32 = g' by omega, show ((512 + 32 * g') % 32 == 0) = true by simp]
    unfold tmaGProg
    simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
      ne_of_mod5 (by simp [oWarp_mod5, oCopyKV_mod5] : oWarp (16 + g') % 5 ≠ oCopyKV g' k₀ % 5),
      ne_of_mod5 (by simp [oBar0_mod5, oCopyKV_mod5] : oBar0 % 5 ≠ oCopyKV g' k₀ % 5),
      false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
    have hiter : ∀ k ∈ List.range T, listContribSum (tmaGIter T qCh g' true k) (oCopyKV g' k₀) 0 = if k = k₀ then 1 else 0 := by
      intro k _; unfold tmaGIter
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
        actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oCopyKV_mod5] : oWarp (16 + g') % 5 ≠ oCopyKV g' k₀ % 5),
        show oCopyKVS g' k ≠ oCopyKV g' k₀ from fun h => by unfold oCopyKVS oCopyKV copyObjId at h; omega,
        ne_of_mod5 (by simp [oKVFull_mod5, oCopyKV_mod5] : oKVFull g' (k % 3) % 5 ≠ oCopyKV g' k₀ % 5),
        false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hqp : listContribSum (if prefQ qCh T k = true then
          [(SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (↑((qCount qCh k + 1) / 3) - 1)), ↑((qCount qCh k + 1) / 3) - 1, iterRank k + 10)] else []) (oCopyKV g' k₀) 0 = 0 := by
        split_ifs <;> simp [listContribSum, actContribAmt]
      rw [hqp, Nat.zero_add]
      have hiff : oCopyKV g' k = oCopyKV g' k₀ ↔ k = k₀ := by
        constructor
        · intro h; exact (oCopyKV_inj hg hg h).2
        · intro h; subst h; rfl
      simp [hiff]
    rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hk₀]
  interval_cases g
  · rw [show (544 : Nat) = 512 + 32 * 1 by rfl, htG_ne 1 (by omega) (by omega) (by omega),
        show (576 : Nat) = 512 + 32 * 2 by rfl, htG_ne 2 (by omega) (by omega) (by omega),
        show (608 : Nat) = 512 + 32 * 3 by rfl, htG_ne 3 (by omega) (by omega) (by omega)]
    simp only [Nat.add_zero]
    unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
    unfold tma0Prog
    simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
      listContribSum_cons, listContribSum_nil, actContribAmt,
      ne_of_mod5 (by simp [oWarp_mod5, oCopyKV_mod5] : oWarp 16 % 5 ≠ oCopyKV 0 k₀ % 5),
      ne_of_mod5 (by simp [oBar0_mod5, oCopyKV_mod5] : oBar0 % 5 ≠ oCopyKV 0 k₀ % 5),
      show oCopyQ0 ≠ oCopyKV 0 k₀ from fun h => by unfold oCopyQ0 oCopyKV copyObjId at h; omega,
      show oCopyW0 ≠ oCopyKV 0 k₀ from fun h => by unfold oCopyW0 oCopyKV copyObjId at h; omega,
      ne_of_mod5 (by simp [oQFull_mod5, oCopyKV_mod5] : oQFull 0 % 5 ≠ oCopyKV 0 k₀ % 5),
      false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
    have hiter : ∀ k ∈ List.range T, listContribSum (tma0Iter T qCh true k) (oCopyKV 0 k₀) 0 = if k = k₀ then 1 else 0 := by
      intro k _; unfold tma0Iter
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
        actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oCopyKV_mod5] : oWarp 16 % 5 ≠ oCopyKV 0 k₀ % 5),
        show oCopyKVS 0 k ≠ oCopyKV 0 k₀ from fun h => by unfold oCopyKVS oCopyKV copyObjId at h; omega,
        ne_of_mod5 (by simp [oKVFull_mod5, oCopyKV_mod5] : oKVFull 0 (k % 3) % 5 ≠ oCopyKV 0 k₀ % 5),
        false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hqp : listContribSum (if prefQ qCh T k = true then
          ([(SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (↑((qCount qCh k + 1) / 3) - 1)), (↑((qCount qCh k + 1) / 3) - 1 : ℤ), iterRank k + 10)] : List RAct) ++
          mkWarpSync 16 (6 + 2 * k + prefQCount qCh T k) (iterRank k + 15) ++
          [(SyncAct.contrib (oCopyQ k) 1, (0 : ℤ), iterRank k + 20), (SyncAct.contrib (oCopyW k) 1, (0 : ℤ), iterRank k + 23),
           (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 1, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 28)] else []) (oCopyKV 0 k₀) 0 = 0 := by
        split_ifs <;> simp [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil, actContribAmt,
          ne_of_mod5 (by simp [oWarp_mod5, oCopyKV_mod5] : oWarp 16 % 5 ≠ oCopyKV 0 k₀ % 5),
          show oCopyQ k ≠ oCopyKV 0 k₀ from fun h => by unfold oCopyQ oCopyKV copyObjId at h; omega,
          show oCopyW k ≠ oCopyKV 0 k₀ from fun h => by unfold oCopyW oCopyKV copyObjId at h; omega,
          ne_of_mod5 (by simp [oQFull_mod5, oCopyKV_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oCopyKV 0 k₀ % 5)]
      rw [hqp, Nat.zero_add]
      have hiff : oCopyKV 0 k = oCopyKV 0 k₀ ↔ k = k₀ := by
        constructor
        · intro h; exact (oCopyKV_inj (by omega) (by omega) h).2
        · intro h; subst h; rfl
      simp [hiff]
    rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hk₀]
  · rw [ht0_ne (by omega), show (544 : Nat) = 512 + 32 * 1 by rfl, htG_eq 1 (by omega) (by omega) rfl,
        show (576 : Nat) = 512 + 32 * 2 by rfl, htG_ne 2 (by omega) (by omega) (by omega),
        show (608 : Nat) = 512 + 32 * 3 by rfl, htG_ne 3 (by omega) (by omega) (by omega)]
  · rw [ht0_ne (by omega), show (544 : Nat) = 512 + 32 * 1 by rfl, htG_ne 1 (by omega) (by omega) (by omega),
        show (576 : Nat) = 512 + 32 * 2 by rfl, htG_eq 2 (by omega) (by omega) rfl,
        show (608 : Nat) = 512 + 32 * 3 by rfl, htG_ne 3 (by omega) (by omega) (by omega)]
  · rw [ht0_ne (by omega), show (544 : Nat) = 512 + 32 * 1 by rfl, htG_ne 1 (by omega) (by omega) (by omega),
        show (576 : Nat) = 512 + 32 * 2 by rfl, htG_ne 2 (by omega) (by omega) (by omega),
        show (608 : Nat) = 512 + 32 * 3 by rfl, htG_eq 3 (by omega) (by omega) rfl]

private theorem mqa_exact_copyKVS {T g k₀ : Nat} (qCh : Nat → Bool) (hg : g < 4) (hk₀ : k₀ < T) :
    ((allThreadsR T qCh).toList.map fun xs => listContribSum xs (oCopyKVS g k₀) 0).sum = 1 := by
  have hT : 0 < T := by omega
  rw [copy_sum_eq_leaders T qCh (oCopyKVS_mod5 g k₀)]
  have ht0_ne : g ≠ 0 → listContribSum (ctaProgR T qCh 512) (oCopyKVS g k₀) 0 = 0 := by
    intro hne; unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]
    exact tma0Prog_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oCopyKVS_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oCopyKVS_mod5]))
      (fun h => by unfold oCopyQ0 oCopyKVS copyObjId at h; omega)
      (fun h => by unfold oCopyW0 oCopyKVS copyObjId at h; omega)
      (fun s' _ => ne_of_mod5 (by simp [oQFull_mod5, oCopyKVS_mod5]))
      (fun k _ h => by unfold oCopyQ oCopyKVS copyObjId at h; omega)
      (fun k _ h => by unfold oCopyW oCopyKVS copyObjId at h; omega)
      (fun k _ h => by unfold oCopyKV oCopyKVS copyObjId at h; omega)
      (fun k _ h => hne (oCopyKVS_inj (by omega) hg h).1.symm)
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oCopyKVS_mod5]))
  have htG_ne : ∀ g', 1 ≤ g' → g' < 4 → g' ≠ g → listContribSum (ctaProgR T qCh (512 + 32 * g')) (oCopyKVS g k₀) 0 = 0 := by
    intro g' hg1 hg4 hne; unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (512 + 32 * g' - 512) / 32 = g' by omega]
    exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oCopyKVS_mod5]))
      (ne_of_mod5 (by simp [oWarp_mod5, oCopyKVS_mod5]))
      (fun k _ h => by unfold oCopyKV oCopyKVS copyObjId at h; omega)
      (fun k _ h => hne (oCopyKVS_inj (by omega) hg h).1)
      (fun s' _ => ne_of_mod5 (by simp [oKVFull_mod5, oCopyKVS_mod5]))
  have htG_eq : ∀ g', 1 ≤ g' → g' < 4 → g' = g → listContribSum (ctaProgR T qCh (512 + 32 * g')) (oCopyKVS g k₀) 0 = 1 := by
    intro g' hg1 hg4 hg'; subst hg'
    unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega),
      show (512 + 32 * g' - 512) / 32 = g' by omega, show ((512 + 32 * g') % 32 == 0) = true by simp]
    unfold tmaGProg
    simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
      ne_of_mod5 (by simp [oWarp_mod5, oCopyKVS_mod5] : oWarp (16 + g') % 5 ≠ oCopyKVS g' k₀ % 5),
      ne_of_mod5 (by simp [oBar0_mod5, oCopyKVS_mod5] : oBar0 % 5 ≠ oCopyKVS g' k₀ % 5),
      false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
    have hiter : ∀ k ∈ List.range T, listContribSum (tmaGIter T qCh g' true k) (oCopyKVS g' k₀) 0 = if k = k₀ then 1 else 0 := by
      intro k _; unfold tmaGIter
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
        actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oCopyKVS_mod5] : oWarp (16 + g') % 5 ≠ oCopyKVS g' k₀ % 5),
        show oCopyKV g' k ≠ oCopyKVS g' k₀ from fun h => by unfold oCopyKV oCopyKVS copyObjId at h; omega,
        ne_of_mod5 (by simp [oKVFull_mod5, oCopyKVS_mod5] : oKVFull g' (k % 3) % 5 ≠ oCopyKVS g' k₀ % 5),
        false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hqp : listContribSum (if prefQ qCh T k = true then
          [(SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (↑((qCount qCh k + 1) / 3) - 1)), ↑((qCount qCh k + 1) / 3) - 1, iterRank k + 10)] else []) (oCopyKVS g' k₀) 0 = 0 := by
        split_ifs <;> simp [listContribSum, actContribAmt]
      rw [hqp, Nat.zero_add]
      have hiff : oCopyKVS g' k = oCopyKVS g' k₀ ↔ k = k₀ := by
        constructor
        · intro h; exact (oCopyKVS_inj hg hg h).2
        · intro h; subst h; rfl
      simp [hiff]
    rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hk₀]
  interval_cases g
  · rw [show (544 : Nat) = 512 + 32 * 1 by rfl, htG_ne 1 (by omega) (by omega) (by omega),
        show (576 : Nat) = 512 + 32 * 2 by rfl, htG_ne 2 (by omega) (by omega) (by omega),
        show (608 : Nat) = 512 + 32 * 3 by rfl, htG_ne 3 (by omega) (by omega) (by omega)]
    simp only [Nat.add_zero]
    unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
    unfold tma0Prog
    simp only [hT, ↓reduceIte, listContribSum_append, listContribSum_mkWarpSync, listContribSum_mkBar0,
      listContribSum_cons, listContribSum_nil, actContribAmt,
      ne_of_mod5 (by simp [oWarp_mod5, oCopyKVS_mod5] : oWarp 16 % 5 ≠ oCopyKVS 0 k₀ % 5),
      ne_of_mod5 (by simp [oBar0_mod5, oCopyKVS_mod5] : oBar0 % 5 ≠ oCopyKVS 0 k₀ % 5),
      show oCopyQ0 ≠ oCopyKVS 0 k₀ from fun h => by unfold oCopyQ0 oCopyKVS copyObjId at h; omega,
      show oCopyW0 ≠ oCopyKVS 0 k₀ from fun h => by unfold oCopyW0 oCopyKVS copyObjId at h; omega,
      ne_of_mod5 (by simp [oQFull_mod5, oCopyKVS_mod5] : oQFull 0 % 5 ≠ oCopyKVS 0 k₀ % 5),
      false_and, ↓reduceIte, listContribSum_flatMap, Nat.zero_add, Nat.add_zero]
    have hiter : ∀ k ∈ List.range T, listContribSum (tma0Iter T qCh true k) (oCopyKVS 0 k₀) 0 = if k = k₀ then 1 else 0 := by
      intro k _; unfold tma0Iter
      simp only [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil,
        actContribAmt,
        ne_of_mod5 (by simp [oWarp_mod5, oCopyKVS_mod5] : oWarp 16 % 5 ≠ oCopyKVS 0 k₀ % 5),
        show oCopyKV 0 k ≠ oCopyKVS 0 k₀ from fun h => by unfold oCopyKV oCopyKVS copyObjId at h; omega,
        ne_of_mod5 (by simp [oKVFull_mod5, oCopyKVS_mod5] : oKVFull 0 (k % 3) % 5 ≠ oCopyKVS 0 k₀ % 5),
        false_and, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      have hqp : listContribSum (if prefQ qCh T k = true then
          ([(SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat (↑((qCount qCh k + 1) / 3) - 1)), (↑((qCount qCh k + 1) / 3) - 1 : ℤ), iterRank k + 10)] : List RAct) ++
          mkWarpSync 16 (6 + 2 * k + prefQCount qCh T k) (iterRank k + 15) ++
          [(SyncAct.contrib (oCopyQ k) 1, (0 : ℤ), iterRank k + 20), (SyncAct.contrib (oCopyW k) 1, (0 : ℤ), iterRank k + 23),
           (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 1, (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 28)] else []) (oCopyKVS 0 k₀) 0 = 0 := by
        split_ifs <;> simp [listContribSum_append, listContribSum_mkWarpSync, listContribSum_cons, listContribSum_nil, actContribAmt,
          ne_of_mod5 (by simp [oWarp_mod5, oCopyKVS_mod5] : oWarp 16 % 5 ≠ oCopyKVS 0 k₀ % 5),
          show oCopyQ k ≠ oCopyKVS 0 k₀ from fun h => by unfold oCopyQ oCopyKVS copyObjId at h; omega,
          show oCopyW k ≠ oCopyKVS 0 k₀ from fun h => by unfold oCopyW oCopyKVS copyObjId at h; omega,
          ne_of_mod5 (by simp [oQFull_mod5, oCopyKVS_mod5] : oQFull ((qCount qCh k + 1) % 3) % 5 ≠ oCopyKVS 0 k₀ % 5)]
      rw [hqp, Nat.zero_add]
      have hiff : oCopyKVS 0 k = oCopyKVS 0 k₀ ↔ k = k₀ := by
        constructor
        · intro h; exact (oCopyKVS_inj (by omega) (by omega) h).2
        · intro h; subst h; rfl
      simp [hiff]
    rw [listSum_map_congr hiter, listSum_range_ite_eq, if_pos hk₀]
  · rw [ht0_ne (by omega), show (544 : Nat) = 512 + 32 * 1 by rfl, htG_eq 1 (by omega) (by omega) rfl,
        show (576 : Nat) = 512 + 32 * 2 by rfl, htG_ne 2 (by omega) (by omega) (by omega),
        show (608 : Nat) = 512 + 32 * 3 by rfl, htG_ne 3 (by omega) (by omega) (by omega)]
  · rw [ht0_ne (by omega), show (544 : Nat) = 512 + 32 * 1 by rfl, htG_ne 1 (by omega) (by omega) (by omega),
        show (576 : Nat) = 512 + 32 * 2 by rfl, htG_eq 2 (by omega) (by omega) rfl,
        show (608 : Nat) = 512 + 32 * 3 by rfl, htG_ne 3 (by omega) (by omega) (by omega)]
  · rw [ht0_ne (by omega), show (544 : Nat) = 512 + 32 * 1 by rfl, htG_ne 1 (by omega) (by omega) (by omega),
        show (576 : Nat) = 512 + 32 * 2 by rfl, htG_ne 2 (by omega) (by omega) (by omega),
        show (608 : Nat) = 512 + 32 * 3 by rfl, htG_eq 3 (by omega) (by omega) rfl]

/-- `mqa_exact`: Every phase `J < phases o` receives exact total amount `mqaNeed o J`,
and phase `phases o` receives `0 < mqaNeed o (phases o)`. -/
theorem mqa_exact (T : Nat) (qCh : Nat → Bool) (hq0 : 0 < T → qCh 0 = true) :
    (mqaModel T qCh).Exact (mqaPlan T qCh) where
  need_pos := mqaNeed_pos
  contrib := fun o e hc => by
    obtain ⟨a, ha⟩ := SyncModel.contribObj?_eq.mp hc
    have hamt : (mqaModel T qCh).amount e = a := by simp [SyncModel.amount, ha]
    have hlt : e.2 < ((allThreadsR T qCh)[e.1.1]'e.1.2).length := by
      have := SyncModel.act_lt ha; simpa [mqaModel] using this
    set r := ((allThreadsR T qCh)[e.1.1]'e.1.2)[e.2]'hlt
    have hact : r.1 = .contrib o a := by
      simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at ha
      exact ha
    have hnum : (mqaPlan T qCh).num e = r.2.1 := by
      simp only [mqaPlan, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      rfl
    have hmem : (.contrib o a, r.2.1, r.2.2) ∈ (allThreadsR T qCh)[e.1.1]'e.1.2 := by
      rw [← hact]; exact List.getElem_mem hlt
    have ⟨hpos, hn0, hltP, _⟩ := mem_allThreadsR_contrib hq0 hmem
    rw [hamt, hnum]
    dsimp only [mqaPlan]
    exact ⟨hpos, hn0, by omega⟩
  rest := fun o => by
    set M := mqaModel T qCh
    set P := mqaPlan T qCh
    have hempty : M.events.filter (fun e => M.contribObj? e = some o ∧ P.num e = P.phases o) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e _ ⟨hc, hn⟩
      obtain ⟨a, ha⟩ := SyncModel.contribObj?_eq.mp hc
      have hlt : e.2 < ((allThreadsR T qCh)[e.1.1]'e.1.2).length := by
        have := SyncModel.act_lt ha; simpa [M, mqaModel] using this
      set r := ((allThreadsR T qCh)[e.1.1]'e.1.2)[e.2]'hlt
      have hact : r.1 = .contrib o a := by
        simp only [SyncModel.actAt, SyncModel.act, M, mqaModel, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at ha
        exact ha
      have hnum : P.num e = r.2.1 := by
        simp only [P, mqaPlan, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
        rfl
      have hmem : (.contrib o a, r.2.1, r.2.2) ∈ (allThreadsR T qCh)[e.1.1]'e.1.2 := by
        rw [← hact]; exact List.getElem_mem hlt
      have ⟨_, _, hltP, _⟩ := mem_allThreadsR_contrib hq0 hmem
      simp only [P, mqaPlan] at hn hnum
      omega
    rw [hempty, Finset.sum_empty]
    dsimp only [M, mqaModel]; exact mqaNeed_pos o _
  sum := fun o J hJ => by
    rw [mqa_sum_eq_listContribSum]
    have hpos : 0 < mqaPhases T qCh o := by dsimp [mqaPlan] at hJ; omega
    rcases mqaPhases_pos_cases T qCh hpos with
      rfl | ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨g, hg, s, hs, rfl⟩ | ⟨g, hg, s, hs, rfl⟩ |
      ⟨g, hg, k₀, hk₀, rfl⟩ | ⟨hT, rfl⟩ | ⟨hT, rfl⟩ | ⟨k₀, hk₀, hp₀, rfl⟩ | ⟨k₀, hk₀, hp₀, rfl⟩ |
      ⟨g, hg, k₀, hk₀, rfl⟩ | ⟨g, hg, k₀, hk₀, rfl⟩
    · have hJ0 : J = 0 := by dsimp [mqaPlan] at hJ; rw [mqaPhases_bar0] at hJ; omega
      subst hJ0; simp only [Nat.cast_zero]; rw [mqa_exact_bar0]; exact (mqaNeed_bar0 0).symm
    · rw [mqa_exact_warp T qCh hw hJ]; exact (mqaNeed_warp w J).symm
    · dsimp [mqaPlan] at hJ; rw [mqaPhases_qFull T qCh hs] at hJ
      rw [mqa_exact_qFull T qCh hs ((stagePhases_spec hs).mp hJ)]; exact (mqaNeed_qFull hs J).symm
    · dsimp [mqaPlan] at hJ; rw [mqaPhases_qEmpty T qCh hs] at hJ
      have hmLt : 3 * J + s + 1 < qCount qCh T := by have := (stagePhases_spec hs).mp hJ; omega
      rw [mqa_exact_qEmpty T qCh hs hmLt]; exact (mqaNeed_qEmpty hs J).symm
    · dsimp [mqaPlan] at hJ; rw [mqaPhases_kvFull T qCh hg hs] at hJ
      rw [mqa_exact_kvFull T qCh hg hs ((stagePhases_spec hs).mp hJ)]; exact (mqaNeed_kvFull hg hs J).symm
    · dsimp [mqaPlan] at hJ; rw [mqaPhases_kvEmpty T qCh hg hs] at hJ
      rw [mqa_exact_kvEmpty T qCh hg hs ((stagePhases_spec hs).mp hJ)]; exact (mqaNeed_kvEmpty hg hs J).symm
    · have hJ0 : J = 0 := by dsimp [mqaPlan] at hJ; rw [mqaPhases_wg T qCh hg hk₀] at hJ; omega
      subst hJ0; simp only [Nat.cast_zero]; rw [mqa_exact_wg T qCh hg hk₀]; exact (mqaNeed_wg g k₀ 0).symm
    · have hJ0 : J = 0 := by dsimp [mqaPlan] at hJ; rw [mqaPhases_copyQ0 hT] at hJ; omega
      subst hJ0; simp only [Nat.cast_zero]; rw [mqa_exact_copyQ0 hT qCh]; exact (mqaNeed_copy oCopyQ0_mod5 0).symm
    · have hJ0 : J = 0 := by dsimp [mqaPlan] at hJ; rw [mqaPhases_copyW0 hT] at hJ; omega
      subst hJ0; simp only [Nat.cast_zero]; rw [mqa_exact_copyW0 hT qCh]; exact (mqaNeed_copy oCopyW0_mod5 0).symm
    · have hJ0 : J = 0 := by dsimp [mqaPlan] at hJ; rw [mqaPhases_copyQ qCh hk₀ hp₀] at hJ; omega
      subst hJ0; simp only [Nat.cast_zero]; rw [mqa_exact_copyQ qCh hk₀ hp₀]; exact (mqaNeed_copy (oCopyQ_mod5 k₀) 0).symm
    · have hJ0 : J = 0 := by dsimp [mqaPlan] at hJ; rw [mqaPhases_copyW qCh hk₀ hp₀] at hJ; omega
      subst hJ0; simp only [Nat.cast_zero]; rw [mqa_exact_copyW qCh hk₀ hp₀]; exact (mqaNeed_copy (oCopyW_mod5 k₀) 0).symm
    · have hJ0 : J = 0 := by dsimp [mqaPlan] at hJ; rw [mqaPhases_copyKV qCh hg hk₀] at hJ; omega
      subst hJ0; simp only [Nat.cast_zero]; rw [mqa_exact_copyKV qCh hg hk₀]; exact (mqaNeed_copy (oCopyKV_mod5 g k₀) 0).symm
    · have hJ0 : J = 0 := by dsimp [mqaPlan] at hJ; rw [mqaPhases_copyKVS qCh hg hk₀] at hJ; omega
      subst hJ0; simp only [Nat.cast_zero]; rw [mqa_exact_copyKVS qCh hg hk₀]; exact (mqaNeed_copy (oCopyKVS_mod5 g k₀) 0).symm

/-! ## 9. `WellNumbered`, `NoEarlyArrival`, and `NoLapping` -/

private theorem listContribSum_pos_of_mem {xs : List RAct} {o a rk : Nat} {n : ℤ}
    (ha : 0 < a) (hmem : (.contrib o a, n, rk) ∈ xs) : 0 < listContribSum xs o n := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    rw [listContribSum_cons]
    rcases List.mem_cons.mp hmem with rfl | hr
    · simp only [actContribAmt, and_self, ↓reduceIte]; omega
    · have := ih hr; omega

private theorem listSum_zero_at {xs : List Nat} {f : Nat → Nat} {x : Nat}
    (hz : (xs.map f).sum = 0) (hx : x ∈ xs) : f x = 0 := by
  induction xs with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.map_cons, List.sum_cons] at hz
    rcases List.mem_cons.mp hx with rfl | hr
    · omega
    · exact ih (by omega) hr

private def ctaFin (T : Nat) (qCh : Nat → Bool) (tid : Nat) (htid : tid < 640) :
    Fin (allThreadsR T qCh).size :=
  ⟨tid, Nat.lt_of_lt_of_le htid (size_allThreadsR_ge T qCh)⟩

private theorem before_of_prog_lt {N : Nat} {M : SyncModel N} {P : SyncPlan N}
    {t : Fin N} {i j : Nat} (hij : i < j) (hj : j < (M.prog t).length) :
    M.Before P (t, i) (t, j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro ts hts
    have hstep : ts (t, j) < ts (t, j + 1) := hts _ _ (.prog hj)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact hstep
    · exact (ih hlt (by omega) ts hts).trans hstep

private theorem before_of_phase {N : Nat} {M : SyncModel N} {P : SyncPlan N}
    {o : Nat} {a b : SyncEv N}
    (ha : M.contribObj? a = some o) (hb : M.waitObj? b = some o) (hn : P.num a = P.num b) :
    M.Before P a b :=
  fun ts hts => hts a b (.phase ha hb hn)

private theorem before_trans {N : Nat} {M : SyncModel N} {P : SyncPlan N}
    {a b c : SyncEv N} (hab : M.Before P a b) (hbc : M.Before P b c) : M.Before P a c :=
  fun ts hts => (hab ts hts).trans (hbc ts hts)

private theorem lt_of_rank_lt {T : Nat} {qCh : Nat → Bool}
    {t : Fin (allThreadsR T qCh).size} {i j : Nat}
    (hi : i < ((allThreadsR T qCh)[t.1]'t.2).length)
    (hj : j < ((allThreadsR T qCh)[t.1]'t.2).length)
    (hr : (((allThreadsR T qCh)[t.1]'t.2)[i]'hi).2.2 <
          (((allThreadsR T qCh)[t.1]'t.2)[j]'hj).2.2) : i < j := by
  by_contra hle
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hji
  · exact Nat.lt_irrefl _ hr
  · have := allThreadsR_strictRanks T qCh t j i hji hi
    omega

private theorem before_of_rank_lt {T : Nat} {qCh : Nat → Bool}
    {t : Fin (allThreadsR T qCh).size} {i j : Nat}
    (hi : i < ((allThreadsR T qCh)[t.1]'t.2).length)
    (hj : j < ((allThreadsR T qCh)[t.1]'t.2).length)
    (hr : (((allThreadsR T qCh)[t.1]'t.2)[i]'hi).2.2 <
          (((allThreadsR T qCh)[t.1]'t.2)[j]'hj).2.2) :
    (mqaModel T qCh).Before (mqaPlan T qCh) (t, i) (t, j) :=
  before_of_prog_lt (lt_of_rank_lt hi hj hr) (by simpa [mqaModel] using hj)

private theorem before_of_rank_lt_eq {T : Nat} {qCh : Nat → Bool}
    {t₁ t₂ : Fin (allThreadsR T qCh).size} {i j : Nat}
    (ht : t₁ = t₂)
    (hi : i < ((allThreadsR T qCh)[t₁.1]'t₁.2).length)
    (hj : j < ((allThreadsR T qCh)[t₂.1]'t₂.2).length)
    (hr : (((allThreadsR T qCh)[t₁.1]'t₁.2)[i]'hi).2.2 <
          (((allThreadsR T qCh)[t₂.1]'t₂.2)[j]'hj).2.2) :
    (mqaModel T qCh).Before (mqaPlan T qCh) (t₁, i) (t₂, j) := by
  subst ht; exact before_of_rank_lt hi hj hr

private theorem exists_ev_of_mem {T : Nat} {qCh : Nat → Bool}
    {t : Fin (allThreadsR T qCh).size} {r : RAct}
    (hmem : r ∈ (allThreadsR T qCh)[t.1]'t.2) :
    ∃ (i : Nat) (hi : i < ((allThreadsR T qCh)[t.1]'t.2).length),
      ((allThreadsR T qCh)[t.1]'t.2)[i]'hi = r ∧
      (mqaModel T qCh).act t i = some r.1 ∧
      (mqaPlan T qCh).num (t, i) = r.2.1 := by
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨i, hi, heq, ?_, ?_⟩
  · simp [SyncModel.act, mqaModel, List.getElem?_eq_getElem hi, heq]
  · simp [mqaPlan, List.getElem?_eq_getElem hi, heq]

private theorem exists_cta_ev_of_mem {T : Nat} {qCh : Nat → Bool} {tid : Nat} (htid : tid < 640)
    {r : RAct} (hmem : r ∈ ctaProgR T qCh tid) :
    let t := ctaFin T qCh tid htid
    ∃ (i : Nat) (hi : i < ((allThreadsR T qCh)[t.1]'t.2).length),
      ((allThreadsR T qCh)[t.1]'t.2)[i]'hi = r ∧
      (mqaModel T qCh).act t i = some r.1 ∧
      (mqaPlan T qCh).num (t, i) = r.2.1 := by
  intro t
  have hmem' : r ∈ (allThreadsR T qCh)[t.1]'t.2 := by
    simpa [t, ctaFin, allThreadsR_cta htid] using hmem
  exact exists_ev_of_mem hmem'

private theorem contribObj?_of_act {N : Nat} {M : SyncModel N} {t : Fin N} {i o a : Nat}
    (h : M.act t i = some (.contrib o a)) : M.contribObj? (t, i) = some o := by
  simp [SyncModel.contribObj?, SyncModel.actAt, h]

private theorem waitObj?_of_waitParity {N : Nat} {M : SyncModel N} {t : Fin N} {i o p : Nat}
    (h : M.act t i = some (.waitParity o p)) : M.waitObj? (t, i) = some o := by
  simp [SyncModel.waitObj?, SyncModel.actAt, h]

private theorem waitObj?_of_waitRound {N : Nat} {M : SyncModel N} {t : Fin N} {i o : Nat}
    (h : M.act t i = some (.waitRound o)) : M.waitObj? (t, i) = some o := by
  simp [SyncModel.waitObj?, SyncModel.actAt, h]

/-! ### 9a. Structural `WellFormedRound` & `mqa_wellNumbered` -/

private def WellFormedRound (xs : List RAct) : Prop :=
  ∀ i o, (xs[i]?.map Prod.fst) = some (.waitRound o) →
    ∃ a, 0 < i ∧
      (xs[i - 1]?.map Prod.fst) = some (.contrib o a) ∧
      (xs[i - 1]?.map fun r => r.2.1) = (xs[i]?.map fun r => r.2.1)

private theorem wellFormedRound_nil : WellFormedRound [] := by
  intro i o h; simp at h

private theorem wellFormedRound_noWaitRound {xs : List RAct}
    (h : ∀ r ∈ xs, ∀ o, r.1 ≠ .waitRound o) : WellFormedRound xs := by
  intro i o hi
  cases hget : xs[i]? with
  | none => rw [hget] at hi; simp at hi
  | some r =>
    rw [hget] at hi; simp only [Option.map_some, Option.some.injEq] at hi
    exact absurd hi (h r (List.mem_of_getElem? hget) o)

private theorem wellFormedRound_pair (o a : Nat) (n : ℤ) (rk₁ rk₂ : Nat) :
    WellFormedRound [(.contrib o a, n, rk₁), (.waitRound o, n, rk₂)] := by
  intro i o' hi
  match i with
  | 0 => simp at hi
  | 1 => simp at hi; subst hi; exact ⟨a, by omega, rfl, rfl⟩
  | i + 2 => simp at hi

private theorem wellFormedRound_mkWarpSync (w r rk : Nat) : WellFormedRound (mkWarpSync w r rk) :=
  wellFormedRound_pair (oWarp w) 1 (r : ℤ) rk (rk + 1)

private theorem wellFormedRound_mkBar0 : WellFormedRound mkBar0 :=
  wellFormedRound_pair oBar0 1 0 100 101

private theorem wellFormedRound_append {xs ys : List RAct}
    (hx : WellFormedRound xs) (hy : WellFormedRound ys) : WellFormedRound (xs ++ ys) := by
  intro i o hi
  by_cases hlt : i < xs.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨a, hi0, hc, hn⟩ := hx i o hi
    refine ⟨a, hi0, ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega)]; exact hc
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hlt]; exact hn
  · have hge : xs.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    obtain ⟨a, hpos, hc, hn⟩ := hy (i - xs.length) o hi
    have hge1 : xs.length ≤ i - 1 := by omega
    have hsub : i - 1 - xs.length = i - xs.length - 1 := by omega
    refine ⟨a, by omega, ?_, ?_⟩
    · rw [List.getElem?_append_right hge1, hsub]; exact hc
    · rw [List.getElem?_append_right hge1, hsub, List.getElem?_append_right hge]; exact hn

private theorem wellFormedRound_flatMap {α : Type} {l : List α} {f : α → List RAct}
    (hf : ∀ x ∈ l, WellFormedRound (f x)) : WellFormedRound (l.flatMap f) := by
  induction l with
  | nil => exact wellFormedRound_nil
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact wellFormedRound_append (hf x (by simp)) (ih fun y hy => hf y (by simp [hy]))

private theorem allThreadsR_wellFormedRound (T : Nat) (qCh : Nat → Bool)
    (t : Fin (allThreadsR T qCh).size) : WellFormedRound ((allThreadsR T qCh)[t.1]'t.2) := by
  have hmem := allThreadsR_mem T qCh t
  rcases List.mem_append.mp hmem with hcta | hcp
  · rcases List.mem_map.mp hcta with ⟨tid, _, htidEq⟩
    rw [← htidEq]; unfold ctaProgR
    split_ifs
    · unfold mathProg
      refine wellFormedRound_append (wellFormedRound_append (wellFormedRound_append
        (wellFormedRound_append (wellFormedRound_mkWarpSync _ _ _) (wellFormedRound_mkWarpSync _ _ _))
        (wellFormedRound_mkWarpSync _ _ _)) wellFormedRound_mkBar0) (wellFormedRound_flatMap fun k _ => ?_)
      unfold mathIter
      refine wellFormedRound_append (wellFormedRound_append ?_ ?_)
        (wellFormedRound_append (wellFormedRound_append (wellFormedRound_append (wellFormedRound_append ?_
          (wellFormedRound_mkWarpSync _ _ _)) (wellFormedRound_mkWarpSync _ _ _))
          (wellFormedRound_mkWarpSync _ _ _)) (wellFormedRound_mkWarpSync _ _ _))
      · split_ifs
        · exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; subst hr; intro h; cases h)
        · exact wellFormedRound_nil
      · split_ifs
        · exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; subst hr; intro h; cases h)
        · exact wellFormedRound_nil
      · exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> intro h <;> cases h)
    · unfold tma0Prog
      refine wellFormedRound_append (wellFormedRound_append (wellFormedRound_append (wellFormedRound_append
        (wellFormedRound_append (wellFormedRound_append (wellFormedRound_mkWarpSync _ _ _)
          (wellFormedRound_mkWarpSync _ _ _)) (wellFormedRound_mkWarpSync _ _ _))
        (wellFormedRound_mkWarpSync _ _ _)) (wellFormedRound_mkWarpSync _ _ _)) wellFormedRound_mkBar0) ?_
      by_cases hT : 0 < T
      · simp only [hT, ↓reduceIte]
        refine wellFormedRound_append (wellFormedRound_append (wellFormedRound_mkWarpSync _ _ _) ?_)
          (wellFormedRound_flatMap fun k _ => ?_)
        · by_cases hL : (tid == 512) = true
          · simp only [hL, ↓reduceIte]
            exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; rcases hr with rfl | rfl | rfl <;> intro h <;> cases h)
          · simp only [hL, ↓reduceIte]; exact wellFormedRound_nil
        · unfold tma0Iter
          refine wellFormedRound_append ?_ (wellFormedRound_append (wellFormedRound_append (wellFormedRound_append
            (wellFormedRound_mkWarpSync _ _ _) ?_) (wellFormedRound_mkWarpSync _ _ _)) ?_)
          · by_cases hp : prefQ qCh T k = true
            · simp only [hp, ↓reduceIte]
              refine wellFormedRound_append (wellFormedRound_append ?_ (wellFormedRound_mkWarpSync _ _ _)) ?_
              · exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; subst hr; intro h; cases h)
              · by_cases hL : (tid == 512) = true
                · simp only [hL, ↓reduceIte]
                  exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; rcases hr with rfl | rfl | rfl <;> intro h <;> cases h)
                · simp only [hL, ↓reduceIte]; exact wellFormedRound_nil
            · simp only [hp, ↓reduceIte]; exact wellFormedRound_nil
          · exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; subst hr; intro h; cases h)
          · by_cases hL : (tid == 512) = true
            · simp only [hL, ↓reduceIte]
              exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; rcases hr with rfl | rfl | rfl <;> intro h <;> cases h)
            · simp only [hL, ↓reduceIte]; exact wellFormedRound_nil
      · simp only [hT, ↓reduceIte]; exact wellFormedRound_nil
    · unfold tmaGProg
      refine wellFormedRound_append (wellFormedRound_append (wellFormedRound_append (wellFormedRound_append
        (wellFormedRound_append (wellFormedRound_mkWarpSync _ _ _) (wellFormedRound_mkWarpSync _ _ _))
        (wellFormedRound_mkWarpSync _ _ _)) (wellFormedRound_mkWarpSync _ _ _)) wellFormedRound_mkBar0) ?_
      split_ifs
      · refine wellFormedRound_flatMap fun k _ => ?_
        unfold tmaGIter
        refine wellFormedRound_append ?_ (wellFormedRound_append (wellFormedRound_append (wellFormedRound_append
          (wellFormedRound_mkWarpSync _ _ _) ?_) (wellFormedRound_mkWarpSync _ _ _)) ?_)
        · split_ifs
          · exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; subst hr; intro h; cases h)
          · exact wellFormedRound_nil
        · exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; subst hr; intro h; cases h)
        · split_ifs
          · exact wellFormedRound_noWaitRound (by intro r hr o; simp at hr; rcases hr with rfl | rfl | rfl <;> intro h <;> cases h)
          · exact wellFormedRound_nil
      · exact wellFormedRound_nil
  · -- Copy threads have zero waitRound
    refine wellFormedRound_noWaitRound fun r hr o => ?_
    have hcp' : ∃ o₁ o₂ amt n rk, (allThreadsR T qCh)[t.1]'t.2 =
        [(.waitParity o₁ 0, 0, rk), (.contrib o₂ amt, n, rk + 1)] := by
      rcases List.mem_append.mp hcp with h123 | h3
      · rcases List.mem_append.mp h123 with h12 | h2
        · rcases List.mem_append.mp h12 with h0 | h1
          · unfold tma0Copies at h0; split_ifs at h0
            · rcases List.mem_append.mp h0 with hpre | hlp
              · simp at hpre; rcases hpre with he | he <;> exact ⟨_, _, _, _, _, he⟩
              · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
                rcases List.mem_append.mp hkm with hq | hkv
                · split_ifs at hq
                  · simp at hq; rcases hq with he | he <;> exact ⟨_, _, _, _, _, he⟩
                  · cases hq
                · simp at hkv; rcases hkv with he | he <;> exact ⟨_, _, _, _, _, he⟩
            · cases h0
          · unfold tmaGCopies at h1; split_ifs at h1
            · rcases List.mem_flatMap.mp h1 with ⟨k, _, hkm⟩
              simp at hkm; rcases hkm with he | he <;> exact ⟨_, _, _, _, _, he⟩
            · cases h1
        · unfold tmaGCopies at h2; split_ifs at h2
          · rcases List.mem_flatMap.mp h2 with ⟨k, _, hkm⟩
            simp at hkm; rcases hkm with he | he <;> exact ⟨_, _, _, _, _, he⟩
          · cases h2
      · unfold tmaGCopies at h3; split_ifs at h3
        · rcases List.mem_flatMap.mp h3 with ⟨k, _, hkm⟩
          simp at hkm; rcases hkm with he | he <;> exact ⟨_, _, _, _, _, he⟩
        · cases h3
    obtain ⟨_, _, _, _, _, heq⟩ := hcp'
    rw [heq] at hr; simp at hr; rcases hr with rfl | rfl <;> intro h <;> cases h

/-! ### 9b. Concrete Per-Role Membership Witness Lemmas -/

private theorem mem_math_qRel {T tid k : Nat} {qCh : Nat → Bool}
    (htid : tid < 512) (hk : k < T) (hqk : qCh k = true) (hpos : 0 < qCount qCh k) :
    (SyncAct.contrib (oQEmpty ((qCount qCh k - 1) % 3)) 1,
      (((qCount qCh k - 1) / 3 : Nat) : ℤ), iterRank k + 55) ∈ ctaProgR T qCh tid := by
  unfold ctaProgR; rw [if_pos htid]; unfold mathProg
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  unfold mathIter
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  simp [hqk, hpos]

private theorem mem_math_qWait {T tid k : Nat} {qCh : Nat → Bool}
    (htid : tid < 512) (hk : k < T) (hqk : qCh k = true) :
    (SyncAct.waitParity (oQFull (qCount qCh k % 3)) (parNat ((qCount qCh k / 3 : Nat) : ℤ)),
      ((qCount qCh k / 3 : Nat) : ℤ), iterRank k + 60) ∈ ctaProgR T qCh tid := by
  unfold ctaProgR; rw [if_pos htid]; unfold mathProg
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  unfold mathIter
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  simp [hqk]

private theorem mem_math_kvWait {T tid k : Nat} {qCh : Nat → Bool}
    (htid : tid < 512) (hk : k < T) :
    (SyncAct.waitParity (oKVFull (tid / 128) (k % 3)) (parNat ((k / 3 : Nat) : ℤ)),
      ((k / 3 : Nat) : ℤ), iterRank k + 65) ∈ ctaProgR T qCh tid := by
  unfold ctaProgR; rw [if_pos htid]; unfold mathProg
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  unfold mathIter
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by simp)))))

private theorem mem_math_kvRel {T tid k : Nat} {qCh : Nat → Bool}
    (htid : tid < 512) (hk : k < T) :
    (SyncAct.contrib (oKVEmpty (tid / 128) (k % 3)) 1,
      ((k / 3 : Nat) : ℤ), iterRank k + 80) ∈ ctaProgR T qCh tid := by
  unfold ctaProgR; rw [if_pos htid]; unfold mathProg
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  unfold mathIter
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (by simp)))))

private theorem mem_tma_qWait {T tid k : Nat} {qCh : Nat → Bool}
    (h512 : 512 ≤ tid) (h640 : tid < 640) (hk : k < T) (hp : prefQ qCh T k = true) :
    (SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3)) (parNat ((((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1)),
      ((((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1), iterRank k + 10) ∈ ctaProgR T qCh tid := by
  have hT : 0 < T := by omega
  unfold ctaProgR; rw [if_neg (by omega)]
  by_cases h544 : tid < 544
  · rw [if_pos h544]; unfold tma0Prog
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
    unfold tma0Iter; refine List.mem_append_left _ ?_; rw [if_pos hp]
    exact List.mem_append_left _ (List.mem_append_left _ (by simp))
  · rw [if_neg h544]; unfold tmaGProg
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    unfold tmaGIter; refine List.mem_append_left _ ?_; rw [if_pos hp]; simp

private theorem mem_tma512_qFull {T k : Nat} {qCh : Nat → Bool}
    (hk : k < T) (hp : prefQ qCh T k = true) :
    (SyncAct.contrib (oQFull ((qCount qCh k + 1) % 3)) 1,
      (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k + 28) ∈ ctaProgR T qCh 512 := by
  have hT : 0 < T := by omega
  unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
  unfold tma0Prog; refine List.mem_append_right _ ?_; rw [if_pos hT]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  unfold tma0Iter; refine List.mem_append_left _ ?_; rw [if_pos hp]
  exact List.mem_append_right _ (by simp)

private theorem mem_tma512_copyQ {T k : Nat} {qCh : Nat → Bool}
    (hk : k < T) (hp : prefQ qCh T k = true) :
    (SyncAct.contrib (oCopyQ k) 1, 0, iterRank k + 20) ∈ ctaProgR T qCh 512 := by
  have hT : 0 < T := by omega
  unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
  unfold tma0Prog; refine List.mem_append_right _ ?_; rw [if_pos hT]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  unfold tma0Iter; refine List.mem_append_left _ ?_; rw [if_pos hp]
  exact List.mem_append_right _ (by simp)

private theorem mem_tma512_copyW {T k : Nat} {qCh : Nat → Bool}
    (hk : k < T) (hp : prefQ qCh T k = true) :
    (SyncAct.contrib (oCopyW k) 1, 0, iterRank k + 23) ∈ ctaProgR T qCh 512 := by
  have hT : 0 < T := by omega
  unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega), show (512 == 512) = true by rfl]
  unfold tma0Prog; refine List.mem_append_right _ ?_; rw [if_pos hT]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
  unfold tma0Iter; refine List.mem_append_left _ ?_; rw [if_pos hp]
  exact List.mem_append_right _ (by simp)

private theorem mem_tma_kvWait {T g tid k : Nat} {qCh : Nat → Bool}
    (hg : g < 4) (hlo : 512 + 32 * g ≤ tid) (hhi : tid < 512 + 32 * (g + 1)) (hk : k < T) :
    (SyncAct.waitParity (oKVEmpty g (k % 3)) (parNat (((k / 3 : Nat) : ℤ) - 1)),
      (((k / 3 : Nat) : ℤ) - 1), iterRank k + 35) ∈ ctaProgR T qCh tid := by
  have hT : 0 < T := by omega
  unfold ctaProgR; rw [if_neg (by omega)]
  by_cases hg0 : g = 0
  · subst hg0; rw [if_pos (by omega)]; unfold tma0Prog
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
    unfold tma0Iter
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
  · rw [if_neg (by omega), show (tid - 512) / 32 = g by omega]; unfold tmaGProg
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    unfold tmaGIter
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))

private theorem mem_tmaLeader_kvFull {T g k : Nat} {qCh : Nat → Bool} (hg : g < 4) (hk : k < T) :
    (SyncAct.contrib (oKVFull g (k % 3)) 1, ((k / 3 : Nat) : ℤ), iterRank k + 52) ∈
      ctaProgR T qCh (512 + 32 * g) := by
  have hT : 0 < T := by omega
  unfold ctaProgR; rw [if_neg (by omega)]
  by_cases hg0 : g = 0
  · subst hg0; rw [if_pos (by omega), show (512 + 32 * 0 == 512) = true by rfl]; unfold tma0Prog
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
    unfold tma0Iter; exact List.mem_append_right _ (List.mem_append_right _ (by simp))
  · rw [if_neg (by omega), show (512 + 32 * g - 512) / 32 = g by omega,
        show ((512 + 32 * g) % 32 == 0) = true by simp]; unfold tmaGProg
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    unfold tmaGIter; exact List.mem_append_right _ (List.mem_append_right _ (by simp))

private theorem mem_tmaLeader_copyKV {T g k : Nat} {qCh : Nat → Bool} (hg : g < 4) (hk : k < T) :
    (SyncAct.contrib (oCopyKV g k) 1, 0, iterRank k + 45) ∈ ctaProgR T qCh (512 + 32 * g) := by
  have hT : 0 < T := by omega
  unfold ctaProgR; rw [if_neg (by omega)]
  by_cases hg0 : g = 0
  · subst hg0; rw [if_pos (by omega), show (512 + 32 * 0 == 512) = true by rfl]; unfold tma0Prog
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
    unfold tma0Iter; exact List.mem_append_right _ (List.mem_append_right _ (by simp))
  · rw [if_neg (by omega), show (512 + 32 * g - 512) / 32 = g by omega,
        show ((512 + 32 * g) % 32 == 0) = true by simp]; unfold tmaGProg
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    unfold tmaGIter; exact List.mem_append_right _ (List.mem_append_right _ (by simp))

private theorem mem_tmaLeader_copyKVS {T g k : Nat} {qCh : Nat → Bool} (hg : g < 4) (hk : k < T) :
    (SyncAct.contrib (oCopyKVS g k) 1, 0, iterRank k + 48) ∈ ctaProgR T qCh (512 + 32 * g) := by
  have hT : 0 < T := by omega
  unfold ctaProgR; rw [if_neg (by omega)]
  by_cases hg0 : g = 0
  · subst hg0; rw [if_pos (by omega), show (512 + 32 * 0 == 512) = true by rfl]; unfold tma0Prog
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
    unfold tma0Iter; exact List.mem_append_right _ (List.mem_append_right _ (by simp))
  · rw [if_neg (by omega), show (512 + 32 * g - 512) / 32 = g by omega,
        show ((512 + 32 * g) % 32 == 0) = true by simp]; unfold tmaGProg
    refine List.mem_append_right _ ?_; rw [if_pos hT]
    refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    unfold tmaGIter; exact List.mem_append_right _ (List.mem_append_right _ (by simp))

/-- Warp sync round `wMid` (rank `+30/+31`) and `wMid+1` (rank `+40/+41`) on any lane of TMA warp `16 + g`. -/
private def tmaWarpMid (T : Nat) (qCh : Nat → Bool) (g k : Nat) : Nat :=
  if g = 0 then 6 + 2 * k + prefQCount qCh T k + if prefQ qCh T k then 1 else 0 else 4 + 2 * k

private theorem mem_tma_warpMid {T g tid k : Nat} {qCh : Nat → Bool}
    (hg : g < 4) (hlo : 512 + 32 * g ≤ tid) (hhi : tid < 512 + 32 * (g + 1)) (hk : k < T) :
    (SyncAct.contrib (oWarp (16 + g)) 1, (tmaWarpMid T qCh g k : ℤ), iterRank k + 30) ∈ ctaProgR T qCh tid ∧
    (SyncAct.waitRound (oWarp (16 + g)), (tmaWarpMid T qCh g k : ℤ), iterRank k + 31) ∈ ctaProgR T qCh tid := by
  have hT : 0 < T := by omega
  unfold ctaProgR tmaWarpMid; rw [if_neg (by omega)]
  by_cases hg0 : g = 0
  · subst hg0; rw [if_pos (by omega), if_pos rfl]; unfold tma0Prog
    constructor <;> (
      refine List.mem_append_right _ ?_; rw [if_pos hT]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
      unfold tma0Iter mkWarpSync
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp)))))
  · rw [if_neg (by omega), if_neg hg0, show (tid - 512) / 32 = g by omega]; unfold tmaGProg
    constructor <;> (
      refine List.mem_append_right _ ?_; rw [if_pos hT]
      refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
      unfold tmaGIter mkWarpSync
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp)))))

private theorem mem_tma_warpPost {T g tid k : Nat} {qCh : Nat → Bool}
    (hg : g < 4) (hlo : 512 + 32 * g ≤ tid) (hhi : tid < 512 + 32 * (g + 1)) (hk : k < T) :
    (SyncAct.contrib (oWarp (16 + g)) 1, ((tmaWarpMid T qCh g k + 1 : Nat) : ℤ), iterRank k + 40) ∈ ctaProgR T qCh tid ∧
    (SyncAct.waitRound (oWarp (16 + g)), ((tmaWarpMid T qCh g k + 1 : Nat) : ℤ), iterRank k + 41) ∈ ctaProgR T qCh tid := by
  have hT : 0 < T := by omega
  unfold ctaProgR tmaWarpMid; rw [if_neg (by omega)]
  by_cases hg0 : g = 0
  · subst hg0; rw [if_pos (by omega), if_pos rfl]; unfold tma0Prog
    constructor <;> (
      refine List.mem_append_right _ ?_; rw [if_pos hT]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)
      unfold tma0Iter mkWarpSync
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
  · rw [if_neg (by omega), if_neg hg0, show (tid - 512) / 32 = g by omega]; unfold tmaGProg
    constructor <;> (
      refine List.mem_append_right _ ?_; rw [if_pos hT]
      refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
      unfold tmaGIter mkWarpSync
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))

/-- Every round `r ∈ [6, 6 + 2*n + prefQCount qCh T n)` is covered by some iteration `k < n` of warp 16. -/
private theorem tma0_warp_round_exists (qCh : Nat → Bool) (T : Nat) :
    ∀ n r, 6 ≤ r → r < 6 + 2 * n + prefQCount qCh T n →
      ∃ k < n,
        let wb := 6 + 2 * k + prefQCount qCh T k
        let wm := wb + if prefQ qCh T k then 1 else 0
        (prefQ qCh T k = true ∧ r = wb) ∨ r = wm ∨ r = wm + 1 := by
  intro n
  induction n with
  | zero => intro r h6 hlt; simp [prefQCount] at hlt; omega
  | succ n ih =>
    intro r h6 hlt
    simp only [prefQCount] at hlt
    by_cases hprev : r < 6 + 2 * n + prefQCount qCh T n
    · obtain ⟨k, hk, hcov⟩ := ih r h6 hprev
      exact ⟨k, by omega, hcov⟩
    · refine ⟨n, by omega, ?_⟩
      dsimp only
      by_cases hp : prefQ qCh T n = true
      · simp only [hp, ↓reduceIte, true_and] at hlt ⊢; omega
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, false_and, false_or] at hlt ⊢; omega

/-- Every CTA thread in warp `w < 20` performs both `contrib (oWarp w) 1` (at `warpRank w r`)
and `waitRound (oWarp w)` (at `warpRank w r + 1`) for every round `r < mqaPhases T qCh (oWarp w)`. -/
private theorem mem_cta_warp_both {T w tid r : Nat} {qCh : Nat → Bool}
    (hw : w < 20) (htid : tid < 640) (hwEq : tid / 32 = w)
    (hr : r < mqaPhases T qCh (oWarp w)) :
    (SyncAct.contrib (oWarp w) 1, (r : ℤ), warpRank T qCh w r) ∈ ctaProgR T qCh tid ∧
    (SyncAct.waitRound (oWarp w), (r : ℤ), warpRank T qCh w r + 1) ∈ ctaProgR T qCh tid := by
  rw [mqaPhases_warp] at hr
  have hmk : ∀ (rk : Nat) (xs : List RAct), mkWarpSync w r rk ⊆ xs → warpRank T qCh w r = rk →
      (SyncAct.contrib (oWarp w) 1, (r : ℤ), warpRank T qCh w r) ∈ xs ∧
      (SyncAct.waitRound (oWarp w), (r : ℤ), warpRank T qCh w r + 1) ∈ xs := by
    intro rk xs hsub hrk; rw [hrk]; unfold mkWarpSync at hsub
    exact ⟨hsub (by simp), hsub (by simp)⟩
  by_cases hw16 : w < 16
  · simp only [hw16, ↓reduceIte] at hr
    unfold ctaProgR; rw [if_pos (by omega), hwEq]; unfold mathProg
    by_cases hr3 : r < 3
    · interval_cases r
      · refine hmk 10 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))) ?_
        unfold warpRank; simp [hw16]
      · refine hmk 20 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) ?_
        unfold warpRank; simp [hw16]
      · refine hmk 30 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) ?_
        unfold warpRank; simp [hw16]
    · set k := (r - 3) / 4
      set d := (r - 3) % 4
      have hk : k < T := by omega
      have hd : d < 4 := by omega
      have hrEq : r = 3 + 4 * k + d := by omega
      have hwr : warpRank T qCh w r = iterRank k + 82 + 2 * d := by
        rw [hrEq]; exact warpRank_math_iter hw16 hd
      have hsub : mkWarpSync w r (iterRank k + 82 + 2 * d) ⊆ (List.range T).flatMap (mathIter qCh (tid / 128) w) := by
        intro x hx
        refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
        unfold mathIter; rw [hrEq] at hx
        interval_cases d
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx))
        · exact List.mem_append_right _ (List.mem_append_right _ hx)
      exact hmk _ _ (fun x hx => List.mem_append_right _ (hsub hx)) hwr
  · by_cases hwEq16 : w = 16
    · subst hwEq16
      simp only [show ¬(16 < 16) by omega, beq_self_eq_true, ↓reduceIte] at hr
      unfold ctaProgR; rw [if_neg (by omega), if_pos (by omega)]; unfold tma0Prog
      by_cases hr5 : r < 5
      · interval_cases r
        · exact hmk 10 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))))) (by unfold warpRank; simp)
        · exact hmk 20 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))))) (by unfold warpRank; simp)
        · exact hmk 30 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))) (by unfold warpRank; simp)
        · exact hmk 40 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) (by unfold warpRank; simp)
        · exact hmk 50 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) (by unfold warpRank; simp)
      · have hT : 0 < T := by by_contra hc; simp [hc] at hr; omega
        simp only [hT, ↓reduceIte] at hr ⊢
        by_cases hr5eq : r = 5
        · subst hr5eq
          exact hmk 110 _ (fun x hx => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hx))) (by unfold warpRank; simp)
        · have hpc : prefQCount qCh T T = qCount qCh T - 1 := by
            have := prefQCount_eq_min (qCh := qCh) (T := T) T (Nat.le_refl T); omega
          obtain ⟨k, hk, hcov⟩ := tma0_warp_round_exists qCh T T r (by omega) (by rw [hpc]; omega)
          have hwr := warpRank_tma0_iter (T := T) (qCh := qCh) hk
          rcases hcov with ⟨hp, rfl⟩ | rfl | rfl
          · refine hmk (iterRank k + 15) _ (fun x hx => List.mem_append_right _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))) (hwr.1 hp)
            unfold tma0Iter; refine List.mem_append_left _ ?_; rw [if_pos hp]
            exact List.mem_append_left _ (List.mem_append_right _ hx)
          · refine hmk (iterRank k + 30) _ (fun x hx => List.mem_append_right _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))) hwr.2.1
            unfold tma0Iter
            exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
          · refine hmk (iterRank k + 40) _ (fun x hx => List.mem_append_right _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩))) hwr.2.2
            unfold tma0Iter
            exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx))
    · have hg1 : 1 ≤ w - 16 := by omega
      have hwG : 16 + (w - 16) = w := by omega
      simp only [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega, Bool.false_eq_true, hw, ↓reduceIte] at hr
      unfold ctaProgR; rw [if_neg (by omega), if_neg (by omega), show (tid - 512) / 32 = w - 16 by omega]
      unfold tmaGProg; rw [hwG]
      by_cases hr4 : r < 4
      · interval_cases r
        · exact hmk 10 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))) (by unfold warpRank; simp [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega])
        · exact hmk 20 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))))) (by unfold warpRank; simp [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega])
        · exact hmk 30 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) (by unfold warpRank; simp [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega])
        · exact hmk 40 _ (fun x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) (by unfold warpRank; simp [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega])
      · have hT : 0 < T := by by_contra hc; simp [hc] at hr; omega
        simp only [hT, ↓reduceIte] at hr ⊢
        set k := (r - 4) / 2
        set d := (r - 4) % 2
        have hk : k < T := by omega
        have hd : d < 2 := by omega
        have hrEq : r = 4 + 2 * k + d := by omega
        have hwr : warpRank T qCh w r = iterRank k + if d = 0 then 30 else 40 := by
          rw [← hwG, hrEq]; exact warpRank_tmaG_iter hg1 hd
        refine hmk _ _ (fun x hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩)) hwr
        unfold tmaGIter; rw [hwG]; rw [hrEq] at hx
        interval_cases d
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
        · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx))

/-- Consecutive rounds of any warp `w < 20` satisfy `warpRank w r + 1 < warpRank w (r + 1)`. -/
private theorem warpRank_step {T w r : Nat} {qCh : Nat → Bool} (hw : w < 20)
    (hr1 : r + 1 < mqaPhases T qCh (oWarp w)) :
    warpRank T qCh w r + 1 < warpRank T qCh w (r + 1) := by
  rw [mqaPhases_warp] at hr1
  by_cases hw16 : w < 16
  · simp only [hw16, ↓reduceIte] at hr1
    by_cases hr3 : r < 3
    · interval_cases r <;> unfold warpRank <;> simp [hw16, iterRank]
    · unfold warpRank
      simp only [hw16, ↓reduceIte, show ¬(r = 0) by omega, show ¬(r = 1) by omega, show ¬(r = 2) by omega,
        show ¬(r + 1 = 0) by omega, show ¬(r + 1 = 1) by omega, show ¬(r + 1 = 2) by omega,
        beq_iff_eq, iterRank]
      omega
  · by_cases hwEq16 : w = 16
    · subst hwEq16
      simp only [show ¬(16 < 16) by omega, beq_self_eq_true, ↓reduceIte] at hr1
      by_cases hr5 : r < 5
      · interval_cases r <;> unfold warpRank <;> simp
      · have hT : 0 < T := by by_contra hc; simp [hc] at hr1; omega
        simp only [hT, ↓reduceIte] at hr1
        have hpc : prefQCount qCh T T = qCount qCh T - 1 := by
          have := prefQCount_eq_min (qCh := qCh) (T := T) T (Nat.le_refl T); omega
        obtain ⟨k₂, hk₂, hcov₂⟩ := tma0_warp_round_exists qCh T T (r + 1) (by omega) (by rw [hpc]; omega)
        have hwr₂ := warpRank_tma0_iter (T := T) (qCh := qCh) hk₂
        dsimp only at hcov₂
        have hr2_ge : iterRank k₂ + 15 ≤ warpRank T qCh 16 (r + 1) := by
          rcases hcov₂ with ⟨hp, heq⟩ | heq | heq
          · rw [heq, hwr₂.1 hp]
          · rw [heq, hwr₂.2.1]; omega
          · rw [heq, hwr₂.2.2]; omega
        by_cases hr5eq : r = 5
        · subst hr5eq
          have h5 : warpRank T qCh 16 5 = 110 := by unfold warpRank; simp
          unfold iterRank at hr2_ge; omega
        · obtain ⟨k₁, hk₁, hcov₁⟩ := tma0_warp_round_exists qCh T T r (by omega) (by rw [hpc]; omega)
          have hwr₁ := warpRank_tma0_iter (T := T) (qCh := qCh) hk₁
          dsimp only at hcov₁
          by_cases hkEq : k₁ = k₂
          · subst hkEq
            rcases hwr₁ with ⟨h1, h2, h3⟩
            rcases hcov₁ with ⟨hp₁, heq₁⟩ | heq₁ | heq₁ <;> rcases hcov₂ with ⟨hp₂, heq₂⟩ | heq₂ | heq₂
            · omega
            · have h2' : warpRank T qCh 16 (6 + 2 * k₁ + prefQCount qCh T k₁ + 1) = iterRank k₁ + 30 := by
                simpa [hp₁] using h2
              rw [heq₁, h1 hp₁, h2']; omega
            · simp only [hp₁, ↓reduceIte] at heq₂; omega
            · omega
            · omega
            · rw [heq₁, h2, h3]; omega
            all_goals omega
          · have hk12 : k₁ < k₂ := by
              by_contra hle
              have hk21 : k₂ < k₁ := by omega
              have hmono : prefQCount qCh T (k₂ + 1) ≤ prefQCount qCh T k₁ := prefQCount_mono qCh T hk21
              have hstep : prefQCount qCh T (k₂ + 1) = prefQCount qCh T k₂ + if prefQ qCh T k₂ then 1 else 0 := rfl
              rcases hcov₁ with ⟨_, h1⟩ | h1 | h1 <;> rcases hcov₂ with ⟨_, h2⟩ | h2 | h2 <;>
                split_ifs at hstep h1 h2 <;> omega
            have hr1_le : warpRank T qCh 16 r ≤ iterRank k₁ + 40 := by
              rcases hcov₁ with ⟨hp, heq⟩ | heq | heq
              · rw [heq, hwr₁.1 hp]; omega
              · rw [heq, hwr₁.2.1]; omega
              · rw [heq, hwr₁.2.2]
            unfold iterRank at hr1_le hr2_ge; omega
    · simp only [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega, Bool.false_eq_true, hw, ↓reduceIte] at hr1
      by_cases hr4 : r < 4
      · interval_cases r <;> unfold warpRank <;>
          simp [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega, iterRank]
      · unfold warpRank
        simp only [show ¬(w < 16) by omega, show (w == 16) = false by simp; omega, Bool.false_eq_true, ↓reduceIte,
          show ¬(r = 0) by omega, show ¬(r = 1) by omega, show ¬(r = 2) by omega, show ¬(r = 3) by omega,
          show ¬(r + 1 = 0) by omega, show ¬(r + 1 = 1) by omega, show ¬(r + 1 = 2) by omega, show ¬(r + 1 = 3) by omega,
          beq_iff_eq, iterRank]
        split_ifs <;> omega

/-- `mqa_wellNumbered`: Every `waitParity` has exact parity `num % 2` and a prior same-thread wait
when `num > 0`; every `waitRound` immediately follows its matching `contrib` with equal phase. -/
theorem mqa_wellNumbered (T : Nat) (qCh : Nat → Bool) (hq0 : 0 < T → qCh 0 = true) :
    (mqaModel T qCh).WellNumbered (mqaPlan T qCh) where
  round := fun t i o ha => by
    have hwf := allThreadsR_wellFormedRound T qCh t
    have hi : (((allThreadsR T qCh)[t.1]'t.2)[i]?.map Prod.fst) = some (.waitRound o) := by
      simpa [SyncModel.act, mqaModel, List.getElem?_map] using ha
    obtain ⟨a, hi0, hc, hn⟩ := hwf i o hi
    refine ⟨a, hi0, ?_, ?_⟩
    · simpa [SyncModel.act, mqaModel, List.getElem?_map] using hc
    · simp only [mqaPlan, hn]
  parity := fun t i o p ha => by
    have hlt : i < ((allThreadsR T qCh)[t.1]'t.2).length := by
      have := SyncModel.act_lt ha; simpa [mqaModel] using this
    set r := ((allThreadsR T qCh)[t.1]'t.2)[i]'hlt
    have hact : r.1 = .waitParity o p := by
      simp only [SyncModel.act, mqaModel, List.getElem?_map, List.getElem?_eq_getElem hlt,
        Option.map_some, Option.some.injEq] at ha
      exact ha
    have hnum : (mqaPlan T qCh).num (t, i) = r.2.1 := by
      simp only [mqaPlan, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]; rfl
    have hmem : (.waitParity o p, r.2.1, r.2.2) ∈ (allThreadsR T qCh)[t.1]'t.2 := by
      rw [← hact]; exact List.getElem_mem hlt
    rw [hnum]
    have htmem := allThreadsR_mem T qCh t
    rcases List.mem_append.mp htmem with hcta | hcp
    · rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
      have htid : tid < 640 := List.mem_range.mp htidR
      have htEq : (allThreadsR T qCh)[t.1]'t.2 = ctaProgR T qCh tid := htidEq.symm
      rw [htEq] at hmem
      unfold ctaProgR at hmem
      split_ifs at hmem with h512 h544
      · -- mathProg
        unfold mathProg mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
        rcases hmem with ((((h0 | h1) | h2) | hb0) | hlp)
        · simp at h0
        · simp at h1
        · simp at h2
        · simp at hb0
        · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
          have hk : k < T := List.mem_range.mp hkR
          unfold mathIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
          rcases hkm with (hrel | hqw) | (((((htl | hw0) | hw1) | hw2) | hw3))
          · split_ifs at hrel <;> simp at hrel
          · split_ifs at hqw with hqk
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                SyncAct.waitParity.injEq] at hqw
              rcases hqw with ⟨⟨rfl, rfl⟩, hnEq, hrkEq⟩
              rw [hnEq]; refine ⟨parNat_cast _, ?_⟩
              by_cases h0 : qCount qCh k < 3
              · left; omega
              · right
                have hm3 : qCount qCh k - 3 < qCount qCh T := by
                  have := qCount_lt_of_qCh hk hqk; omega
                set k' := qIterOf qCh T (qCount qCh k - 3)
                obtain ⟨hk', hqk', hck'⟩ := qIterOf_spec hm3
                change qCount qCh k' = qCount qCh k - 3 at hck'
                have hkk' : k' < k := by
                  have := qIterOf_strictMono (T := T) (qCh := qCh) (m₁ := qCount qCh k - 3)
                    (m₂ := qCount qCh k) (by omega) (qCount_lt_of_qCh hk hqk)
                  rwa [qIterOf_eq_of hk hqk rfl] at this
                have hmem' : (SyncAct.waitParity (oQFull (qCount qCh k % 3)) (parNat ((qCount qCh k' / 3 : Nat) : ℤ)),
                    ((qCount qCh k' / 3 : Nat) : ℤ), iterRank k' + 60) ∈ (allThreadsR T qCh)[t.1]'t.2 := by
                  rw [htEq, show qCount qCh k % 3 = qCount qCh k' % 3 by omega]
                  exact mem_math_qWait h512 hk' hqk'
                obtain ⟨i', hi', hget', hact', hnum'⟩ := exists_ev_of_mem hmem'
                have hiLt : i' < i := lt_of_rank_lt hi' hlt (by
                  rw [hget']; dsimp; rw [hrkEq]; unfold iterRank; omega)
                exact ⟨i', hiLt, _, hact', by rw [hnum']; dsimp; omega⟩
            · cases hqw
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
              SyncAct.waitParity.injEq, reduceCtorEq, false_and, false_or] at htl
            rcases htl with ⟨⟨rfl, rfl⟩, hnEq, hrkEq⟩ | ⟨⟨rfl, rfl⟩, hnEq, hrkEq⟩
            · rw [hnEq]; refine ⟨parNat_cast _, ?_⟩
              by_cases h0 : k < 3
              · left; omega
              · right
                have hmem' : (SyncAct.waitParity (oKVFull (tid / 128) (k % 3)) (parNat (((k - 3) / 3 : Nat) : ℤ)),
                    (((k - 3) / 3 : Nat) : ℤ), iterRank (k - 3) + 65) ∈ (allThreadsR T qCh)[t.1]'t.2 := by
                  rw [htEq, show k % 3 = (k - 3) % 3 by omega]
                  exact mem_math_kvWait h512 (by omega)
                obtain ⟨i', hi', hget', hact', hnum'⟩ := exists_ev_of_mem hmem'
                have hiLt : i' < i := lt_of_rank_lt hi' hlt (by
                  rw [hget']; dsimp; rw [hrkEq]; unfold iterRank; omega)
                exact ⟨i', hiLt, _, hact', by rw [hnum']; dsimp; omega⟩
            · rw [hnEq]; exact ⟨by decide, Or.inl (by omega)⟩
          all_goals simp at *
      · -- tma0Prog
        unfold tma0Prog mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
        rcases hmem with ((((((h0 | h1) | h2) | h3) | h4) | hb0) | htail)
        · simp at h0
        · simp at h1
        · simp at h2
        · simp at h3
        · simp at h4
        · simp at hb0
        · by_cases hT : 0 < T
          · simp only [hT, ↓reduceIte] at htail
            rcases List.mem_append.mp htail with hpeel | hlp
            · rcases List.mem_append.mp hpeel with h5 | hld0
              · simp at h5
              · by_cases hL : (tid == 512) = true <;> simp [hL] at hld0
            · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
              have hk : k < T := List.mem_range.mp hkR
              unfold tma0Iter mkWarpSync at hkm; simp only [List.mem_append] at hkm
              rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
              · by_cases hp : prefQ qCh T k = true
                · simp only [hp, ↓reduceIte, List.mem_append] at hqp
                  rcases hqp with (hwq | hws0) | hqld
                  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                      SyncAct.waitParity.injEq] at hwq
                    rcases hwq with ⟨⟨rfl, rfl⟩, hnEq, hrkEq⟩
                    rw [hnEq]; refine ⟨parNat_cast _, ?_⟩
                    by_cases h6 : qCount qCh k + 1 < 6
                    · left; omega
                    · right
                      simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp
                      set k' := qIterOf qCh T (qCount qCh k - 3)
                      obtain ⟨hk', hqk', hck'⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := qCount qCh k - 3) (by omega)
                      change k' < T at hk'; change qCh k' = true at hqk'; change qCount qCh k' = qCount qCh k - 3 at hck'
                      have hp' : prefQ qCh T k' = true := by simp [prefQ, hqk', hck']; omega
                      have hkk' : k' < k := by
                        have := qIterOf_strictMono (T := T) (qCh := qCh) (m₁ := qCount qCh k - 3)
                          (m₂ := qCount qCh k) (by omega) (by omega)
                        rwa [qIterOf_eq_of hk hp.1 rfl] at this
                      have hmem' : (SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3))
                          (parNat ((((qCount qCh k' + 1) / 3 : Nat) : ℤ) - 1)),
                          ((((qCount qCh k' + 1) / 3 : Nat) : ℤ) - 1), iterRank k' + 10) ∈ (allThreadsR T qCh)[t.1]'t.2 := by
                        rw [htEq, show (qCount qCh k + 1) % 3 = (qCount qCh k' + 1) % 3 by omega]
                        exact mem_tma_qWait (by omega) htid hk' hp'
                      obtain ⟨i', hi', hget', hact', hnum'⟩ := exists_ev_of_mem hmem'
                      have hiLt : i' < i := lt_of_rank_lt hi' hlt (by
                        rw [hget']; dsimp; rw [hrkEq]; unfold iterRank; omega)
                      exact ⟨i', hiLt, _, hact', by rw [hnum']; dsimp; omega⟩
                  · simp at hws0
                  · by_cases hL : (tid == 512) = true <;> simp [hL] at hqld
                · simp only [hp, ↓reduceIte] at hqp; cases hqp
              · simp at hws1
              · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                  SyncAct.waitParity.injEq] at hwe
                rcases hwe with ⟨⟨rfl, rfl⟩, hnEq, hrkEq⟩
                rw [hnEq]; refine ⟨parNat_cast _, ?_⟩
                by_cases h6 : k < 6
                · left; omega
                · right
                  have hmem' : (SyncAct.waitParity (oKVEmpty 0 (k % 3)) (parNat ((((k - 3) / 3 : Nat) : ℤ) - 1)),
                      ((((k - 3) / 3 : Nat) : ℤ) - 1), iterRank (k - 3) + 35) ∈ (allThreadsR T qCh)[t.1]'t.2 := by
                    rw [htEq, show k % 3 = (k - 3) % 3 by omega]
                    exact mem_tma_kvWait (g := 0) (by omega) (by omega) (by omega) (by omega)
                  obtain ⟨i', hi', hget', hact', hnum'⟩ := exists_ev_of_mem hmem'
                  have hiLt : i' < i := lt_of_rank_lt hi' hlt (by
                    rw [hget']; dsimp; rw [hrkEq]; unfold iterRank; omega)
                  exact ⟨i', hiLt, _, hact', by rw [hnum']; dsimp; omega⟩
              · simp at hws2
              · by_cases hL : (tid == 512) = true <;> simp [hL] at hldr
          · simp only [hT, ↓reduceIte] at htail; cases htail
      · -- tmaGProg
        set g := (tid - 512) / 32
        have hg4 : g < 4 := by omega
        unfold tmaGProg mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
        rcases hmem with (((((h0 | h1) | h2) | h3) | hb0) | htail)
        · simp at h0
        · simp at h1
        · simp at h2
        · simp at h3
        · simp at hb0
        · by_cases hT : 0 < T
          · simp only [hT, ↓reduceIte] at htail
            rcases List.mem_flatMap.mp htail with ⟨k, hkR, hkm⟩
            have hk : k < T := List.mem_range.mp hkR
            unfold tmaGIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
            rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
            · by_cases hp : prefQ qCh T k = true
              · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                  SyncAct.waitParity.injEq] at hqp
                rcases hqp with ⟨⟨rfl, rfl⟩, hnEq, hrkEq⟩
                rw [hnEq]; refine ⟨parNat_cast _, ?_⟩
                by_cases h6 : qCount qCh k + 1 < 6
                · left; omega
                · right
                  simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp
                  set k' := qIterOf qCh T (qCount qCh k - 3)
                  obtain ⟨hk', hqk', hck'⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := qCount qCh k - 3) (by omega)
                  change k' < T at hk'; change qCh k' = true at hqk'; change qCount qCh k' = qCount qCh k - 3 at hck'
                  have hp' : prefQ qCh T k' = true := by simp [prefQ, hqk', hck']; omega
                  have hkk' : k' < k := by
                    have := qIterOf_strictMono (T := T) (qCh := qCh) (m₁ := qCount qCh k - 3)
                      (m₂ := qCount qCh k) (by omega) (by omega)
                    rwa [qIterOf_eq_of hk hp.1 rfl] at this
                  have hmem' : (SyncAct.waitParity (oQEmpty ((qCount qCh k + 1) % 3))
                      (parNat ((((qCount qCh k' + 1) / 3 : Nat) : ℤ) - 1)),
                      ((((qCount qCh k' + 1) / 3 : Nat) : ℤ) - 1), iterRank k' + 10) ∈ (allThreadsR T qCh)[t.1]'t.2 := by
                    rw [htEq, show (qCount qCh k + 1) % 3 = (qCount qCh k' + 1) % 3 by omega]
                    exact mem_tma_qWait (by omega) htid hk' hp'
                  obtain ⟨i', hi', hget', hact', hnum'⟩ := exists_ev_of_mem hmem'
                  have hiLt : i' < i := lt_of_rank_lt hi' hlt (by
                    rw [hget']; dsimp; rw [hrkEq]; unfold iterRank; omega)
                  exact ⟨i', hiLt, _, hact', by rw [hnum']; dsimp; omega⟩
              · simp only [hp, ↓reduceIte] at hqp; cases hqp
            · simp at hws1
            · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                SyncAct.waitParity.injEq] at hwe
              rcases hwe with ⟨⟨rfl, rfl⟩, hnEq, hrkEq⟩
              rw [hnEq]; refine ⟨parNat_cast _, ?_⟩
              by_cases h6 : k < 6
              · left; omega
              · right
                have hmem' : (SyncAct.waitParity (oKVEmpty g (k % 3)) (parNat ((((k - 3) / 3 : Nat) : ℤ) - 1)),
                    ((((k - 3) / 3 : Nat) : ℤ) - 1), iterRank (k - 3) + 35) ∈ (allThreadsR T qCh)[t.1]'t.2 := by
                  rw [htEq, show k % 3 = (k - 3) % 3 by omega]
                  exact mem_tma_kvWait hg4 (by omega) (by omega) (by omega)
                obtain ⟨i', hi', hget', hact', hnum'⟩ := exists_ev_of_mem hmem'
                have hiLt : i' < i := lt_of_rank_lt hi' hlt (by
                  rw [hget']; dsimp; rw [hrkEq]; unfold iterRank; omega)
                exact ⟨i', hiLt, _, hact', by rw [hnum']; dsimp; omega⟩
            · simp at hws2
            · by_cases hL : (tid % 32 == 0) = true <;> simp [hL] at hldr
          · simp only [hT, ↓reduceIte] at htail; cases htail
    · -- Copy threads: every waitParity has p = 0 and n = 0
      have hcp' : ∃ o₁ o₂ amt n rk, (allThreadsR T qCh)[t.1]'t.2 =
          [(.waitParity o₁ 0, 0, rk), (.contrib o₂ amt, n, rk + 1)] := by
        rcases List.mem_append.mp hcp with h123 | h3
        · rcases List.mem_append.mp h123 with h12 | h2
          · rcases List.mem_append.mp h12 with h0 | h1
            · unfold tma0Copies at h0; split_ifs at h0
              · rcases List.mem_append.mp h0 with hpre | hlp
                · simp at hpre; rcases hpre with he | he <;> exact ⟨_, _, _, _, _, he⟩
                · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
                  rcases List.mem_append.mp hkm with hq | hkv
                  · split_ifs at hq
                    · simp at hq; rcases hq with he | he <;> exact ⟨_, _, _, _, _, he⟩
                    · cases hq
                  · simp at hkv; rcases hkv with he | he <;> exact ⟨_, _, _, _, _, he⟩
              · cases h0
            · unfold tmaGCopies at h1; split_ifs at h1
              · rcases List.mem_flatMap.mp h1 with ⟨k, _, hkm⟩
                simp at hkm; rcases hkm with he | he <;> exact ⟨_, _, _, _, _, he⟩
              · cases h1
          · unfold tmaGCopies at h2; split_ifs at h2
            · rcases List.mem_flatMap.mp h2 with ⟨k, _, hkm⟩
              simp at hkm; rcases hkm with he | he <;> exact ⟨_, _, _, _, _, he⟩
            · cases h2
        · unfold tmaGCopies at h3; split_ifs at h3
          · rcases List.mem_flatMap.mp h3 with ⟨k, _, hkm⟩
            simp at hkm; rcases hkm with he | he <;> exact ⟨_, _, _, _, _, he⟩
          · cases h3
      obtain ⟨_, _, _, _, _, heq⟩ := hcp'
      rw [heq] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        SyncAct.waitParity.injEq, reduceCtorEq, false_and, false_or] at hmem
      rcases hmem with ⟨⟨_, rfl⟩, hnEq, _⟩
      rw [hnEq]; exact ⟨by decide, Or.inl (by omega)⟩

/-! ### 9c. `mqa_noEarlyArrival` -/

/-- Exact provenance of any `contrib` event `y` on `oWarp w`, `oQFull s`, `oQEmpty s`, `oKVFull g s`, or `oKVEmpty g s`. -/
private theorem contrib_warp_thread {T w : Nat} {qCh : Nat → Bool}
    {y : SyncEv (allThreadsR T qCh).size} (hy : (mqaModel T qCh).contribObj? y = some (oWarp w)) :
    ∃ tid < 640, tid / 32 = w ∧ (allThreadsR T qCh)[y.1.1]'y.1.2 = ctaProgR T qCh tid := by
  obtain ⟨a, ha⟩ := SyncModel.contribObj?_eq.mp hy
  have hlt : y.2 < ((allThreadsR T qCh)[y.1.1]'y.1.2).length := by
    have := SyncModel.act_lt ha; simpa [mqaModel] using this
  set r := ((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlt
  have hact : r.1 = .contrib (oWarp w) a := by
    simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at ha; exact ha
  have hmem : (.contrib (oWarp w) a, r.2.1, r.2.2) ∈ (allThreadsR T qCh)[y.1.1]'y.1.2 := by
    rw [← hact]; exact List.getElem_mem hlt
  rcases List.mem_append.mp (allThreadsR_mem T qCh y.1) with hcta | hcp
  · rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
    have htid : tid < 640 := List.mem_range.mp htidR
    refine ⟨tid, htid, ?_, htidEq.symm⟩
    rw [← htidEq] at hmem; unfold ctaProgR at hmem
    split_ifs at hmem with h512 h544
    · unfold mathProg mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
      rcases hmem with ((((h0 | h1) | h2) | hb0) | hlp)
      · simp at h0; exact (oWarp_inj h0.1.1).symm
      · simp at h1; exact (oWarp_inj h1.1.1).symm
      · simp at h2; exact (oWarp_inj h2.1.1).symm
      · simp at hb0; exact absurd hb0.1.1 (ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5]))
      · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
        unfold mathIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
        rcases hkm with (hrel | hqw) | (((((htl | hw0) | hw1) | hw2) | hw3))
        · split_ifs at hrel
          · simp at hrel; exact absurd hrel.1.1 (ne_of_mod5 (by simp [oQEmpty_mod5, oWarp_mod5]))
          · cases hrel
        · split_ifs at hqw <;> simp at hqw
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            SyncAct.contrib.injEq, reduceCtorEq, false_and, false_or] at htl
          rcases htl with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩
          · exact absurd h (ne_of_mod5 (by simp [oWg_mod5, oWarp_mod5]))
          · exact absurd h (ne_of_mod5 (by simp [oKVEmpty_mod5, oWarp_mod5]))
        · simp at hw0; exact (oWarp_inj hw0.1.1).symm
        · simp at hw1; exact (oWarp_inj hw1.1.1).symm
        · simp at hw2; exact (oWarp_inj hw2.1.1).symm
        · simp at hw3; exact (oWarp_inj hw3.1.1).symm
    · have hw16 : tid / 32 = 16 := by omega
      unfold tma0Prog mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
      rcases hmem with ((((((h0 | h1) | h2) | h3) | h4) | hb0) | htail)
      · simp at h0; rw [hw16]; exact (oWarp_inj h0.1.1).symm
      · simp at h1; rw [hw16]; exact (oWarp_inj h1.1.1).symm
      · simp at h2; rw [hw16]; exact (oWarp_inj h2.1.1).symm
      · simp at h3; rw [hw16]; exact (oWarp_inj h3.1.1).symm
      · simp at h4; rw [hw16]; exact (oWarp_inj h4.1.1).symm
      · simp at hb0; exact absurd hb0.1.1 (ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5]))
      · by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte] at htail
          rcases List.mem_append.mp htail with hpeel | hlp
          · rcases List.mem_append.mp hpeel with h5 | hld0
            · simp at h5; rw [hw16]; exact (oWarp_inj h5.1.1).symm
            · by_cases hL : (tid == 512) = true
              · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                  SyncAct.contrib.injEq] at hld0
                rcases hld0 with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩
                · exact absurd h (ne_of_mod5 (by simp [oCopyQ0_mod5, oWarp_mod5]))
                · exact absurd h (ne_of_mod5 (by simp [oCopyW0_mod5, oWarp_mod5]))
                · exact absurd h (ne_of_mod5 (by simp [oQFull_mod5, oWarp_mod5]))
              · simp only [hL, ↓reduceIte] at hld0; cases hld0
          · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
            unfold tma0Iter mkWarpSync at hkm; simp only [List.mem_append] at hkm
            rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
            · by_cases hp : prefQ qCh T k = true
              · simp only [hp, ↓reduceIte, List.mem_append] at hqp
                rcases hqp with (hwq | hws0) | hqld
                · simp at hwq
                · simp at hws0; rw [hw16]; exact (oWarp_inj hws0.1.1).symm
                · by_cases hL : (tid == 512) = true
                  · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                      SyncAct.contrib.injEq] at hqld
                    rcases hqld with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩
                    · exact absurd h (ne_of_mod5 (by simp [oCopyQ_mod5, oWarp_mod5]))
                    · exact absurd h (ne_of_mod5 (by simp [oCopyW_mod5, oWarp_mod5]))
                    · exact absurd h (ne_of_mod5 (by simp [oQFull_mod5, oWarp_mod5]))
                  · simp only [hL, ↓reduceIte] at hqld; cases hqld
              · simp only [hp, ↓reduceIte] at hqp; cases hqp
            · simp at hws1; rw [hw16]; exact (oWarp_inj hws1.1.1).symm
            · simp at hwe
            · simp at hws2; rw [hw16]; exact (oWarp_inj hws2.1.1).symm
            · by_cases hL : (tid == 512) = true
              · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                  SyncAct.contrib.injEq] at hldr
                rcases hldr with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩
                · exact absurd h (ne_of_mod5 (by simp [oCopyKV_mod5, oWarp_mod5]))
                · exact absurd h (ne_of_mod5 (by simp [oCopyKVS_mod5, oWarp_mod5]))
                · exact absurd h (ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5]))
              · simp only [hL, ↓reduceIte] at hldr; cases hldr
        · simp only [hT, ↓reduceIte] at htail; cases htail
    · have hwG : tid / 32 = 16 + (tid - 512) / 32 := by omega
      unfold tmaGProg mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
      rcases hmem with (((((h0 | h1) | h2) | h3) | hb0) | htail)
      · simp at h0; rw [hwG]; exact (oWarp_inj h0.1.1).symm
      · simp at h1; rw [hwG]; exact (oWarp_inj h1.1.1).symm
      · simp at h2; rw [hwG]; exact (oWarp_inj h2.1.1).symm
      · simp at h3; rw [hwG]; exact (oWarp_inj h3.1.1).symm
      · simp at hb0; exact absurd hb0.1.1 (ne_of_mod5 (by simp [oBar0_mod5, oWarp_mod5]))
      · by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte] at htail
          rcases List.mem_flatMap.mp htail with ⟨k, _, hkm⟩
          unfold tmaGIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
          rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
          · split_ifs at hqp <;> simp at hqp
          · simp at hws1; rw [hwG]; exact (oWarp_inj hws1.1.1).symm
          · simp at hwe
          · simp at hws2; rw [hwG]; exact (oWarp_inj hws2.1.1).symm
          · by_cases hL : (tid % 32 == 0) = true
            · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                SyncAct.contrib.injEq] at hldr
              rcases hldr with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩
              · exact absurd h (ne_of_mod5 (by simp [oCopyKV_mod5, oWarp_mod5]))
              · exact absurd h (ne_of_mod5 (by simp [oCopyKVS_mod5, oWarp_mod5]))
              · exact absurd h (ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5]))
            · simp only [hL, ↓reduceIte] at hldr; cases hldr
        · simp only [hT, ↓reduceIte] at htail; cases htail
  · exfalso
    rcases List.mem_append.mp hcp with h123 | h3
    · rcases List.mem_append.mp h123 with h12 | h2
      · rcases List.mem_append.mp h12 with h0 | h1
        · unfold tma0Copies at h0; split_ifs at h0
          · rcases List.mem_append.mp h0 with hpre | hlp
            · simp at hpre; rcases hpre with he | he <;> rw [he] at hmem <;> simp at hmem <;>
                exact ne_of_mod5 (by simp [oQFull_mod5, oWarp_mod5]) hmem.1.1
            · rcases List.mem_flatMap.mp hlp with ⟨k, _, hkm⟩
              rcases List.mem_append.mp hkm with hq | hkv
              · split_ifs at hq
                · simp at hq; rcases hq with he | he <;> rw [he] at hmem <;> simp at hmem <;>
                    exact ne_of_mod5 (by simp [oQFull_mod5, oWarp_mod5]) hmem.1.1
                · cases hq
              · simp at hkv; rcases hkv with he | he <;> rw [he] at hmem <;> simp at hmem <;>
                  exact ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5]) hmem.1.1
          · cases h0
        · unfold tmaGCopies at h1; split_ifs at h1
          · rcases List.mem_flatMap.mp h1 with ⟨k, _, hkm⟩
            simp at hkm; rcases hkm with he | he <;> rw [he] at hmem <;> simp at hmem <;>
              exact ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5]) hmem.1.1
          · cases h1
      · unfold tmaGCopies at h2; split_ifs at h2
        · rcases List.mem_flatMap.mp h2 with ⟨k, _, hkm⟩
          simp at hkm; rcases hkm with he | he <;> rw [he] at hmem <;> simp at hmem <;>
            exact ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5]) hmem.1.1
        · cases h2
    · unfold tmaGCopies at h3; split_ifs at h3
      · rcases List.mem_flatMap.mp h3 with ⟨k, _, hkm⟩
        simp at hkm; rcases hkm with he | he <;> rw [he] at hmem <;> simp at hmem <;>
          exact ne_of_mod5 (by simp [oKVFull_mod5, oWarp_mod5]) hmem.1.1
      · cases h3

/-- Any `contrib` to `oQFull s` at phase `n ≥ 1` comes from `tma512` (after `wait oQEmpty` at `k_prev`)
or from a copy thread gated by `oCopyQ k_prev` / `oCopyW k_prev`. -/
private theorem tma512_qWait_before_qFull_contrib {T s n : Nat} {qCh : Nat → Bool}
    (hq0 : 0 < T → qCh 0 = true) (hs : s < 3) (hn1 : 1 ≤ n)
    {y : SyncEv (allThreadsR T qCh).size}
    (hy : (mqaModel T qCh).contribObj? y = some (oQFull s))
    (hny : (mqaPlan T qCh).num y = (n : ℤ)) :
    let m := 3 * n + s - 1
    ∃ (hmLt : m + 1 < qCount qCh T),
      let k := qIterOf qCh T m
      ∃ w512 : SyncEv (allThreadsR T qCh).size,
        (mqaModel T qCh).waitObj? w512 = some (oQEmpty s) ∧
        (mqaPlan T qCh).num w512 = (n : ℤ) - 1 ∧
        (mqaModel T qCh).Before (mqaPlan T qCh) w512 y := by
  obtain ⟨a, ha⟩ := SyncModel.contribObj?_eq.mp hy
  have hlt : y.2 < ((allThreadsR T qCh)[y.1.1]'y.1.2).length := by
    have := SyncModel.act_lt ha; simpa [mqaModel] using this
  set r := ((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlt
  have hact : r.1 = .contrib (oQFull s) a := by
    simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at ha; exact ha
  have hnum : r.2.1 = (n : ℤ) := by
    have : (mqaPlan T qCh).num y = r.2.1 := by
      simp only [mqaPlan, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]; rfl
    omega
  have hmem : (.contrib (oQFull s) a, (n : ℤ), r.2.2) ∈ (allThreadsR T qCh)[y.1.1]'y.1.2 := by
    rw [← hact, ← hnum]; exact List.getElem_mem hlt
  have ⟨_, _, hltP, _⟩ := mem_allThreadsR_contrib hq0 hmem
  rw [mqaPhases_qFull T qCh hs] at hltP
  have hm1Lt : 3 * n + s < qCount qCh T := (stagePhases_spec hs).mp (by omega)
  have hmLt : 3 * n + s - 1 + 1 < qCount qCh T := by omega
  set k := qIterOf qCh T (3 * n + s - 1)
  obtain ⟨hk, hqk, hck⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := 3 * n + s - 1) (by omega)
  change k < T at hk; change qCh k = true at hqk; change qCount qCh k = 3 * n + s - 1 at hck
  have hp : prefQ qCh T k = true := by simp [prefQ, hqk, hck]; omega
  have hwMem : (SyncAct.waitParity (oQEmpty s) (parNat ((n : ℤ) - 1)), (n : ℤ) - 1, iterRank k + 10) ∈
      ctaProgR T qCh 512 := by
    have h1 : (qCount qCh k + 1) % 3 = s := by omega
    have h2 : (((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1 = (n : ℤ) - 1 := by omega
    rw [← h1, ← h2]
    exact mem_tma_qWait (by omega) (by omega) hk hp
  obtain ⟨iw, hiw, hgetw, hactw, hnumw⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512) (by omega) hwMem
  refine ⟨hmLt, (ctaFin T qCh 512 (by omega), iw), waitObj?_of_waitParity hactw, hnumw, ?_⟩
  rcases List.mem_append.mp (allThreadsR_mem T qCh y.1) with hcta | hcp
  · -- y is on a CTA thread: must be tid = 512, same thread as w512!
    rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
    have htid : tid < 640 := List.mem_range.mp htidR
    have htid512 : tid = 512 ∧ r.2.2 = iterRank k + 28 := by
      have hapos : 0 < a := (mem_allThreadsR_contrib hq0 hmem).1
      rw [← htidEq] at hmem; unfold ctaProgR at hmem
      split_ifs at hmem with h512 h544
      · exfalso
        have hzero : listContribSum (mathProg T qCh (tid / 128) (tid / 32)) (oQFull s) (n : ℤ) = 0 :=
          mathProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
            (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
            (fun s' hs' h => by unfold oQEmpty oQFull mbarObjId at h; omega)
            (fun _ _ => ne_of_mod5 (by simp [oWg_mod5, oQFull_mod5]))
            (fun s' hs' h => by unfold oKVEmpty oQFull mbarObjId at h; omega)
        have hpos := listContribSum_pos_of_mem hapos hmem
        omega
      · unfold tma0Prog mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
        rcases hmem with ((((((h0 | h1) | h2) | h3) | h4) | hb0) | htail)
        · simp at h0; exact absurd h0.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
        · simp at h1; exact absurd h1.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
        · simp at h2; exact absurd h2.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
        · simp at h3; exact absurd h3.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
        · simp at h4; exact absurd h4.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
        · simp at hb0; exact absurd hb0.1.1 (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
        · by_cases hT : 0 < T
          · simp only [hT, ↓reduceIte] at htail
            rcases List.mem_append.mp htail with hpeel | hlp
            · rcases List.mem_append.mp hpeel with h5 | hld0
              · simp at h5; exact absurd h5.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
              · by_cases hL : (tid == 512) = true
                · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                    SyncAct.contrib.injEq] at hld0
                  rcases hld0 with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨_, hn0, _⟩
                  · exact absurd h (ne_of_mod5 (by simp [oCopyQ0_mod5, oQFull_mod5]))
                  · exact absurd h (ne_of_mod5 (by simp [oCopyW0_mod5, oQFull_mod5]))
                  · omega
                · simp only [hL, ↓reduceIte] at hld0; cases hld0
            · rcases List.mem_flatMap.mp hlp with ⟨k', hk'R, hkm⟩
              have hk' : k' < T := List.mem_range.mp hk'R
              unfold tma0Iter mkWarpSync at hkm; simp only [List.mem_append] at hkm
              rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
              · by_cases hp' : prefQ qCh T k' = true
                · simp only [hp', ↓reduceIte, List.mem_append] at hqp
                  rcases hqp with (hwq | hws0) | hqld
                  · simp at hwq
                  · simp at hws0; exact absurd hws0.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
                  · by_cases hL : (tid == 512) = true
                    · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                        SyncAct.contrib.injEq] at hqld
                      rcases hqld with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨hso, _⟩, hno, hrko⟩
                      · exact absurd h (ne_of_mod5 (by simp [oCopyQ_mod5, oQFull_mod5]))
                      · exact absurd h (ne_of_mod5 (by simp [oCopyW_mod5, oQFull_mod5]))
                      · have hsEq : (qCount qCh k' + 1) % 3 = s := (oQFull_inj hso).symm
                        simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp'
                        have hk'Eq : k' = k := (qIterOf_eq_of hk' hp'.1 (by omega)).symm
                        exact ⟨beq_iff_eq.mp hL, by rw [hrko, hk'Eq]⟩
                    · simp only [hL, ↓reduceIte] at hqld; cases hqld
                · simp only [hp', ↓reduceIte] at hqp; cases hqp
              · simp at hws1; exact absurd hws1.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
              · simp at hwe
              · simp at hws2; exact absurd hws2.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
              · by_cases hL : (tid == 512) = true
                · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                    SyncAct.contrib.injEq] at hldr
                  rcases hldr with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩
                  · exact absurd h (ne_of_mod5 (by simp [oCopyKV_mod5, oQFull_mod5]))
                  · exact absurd h (ne_of_mod5 (by simp [oCopyKVS_mod5, oQFull_mod5]))
                  · exfalso; unfold oKVFull oQFull mbarObjId at h; omega
                · simp only [hL, ↓reduceIte] at hldr; cases hldr
          · simp only [hT, ↓reduceIte] at htail; cases htail
      · exfalso
        have hzero : listContribSum (tmaGProg T qCh ((tid - 512) / 32) (tid % 32 == 0)) (oQFull s) (n : ℤ) = 0 :=
          tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
            (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
            (fun _ _ => ne_of_mod5 (by simp [oCopyKV_mod5, oQFull_mod5]))
            (fun _ _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oQFull_mod5]))
            (fun s' hs' h => by unfold oKVFull oQFull mbarObjId at h; omega)
        have hpos := listContribSum_pos_of_mem hapos hmem
        omega
    have hy1 : y.1 = ctaFin T qCh 512 (by omega) := by
      apply Fin.ext; dsimp [ctaFin]
      by_cases hy640 : y.1.1 < 640
      · have hEq : ctaProgR T qCh y.1.1 = (allThreadsR T qCh)[y.1.1]'y.1.2 := (allThreadsR_cta hy640).symm
        by_contra hne
        have hz : listContribSum (ctaProgR T qCh y.1.1) (oQFull s) (n : ℤ) = 0 := by
          unfold ctaProgR
          split_ifs with h1 h2
          · exact mathProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
              (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
              (fun s' hs' h => by unfold oQEmpty oQFull mbarObjId at h; omega)
              (fun _ _ => ne_of_mod5 (by simp [oWg_mod5, oQFull_mod5]))
              (fun s' hs' h => by unfold oKVEmpty oQFull mbarObjId at h; omega)
          · have h0 := tma0_followers_sum_zero (T := T) (qCh := qCh) (o := oQFull s) (J := (n : ℤ))
              (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
              (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
            have hfl := listSum_zero_at h0 (List.mem_range.mpr (show y.1.1 - 513 < 31 by omega))
            have hidx : 512 + (1 + (y.1.1 - 513)) = y.1.1 := by omega
            rw [hidx] at hfl; unfold ctaProgR at hfl; rw [if_neg h1, if_pos h2] at hfl; exact hfl
          · exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oQFull_mod5]))
              (ne_of_mod5 (by simp [oWarp_mod5, oQFull_mod5]))
              (fun _ _ => ne_of_mod5 (by simp [oCopyKV_mod5, oQFull_mod5]))
              (fun _ _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oQFull_mod5]))
              (fun s' hs' h => by unfold oKVFull oQFull mbarObjId at h; omega)
        have hpos : 0 < listContribSum (ctaProgR T qCh y.1.1) (oQFull s) (n : ℤ) := by
          rw [hEq]; exact listContribSum_pos_of_mem (mem_allThreadsR_contrib hq0 hmem).1 hmem
        omega
      · exfalso
        -- Impossible: `allThreadsR[y.1]` has `oBar0` (length ≥ 8), while any `y.1.1 ≥ 640` is a 2-element copy thread!
        have hlen2 : ((allThreadsR T qCh)[y.1.1]'y.1.2).length = 2 := by
          have hget : (allThreadsR T qCh)[y.1.1]'y.1.2 ∈
              tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3 := by
            have hmemA : (allThreadsR T qCh)[y.1.1]'y.1.2 =
                ((List.range 640).map (ctaProgR T qCh) ++
                  (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3))[y.1.1]'(by simpa [allThreadsR] using y.1.2) := rfl
            rw [hmemA, List.getElem_append_right (by simp; omega)]
            exact List.getElem_mem _
          rcases List.mem_append.mp hget with h123 | h3
          · rcases List.mem_append.mp h123 with h12 | h2
            · rcases List.mem_append.mp h12 with h0 | h1
              · unfold tma0Copies at h0; split_ifs at h0
                · rcases List.mem_append.mp h0 with hpre | hlp
                  · simp at hpre; rcases hpre with he | he <;> simp [he]
                  · rcases List.mem_flatMap.mp hlp with ⟨_, _, hkm⟩
                    rcases List.mem_append.mp hkm with hq | hkv
                    · split_ifs at hq
                      · simp at hq; rcases hq with he | he <;> simp [he]
                      · cases hq
                    · simp at hkv; rcases hkv with he | he <;> simp [he]
                · cases h0
              · unfold tmaGCopies at h1; split_ifs at h1
                · rcases List.mem_flatMap.mp h1 with ⟨_, _, hkm⟩; simp at hkm; rcases hkm with he | he <;> simp [he]
                · cases h1
            · unfold tmaGCopies at h2; split_ifs at h2
              · rcases List.mem_flatMap.mp h2 with ⟨_, _, hkm⟩; simp at hkm; rcases hkm with he | he <;> simp [he]
              · cases h2
          · unfold tmaGCopies at h3; split_ifs at h3
            · rcases List.mem_flatMap.mp h3 with ⟨_, _, hkm⟩; simp at hkm; rcases hkm with he | he <;> simp [he]
            · cases h3
        rw [← htidEq, htid512.1] at hlen2
        unfold ctaProgR tma0Prog mkWarpSync mkBar0 at hlen2; simp at hlen2
    exact before_of_rank_lt_eq hy1.symm hiw hlt (by rw [hgetw]; dsimp only; exact by change iterRank k + 10 < r.2.2; rw [htid512.2]; omega)
  · -- y is on a copy thread in `tma0Copies`: gated by `oCopyQ k` or `oCopyW k`!
    have hcpInfo : ∃ oCp rk, (oCp = oCopyQ k ∨ oCp = oCopyW k) ∧
        (allThreadsR T qCh)[y.1.1]'y.1.2 = [(.waitParity oCp 0, 0, rk), (.contrib (oQFull s) a, (n : ℤ), rk + 1)] := by
      rcases List.mem_append.mp hcp with h123 | h3
      · rcases List.mem_append.mp h123 with h12 | h2
        · rcases List.mem_append.mp h12 with h0 | h1
          · unfold tma0Copies at h0; split_ifs at h0
            · rcases List.mem_append.mp h0 with hpre | hlp
              · simp at hpre; rcases hpre with he | he <;> (rw [he] at hmem; simp at hmem; omega)
              · rcases List.mem_flatMap.mp hlp with ⟨k', hk'R, hkm⟩
                have hk' : k' < T := List.mem_range.mp hk'R
                rcases List.mem_append.mp hkm with hq | hkv
                · by_cases hp' : prefQ qCh T k' = true
                  · simp only [hp', ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
                    rcases hq with he | he <;> (
                      rw [he] at hmem
                      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                        SyncAct.contrib.injEq, reduceCtorEq, false_and, false_or] at hmem
                      rcases hmem with ⟨⟨hso, rfl⟩, hno, _⟩
                      have hsEq : (qCount qCh k' + 1) % 3 = s := (oQFull_inj hso).symm
                      simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp'
                      have hk'Eq : k' = k := (qIterOf_eq_of hk' hp'.1 (by omega)).symm
                      subst hk'Eq
                      refine ⟨_, _, ?_, by rw [he, hsEq, hno]⟩
                      first | exact Or.inl rfl | exact Or.inr rfl)
                  · simp only [hp', ↓reduceIte] at hq; cases hq
                · simp at hkv
                  rcases hkv with he | he <;> (
                    rw [he] at hmem; simp at hmem
                    exfalso; unfold oKVFull oQFull mbarObjId at hmem; omega)
            · cases h0
          · unfold tmaGCopies at h1; split_ifs at h1
            · rcases List.mem_flatMap.mp h1 with ⟨_, _, hkm⟩
              simp at hkm
              rcases hkm with he | he <;> (
                rw [he] at hmem; simp at hmem
                exfalso; unfold oKVFull oQFull mbarObjId at hmem; omega)
            · cases h1
        · unfold tmaGCopies at h2; split_ifs at h2
          · rcases List.mem_flatMap.mp h2 with ⟨_, _, hkm⟩
            simp at hkm
            rcases hkm with he | he <;> (
              rw [he] at hmem; simp at hmem
              exfalso; unfold oKVFull oQFull mbarObjId at hmem; omega)
          · cases h2
      · unfold tmaGCopies at h3; split_ifs at h3
        · rcases List.mem_flatMap.mp h3 with ⟨_, _, hkm⟩
          simp at hkm
          rcases hkm with he | he <;> (
            rw [he] at hmem; simp at hmem
            exfalso; unfold oKVFull oQFull mbarObjId at hmem; omega)
        · cases h3
    obtain ⟨oCp, rk, hCpEq, hlist⟩ := hcpInfo
    have hy2 : y.2 = 1 := by
      have hlen : ((allThreadsR T qCh)[y.1.1]'y.1.2).length = 2 := by rw [hlist]; rfl
      by_cases h0 : y.2 = 0
      · exfalso; have : r = (.waitParity oCp 0, 0, rk) := by
          dsimp [r]; simp [h0, hlist]
        rw [this] at hact; cases hact
      · omega
    have hwCp_act : (mqaModel T qCh).act y.1 0 = some (.waitParity oCp 0) := by
      simp [SyncModel.act, mqaModel, hlist]
    have hwCp_num : (mqaPlan T qCh).num (y.1, 0) = 0 := by simp [mqaPlan, hlist]
    have hCp_before_y : (mqaModel T qCh).Before (mqaPlan T qCh) (y.1, 0) y := by
      rcases y with ⟨ty, iy⟩; dsimp only at hy2 hlt ⊢; subst hy2
      exact before_of_prog_lt (by omega) (by simpa [mqaModel] using hlt)
    rcases hCpEq with rfl | rfl
    · obtain ⟨ic, hic, hgetc, hactc, hnumc⟩ :=
        exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512) (by omega) (mem_tma512_copyQ hk hp)
      exact before_trans (before_of_rank_lt hiw hic (by rw [hgetw, hgetc]; dsimp; omega))
        (before_trans (before_of_phase (contribObj?_of_act hactc) (waitObj?_of_waitParity hwCp_act) (by rw [hnumc, hwCp_num]))
          hCp_before_y)
    · obtain ⟨ic, hic, hgetc, hactc, hnumc⟩ :=
        exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512) (by omega) (mem_tma512_copyW hk hp)
      exact before_trans (before_of_rank_lt hiw hic (by rw [hgetw, hgetc]; dsimp; omega))
        (before_trans (before_of_phase (contribObj?_of_act hactc) (waitObj?_of_waitParity hwCp_act) (by rw [hnumc, hwCp_num]))
          hCp_before_y)

/-- Any `contrib` to `oKVFull g s` at phase `n ≥ 1` comes from `tmaLeader g` (after `wait oKVEmpty` at `k = 3*n+s`)
or from a copy thread gated by `oCopyKV g k` / `oCopyKVS g k`. -/
private theorem tmaL_kvWait_before_kvFull_contrib {T g s n : Nat} {qCh : Nat → Bool}
    (hq0 : 0 < T → qCh 0 = true) (hg : g < 4) (hs : s < 3) (hn1 : 1 ≤ n)
    {y : SyncEv (allThreadsR T qCh).size}
    (hy : (mqaModel T qCh).contribObj? y = some (oKVFull g s))
    (hny : (mqaPlan T qCh).num y = (n : ℤ)) :
    ∃ (hkLt : 3 * n + s < T),
      ∃ wL : SyncEv (allThreadsR T qCh).size,
        (mqaModel T qCh).waitObj? wL = some (oKVEmpty g s) ∧
        (mqaPlan T qCh).num wL = (n : ℤ) - 1 ∧
        (mqaModel T qCh).Before (mqaPlan T qCh) wL y := by
  obtain ⟨a, ha⟩ := SyncModel.contribObj?_eq.mp hy
  have hlt : y.2 < ((allThreadsR T qCh)[y.1.1]'y.1.2).length := by
    have := SyncModel.act_lt ha; simpa [mqaModel] using this
  set r := ((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlt
  have hact : r.1 = .contrib (oKVFull g s) a := by
    simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at ha; exact ha
  have hnum : r.2.1 = (n : ℤ) := by
    have : (mqaPlan T qCh).num y = r.2.1 := by
      simp only [mqaPlan, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]; rfl
    omega
  have hmem : (.contrib (oKVFull g s) a, (n : ℤ), r.2.2) ∈ (allThreadsR T qCh)[y.1.1]'y.1.2 := by
    rw [← hact, ← hnum]; exact List.getElem_mem hlt
  have ⟨_, _, hltP, _⟩ := mem_allThreadsR_contrib hq0 hmem
  rw [mqaPhases_kvFull T qCh hg hs] at hltP
  have hkLt : 3 * n + s < T := (stagePhases_spec hs).mp (by omega)
  set k := 3 * n + s
  have hwMem : (SyncAct.waitParity (oKVEmpty g s) (parNat ((n : ℤ) - 1)), (n : ℤ) - 1, iterRank k + 35) ∈
      ctaProgR T qCh (512 + 32 * g) := by
    have h1 : k % 3 = s := by omega
    have h2 : ((k / 3 : Nat) : ℤ) - 1 = (n : ℤ) - 1 := by omega
    rw [← h1, ← h2]
    exact mem_tma_kvWait hg (by omega) (by omega) hkLt
  obtain ⟨iw, hiw, hgetw, hactw, hnumw⟩ :=
    exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) hwMem
  refine ⟨hkLt, (ctaFin T qCh (512 + 32 * g) (by omega), iw), waitObj?_of_waitParity hactw, hnumw, ?_⟩
  rcases List.mem_append.mp (allThreadsR_mem T qCh y.1) with hcta | hcp
  · rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
    have htid : tid < 640 := List.mem_range.mp htidR
    have htidL : tid = 512 + 32 * g ∧ r.2.2 = iterRank k + 52 := by
      have hapos : 0 < a := (mem_allThreadsR_contrib hq0 hmem).1
      rw [← htidEq] at hmem; unfold ctaProgR at hmem
      split_ifs at hmem with h512 h544
      · exfalso
        have hzero : listContribSum (mathProg T qCh (tid / 128) (tid / 32)) (oKVFull g s) (n : ℤ) = 0 :=
          mathProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
            (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
            (fun s' hs' h => by unfold oQEmpty oKVFull mbarObjId at h; omega)
            (fun _ _ => ne_of_mod5 (by simp [oWg_mod5, oKVFull_mod5]))
            (fun s' hs' h => by unfold oKVEmpty oKVFull mbarObjId at h; omega)
        have hpos := listContribSum_pos_of_mem hapos hmem
        omega
      · unfold tma0Prog mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
        rcases hmem with ((((((h0 | h1) | h2) | h3) | h4) | hb0) | htail)
        · simp at h0; exact absurd h0.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at h1; exact absurd h1.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at h2; exact absurd h2.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at h3; exact absurd h3.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at h4; exact absurd h4.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at hb0; exact absurd hb0.1.1 (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
        · by_cases hT : 0 < T
          · simp only [hT, ↓reduceIte] at htail
            rcases List.mem_append.mp htail with hpeel | hlp
            · rcases List.mem_append.mp hpeel with h5 | hld0
              · simp at h5; exact absurd h5.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
              · by_cases hL : (tid == 512) = true
                · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                    SyncAct.contrib.injEq] at hld0
                  rcases hld0 with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩
                  · exact absurd h (ne_of_mod5 (by simp [oCopyQ0_mod5, oKVFull_mod5]))
                  · exact absurd h (ne_of_mod5 (by simp [oCopyW0_mod5, oKVFull_mod5]))
                  · exfalso; unfold oQFull oKVFull mbarObjId at h; omega
                · simp only [hL, ↓reduceIte] at hld0; cases hld0
            · rcases List.mem_flatMap.mp hlp with ⟨k', hk'R, hkm⟩
              unfold tma0Iter mkWarpSync at hkm; simp only [List.mem_append] at hkm
              rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
              · by_cases hp' : prefQ qCh T k' = true
                · simp only [hp', ↓reduceIte, List.mem_append] at hqp
                  rcases hqp with (hwq | hws0) | hqld
                  · simp at hwq
                  · simp at hws0; exact absurd hws0.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
                  · by_cases hL : (tid == 512) = true
                    · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                        SyncAct.contrib.injEq] at hqld
                      rcases hqld with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩
                      · exact absurd h (ne_of_mod5 (by simp [oCopyQ_mod5, oKVFull_mod5]))
                      · exact absurd h (ne_of_mod5 (by simp [oCopyW_mod5, oKVFull_mod5]))
                      · exfalso; unfold oQFull oKVFull mbarObjId at h; omega
                    · simp only [hL, ↓reduceIte] at hqld; cases hqld
                · simp only [hp', ↓reduceIte] at hqp; cases hqp
              · simp at hws1; exact absurd hws1.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
              · simp at hwe
              · simp at hws2; exact absurd hws2.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
              · by_cases hL : (tid == 512) = true
                · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                    SyncAct.contrib.injEq] at hldr
                  rcases hldr with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨hkv, _⟩, hno, hrko⟩
                  · exact absurd h (ne_of_mod5 (by simp [oCopyKV_mod5, oKVFull_mod5]))
                  · exact absurd h (ne_of_mod5 (by simp [oCopyKVS_mod5, oKVFull_mod5]))
                  · obtain ⟨hg0, hsEq⟩ := oKVFull_inj hs (by omega) hkv
                    have htidEq' : tid = 512 := beq_iff_eq.mp hL
                    have hk'Eq : k' = k := by omega
                    exact ⟨by omega, by rw [hrko, hk'Eq]⟩
                · simp only [hL, ↓reduceIte] at hldr; cases hldr
          · simp only [hT, ↓reduceIte] at htail; cases htail
      · set g' := (tid - 512) / 32
        have hg'1 : 1 ≤ g' := by omega
        unfold tmaGProg mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
        rcases hmem with (((((h0 | h1) | h2) | h3) | hb0) | htail)
        · simp at h0; exact absurd h0.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at h1; exact absurd h1.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at h2; exact absurd h2.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at h3; exact absurd h3.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
        · simp at hb0; exact absurd hb0.1.1 (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
        · by_cases hT : 0 < T
          · simp only [hT, ↓reduceIte] at htail
            rcases List.mem_flatMap.mp htail with ⟨k', _, hkm⟩
            unfold tmaGIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
            rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
            · split_ifs at hqp <;> simp at hqp
            · simp at hws1; exact absurd hws1.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
            · simp at hwe
            · simp at hws2; exact absurd hws2.1.1 (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
            · by_cases hL : (tid % 32 == 0) = true
              · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                  SyncAct.contrib.injEq] at hldr
                rcases hldr with ⟨⟨h, _⟩, _, _⟩ | ⟨⟨h, _⟩, _, _⟩ | ⟨⟨hkv, _⟩, hno, hrko⟩
                · exact absurd h (ne_of_mod5 (by simp [oCopyKV_mod5, oKVFull_mod5]))
                · exact absurd h (ne_of_mod5 (by simp [oCopyKVS_mod5, oKVFull_mod5]))
                · obtain ⟨hgEq, hsEq⟩ := oKVFull_inj hs (by omega) hkv
                  have hmod : tid % 32 = 0 := beq_iff_eq.mp hL
                  have hk'Eq : k' = k := by omega
                  exact ⟨by omega, by rw [hrko, hk'Eq]⟩
              · simp only [hL, ↓reduceIte] at hldr; cases hldr
          · simp only [hT, ↓reduceIte] at htail; cases htail
    have hy1 : y.1 = ctaFin T qCh (512 + 32 * g) (by omega) := by
      apply Fin.ext; dsimp [ctaFin]
      by_cases hy640 : y.1.1 < 640
      · have hEq : ctaProgR T qCh y.1.1 = (allThreadsR T qCh)[y.1.1]'y.1.2 := (allThreadsR_cta hy640).symm
        by_contra hne
        have hz : listContribSum (ctaProgR T qCh y.1.1) (oKVFull g s) (n : ℤ) = 0 := by
          unfold ctaProgR
          split_ifs with h1 h2
          · exact mathProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
              (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
              (fun s' hs' h => by unfold oQEmpty oKVFull mbarObjId at h; omega)
              (fun _ _ => ne_of_mod5 (by simp [oWg_mod5, oKVFull_mod5]))
              (fun s' hs' h => by unfold oKVEmpty oKVFull mbarObjId at h; omega)
          · by_cases hy512 : y.1.1 = 512
            · have hgne : g ≠ 0 := by omega
              exact tma0Prog_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
                (ne_of_mod5 (by simp [oCopyQ0_mod5, oKVFull_mod5]))
                (ne_of_mod5 (by simp [oCopyW0_mod5, oKVFull_mod5]))
                (fun s' hs' h => by unfold oQFull oKVFull mbarObjId at h; omega)
                (fun _ _ => ne_of_mod5 (by simp [oCopyQ_mod5, oKVFull_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyW_mod5, oKVFull_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKV_mod5, oKVFull_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oKVFull_mod5]))
                (fun s' hs' h => hgne (oKVFull_inj hs' hs h).1.symm)
            · have h0 := tma0_followers_sum_zero (T := T) (qCh := qCh) (o := oKVFull g s) (J := (n : ℤ))
                (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
              have hfl := listSum_zero_at h0 (List.mem_range.mpr (show y.1.1 - 513 < 31 by omega))
              have hidx : 512 + (1 + (y.1.1 - 513)) = y.1.1 := by omega
              rw [hidx] at hfl; unfold ctaProgR at hfl; rw [if_neg h1, if_pos h2] at hfl; exact hfl
          · by_cases hgEq : (y.1.1 - 512) / 32 = g
            · have hmod : y.1.1 % 32 ≠ 0 := by omega
              have h0 := tmaG_followers_sum_zero (T := T) (qCh := qCh) (g := g) (o := oKVFull g s) (J := (n : ℤ))
                (by omega) hg (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
              have hfl := listSum_zero_at h0 (List.mem_range.mpr (show y.1.1 % 32 - 1 < 31 by omega))
              have hidx : 512 + 32 * g + (1 + (y.1.1 % 32 - 1)) = y.1.1 := by omega
              rw [hidx] at hfl; unfold ctaProgR at hfl; rw [if_neg h1, if_neg h2] at hfl; exact hfl
            · exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oKVFull_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oKVFull_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKV_mod5, oKVFull_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oKVFull_mod5]))
                (fun s' hs' h => hgEq (oKVFull_inj hs' hs h).1)
        have hpos : 0 < listContribSum (ctaProgR T qCh y.1.1) (oKVFull g s) (n : ℤ) := by
          rw [hEq]; exact listContribSum_pos_of_mem (mem_allThreadsR_contrib hq0 hmem).1 hmem
        omega
      · exfalso
        have hlen2 : ((allThreadsR T qCh)[y.1.1]'y.1.2).length = 2 := by
          have hget : (allThreadsR T qCh)[y.1.1]'y.1.2 ∈
              tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3 := by
            have hmemA : (allThreadsR T qCh)[y.1.1]'y.1.2 =
                ((List.range 640).map (ctaProgR T qCh) ++
                  (tma0Copies T qCh ++ tmaGCopies T 1 ++ tmaGCopies T 2 ++ tmaGCopies T 3))[y.1.1]'(by simpa [allThreadsR] using y.1.2) := rfl
            rw [hmemA, List.getElem_append_right (by simp; omega)]
            exact List.getElem_mem _
          rcases List.mem_append.mp hget with h123 | h3
          · rcases List.mem_append.mp h123 with h12 | h2
            · rcases List.mem_append.mp h12 with h0 | h1
              · unfold tma0Copies at h0; split_ifs at h0
                · rcases List.mem_append.mp h0 with hpre | hlp
                  · simp at hpre; rcases hpre with he | he <;> simp [he]
                  · rcases List.mem_flatMap.mp hlp with ⟨_, _, hkm⟩
                    rcases List.mem_append.mp hkm with hq | hkv
                    · split_ifs at hq
                      · simp at hq; rcases hq with he | he <;> simp [he]
                      · cases hq
                    · simp at hkv; rcases hkv with he | he <;> simp [he]
                · cases h0
              · unfold tmaGCopies at h1; split_ifs at h1
                · rcases List.mem_flatMap.mp h1 with ⟨_, _, hkm⟩; simp at hkm; rcases hkm with he | he <;> simp [he]
                · cases h1
            · unfold tmaGCopies at h2; split_ifs at h2
              · rcases List.mem_flatMap.mp h2 with ⟨_, _, hkm⟩; simp at hkm; rcases hkm with he | he <;> simp [he]
              · cases h2
          · unfold tmaGCopies at h3; split_ifs at h3
            · rcases List.mem_flatMap.mp h3 with ⟨_, _, hkm⟩; simp at hkm; rcases hkm with he | he <;> simp [he]
            · cases h3
        rw [← htidEq, htidL.1] at hlen2
        unfold ctaProgR at hlen2
        split_ifs at hlen2
        · omega
        · unfold tma0Prog mkWarpSync mkBar0 at hlen2; simp at hlen2
        · unfold tmaGProg mkWarpSync mkBar0 at hlen2; simp at hlen2
    exact before_of_rank_lt_eq hy1.symm hiw hlt (by rw [hgetw]; dsimp only; exact by change iterRank k + 35 < r.2.2; rw [htidL.2]; omega)
  · -- y is on a copy thread: gated by oCopyKV g k or oCopyKVS g k!
    have handleG : ∀ (g' : Nat), (allThreadsR T qCh)[y.1.1]'y.1.2 ∈ tmaGCopies T g' →
        ∃ oCp rk, (oCp = oCopyKV g k ∨ oCp = oCopyKVS g k) ∧
          (allThreadsR T qCh)[y.1.1]'y.1.2 = [(.waitParity oCp 0, 0, rk), (.contrib (oKVFull g s) a, (n : ℤ), rk + 1)] := by
      intro g' hgc; unfold tmaGCopies at hgc; split_ifs at hgc
      · rcases List.mem_flatMap.mp hgc with ⟨k', _, hkm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkm
        rcases hkm with he | he <;> (
          rw [he] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
            SyncAct.contrib.injEq, reduceCtorEq, false_and, false_or] at hmem
          rcases hmem with ⟨⟨hkv, rfl⟩, hno, _⟩
          obtain ⟨hgEq, hsEq⟩ := oKVFull_inj hs (by omega) hkv
          have hg'Eq : g' = g := hgEq.symm; subst hg'Eq
          have hk'Eq : k' = k := by omega
          subst hk'Eq
          refine ⟨_, _, ?_, by rw [he, hsEq.symm, hno]⟩
          first | exact Or.inl rfl | exact Or.inr rfl)
      · cases hgc
    have hcpInfo : ∃ oCp rk, (oCp = oCopyKV g k ∨ oCp = oCopyKVS g k) ∧
        (allThreadsR T qCh)[y.1.1]'y.1.2 = [(.waitParity oCp 0, 0, rk), (.contrib (oKVFull g s) a, (n : ℤ), rk + 1)] := by
      rcases List.mem_append.mp hcp with h123 | h3
      · rcases List.mem_append.mp h123 with h12 | h2
        · rcases List.mem_append.mp h12 with h0 | h1
          · unfold tma0Copies at h0; split_ifs at h0
            · rcases List.mem_append.mp h0 with hpre | hlp
              · simp at hpre
                rcases hpre with he | he <;> (
                  rw [he] at hmem; simp at hmem
                  exfalso; unfold oQFull oKVFull mbarObjId at hmem; omega)
              · rcases List.mem_flatMap.mp hlp with ⟨k', _, hkm⟩
                rcases List.mem_append.mp hkm with hq | hkv
                · split_ifs at hq
                  · simp at hq
                    rcases hq with he | he <;> (
                      rw [he] at hmem; simp at hmem
                      exfalso; unfold oQFull oKVFull mbarObjId at hmem; omega)
                  · cases hq
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
                  rcases hkv with he | he <;> (
                    rw [he] at hmem
                    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
                      SyncAct.contrib.injEq, reduceCtorEq, false_and, false_or] at hmem
                    rcases hmem with ⟨⟨hkv', rfl⟩, hno, _⟩
                    obtain ⟨hg0, hsEq⟩ := oKVFull_inj hs (by omega) hkv'
                    subst hg0
                    have hk'Eq : k' = k := by omega
                    subst hk'Eq
                    refine ⟨_, _, ?_, by rw [he, hsEq.symm, hno]⟩
                    first | exact Or.inl rfl | exact Or.inr rfl)
            · cases h0
          · exact handleG 1 h1
        · exact handleG 2 h2
      · exact handleG 3 h3
    obtain ⟨oCp, rk, hCpEq, hlist⟩ := hcpInfo
    have hy2 : y.2 = 1 := by
      have hlen : ((allThreadsR T qCh)[y.1.1]'y.1.2).length = 2 := by rw [hlist]; rfl
      by_cases h0 : y.2 = 0
      · exfalso; have : r = (.waitParity oCp 0, 0, rk) := by dsimp [r]; simp [h0, hlist]
        rw [this] at hact; cases hact
      · omega
    have hwCp_act : (mqaModel T qCh).act y.1 0 = some (.waitParity oCp 0) := by
      simp [SyncModel.act, mqaModel, hlist]
    have hwCp_num : (mqaPlan T qCh).num (y.1, 0) = 0 := by simp [mqaPlan, hlist]
    have hCp_before_y : (mqaModel T qCh).Before (mqaPlan T qCh) (y.1, 0) y := by
      rcases y with ⟨ty, iy⟩; dsimp only at hy2 hlt ⊢; subst hy2
      exact before_of_prog_lt (by omega) (by simpa [mqaModel] using hlt)
    rcases hCpEq with rfl | rfl
    · obtain ⟨ic, hic, hgetc, hactc, hnumc⟩ :=
        exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) (mem_tmaLeader_copyKV hg hkLt)
      exact before_trans (before_of_rank_lt hiw hic (by rw [hgetw, hgetc]; dsimp; omega))
        (before_trans (before_of_phase (contribObj?_of_act hactc) (waitObj?_of_waitParity hwCp_act) (by rw [hnumc, hwCp_num]))
          hCp_before_y)
    · obtain ⟨ic, hic, hgetc, hactc, hnumc⟩ :=
        exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) (mem_tmaLeader_copyKVS hg hkLt)
      exact before_trans (before_of_rank_lt hiw hic (by rw [hgetw, hgetc]; dsimp; omega))
        (before_trans (before_of_phase (contribObj?_of_act hactc) (waitObj?_of_waitParity hwCp_act) (by rw [hnumc, hwCp_num]))
          hCp_before_y)

/-- `mqa_noEarlyArrival`: No contribution to phase `n + 1` of any object can precede phase `n`. -/
theorem mqa_noEarlyArrival (T : Nat) (qCh : Nat → Bool) (hq0 : 0 < T → qCh 0 = true) :
    (mqaModel T qCh).NoEarlyArrival (mqaPlan T qCh) := by
  intro o x y hx hy hxy
  have get_contrib : ∀ e, (mqaModel T qCh).contribObj? e = some o →
      ∃ (a : Nat) (hlt : e.2 < ((allThreadsR T qCh)[e.1.1]'e.1.2).length),
        let r := ((allThreadsR T qCh)[e.1.1]'e.1.2)[e.2]'hlt
        r.1 = .contrib o a ∧ (mqaPlan T qCh).num e = r.2.1 ∧
        (.contrib o a, r.2.1, r.2.2) ∈ (allThreadsR T qCh)[e.1.1]'e.1.2 := by
    intro e he
    obtain ⟨a, ha⟩ := SyncModel.contribObj?_eq.mp he
    have hlt : e.2 < ((allThreadsR T qCh)[e.1.1]'e.1.2).length := by
      have := SyncModel.act_lt ha; simpa [mqaModel] using this
    set r := ((allThreadsR T qCh)[e.1.1]'e.1.2)[e.2]'hlt
    have hact : r.1 = .contrib o a := by
      simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at ha; exact ha
    have hnum : (mqaPlan T qCh).num e = r.2.1 := by
      simp only [mqaPlan, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]; rfl
    exact ⟨a, hlt, hact, hnum, by rw [← hact]; exact List.getElem_mem hlt⟩
  obtain ⟨ax, hltx, hactx, hnumx, hmemx⟩ := get_contrib x hx
  obtain ⟨ay, hlty, hacty, hnumy, hmemy⟩ := get_contrib y hy
  have ⟨_, hnx0, hnxP, hxCls⟩ := mem_allThreadsR_contrib hq0 hmemx
  have ⟨_, hny0, hnyP, hyCls⟩ := mem_allThreadsR_contrib hq0 hmemy
  set n : Nat := ((allThreadsR T qCh)[x.1.1]'x.1.2)[x.2].2.1.toNat
  have hnxEq : (mqaPlan T qCh).num x = (n : ℤ) := by rw [hnumx]; omega
  have hnyEq : (mqaPlan T qCh).num y = ((n + 1 : Nat) : ℤ) := by rw [hxy, hnxEq]; omega
  have hn1P : n + 1 < mqaPhases T qCh o := by omega
  rcases hxCls with ⟨rfl, _, _⟩ | ⟨w, hw, rfl, _⟩ | ⟨s, hs, rfl, _, _⟩ | ⟨s, hs, rfl, _, _⟩ |
    ⟨g, hg, s, hs, rfl, _, _⟩ | ⟨g, hg, s, hs, rfl, _, _⟩ | ⟨g, hg, k, hk, rfl, _, _⟩ |
    ⟨hT, rfl, _, _⟩ | ⟨hT, rfl, _, _⟩ | ⟨k, hk, hp, rfl, _, _⟩ | ⟨k, hk, hp, rfl, _, _⟩ |
    ⟨g, hg, k, hk, rfl, _, _⟩ | ⟨g, hg, k, hk, rfl, _, _⟩
  · rw [mqaPhases_bar0] at hn1P; omega
  · -- oWarp w: x --(oWarp w, n)--> y.1.waitRound(n) --(same thread y.1)--> y
    obtain ⟨tid, htid, hwEq, hlist⟩ := contrib_warp_thread hy
    have hwaitMem : (SyncAct.waitRound (oWarp w), (n : ℤ), warpRank T qCh w n + 1) ∈
        (allThreadsR T qCh)[y.1.1]'y.1.2 := by
      rw [hlist]; exact (mem_cta_warp_both hw htid hwEq (by omega)).2
    obtain ⟨iw, hiw, hgetw, hactw, hnumw⟩ := exists_ev_of_mem hwaitMem
    have hyrk : (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.2 = warpRank T qCh w (n + 1) := by
      rcases hyCls with ⟨he, _, _⟩ | ⟨w', _, he, hrk⟩ | ⟨s', _, he, _, _⟩ | ⟨s', _, he, _, _⟩ |
        ⟨g', _, s', _, he, _, _⟩ | ⟨g', _, s', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩ |
        ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ | ⟨k', _, _, he, _, _⟩ |
        ⟨g', _, k', _, he, _, _⟩ | ⟨g', _, k', _, he, _, _⟩
      · exfalso; exact ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5]) he
      · have := oWarp_inj he; subst this; rw [hrk]; congr 1; omega
      all_goals
        exfalso
        exact ne_of_mod5 (by simp [oWarp_mod5, oBar0_mod5, oQFull_mod5, oQEmpty_mod5, oKVFull_mod5,
          oKVEmpty_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5, oCopyQ_mod5, oCopyW_mod5,
          oCopyKV_mod5, oCopyKVS_mod5]) he
    have hstep := warpRank_step hw hn1P
    refine before_trans (before_of_phase hx (waitObj?_of_waitRound hactw) (by rw [hnxEq, hnumw])) ?_
    rcases y with ⟨ty, iy⟩; exact before_of_rank_lt hiw hlty (by rw [hgetw]; dsimp; rw [hyrk]; exact hstep)
  · -- oQFull s: x --(oQFull s, n)--> math0.wait(k_m) --> math0.qRel(k_{m+1}) --(oQEmpty s, n)--> tma512.wait(k_{m+2}) --> y
    obtain ⟨hmLt, w512, hw512, hnw512, hw512_y⟩ :=
      tma512_qWait_before_qFull_contrib hq0 hs (by omega : 1 ≤ n + 1) hy hnyEq
    set m := 3 * n + s
    obtain ⟨hk0, hq0', hc0⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := m) (by omega)
    obtain ⟨hk1, hq1', hc1⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := m + 1) (by omega)
    have h01 : qIterOf qCh T m < qIterOf qCh T (m + 1) := qIterOf_strictMono (by omega) (by omega)
    have hwM : (SyncAct.waitParity (oQFull s) (parNat (n : ℤ)), (n : ℤ), iterRank (qIterOf qCh T m) + 60) ∈
        ctaProgR T qCh 0 := by
      have h1 : qCount qCh (qIterOf qCh T m) % 3 = s := by omega
      have h2 : ((qCount qCh (qIterOf qCh T m) / 3 : Nat) : ℤ) = (n : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_math_qWait (by omega) hk0 hq0'
    have hcM : (SyncAct.contrib (oQEmpty s) 1, (n : ℤ), iterRank (qIterOf qCh T (m + 1)) + 55) ∈
        ctaProgR T qCh 0 := by
      have h1 : (qCount qCh (qIterOf qCh T (m + 1)) - 1) % 3 = s := by omega
      have h2 : (((qCount qCh (qIterOf qCh T (m + 1)) - 1) / 3 : Nat) : ℤ) = (n : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_math_qRel (by omega) hk1 hq1' (by omega)
    obtain ⟨iwM, hiwM, hgetwM, hactwM, hnumwM⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 0) (by omega) hwM
    obtain ⟨icM, hicM, hgetcM, hactcM, hnumcM⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 0) (by omega) hcM
    exact before_trans (before_of_phase hx (waitObj?_of_waitParity hactwM) (by rw [hnxEq, hnumwM]))
      (before_trans (before_of_rank_lt hiwM hicM (by rw [hgetwM, hgetcM]; dsimp; unfold iterRank; omega))
        (before_trans (before_of_phase (contribObj?_of_act hactcM) hw512 (by rw [hnumcM, hnw512]; dsimp; omega)) hw512_y))
  · -- oQEmpty s: x --(oQEmpty s, n)--> tma512.qWait(k_{m+2}) --> tma512.qFull(k_{m+2}) --(oQFull s, n+1)--> y.1.qWait(k_{m+3}) --> y
    rw [mqaPhases_qEmpty T qCh hs] at hn1P
    have hm4Lt : 3 * (n + 1) + s + 1 < qCount qCh T := by have := (stagePhases_spec hs).mp hn1P; omega
    set m := 3 * n + s
    obtain ⟨hk2, hq2, hc2⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := m + 2) (by omega)
    obtain ⟨hk3, hq3, hc3⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := m + 3) (by omega)
    have hp2 : prefQ qCh T (qIterOf qCh T (m + 2)) = true := by simp [prefQ, hq2, hc2]; omega
    have hw512 : (SyncAct.waitParity (oQEmpty s) (parNat (n : ℤ)), (n : ℤ), iterRank (qIterOf qCh T (m + 2)) + 10) ∈
        ctaProgR T qCh 512 := by
      have h1 : (qCount qCh (qIterOf qCh T (m + 2)) + 1) % 3 = s := by omega
      have h2 : (((qCount qCh (qIterOf qCh T (m + 2)) + 1) / 3 : Nat) : ℤ) - 1 = (n : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_tma_qWait (by omega) (by omega) hk2 hp2
    have hc512 : (SyncAct.contrib (oQFull s) 1, ((n + 1 : Nat) : ℤ), iterRank (qIterOf qCh T (m + 2)) + 28) ∈
        ctaProgR T qCh 512 := by
      have h1 : (qCount qCh (qIterOf qCh T (m + 2)) + 1) % 3 = s := by omega
      have h2 : (((qCount qCh (qIterOf qCh T (m + 2)) + 1) / 3 : Nat) : ℤ) = ((n + 1 : Nat) : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_tma512_qFull hk2 hp2
    obtain ⟨iw5, hiw5, hgetw5, hactw5, hnumw5⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512) (by omega) hw512
    obtain ⟨ic5, hic5, hgetc5, hactc5, hnumc5⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512) (by omega) hc512
    -- Prove y is on a math thread `tid < 512` at rank `iterRank (qIterOf qCh T (m + 4)) + 55`
    have hyMath : ∃ tid < 512, (allThreadsR T qCh)[y.1.1]'y.1.2 = ctaProgR T qCh tid ∧
        (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.2 = iterRank (qIterOf qCh T (m + 4)) + 55 := by
      have hyrk : (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.2 = iterRank (qIterOf qCh T (m + 4)) + 55 := by
        rcases hyCls with ⟨he, _, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _, _⟩ | ⟨s', hs', he, _, hrk⟩ |
          ⟨_, _, _, _, he, _, _⟩ | ⟨_, _, _, _, he, _, _⟩ | ⟨_, _, _, _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨_, _, _, he, _, _⟩ | ⟨_, _, _, he, _, _⟩ |
          ⟨_, _, _, _, he, _, _⟩ | ⟨_, _, _, _, he, _, _⟩
        · exfalso; exact ne_of_mod5 (by simp [oQEmpty_mod5, oBar0_mod5]) he
        · exfalso; exact ne_of_mod5 (by simp [oQEmpty_mod5, oWarp_mod5]) he
        · exfalso; unfold oQEmpty oQFull mbarObjId at he; omega
        · have := oQEmpty_inj he; subst this
          have harg : 3 * (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1.toNat + s + 1 = m + 4 := by omega
          simpa [harg] using hrk
        · exfalso; unfold oQEmpty oKVFull mbarObjId at he; omega
        · exfalso; unfold oQEmpty oKVEmpty mbarObjId at he; omega
        all_goals
          exfalso
          exact ne_of_mod5 (by simp [oQEmpty_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5,
            oCopyQ_mod5, oCopyW_mod5, oCopyKV_mod5, oCopyKVS_mod5]) he
      rcases List.mem_append.mp (allThreadsR_mem T qCh y.1) with hcta | hcp
      · rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
        have htid : tid < 640 := List.mem_range.mp htidR
        by_cases h512 : tid < 512
        · exact ⟨tid, h512, htidEq.symm, hyrk⟩
        · exfalso
          have hz : listContribSum (ctaProgR T qCh tid) (oQEmpty s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 = 0 := by
            unfold ctaProgR; rw [if_neg h512]
            split_ifs
            · exact tma0Prog_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oQEmpty_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oQEmpty_mod5]))
                (ne_of_mod5 (by simp [oCopyQ0_mod5, oQEmpty_mod5]))
                (ne_of_mod5 (by simp [oCopyW0_mod5, oQEmpty_mod5]))
                (fun s' hs' h => by unfold oQFull oQEmpty mbarObjId at h; omega)
                (fun _ _ => ne_of_mod5 (by simp [oCopyQ_mod5, oQEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyW_mod5, oQEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKV_mod5, oQEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oQEmpty_mod5]))
                (fun s' hs' h => by unfold oKVFull oQEmpty mbarObjId at h; omega)
            · exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oQEmpty_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oQEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKV_mod5, oQEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oQEmpty_mod5]))
                (fun s' hs' h => by unfold oKVFull oQEmpty mbarObjId at h; omega)
          have hpos : 0 < listContribSum (ctaProgR T qCh tid) (oQEmpty s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 := by
            rw [htidEq]; exact listContribSum_pos_of_mem (mem_allThreadsR_contrib hq0 hmemy).1 hmemy
          omega
      · exfalso
        have hzero : listContribSum ((allThreadsR T qCh)[y.1.1]'y.1.2) (oQEmpty s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 = 0 := by
          refine listContribSum_eq_zero_of fun r hr => ?_
          rcases List.mem_append.mp hcp with h123 | h3
          · rcases List.mem_append.mp h123 with h12 | h2
            · rcases List.mem_append.mp h12 with h0 | h1
              · unfold tma0Copies at h0; split_ifs at h0
                · rcases List.mem_append.mp h0 with hpre | hlp
                  · simp at hpre; rcases hpre with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                      simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oQFull oQEmpty mbarObjId at h; omega)
                  · rcases List.mem_flatMap.mp hlp with ⟨_, _, hkm⟩
                    rcases List.mem_append.mp hkm with hq | hkv
                    · split_ifs at hq
                      · simp at hq; rcases hq with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                          simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oQFull oQEmpty mbarObjId at h; omega)
                      · cases hq
                    · simp at hkv; rcases hkv with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                        simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oKVFull oQEmpty mbarObjId at h; omega)
                · cases h0
              · unfold tmaGCopies at h1; split_ifs at h1
                · rcases List.mem_flatMap.mp h1 with ⟨_, _, hkm⟩; simp at hkm
                  rcases hkm with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                    simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oKVFull oQEmpty mbarObjId at h; omega)
                · cases h1
            · unfold tmaGCopies at h2; split_ifs at h2
              · rcases List.mem_flatMap.mp h2 with ⟨_, _, hkm⟩; simp at hkm
                rcases hkm with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                  simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oKVFull oQEmpty mbarObjId at h; omega)
              · cases h2
          · unfold tmaGCopies at h3; split_ifs at h3
            · rcases List.mem_flatMap.mp h3 with ⟨_, _, hkm⟩; simp at hkm
              rcases hkm with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oKVFull oQEmpty mbarObjId at h; omega)
            · cases h3
        have hpos : 0 < listContribSum ((allThreadsR T qCh)[y.1.1]'y.1.2) (oQEmpty s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 :=
          listContribSum_pos_of_mem (mem_allThreadsR_contrib hq0 hmemy).1 hmemy
        omega
    obtain ⟨tid, htid512, hylist, hyrk⟩ := hyMath
    have hwYMem : (SyncAct.waitParity (oQFull s) (parNat ((n + 1 : Nat) : ℤ)), ((n + 1 : Nat) : ℤ),
        iterRank (qIterOf qCh T (m + 3)) + 60) ∈ (allThreadsR T qCh)[y.1.1]'y.1.2 := by
      rw [hylist]
      have h1 : qCount qCh (qIterOf qCh T (m + 3)) % 3 = s := by omega
      have h2 : ((qCount qCh (qIterOf qCh T (m + 3)) / 3 : Nat) : ℤ) = ((n + 1 : Nat) : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_math_qWait htid512 hk3 hq3
    obtain ⟨iwY, hiwY, hgetwY, hactwY, hnumwY⟩ := exists_ev_of_mem hwYMem
    have h34 : qIterOf qCh T (m + 3) < qIterOf qCh T (m + 4) := qIterOf_strictMono (by omega) (by omega)
    refine before_trans (before_of_phase hx (waitObj?_of_waitParity hactw5) (by rw [hnxEq, hnumw5]))
      (before_trans (before_of_rank_lt hiw5 hic5 (by rw [hgetw5, hgetc5]; dsimp; omega))
        (before_trans (before_of_phase (contribObj?_of_act hactc5) (waitObj?_of_waitParity hactwY) (by rw [hnumc5, hnumwY])) ?_))
    rcases y with ⟨ty, iy⟩
    exact before_of_rank_lt hiwY hlty (by rw [hgetwY]; dsimp; rw [hyrk]; unfold iterRank; omega)
  · -- oKVFull g s: x --(oKVFull g s, n)--> math(128*g).wait(k) --> math(128*g).kvRel(k) --(oKVEmpty g s, n)--> tmaL.wait(k+3) --> y
    obtain ⟨hk3Lt, wL, hwL, hnwL, hwL_y⟩ :=
      tmaL_kvWait_before_kvFull_contrib hq0 hg hs (by omega : 1 ≤ n + 1) hy hnyEq
    set k := 3 * n + s
    have hkLt : k < T := by omega
    have hwM : (SyncAct.waitParity (oKVFull g s) (parNat (n : ℤ)), (n : ℤ), iterRank k + 65) ∈
        ctaProgR T qCh (128 * g) := by
      have h1 : (128 * g) / 128 = g := by omega
      have h2 : k % 3 = s := by omega
      have h3 : ((k / 3 : Nat) : ℤ) = (n : ℤ) := by omega
      simpa [h1, h2, h3] using mem_math_kvWait (qCh := qCh) (tid := 128 * g) (by omega) hkLt
    have hcM : (SyncAct.contrib (oKVEmpty g s) 1, (n : ℤ), iterRank k + 80) ∈
        ctaProgR T qCh (128 * g) := by
      have h1 : (128 * g) / 128 = g := by omega
      have h2 : k % 3 = s := by omega
      have h3 : ((k / 3 : Nat) : ℤ) = (n : ℤ) := by omega
      simpa [h1, h2, h3] using mem_math_kvRel (qCh := qCh) (tid := 128 * g) (by omega) hkLt
    obtain ⟨iwM, hiwM, hgetwM, hactwM, hnumwM⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 128 * g) (by omega) hwM
    obtain ⟨icM, hicM, hgetcM, hactcM, hnumcM⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 128 * g) (by omega) hcM
    exact before_trans (before_of_phase hx (waitObj?_of_waitParity hactwM) (by rw [hnxEq, hnumwM]))
      (before_trans (before_of_rank_lt hiwM hicM (by rw [hgetwM, hgetcM]; dsimp; omega))
        (before_trans (before_of_phase (contribObj?_of_act hactcM) hwL (by rw [hnumcM, hnwL]; dsimp; omega)) hwL_y))
  · -- oKVEmpty g s: x --(oKVEmpty g s, n)--> tmaL.kvWait(k+3) --> tmaL.kvFull(k+3) --(oKVFull g s, n+1)--> y.1.kvWait(k+3) --> y
    rw [mqaPhases_kvEmpty T qCh hg hs] at hn1P
    have hk3Lt : 3 * (n + 1) + s < T := (stagePhases_spec hs).mp hn1P
    set k3 := 3 * (n + 1) + s
    have hwLMem : (SyncAct.waitParity (oKVEmpty g s) (parNat (n : ℤ)), (n : ℤ), iterRank k3 + 35) ∈
        ctaProgR T qCh (512 + 32 * g) := by
      have h1 : k3 % 3 = s := by omega
      have h2 : ((k3 / 3 : Nat) : ℤ) - 1 = (n : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_tma_kvWait hg (by omega) (by omega) hk3Lt
    have hcLMem : (SyncAct.contrib (oKVFull g s) 1, ((n + 1 : Nat) : ℤ), iterRank k3 + 52) ∈
        ctaProgR T qCh (512 + 32 * g) := by
      have h1 : k3 % 3 = s := by omega
      have h2 : ((k3 / 3 : Nat) : ℤ) = ((n + 1 : Nat) : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_tmaLeader_kvFull hg hk3Lt
    obtain ⟨iwL, hiwL, hgetwL, hactwL, hnumwL⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) hwLMem
    obtain ⟨icL, hicL, hgetcL, hactcL, hnumcL⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) hcLMem
    have hyMath : ∃ tid < 512, tid / 128 = g ∧ (allThreadsR T qCh)[y.1.1]'y.1.2 = ctaProgR T qCh tid ∧
        (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.2 = iterRank k3 + 80 := by
      have hyrk : (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.2 = iterRank k3 + 80 := by
        rcases hyCls with ⟨he, _, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _, _⟩ | ⟨_, _, he, _, _⟩ |
          ⟨_, _, _, _, he, _, _⟩ | ⟨g', _, s', hs', he, _, hrk⟩ | ⟨_, _, _, _, he, _, _⟩ |
          ⟨_, he, _, _⟩ | ⟨_, he, _, _⟩ | ⟨_, _, _, he, _, _⟩ | ⟨_, _, _, he, _, _⟩ |
          ⟨_, _, _, _, he, _, _⟩ | ⟨_, _, _, _, he, _, _⟩
        · exfalso; exact ne_of_mod5 (by simp [oKVEmpty_mod5, oBar0_mod5]) he
        · exfalso; exact ne_of_mod5 (by simp [oKVEmpty_mod5, oWarp_mod5]) he
        · exfalso; unfold oKVEmpty oQFull mbarObjId at he; omega
        · exfalso; unfold oKVEmpty oQEmpty mbarObjId at he; omega
        · exfalso; unfold oKVEmpty oKVFull mbarObjId at he; omega
        · obtain ⟨rfl, rfl⟩ := oKVEmpty_inj hs hs' he
          have harg : 3 * (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1.toNat + s = k3 := by omega
          simpa [harg] using hrk
        all_goals
          exfalso
          exact ne_of_mod5 (by simp [oKVEmpty_mod5, oWg_mod5, oCopyQ0_mod5, oCopyW0_mod5,
            oCopyQ_mod5, oCopyW_mod5, oCopyKV_mod5, oCopyKVS_mod5]) he
      rcases List.mem_append.mp (allThreadsR_mem T qCh y.1) with hcta | hcp
      · rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
        have htid : tid < 640 := List.mem_range.mp htidR
        by_cases h512 : tid < 512
        · by_cases hgEq : tid / 128 = g
          · exact ⟨tid, h512, hgEq, htidEq.symm, hyrk⟩
          · exfalso
            have hz : listContribSum (ctaProgR T qCh tid) (oKVEmpty g s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 = 0 := by
              unfold ctaProgR; rw [if_pos h512]
              exact mathProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oKVEmpty_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oKVEmpty_mod5]))
                (fun s' hs' h => by unfold oQEmpty oKVEmpty mbarObjId at h; omega)
                (fun _ _ => ne_of_mod5 (by simp [oWg_mod5, oKVEmpty_mod5]))
                (fun s' hs' h => hgEq (oKVEmpty_inj hs' hs h).1)
            have hpos : 0 < listContribSum (ctaProgR T qCh tid) (oKVEmpty g s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 := by
              rw [htidEq]; exact listContribSum_pos_of_mem (mem_allThreadsR_contrib hq0 hmemy).1 hmemy
            omega
        · exfalso
          have hz : listContribSum (ctaProgR T qCh tid) (oKVEmpty g s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 = 0 := by
            unfold ctaProgR; rw [if_neg h512]
            split_ifs
            · exact tma0Prog_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oKVEmpty_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oKVEmpty_mod5]))
                (ne_of_mod5 (by simp [oCopyQ0_mod5, oKVEmpty_mod5]))
                (ne_of_mod5 (by simp [oCopyW0_mod5, oKVEmpty_mod5]))
                (fun s' hs' h => by unfold oQFull oKVEmpty mbarObjId at h; omega)
                (fun _ _ => ne_of_mod5 (by simp [oCopyQ_mod5, oKVEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyW_mod5, oKVEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKV_mod5, oKVEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oKVEmpty_mod5]))
                (fun s' hs' h => by unfold oKVFull oKVEmpty mbarObjId at h; omega)
            · exact tmaGProg_sum_eq_zero_of (ne_of_mod5 (by simp [oBar0_mod5, oKVEmpty_mod5]))
                (ne_of_mod5 (by simp [oWarp_mod5, oKVEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKV_mod5, oKVEmpty_mod5]))
                (fun _ _ => ne_of_mod5 (by simp [oCopyKVS_mod5, oKVEmpty_mod5]))
                (fun s' hs' h => by unfold oKVFull oKVEmpty mbarObjId at h; omega)
          have hpos : 0 < listContribSum (ctaProgR T qCh tid) (oKVEmpty g s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 := by
            rw [htidEq]; exact listContribSum_pos_of_mem (mem_allThreadsR_contrib hq0 hmemy).1 hmemy
          omega
      · exfalso
        have hzero : listContribSum ((allThreadsR T qCh)[y.1.1]'y.1.2) (oKVEmpty g s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 = 0 := by
          refine listContribSum_eq_zero_of fun r hr => ?_
          rcases List.mem_append.mp hcp with h123 | h3
          · rcases List.mem_append.mp h123 with h12 | h2
            · rcases List.mem_append.mp h12 with h0 | h1
              · unfold tma0Copies at h0; split_ifs at h0
                · rcases List.mem_append.mp h0 with hpre | hlp
                  · simp at hpre; rcases hpre with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                      simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oQFull oKVEmpty mbarObjId at h; omega)
                  · rcases List.mem_flatMap.mp hlp with ⟨_, _, hkm⟩
                    rcases List.mem_append.mp hkm with hq | hkv
                    · split_ifs at hq
                      · simp at hq; rcases hq with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                          simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oQFull oKVEmpty mbarObjId at h; omega)
                      · cases hq
                    · simp at hkv; rcases hkv with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                        simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oKVFull oKVEmpty mbarObjId at h; omega)
                · cases h0
              · unfold tmaGCopies at h1; split_ifs at h1
                · rcases List.mem_flatMap.mp h1 with ⟨_, _, hkm⟩; simp at hkm
                  rcases hkm with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                    simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oKVFull oKVEmpty mbarObjId at h; omega)
                · cases h1
            · unfold tmaGCopies at h2; split_ifs at h2
              · rcases List.mem_flatMap.mp h2 with ⟨_, _, hkm⟩; simp at hkm
                rcases hkm with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                  simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oKVFull oKVEmpty mbarObjId at h; omega)
              · cases h2
          · unfold tmaGCopies at h3; split_ifs at h3
            · rcases List.mem_flatMap.mp h3 with ⟨_, _, hkm⟩; simp at hkm
              rcases hkm with he | he <;> rw [he] at hr <;> simp at hr <;> rcases hr with rfl | rfl <;>
                simp [actContribAmt]; all_goals (intro h _; exfalso; unfold oKVFull oKVEmpty mbarObjId at h; omega)
            · cases h3
        have hpos : 0 < listContribSum ((allThreadsR T qCh)[y.1.1]'y.1.2) (oKVEmpty g s) (((allThreadsR T qCh)[y.1.1]'y.1.2)[y.2]'hlty).2.1 :=
          listContribSum_pos_of_mem (mem_allThreadsR_contrib hq0 hmemy).1 hmemy
        omega
    obtain ⟨tid, htid512, hgEq, hylist, hyrk⟩ := hyMath
    have hwYMem : (SyncAct.waitParity (oKVFull g s) (parNat ((n + 1 : Nat) : ℤ)), ((n + 1 : Nat) : ℤ),
        iterRank k3 + 65) ∈ (allThreadsR T qCh)[y.1.1]'y.1.2 := by
      rw [hylist, ← hgEq]
      have h1 : k3 % 3 = s := by omega
      have h2 : ((k3 / 3 : Nat) : ℤ) = ((n + 1 : Nat) : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_math_kvWait htid512 hk3Lt
    obtain ⟨iwY, hiwY, hgetwY, hactwY, hnumwY⟩ := exists_ev_of_mem hwYMem
    refine before_trans (before_of_phase hx (waitObj?_of_waitParity hactwL) (by rw [hnxEq, hnumwL]))
      (before_trans (before_of_rank_lt hiwL hicL (by rw [hgetwL, hgetcL]; dsimp; omega))
        (before_trans (before_of_phase (contribObj?_of_act hactcL) (waitObj?_of_waitParity hactwY) (by rw [hnumcL, hnumwY])) ?_))
    rcases y with ⟨ty, iy⟩
    exact before_of_rank_lt hiwY hlty (by rw [hgetwY]; dsimp; rw [hyrk]; omega)
  · rw [mqaPhases_wg T qCh hg hk] at hn1P; omega
  · rw [mqaPhases_copyQ0 hT] at hn1P; omega
  · rw [mqaPhases_copyW0 hT] at hn1P; omega
  · rw [mqaPhases_copyQ qCh hk hp] at hn1P; omega
  · rw [mqaPhases_copyW qCh hk hp] at hn1P; omega
  · rw [mqaPhases_copyKV qCh hg hk] at hn1P; omega
  · rw [mqaPhases_copyKVS qCh hg hk] at hn1P; omega

/-! ### 9d. `mqa_noLapping` -/

/-- `mqa_noLapping`: Every wait on `o` at phase `n` with `n + 1 < phases o` precedes a contribution
to `o` at phase `n + 1` — uniformly across all 512 math threads and all 128 TMA threads (leaders and
followers alike, via per-warp 32-lane barriers). -/
theorem mqa_noLapping (T : Nat) (qCh : Nat → Bool) (hq0 : 0 < T → qCh 0 = true) :
    (mqaModel T qCh).NoLapping (mqaPlan T qCh) := by
  intro o w hw hph
  have hlt : w.2 < ((allThreadsR T qCh)[w.1.1]'w.1.2).length := by
    rcases SyncModel.waitObj?_eq.mp hw with ⟨p, hp⟩ | hp <;> (have := SyncModel.act_lt hp; simpa [mqaModel] using this)
  set r := ((allThreadsR T qCh)[w.1.1]'w.1.2)[w.2]'hlt
  have hwa : (∃ p, r.1 = .waitParity o p) ∨ r.1 = .waitRound o := by
    rcases SyncModel.waitObj?_eq.mp hw with ⟨p, hp⟩ | hp
    · left; refine ⟨p, ?_⟩
      simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hp; exact hp
    · right
      simp only [SyncModel.actAt, SyncModel.act, mqaModel, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hp; exact hp
  have hnum : (mqaPlan T qCh).num w = r.2.1 := by
    simp only [mqaPlan, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]; rfl
  have hphR : r.2.1 + 1 < (mqaPhases T qCh o : ℤ) := by
    rw [hnum] at hph; exact hph
  have hmem : r ∈ (allThreadsR T qCh)[w.1.1]'w.1.2 := List.getElem_mem hlt
  have hwa_nc : ∀ o' a, r.1 ≠ .contrib o' a := by
    rcases hwa with ⟨p, hp⟩ | hp <;> rw [hp] <;> intro _ _ h <;> cases h
  have hwa_wp : ∀ o' p', r.1 = .waitParity o' p' → o = o' := by
    rcases hwa with ⟨p, hp⟩ | hp <;> rw [hp] <;> intro _ _ h <;> cases h; rfl
  have hwa_wr : ∀ o', r.1 = .waitRound o' → o = o' := by
    rcases hwa with ⟨p, hp⟩ | hp <;> rw [hp] <;> intro _ h <;> cases h; rfl
  -- Helper for any `waitRound (oWarp u)` on a CTA thread in warp `u`: same-thread `contrib (oWarp u) 1` at `n + 1`!
  have handleWarp : ∀ (tid u n : Nat), tid < 640 → u < 20 → tid / 32 = u →
      (allThreadsR T qCh)[w.1.1]'w.1.2 = ctaProgR T qCh tid →
      o = oWarp u → r.2.1 = (n : ℤ) → r.2.2 = warpRank T qCh u n + 1 →
      ∃ y, (mqaModel T qCh).contribObj? y = some o ∧
        (mqaPlan T qCh).num y = (mqaPlan T qCh).num w + 1 ∧
        (mqaModel T qCh).Before (mqaPlan T qCh) w y := by
    intro tid u n htid hu huEq hlist hoEq hnEq hrkEq
    subst hoEq
    have hn1 : n + 1 < mqaPhases T qCh (oWarp u) := by rw [hnEq] at hphR; omega
    have hcMem : (SyncAct.contrib (oWarp u) 1, ((n + 1 : Nat) : ℤ), warpRank T qCh u (n + 1)) ∈
        (allThreadsR T qCh)[w.1.1]'w.1.2 := by
      rw [hlist]; exact (mem_cta_warp_both hu htid huEq hn1).1
    obtain ⟨ic, hic, hgetc, hactc, hnumc⟩ := exists_ev_of_mem hcMem
    have hstep := warpRank_step hu hn1
    refine ⟨(w.1, ic), contribObj?_of_act hactc, by rw [hnumc, hnum, hnEq]; dsimp, ?_⟩
    rcases w with ⟨tw, iw⟩
    exact before_of_rank_lt hlt hic (by rw [hgetc]; dsimp; rw [hrkEq]; exact hstep)
  -- Helper for any TMA `waitParity (oQEmpty s)` at iter `k` on warp `16 + g` (`g < 4`):
  -- w (+10) → same thread warpMid (+30) → tmaL warpMid (+31) → tmaL kvFull (+52) → mathG kvWait (+65) → mathG qRel (k_{m+2}, +55)
  have handleTmaQ : ∀ (tid g k : Nat), g < 4 → 512 + 32 * g ≤ tid → tid < 512 + 32 * (g + 1) →
      k < T → prefQ qCh T k = true →
      (allThreadsR T qCh)[w.1.1]'w.1.2 = ctaProgR T qCh tid →
      o = oQEmpty ((qCount qCh k + 1) % 3) →
      r.2.1 = (((qCount qCh k + 1) / 3 : Nat) : ℤ) - 1 → r.2.2 = iterRank k + 10 →
      ∃ y, (mqaModel T qCh).contribObj? y = some o ∧
        (mqaPlan T qCh).num y = (mqaPlan T qCh).num w + 1 ∧
        (mqaModel T qCh).Before (mqaPlan T qCh) w y := by
    intro tid g k hg hlo hhi hk hp hlist hoEq hnEq hrkEq
    subst hoEq
    have hs : (qCount qCh k + 1) % 3 < 3 := by omega
    rw [hnEq, mqaPhases_qEmpty T qCh hs] at hphR
    have hm2Lt : qCount qCh k + 2 < qCount qCh T := by
      have := (stagePhases_spec (N := qCount qCh T - 1) (r := (qCount qCh k + 1) / 3) hs).mp (by omega)
      omega
    simp only [prefQ, Bool.and_eq_true, decide_eq_true_eq] at hp
    set k₂ := qIterOf qCh T (qCount qCh k + 2)
    obtain ⟨hk₂, hq₂, hc₂⟩ := qIterOf_spec hm2Lt
    change k₂ < T at hk₂; change qCh k₂ = true at hq₂; change qCount qCh k₂ = qCount qCh k + 2 at hc₂
    have hkk₂ : k < k₂ := by
      have := qIterOf_strictMono (T := T) (qCh := qCh) (m₁ := qCount qCh k) (m₂ := qCount qCh k + 2) (by omega) hm2Lt
      rwa [qIterOf_eq_of hk hp.1 rfl] at this
    -- Step 1: w → same thread w.1 contrib (oWarp (16+g)) at wMid (+30)
    have hcW : (SyncAct.contrib (oWarp (16 + g)) 1, (tmaWarpMid T qCh g k : ℤ), iterRank k + 30) ∈
        (allThreadsR T qCh)[w.1.1]'w.1.2 := by
      rw [hlist]; exact (mem_tma_warpMid hg hlo hhi hk).1
    obtain ⟨icW, hicW, hgetcW, hactcW, hnumcW⟩ := exists_ev_of_mem hcW
    -- Step 2: leader (512 + 32*g) waitRound (oWarp (16+g)) (+31) → contrib (oKVFull g (k%3)) (+52)
    have hwL : (SyncAct.waitRound (oWarp (16 + g)), (tmaWarpMid T qCh g k : ℤ), iterRank k + 31) ∈
        ctaProgR T qCh (512 + 32 * g) := (mem_tma_warpMid hg (by omega) (by omega) hk).2
    obtain ⟨iwL, hiwL, hgetwL, hactwL, hnumwL⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) hwL
    obtain ⟨icL, hicL, hgetcL, hactcL, hnumcL⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) (mem_tmaLeader_kvFull hg hk)
    -- Step 3: math (128*g) kvWait(k, +65) → qRel(k₂, +55)
    have hwM : (SyncAct.waitParity (oKVFull g (k % 3)) (parNat ((k / 3 : Nat) : ℤ)), ((k / 3 : Nat) : ℤ), iterRank k + 65) ∈
        ctaProgR T qCh (128 * g) := by
      have h1 : (128 * g) / 128 = g := by omega
      simpa [h1] using mem_math_kvWait (qCh := qCh) (tid := 128 * g) (by omega) hk
    have hcM : (SyncAct.contrib (oQEmpty ((qCount qCh k + 1) % 3)) 1,
        (((qCount qCh k + 1) / 3 : Nat) : ℤ), iterRank k₂ + 55) ∈ ctaProgR T qCh (128 * g) := by
      have h1 : (qCount qCh k₂ - 1) % 3 = (qCount qCh k + 1) % 3 := by omega
      have h2 : (((qCount qCh k₂ - 1) / 3 : Nat) : ℤ) = (((qCount qCh k + 1) / 3 : Nat) : ℤ) := by omega
      rw [← h1, ← h2]; exact mem_math_qRel (tid := 128 * g) (by omega) hk₂ hq₂ (by omega)
    obtain ⟨iwM, hiwM, hgetwM, hactwM, hnumwM⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 128 * g) (by omega) hwM
    obtain ⟨icM, hicM, hgetcM, hactcM, hnumcM⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 128 * g) (by omega) hcM
    refine ⟨(ctaFin T qCh (128 * g) (by omega), icM), contribObj?_of_act hactcM,
      by rw [hnumcM, hnum, hnEq]; dsimp; omega, ?_⟩
    have hb1 : (mqaModel T qCh).Before (mqaPlan T qCh) w (w.1, icW) := by
      rcases w with ⟨tw, iw⟩; exact before_of_rank_lt hlt hicW (by rw [hgetcW]; dsimp; rw [hrkEq]; omega)
    have hb2 := before_of_phase (contribObj?_of_act hactcW) (waitObj?_of_waitRound hactwL) (by rw [hnumcW, hnumwL])
    have hb3 := before_of_rank_lt hiwL hicL (by rw [hgetwL, hgetcL]; dsimp; omega)
    have hb4 := before_of_phase (contribObj?_of_act hactcL) (waitObj?_of_waitParity hactwM) (by rw [hnumcL, hnumwM])
    have hb5 := before_of_rank_lt hiwM hicM (by rw [hgetwM, hgetcM]; dsimp; unfold iterRank; omega)
    exact before_trans hb1 (before_trans hb2 (before_trans hb3 (before_trans hb4 hb5)))
  -- Helper for any TMA `waitParity (oKVEmpty g s)` at iter `k` on warp `16 + g`:
  -- w (+35) → same thread warpPost (+40) → tmaL warpPost (+41) → tmaL kvFull (+52) → mathG kvWait (+65) → mathG kvRel (+80)
  have handleTmaKV : ∀ (tid g k : Nat), g < 4 → 512 + 32 * g ≤ tid → tid < 512 + 32 * (g + 1) →
      k < T → (allThreadsR T qCh)[w.1.1]'w.1.2 = ctaProgR T qCh tid →
      o = oKVEmpty g (k % 3) → r.2.1 = ((k / 3 : Nat) : ℤ) - 1 → r.2.2 = iterRank k + 35 →
      ∃ y, (mqaModel T qCh).contribObj? y = some o ∧
        (mqaPlan T qCh).num y = (mqaPlan T qCh).num w + 1 ∧
        (mqaModel T qCh).Before (mqaPlan T qCh) w y := by
    intro tid g k hg hlo hhi hk hlist hoEq hnEq hrkEq
    subst hoEq
    have hcW : (SyncAct.contrib (oWarp (16 + g)) 1, ((tmaWarpMid T qCh g k + 1 : Nat) : ℤ), iterRank k + 40) ∈
        (allThreadsR T qCh)[w.1.1]'w.1.2 := by
      rw [hlist]; exact (mem_tma_warpPost hg hlo hhi hk).1
    obtain ⟨icW, hicW, hgetcW, hactcW, hnumcW⟩ := exists_ev_of_mem hcW
    have hwL : (SyncAct.waitRound (oWarp (16 + g)), ((tmaWarpMid T qCh g k + 1 : Nat) : ℤ), iterRank k + 41) ∈
        ctaProgR T qCh (512 + 32 * g) := (mem_tma_warpPost hg (by omega) (by omega) hk).2
    obtain ⟨iwL, hiwL, hgetwL, hactwL, hnumwL⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) hwL
    obtain ⟨icL, hicL, hgetcL, hactcL, hnumcL⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) (mem_tmaLeader_kvFull hg hk)
    have hwM : (SyncAct.waitParity (oKVFull g (k % 3)) (parNat ((k / 3 : Nat) : ℤ)), ((k / 3 : Nat) : ℤ), iterRank k + 65) ∈
        ctaProgR T qCh (128 * g) := by
      have h1 : (128 * g) / 128 = g := by omega
      simpa [h1] using mem_math_kvWait (qCh := qCh) (tid := 128 * g) (by omega) hk
    have hcM : (SyncAct.contrib (oKVEmpty g (k % 3)) 1, ((k / 3 : Nat) : ℤ), iterRank k + 80) ∈
        ctaProgR T qCh (128 * g) := by
      have h1 : (128 * g) / 128 = g := by omega
      simpa [h1] using mem_math_kvRel (qCh := qCh) (tid := 128 * g) (by omega) hk
    obtain ⟨iwM, hiwM, hgetwM, hactwM, hnumwM⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 128 * g) (by omega) hwM
    obtain ⟨icM, hicM, hgetcM, hactcM, hnumcM⟩ :=
      exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 128 * g) (by omega) hcM
    refine ⟨(ctaFin T qCh (128 * g) (by omega), icM), contribObj?_of_act hactcM,
      by rw [hnumcM, hnum, hnEq]; dsimp; omega, ?_⟩
    have hb1 : (mqaModel T qCh).Before (mqaPlan T qCh) w (w.1, icW) := by
      rcases w with ⟨tw, iw⟩; exact before_of_rank_lt hlt hicW (by rw [hgetcW]; dsimp; rw [hrkEq]; omega)
    have hb2 := before_of_phase (contribObj?_of_act hactcW) (waitObj?_of_waitRound hactwL) (by rw [hnumcW, hnumwL])
    have hb3 := before_of_rank_lt hiwL hicL (by rw [hgetwL, hgetcL]; dsimp; omega)
    have hb4 := before_of_phase (contribObj?_of_act hactcL) (waitObj?_of_waitParity hactwM) (by rw [hnumcL, hnumwM])
    have hb5 := before_of_rank_lt hiwM hicM (by rw [hgetwM, hgetcM]; dsimp; omega)
    exact before_trans hb1 (before_trans hb2 (before_trans hb3 (before_trans hb4 hb5)))
  -- Now dispatch over all threads in `allThreadsR`!
  rcases List.mem_append.mp (allThreadsR_mem T qCh w.1) with hcta | hcp
  · rcases List.mem_map.mp hcta with ⟨tid, htidR, htidEq⟩
    have htid : tid < 640 := List.mem_range.mp htidR
    have hlist : (allThreadsR T qCh)[w.1.1]'w.1.2 = ctaProgR T qCh tid := htidEq.symm
    rw [hlist] at hmem; unfold ctaProgR at hmem
    split_ifs at hmem with h512 h544
    · -- mathProg
      set g := tid / 128
      set u := tid / 32
      have hg : g < 4 := by omega
      have hu : u < 16 := by omega
      unfold mathProg mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
      rcases hmem with ((((h0 | h1) | h2) | hb0) | hlp)
      · simp at h0; rcases h0 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid u 0 htid (by omega) rfl hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp [hu])
      · simp at h1; rcases h1 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid u 1 htid (by omega) rfl hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp [hu])
      · simp at h2; rcases h2 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid u 2 htid (by omega) rfl hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp [hu])
      · simp at hb0; rcases hb0 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · have ho := hwa_wr _ (congrArg Prod.fst h); subst ho
          have hn := congrArg (fun x => x.2.1) h
          rw [hn, mqaPhases_bar0] at hphR; dsimp at hphR; omega
      · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
        have hk : k < T := List.mem_range.mp hkR
        unfold mathIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
        rcases hkm with (hrel | hqw) | (((((htl | hw0) | hw1) | hw2) | hw3))
        · split_ifs at hrel
          · simp at hrel; exact absurd (congrArg Prod.fst hrel) (hwa_nc _ _)
          · cases hrel
        · split_ifs at hqw with hqk
          · simp at hqw
            have ho := hwa_wp _ _ (congrArg Prod.fst hqw); subst ho
            have hnEq : r.2.1 = ((qCount qCh k / 3 : Nat) : ℤ) := congrArg (fun x => x.2.1) hqw
            have hrkEq : r.2.2 = iterRank k + 60 := congrArg (fun x => x.2.2) hqw
            have hs : qCount qCh k % 3 < 3 := by omega
            rw [hnEq, mqaPhases_qFull T qCh hs] at hphR
            have hm3Lt : qCount qCh k + 3 < qCount qCh T := by
              have := (stagePhases_spec (N := qCount qCh T) (r := qCount qCh k / 3 + 1) hs).mp (by omega); omega
            set k₁ := qIterOf qCh T (qCount qCh k + 1)
            set k₂ := qIterOf qCh T (qCount qCh k + 2)
            obtain ⟨hk₁, hq₁, hc₁⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := qCount qCh k + 1) (by omega)
            obtain ⟨hk₂, hq₂, hc₂⟩ := qIterOf_spec (T := T) (qCh := qCh) (m := qCount qCh k + 2) (by omega)
            change k₁ < T at hk₁; change qCh k₁ = true at hq₁; change qCount qCh k₁ = qCount qCh k + 1 at hc₁
            change k₂ < T at hk₂; change qCh k₂ = true at hq₂; change qCount qCh k₂ = qCount qCh k + 2 at hc₂
            have hp₂ : prefQ qCh T k₂ = true := by simp [prefQ, hq₂, hc₂]; omega
            have hkk₁ : k < k₁ := by
              have := qIterOf_strictMono (T := T) (qCh := qCh) (m₁ := qCount qCh k) (m₂ := qCount qCh k + 1) (by omega) (by omega)
              rwa [qIterOf_eq_of hk hqk rfl] at this
            have hcRel : (SyncAct.contrib (oQEmpty (qCount qCh k % 3)) 1,
                ((qCount qCh k / 3 : Nat) : ℤ), iterRank k₁ + 55) ∈ (allThreadsR T qCh)[w.1.1]'w.1.2 := by
              rw [hlist]
              have h1 : (qCount qCh k₁ - 1) % 3 = qCount qCh k % 3 := by omega
              have h2 : (((qCount qCh k₁ - 1) / 3 : Nat) : ℤ) = ((qCount qCh k / 3 : Nat) : ℤ) := by omega
              rw [← h1, ← h2]; exact mem_math_qRel h512 hk₁ hq₁ (by omega)
            have hw5 : (SyncAct.waitParity (oQEmpty (qCount qCh k % 3)) (parNat ((qCount qCh k / 3 : Nat) : ℤ)),
                ((qCount qCh k / 3 : Nat) : ℤ), iterRank k₂ + 10) ∈ ctaProgR T qCh 512 := by
              have h1 : (qCount qCh k₂ + 1) % 3 = qCount qCh k % 3 := by omega
              have h2 : (((qCount qCh k₂ + 1) / 3 : Nat) : ℤ) - 1 = ((qCount qCh k / 3 : Nat) : ℤ) := by omega
              rw [← h1, ← h2]; exact mem_tma_qWait (by omega) (by omega) hk₂ hp₂
            have hc5 : (SyncAct.contrib (oQFull (qCount qCh k % 3)) 1,
                (((qCount qCh k / 3 + 1 : Nat)) : ℤ), iterRank k₂ + 28) ∈ ctaProgR T qCh 512 := by
              have h1 : (qCount qCh k₂ + 1) % 3 = qCount qCh k % 3 := by omega
              have h2 : (((qCount qCh k₂ + 1) / 3 : Nat) : ℤ) = ((qCount qCh k / 3 + 1 : Nat) : ℤ) := by omega
              rw [← h1, ← h2]; exact mem_tma512_qFull hk₂ hp₂
            obtain ⟨icR, hicR, hgetcR, hactcR, hnumcR⟩ := exists_ev_of_mem hcRel
            obtain ⟨iw5, hiw5, hgetw5, hactw5, hnumw5⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512) (by omega) hw5
            obtain ⟨ic5, hic5, hgetc5, hactc5, hnumc5⟩ := exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512) (by omega) hc5
            refine ⟨(ctaFin T qCh 512 (by omega), ic5), contribObj?_of_act hactc5,
              by rw [hnumc5, hnum, hnEq]; dsimp, ?_⟩
            have hb1 : (mqaModel T qCh).Before (mqaPlan T qCh) w (w.1, icR) := by
              rcases w with ⟨tw, iw⟩; exact before_of_rank_lt hlt hicR (by rw [hgetcR]; dsimp; rw [hrkEq]; unfold iterRank; omega)
            have hb2 := before_of_phase (contribObj?_of_act hactcR) (waitObj?_of_waitParity hactw5) (by rw [hnumcR, hnumw5])
            have hb3 := before_of_rank_lt hiw5 hic5 (by rw [hgetw5, hgetc5]; dsimp; omega)
            exact before_trans hb1 (before_trans hb2 hb3)
          · cases hqw
        · simp at htl; rcases htl with h | h | h | h
          · have ho := hwa_wp _ _ (congrArg Prod.fst h); subst ho
            have hnEq : r.2.1 = ((k / 3 : Nat) : ℤ) := congrArg (fun x => x.2.1) h
            have hrkEq : r.2.2 = iterRank k + 65 := congrArg (fun x => x.2.2) h
            have hs : k % 3 < 3 := by omega
            rw [hnEq, mqaPhases_kvFull T qCh hg hs] at hphR
            have hk3Lt : k + 3 < T := by
              have := (stagePhases_spec (N := T) (r := k / 3 + 1) hs).mp (by omega); omega
            have hcRel : (SyncAct.contrib (oKVEmpty g (k % 3)) 1, ((k / 3 : Nat) : ℤ), iterRank k + 80) ∈
                (allThreadsR T qCh)[w.1.1]'w.1.2 := by rw [hlist]; exact mem_math_kvRel h512 hk
            have hwL : (SyncAct.waitParity (oKVEmpty g (k % 3)) (parNat ((k / 3 : Nat) : ℤ)),
                ((k / 3 : Nat) : ℤ), iterRank (k + 3) + 35) ∈ ctaProgR T qCh (512 + 32 * g) := by
              have h1 : (k + 3) % 3 = k % 3 := by omega
              have h2 : (((k + 3) / 3 : Nat) : ℤ) - 1 = ((k / 3 : Nat) : ℤ) := by omega
              rw [← h1, ← h2]; exact mem_tma_kvWait hg (by omega) (by omega) hk3Lt
            have hcL : (SyncAct.contrib (oKVFull g (k % 3)) 1, ((k / 3 + 1 : Nat) : ℤ), iterRank (k + 3) + 52) ∈
                ctaProgR T qCh (512 + 32 * g) := by
              have h1 : (k + 3) % 3 = k % 3 := by omega
              have h2 : (((k + 3) / 3 : Nat) : ℤ) = ((k / 3 + 1 : Nat) : ℤ) := by omega
              rw [← h1, ← h2]; exact mem_tmaLeader_kvFull hg hk3Lt
            obtain ⟨icR, hicR, hgetcR, hactcR, hnumcR⟩ := exists_ev_of_mem hcRel
            obtain ⟨iwL, hiwL, hgetwL, hactwL, hnumwL⟩ :=
              exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) hwL
            obtain ⟨icL, hicL, hgetcL, hactcL, hnumcL⟩ :=
              exists_cta_ev_of_mem (T := T) (qCh := qCh) (tid := 512 + 32 * g) (by omega) hcL
            refine ⟨(ctaFin T qCh (512 + 32 * g) (by omega), icL), contribObj?_of_act hactcL,
              by rw [hnumcL, hnum, hnEq]; dsimp, ?_⟩
            have hb1 : (mqaModel T qCh).Before (mqaPlan T qCh) w (w.1, icR) := by
              rcases w with ⟨tw, iw⟩; exact before_of_rank_lt hlt hicR (by rw [hgetcR]; dsimp; rw [hrkEq]; omega)
            have hb2 := before_of_phase (contribObj?_of_act hactcR) (waitObj?_of_waitParity hactwL) (by rw [hnumcR, hnumwL])
            have hb3 := before_of_rank_lt hiwL hicL (by rw [hgetwL, hgetcL]; dsimp; omega)
            exact before_trans hb1 (before_trans hb2 hb3)
          · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
          · have ho := hwa_wp _ _ (congrArg Prod.fst h); subst ho
            have hn := congrArg (fun x => x.2.1) h
            rw [hn, mqaPhases_wg T qCh hg hk] at hphR; dsimp at hphR; omega
          · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · simp at hw0; rcases hw0 with h | h
          · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
          · exact handleWarp tid u (3 + 4 * k) htid (by omega) rfl hlist (hwa_wr _ (congrArg Prod.fst h)) (by rw [congrArg (fun x => x.2.1) h]; dsimp) (by rw [congrArg (fun x => x.2.2) h]; dsimp; have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 0) hu (by omega); simp at this; omega)
        · simp at hw1; rcases hw1 with h | h
          · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
          · exact handleWarp tid u (3 + 4 * k + 1) htid (by omega) rfl hlist (hwa_wr _ (congrArg Prod.fst h)) (by rw [congrArg (fun x => x.2.1) h]; dsimp) (by rw [congrArg (fun x => x.2.2) h]; dsimp; have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 1) hu (by omega); simp at this; omega)
        · simp at hw2; rcases hw2 with h | h
          · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
          · exact handleWarp tid u (3 + 4 * k + 2) htid (by omega) rfl hlist (hwa_wr _ (congrArg Prod.fst h)) (by rw [congrArg (fun x => x.2.1) h]; dsimp) (by rw [congrArg (fun x => x.2.2) h]; dsimp; have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 2) hu (by omega); simp at this; omega)
        · simp at hw3; rcases hw3 with h | h
          · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
          · exact handleWarp tid u (3 + 4 * k + 3) htid (by omega) rfl hlist (hwa_wr _ (congrArg Prod.fst h)) (by rw [congrArg (fun x => x.2.1) h]; dsimp) (by rw [congrArg (fun x => x.2.2) h]; dsimp; have := warpRank_math_iter (T := T) (qCh := qCh) (k := k) (d := 3) hu (by omega); simp at this; omega)
    · -- tma0Prog
      have hu16 : tid / 32 = 16 := by omega
      unfold tma0Prog mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
      rcases hmem with ((((((h0 | h1) | h2) | h3) | h4) | hb0) | htail)
      · simp at h0; rcases h0 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid 16 0 htid (by omega) hu16 hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp)
      · simp at h1; rcases h1 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid 16 1 htid (by omega) hu16 hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp)
      · simp at h2; rcases h2 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid 16 2 htid (by omega) hu16 hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp)
      · simp at h3; rcases h3 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid 16 3 htid (by omega) hu16 hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp)
      · simp at h4; rcases h4 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid 16 4 htid (by omega) hu16 hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp)
      · simp at hb0; rcases hb0 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · have ho := hwa_wr _ (congrArg Prod.fst h); subst ho
          have hn := congrArg (fun x => x.2.1) h
          rw [hn, mqaPhases_bar0] at hphR; dsimp at hphR; omega
      · by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte] at htail
          rcases List.mem_append.mp htail with hpeel | hlp
          · rcases List.mem_append.mp hpeel with h5 | hld0
            · simp at h5; rcases h5 with h | h
              · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
              · exact handleWarp tid 16 5 htid (by omega) hu16 hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp)
            · by_cases hL : (tid == 512) = true
              · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hld0
                rcases hld0 with h | h | h <;> exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
              · simp only [hL, ↓reduceIte] at hld0; cases hld0
          · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
            have hk : k < T := List.mem_range.mp hkR
            have hwr := warpRank_tma0_iter (T := T) (qCh := qCh) hk
            unfold tma0Iter mkWarpSync at hkm; simp only [List.mem_append] at hkm
            rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
            · by_cases hp : prefQ qCh T k = true
              · simp only [hp, ↓reduceIte, List.mem_append] at hqp
                rcases hqp with (hwq | hws0) | hqld
                · simp at hwq
                  exact handleTmaQ tid 0 k (by omega) (by omega) (by omega) hk hp hlist
                    (hwa_wp _ _ (congrArg Prod.fst hwq)) (congrArg (fun x => x.2.1) hwq) (congrArg (fun x => x.2.2) hwq)
                · simp at hws0; rcases hws0 with h | h
                  · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
                  · exact handleWarp tid 16 (6 + 2 * k + prefQCount qCh T k) htid (by omega) hu16 hlist
                      (hwa_wr _ (congrArg Prod.fst h)) (by rw [congrArg (fun x => x.2.1) h]; dsimp)
                      (by rw [congrArg (fun x => x.2.2) h, hwr.1 hp])
                · by_cases hL : (tid == 512) = true
                  · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqld
                    rcases hqld with h | h | h <;> exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
                  · simp only [hL, ↓reduceIte] at hqld; cases hqld
              · simp only [hp, ↓reduceIte] at hqp; cases hqp
            · simp at hws1; rcases hws1 with h | h
              · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
              · exact handleWarp tid 16 (6 + 2 * k + prefQCount qCh T k + if prefQ qCh T k then 1 else 0)
                  htid (by omega) hu16 hlist (hwa_wr _ (congrArg Prod.fst h))
                  (by rw [congrArg (fun x => x.2.1) h]; dsimp; split_ifs <;> push_cast <;> omega)
                  (by rw [congrArg (fun x => x.2.2) h, hwr.2.1])
            · simp at hwe
              exact handleTmaKV tid 0 k (by omega) (by omega) (by omega) hk hlist
                (hwa_wp _ _ (congrArg Prod.fst hwe)) (congrArg (fun x => x.2.1) hwe) (congrArg (fun x => x.2.2) hwe)
            · simp at hws2; rcases hws2 with h | h
              · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
              · exact handleWarp tid 16 (6 + 2 * k + prefQCount qCh T k + (if prefQ qCh T k then 1 else 0) + 1)
                  htid (by omega) hu16 hlist (hwa_wr _ (congrArg Prod.fst h))
                  (by rw [congrArg (fun x => x.2.1) h]; dsimp; split_ifs <;> push_cast <;> omega)
                  (by rw [congrArg (fun x => x.2.2) h, hwr.2.2])
            · by_cases hL : (tid == 512) = true
              · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hldr
                rcases hldr with h | h | h <;> exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
              · simp only [hL, ↓reduceIte] at hldr; cases hldr
        · simp only [hT, ↓reduceIte] at htail; cases htail
    · -- tmaGProg
      set g := (tid - 512) / 32
      have hg1 : 1 ≤ g := by omega
      have hg4 : g < 4 := by omega
      have huG : tid / 32 = 16 + g := by omega
      unfold tmaGProg mkBar0 mkWarpSync at hmem; simp only [List.mem_append] at hmem
      rcases hmem with (((((h0 | h1) | h2) | h3) | hb0) | htail)
      · simp at h0; rcases h0 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid (16 + g) 0 htid (by omega) huG hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp [show ¬(16 + g < 16) by omega, show (16 + g == 16) = false by simp; omega])
      · simp at h1; rcases h1 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid (16 + g) 1 htid (by omega) huG hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp [show ¬(16 + g < 16) by omega, show (16 + g == 16) = false by simp; omega])
      · simp at h2; rcases h2 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid (16 + g) 2 htid (by omega) huG hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp [show ¬(16 + g < 16) by omega, show (16 + g == 16) = false by simp; omega])
      · simp at h3; rcases h3 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · exact handleWarp tid (16 + g) 3 htid (by omega) huG hlist (hwa_wr _ (congrArg Prod.fst h)) (congrArg (fun x => x.2.1) h) (by rw [congrArg (fun x => x.2.2) h]; unfold warpRank; simp [show ¬(16 + g < 16) by omega, show (16 + g == 16) = false by simp; omega])
      · simp at hb0; rcases hb0 with h | h
        · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
        · have ho := hwa_wr _ (congrArg Prod.fst h); subst ho
          have hn := congrArg (fun x => x.2.1) h
          rw [hn, mqaPhases_bar0] at hphR; dsimp at hphR; omega
      · by_cases hT : 0 < T
        · simp only [hT, ↓reduceIte] at htail
          rcases List.mem_flatMap.mp htail with ⟨k, hkR, hkm⟩
          have hk : k < T := List.mem_range.mp hkR
          unfold tmaGIter mkWarpSync at hkm; simp only [List.mem_append] at hkm
          rcases hkm with hqp | (((hws1 | hwe) | hws2) | hldr)
          · by_cases hp : prefQ qCh T k = true
            · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hqp
              exact handleTmaQ tid g k hg4 (by omega) (by omega) hk hp hlist
                (hwa_wp _ _ (congrArg Prod.fst hqp)) (congrArg (fun x => x.2.1) hqp) (congrArg (fun x => x.2.2) hqp)
            · simp only [hp, ↓reduceIte] at hqp; cases hqp
          · simp at hws1; rcases hws1 with h | h
            · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
            · exact handleWarp tid (16 + g) (4 + 2 * k) htid (by omega) huG hlist
                (hwa_wr _ (congrArg Prod.fst h)) (by rw [congrArg (fun x => x.2.1) h]; dsimp)
                (by rw [congrArg (fun x => x.2.2) h]; dsimp; have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 0) hg1 (by omega); simp at this; omega)
          · simp at hwe
            exact handleTmaKV tid g k hg4 (by omega) (by omega) hk hlist
              (hwa_wp _ _ (congrArg Prod.fst hwe)) (congrArg (fun x => x.2.1) hwe) (congrArg (fun x => x.2.2) hwe)
          · simp at hws2; rcases hws2 with h | h
            · exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
            · exact handleWarp tid (16 + g) (4 + 2 * k + 1) htid (by omega) huG hlist
                (hwa_wr _ (congrArg Prod.fst h)) (by rw [congrArg (fun x => x.2.1) h]; dsimp)
                (by rw [congrArg (fun x => x.2.2) h]; dsimp; have := warpRank_tmaG_iter (T := T) (qCh := qCh) (k := k) (d := 1) hg1 (by omega); simp at this; omega)
          · by_cases hL : (tid % 32 == 0) = true
            · simp only [hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hldr
              rcases hldr with h | h | h <;> exact absurd (congrArg Prod.fst h) (hwa_nc _ _)
            · simp only [hL, ↓reduceIte] at hldr; cases hldr
        · simp only [hT, ↓reduceIte] at htail; cases htail
  · -- Copy threads: every waitParity is on oCopy* with phases = 1 and num = 0, contradicting `0 + 1 < 1`
    exfalso
    have handleCpG : ∀ g', g' < 4 → (allThreadsR T qCh)[w.1.1]'w.1.2 ∈ tmaGCopies T g' → False := by
      intro g' hg' hgc; unfold tmaGCopies at hgc; split_ifs at hgc with hT
      · rcases List.mem_flatMap.mp hgc with ⟨k, hkR, hkm⟩
        have hk : k < T := List.mem_range.mp hkR
        simp at hkm; rcases hkm with he | he <;> (
          rw [he] at hmem; simp at hmem
          rcases hmem with h | h
          · have ho := hwa_wp _ _ (congrArg Prod.fst h); subst ho
            have hn := congrArg (fun x => x.2.1) h
            first
              | (rw [hn, mqaPhases_copyKV qCh hg' hk] at hphR; dsimp at hphR; omega)
              | (rw [hn, mqaPhases_copyKVS qCh hg' hk] at hphR; dsimp at hphR; omega)
          · exact hwa_nc _ _ (congrArg Prod.fst h))
      · cases hgc
    rcases List.mem_append.mp hcp with h123 | h3
    · rcases List.mem_append.mp h123 with h12 | h2
      · rcases List.mem_append.mp h12 with h0 | h1
        · unfold tma0Copies at h0; split_ifs at h0 with hT
          · rcases List.mem_append.mp h0 with hpre | hlp
            · simp at hpre; rcases hpre with he | he <;> (
                rw [he] at hmem; simp at hmem
                rcases hmem with h | h
                · have ho := hwa_wp _ _ (congrArg Prod.fst h); subst ho
                  have hn := congrArg (fun x => x.2.1) h
                  first
                    | (rw [hn, mqaPhases_copyQ0 hT] at hphR; dsimp at hphR; omega)
                    | (rw [hn, mqaPhases_copyW0 hT] at hphR; dsimp at hphR; omega)
                · exact hwa_nc _ _ (congrArg Prod.fst h))
            · rcases List.mem_flatMap.mp hlp with ⟨k, hkR, hkm⟩
              have hk : k < T := List.mem_range.mp hkR
              rcases List.mem_append.mp hkm with hq | hkv
              · by_cases hp : prefQ qCh T k = true
                · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with he | he <;> (
                    rw [he] at hmem; simp at hmem
                    rcases hmem with h | h
                    · have ho := hwa_wp _ _ (congrArg Prod.fst h); subst ho
                      have hn := congrArg (fun x => x.2.1) h
                      first
                        | (rw [hn, mqaPhases_copyQ qCh hk hp] at hphR; dsimp at hphR; omega)
                        | (rw [hn, mqaPhases_copyW qCh hk hp] at hphR; dsimp at hphR; omega)
                    · exact hwa_nc _ _ (congrArg Prod.fst h))
                · simp only [hp, ↓reduceIte] at hq; cases hq
              · simp at hkv; rcases hkv with he | he <;> (
                  rw [he] at hmem; simp at hmem
                  rcases hmem with h | h
                  · have ho := hwa_wp _ _ (congrArg Prod.fst h); subst ho
                    have hn := congrArg (fun x => x.2.1) h
                    first
                      | (rw [hn, mqaPhases_copyKV qCh (by omega) hk] at hphR; dsimp at hphR; omega)
                      | (rw [hn, mqaPhases_copyKVS qCh (by omega) hk] at hphR; dsimp at hphR; omega)
                  · exact hwa_nc _ _ (congrArg Prod.fst h))
          · cases h0
        · exact handleCpG 1 (by omega) h1
      · exact handleCpG 2 (by omega) h2
    · exact handleCpG 3 (by omega) h3

/-! ## 10. Master General Multi-Ring MQA Pipeline DLF Theorem -/

/-- **Master General MQA Pipeline Deadlock-Freedom Theorem**:
For ANY task count `T : Nat` and ANY Q-transition indicator `qCh : Nat → Bool` with
`0 < T → qCh 0 = true`, the 640-thread warp-specialized multi-ring MQA pipeline satisfies all
six `SyncModel` conditions (`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`,
`WellNumbered`), and therefore is deadlock-free and terminating. -/
theorem mqaModel_conditions (T : Nat) (qCh : Nat → Bool) (hq0 : 0 < T → qCh 0 = true) :
    (mqaModel T qCh).Exact (mqaPlan T qCh) ∧
    (mqaModel T qCh).Enough (mqaPlan T qCh) ∧
    (mqaModel T qCh).NoEarlyArrival (mqaPlan T qCh) ∧
    (mqaModel T qCh).NoLapping (mqaPlan T qCh) ∧
    (mqaModel T qCh).NoCircularWait (mqaPlan T qCh) ∧
    (mqaModel T qCh).WellNumbered (mqaPlan T qCh) :=
  ⟨mqa_exact T qCh hq0, mqa_enough hq0, mqa_noEarlyArrival T qCh hq0,
   mqa_noLapping T qCh hq0, mqa_noCircularWait hq0, mqa_wellNumbered T qCh hq0⟩

end PtxSem.Symbolic.Reconstruct.DlfDrf.MqaPipe
