import PtxSem.Symbolic.SymTerm
import Reconstruct.DlfDrf.Summary

/-!
# SWAR / GMP-SIMD 64-Bit-Lane Packed `Nat` Vector Evaluator

Packs all `ntid` threads' 32-bit values into a single arbitrary-precision `Nat` with 64 bits per
thread lane (bits `0..31` = unsigned 32-bit lane value, bits `32..63` = zero guard band).

Inside the pure Lean 4 kernel (`decide +kernel`, zero `native_decide`, zero extra axioms), every
32-bit arithmetic / bitwise / shift / comparison / select operation across all `ntid` threads
reduces via native C++ GMP primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.land`, `Nat.lor`,
`Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight`) in O(1) kernel reduction steps instead of O(ntid).
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.DlfDrf.SimdVec

open PtxSem.Semantics PtxSem.Symbolic

/-- Extract the unsigned 32-bit value of lane `t` from a 64-bit-lane packed `Nat`. -/
def simdLane (v t : Nat) : Nat := (v >>> (64 * t)) % 2 ^ 32

/-- Fast kernel-friendly lane extraction using `Nat.land` / `Nat.shiftRight` / `Nat.mul`. -/
def simdLaneFast (v t : Nat) : Nat :=
  Nat.land (Nat.shiftRight v (Nat.mul 64 t)) 4294967295

theorem simdLaneFast_eq (v t : Nat) : simdLaneFast v t = simdLane v t := by
  unfold simdLaneFast simdLane
  have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
  rw [show Nat.land (Nat.shiftRight v (Nat.mul 64 t)) 4294967295 =
      (v >>> (64 * t)) &&& (2 ^ 32 - 1) from by rw [h429]; rfl]
  exact Nat.and_two_pow_sub_one_eq_mod (v >>> (64 * t)) 32

/-- Every lane `k < ntid` has upper 32 guard bits (`32..63`) zero, and all bits `≥ 64 * ntid` are zero. -/
def Simd32Clean (ntid v : Nat) : Prop :=
  v < 2 ^ (64 * ntid) ∧ ∀ k j, 32 ≤ j → j < 64 → v.testBit (64 * k + j) = false

/-- Every lane holds a 0/1 boolean and all bits `≥ 64 * ntid` are zero. -/
def SimdBoolClean (ntid v : Nat) : Prop :=
  v < 2 ^ (64 * ntid) ∧ ∀ k j, 1 ≤ j → j < 64 → v.testBit (64 * k + j) = false

theorem SimdBoolClean.toClean {ntid v : Nat} (hb : SimdBoolClean ntid v) : Simd32Clean ntid v :=
  ⟨hb.1, fun k j hj1 hj2 => hb.2 k j (by omega) hj2⟩

theorem simdLane_lt (v t : Nat) : simdLane v t < 2 ^ 32 :=
  Nat.mod_lt _ (by decide)

theorem simdLane_testBit (v t j : Nat) :
    (simdLane v t).testBit j = (decide (j < 32) && v.testBit (64 * t + j)) := by
  unfold simdLane
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem lt_two_pow_of_testBit_zero {v n : Nat} (h : ∀ idx, n ≤ idx → v.testBit idx = false) :
    v < 2 ^ n := by
  have hEq : v = v % 2 ^ n := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_mod_two_pow]
    by_cases hlt : idx < n
    · simp [hlt]
    · simp [hlt, h idx (by omega)]
  rw [hEq]; exact Nat.mod_lt v (Nat.two_pow_pos _)

/-- Strict `Nat` literal forcing in the Lean 4 kernel: forces a `Nat` thunk down to `0` or `m + 1`. -/
def forceNatK {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNatK_eq {α : Type} (n : Nat) (k : Nat → α) : forceNatK n k = k n := by
  cases n <;> rfl

/-- Build a packed `Nat` with constant `c` in every 64-bit lane `0..n-1`. -/
def mkLaneConst (c : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => mkLaneConst c n (Nat.lor (Nat.shiftLeft acc 64) c)

/-- Build a packed `Nat` with lane `t` equal to `t` for `t ∈ [0, n)`. -/
def mkTidLane : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => mkTidLane n (Nat.lor (Nat.shiftLeft acc 64) n)

private theorem testBit_lor_shift64 {acc c : Nat} (hc : c < 2 ^ 64) (idx : Nat) :
    (Nat.lor (Nat.shiftLeft acc 64) c).testBit idx =
      if idx < 64 then c.testBit idx else acc.testBit (idx - 64) := by
  change ((acc <<< 64) ||| c).testBit idx = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hlt : idx < 64
  · have hge : ¬ (64 ≤ idx) := by omega
    simp [hlt, hge]
  · have hge : 64 ≤ idx := by omega
    have hc0 : c.testBit idx = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hge))
    simp [hlt, hge, hc0]

theorem mkLaneConst_testBit {c : Nat} (hc : c < 2 ^ 64) :
    ∀ (n acc k j : Nat), j < 64 →
      (mkLaneConst c n acc).testBit (64 * k + j) =
        if k < n then c.testBit j else acc.testBit (64 * (k - n) + j)
  | 0, acc, k, j, _ => by simp [mkLaneConst]
  | n + 1, acc, k, j, hj => by
    unfold mkLaneConst
    rw [mkLaneConst_testBit hc n (Nat.lor (Nat.shiftLeft acc 64) c) k j hj]
    by_cases hkn : k < n
    · have hkn1 : k < n + 1 := by omega
      simp [hkn, hkn1]
    · by_cases hkeq : k = n
      · subst hkeq
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
        rw [testBit_lor_shift64 hc j, if_pos hj]
      · have hnot1 : ¬ (k < n + 1) := by omega
        have hge64 : ¬ (64 * (k - n) + j < 64) := by omega
        simp only [hkn, hnot1, ↓reduceIte]
        rw [testBit_lor_shift64 hc, if_neg hge64]
        congr 1; omega

theorem mkLaneConst_zero_testBit {c : Nat} (hc : c < 2 ^ 64) (n k j : Nat) (hj : j < 64) :
    (mkLaneConst c n 0).testBit (64 * k + j) = if k < n then c.testBit j else false := by
  rw [mkLaneConst_testBit hc n 0 k j hj]
  split_ifs <;> simp

theorem mkLaneConst_zero_lt {c : Nat} (hc : c < 2 ^ 64) (n : Nat) :
    mkLaneConst c n 0 < 2 ^ (64 * n) := by
  apply lt_two_pow_of_testBit_zero; intro idx hidx
  have hEq : idx = 64 * (idx / 64) + idx % 64 := by omega
  rw [hEq, mkLaneConst_zero_testBit hc n (idx / 64) (idx % 64) (by omega), if_neg (by omega)]

theorem mkTidLane_testBit :
    ∀ (n acc k j : Nat), n < 2 ^ 32 → j < 64 →
      (mkTidLane n acc).testBit (64 * k + j) =
        if k < n then k.testBit j else acc.testBit (64 * (k - n) + j)
  | 0, acc, k, j, _, _ => by simp [mkTidLane]
  | n + 1, acc, k, j, hn, hj => by
    have hn64 : n < 2 ^ 64 := by omega
    unfold mkTidLane
    rw [mkTidLane_testBit n (Nat.lor (Nat.shiftLeft acc 64) n) k j (by omega) hj]
    by_cases hkn : k < n
    · have hkn1 : k < n + 1 := by omega
      simp [hkn, hkn1]
    · by_cases hkeq : k = n
      · subst hkeq
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
        rw [testBit_lor_shift64 hn64 j, if_pos hj]
      · have hnot1 : ¬ (k < n + 1) := by omega
        have hge64 : ¬ (64 * (k - n) + j < 64) := by omega
        simp only [hkn, hnot1, ↓reduceIte]
        rw [testBit_lor_shift64 hn64, if_neg hge64]
        congr 1; omega

/-- Precomputed per-CTA SIMD lane masks for `ntid` threads. -/
structure SimdConsts where
  ntid    : Nat
  ones    : Nat
  mask32  : Nat
  carry32 : Nat
  sign32  : Nat
  tidSimd : Nat
  deriving Inhabited

def mkSimdConsts (ntid : Nat) : SimdConsts :=
  { ntid
    ones    := mkLaneConst 1 ntid 0
    mask32  := mkLaneConst 4294967295 ntid 0
    carry32 := mkLaneConst 4294967296 ntid 0
    sign32  := mkLaneConst 2147483648 ntid 0
    tidSimd := mkTidLane ntid 0 }

def mkSimdConstsK {α : Type} (ntid : Nat) (k : SimdConsts → α) : α :=
  forceNatK (mkLaneConst 1 ntid 0) fun ones =>
  forceNatK (mkLaneConst 4294967295 ntid 0) fun mask32 =>
  forceNatK (mkLaneConst 4294967296 ntid 0) fun carry32 =>
  forceNatK (mkLaneConst 2147483648 ntid 0) fun sign32 =>
  forceNatK (mkTidLane ntid 0) fun tidSimd =>
    k { ntid, ones, mask32, carry32, sign32, tidSimd }

theorem mkSimdConstsK_eq {α : Type} (ntid : Nat) (k : SimdConsts → α) :
    mkSimdConstsK ntid k = k (mkSimdConsts ntid) := by
  unfold mkSimdConstsK mkSimdConsts
  simp only [forceNatK_eq]

private theorem testBit_4294967295 (j : Nat) : (4294967295 : Nat).testBit j = decide (j < 32) := by
  have h : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

private theorem testBit_1 (j : Nat) : (1 : Nat).testBit j = decide (j = 0) := by
  cases j with
  | zero => decide
  | succ j' =>
    have hlt : 1 < 2 ^ (j' + 1) := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow hlt]

private theorem testBit_2147483648 (j : Nat) : (2147483648 : Nat).testBit j = decide (j = 31) := by
  have h : (2147483648 : Nat) = 2 ^ 31 := by decide
  rw [h, Nat.testBit_two_pow]; by_cases hj : j = 31 <;> simp [hj, eq_comm]

private theorem testBit_4294967296 (j : Nat) : (4294967296 : Nat).testBit j = decide (j = 32) := by
  have h : (4294967296 : Nat) = 2 ^ 32 := by decide
  rw [h, Nat.testBit_two_pow]; by_cases hj : j = 32 <;> simp [hj, eq_comm]

theorem mask32_testBit (ntid k j : Nat) (hj : j < 64) :
    (mkSimdConsts ntid).mask32.testBit (64 * k + j) = (decide (k < ntid) && decide (j < 32)) := by
  unfold mkSimdConsts; dsimp only
  rw [mkLaneConst_zero_testBit (by decide) ntid k j hj, testBit_4294967295]
  by_cases hk : k < ntid <;> simp [hk]

theorem ones_testBit (ntid k j : Nat) (hj : j < 64) :
    (mkSimdConsts ntid).ones.testBit (64 * k + j) = (decide (k < ntid) && decide (j = 0)) := by
  unfold mkSimdConsts; dsimp only
  rw [mkLaneConst_zero_testBit (by decide) ntid k j hj, testBit_1]
  by_cases hk : k < ntid <;> simp [hk]

theorem sign32_testBit (ntid k j : Nat) (hj : j < 64) :
    (mkSimdConsts ntid).sign32.testBit (64 * k + j) = (decide (k < ntid) && decide (j = 31)) := by
  unfold mkSimdConsts; dsimp only
  rw [mkLaneConst_zero_testBit (by decide) ntid k j hj, testBit_2147483648]
  by_cases hk : k < ntid <;> simp [hk]

theorem carry32_testBit (ntid k j : Nat) (hj : j < 64) :
    (mkSimdConsts ntid).carry32.testBit (64 * k + j) = (decide (k < ntid) && decide (j = 32)) := by
  unfold mkSimdConsts; dsimp only
  rw [mkLaneConst_zero_testBit (by decide) ntid k j hj, testBit_4294967296]
  by_cases hk : k < ntid <;> simp [hk]

theorem tidSimd_clean {ntid : Nat} (hnt : ntid < 2 ^ 32) : Simd32Clean ntid (mkSimdConsts ntid).tidSimd := by
  constructor
  · apply lt_two_pow_of_testBit_zero; intro idx hidx
    have hEq : idx = 64 * (idx / 64) + idx % 64 := by omega
    unfold mkSimdConsts; dsimp only
    rw [hEq, mkTidLane_testBit ntid 0 (idx / 64) (idx % 64) hnt (by omega), if_neg (by omega)]; simp
  · intro k j hj1 hj2
    unfold mkSimdConsts; dsimp only
    rw [mkTidLane_testBit ntid 0 k j hnt hj2]
    split_ifs with hk
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : k < 2 ^ 32) (Nat.pow_le_pow_right (by decide) hj1))
    · simp

theorem tidSimd_lane {ntid t : Nat} (hnt : ntid < 2 ^ 32) (ht : t < ntid) :
    simdLane (mkSimdConsts ntid).tidSimd t = t := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [simdLane_testBit]
  by_cases hj : j < 32
  · unfold mkSimdConsts; dsimp only
    rw [decide_eq_true hj, Bool.true_and, mkTidLane_testBit ntid 0 t j hnt (by omega), if_pos ht]
  · rw [decide_eq_false hj, Bool.false_and]
    symm; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : t < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega)))

/-! ### Core Masking & Cleanliness Lemmas -/

theorem land_mask32_clean (ntid x : Nat) : Simd32Clean ntid (Nat.land x (mkSimdConsts ntid).mask32) := by
  constructor
  · apply lt_two_pow_of_testBit_zero; intro idx hidx
    change (x &&& (mkSimdConsts ntid).mask32).testBit idx = false
    have hEq : idx = 64 * (idx / 64) + idx % 64 := by omega
    rw [Nat.testBit_and, hEq, mask32_testBit ntid (idx / 64) (idx % 64) (by omega),
        decide_eq_false (by omega : ¬ idx / 64 < ntid), Bool.false_and, Bool.and_false]
  · intro k j hj1 hj2
    change (x &&& (mkSimdConsts ntid).mask32).testBit (64 * k + j) = false
    rw [Nat.testBit_and, mask32_testBit ntid k j hj2, decide_eq_false (by omega : ¬ j < 32), Bool.and_false, Bool.and_false]

theorem land_mask32_lane {ntid x t : Nat} (ht : t < ntid) :
    simdLane (Nat.land x (mkSimdConsts ntid).mask32) t = simdLane x t := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [simdLane_testBit, simdLane_testBit]
  by_cases hj : j < 32
  · change (decide (j < 32) && (x &&& (mkSimdConsts ntid).mask32).testBit (64 * t + j)) = _
    rw [Nat.testBit_and, mask32_testBit ntid t j (by omega), decide_eq_true ht, decide_eq_true hj]
    simp
  · simp [hj]

theorem land_ones_boolClean (ntid x : Nat) : SimdBoolClean ntid (Nat.land x (mkSimdConsts ntid).ones) := by
  constructor
  · apply lt_two_pow_of_testBit_zero; intro idx hidx
    change (x &&& (mkSimdConsts ntid).ones).testBit idx = false
    have hEq : idx = 64 * (idx / 64) + idx % 64 := by omega
    rw [Nat.testBit_and, hEq, ones_testBit ntid (idx / 64) (idx % 64) (by omega),
        decide_eq_false (by omega : ¬ idx / 64 < ntid), Bool.false_and, Bool.and_false]
  · intro k j hj1 hj2
    change (x &&& (mkSimdConsts ntid).ones).testBit (64 * k + j) = false
    rw [Nat.testBit_and, ones_testBit ntid k j hj2, decide_eq_false (by omega : ¬ j = 0), Bool.and_false, Bool.and_false]

theorem land_ones_lane {ntid x t : Nat} (ht : t < ntid) :
    simdLane (Nat.land x (mkSimdConsts ntid).ones) t = if x.testBit (64 * t) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [simdLane_testBit]
  cases j with
  | zero =>
    change (decide (0 < 32) && (x &&& (mkSimdConsts ntid).ones).testBit (64 * t + 0)) = _
    rw [Nat.testBit_and, ones_testBit ntid t 0 (by decide), decide_eq_true ht]
    cases x.testBit (64 * t) <;> decide
  | succ j' =>
    by_cases hj : j' + 1 < 32
    · change (decide (j' + 1 < 32) && (x &&& (mkSimdConsts ntid).ones).testBit (64 * t + (j' + 1))) = _
      rw [Nat.testBit_and, ones_testBit ntid t (j' + 1) (by omega)]
      simp only [Nat.succ_ne_zero, decide_false, Bool.and_false]
      cases x.testBit (64 * t) <;> simp [testBit_1]
    · simp only [decide_eq_false hj, Bool.false_and]
      cases x.testBit (64 * t) <;> simp [testBit_1]

/-! ### Bitwise Ops (`and`, `or`, `xor`, `shl`, `shr`) -/

theorem simd_and_clean {ntid a b : Nat} (ha : Simd32Clean ntid a) : Simd32Clean ntid (Nat.land a b) := by
  constructor
  · apply lt_two_pow_of_testBit_zero; intro idx hidx
    change (a &&& b).testBit idx = false
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by decide) hidx)), Bool.false_and]
  · intro k j hj1 hj2
    change (a &&& b).testBit (64 * k + j) = false
    rw [Nat.testBit_and, ha.2 k j hj1 hj2, Bool.false_and]

theorem simd_or_clean {ntid a b : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) : Simd32Clean ntid (Nat.lor a b) := by
  constructor
  · apply lt_two_pow_of_testBit_zero; intro idx hidx
    change (a ||| b).testBit idx = false
    rw [Nat.testBit_or,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by decide) hidx)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb.1 (Nat.pow_le_pow_right (by decide) hidx))]; rfl
  · intro k j hj1 hj2
    change (a ||| b).testBit (64 * k + j) = false
    rw [Nat.testBit_or, ha.2 k j hj1 hj2, hb.2 k j hj1 hj2]; rfl

theorem simd_xor_clean {ntid a b : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) : Simd32Clean ntid (Nat.xor a b) := by
  constructor
  · apply lt_two_pow_of_testBit_zero; intro idx hidx
    change (a ^^^ b).testBit idx = false
    rw [Nat.testBit_xor,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha.1 (Nat.pow_le_pow_right (by decide) hidx)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb.1 (Nat.pow_le_pow_right (by decide) hidx))]; rfl
  · intro k j hj1 hj2
    change (a ^^^ b).testBit (64 * k + j) = false
    rw [Nat.testBit_xor, ha.2 k j hj1 hj2, hb.2 k j hj1 hj2]; rfl

theorem simd_and_lane (a b t : Nat) : simdLane (Nat.land a b) t = simdLane a t &&& simdLane b t := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, simdLane_testBit, simdLane_testBit, simdLane_testBit]
  change (decide (j < 32) && (a &&& b).testBit (64 * t + j)) = _
  rw [Nat.testBit_and]
  by_cases hj : j < 32 <;> simp [hj]

theorem simd_or_lane (a b t : Nat) : simdLane (Nat.lor a b) t = simdLane a t ||| simdLane b t := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, simdLane_testBit, simdLane_testBit, simdLane_testBit]
  change (decide (j < 32) && (a ||| b).testBit (64 * t + j)) = _
  rw [Nat.testBit_or]
  by_cases hj : j < 32 <;> simp [hj]

theorem simd_xor_lane (a b t : Nat) : simdLane (Nat.xor a b) t = simdLane a t ^^^ simdLane b t := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_xor, simdLane_testBit, simdLane_testBit, simdLane_testBit]
  change (decide (j < 32) && (a ^^^ b).testBit (64 * t + j)) = _
  rw [Nat.testBit_xor]
  by_cases hj : j < 32 <;> simp [hj]

theorem simd_shl_lane {ntid a s t : Nat} (ha : Simd32Clean ntid a) (hs : s ≤ 31) (ht : t < ntid) :
    simdLane (Nat.land (Nat.shiftLeft a s) (mkSimdConsts ntid).mask32) t =
      (simdLane a t * 2 ^ s) % 2 ^ 32 := by
  rw [land_mask32_lane ht]
  apply Nat.eq_of_testBit_eq; intro j
  rw [simdLane_testBit, Nat.testBit_mod_two_pow, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases hj : j < 32
  · simp only [decide_eq_true hj, Bool.true_and]
    change (a <<< s).testBit (64 * t + j) = _
    rw [Nat.testBit_shiftLeft]
    by_cases hjs : s ≤ j
    · have hle : s ≤ 64 * t + j := by omega
      rw [decide_eq_true hle, decide_eq_true hjs, Bool.true_and, Bool.true_and, simdLane_testBit]
      have hjms : j - s < 32 := by omega
      rw [decide_eq_true hjms, Bool.true_and]
      congr 1; omega
    · rw [decide_eq_false hjs, Bool.false_and]
      by_cases hle : s ≤ 64 * t + j
      · cases t with
        | zero => omega
        | succ t' =>
          rw [decide_eq_true hle, Bool.true_and]
          have heq : 64 * (t' + 1) + j - s = 64 * t' + (64 + j - s) := by omega
          rw [heq]; exact ha.2 t' (64 + j - s) (by omega) (by omega)
      · rw [decide_eq_false hle, Bool.false_and]
  · simp [hj]

theorem simd_shrU_lane {ntid a s t : Nat} (ha : Simd32Clean ntid a) (hs : s ≤ 31) (ht : t < ntid) :
    simdLane (Nat.land (Nat.shiftRight a s) (mkSimdConsts ntid).mask32) t =
      simdLane a t / 2 ^ s := by
  rw [land_mask32_lane ht]
  apply Nat.eq_of_testBit_eq; intro j
  rw [simdLane_testBit, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, simdLane_testBit]
  by_cases hj : j < 32
  · change (decide (j < 32) && (a >>> s).testBit (64 * t + j)) = _
    rw [Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and]
    by_cases hjs : s + j < 32
    · rw [decide_eq_true hjs, Bool.true_and]; congr 1; omega
    · rw [decide_eq_false hjs, Bool.false_and]
      have heq : s + (64 * t + j) = 64 * t + (s + j) := by omega
      rw [heq]; exact ha.2 t (s + j) (by omega) (by omega)
  · simp only [decide_eq_false hj, Bool.false_and]
    rw [decide_eq_false (by omega : ¬ s + j < 32), Bool.false_and]

/-! ### No-Carry Arithmetic Lemmas (`add`, `mul`, `bcast`, `sub`, `shrS`, `selp`, `setp`) -/

private theorem simdClean_mod_eq {ntid a : Nat} (ha : Simd32Clean ntid a) (t : Nat) :
    a % 2 ^ (64 * (t + 1)) = a % 2 ^ (64 * t + 32) := by
  apply Nat.eq_of_testBit_eq; intro idx
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h1 : idx < 64 * t + 32
  · have h2 : idx < 64 * (t + 1) := by omega
    simp [h1, h2]
  · by_cases h2 : idx < 64 * (t + 1)
    · simp only [decide_eq_true h2, decide_eq_false h1, Bool.true_and, Bool.false_and]
      have heq : idx = 64 * t + (idx - 64 * t) := by omega
      rw [heq]; exact ha.2 t (idx - 64 * t) (by omega) (by omega)
    · simp [h1, h2]

theorem simdClean_mod_lt {ntid a : Nat} (ha : Simd32Clean ntid a) (t : Nat) :
    a % 2 ^ (64 * (t + 1)) < 2 ^ (64 * t + 32) := by
  rw [simdClean_mod_eq ha t]
  exact Nat.mod_lt a (Nat.two_pow_pos _)

theorem simd_add_div {ntid a b : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (t : Nat) :
    (a + b) / 2 ^ (64 * t) = a / 2 ^ (64 * t) + b / 2 ^ (64 * t) := by
  cases t with
  | zero => simp
  | succ t' =>
    have haLt := simdClean_mod_lt ha t'
    have hbLt := simdClean_mod_lt hb t'
    have hpow : 2 ^ (64 * t' + 32) + 2 ^ (64 * t' + 32) ≤ 2 ^ (64 * (t' + 1)) := by
      have h1 : 2 ^ (64 * t' + 32) + 2 ^ (64 * t' + 32) = 2 ^ (64 * t' + 33) := by
        rw [show 64 * t' + 33 = (64 * t' + 32) + 1 by omega, Nat.pow_succ]; ring
      rw [h1]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hsum : a % 2 ^ (64 * (t' + 1)) + b % 2 ^ (64 * (t' + 1)) < 2 ^ (64 * (t' + 1)) := by omega
    rw [Nat.add_div (Nat.two_pow_pos _), if_neg (by omega), Nat.add_zero]

theorem simd_add_lane {ntid a b t : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (ht : t < ntid) :
    simdLane (Nat.land (Nat.add a b) (mkSimdConsts ntid).mask32) t =
      (simdLane a t + simdLane b t) % 2 ^ 32 := by
  rw [land_mask32_lane ht]
  unfold simdLane
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  change ((a + b) / 2 ^ (64 * t)) % 2 ^ 32 = _
  rw [simd_add_div ha hb t, Nat.add_mod]

theorem simd_mul_scalar_div {ntid a y : Nat} (ha : Simd32Clean ntid a) (hy : y < 2 ^ 32) (t : Nat) :
    (a * y) / 2 ^ (64 * t) = (a / 2 ^ (64 * t)) * y := by
  cases t with
  | zero => simp
  | succ t' =>
    set M := 2 ^ (64 * (t' + 1))
    have hMpos : 0 < M := Nat.two_pow_pos _
    have hdecomp : a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
    have hrem : a % M * y < M := by
      have h1 : a % M < 2 ^ (64 * t' + 32) := simdClean_mod_lt ha t'
      have h2 : 2 ^ (64 * t' + 32) * 2 ^ 32 = M := by
        rw [← Nat.pow_add]; rfl
      calc a % M * y < 2 ^ (64 * t' + 32) * 2 ^ 32 :=
            Nat.mul_lt_mul_of_lt_of_lt h1 hy
        _ = M := h2
    calc (a * y) / M
        = ((M * (a / M) + a % M) * y) / M := by rw [← hdecomp]
      _ = (M * ((a / M) * y) + a % M * y) / M := by rw [Nat.add_mul, Nat.mul_assoc]
      _ = (a / M) * y + (a % M * y) / M := Nat.mul_add_div hMpos _ _
      _ = (a / M) * y := by rw [Nat.div_eq_of_lt hrem, Nat.add_zero]

theorem simd_mul_scalar_lane {ntid a y t : Nat} (ha : Simd32Clean ntid a) (hy : y < 2 ^ 32) (ht : t < ntid) :
    simdLane (Nat.land (Nat.mul a y) (mkSimdConsts ntid).mask32) t =
      (simdLane a t * y) % 2 ^ 32 := by
  rw [land_mask32_lane ht]
  unfold simdLane
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  change ((a * y) / 2 ^ (64 * t)) % 2 ^ 32 = _
  rw [simd_mul_scalar_div ha hy t, Nat.mul_mod, Nat.mod_eq_of_lt hy]

theorem simd_mul_bool_clean {ntid a y : Nat} (ha : SimdBoolClean ntid a) (hy : y < 2 ^ 32) :
    Simd32Clean ntid (a * y) := by
  have haC : Simd32Clean ntid a := ha.toClean
  have hMod : ∀ k, (a / 2 ^ (64 * k)) % 2 ^ 64 < 2 := by
    intro k
    have hEq : (a / 2 ^ (64 * k)) % 2 ^ 64 = (a / 2 ^ (64 * k)) % 2 ^ 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi64 : i < 64
        · simp only [decide_eq_true hi64, decide_eq_false (by omega : ¬ i < 1), Bool.true_and, Bool.false_and]
          rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
          exact ha.2 k i (by omega) hi64
        · simp [hi64, show ¬ i < 1 by omega]
    rw [hEq]; exact Nat.mod_lt _ (by decide)
  constructor
  · cases ntid with
    | zero =>
      have ha0 : a = 0 := by have := ha.1; simp at this; omega
      subst ha0; simp
    | succ n' =>
      have haLt : a < 2 ^ (64 * n' + 32) := by
        have h1 : a = a % 2 ^ (64 * (n' + 1)) := (Nat.mod_eq_of_lt ha.1).symm
        rw [h1]; exact simdClean_mod_lt haC n'
      have h2 : 2 ^ (64 * n' + 32) * 2 ^ 32 = 2 ^ (64 * (n' + 1)) := by rw [← Nat.pow_add]; rfl
      calc a * y < 2 ^ (64 * n' + 32) * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt haLt hy
        _ = 2 ^ (64 * (n' + 1)) := h2
  · intro k j hj1 hj2
    have hdiv : (a * y) / 2 ^ (64 * k) = (a / 2 ^ (64 * k)) * y := simd_mul_scalar_div haC hy k
    have hlane := hMod k
    have hmod64 : ((a * y) / 2 ^ (64 * k)) % 2 ^ 64 < 2 ^ 32 := by
      rw [hdiv]
      have h1 : (a / 2 ^ (64 * k) * y) % 2 ^ 64 = ((a / 2 ^ (64 * k)) % 2 ^ 64 * y) % 2 ^ 64 := by
        rw [Nat.mul_mod, Nat.mod_eq_of_lt (by omega : y < 2 ^ 64)]
      rw [h1]
      have hprod : (a / 2 ^ (64 * k)) % 2 ^ 64 * y < 2 ^ 32 := by
        by_cases h0 : (a / 2 ^ (64 * k)) % 2 ^ 64 = 0
        · rw [h0, Nat.zero_mul]; decide
        · have h1' : (a / 2 ^ (64 * k)) % 2 ^ 64 = 1 := by omega
          rw [h1', Nat.one_mul]; exact hy
      rw [Nat.mod_eq_of_lt (by omega : (a / 2 ^ (64 * k)) % 2 ^ 64 * y < 2 ^ 64)]
      exact hprod
    have htb : ((a * y) / 2 ^ (64 * k) % 2 ^ 64).testBit j = (a * y).testBit (64 * k + j) := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hj2, Bool.true_and,
          ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    rw [← htb]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmod64 (Nat.pow_le_pow_right (by decide) hj1))

theorem ones_boolClean (ntid : Nat) : SimdBoolClean ntid (mkSimdConsts ntid).ones := by
  constructor
  · exact mkLaneConst_zero_lt (by decide) ntid
  · intro k j hj1 hj2
    rw [ones_testBit ntid k j hj2, decide_eq_false (by omega : ¬ j = 0), Bool.and_false]

theorem ones_lane {ntid t : Nat} (ht : t < ntid) : simdLane (mkSimdConsts ntid).ones t = 1 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [simdLane_testBit]
  by_cases hj : j < 32
  · rw [decide_eq_true hj, Bool.true_and, ones_testBit ntid t j (by omega), decide_eq_true ht, Bool.true_and, testBit_1]
  · rw [decide_eq_false hj, Bool.false_and, testBit_1, decide_eq_false (by omega : ¬ j = 0)]

theorem bcast32_clean (ntid : Nat) {y : Nat} (hy : y < 2 ^ 32) :
    Simd32Clean ntid (Nat.mul (mkSimdConsts ntid).ones y) :=
  simd_mul_bool_clean (ones_boolClean ntid) hy

theorem bcast32_lane {ntid y t : Nat} (hy : y < 2 ^ 32) (ht : t < ntid) :
    simdLane (Nat.mul (mkSimdConsts ntid).ones y) t = y := by
  unfold simdLane
  rw [Nat.shiftRight_eq_div_pow]
  change (((mkSimdConsts ntid).ones * y) / 2 ^ (64 * t)) % 2 ^ 32 = y
  rw [simd_mul_scalar_div (ones_boolClean ntid).toClean hy t, Nat.mul_mod]
  have h1 : (mkSimdConsts ntid).ones / 2 ^ (64 * t) % 2 ^ 32 = 1 := by
    simpa [simdLane, Nat.shiftRight_eq_div_pow] using ones_lane ht
  rw [h1, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy]

/-! ### No-Borrow Subtraction (`a + carry32 - b`) -/

private theorem carry32_mod_add_div (ntid : Nat) :
    ∀ t ≤ ntid,
      let C := (mkSimdConsts ntid).carry32
      (∀ b, Simd32Clean ntid b → b % 2 ^ (64 * t) ≤ C % 2 ^ (64 * t)) ∧
      (∀ a, Simd32Clean ntid a → a % 2 ^ (64 * t) + C % 2 ^ (64 * t) < 2 ^ (64 * t) ∨ t = 0) := by
  intro t ht
  set C := (mkSimdConsts ntid).carry32
  induction t with
  | zero => exact ⟨fun _ _ => by simp [Nat.mod_one], fun _ _ => Or.inr rfl⟩
  | succ t' ih =>
    obtain ⟨ihB, _⟩ := ih (by omega)
    have hC_lane : (C / 2 ^ (64 * t')) % 2 ^ 64 = 2 ^ 32 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow]
      by_cases hj : j < 64
      · rw [decide_eq_true hj, Bool.true_and, carry32_testBit ntid t' j hj, decide_eq_true (by omega : t' < ntid), Bool.true_and]
        by_cases h32 : j = 32 <;> simp [h32, eq_comm]
      · simp [hj, show ¬ 32 = j by omega]
    have hC_step : C % 2 ^ (64 * (t' + 1)) = C % 2 ^ (64 * t') + 2 ^ 32 * 2 ^ (64 * t') := by
      have hpow : 2 ^ (64 * (t' + 1)) = 2 ^ (64 * t') * 2 ^ 64 := by rw [← Nat.pow_add]; rfl
      rw [hpow, Nat.mod_mul, hC_lane, Nat.mul_comm (2 ^ 32)]
    constructor
    · intro b hb
      have hb_step : b % 2 ^ (64 * (t' + 1)) = b % 2 ^ (64 * t') + ((b / 2 ^ (64 * t')) % 2 ^ 64) * 2 ^ (64 * t') := by
        have hpow : 2 ^ (64 * (t' + 1)) = 2 ^ (64 * t') * 2 ^ 64 := by rw [← Nat.pow_add]; rfl
        rw [hpow, Nat.mod_mul, Nat.mul_comm (2 ^ (64 * t'))]
      have hb_lane : (b / 2 ^ (64 * t')) % 2 ^ 64 < 2 ^ 32 := by
        have hEq : (b / 2 ^ (64 * t')) % 2 ^ 64 = (b / 2 ^ (64 * t')) % 2 ^ 32 := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hj32 : j < 32
          · simp [hj32, show j < 64 by omega]
          · by_cases hj64 : j < 64
            · simp only [decide_eq_true hj64, decide_eq_false hj32, Bool.true_and, Bool.false_and]
              rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
              exact hb.2 t' j (by omega) hj64
            · simp [hj32, hj64]
        rw [hEq]; exact Nat.mod_lt _ (by decide)
      rw [hb_step, hC_step]
      have h1 := ihB b hb
      have h2 : (b / 2 ^ (64 * t')) % 2 ^ 64 * 2 ^ (64 * t') ≤ 2 ^ 32 * 2 ^ (64 * t') :=
        Nat.mul_le_mul_right _ (Nat.le_of_lt hb_lane)
      omega
    · intro a ha
      left
      have ha_lt : a % 2 ^ (64 * (t' + 1)) < 2 ^ (64 * t' + 32) := simdClean_mod_lt ha t'
      have hC_lt : C % 2 ^ (64 * (t' + 1)) < 2 ^ (64 * t' + 33) := by
        rw [hC_step]
        have h1 : C % 2 ^ (64 * t') < 2 ^ (64 * t') := Nat.mod_lt _ (Nat.two_pow_pos _)
        have h2 : 2 ^ 32 * 2 ^ (64 * t') = 2 ^ (64 * t' + 32) := by rw [← Nat.pow_add]; congr 1; omega
        have h3 : 2 ^ (64 * t') ≤ 2 ^ (64 * t' + 32) := Nat.pow_le_pow_right (by decide) (by omega)
        have h4 : 2 ^ (64 * t' + 32) + 2 ^ (64 * t' + 32) = 2 ^ (64 * t' + 33) := by
          rw [show 64 * t' + 33 = (64 * t' + 32) + 1 by omega, Nat.pow_succ]; ring
        omega
      have hpow : 2 ^ (64 * t' + 32) + 2 ^ (64 * t' + 33) ≤ 2 ^ (64 * (t' + 1)) := by
        have h1 : 2 ^ (64 * t' + 32) + 2 ^ (64 * t' + 33) ≤ 2 ^ (64 * t' + 34) := by
          have ha1 : 2 ^ (64 * t' + 33) = 2 * 2 ^ (64 * t' + 32) := by
            rw [show 64 * t' + 33 = (64 * t' + 32) + 1 by omega, Nat.pow_succ]; ring
          have ha2 : 2 ^ (64 * t' + 34) = 4 * 2 ^ (64 * t' + 32) := by
            rw [show 64 * t' + 34 = (64 * t' + 33) + 1 by omega, Nat.pow_succ, ha1]; ring
          omega
        exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) (by omega))
      omega

private theorem b_div_le_carry32_div {ntid b : Nat} (hb : Simd32Clean ntid b) :
    ∀ k ≤ ntid, b / 2 ^ (64 * k) ≤ (mkSimdConsts ntid).carry32 / 2 ^ (64 * k) := by
  intro k hk
  set C := (mkSimdConsts ntid).carry32
  -- Downward induction on `ntid - k`!
  have hgo : ∀ d, k + d = ntid → b / 2 ^ (64 * k) ≤ C / 2 ^ (64 * k) := by
    intro d
    induction d generalizing k with
    | zero =>
      intro heq; have hkn : k = ntid := by omega
      subst hkn
      rw [Nat.div_eq_of_lt hb.1]; exact Nat.zero_le _
    | succ d' ih =>
      intro heq
      have hnext := ih (k + 1) (by omega) (by omega)
      have hpow : 2 ^ (64 * (k + 1)) = 2 ^ (64 * k) * 2 ^ 64 := by rw [← Nat.pow_add]; rfl
      have hdecomp : ∀ x, x / 2 ^ (64 * k) = 2 ^ 64 * (x / 2 ^ (64 * (k + 1))) + (x / 2 ^ (64 * k)) % 2 ^ 64 := by
        intro x
        have : (x / 2 ^ (64 * k)) / 2 ^ 64 = x / 2 ^ (64 * (k + 1)) := by rw [hpow, Nat.div_div_eq_div_mul]
        rw [← this]; exact (Nat.div_add_mod _ _).symm
      have hb_lane : (b / 2 ^ (64 * k)) % 2 ^ 64 < 2 ^ 32 := by
        have hEq : (b / 2 ^ (64 * k)) % 2 ^ 64 = (b / 2 ^ (64 * k)) % 2 ^ 32 := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hj32 : j < 32
          · simp [hj32, show j < 64 by omega]
          · by_cases hj64 : j < 64
            · simp only [decide_eq_true hj64, decide_eq_false hj32, Bool.true_and, Bool.false_and]
              rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
              exact hb.2 k j (by omega) hj64
            · simp [hj32, hj64]
        rw [hEq]; exact Nat.mod_lt _ (by decide)
      have hC_lane : (C / 2 ^ (64 * k)) % 2 ^ 64 = 2 ^ 32 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow]
        by_cases hj : j < 64
        · rw [decide_eq_true hj, Bool.true_and, carry32_testBit ntid k j hj, decide_eq_true (by omega : k < ntid), Bool.true_and]
          by_cases h32 : j = 32 <;> simp [h32, eq_comm]
        · simp [hj, show ¬ 32 = j by omega]
      rw [hdecomp b, hdecomp C, hC_lane]
      have hmul : 2 ^ 64 * (b / 2 ^ (64 * (k + 1))) ≤ 2 ^ 64 * (C / 2 ^ (64 * (k + 1))) :=
        Nat.mul_le_mul_left _ hnext
      omega
  exact hgo (ntid - k) (by omega)

theorem simd_sub_lane_full {ntid a b t : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (ht : t < ntid) :
    ((a + (mkSimdConsts ntid).carry32 - b) / 2 ^ (64 * t)) % 2 ^ 64 =
      simdLane a t + 2 ^ 32 - simdLane b t := by
  set C := (mkSimdConsts ntid).carry32
  have hsub_div : ∀ k ≤ ntid,
      (a + C - b) / 2 ^ (64 * k) = a / 2 ^ (64 * k) + C / 2 ^ (64 * k) - b / 2 ^ (64 * k) := by
    intro k hk
    cases k with
    | zero => simp
    | succ k' =>
      set M := 2 ^ (64 * (k' + 1))
      have hMpos : 0 < M := Nat.two_pow_pos _
      obtain ⟨hB, hA⟩ := carry32_mod_add_div ntid (k' + 1) hk
      have hAlt : a % M + C % M < M := (hA a ha).resolve_right (Nat.succ_ne_zero _)
      have hBle : b % M ≤ C % M := hB b hb
      have hge : b / M ≤ a / M + C / M := Nat.le_trans (b_div_le_carry32_div hb (k' + 1) hk) (Nat.le_add_left _ _)
      have hAC : a + C = M * (a / M + C / M) + (a % M + C % M) := by
        have := Nat.div_add_mod a M; have := Nat.div_add_mod C M; rw [Nat.mul_add]; omega
      have hbD : b = M * (b / M) + b % M := (Nat.div_add_mod b M).symm
      have hdiff : a + C - b = M * (a / M + C / M - b / M) + (a % M + C % M - b % M) := by
        have hsplit : M * (a / M + C / M) = M * (a / M + C / M - b / M) + M * (b / M) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hge]
        conv_lhs => rw [hAC, hbD, hsplit]
        have hlin : ∀ u v w z : Nat, z ≤ w → u + v + w - (v + z) = u + (w - z) := by
          intro _ _ _ _ _; omega
        exact hlin _ _ _ _ (by omega)
      have hremLt : a % M + C % M - b % M < M := by omega
      rw [hdiff, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hremLt, Nat.add_zero]
  have hd0 := hsub_div t (by omega)
  have hd1 := hsub_div (t + 1) (by omega)
  have hpow : 2 ^ (64 * (t + 1)) = 2 ^ (64 * t) * 2 ^ 64 := by rw [← Nat.pow_add]; rfl
  have hCleanMod : ∀ v, Simd32Clean ntid v → (v / 2 ^ (64 * t)) % 2 ^ 64 = simdLane v t := by
    intro v hv
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, simdLane_testBit]
    by_cases hj32 : j < 32
    · simp [hj32, show j < 64 by omega]
    · by_cases hj64 : j < 64
      · simp only [decide_eq_true hj64, decide_eq_false hj32, Bool.true_and, Bool.false_and]
        exact hv.2 t j (by omega) hj64
      · simp [hj32, hj64]
  have hCLane : (C / 2 ^ (64 * t)) % 2 ^ 64 = 2 ^ 32 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow]
    by_cases hj : j < 64
    · rw [decide_eq_true hj, Bool.true_and, carry32_testBit ntid t j hj, decide_eq_true ht, Bool.true_and]
      by_cases h32 : j = 32 <;> simp [h32, eq_comm]
    · simp [hj, show ¬ 32 = j by omega]
  have hQdecomp : ∀ x, x / 2 ^ (64 * t) = 2 ^ 64 * (x / 2 ^ (64 * (t + 1))) + (x / 2 ^ (64 * t)) % 2 ^ 64 := by
    intro x
    have : (x / 2 ^ (64 * t)) / 2 ^ 64 = x / 2 ^ (64 * (t + 1)) := by rw [hpow, Nat.div_div_eq_div_mul]
    rw [← this]; exact (Nat.div_add_mod _ _).symm
  have hge1 : b / 2 ^ (64 * (t + 1)) ≤ a / 2 ^ (64 * (t + 1)) + C / 2 ^ (64 * (t + 1)) :=
    Nat.le_trans (b_div_le_carry32_div hb (t + 1) (by omega)) (Nat.le_add_left _ _)
  have haL := simdLane_lt a t
  have hbL := simdLane_lt b t
  have hEq : (a + C - b) / 2 ^ (64 * t) =
      2 ^ 64 * (a / 2 ^ (64 * (t + 1)) + C / 2 ^ (64 * (t + 1)) - b / 2 ^ (64 * (t + 1))) +
      (simdLane a t + 2 ^ 32 - simdLane b t) := by
    rw [hd0, hQdecomp a, hQdecomp C, hQdecomp b, hCleanMod a ha, hCleanMod b hb, hCLane]
    have hmul : 2 ^ 64 * (a / 2 ^ (64 * (t + 1)) + C / 2 ^ (64 * (t + 1))) =
        2 ^ 64 * (a / 2 ^ (64 * (t + 1)) + C / 2 ^ (64 * (t + 1)) - b / 2 ^ (64 * (t + 1))) +
        2 ^ 64 * (b / 2 ^ (64 * (t + 1))) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hge1]
    rw [Nat.mul_add] at hmul
    omega
  rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem simd_sub_lane {ntid a b t : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (ht : t < ntid) :
    simdLane (Nat.land (Nat.sub (Nat.add a (mkSimdConsts ntid).carry32) b) (mkSimdConsts ntid).mask32) t =
      (simdLane a t + 2 ^ 32 - simdLane b t) % 2 ^ 32 := by
  rw [land_mask32_lane ht]
  unfold simdLane
  rw [Nat.shiftRight_eq_div_pow]
  change ((a + (mkSimdConsts ntid).carry32 - b) / 2 ^ (64 * t)) % 2 ^ 32 = _
  have h1 := simd_sub_lane_full ha hb ht
  have hdvd : (2 ^ 32 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
  rw [← Nat.mod_mod_of_dvd _ hdvd, h1]; rfl

/-! ### Signed Arithmetic Right Shift (`shr.s32`) -/

def simdShrS32 (sc : SimdConsts) (a s : Nat) : Nat :=
  if Nat.beq s 0 then a
  else
    let u := Nat.land (Nat.shiftRight a s) sc.mask32
    let sgn := Nat.shiftRight (Nat.land a sc.sign32) 31
    let fillWord := Nat.land (Nat.shiftLeft 4294967295 (Nat.sub 32 s)) 4294967295
    Nat.lor u (Nat.mul sgn fillWord)

private theorem sgn_boolClean (ntid a : Nat) :
    SimdBoolClean ntid (Nat.shiftRight (Nat.land a (mkSimdConsts ntid).sign32) 31) := by
  constructor
  · apply lt_two_pow_of_testBit_zero; intro idx hidx
    change ((a &&& (mkSimdConsts ntid).sign32) >>> 31).testBit idx = false
    rw [Nat.testBit_shiftRight, Nat.testBit_and]
    have hEq : 31 + idx = 64 * ((31 + idx) / 64) + (31 + idx) % 64 := by omega
    rw [hEq, sign32_testBit ntid ((31 + idx) / 64) ((31 + idx) % 64) (by omega),
        decide_eq_false (by omega : ¬ (31 + idx) / 64 < ntid), Bool.false_and, Bool.and_false]
  · intro k j hj1 hj2
    change ((a &&& (mkSimdConsts ntid).sign32) >>> 31).testBit (64 * k + j) = false
    rw [Nat.testBit_shiftRight, Nat.testBit_and]
    have hEq : 31 + (64 * k + j) = 64 * ((31 + (64 * k + j)) / 64) + (31 + (64 * k + j)) % 64 := by omega
    rw [hEq, sign32_testBit ntid _ _ (by omega)]
    have hmod : (31 + (64 * k + j)) % 64 ≠ 31 := by omega
    rw [decide_eq_false hmod, Bool.and_false, Bool.and_false]

theorem simdShrS32_clean {ntid a s : Nat} (ha : Simd32Clean ntid a) :
    Simd32Clean ntid (simdShrS32 (mkSimdConsts ntid) a s) := by
  unfold simdShrS32
  split_ifs
  · exact ha
  · apply simd_or_clean (land_mask32_clean ntid _)
    have hfw : Nat.land (Nat.shiftLeft 4294967295 (Nat.sub 32 s)) 4294967295 < 2 ^ 32 := by
      have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
      change ((4294967295 <<< (32 - s)) &&& 4294967295) < 2 ^ 32
      rw [h429, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    exact simd_mul_bool_clean (sgn_boolClean ntid a) hfw

theorem simdShrS32_lane_int {ntid a s t : Nat} (ha : Simd32Clean ntid a) (hs : s ≤ 31) (ht : t < ntid) :
    ((simdLane (simdShrS32 (mkSimdConsts ntid) a s) t : Nat) : ℤ) =
      (toSigned .w32 (simdLane a t : ℤ) / ((2 ^ s : Nat) : ℤ)) % 2 ^ 32 := by
  unfold simdShrS32
  set x := simdLane a t
  have hxLt : x < 2 ^ 32 := simdLane_lt a t
  by_cases hs0 : s = 0
  · subst hs0; simp only [Nat.beq_refl, ↓reduceIte, pow_zero, Nat.cast_one, Int.ediv_one]
    simp only [toSigned, Width.bits]
    split_ifs <;> omega
  · have hbeq : Nat.beq s 0 = false := by
      cases hb : Nat.beq s 0
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) hs0
    rw [if_neg (by simp [hbeq])]
    have hfwLt : Nat.land (Nat.shiftLeft 4294967295 (Nat.sub 32 s)) 4294967295 < 2 ^ 32 := by
      have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
      change ((4294967295 <<< (32 - s)) &&& 4294967295) < 2 ^ 32
      rw [h429, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    set fillWord := Nat.land (Nat.shiftLeft 4294967295 (Nat.sub 32 s)) 4294967295
    have hfwEq : fillWord = 2 ^ 32 - 2 ^ (32 - s) := by
      apply Nat.eq_of_testBit_eq; intro j
      have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
      change ((4294967295 <<< (32 - s)) &&& 4294967295).testBit j = _
      rw [Nat.testBit_and, Nat.testBit_shiftLeft, h429, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
      have hsub : 2 ^ 32 - 2 ^ (32 - s) = (2 ^ s - 1) * 2 ^ (32 - s) := by
        rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, show s + (32 - s) = 32 by omega]
      rw [hsub, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h1 : 32 - s ≤ j <;> by_cases h2 : j < 32 <;> simp [h1, h2, show j - (32 - s) < 32 ↔ j < 32 + (32 - s) by omega, show j - (32 - s) < s ↔ j < 32 by omega]
      omega
    have hsgnC := sgn_boolClean ntid a
    have hsgnLane : simdLane (Nat.shiftRight (Nat.land a (mkSimdConsts ntid).sign32) 31) t =
        if 2 ^ 31 ≤ x then 1 else 0 := by
      have hbit31 : a.testBit (64 * t + 31) = decide (2 ^ 31 ≤ x) := by
        have h1 : x.testBit 31 = a.testBit (64 * t + 31) := by
          rw [show x = simdLane a t from rfl, simdLane_testBit]; simp
        rw [← h1, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : x / 2 ^ 31 = if 2 ^ 31 ≤ x then 1 else 0 := by
          split_ifs <;> omega
        rw [hdiv]; by_cases hle : 2 ^ 31 ≤ x
        · rw [if_pos hle, decide_eq_true hle]; rfl
        · rw [if_neg hle, decide_eq_false hle]; rfl
      apply Nat.eq_of_testBit_eq; intro j
      rw [simdLane_testBit]
      cases j with
      | zero =>
        change (decide (0 < 32) && ((a &&& (mkSimdConsts ntid).sign32) >>> 31).testBit (64 * t + 0)) = _
        rw [Nat.testBit_shiftRight, Nat.testBit_and, show 31 + (64 * t + 0) = 64 * t + 31 by omega,
            sign32_testBit ntid t 31 (by decide), decide_eq_true ht, decide_eq_true rfl, Bool.and_true, Bool.and_true, hbit31]
        by_cases hle : 2 ^ 31 ≤ x
        · rw [if_pos hle, decide_eq_true hle]; rfl
        · rw [if_neg hle, decide_eq_false hle]; rfl
      | succ j' =>
        by_cases hj : j' + 1 < 32
        · rw [decide_eq_true hj, Bool.true_and, hsgnC.2 t (j' + 1) (by omega) (by omega)]
          split_ifs <;> simp [testBit_1]
        · rw [decide_eq_false hj, Bool.false_and]
          split_ifs <;> simp [testBit_1]
    have hmulLane : simdLane (Nat.mul (Nat.shiftRight (Nat.land a (mkSimdConsts ntid).sign32) 31) fillWord) t =
        if 2 ^ 31 ≤ x then fillWord else 0 := by
      unfold simdLane
      rw [Nat.shiftRight_eq_div_pow]
      change (((Nat.shiftRight (Nat.land a (mkSimdConsts ntid).sign32) 31) * fillWord) / 2 ^ (64 * t)) % 2 ^ 32 = _
      rw [simd_mul_scalar_div hsgnC.toClean hfwLt t, Nat.mul_mod]
      have h1 : (Nat.shiftRight (Nat.land a (mkSimdConsts ntid).sign32) 31) / 2 ^ (64 * t) % 2 ^ 32 =
          if 2 ^ 31 ≤ x then 1 else 0 := by
        simpa [simdLane, Nat.shiftRight_eq_div_pow] using hsgnLane
      rw [h1]
      by_cases hle : 2 ^ 31 ≤ x
      · rw [if_pos hle, if_pos hle, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hfwLt]
      · rw [if_neg hle, if_neg hle, Nat.zero_mul]; rfl
    rw [simd_or_lane, simd_shrU_lane ha hs ht, hmulLane]
    have hpow_le : 2 ^ s ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hs
    have hpow_mul : 2 ^ s * 2 ^ (32 - s) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
    have hdivLt : x / 2 ^ s < 2 ^ (32 - s) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, hpow_mul]; exact hxLt
    by_cases hneg : 2 ^ 31 ≤ x
    · rw [if_pos hneg]
      have hdisj : (x / 2 ^ s) ||| fillWord = x / 2 ^ s + fillWord := by
        rw [hfwEq]
        have hsub : 2 ^ 32 - 2 ^ (32 - s) = (2 ^ s - 1) * 2 ^ (32 - s) := by
          rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, show s + (32 - s) = 32 by omega]
        rw [hsub]
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_or]
        conv_lhs => rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        have hadd : x / 2 ^ s + (2 ^ s - 1) * 2 ^ (32 - s) = (2 ^ s - 1) * 2 ^ (32 - s) + x / 2 ^ s := Nat.add_comm _ _
        rw [hadd]
        have htbAdd : ((2 ^ s - 1) * 2 ^ (32 - s) + x / 2 ^ s).testBit j =
            if j < 32 - s then (x / 2 ^ s).testBit j else (2 ^ s - 1).testBit (j - (32 - s)) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          by_cases hj : j < 32 - s
          · rw [if_pos hj]
            have hdvd : 2 ^ j ∣ 2 ^ (32 - s) := Nat.pow_dvd_pow 2 (by omega)
            rcases hdvd with ⟨q, hq⟩
            have hq2 : 2 ∣ q := by
              have h2j : 2 ^ (j + 1) ∣ 2 ^ (32 - s) := Nat.pow_dvd_pow 2 (by omega)
              rcases h2j with ⟨q', hq'⟩
              rw [Nat.pow_succ] at hq'
              have : q = 2 * q' := by
                have hpos : 0 < 2 ^ j := Nat.two_pow_pos _
                have : 2 ^ j * q = 2 ^ j * (2 * q') := by rw [← hq, hq', Nat.mul_assoc]
                exact Nat.eq_of_mul_eq_mul_left hpos this
              exact ⟨q', this⟩
            rw [hq, ← Nat.mul_assoc, Nat.mul_comm (2 ^ s - 1), Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _)]
            rcases hq2 with ⟨q', rfl⟩
            rw [show (2 ^ s - 1) * (2 * q') = 2 * ((2 ^ s - 1) * q') by ring, Nat.mul_add_mod, ← Nat.testBit_eq_decide_div_mod_eq]
          · rw [if_neg hj]
            have hdvd : 2 ^ (32 - s) ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
            have h2j : 2 ^ j = 2 ^ (32 - s) * 2 ^ (j - (32 - s)) := by rw [← Nat.pow_add]; congr 1; omega
            rw [h2j, ← Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ s - 1), Nat.mul_add_div (Nat.two_pow_pos _),
                Nat.div_eq_of_lt hdivLt, Nat.add_zero, ← Nat.testBit_eq_decide_div_mod_eq]
        rw [htbAdd]
        by_cases hj : j < 32 - s
        · rw [if_pos hj, decide_eq_false (by omega : ¬ 32 - s ≤ j), Bool.false_and, Bool.or_false]
        · rw [if_neg hj, decide_eq_true (by omega : 32 - s ≤ j), Bool.true_and,
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdivLt (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_or]
      rw [hdisj, hfwEq]
      have hts : toSigned .w32 (x : ℤ) = (x : ℤ) - 2 ^ 32 := by
        unfold toSigned; simp [Width.bits]; omega
      rw [hts]
      have hpowZ : ((2 ^ s : Nat) : ℤ) * ((2 ^ (32 - s) : Nat) : ℤ) = 4294967296 := by exact_mod_cast hpow_mul
      have hdiv_neg : ((x : ℤ) - 2 ^ 32) / ((2 ^ s : Nat) : ℤ) =
          ((x / 2 ^ s : Nat) : ℤ) - ((2 ^ (32 - s) : Nat) : ℤ) := by
        have hpos : (0 : ℤ) < ((2 ^ s : Nat) : ℤ) := by positivity
        have hsubZ : (x : ℤ) - 2 ^ 32 = (x : ℤ) + (-((2 ^ (32 - s) : Nat) : ℤ)) * ((2 ^ s : Nat) : ℤ) := by
          linarith [hpowZ]
        rw [hsubZ, Int.add_mul_ediv_right _ _ (by omega)]
        have : (x : ℤ) / ((2 ^ s : Nat) : ℤ) = ((x / 2 ^ s : Nat) : ℤ) := (Int.natCast_ediv x (2 ^ s)).symm
        omega
      rw [hdiv_neg]
      have hle1 : 2 ^ (32 - s) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt2 : x / 2 ^ s + (2 ^ 32 - 2 ^ (32 - s)) < 2 ^ 32 := by omega
      have hmodZ : (((x / 2 ^ s : Nat) : ℤ) - ((2 ^ (32 - s) : Nat) : ℤ)) % 2 ^ 32 =
          (((x / 2 ^ s + (2 ^ 32 - 2 ^ (32 - s)) : Nat)) : ℤ) := by
        have h1 : ((x / 2 ^ s : Nat) : ℤ) - ((2 ^ (32 - s) : Nat) : ℤ) + 2 ^ 32 =
            ((x / 2 ^ s + (2 ^ 32 - 2 ^ (32 - s)) : Nat) : ℤ) := by omega
        rw [← Int.add_emod_right, h1]
        exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt2)
      simpa using hmodZ.symm
    · rw [if_neg hneg, Nat.or_zero]
      have hts : toSigned .w32 (x : ℤ) = (x : ℤ) := by
        unfold toSigned; simp [Width.bits]; omega
      rw [hts]
      have hdivZ : (x : ℤ) / ((2 ^ s : Nat) : ℤ) = ((x / 2 ^ s : Nat) : ℤ) := (Int.natCast_ediv x (2 ^ s)).symm
      rw [hdivZ]
      have hlt32 : x / 2 ^ s < 2 ^ 32 := Nat.lt_of_lt_of_le hdivLt (Nat.pow_le_pow_right (by decide) (by omega))
      symm; exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt32)

/-! ### Boolean & Comparison SIMD Ops (`pnot`, `pbin`, `selp`, `setp.eq/ne/lt/ge`) -/

def simdIsBool (sc : SimdConsts) (c : Nat) : Bool :=
  Nat.beq (Nat.land c (Nat.xor sc.mask32 sc.ones)) 0

theorem simdIsBool_sound {ntid c : Nat} (hc : Simd32Clean ntid c)
    (hb : simdIsBool (mkSimdConsts ntid) c = true) : SimdBoolClean ntid c := by
  unfold simdIsBool at hb
  have hzero : (c &&& ((mkSimdConsts ntid).mask32 ^^^ (mkSimdConsts ntid).ones)) = 0 := Nat.beq_eq.mp hb
  refine ⟨hc.1, fun k j hj1 hj2 => ?_⟩
  by_cases hj32 : j < 32
  · by_cases hk : k < ntid
    · have htb := congrArg (fun n => n.testBit (64 * k + j)) hzero
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at htb
      rw [mask32_testBit ntid k j hj2, ones_testBit ntid k j hj2,
          decide_eq_true hk, decide_eq_true hj32, decide_eq_false (by omega : ¬ j = 0)] at htb
      simpa using htb
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc.1 (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact hc.2 k j (by omega) hj2

theorem simdBool_lane_lt2 {ntid c t : Nat} (hc : SimdBoolClean ntid c) :
    simdLane c t < 2 := by
  have hEq : simdLane c t = simdLane c t % 2 ^ 1 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, simdLane_testBit]
    cases j with
    | zero => simp
    | succ j' =>
      by_cases hj : j' + 1 < 32
      · rw [decide_eq_true hj, Bool.true_and, decide_eq_false (by omega : ¬ j' + 1 < 1), Bool.false_and]
        exact hc.2 t (j' + 1) (by omega) (by omega)
      · simp [hj, show ¬ j' + 1 < 1 by omega]
  rw [hEq]; exact Nat.mod_lt _ (by decide)

def simdSelp (sc : SimdConsts) (c a b : Nat) : Nat :=
  let m := Nat.mul c 4294967295
  Nat.lor (Nat.land m a) (Nat.land (Nat.xor sc.mask32 m) b)

theorem simdSelp_clean {ntid c a b : Nat} (hc : SimdBoolClean ntid c)
    (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) :
    Simd32Clean ntid (simdSelp (mkSimdConsts ntid) c a b) := by
  unfold simdSelp
  have hm : Simd32Clean ntid (Nat.mul c 4294967295) := simd_mul_bool_clean hc (by decide)
  have hmaskC : Simd32Clean ntid (mkSimdConsts ntid).mask32 :=
    ⟨mkLaneConst_zero_lt (by decide) ntid, fun k j hj1 hj2 => by
      rw [mask32_testBit ntid k j hj2, decide_eq_false (by omega : ¬ j < 32), Bool.and_false]⟩
  exact simd_or_clean (simd_and_clean hm) (simd_and_clean (simd_xor_clean hmaskC hm))

theorem simdSelp_lane {ntid c a b t : Nat} (hc : SimdBoolClean ntid c)
    (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (ht : t < ntid) :
    simdLane (simdSelp (mkSimdConsts ntid) c a b) t =
      if simdLane c t = 1 then simdLane a t else simdLane b t := by
  unfold simdSelp
  have hc2 := simdBool_lane_lt2 hc (t := t)
  have hmLane : simdLane (Nat.mul c 4294967295) t = if simdLane c t = 1 then 4294967295 else 0 := by
    have hct : c / 2 ^ (64 * t) % 2 ^ 32 = simdLane c t := by simp [simdLane, Nat.shiftRight_eq_div_pow]
    have hlhs : simdLane (Nat.mul c 4294967295) t = ((c * 4294967295) / 2 ^ (64 * t)) % 2 ^ 32 := by
      unfold simdLane; rw [Nat.shiftRight_eq_div_pow]; rfl
    rw [hlhs, simd_mul_scalar_div hc.toClean (by decide) t, Nat.mul_mod, hct]
    by_cases h1 : simdLane c t = 1
    · simp [h1]
    · have h0 : simdLane c t = 0 := by omega
      simp [h0]
  have hmaskLane : simdLane (mkSimdConsts ntid).mask32 t = 4294967295 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [simdLane_testBit, testBit_4294967295]
    by_cases hj : j < 32
    · rw [decide_eq_true hj, Bool.true_and, mask32_testBit ntid t j (by omega), decide_eq_true ht, decide_eq_true hj]; rfl
    · simp [hj]
  rw [simd_or_lane, simd_and_lane, simd_and_lane, simd_xor_lane, hmaskLane, hmLane]
  have haL := simdLane_lt a t
  have hbL := simdLane_lt b t
  have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
  split_ifs with h1
  · rw [show (4294967295 ^^^ 4294967295 : Nat) = 0 from by decide, Nat.zero_and, Nat.or_zero,
        Nat.and_comm, h429, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt haL]
  · rw [Nat.zero_and, Nat.zero_or, show (4294967295 ^^^ 0 : Nat) = 4294967295 from by decide,
        Nat.and_comm, h429, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbL]

def simdSetpNe (sc : SimdConsts) (a b : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.add (Nat.xor a b) sc.mask32) 32) sc.ones

def simdSetpEq (sc : SimdConsts) (a b : Nat) : Nat :=
  Nat.xor (simdSetpNe sc a b) sc.ones

def simdSetpGeU (sc : SimdConsts) (a b : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.sub (Nat.add a sc.carry32) b) 32) sc.ones

def simdSetpLtU (sc : SimdConsts) (a b : Nat) : Nat :=
  Nat.xor (simdSetpGeU sc a b) sc.ones

theorem simdSetpNe_clean (ntid a b : Nat) :
    Simd32Clean ntid (simdSetpNe (mkSimdConsts ntid) a b) :=
  (land_ones_boolClean ntid _).toClean

theorem simdSetpEq_clean (ntid a b : Nat) :
    Simd32Clean ntid (simdSetpEq (mkSimdConsts ntid) a b) :=
  simd_xor_clean (simdSetpNe_clean ntid a b) (ones_boolClean ntid).toClean

theorem simdSetpGeU_clean (ntid a b : Nat) :
    Simd32Clean ntid (simdSetpGeU (mkSimdConsts ntid) a b) :=
  (land_ones_boolClean ntid _).toClean

theorem simdSetpLtU_clean (ntid a b : Nat) :
    Simd32Clean ntid (simdSetpLtU (mkSimdConsts ntid) a b) :=
  simd_xor_clean (simdSetpGeU_clean ntid a b) (ones_boolClean ntid).toClean

theorem simdSetpNe_lane {ntid a b t : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (ht : t < ntid) :
    simdLane (simdSetpNe (mkSimdConsts ntid) a b) t =
      if simdLane a t ≠ simdLane b t then 1 else 0 := by
  unfold simdSetpNe
  rw [land_ones_lane ht]
  have hmaskC : Simd32Clean ntid (mkSimdConsts ntid).mask32 :=
    ⟨mkLaneConst_zero_lt (by decide) ntid, fun k j hj1 hj2 => by
      rw [mask32_testBit ntid k j hj2, decide_eq_false (by omega : ¬ j < 32), Bool.and_false]⟩
  have hxC : Simd32Clean ntid (Nat.xor a b) := simd_xor_clean ha hb
  have hdiv : (Nat.xor a b + (mkSimdConsts ntid).mask32) / 2 ^ (64 * t) =
      (Nat.xor a b) / 2 ^ (64 * t) + (mkSimdConsts ntid).mask32 / 2 ^ (64 * t) :=
    simd_add_div hxC hmaskC t
  have hCleanMod : ∀ v, Simd32Clean ntid v → (v / 2 ^ (64 * t)) % 2 ^ 64 = simdLane v t := by
    intro v hv
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, simdLane_testBit]
    by_cases hj32 : j < 32
    · simp [hj32, show j < 64 by omega]
    · by_cases hj64 : j < 64
      · simp only [decide_eq_true hj64, decide_eq_false hj32, Bool.true_and, Bool.false_and]
        exact hv.2 t j (by omega) hj64
      · simp [hj32, hj64]
  have hmaskL : simdLane (mkSimdConsts ntid).mask32 t = 2 ^ 32 - 1 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [simdLane_testBit, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 32
    · rw [decide_eq_true hj, Bool.true_and, mask32_testBit ntid t j (by omega), decide_eq_true ht, decide_eq_true hj]; rfl
    · simp [hj]
  have hbit32 : ((Nat.xor a b + (mkSimdConsts ntid).mask32) >>> 32).testBit (64 * t) =
      decide (simdLane a t ≠ simdLane b t) := by
    rw [Nat.testBit_shiftRight, show 32 + 64 * t = 64 * t + 32 by omega]
    have htb : (Nat.xor a b + (mkSimdConsts ntid).mask32).testBit (64 * t + 32) =
        (((Nat.xor a b + (mkSimdConsts ntid).mask32) / 2 ^ (64 * t)) % 2 ^ 64).testBit 32 := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by decide : 32 < 64), Bool.true_and,
          ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    rw [htb, hdiv, Nat.add_mod, hCleanMod _ hxC, hCleanMod _ hmaskC, hmaskL, simd_xor_lane]
    set d := simdLane a t ^^^ simdLane b t
    have hdLt : d < 2 ^ 32 := by
      apply lt_two_pow_of_testBit_zero; intro j hj
      rw [Nat.testBit_xor,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt a t) (Nat.pow_le_pow_right (by decide) hj)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt b t) (Nat.pow_le_pow_right (by decide) hj))]; rfl
    rw [Nat.mod_eq_of_lt (by omega : d + (2 ^ 32 - 1) < 2 ^ 64), Nat.testBit_eq_decide_div_mod_eq]
    have hne : d ≠ 0 ↔ simdLane a t ≠ simdLane b t := by
      constructor
      · intro h0 heq; apply h0; simp [d, heq]
      · intro hne hd0; apply hne
        apply Nat.eq_of_testBit_eq; intro j
        have := congrArg (fun n => n.testBit j) hd0
        rw [Nat.testBit_xor, Nat.zero_testBit] at this
        cases h1 : (simdLane a t).testBit j <;> cases h2 : (simdLane b t).testBit j <;>
          simp [h1, h2] at this ⊢
    by_cases h0 : d = 0
    · rw [h0]; have hnot : ¬ simdLane a t ≠ simdLane b t := fun h => hne.mpr h h0
      simp [hnot]
    · have h1 : simdLane a t ≠ simdLane b t := hne.mp h0
      have hdiv1 : (d + (2 ^ 32 - 1)) / 2 ^ 32 = 1 := by omega
      rw [hdiv1]; simp [h1]
  change (if ((Nat.xor a b + (mkSimdConsts ntid).mask32) >>> 32).testBit (64 * t) = true then 1 else 0) = _
  rw [hbit32]; by_cases h : simdLane a t ≠ simdLane b t <;> simp [h]

theorem simdSetpEq_lane {ntid a b t : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (ht : t < ntid) :
    simdLane (simdSetpEq (mkSimdConsts ntid) a b) t =
      if simdLane a t = simdLane b t then 1 else 0 := by
  unfold simdSetpEq
  rw [simd_xor_lane, simdSetpNe_lane ha hb ht, ones_lane ht]
  by_cases h : simdLane a t = simdLane b t <;> simp [h]

theorem simdSetpGeU_lane {ntid a b t : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (ht : t < ntid) :
    simdLane (simdSetpGeU (mkSimdConsts ntid) a b) t =
      if simdLane b t ≤ simdLane a t then 1 else 0 := by
  unfold simdSetpGeU
  rw [land_ones_lane ht]
  have hbit32 : (((a + (mkSimdConsts ntid).carry32 - b) >>> 32)).testBit (64 * t) =
      decide (simdLane b t ≤ simdLane a t) := by
    rw [Nat.testBit_shiftRight, show 32 + 64 * t = 64 * t + 32 by omega]
    have htb : (a + (mkSimdConsts ntid).carry32 - b).testBit (64 * t + 32) =
        (((a + (mkSimdConsts ntid).carry32 - b) / 2 ^ (64 * t)) % 2 ^ 64).testBit 32 := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by decide : 32 < 64), Bool.true_and,
          ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    rw [htb, simd_sub_lane_full ha hb ht, Nat.testBit_eq_decide_div_mod_eq]
    have haL := simdLane_lt a t
    have hbL := simdLane_lt b t
    by_cases hle : simdLane b t ≤ simdLane a t
    · have hdiv1 : (simdLane a t + 2 ^ 32 - simdLane b t) / 2 ^ 32 = 1 := by omega
      rw [hdiv1]; simp [hle]
    · have hdiv0 : (simdLane a t + 2 ^ 32 - simdLane b t) / 2 ^ 32 = 0 := by omega
      rw [hdiv0]; simp [hle]
  change (if ((a + (mkSimdConsts ntid).carry32 - b) >>> 32).testBit (64 * t) = true then 1 else 0) = _
  rw [hbit32]; by_cases h : simdLane b t ≤ simdLane a t <;> simp [h]

theorem simdSetpLtU_lane {ntid a b t : Nat} (ha : Simd32Clean ntid a) (hb : Simd32Clean ntid b) (ht : t < ntid) :
    simdLane (simdSetpLtU (mkSimdConsts ntid) a b) t =
      if simdLane a t < simdLane b t then 1 else 0 := by
  unfold simdSetpLtU
  rw [simd_xor_lane, simdSetpGeU_lane ha hb ht, ones_lane ht]
  by_cases h : simdLane a t < simdLane b t
  · have hnot : ¬ simdLane b t ≤ simdLane a t := by omega
    simp [h, hnot]
  · have hle : simdLane b t ≤ simdLane a t := by omega
    simp [h, hle]

/-! ### Extraction & Conversion Helpers -/

def unpackSimdGo (v : Nat) : Nat → List ℤ → List ℤ
  | 0, acc => acc
  | n + 1, acc => unpackSimdGo v n ((simdLaneFast v n : ℤ) :: acc)

theorem unpackSimdGo_sound (v : Nat) :
    ∀ (n : Nat) (acc : List ℤ),
      (unpackSimdGo v n acc).length = n + acc.length ∧
      ∀ k < n, (unpackSimdGo v n acc)[k]? = some (simdLane v k : ℤ)
  | 0, acc => ⟨by simp [unpackSimdGo], fun k hk => by omega⟩
  | n + 1, acc => by
    unfold unpackSimdGo
    obtain ⟨hlen, hget⟩ := unpackSimdGo_sound v n ((simdLaneFast v n : ℤ) :: acc)
    refine ⟨by simp [hlen]; omega, fun k hk => ?_⟩
    by_cases hkn : k < n
    · exact hget k hkn
    · have hkeq : k = n := by omega
      subst hkeq
      -- Prove tail element at index n is `(simdLaneFast v n : ℤ)`!
      have htail : ∀ (m : Nat) (xs : List ℤ) (j : Nat),
          (unpackSimdGo v m xs)[m + j]? = xs[j]? := by
        intro m; induction m with
        | zero => intro xs j; simp [unpackSimdGo]
        | succ m' ihm =>
          intro xs j; unfold unpackSimdGo
          have h1 := ihm ((simdLaneFast v m' : ℤ) :: xs) (j + 1)
          have hidx : m' + (j + 1) = (m' + 1) + j := by omega
          rw [← hidx]; simpa using h1
      have h0 := htail k ((simdLaneFast v k : ℤ) :: acc) 0
      simpa [simdLaneFast_eq] using h0

def extractTidsSimdGo (v0 v cur : Nat) : List Nat → List (Nat × ℤ)
  | [] => []
  | t :: ts =>
    if Nat.ble cur t then
      let v' := Nat.shiftRight v (Nat.mul 64 (Nat.sub t cur))
      forceNatK v' fun v'' =>
        (t, (Nat.land v'' 4294967295 : ℤ)) :: extractTidsSimdGo v0 v'' t ts
    else
      (t, (simdLaneFast v0 t : ℤ)) :: extractTidsSimdGo v0 v cur ts

def extractTidsSimd (v : Nat) (tids : List Nat) : List (Nat × ℤ) :=
  extractTidsSimdGo v v 0 tids

private theorem simdShift_add (v0 cur t : Nat) (h : cur ≤ t) :
    Nat.land (Nat.shiftRight (v0 >>> (64 * cur)) (Nat.mul 64 (Nat.sub t cur))) 4294967295 = simdLane v0 t := by
  have h1 : Nat.shiftRight (v0 >>> (64 * cur)) (Nat.mul 64 (Nat.sub t cur)) = v0 >>> (64 * t) := by
    change (v0 >>> (64 * cur)) >>> (64 * (t - cur)) = v0 >>> (64 * t)
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 1; congr 1; omega
  rw [h1]
  have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
  change (v0 >>> (64 * t)) &&& 4294967295 = (v0 >>> (64 * t)) % 2 ^ 32
  rw [h429]; exact Nat.and_two_pow_sub_one_eq_mod _ 32

private theorem extractTidsSimdGo_mem (v0 : Nat) :
    ∀ (tids : List Nat) (cur : Nat) {t : Nat},
      t ∈ tids → (t, (simdLane v0 t : ℤ)) ∈ extractTidsSimdGo v0 (v0 >>> (64 * cur)) cur tids
  | [], _, _, h => by cases h
  | t0 :: ts, cur, t, h => by
    unfold extractTidsSimdGo
    by_cases hle : Nat.ble cur t0 = true
    · rw [if_pos hle, forceNatK_eq]
      have hct : cur ≤ t0 := Nat.le_of_ble_eq_true hle
      have hsh : Nat.shiftRight (v0 >>> (64 * cur)) (Nat.mul 64 (Nat.sub t0 cur)) = v0 >>> (64 * t0) := by
        change (v0 >>> (64 * cur)) >>> (64 * (t0 - cur)) = v0 >>> (64 * t0)
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 1; congr 1; omega
      rcases List.mem_cons.mp h with rfl | h'
      · rw [simdShift_add v0 cur t hct]; exact List.mem_cons_self
      · rw [hsh]; exact List.mem_cons_of_mem _ (extractTidsSimdGo_mem v0 ts t0 h')
    · rw [if_neg hle]
      rcases List.mem_cons.mp h with rfl | h'
      · rw [simdLaneFast_eq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (extractTidsSimdGo_mem v0 ts cur h')

theorem extractTidsSimd_mem (v : Nat) :
    ∀ {tids : List Nat} {t : Nat}, t ∈ tids → (t, (simdLane v t : ℤ)) ∈ extractTidsSimd v tids := by
  intro tids t ht
  have := extractTidsSimdGo_mem v tids 0 ht
  simpa [extractTidsSimd] using this

def extractTidPartSimdGo (p v0 v cur : Nat) : List Nat → List (Nat × Nat × ℤ)
  | [] => []
  | t :: ts =>
    if Nat.ble cur t then
      let v' := Nat.shiftRight v (Nat.mul 64 (Nat.sub t cur))
      forceNatK v' fun v'' =>
        (t, p, (Nat.land v'' 4294967295 : ℤ)) :: extractTidPartSimdGo p v0 v'' t ts
    else
      (t, p, (simdLaneFast v0 t : ℤ)) :: extractTidPartSimdGo p v0 v cur ts

def extractTidPartSimd (p v : Nat) (tids : List Nat) : List (Nat × Nat × ℤ) :=
  extractTidPartSimdGo p v v 0 tids

private theorem extractTidPartSimdGo_mem (p v0 : Nat) :
    ∀ (tids : List Nat) (cur : Nat) {t : Nat},
      t ∈ tids → (t, p, (simdLane v0 t : ℤ)) ∈ extractTidPartSimdGo p v0 (v0 >>> (64 * cur)) cur tids
  | [], _, _, h => by cases h
  | t0 :: ts, cur, t, h => by
    unfold extractTidPartSimdGo
    by_cases hle : Nat.ble cur t0 = true
    · rw [if_pos hle, forceNatK_eq]
      have hct : cur ≤ t0 := Nat.le_of_ble_eq_true hle
      have hsh : Nat.shiftRight (v0 >>> (64 * cur)) (Nat.mul 64 (Nat.sub t0 cur)) = v0 >>> (64 * t0) := by
        change (v0 >>> (64 * cur)) >>> (64 * (t0 - cur)) = v0 >>> (64 * t0)
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 1; congr 1; omega
      rcases List.mem_cons.mp h with rfl | h'
      · rw [simdShift_add v0 cur t hct]; exact List.mem_cons_self
      · rw [hsh]; exact List.mem_cons_of_mem _ (extractTidPartSimdGo_mem p v0 ts t0 h')
    · rw [if_neg hle]
      rcases List.mem_cons.mp h with rfl | h'
      · rw [simdLaneFast_eq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (extractTidPartSimdGo_mem p v0 ts cur h')

theorem extractTidPartSimd_mem (p v : Nat) :
    ∀ {tids : List Nat} {t : Nat}, t ∈ tids → (t, p, (simdLane v t : ℤ)) ∈ extractTidPartSimd p v tids := by
  intro tids t ht
  have := extractTidPartSimdGo_mem p v tids 0 ht
  simpa [extractTidPartSimd] using this

def activeTidsOfSimdGo (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc =>
    if Nat.beq (simdLaneFast v n) 1 then activeTidsOfSimdGo v n (n :: acc)
    else activeTidsOfSimdGo v n acc

theorem activeTidsOfSimdGo_mem (v : Nat) :
    ∀ (n : Nat) (acc : List Nat) (t : Nat),
      (t ∈ acc ∨ (t < n ∧ simdLane v t = 1)) → t ∈ activeTidsOfSimdGo v n acc
  | 0, acc, t, h => by
    rcases h with ha | ⟨hlt, _⟩
    · exact ha
    · omega
  | n + 1, acc, t, h => by
    unfold activeTidsOfSimdGo
    by_cases hn1 : Nat.beq (simdLaneFast v n) 1 = true
    · rw [if_pos hn1]
      apply activeTidsOfSimdGo_mem v n (n :: acc) t
      rcases h with ha | ⟨hlt, heq⟩
      · exact Or.inl (List.mem_cons_of_mem _ ha)
      · by_cases htn : t < n
        · exact Or.inr ⟨htn, heq⟩
        · have : t = n := by omega
          subst this; exact Or.inl List.mem_cons_self
    · rw [if_neg hn1]
      apply activeTidsOfSimdGo_mem v n acc t
      rcases h with ha | ⟨hlt, heq⟩
      · exact Or.inl ha
      · by_cases htn : t < n
        · exact Or.inr ⟨htn, heq⟩
        · have hEq : t = n := by omega
          subst hEq
          have hbad : Nat.beq (simdLaneFast v t) 1 = true := by
            rw [simdLaneFast_eq, heq]; rfl
          exact absurd hbad hn1

/-! ### High-Level PTX `Fn1`/`Fn2` SIMD Dispatch & Soundness Bridges -/

private theorem toSigned_w32_mod (x : Nat) (hx : x < 2 ^ 32) :
    toSigned .w32 (x : ℤ) % 2 ^ 32 = (x : ℤ) := by
  unfold toSigned; simp [Width.bits]
  split_ifs
  · have h1 : ((x : ℤ) - 4294967296) + 4294967296 = (x : ℤ) := by omega
    rw [← Int.add_emod_right, h1]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem toSigned_w32_eq_iff {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    toSigned .w32 (x : ℤ) = toSigned .w32 (y : ℤ) ↔ x = y := by
  unfold toSigned; simp [Width.bits]
  split_ifs <;> omega

private theorem bitsOf_w32_read_nat (bas : Basic) {x : Nat} (hx : x < 2 ^ 32) :
    bitsOf .w32 (ITy.read { basic := bas, width := .w32 } (x : ℤ)) = x := by
  unfold bitsOf ITy.read; simp [Width.bits]
  split_ifs
  · rw [show (4294967296 : ℤ) = 2 ^ 32 by decide, toSigned_w32_mod x hx]; omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem bitsOf_w64_read_nat (bas : Basic) {x : Nat} (hx : x < 2 ^ 32) :
    bitsOf .w64 (ITy.read { basic := bas, width := .w64 } (x : ℤ)) = x := by
  unfold bitsOf ITy.read toSigned; simp [Width.bits]
  split_ifs <;> (try omega) <;>
    (rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)

private theorem read_w32_mod (bas : Basic) {x : Nat} (hx : x < 2 ^ 32) :
    ITy.read { basic := bas, width := .w32 } (x : ℤ) % 2 ^ 32 = (x : ℤ) := by
  unfold ITy.read
  split_ifs
  · exact toSigned_w32_mod x hx
  · exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem simdSignZero_lt {ntid a t : Nat} (ha : Simd32Clean ntid a)
    (hz : Nat.beq (Nat.land a (mkSimdConsts ntid).sign32) 0 = true) (ht : t < ntid) :
    simdLane a t < 2 ^ 31 := by
  have h0 : (a &&& (mkSimdConsts ntid).sign32) = 0 := Nat.beq_eq.mp hz
  have htb := congrArg (fun n => n.testBit (64 * t + 31)) h0
  rw [Nat.testBit_and, Nat.zero_testBit, sign32_testBit ntid t 31 (by decide),
      decide_eq_true ht, decide_eq_true rfl, Bool.and_true, Bool.and_true] at htb
  have hx31 : (simdLane a t).testBit 31 = false := by
    rw [simdLane_testBit]; simp [htb]
  have hEq : simdLane a t = simdLane a t % 2 ^ 31 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < 31
    · simp [hj]
    · by_cases hj31 : j = 31
      · subst hj31; simp [hx31]
      · have hge32 : 32 ≤ j := by omega
        rw [decide_eq_false hj, Bool.false_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt a t) (Nat.pow_le_pow_right (by decide) hge32))
  rw [hEq]; exact Nat.mod_lt _ (by decide)

def simdFn1 (sc : SimdConsts) (f : Fn1) (av : Nat) : Option Nat :=
  match f with
  | .lo .b64 | .cvt false .w32 _ .w64 .w64 | .cvt false .w64 _ .w32 .w32 => some av
  | .cvt false .w32 false .w16 .w16 => some (Nat.land av (Nat.mul sc.ones 65535))
  | .pnot => if simdIsBool sc av then some (Nat.xor av sc.ones) else none
  | .iun .not { width := .w32, .. } => some (Nat.xor av sc.mask32)
  | _ => none

private theorem mask32_clean (ntid : Nat) : Simd32Clean ntid (mkSimdConsts ntid).mask32 :=
  ⟨mkLaneConst_zero_lt (by decide) ntid, fun k j hj1 hj2 => by
    rw [mask32_testBit ntid k j hj2, decide_eq_false (by omega : ¬ j < 32), Bool.and_false]⟩

private theorem mask32_lane {ntid t : Nat} (ht : t < ntid) :
    simdLane (mkSimdConsts ntid).mask32 t = 4294967295 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [simdLane_testBit]
  by_cases hj : j < 32
  · have hj64 : j < 64 := by omega
    rw [decide_eq_true hj, Bool.true_and, mask32_testBit ntid t j hj64, decide_eq_true ht, decide_eq_true hj]
    change true = (2 ^ 32 - 1).testBit j
    rw [Nat.testBit_two_pow_sub_one]; simp [hj]
  · rw [decide_eq_false hj, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4294967295 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem simdFn1_sound {ntid av rv : Nat} {f : Fn1}
    (ha : Simd32Clean ntid av) (h : simdFn1 (mkSimdConsts ntid) f av = some rv) :
    Simd32Clean ntid rv ∧ ∀ t < ntid, f.eval (simdLane av t : ℤ) = some (simdLane rv t : ℤ) := by
  cases f with
  | lo p =>
    cases p <;> simp [simdFn1] at h
    subst h
    refine ⟨ha, fun t _ => ?_⟩
    have hlt := simdLane_lt av t
    simp only [Fn1.eval, PackTy.part, Width.bits, Option.some.injEq]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  | cvt ss st sd dt dw =>
    cases ss <;> cases st <;> cases sd <;> cases dt <;> cases dw <;> simp only [simdFn1, Option.some.injEq] at h <;> (try (cases h; done))
    · subst h
      refine ⟨simd_and_clean ha, fun t ht => ?_⟩
      rw [simd_and_lane, bcast32_lane (by decide : 65535 < 2 ^ 32) ht]
      have hlt := simdLane_lt av t
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
        Option.some.injEq]
      have h32 : (simdLane av t : ℤ) % 2 ^ 32 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h32]
      have hand : simdLane av t &&& 65535 = simdLane av t % 2 ^ 16 := Nat.and_two_pow_sub_one_eq_mod (simdLane av t) 16
      rw [hand]
      have hmod16 : (simdLane av t : ℤ) % 2 ^ 16 = ((simdLane av t % 2 ^ 16 : Nat) : ℤ) := by
        exact_mod_cast (Int.natCast_emod (simdLane av t) (2 ^ 16)).symm
      rw [hmod16]
      have hlt16 : simdLane av t % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · subst h
      refine ⟨ha, fun t _ => ?_⟩
      have hlt := simdLane_lt av t
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
        Option.some.injEq]
      have h1 : (simdLane av t : ℤ) % 2 ^ 32 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (simdLane av t : ℤ) % 2 ^ 64 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1, h2, h2]
    · subst h
      refine ⟨ha, fun t _ => ?_⟩
      have hlt := simdLane_lt av t
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
        Option.some.injEq]
      have h1 : (simdLane av t : ℤ) % 2 ^ 32 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (simdLane av t : ℤ) % 2 ^ 64 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1, h2, h2]
    · subst h
      refine ⟨ha, fun t _ => ?_⟩
      have hlt := simdLane_lt av t
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
        Option.some.injEq]
      have h1 : (simdLane av t : ℤ) % 2 ^ 32 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (simdLane av t : ℤ) % 2 ^ 64 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h2, h1, h1]
    · subst h
      refine ⟨ha, fun t _ => ?_⟩
      have hlt := simdLane_lt av t
      simp only [Fn1.eval, Width.bits, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
        Option.some.injEq]
      have h1 : (simdLane av t : ℤ) % 2 ^ 32 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : (simdLane av t : ℤ) % 2 ^ 64 = (simdLane av t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h2, h1, h1]
  | pnot =>
    unfold simdFn1 at h; dsimp only at h
    split_ifs at h with hb
    · injection h with h'; subst h'
      have hbC := simdIsBool_sound ha hb
      refine ⟨simd_xor_clean ha (ones_boolClean ntid).toClean, fun t ht => ?_⟩
      have hlt2 := simdBool_lane_lt2 hbC (t := t)
      rw [simd_xor_lane, ones_lane ht]
      simp only [Fn1.eval, Option.some.injEq]
      by_cases h0 : simdLane av t = 0
      · simp [h0]
      · have h1 : simdLane av t = 1 := by omega
        simp [h1]
  | iun op ty =>
    rcases ty with ⟨bas, tw⟩
    cases op <;> cases tw <;> simp only [simdFn1, Option.some.injEq] at h <;> (try (cases h; done))
    subst h
    refine ⟨simd_xor_clean ha (mask32_clean ntid), fun t ht => ?_⟩
    rw [simd_xor_lane, mask32_lane ht]
    simp only [Fn1.eval, Width.bits, Option.some.injEq]
    have hlt := simdLane_lt av t
    have hcomp : ∀ (k x b : Nat), x < 2 ^ k → ((2 ^ k - 1) - x).testBit b = (decide (b < k) && !x.testBit b) := by
      intro k; induction k with
      | zero =>
        intro x b hx
        have hx0 : x = 0 := by omega
        subst hx0
        simp
      | succ k ih =>
        intro x b hx
        have hx2 : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
        have hdiv : ((2 ^ (k + 1) - 1) - x) / 2 = (2 ^ k - 1) - x / 2 := by rw [Nat.pow_succ]; omega
        have hmod : ((2 ^ (k + 1) - 1) - x) % 2 = 1 - x % 2 := by rw [Nat.pow_succ]; omega
        cases b with
        | zero =>
          simp only [Nat.testBit_zero, hmod, decide_eq_true (Nat.zero_lt_succ k), Bool.true_and]
          cases Nat.mod_two_eq_zero_or_one x with | inl h0 => simp [h0] | inr h1 => simp [h1]
        | succ b' =>
          rw [Nat.testBit_succ, hdiv, ih (x / 2) b' hx2, ← Nat.testBit_succ]
          simp [show b' + 1 < k + 1 ↔ b' < k by omega]
    have hxor : (2 ^ 32 - 1) - simdLane av t = simdLane av t ^^^ 4294967295 := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_xor, hcomp 32 (simdLane av t) b hlt]
      by_cases hb : b < 32
      · have h429 : (4294967295 : Nat).testBit b = true := by
          change (2 ^ 32 - 1).testBit b = true; rw [Nat.testBit_two_pow_sub_one]; simp [hb]
        rw [h429, Bool.xor_true, decide_eq_true hb, Bool.true_and]
      · have h0a : (simdLane av t).testBit b = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
        have h0b : (4294967295 : Nat).testBit b = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4294967295 < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h0a, h0b, decide_eq_false hb, Bool.false_and]; rfl
    have hshift : (-(simdLane av t : ℤ) - 1) % 2 ^ 32 = (((2 ^ 32 - 1) - simdLane av t : Nat) : ℤ) := by
      have hadd : -(simdLane av t : ℤ) - 1 + 2 ^ 32 = (((2 ^ 32 - 1) - simdLane av t : Nat) : ℤ) := by omega
      rw [← Int.add_emod_right, hadd]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hshift, hxor]
  | _ => simp [simdFn1] at h

def simdFn2VV (sc : SimdConsts) (f : Fn2) (av bv : Nat) : Option Nat :=
  match f with
  | .ibin .add { width := .w32, .. } => some (Nat.land (Nat.add av bv) sc.mask32)
  | .ibin .sub { width := .w32, .. } => some (Nat.land (Nat.sub (Nat.add av sc.carry32) bv) sc.mask32)
  | .ibin .and { width := .w16, .. } => some (Nat.land (Nat.land av bv) (Nat.mul sc.ones 65535))
  | .ibin .and { width := .w32, .. } | .ibin .and { width := .w64, .. } => some (Nat.land av bv)
  | .ibin .or  { width := .w32, .. } | .ibin .or  { width := .w64, .. } => some (Nat.lor av bv)
  | .ibin .xor { width := .w32, .. } | .ibin .xor { width := .w64, .. } => some (Nat.xor av bv)
  | .pack .b32 =>
    let m16 := Nat.mul sc.ones 65535
    some (Nat.lor (Nat.land av m16) (Nat.land (Nat.shiftLeft (Nat.land bv m16) 16) sc.mask32))
  | .pbin .and => if simdIsBool sc av && simdIsBool sc bv then some (Nat.land av bv) else none
  | .pbin .or  => if simdIsBool sc av && simdIsBool sc bv then some (Nat.lor av bv) else none
  | .pbin .xor => if simdIsBool sc av && simdIsBool sc bv then some (Nat.xor av bv) else none
  | .setp .eq { width := .w32, .. } | .setp .eq { width := .w64, .. } => some (simdSetpEq sc av bv)
  | .setp .ne { width := .w32, .. } | .setp .ne { width := .w64, .. } => some (simdSetpNe sc av bv)
  | .setp c { basic := bas, width := .w32 } =>
    let nonNegOk := (bas != .s) || (Nat.beq (Nat.land av sc.sign32) 0 && Nat.beq (Nat.land bv sc.sign32) 0)
    if nonNegOk then
      match c with
      | .lt => some (simdSetpLtU sc av bv)
      | .ge => some (simdSetpGeU sc av bv)
      | .gt => some (simdSetpLtU sc bv av)
      | .le => some (simdSetpGeU sc bv av)
      | _ => none
    else none
  | _ => none

theorem simdFn2VV_sound {ntid av bv rv : Nat} {f : Fn2}
    (ha : Simd32Clean ntid av) (hb : Simd32Clean ntid bv)
    (h : simdFn2VV (mkSimdConsts ntid) f av bv = some rv) :
    Simd32Clean ntid rv ∧ ∀ t < ntid, f.eval (simdLane av t : ℤ) (simdLane bv t : ℤ) = some (simdLane rv t : ℤ) := by
  cases f with
  | ibin op ty =>
    rcases ty with ⟨bas, tw⟩
    cases op <;> cases tw <;> simp only [simdFn2VV, Option.some.injEq] at h <;> (try (cases h; done))
    · subst h; refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
      rw [simd_add_lane ha hb ht]
      simp only [Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
      rw [Int.add_emod, read_w32_mod bas (simdLane_lt av t), read_w32_mod bas (simdLane_lt bv t)]
      exact_mod_cast (Int.natCast_emod (simdLane av t + simdLane bv t) (2 ^ 32)).symm
    · subst h; refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
      rw [simd_sub_lane ha hb ht]
      simp only [Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
      have haL := simdLane_lt av t; have hbL := simdLane_lt bv t
      rw [Int.sub_emod, read_w32_mod bas haL, read_w32_mod bas hbL]
      have hshift : ((simdLane av t : ℤ) - (simdLane bv t : ℤ)) % 2 ^ 32 =
          (((simdLane av t + 2 ^ 32 - simdLane bv t : Nat) : ℤ)) % 2 ^ 32 := by
        have h1 : (simdLane av t : ℤ) - (simdLane bv t : ℤ) + 2 ^ 32 =
            ((simdLane av t + 2 ^ 32 - simdLane bv t : Nat) : ℤ) := by omega
        rw [← Int.add_emod_right, h1]
      rw [hshift]; exact_mod_cast (Int.natCast_emod _ (2 ^ 32)).symm
    · subst h; refine ⟨simd_and_clean (simd_and_clean ha), fun t ht => ?_⟩
      rw [simd_and_lane, simd_and_lane, bcast32_lane (by decide : 65535 < 2 ^ 32) ht]
      have hbits : ∀ (x : Nat), ((ITy.read { basic := bas, width := .w16 } (x : ℤ)) % (2 ^ 16 : ℤ)).toNat = x &&& 65535 := by
        intro x
        have hmod : (ITy.read { basic := bas, width := .w16 } (x : ℤ)) % (2 ^ 16 : ℤ) = (x : ℤ) % 2 ^ 16 := by
          cases bas <;> simp only [ITy.read, toSigned, Width.bits, ↓reduceIte, reduceCtorEq] <;> split_ifs <;> omega
        rw [hmod]
        have h1 : ((x : ℤ) % 2 ^ 16).toNat = x % 2 ^ 16 := by omega
        rw [h1]
        exact (Nat.and_two_pow_sub_one_eq_mod x 16).symm
      simp only [Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq]
      have hbA := hbits (simdLane av t); have hbB := hbits (simdLane bv t)
      simp only [bitsOf, Width.bits]
      rw [hbA, hbB]
      have hassoc : (simdLane av t &&& 65535) &&& (simdLane bv t &&& 65535) = (simdLane av t &&& simdLane bv t) &&& 65535 := by
        apply Nat.eq_of_testBit_eq; intro j; simp [Nat.testBit_and, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
      rw [hassoc]
      have hlt : ((simdLane av t &&& simdLane bv t) &&& 65535) < 2 ^ 16 := by
        have : ((simdLane av t &&& simdLane bv t) &&& 65535) = (simdLane av t &&& simdLane bv t) % 2 ^ 16 :=
          Nat.and_two_pow_sub_one_eq_mod _ 16
        rw [this]; exact Nat.mod_lt _ (by decide)
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · subst h; refine ⟨simd_and_clean ha, fun t _ => ?_⟩
      rw [simd_and_lane]
      simp only [Fn2.eval, IBin.eval, Width.bits, bitsOf_w32_read_nat bas (simdLane_lt av t),
        bitsOf_w32_read_nat bas (simdLane_lt bv t), Option.map_some, Option.some.injEq]
      have hlt : (simdLane av t &&& simdLane bv t) < 2 ^ 32 := by
        apply lt_two_pow_of_testBit_zero; intro j hj
        rw [Nat.testBit_and, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt av t) (Nat.pow_le_pow_right (by decide) hj)), Bool.false_and]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · subst h; refine ⟨simd_and_clean ha, fun t _ => ?_⟩
      rw [simd_and_lane]
      simp only [Fn2.eval, IBin.eval, Width.bits, bitsOf_w64_read_nat bas (simdLane_lt av t),
        bitsOf_w64_read_nat bas (simdLane_lt bv t), Option.map_some, Option.some.injEq]
      have hlt : (simdLane av t &&& simdLane bv t) < 2 ^ 32 := by
        apply lt_two_pow_of_testBit_zero; intro j hj
        rw [Nat.testBit_and, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt av t) (Nat.pow_le_pow_right (by decide) hj)), Bool.false_and]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · subst h; refine ⟨simd_or_clean ha hb, fun t _ => ?_⟩
      rw [simd_or_lane]
      simp only [Fn2.eval, IBin.eval, Width.bits, bitsOf_w32_read_nat bas (simdLane_lt av t),
        bitsOf_w32_read_nat bas (simdLane_lt bv t), Option.map_some, Option.some.injEq]
      have hlt : (simdLane av t ||| simdLane bv t) < 2 ^ 32 := by
        apply lt_two_pow_of_testBit_zero; intro j hj
        rw [Nat.testBit_or, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt av t) (Nat.pow_le_pow_right (by decide) hj)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt bv t) (Nat.pow_le_pow_right (by decide) hj))]; rfl
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · subst h; refine ⟨simd_or_clean ha hb, fun t _ => ?_⟩
      rw [simd_or_lane]
      simp only [Fn2.eval, IBin.eval, Width.bits, bitsOf_w64_read_nat bas (simdLane_lt av t),
        bitsOf_w64_read_nat bas (simdLane_lt bv t), Option.map_some, Option.some.injEq]
      have hlt : (simdLane av t ||| simdLane bv t) < 2 ^ 32 := by
        apply lt_two_pow_of_testBit_zero; intro j hj
        rw [Nat.testBit_or, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt av t) (Nat.pow_le_pow_right (by decide) hj)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt bv t) (Nat.pow_le_pow_right (by decide) hj))]; rfl
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · subst h; refine ⟨simd_xor_clean ha hb, fun t _ => ?_⟩
      rw [simd_xor_lane]
      simp only [Fn2.eval, IBin.eval, Width.bits, bitsOf_w32_read_nat bas (simdLane_lt av t),
        bitsOf_w32_read_nat bas (simdLane_lt bv t), Option.map_some, Option.some.injEq]
      have hlt : (simdLane av t ^^^ simdLane bv t) < 2 ^ 32 := by
        apply lt_two_pow_of_testBit_zero; intro j hj
        rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt av t) (Nat.pow_le_pow_right (by decide) hj)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt bv t) (Nat.pow_le_pow_right (by decide) hj))]; rfl
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · subst h; refine ⟨simd_xor_clean ha hb, fun t _ => ?_⟩
      rw [simd_xor_lane]
      simp only [Fn2.eval, IBin.eval, Width.bits, bitsOf_w64_read_nat bas (simdLane_lt av t),
        bitsOf_w64_read_nat bas (simdLane_lt bv t), Option.map_some, Option.some.injEq]
      have hlt : (simdLane av t ^^^ simdLane bv t) < 2 ^ 32 := by
        apply lt_two_pow_of_testBit_zero; intro j hj
        rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt av t) (Nat.pow_le_pow_right (by decide) hj)),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (simdLane_lt bv t) (Nat.pow_le_pow_right (by decide) hj))]; rfl
      exact Int.emod_eq_of_lt (by omega) (by omega)
  | pbin op =>
    cases op with
    | and =>
      unfold simdFn2VV at h; dsimp only at h; split_ifs at h with hbb
      · injection h with h'; subst h'
        have haB := simdIsBool_sound ha (Bool.and_eq_true_iff.mp hbb).1
        have hbB := simdIsBool_sound hb (Bool.and_eq_true_iff.mp hbb).2
        refine ⟨simd_and_clean ha, fun t _ => ?_⟩
        have h1 := simdBool_lane_lt2 haB (t := t); have h2 := simdBool_lane_lt2 hbB (t := t)
        rw [simd_and_lane]; simp only [Fn2.eval, Option.some.injEq]
        by_cases ha0 : simdLane av t = 0 <;> by_cases hb0 : simdLane bv t = 0
        · simp [ha0, hb0]
        · have hb1 : simdLane bv t = 1 := by omega
          simp [ha0, hb1]
        · have ha1 : simdLane av t = 1 := by omega
          simp [ha1, hb0]
        · have ha1 : simdLane av t = 1 := by omega
          have hb1 : simdLane bv t = 1 := by omega
          simp [ha1, hb1]
    | or =>
      unfold simdFn2VV at h; dsimp only at h; split_ifs at h with hbb
      · injection h with h'; subst h'
        have haB := simdIsBool_sound ha (Bool.and_eq_true_iff.mp hbb).1
        have hbB := simdIsBool_sound hb (Bool.and_eq_true_iff.mp hbb).2
        refine ⟨simd_or_clean ha hb, fun t _ => ?_⟩
        have h1 := simdBool_lane_lt2 haB (t := t); have h2 := simdBool_lane_lt2 hbB (t := t)
        rw [simd_or_lane]; simp only [Fn2.eval, Option.some.injEq]
        by_cases ha0 : simdLane av t = 0 <;> by_cases hb0 : simdLane bv t = 0
        · simp [ha0, hb0]
        · have hb1 : simdLane bv t = 1 := by omega
          simp [ha0, hb1]
        · have ha1 : simdLane av t = 1 := by omega
          simp [ha1, hb0]
        · have ha1 : simdLane av t = 1 := by omega
          have hb1 : simdLane bv t = 1 := by omega
          simp [ha1, hb1]
    | xor =>
      unfold simdFn2VV at h; dsimp only at h; split_ifs at h with hbb
      · injection h with h'; subst h'
        have haB := simdIsBool_sound ha (Bool.and_eq_true_iff.mp hbb).1
        have hbB := simdIsBool_sound hb (Bool.and_eq_true_iff.mp hbb).2
        refine ⟨simd_xor_clean ha hb, fun t _ => ?_⟩
        have h1 := simdBool_lane_lt2 haB (t := t); have h2 := simdBool_lane_lt2 hbB (t := t)
        rw [simd_xor_lane]; simp only [Fn2.eval, Option.some.injEq]
        by_cases ha0 : simdLane av t = 0 <;> by_cases hb0 : simdLane bv t = 0
        · simp [ha0, hb0]
        · have hb1 : simdLane bv t = 1 := by omega
          simp [ha0, hb1]
        · have ha1 : simdLane av t = 1 := by omega
          simp [ha1, hb0]
        · have ha1 : simdLane av t = 1 := by omega
          have hb1 : simdLane bv t = 1 := by omega
          simp [ha1, hb1]
  | setp c ty =>
    rcases ty with ⟨bas, tw⟩
    cases tw with
    | w64 =>
      cases c <;> simp only [simdFn2VV, Option.some.injEq] at h <;> (try (cases h; done))
      · subst h; refine ⟨simdSetpEq_clean ntid av bv, fun t ht => ?_⟩
        rw [simdSetpEq_lane ha hb ht]
        have haL := simdLane_lt av t; have hbL := simdLane_lt bv t
        have haS : toSigned .w64 (simdLane av t : ℤ) = (simdLane av t : ℤ) := by unfold toSigned; simp [Width.bits]; omega
        have hbS : toSigned .w64 (simdLane bv t : ℤ) = (simdLane bv t : ℤ) := by unfold toSigned; simp [Width.bits]; omega
        simp only [Fn2.eval, Cmp.eval, haS, hbS, ite_self, Option.some.injEq]
        by_cases heq : simdLane av t = simdLane bv t <;> simp [heq]
      · subst h; refine ⟨simdSetpNe_clean ntid av bv, fun t ht => ?_⟩
        rw [simdSetpNe_lane ha hb ht]
        have haL := simdLane_lt av t; have hbL := simdLane_lt bv t
        have haS : toSigned .w64 (simdLane av t : ℤ) = (simdLane av t : ℤ) := by unfold toSigned; simp [Width.bits]; omega
        have hbS : toSigned .w64 (simdLane bv t : ℤ) = (simdLane bv t : ℤ) := by unfold toSigned; simp [Width.bits]; omega
        simp only [Fn2.eval, Cmp.eval, haS, hbS, ite_self, Option.some.injEq]
        by_cases heq : simdLane av t = simdLane bv t <;> simp [heq]
    | w32 =>
      cases c with
      | eq =>
        simp only [simdFn2VV, Option.some.injEq] at h; subst h
        refine ⟨simdSetpEq_clean ntid av bv, fun t ht => ?_⟩
        rw [simdSetpEq_lane ha hb ht]
        simp only [Fn2.eval, Cmp.eval, Option.some.injEq]
        by_cases hbs : bas = .s
        · simp only [hbs, ↓reduceIte]
          have hiff := toSigned_w32_eq_iff (simdLane_lt av t) (simdLane_lt bv t)
          by_cases heq : simdLane av t = simdLane bv t
          · simp [heq]
          · have hne : toSigned .w32 (simdLane av t : ℤ) ≠ toSigned .w32 (simdLane bv t : ℤ) := fun hc => heq (hiff.mp hc)
            simp [heq, hne]
        · simp only [hbs, ↓reduceIte]
          by_cases heq : simdLane av t = simdLane bv t <;> simp [heq]
      | ne =>
        simp only [simdFn2VV, Option.some.injEq] at h; subst h
        refine ⟨simdSetpNe_clean ntid av bv, fun t ht => ?_⟩
        rw [simdSetpNe_lane ha hb ht]
        simp only [Fn2.eval, Cmp.eval, Option.some.injEq]
        by_cases hbs : bas = .s
        · simp only [hbs, ↓reduceIte]
          have hiff := toSigned_w32_eq_iff (simdLane_lt av t) (simdLane_lt bv t)
          by_cases heq : simdLane av t = simdLane bv t
          · simp [heq]
          · have hne : toSigned .w32 (simdLane av t : ℤ) ≠ toSigned .w32 (simdLane bv t : ℤ) := fun hc => heq (hiff.mp hc)
            simp [heq, hne]
        · simp only [hbs, ↓reduceIte]
          by_cases heq : simdLane av t = simdLane bv t <;> simp [heq]
      | lt | le | gt | ge =>
        unfold simdFn2VV at h; dsimp only at h
        split_ifs at h with hok
        · injection h with h'; subst h'
          have hread : ∀ t < ntid,
              (if bas = .s then (toSigned .w32 (simdLane av t : ℤ), toSigned .w32 (simdLane bv t : ℤ))
               else ((simdLane av t : ℤ), (simdLane bv t : ℤ))) =
              ((simdLane av t : ℤ), (simdLane bv t : ℤ)) := by
            intro t ht
            by_cases hs : bas = .s
            · subst hs
              simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hok
              have ha31 := simdSignZero_lt ha hok.1 ht
              have hb31 := simdSignZero_lt hb hok.2 ht
              have h1 : toSigned .w32 (simdLane av t : ℤ) = (simdLane av t : ℤ) := by
                unfold toSigned; simp [Width.bits]; omega
              have h2 : toSigned .w32 (simdLane bv t : ℤ) = (simdLane bv t : ℤ) := by
                unfold toSigned; simp [Width.bits]; omega
              simp [h1, h2]
            · simp [hs]
          first
          | (refine ⟨simdSetpLtU_clean ntid av bv, fun t ht => ?_⟩
             rw [simdSetpLtU_lane ha hb ht]; simp only [Fn2.eval, hread t ht, Cmp.eval, Option.some.injEq]
             by_cases hlt : simdLane av t < simdLane bv t <;> simp [hlt])
          | (refine ⟨simdSetpGeU_clean ntid av bv, fun t ht => ?_⟩
             rw [simdSetpGeU_lane ha hb ht]; simp only [Fn2.eval, hread t ht, Cmp.eval, Option.some.injEq]
             by_cases hle : simdLane bv t ≤ simdLane av t <;> simp [hle])
          | (refine ⟨simdSetpLtU_clean ntid bv av, fun t ht => ?_⟩
             rw [simdSetpLtU_lane hb ha ht]; simp only [Fn2.eval, hread t ht, Cmp.eval, Option.some.injEq]
             by_cases hlt : simdLane bv t < simdLane av t <;> simp [hlt])
          | (refine ⟨simdSetpGeU_clean ntid bv av, fun t ht => ?_⟩
             rw [simdSetpGeU_lane hb ha ht]; simp only [Fn2.eval, hread t ht, Cmp.eval, Option.some.injEq]
             by_cases hle : simdLane av t ≤ simdLane bv t <;> simp [hle])
      | num | nan => simp [simdFn2VV] at h
    | _ => simp [simdFn2VV] at h
  | pack p =>
    cases p <;> simp only [simdFn2VV, Option.some.injEq] at h <;> (try (cases h; done))
    subst h
    set m16 := Nat.mul (mkSimdConsts ntid).ones 65535
    have ha16 : Simd32Clean ntid (Nat.land av m16) := simd_and_clean ha
    have hb16 : Simd32Clean ntid (Nat.land bv m16) := simd_and_clean hb
    have hsh : Simd32Clean ntid (Nat.land (Nat.shiftLeft (Nat.land bv m16) 16) (mkSimdConsts ntid).mask32) :=
      land_mask32_clean ntid _
    refine ⟨simd_or_clean ha16 hsh, fun t ht => ?_⟩
    rw [simd_or_lane, simd_and_lane, bcast32_lane (by decide : 65535 < 2 ^ 32) ht,
        simd_shl_lane hb16 (by decide : 16 ≤ 31) ht, simd_and_lane, bcast32_lane (by decide : 65535 < 2 ^ 32) ht]
    simp only [Fn2.eval, Width.bits, Option.some.injEq]
    have haM : simdLane av t &&& 65535 = simdLane av t % 2 ^ 16 := Nat.and_two_pow_sub_one_eq_mod _ 16
    have hbM : simdLane bv t &&& 65535 = simdLane bv t % 2 ^ 16 := Nat.and_two_pow_sub_one_eq_mod _ 16
    rw [haM, hbM]
    have haLt : simdLane av t % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have hbLt : simdLane bv t % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have hmod32 : (simdLane bv t % 2 ^ 16 * 2 ^ 16) % 2 ^ 32 = simdLane bv t % 2 ^ 16 * 2 ^ 16 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod32]
    have horEq : (simdLane av t % 2 ^ 16) ||| (simdLane bv t % 2 ^ 16 * 2 ^ 16) =
        simdLane av t % 2 ^ 16 + simdLane bv t % 2 ^ 16 * 2 ^ 16 := by
      set a := simdLane av t % 2 ^ 16
      set b := simdLane bv t % 2 ^ 16
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_or]
      have hsh16 : b * 2 ^ 16 = b <<< 16 := by rw [Nat.shiftLeft_eq]
      by_cases hj : j < 16
      · have hpow : 2 ^ 16 = 2 ^ j * 2 ^ (16 - j) := by rw [← Nat.pow_add]; congr 1; omega
        have hdiv : (a + b * 2 ^ 16) / 2 ^ j = a / 2 ^ j + b * 2 ^ (16 - j) := by
          calc (a + b * 2 ^ 16) / 2 ^ j
              = (a + (b * 2 ^ (16 - j)) * 2 ^ j) / 2 ^ j := by rw [hpow]; ring_nf
            _ = a / 2 ^ j + b * 2 ^ (16 - j) := Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)
        have heven : 2 ∣ 2 ^ (16 - j) := by
          have : 16 - j = (15 - j) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        have hmod2 : (a + b * 2 ^ 16) / 2 ^ j % 2 = a / 2 ^ j % 2 := by
          rw [hdiv]; rcases heven with ⟨k, hk⟩; rw [hk]
          have : b * (2 * k) = 2 * (b * k) := by ring
          rw [this]; omega
        rw [hsh16, Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ 16 ≤ j), Bool.false_and, Bool.or_false]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, ← hsh16, hmod2]
      · have h0 : a.testBit j = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le haLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hpow : 2 ^ j = 2 ^ 16 * 2 ^ (j - 16) := by rw [← Nat.pow_add]; congr 1; omega
        have hdiv : (a + b * 2 ^ 16) / 2 ^ j = b / 2 ^ (j - 16) := by
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 16),
              Nat.div_eq_of_lt haLt, Nat.zero_add]
        rw [h0, Bool.false_or, hsh16, Nat.testBit_shiftLeft, decide_eq_true (by omega : 16 ≤ j), Bool.true_and]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, ← hsh16, hdiv]
    rw [horEq]
    have haZ : (simdLane av t : ℤ) % 2 ^ 16 = ((simdLane av t % 2 ^ 16 : Nat) : ℤ) := by
      exact_mod_cast (Int.natCast_emod (simdLane av t) (2 ^ 16)).symm
    have hbZ : (simdLane bv t : ℤ) % 2 ^ 16 = ((simdLane bv t % 2 ^ 16 : Nat) : ℤ) := by
      exact_mod_cast (Int.natCast_emod (simdLane bv t) (2 ^ 16)).symm
    rw [haZ, hbZ]; push_cast; ring
  | _ => simp [simdFn2VV] at h

def simdFn2VS (sc : SimdConsts) (f : Fn2) (av : Nat) (y : ℤ) : Option Nat :=
  match f with
  | .shl { width := .w32, .. } =>
    match y with
    | .ofNat s => if Nat.ble s 31 then some (Nat.land (Nat.shiftLeft av s) sc.mask32) else none
    | _ => none
  | .shr { basic := .u, width := .w32 } | .shr { basic := .b, width := .w32 } =>
    match y with
    | .ofNat s => if Nat.ble s 31 then some (Nat.land (Nat.shiftRight av s) sc.mask32) else none
    | _ => none
  | .shr { basic := .s, width := .w32 } =>
    match y with
    | .ofNat s => if Nat.ble s 31 then some (simdShrS32 sc av s) else none
    | _ => none
  | .ibin .mulLo { width := .w32, .. } =>
    match y with
    | .ofNat yn => if Nat.ble yn 4294967295 then some (Nat.land (Nat.mul av yn) sc.mask32) else none
    | _ => none
  | .ibin .div { basic := .u, width := .w32 } =>
    match y with
    | .ofNat yn =>
      let s := Nat.log2 yn
      if Nat.ble 1 yn && Nat.ble s 31 && Nat.beq (Nat.shiftLeft 1 s) yn then
        some (Nat.land (Nat.shiftRight av s) sc.mask32)
      else none
    | _ => none
  | .ibin .rem { basic := .u, width := .w32 } =>
    match y with
    | .ofNat yn =>
      let s := Nat.log2 yn
      if Nat.ble 1 yn && Nat.ble s 31 && Nat.beq (Nat.shiftLeft 1 s) yn then
        some (Nat.land av (Nat.mul sc.ones (yn - 1)))
      else none
    | _ => none
  | _ =>
    match y with
    | .ofNat yn => if Nat.ble yn 4294967295 then simdFn2VV sc f av (Nat.mul sc.ones yn) else none
    | _ => none

private theorem simdFn2VS_fb {ntid av rv : Nat} {g : Fn2} {y : ℤ}
    (ha : Simd32Clean ntid av)
    (h0 : (match y with | .ofNat yn => if Nat.ble yn 4294967295 then simdFn2VV (mkSimdConsts ntid) g av (Nat.mul (mkSimdConsts ntid).ones yn) else none | _ => none) = some rv) :
    Simd32Clean ntid rv ∧ ∀ t < ntid, g.eval (simdLane av t : ℤ) y = some (simdLane rv t : ℤ) := by
  cases y with
  | negSucc _ => cases h0
  | ofNat yn =>
    dsimp only at h0; split_ifs at h0 with hle
    · have hyn : yn < 2 ^ 32 := by have := Nat.le_of_ble_eq_true hle; omega
      obtain ⟨hC, hL⟩ := simdFn2VV_sound ha (bcast32_clean ntid hyn) h0
      refine ⟨hC, fun t ht => ?_⟩
      have ht' := hL t ht
      rw [bcast32_lane hyn ht] at ht'
      exact ht'

theorem simdFn2VS_sound {ntid av rv : Nat} {f : Fn2} {y : ℤ}
    (ha : Simd32Clean ntid av) (h : simdFn2VS (mkSimdConsts ntid) f av y = some rv) :
    Simd32Clean ntid rv ∧ ∀ t < ntid, f.eval (simdLane av t : ℤ) y = some (simdLane rv t : ℤ) := by
  cases f with
  | shl ty =>
    rcases ty with ⟨bas, tw⟩
    cases tw <;> (try (unfold simdFn2VS at h; dsimp only at h; exact simdFn2VS_fb ha h))
    unfold simdFn2VS at h; dsimp only at h; cases y with
    | negSucc _ => cases h
    | ofNat s =>
      dsimp only at h; split_ifs at h with hle
      · injection h with h'; subst h'
        have hs : s ≤ 31 := Nat.le_of_ble_eq_true hle
        refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
        rw [simd_shl_lane ha hs ht]
        simp only [Fn2.eval, Width.bits, Int.ofNat_eq_natCast, Int.toNat_natCast, Option.some.injEq]
        rw [Nat.min_eq_left (by omega : s ≤ 32)]
        exact_mod_cast (Int.natCast_emod (simdLane av t * 2 ^ s) (2 ^ 32)).symm
  | shr ty =>
    rcases ty with ⟨bas, tw⟩
    cases tw <;> (try (cases bas <;> unfold simdFn2VS at h <;> dsimp only at h <;> exact simdFn2VS_fb ha h))
    cases bas with
    | u | b =>
      unfold simdFn2VS at h; dsimp only at h; cases y with
      | negSucc _ => cases h
      | ofNat s =>
        dsimp only at h; split_ifs at h with hle
        · injection h with h'; subst h'
          have hs : s ≤ 31 := Nat.le_of_ble_eq_true hle
          refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
          rw [simd_shrU_lane ha hs ht]
          simp only [Fn2.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Int.ofNat_eq_natCast, Int.toNat_natCast, Option.some.injEq]
          rw [Nat.min_eq_left (by omega : s ≤ 32)]
          have hdivZ : (simdLane av t : ℤ) / (2 ^ s : ℤ) = ((simdLane av t / 2 ^ s : Nat) : ℤ) := by
            exact_mod_cast (Int.natCast_ediv (simdLane av t) (2 ^ s)).symm
          rw [hdivZ]
          have hlt : simdLane av t / 2 ^ s < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (simdLane_lt av t)
          exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
    | s =>
      unfold simdFn2VS at h; dsimp only at h; cases y with
      | negSucc _ => cases h
      | ofNat s =>
        dsimp only at h; split_ifs at h with hle
        · injection h with h'; subst h'
          have hs : s ≤ 31 := Nat.le_of_ble_eq_true hle
          refine ⟨simdShrS32_clean ha, fun t ht => ?_⟩
          simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, Int.ofNat_eq_natCast, Int.toNat_natCast, Option.some.injEq]
          rw [Nat.min_eq_left (by omega : s ≤ 32)]
          exact (simdShrS32_lane_int ha hs ht).symm
    | f => unfold simdFn2VS at h; dsimp only at h; exact simdFn2VS_fb ha h
  | ibin op ty =>
    cases op with
    | mulLo =>
      rcases ty with ⟨bas, tw⟩
      cases tw <;> (try (unfold simdFn2VS at h; dsimp only at h; exact simdFn2VS_fb ha h))
      unfold simdFn2VS at h; dsimp only at h; cases y with
      | negSucc _ => cases h
      | ofNat yn =>
        dsimp only at h; split_ifs at h with hle
        · injection h with h'; subst h'
          have hyn : yn < 2 ^ 32 := by have := Nat.le_of_ble_eq_true hle; omega
          refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
          rw [simd_mul_scalar_lane ha hyn ht]
          simp only [Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq, Int.ofNat_eq_natCast]
          rw [Int.mul_emod, read_w32_mod bas (simdLane_lt av t), read_w32_mod bas hyn]
          exact_mod_cast (Int.natCast_emod (simdLane av t * yn) (2 ^ 32)).symm
    | div =>
      rcases ty with ⟨bas, tw⟩
      cases bas <;> cases tw <;> (try (unfold simdFn2VS at h; dsimp only at h; exact simdFn2VS_fb ha h))
      unfold simdFn2VS at h; dsimp only at h; cases y with
      | negSucc _ => cases h
      | ofNat yn =>
        dsimp only at h; split_ifs at h with hcond
        · injection h with h'; subst h'
          simp only [Bool.and_eq_true] at hcond
          have hge1 : 1 ≤ yn := Nat.le_of_ble_eq_true hcond.1.1
          have hs : Nat.log2 yn ≤ 31 := Nat.le_of_ble_eq_true hcond.1.2
          have hpow : 2 ^ Nat.log2 yn = yn := by
            have heq := Nat.eq_of_beq_eq_true hcond.2
            have hsh : Nat.shiftLeft 1 (Nat.log2 yn) = 1 * 2 ^ Nat.log2 yn := Nat.shiftLeft_eq 1 (Nat.log2 yn)
            omega
          have hynLt : yn < 2 ^ 32 := by
            rw [← hpow]
            exact Nat.pow_lt_pow_right (by decide) (by omega)
          refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
          rw [simd_shrU_lane ha hs ht, hpow]
          have hlt := simdLane_lt av t
          simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Int.ofNat_eq_natCast]
          have hne0 : ¬((yn : ℤ) = 0 ∨ False ∧ (simdLane av t : ℤ) = -2 ^ (32 - 1) ∧ False) := by omega
          rw [if_neg hne0]
          simp only [Option.map_some, Option.some.injEq]
          have hdivZ : Int.tdiv (simdLane av t : ℤ) (yn : ℤ) = ((simdLane av t / yn : Nat) : ℤ) := by
            rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
            exact_mod_cast (Int.natCast_ediv (simdLane av t) yn).symm
          rw [hdivZ]
          have hqLt : simdLane av t / yn < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt
          exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hqLt)
    | rem =>
      rcases ty with ⟨bas, tw⟩
      cases bas <;> cases tw <;> (try (unfold simdFn2VS at h; dsimp only at h; exact simdFn2VS_fb ha h))
      unfold simdFn2VS at h; dsimp only at h; cases y with
      | negSucc _ => cases h
      | ofNat yn =>
        dsimp only at h; split_ifs at h with hcond
        · injection h with h'; subst h'
          simp only [Bool.and_eq_true] at hcond
          have hge1 : 1 ≤ yn := Nat.le_of_ble_eq_true hcond.1.1
          have hs : Nat.log2 yn ≤ 31 := Nat.le_of_ble_eq_true hcond.1.2
          have hpow : 2 ^ Nat.log2 yn = yn := by
            have heq := Nat.eq_of_beq_eq_true hcond.2
            have hsh : Nat.shiftLeft 1 (Nat.log2 yn) = 1 * 2 ^ Nat.log2 yn := Nat.shiftLeft_eq 1 (Nat.log2 yn)
            omega
          have hynLt : yn < 2 ^ 32 := by
            rw [← hpow]
            exact Nat.pow_lt_pow_right (by decide) (by omega)
          refine ⟨simd_and_clean ha, fun t ht => ?_⟩
          rw [simd_and_lane, bcast32_lane (by omega : yn - 1 < 2 ^ 32) ht]
          have hlt := simdLane_lt av t
          have hynPos : (yn : ℤ) ≠ 0 := by omega
          simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, reduceCtorEq, ↓reduceIte, Int.ofNat_eq_natCast,
            hynPos, false_and, or_self, Option.map_some, Option.some.injEq]
          rw [Int.tmod_eq_emod_of_nonneg (by omega)]
          have hmodZ : (simdLane av t : ℤ) % (yn : ℤ) = ((simdLane av t % yn : Nat) : ℤ) := by
            exact_mod_cast (Int.natCast_emod (simdLane av t) yn).symm
          have hremLt : simdLane av t % yn < 2 ^ 32 := by
            have : simdLane av t % yn < yn := Nat.mod_lt _ (by omega)
            omega
          rw [hmodZ, Int.emod_eq_of_lt (by omega) (by omega)]
          have hand : simdLane av t &&& (yn - 1) = simdLane av t % yn := by
            rw [← hpow]; exact Nat.and_two_pow_sub_one_eq_mod (simdLane av t) (Nat.log2 yn)
          rw [hand]
    | _ => unfold simdFn2VS at h; dsimp only at h; exact simdFn2VS_fb ha h
  | _ => unfold simdFn2VS at h; dsimp only at h; exact simdFn2VS_fb ha h

def simdFn2SV (sc : SimdConsts) (f : Fn2) (x : ℤ) (bv : Nat) : Option Nat :=
  match f with
  | .ibin .mulLo { width := .w32, .. } =>
    match x with
    | .ofNat xn => if Nat.ble xn 4294967295 then some (Nat.land (Nat.mul bv xn) sc.mask32) else none
    | _ => none
  | _ =>
    match x with
    | .ofNat xn => if Nat.ble xn 4294967295 then simdFn2VV sc f (Nat.mul sc.ones xn) bv else none
    | _ => none

private theorem simdFn2SV_fb {ntid bv rv : Nat} {g : Fn2} {x : ℤ}
    (hb : Simd32Clean ntid bv)
    (h0 : (match x with | .ofNat xn => if Nat.ble xn 4294967295 then simdFn2VV (mkSimdConsts ntid) g (Nat.mul (mkSimdConsts ntid).ones xn) bv else none | _ => none) = some rv) :
    Simd32Clean ntid rv ∧ ∀ t < ntid, g.eval x (simdLane bv t : ℤ) = some (simdLane rv t : ℤ) := by
  cases x with
  | negSucc _ => cases h0
  | ofNat xn =>
    dsimp only at h0; split_ifs at h0 with hle
    · have hxn : xn < 2 ^ 32 := by have := Nat.le_of_ble_eq_true hle; omega
      obtain ⟨hC, hL⟩ := simdFn2VV_sound (bcast32_clean ntid hxn) hb h0
      refine ⟨hC, fun t ht => ?_⟩
      have ht' := hL t ht
      rw [bcast32_lane hxn ht] at ht'
      exact ht'

theorem simdFn2SV_sound {ntid bv rv : Nat} {f : Fn2} {x : ℤ}
    (hb : Simd32Clean ntid bv) (h : simdFn2SV (mkSimdConsts ntid) f x bv = some rv) :
    Simd32Clean ntid rv ∧ ∀ t < ntid, f.eval x (simdLane bv t : ℤ) = some (simdLane rv t : ℤ) := by
  cases f with
  | ibin op ty =>
    cases op with
    | mulLo =>
      rcases ty with ⟨bas, tw⟩
      cases tw <;> (try (unfold simdFn2SV at h; dsimp only at h; exact simdFn2SV_fb hb h))
      unfold simdFn2SV at h; dsimp only at h; cases x with
      | negSucc _ => cases h
      | ofNat xn =>
        dsimp only at h; split_ifs at h with hle
        · injection h with h'; subst h'
          have hxn : xn < 2 ^ 32 := by have := Nat.le_of_ble_eq_true hle; omega
          refine ⟨land_mask32_clean ntid _, fun t ht => ?_⟩
          rw [simd_mul_scalar_lane hb hxn ht]
          simp only [Fn2.eval, IBin.eval, Width.bits, Option.map_some, Option.some.injEq, Int.ofNat_eq_natCast]
          rw [Int.mul_emod, read_w32_mod bas hxn, read_w32_mod bas (simdLane_lt bv t), Int.mul_comm]
          exact_mod_cast (Int.natCast_emod (simdLane bv t * xn) (2 ^ 32)).symm
    | _ => unfold simdFn2SV at h; dsimp only at h; exact simdFn2SV_fb hb h
  | _ => unfold simdFn2SV at h; dsimp only at h; exact simdFn2SV_fb hb h

/-! ### 64-bit uniform-high OR (`simdHi`), `lo.b64`, and 32-bit `madLo` SIMD helpers -/

theorem simdOr64VS_sound {ntid av yn : Nat} {bas : Basic}
    (ha : Simd32Clean ntid av) (hyn : yn < 2 ^ 64) :
    let hi := Nat.shiftRight yn 32
    let lo := Nat.lor av (Nat.mul (mkSimdConsts ntid).ones (Nat.land yn 4294967295))
    hi < 2 ^ 32 ∧ Simd32Clean ntid lo ∧
    ∀ t < ntid,
      (Fn2.ibin .or { basic := bas, width := .w64 }).eval (simdLane av t : ℤ) (yn : ℤ) =
        some ((hi * 2 ^ 32 + simdLane lo t : Nat) : ℤ) := by
  dsimp only
  have hsr : Nat.shiftRight yn 32 = yn / 2 ^ 32 := by
    change yn >>> 32 = yn / 2 ^ 32; exact Nat.shiftRight_eq_div_pow yn 32
  have hhi : Nat.shiftRight yn 32 < 2 ^ 32 := by rw [hsr]; omega
  have hloN : Nat.land yn 4294967295 = yn % 2 ^ 32 := by
    have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
    change (yn &&& 4294967295) = yn % 2 ^ 32
    rw [h429]; exact Nat.and_two_pow_sub_one_eq_mod yn 32
  have hloLt : Nat.land yn 4294967295 < 2 ^ 32 := by rw [hloN]; exact Nat.mod_lt _ (by decide)
  have hClean : Simd32Clean ntid (Nat.lor av (Nat.mul (mkSimdConsts ntid).ones (Nat.land yn 4294967295))) :=
    simd_or_clean ha (bcast32_clean ntid hloLt)
  refine ⟨hhi, hClean, fun t ht => ?_⟩
  rw [simd_or_lane, bcast32_lane hloLt ht, hloN]
  have haL := simdLane_lt av t
  have hbitsA : bitsOf .w64 (ITy.read { basic := bas, width := .w64 } (simdLane av t : ℤ)) = simdLane av t :=
    bitsOf_w64_read_nat bas haL
  have hbitsY : bitsOf .w64 (ITy.read { basic := bas, width := .w64 } (yn : ℤ)) = yn := by
    unfold ITy.read bitsOf toSigned; simp only [Width.bits]
    split_ifs <;> omega
  simp only [Fn2.eval, IBin.eval, Width.bits, hbitsA, hbitsY, Option.map_some, Option.some.injEq]
  have horEq : (simdLane av t ||| yn) = Nat.shiftRight yn 32 * 2 ^ 32 + (simdLane av t ||| yn % 2 ^ 32) := by
    have hlo2 : (simdLane av t ||| yn % 2 ^ 32) < 2 ^ 32 := by
      apply lt_two_pow_of_testBit_zero; intro j hj
      rw [Nat.testBit_or, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le haL (Nat.pow_le_pow_right (by decide) hj)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt yn (by decide)) (Nat.pow_le_pow_right (by decide) hj))]; rfl
    have haddBit : ∀ (a b j : Nat), b < 2 ^ 32 →
        (a * 2 ^ 32 + b).testBit j = if j < 32 then b.testBit j else a.testBit (j - 32) := by
      intro a b j hb
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hj : j < 32
      · rw [if_pos hj, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ 32 = 2 ^ j * 2 ^ (32 - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        have hmulEq : a * 2 ^ 32 = 2 ^ j * (a * 2 ^ (32 - j)) := by
          rw [hpow, Nat.mul_left_comm]
        have hdiv : (a * 2 ^ 32 + b) / 2 ^ j = a * 2 ^ (32 - j) + b / 2 ^ j := by
          rw [hmulEq, Nat.mul_add_div (Nat.two_pow_pos j)]
        have heven : 2 ∣ 2 ^ (32 - j) := by
          have : 32 - j = (31 - j) + 1 := by omega
          rw [this, Nat.pow_succ]; exact ⟨2 ^ (31 - j), by omega⟩
        obtain ⟨q, hq⟩ := heven
        rw [hdiv, hq]
        have hmod2 : (a * (2 * q) + b / 2 ^ j) % 2 = (b / 2 ^ j) % 2 := by
          rw [Nat.mul_left_comm, Nat.mul_add_mod]
        rw [hmod2]
      · rw [if_neg hj, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ j = 2 ^ 32 * 2 ^ (j - 32) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv32 : (a * 2 ^ 32 + b) / 2 ^ 32 = a := by
          rw [Nat.mul_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]
        rw [hdiv32]
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_or, haddBit _ _ j hlo2]
    by_cases hj : j < 32
    · rw [if_pos hj, Nat.testBit_or, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
    · have ha0 : (simdLane av t).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le haL (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [if_neg hj, ha0, Bool.false_or, hsr, Nat.testBit_div_two_pow, show j - 32 + 32 = j by omega]
  rw [horEq]
  have hlt64 : Nat.shiftRight yn 32 * 2 ^ 32 + (simdLane av t ||| yn % 2 ^ 32) < 2 ^ 64 := by
    have hlo2 : (simdLane av t ||| yn % 2 ^ 32) < 2 ^ 32 := by
      apply lt_two_pow_of_testBit_zero; intro j hj
      rw [Nat.testBit_or, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le haL (Nat.pow_le_pow_right (by decide) hj)),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt yn (by decide)) (Nat.pow_le_pow_right (by decide) hj))]; rfl
    omega
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem simdOr64SV_sound {ntid bv xn : Nat} {bas : Basic}
    (hb : Simd32Clean ntid bv) (hxn : xn < 2 ^ 64) :
    let hi := Nat.shiftRight xn 32
    let lo := Nat.lor bv (Nat.mul (mkSimdConsts ntid).ones (Nat.land xn 4294967295))
    hi < 2 ^ 32 ∧ Simd32Clean ntid lo ∧
    ∀ t < ntid,
      (Fn2.ibin .or { basic := bas, width := .w64 }).eval (xn : ℤ) (simdLane bv t : ℤ) =
        some ((hi * 2 ^ 32 + simdLane lo t : Nat) : ℤ) := by
  obtain ⟨hhi, hC, hL⟩ := simdOr64VS_sound (bas := bas) hb hxn
  refine ⟨hhi, hC, fun t ht => ?_⟩
  have h1 := hL t ht
  simp only [Fn2.eval, IBin.eval] at h1 ⊢
  rw [Nat.or_comm]; exact h1

theorem simdLo64Hi_sound {ntid hi lo : Nat} (hlo : Simd32Clean ntid lo) :
    ∀ t < ntid,
      (Fn1.lo .b64).eval ((hi * 2 ^ 32 + simdLane lo t : Nat) : ℤ) = some (simdLane lo t : ℤ) := by
  intro t _
  have hlt := simdLane_lt lo t
  simp only [Fn1.eval, PackTy.part, Width.bits, Option.some.injEq]
  have hmod : ((hi * 2 ^ 32 + simdLane lo t : Nat) : ℤ) % 2 ^ 32 = (simdLane lo t : ℤ) := by
    have : (hi * 2 ^ 32 + simdLane lo t) % 2 ^ 32 = simdLane lo t := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    exact_mod_cast this
  exact hmod

theorem simdMadLo32_eval {bas : Basic} {x y z : ℤ} {xn yn zn : Nat}
    (hx : x % 2 ^ 32 = (xn : ℤ)) (hy : y % 2 ^ 32 = (yn : ℤ)) (hz : z % 2 ^ 32 = (zn : ℤ)) :
    (Fn3.madLo { basic := bas, width := .w32 }).eval x y z =
      some ((((xn * yn) % 2 ^ 32 + zn) % 2 ^ 32 : Nat) : ℤ) := by
  simp only [Fn3.eval, Width.bits, Option.some.injEq]
  rw [Int.add_emod, Int.mul_emod, hx, hy, hz]
  have h1 : (((xn : ℤ) * (yn : ℤ)) % 2 ^ 32 + (zn : ℤ)) % 2 ^ 32 =
      ((((xn * yn) % 2 ^ 32 + zn) % 2 ^ 32 : Nat) : ℤ) := by
    push_cast; simp [Int.add_emod, Int.mul_emod]
  exact h1

/-! ### O(1) SWAR Bit-Parallel Range Check (`lo ≤ simdLane v t ≤ hi` for all `t ∈ tids`) -/

def simdInRangeMask (sc : SimdConsts) (v tidsMask lo hi : Nat) : Bool :=
  Nat.ble lo 4294967295 &&
  Nat.ble hi 4294967295 &&
  Nat.beq (Nat.land v sc.mask32) v &&
  let loVec := Nat.mul sc.ones lo
  let hiVec := Nat.mul sc.ones hi
  let geLo := simdSetpGeU sc v loVec
  let leHi := simdSetpGeU sc hiVec v
  Nat.beq (Nat.land (Nat.land geLo leHi) tidsMask) tidsMask

theorem simdInRangeMask_sound {ntid v tidsMask lo hi : Nat}
    (h : simdInRangeMask (mkSimdConsts ntid) v tidsMask lo hi = true) :
    ∀ t < ntid, simdLane tidsMask t = 1 → lo ≤ simdLane v t ∧ simdLane v t ≤ hi := by
  unfold simdInRangeMask at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hloB, hhiB⟩, hcleanB⟩, hmaskB⟩ := h
  have hloLt : lo < 2 ^ 32 := by have := Nat.le_of_ble_eq_true hloB; omega
  have hhiLt : hi < 2 ^ 32 := by have := Nat.le_of_ble_eq_true hhiB; omega
  have hvClean : Simd32Clean ntid v := by
    have heq : Nat.land v (mkSimdConsts ntid).mask32 = v := Nat.beq_eq.mp hcleanB
    rw [← heq]; exact land_mask32_clean ntid v
  have hloClean : Simd32Clean ntid (Nat.mul (mkSimdConsts ntid).ones lo) :=
    simd_mul_bool_clean (ones_boolClean ntid) hloLt
  have hhiClean : Simd32Clean ntid (Nat.mul (mkSimdConsts ntid).ones hi) :=
    simd_mul_bool_clean (ones_boolClean ntid) hhiLt
  have hmaskEq : Nat.land (Nat.land (simdSetpGeU (mkSimdConsts ntid) v (Nat.mul (mkSimdConsts ntid).ones lo))
      (simdSetpGeU (mkSimdConsts ntid) (Nat.mul (mkSimdConsts ntid).ones hi) v)) tidsMask = tidsMask :=
    Nat.beq_eq.mp hmaskB
  intro t ht hmt
  have hloL : simdLane (Nat.mul (mkSimdConsts ntid).ones lo) t = lo := by
    rw [← land_mask32_lane ht, simd_mul_scalar_lane (ones_boolClean ntid).toClean hloLt ht,
        ones_lane ht, Nat.one_mul, Nat.mod_eq_of_lt hloLt]
  have hhiL : simdLane (Nat.mul (mkSimdConsts ntid).ones hi) t = hi := by
    rw [← land_mask32_lane ht, simd_mul_scalar_lane (ones_boolClean ntid).toClean hhiLt ht,
        ones_lane ht, Nat.one_mul, Nat.mod_eq_of_lt hhiLt]
  have hlane := congrArg (fun x => simdLane x t) hmaskEq
  rw [simd_and_lane, simd_and_lane, hmt,
      simdSetpGeU_lane hvClean hloClean ht,
      simdSetpGeU_lane hhiClean hvClean ht,
      hloL, hhiL] at hlane
  constructor
  · by_contra hlt
    rw [if_neg hlt] at hlane; simp at hlane
  · by_contra hgt
    rw [if_neg hgt] at hlane; simp at hlane

def contigRangeGo (t0 expected count : Nat) : List Nat → Option (Nat × Nat)
  | [] => some (t0, count)
  | t :: ts =>
    if Nat.beq t expected then contigRangeGo t0 (Nat.add expected 1) (Nat.add count 1) ts
    else none

private theorem contigRangeGo_sound :
    ∀ (ts : List Nat) (t0 expected count len : Nat),
      t0 + count = expected →
      contigRangeGo t0 expected count ts = some (t0, len) →
      ∀ t ∈ ts, t0 ≤ t ∧ t < t0 + len
  | [], _, _, _, _, _, _, _, h => by cases h
  | t1 :: ts, t0, expected, count, len, hsum, h, t, ht => by
    unfold contigRangeGo at h
    split_ifs at h with heq
    have ht1 : t1 = expected := Nat.beq_eq.mp heq
    have hge : count + 1 ≤ len := by
      have hlen : ∀ (xs : List Nat) (e c l : Nat), contigRangeGo t0 e c xs = some (t0, l) → c ≤ l := by
        intro xs; induction xs with
        | nil => intro e c l h0; unfold contigRangeGo at h0; injection h0 with h0'; injection h0'; omega
        | cons x xs ih =>
          intro e c l h0; unfold contigRangeGo at h0; split_ifs at h0
          have := ih _ _ _ h0; change c + 1 ≤ l at this; omega
      exact hlen ts _ _ _ h
    rcases List.mem_cons.mp ht with rfl | hmem
    · omega
    · exact contigRangeGo_sound ts t0 (Nat.add expected 1) (Nat.add count 1) len (by change t0 + (count + 1) = expected + 1; omega) h t hmem

def contigRange? : List Nat → Option (Nat × Nat)
  | [] => none
  | t0 :: rest => contigRangeGo t0 (Nat.add t0 1) 1 rest

private theorem contigRange?_sound {tids : List Nat} {t0 len : Nat}
    (h : contigRange? tids = some (t0, len)) :
    ∀ t ∈ tids, t0 ≤ t ∧ t < t0 + len := by
  cases tids with
  | nil => cases h
  | cons a rest =>
    unfold contigRange? at h
    have haEq : a = t0 := by
      have hfst : ∀ (xs : List Nat) (a0 e c b l : Nat), contigRangeGo a0 e c xs = some (b, l) → a0 = b := by
        intro xs; induction xs with
        | nil => intro a0 e c b l h0; unfold contigRangeGo at h0; injection h0 with h0'; injection h0'
        | cons x xs ih => intro a0 e c b l h0; unfold contigRangeGo at h0; split_ifs at h0; exact ih _ _ _ _ _ h0
      exact hfst rest a _ _ t0 len h
    subst haEq
    have hpos : 1 ≤ len := by
      have hlen : ∀ (xs : List Nat) (e c l : Nat), contigRangeGo a e c xs = some (a, l) → c ≤ l := by
        intro xs; induction xs with
        | nil => intro e c l h0; unfold contigRangeGo at h0; injection h0 with h0'; injection h0'; omega
        | cons x xs ih =>
          intro e c l h0; unfold contigRangeGo at h0; split_ifs at h0
          have := ih _ _ _ h0; change c + 1 ≤ l at this; omega
      exact hlen rest _ _ _ h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hmem
    · omega
    · exact contigRangeGo_sound rest a (Nat.add a 1) 1 len (by change a + 1 = a + 1; rfl) h t hmem

def simdRangeMask (sc : SimdConsts) (t0 len : Nat) : Nat :=
  Nat.shiftLeft (Nat.shiftRight sc.ones (Nat.mul 64 (Nat.sub sc.ntid len))) (Nat.mul 64 t0)

private theorem simdRangeMask_lane {ntid t0 len t : Nat}
    (hbound : t0 + len ≤ ntid) (hlo : t0 ≤ t) (hhi : t < t0 + len) :
    simdLane (simdRangeMask (mkSimdConsts ntid) t0 len) t = 1 := by
  unfold simdRangeMask
  apply Nat.eq_of_testBit_eq; intro j
  rw [simdLane_testBit]
  change (decide (j < 32) &&
    (((mkSimdConsts ntid).ones >>> (64 * (ntid - len))) <<< (64 * t0)).testBit (64 * t + j)) = (1 : Nat).testBit j
  cases j with
  | zero =>
    simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_zero]
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega : 64 * t0 ≤ 64 * t), Bool.true_and,
        Nat.testBit_shiftRight]
    have hidx : 64 * (ntid - len) + (64 * t - 64 * t0) = 64 * (ntid - len + (t - t0)) + 0 := by omega
    rw [hidx, ones_testBit ntid (ntid - len + (t - t0)) 0 (by decide)]
    rw [decide_eq_true (by omega : ntid - len + (t - t0) < ntid)]; rfl
  | succ j' =>
    by_cases hj : j' + 1 < 32
    · rw [decide_eq_true hj, Bool.true_and,
          Nat.testBit_shiftLeft, decide_eq_true (by omega : 64 * t0 ≤ 64 * t + (j' + 1)), Bool.true_and,
          Nat.testBit_shiftRight]
      have hidx : 64 * (ntid - len) + (64 * t + (j' + 1) - 64 * t0) = 64 * (ntid - len + (t - t0)) + (j' + 1) := by omega
      rw [hidx, ones_testBit ntid (ntid - len + (t - t0)) (j' + 1) (by omega)]
      simp [testBit_1]
    · simp [hj, testBit_1]

def simdInRangeTids (sc : SimdConsts) (v : Nat) (tids : List Nat) (lo hi : Nat) : Bool :=
  match tids with
  | [] => true
  | [t0] =>
    let lane := simdLaneFast v t0
    Nat.ble lo lane && Nat.ble lane hi
  | _ =>
    match contigRange? tids with
    | some (t0, len) =>
      if Nat.ble (Nat.add t0 len) sc.ntid then
        simdInRangeMask sc v (simdRangeMask sc t0 len) lo hi
      else false
    | none =>
      tids.all (fun t => Nat.blt t sc.ntid) &&
      tids.all (fun t => let lane := simdLaneFast v t; Nat.ble lo lane && Nat.ble lane hi)

theorem simdInRangeTids_sound {ntid v lo hi : Nat} {tids : List Nat}
    (h : simdInRangeTids (mkSimdConsts ntid) v tids lo hi = true) :
    ∀ t ∈ tids, lo ≤ simdLane v t ∧ simdLane v t ≤ hi := by
  unfold simdInRangeTids at h
  cases tids with
  | nil => intro _ ht; cases ht
  | cons t0 rest =>
    cases rest with
    | nil =>
      simp only [Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hm
      · rw [simdLaneFast_eq] at h
        exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
      · cases hm
    | cons t1 rest2 =>
      dsimp only at h
      cases hcr : contigRange? (t0 :: t1 :: rest2) with
      | some p =>
        rcases p with ⟨s0, len⟩
        rw [hcr] at h; dsimp only at h
        by_cases hbd : Nat.ble (Nat.add s0 len) (mkSimdConsts ntid).ntid = true
        · rw [if_pos hbd] at h
          have hbound : s0 + len ≤ ntid := Nat.le_of_ble_eq_true hbd
          intro t ht
          have ⟨hloT, hhiT⟩ := contigRange?_sound hcr t ht
          exact simdInRangeMask_sound h t (by omega) (simdRangeMask_lane hbound hloT hhiT)
        · rw [if_neg hbd] at h; cases h
      | none =>
        rw [hcr] at h; dsimp only at h
        obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp h
        intro t ht
        have htChk := List.all_eq_true.mp hall t ht
        simp only [Bool.and_eq_true, simdLaneFast_eq] at htChk
        exact ⟨Nat.le_of_ble_eq_true htChk.1, Nat.le_of_ble_eq_true htChk.2⟩

/-! ### O(N) Zero-Allocation GMP Bitmask Disjointness for SIMD Address Profiles -/

private theorem testBit_one_shiftLeft (s k : Nat) :
    (1 <<< s).testBit k = decide (k = s) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k = s
  · subst h; simp
  · by_cases hge : s ≤ k
    · have hne : k - s ≠ 0 := by omega
      have htb : (1 : Nat).testBit (k - s) = false := by
        cases hdiff : k - s with
        | zero => exact absurd hdiff hne
        | succ m => simp [Nat.testBit_succ]
      simp [h, hge, htb]
    · simp [h, hge]

private theorem testBit_eq_false_of_land_one_shiftLeft_eq_zero {acc s : Nat}
    (h : Nat.land acc (Nat.shiftLeft 1 s) = 0) : acc.testBit s = false := by
  have h1 : (acc &&& (1 <<< s)).testBit s = false := by
    have : acc &&& (1 <<< s) = 0 := h
    rw [this]; simp
  rw [Nat.testBit_and, testBit_one_shiftLeft] at h1
  simpa using h1

private theorem testBit_lor_one_shiftLeft (acc s k : Nat) :
    (Nat.lor acc (Nat.shiftLeft 1 s)).testBit k = (acc.testBit k || decide (k = s)) := by
  change (acc ||| (1 <<< s)).testBit k = (acc.testBit k || decide (k = s))
  rw [Nat.testBit_or, testBit_one_shiftLeft]

/-- Linear O(N) zero-allocation GMP bitmask scan over sorted `tids` of a single SIMD vector `v0`.
    Verifies every active lane `z = simdLane v0 t` satisfies `base ≤ z`, `z + bytes ≤ 4294967296`,
    `(z - base) % bytes = 0`, `(z - base) / bytes ≤ maxSlot`, and (when `checkDisj = true`)
    no slot collides with `acc` or an earlier lane. -/
def simdLaneMaskGo (base bytes maxSlot : Nat) (checkDisj : Bool) (v0 v cur acc : Nat) :
    List Nat → Option Nat
  | [] => some acc
  | t :: ts =>
    if Nat.ble cur t then
      let v' := Nat.shiftRight v (Nat.mul 64 (Nat.sub t cur))
      let z := Nat.land v' 4294967295
      if Nat.ble base z && Nat.ble (Nat.add z bytes) 4294967296 then
        let d := Nat.sub z base
        if Nat.beq (Nat.mod d bytes) 0 then
          let s := Nat.div d bytes
          if Nat.ble s maxSlot then
            let bit := Nat.shiftLeft 1 s
            if checkDisj && !Nat.beq (Nat.land acc bit) 0 then none
            else
              let acc' := Nat.lor acc bit
              simdLaneMaskGo base bytes maxSlot checkDisj v0 v' t acc' ts
          else none
        else none
      else none
    else none

private theorem simdLaneMaskGo_sound {base bytes maxSlot : Nat} {checkDisj : Bool} (v0 : Nat) :
    ∀ (tids : List Nat) (cur acc accOut : Nat),
      simdLaneMaskGo base bytes maxSlot checkDisj v0 (v0 >>> (64 * cur)) cur acc tids = some accOut →
      (∀ k, acc.testBit k = true → accOut.testBit k = true) ∧
      (∀ t ∈ tids,
        let z := simdLane v0 t
        base ≤ z ∧ z + bytes ≤ 4294967296 ∧ (z - base) % bytes = 0 ∧
        accOut.testBit ((z - base) / bytes) = true) ∧
      (checkDisj = true →
        (∀ t ∈ tids, acc.testBit ((simdLane v0 t - base) / bytes) = false) ∧
        (∀ (i j : Nat) t₁ t₂, i < j → tids[i]? = some t₁ → tids[j]? = some t₂ →
          (simdLane v0 t₁ - base) / bytes ≠ (simdLane v0 t₂ - base) / bytes))
  | [], cur, acc, accOut, h => by
    unfold simdLaneMaskGo at h; injection h with heq; subst heq
    refine ⟨fun _ hk => hk, (fun _ hm => by cases hm), (fun _ => ⟨(fun _ hm => by cases hm), (fun _ _ _ _ _ hi => by cases hi)⟩)⟩
  | t0 :: ts, cur, acc, accOut, h => by
    unfold simdLaneMaskGo at h
    by_cases hct : Nat.ble cur t0 = true
    · rw [if_pos hct] at h
      have hct' : cur ≤ t0 := Nat.le_of_ble_eq_true hct
      dsimp only at h
      have hsh : Nat.shiftRight (v0 >>> (64 * cur)) (Nat.mul 64 (Nat.sub t0 cur)) = v0 >>> (64 * t0) := by
        change (v0 >>> (64 * cur)) >>> (64 * (t0 - cur)) = v0 >>> (64 * t0)
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 1; congr 1; omega
      have hlane : Nat.land (Nat.shiftRight (v0 >>> (64 * cur)) (Nat.mul 64 (Nat.sub t0 cur))) 4294967295 = simdLane v0 t0 :=
        simdShift_add v0 cur t0 hct'
      rw [hsh] at h
      have hlane' : Nat.land (v0 >>> (64 * t0)) 4294967295 = simdLane v0 t0 := by
        rw [← hsh]; exact hlane
      rw [hlane'] at h
      set z0 := simdLane v0 t0
      by_cases hrng : (Nat.ble base z0 && Nat.ble (Nat.add z0 bytes) 4294967296) = true
      · rw [if_pos hrng] at h
        have ⟨hbase0, htop0⟩ := Bool.and_eq_true_iff.mp hrng
        have hbase0' : base ≤ z0 := Nat.le_of_ble_eq_true hbase0
        have htop0' : z0 + bytes ≤ 4294967296 := Nat.le_of_ble_eq_true htop0
        by_cases hmod : Nat.beq (Nat.mod (Nat.sub z0 base) bytes) 0 = true
        · rw [if_pos hmod] at h
          have hmod' : (z0 - base) % bytes = 0 := Nat.eq_of_beq_eq_true hmod
          set s0 := Nat.div (Nat.sub z0 base) bytes
          have hs0eq : s0 = (z0 - base) / bytes := rfl
          by_cases hms : Nat.ble s0 maxSlot = true
          · rw [if_pos hms] at h
            by_cases hcol : (checkDisj && !Nat.beq (Nat.land acc (Nat.shiftLeft 1 s0)) 0) = true
            · rw [if_pos hcol] at h; cases h
            · rw [if_neg hcol] at h
              set acc1 := Nat.lor acc (Nat.shiftLeft 1 s0)
              have ih := simdLaneMaskGo_sound v0 ts t0 acc1 accOut h
              have hmono : ∀ k, acc.testBit k = true → accOut.testBit k = true := fun k hk =>
                ih.1 k (by rw [testBit_lor_one_shiftLeft, hk]; rfl)
              have hs0bit : accOut.testBit s0 = true :=
                ih.1 s0 (by rw [testBit_lor_one_shiftLeft]; simp)
              refine ⟨hmono, fun t ht => ?_, fun hcd => ?_⟩
              · rcases List.mem_cons.mp ht with rfl | ht'
                · exact ⟨hbase0', htop0', hmod', hs0bit⟩
                · exact ih.2.1 t ht'
              · have hland0 : Nat.land acc (Nat.shiftLeft 1 s0) = 0 := by
                  have hnb : Nat.beq (Nat.land acc (Nat.shiftLeft 1 s0)) 0 = true := by
                    cases hq : Nat.beq (Nat.land acc (Nat.shiftLeft 1 s0)) 0 with
                    | true => rfl
                    | false => exfalso; apply hcol; rw [hcd, hq]; rfl
                  exact Nat.eq_of_beq_eq_true hnb
                have hacc0 : acc.testBit s0 = false := testBit_eq_false_of_land_one_shiftLeft_eq_zero hland0
                have ⟨hihAcc, hihPair⟩ := ih.2.2 hcd
                refine ⟨fun t ht => ?_, fun i j t₁ t₂ hij hi hj => ?_⟩
                · rcases List.mem_cons.mp ht with rfl | ht'
                  · exact hacc0
                  · have h1 := hihAcc t ht'
                    rw [testBit_lor_one_shiftLeft] at h1
                    exact (Bool.or_eq_false_iff.mp h1).1
                · cases i with
                  | zero =>
                    cases j with
                    | zero => omega
                    | succ j' =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
                      simp only [List.getElem?_cons_succ] at hj
                      have ht2mem : t₂ ∈ ts := by
                        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hj; rw [← heq]; exact List.getElem_mem hlt
                      have h1 := hihAcc t₂ ht2mem
                      rw [testBit_lor_one_shiftLeft] at h1
                      have hne : decide ((simdLane v0 t₂ - base) / bytes = s0) = false :=
                        (Bool.or_eq_false_iff.mp h1).2
                      intro heq; have hEqS : (simdLane v0 t₂ - base) / bytes = s0 := heq.symm
                      rw [hEqS] at hne; simp at hne
                  | succ i' =>
                    cases j with
                    | zero => omega
                    | succ j' =>
                      simp only [List.getElem?_cons_succ] at hi hj
                      exact hihPair i' j' t₁ t₂ (by omega) hi hj
          · rw [if_neg hms] at h; cases h
        · rw [if_neg hmod] at h; cases h
      · rw [if_neg hrng] at h; cases h
    · rw [if_neg hct] at h; cases h

/-- Linear O(N) zero-allocation GMP bitmask scan over all parts `vs` and sorted `tids`. -/
def simdPartsMaskGo (base bytes maxSlot : Nat) (checkDisj : Bool) (tids : List Nat) (acc : Nat) :
    List Nat → Option Nat
  | [] => some acc
  | v :: vs =>
    match simdLaneMaskGo base bytes maxSlot checkDisj v v 0 acc tids with
    | none => none
    | some acc' => simdPartsMaskGo base bytes maxSlot checkDisj tids acc' vs

theorem simdPartsMaskGo_sound {base bytes maxSlot : Nat} {checkDisj : Bool} {tids : List Nat} :
    ∀ (vs : List Nat) (acc accOut : Nat),
      simdPartsMaskGo base bytes maxSlot checkDisj tids acc vs = some accOut →
      (∀ k, acc.testBit k = true → accOut.testBit k = true) ∧
      (∀ (p : Nat) v, vs[p]? = some v → ∀ t ∈ tids,
        let z := simdLane v t
        base ≤ z ∧ z + bytes ≤ 4294967296 ∧ (z - base) % bytes = 0 ∧
        accOut.testBit ((z - base) / bytes) = true) ∧
      (checkDisj = true →
        (∀ (p : Nat) v, vs[p]? = some v → ∀ t ∈ tids, acc.testBit ((simdLane v t - base) / bytes) = false) ∧
        (∀ (p₁ : Nat) v₁ (p₂ : Nat) v₂ t₁ t₂,
          vs[p₁]? = some v₁ → vs[p₂]? = some v₂ → t₁ ∈ tids → t₂ ∈ tids →
          (t₁ ≠ t₂ ∨ p₁ ≠ p₂) →
          (simdLane v₁ t₁ - base) / bytes ≠ (simdLane v₂ t₂ - base) / bytes))
  | [], acc, accOut, h => by
    unfold simdPartsMaskGo at h; injection h with heq; subst heq
    refine ⟨fun _ hk => hk, (fun _ _ hv => by cases hv), (fun _ => ⟨(fun _ _ hv => by cases hv), (fun _ _ _ _ _ _ hv => by cases hv)⟩)⟩
  | v0 :: vs, acc, accOut, h => by
    unfold simdPartsMaskGo at h
    cases h0 : simdLaneMaskGo base bytes maxSlot checkDisj v0 v0 0 acc tids with
    | none => rw [h0] at h; cases h
    | some acc1 =>
      rw [h0] at h
      have h0' : simdLaneMaskGo base bytes maxSlot checkDisj v0 (v0 >>> (64 * 0)) 0 acc tids = some acc1 := by
        simpa using h0
      have s0 := simdLaneMaskGo_sound v0 tids 0 acc acc1 h0'
      have ih := simdPartsMaskGo_sound vs acc1 accOut h
      refine ⟨fun k hk => ih.1 k (s0.1 k hk), fun p v hv t ht => ?_, fun hcd => ?_⟩
      · cases p with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
          have ⟨h1, h2, h3, h4⟩ := s0.2.1 t ht
          exact ⟨h1, h2, h3, ih.1 _ h4⟩
        | succ p' =>
          simp only [List.getElem?_cons_succ] at hv
          exact ih.2.1 p' v hv t ht
      · have ⟨s0Acc, s0Pair⟩ := s0.2.2 hcd
        have ⟨ihAcc, ihPair⟩ := ih.2.2 hcd
        refine ⟨fun p v hv t ht => ?_, fun p₁ v₁ p₂ v₂ t₁ t₂ hv₁ hv₂ ht₁ ht₂ hne => ?_⟩
        · cases p with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
            exact s0Acc t ht
          | succ p' =>
            simp only [List.getElem?_cons_succ] at hv
            have h1 := ihAcc p' v hv t ht
            cases hbit : acc.testBit ((simdLane v t - base) / bytes) with
            | false => rfl
            | true =>
              have h2 := s0.1 _ hbit
              rw [h1] at h2; cases h2
        · cases p₁ with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hv₁; subst hv₁
            cases p₂ with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hv₂; subst hv₂
              have htne : t₁ ≠ t₂ := by rcases hne with h1 | h2; exact h1; exact absurd rfl h2
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht₁
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht₂
              have hij : i ≠ j := fun heq => htne (by subst heq; rfl)
              by_cases hlt : i < j
              · exact s0Pair i j tids[i] tids[j] hlt (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
              · exact Ne.symm (s0Pair j i tids[j] tids[i] (by omega) (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hi))
            | succ p₂' =>
              simp only [List.getElem?_cons_succ] at hv₂
              have h1 := (s0.2.1 t₁ ht₁).2.2.2
              have h2 := ihAcc p₂' v₂ hv₂ t₂ ht₂
              intro heq; rw [heq] at h1; rw [h2] at h1; cases h1
          | succ p₁' =>
            simp only [List.getElem?_cons_succ] at hv₁
            cases p₂ with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hv₂; subst hv₂
              have h1 := (s0.2.1 t₂ ht₂).2.2.2
              have h2 := ihAcc p₁' v₁ hv₁ t₁ ht₁
              intro heq; rw [← heq] at h1; rw [h2] at h1; cases h1
            | succ p₂' =>
              simp only [List.getElem?_cons_succ] at hv₂
              have hne' : t₁ ≠ t₂ ∨ p₁' ≠ p₂' := by
                rcases hne with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (fun heq => h2 (by subst heq; rfl))
              exact ihPair p₁' v₁ p₂' v₂ t₁ t₂ hv₁ hv₂ ht₁ ht₂ hne'

end PtxSem.Symbolic.Reconstruct.DlfDrf.SimdVec
