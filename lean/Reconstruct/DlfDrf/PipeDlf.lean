import Reconstruct.DlfDrf.ProofTrack

/-!
# General Parametric Hopper/Blackwell Pipeline DLF Verifier (`Reconstruct.DlfDrf.PipeDlf`)

Public, `ProofCore`-only general proof-tracking engine for multi-group pipelined CTA
synchronization (`mbar` + `tmaLoadAt` + `barSyncAt` + `barArrive` + `wgIssue`/`wgWait`).

A concrete kernel `DlfSummary` is mapped onto an affine parametric schedule `AffSpec`
(for each residue class `N = M * q + r` with `q ≥ 1`, and concrete `N < M` represented
as loop-free `AffSpec`s). A single general decidable checker `AffSpec.checkAll` verifies
all six `SyncModel` conditions (`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`,
`NoCircularWait`, `WellNumbered`) for all `q ≥ 1` simultaneously, establishing
`SyncModel.DeadlockFree`, `SyncModel.Terminates`, and operational `SCTADeadlockFree`.

Zero `Check`, zero `HB`, zero SMT, zero `sorryAx`, zero `native_decide`.
-/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert

section PipeDlfCore

/-! ## 1. Affine Expressions `aQ * q + aJ * j + aC` -/

/-- Affine integer expression `aQ * q + aJ * j + aC` over symbolic `q ≥ 1` and loop index `j ≥ 0`. -/
structure Aff where
  aQ : ℤ := 0
  aJ : ℤ := 0
  aC : ℤ := 0
  deriving DecidableEq, Inhabited, Repr

namespace Aff

@[inline] def eval (e : Aff) (q j : Nat) : ℤ :=
  e.aQ * (q : ℤ) + e.aJ * (j : ℤ) + e.aC

@[inline] def const (c : ℤ) : Aff := ⟨0, 0, c⟩

@[inline] def add (a b : Aff) : Aff := ⟨a.aQ + b.aQ, a.aJ + b.aJ, a.aC + b.aC⟩

@[inline] def sub (a b : Aff) : Aff := ⟨a.aQ - b.aQ, a.aJ - b.aJ, a.aC - b.aC⟩

@[inline] def mulC (k : ℤ) (a : Aff) : Aff := ⟨k * a.aQ, k * a.aJ, k * a.aC⟩

@[inline] def atJ0 (e : Aff) : Aff := ⟨e.aQ, 0, e.aC⟩

@[inline] def shiftJ (e : Aff) (dj : ℤ) : Aff := ⟨e.aQ, e.aJ, e.aC + e.aJ * dj⟩

theorem eval_add (a b : Aff) (q j : Nat) : (a.add b).eval q j = a.eval q j + b.eval q j := by
  simp [eval, add]; ring

theorem eval_sub (a b : Aff) (q j : Nat) : (a.sub b).eval q j = a.eval q j - b.eval q j := by
  simp [eval, sub]; ring

theorem eval_mulC (k : ℤ) (a : Aff) (q j : Nat) : (a.mulC k).eval q j = k * a.eval q j := by
  simp [eval, mulC]; ring

theorem eval_atJ0 (e : Aff) (q j : Nat) : e.atJ0.eval q j = e.eval q 0 := by
  simp [eval, atJ0]

theorem eval_shiftJ (e : Aff) (dj : ℤ) (q j : Nat) :
    (e.shiftJ dj).eval q j = e.aQ * (q : ℤ) + e.aJ * ((j : ℤ) + dj) + e.aC := by
  simp [eval, shiftJ]; ring

/-- Fast `ℤ ≤ ℤ` directly dispatching to C++ kernel primitive `Nat.ble` without building `Int.NonNeg`. -/
@[inline] def zBle : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc a, .negSucc b => Nat.ble b a

theorem zBle_eq_true (x y : ℤ) : zBle x y = true ↔ x ≤ y := by
  cases x <;> cases y <;> simp [zBle] <;> omega

/-- Decidable check that `a.eval q 0 ≤ b.eval q 0` for all `q ≥ 1`. -/
def leQ (a b : Aff) : Bool :=
  a.aJ == 0 && b.aJ == 0 && zBle a.aQ b.aQ && zBle (a.aQ + a.aC) (b.aQ + b.aC)

theorem leQ_sound {a b : Aff} (h : leQ a b = true) {q : Nat} (hq : 1 ≤ q) :
    a.eval q 0 ≤ b.eval q 0 := by
  unfold leQ at h
  simp only [Bool.and_eq_true, beq_iff_eq, zBle_eq_true] at h
  obtain ⟨⟨⟨haJ, hbJ⟩, hqLe⟩, h1Le⟩ := h
  simp only [eval, haJ, hbJ, Nat.cast_zero, mul_zero, add_zero]
  have hq' : (1 : ℤ) ≤ (q : ℤ) := by omega
  nlinarith

/-- Decidable check that `a.eval q 0 < b.eval q 0` for all `q ≥ 1`. -/
def ltQ (a b : Aff) : Bool :=
  leQ (a.add (const 1)) b

theorem ltQ_sound {a b : Aff} (h : ltQ a b = true) {q : Nat} (hq : 1 ≤ q) :
    a.eval q 0 < b.eval q 0 := by
  have hle := leQ_sound h hq
  rw [eval_add] at hle
  have hc : (const 1).eval q 0 = 1 := by simp [eval, const]
  rw [hc] at hle; linarith

/-- Decidable check that `0 ≤ a.eval q j` for all `q ≥ 1` and `0 ≤ j < tQ * q + tC`. -/
def nonnegOn (a : Aff) (tQ : Nat) (tC : ℤ) : Bool :=
  let at0 : Aff := ⟨a.aQ, 0, a.aC⟩
  let atLast : Aff := ⟨a.aQ + a.aJ * (tQ : ℤ), 0, a.aC + a.aJ * (tC - 1)⟩
  leQ (const 0) at0 && leQ (const 0) atLast

theorem nonnegOn_sound {a : Aff} {tQ : Nat} {tC : ℤ} (h : nonnegOn a tQ tC = true)
    {q j : Nat} (hq : 1 ≤ q) (hj : (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC) :
    0 ≤ a.eval q j := by
  unfold nonnegOn at h
  simp only [Bool.and_eq_true] at h
  have h0 := leQ_sound h.1 hq
  have hL := leQ_sound h.2 hq
  simp only [eval, const, zero_mul, add_zero] at h0 hL
  unfold eval
  by_cases haJ : 0 ≤ a.aJ
  · nlinarith
  · have : (j : ℤ) ≤ (tQ : ℤ) * (q : ℤ) + tC - 1 := by omega
    nlinarith

/-- Decidable check that `a.eval q j ≤ b.eval q j` for all `q ≥ 1` and `0 ≤ j < tQ * q + tC`. -/
def leOn (a b : Aff) (tQ : Nat) (tC : ℤ) : Bool :=
  nonnegOn (b.sub a) tQ tC

theorem leOn_sound {a b : Aff} {tQ : Nat} {tC : ℤ} (h : leOn a b tQ tC = true)
    {q j : Nat} (hq : 1 ≤ q) (hj : (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC) :
    a.eval q j ≤ b.eval q j := by
  have hn := nonnegOn_sound h hq hj
  rw [eval_sub] at hn; linarith

/-- Decidable check that `a.eval q j < b.eval q j` for all `q ≥ 1` and `0 ≤ j < tQ * q + tC`. -/
def ltOn (a b : Aff) (tQ : Nat) (tC : ℤ) : Bool :=
  leOn (a.add (const 1)) b tQ tC

theorem ltOn_sound {a b : Aff} {tQ : Nat} {tC : ℤ} (h : ltOn a b tQ tC = true)
    {q j : Nat} (hq : 1 ≤ q) (hj : (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC) :
    a.eval q j < b.eval q j := by
  have hle := leOn_sound h hq hj
  rw [eval_add] at hle
  have hc : (const 1).eval q j = 1 := by simp [eval, const]
  rw [hc] at hle; linarith

/-- Fast structural GCD shortcut avoiding `Nat.gcd` well-founded recursion (`Acc.rec`) in Lean
kernel `whnf` for the common equal / zero / divisibility cases. -/
def fastGcd (a b : Nat) : Nat :=
  if a == b then a
  else if a == 0 then b
  else if b == 0 then a
  else if b % a == 0 then a
  else if a % b == 0 then b
  else Nat.gcd a b

theorem fastGcd_eq_gcd (a b : Nat) : fastGcd a b = Nat.gcd a b := by
  unfold fastGcd
  split_ifs with h1 h2 h3 h4 h5
  · have : a = b := beq_iff_eq.mp h1; subst this; exact (Nat.gcd_self a).symm
  · have : a = 0 := beq_iff_eq.mp h2; subst this; exact (Nat.gcd_zero_left b).symm
  · have : b = 0 := beq_iff_eq.mp h3; subst this; exact (Nat.gcd_zero_right a).symm
  · exact (Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))).symm
  · exact (Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))).symm
  · rfl

/-- Elementary modular obstruction: if `g = gcd(|aJ₁|, |aJ₂|) > 1` divides `aQ₁ - aQ₂`,
but does not divide `aC₁ - aC₂`, then `num₁(q, j₁) = num₂(q, j₂)` has no integer solution. -/
def phaseModDisjoint (num₁ num₂ : Aff) : Bool :=
  if num₁.aC == num₂.aC then false
  else
    let gNat := fastGcd num₁.aJ.natAbs num₂.aJ.natAbs
    if gNat ≤ 1 then false
    else
      let g : ℤ := (gNat : ℤ)
      (num₁.aQ - num₂.aQ) % g == 0 && (num₁.aC - num₂.aC) % g != 0

theorem phaseModDisjoint_sound {num₁ num₂ : Aff} (h : phaseModDisjoint num₁ num₂ = true)
    (q j₁ j₂ : Nat) : num₁.eval q j₁ ≠ num₂.eval q j₂ := by
  unfold phaseModDisjoint at h
  by_cases h1 : num₁.aC == num₂.aC
  · simp [h1] at h
  · rw [if_neg h1] at h
    dsimp only at h
    by_cases h2 : fastGcd num₁.aJ.natAbs num₂.aJ.natAbs ≤ 1
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      obtain ⟨hqDiv, hcNDiv⟩ := h
      rw [fastGcd_eq_gcd] at hqDiv hcNDiv
      intro heq
      set g : ℤ := (Nat.gcd num₁.aJ.natAbs num₂.aJ.natAbs : ℤ)
      have hd1 : g ∣ num₁.aJ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hd2 : g ∣ num₂.aJ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hdQ : g ∣ (num₁.aQ - num₂.aQ) := Int.dvd_of_emod_eq_zero hqDiv
      have hdC : g ∣ (num₁.aC - num₂.aC) := by
        obtain ⟨k1, hk1⟩ := hd1; obtain ⟨k2, hk2⟩ := hd2; obtain ⟨kQ, hkQ⟩ := hdQ
        refine ⟨k2 * ↑j₂ - k1 * ↑j₁ - kQ * ↑q, ?_⟩
        unfold eval at heq
        have : num₁.aC - num₂.aC = num₂.aJ * ↑j₂ - num₁.aJ * ↑j₁ - (num₁.aQ - num₂.aQ) * ↑q := by linarith
        rw [this, hk1, hk2, hkQ]; ring
      exact hcNDiv (Int.emod_eq_zero_of_dvd hdC)

/-- Decidable check that `r₁.eval q j₁ < r₂.eval q j₂` whenever `num₁.eval q j₁ = num₂.eval q j₂`,
for all `q ≥ 1`, `0 ≤ j₁ < tQ₁ * q + tC₁`, `0 ≤ j₂ < tQ₂ * q + tC₂`. -/
def checkPhaseRankLt (num₁ r₁ : Aff) (tQ₁ : Nat) (tC₁ : ℤ)
    (num₂ r₂ : Aff) (tQ₂ : Nat) (tC₂ : ℤ) : Bool :=
  if phaseModDisjoint num₁ num₂ then true
  else if num₁.aJ == 0 && num₂.aJ == 0 then
    ltQ num₁ num₂ || ltQ num₂ num₁ ||
      (decide (r₁.aJ == 0 && r₂.aJ == 0) && ltQ r₁ r₂)
  else if num₁.aJ > 0 && num₂.aJ == 0 then
    let d := num₁.aJ
    let diffQ := num₂.aQ - num₁.aQ
    let diffC := num₂.aC - num₁.aC
    let rhs : Aff := ⟨diffQ, 0, diffC⟩
    let upper : Aff := ⟨d * (tQ₁ : ℤ), 0, d * tC₁⟩
    ltQ rhs (const 0) || leQ upper rhs ||
      (r₂.aJ == 0 &&
       let r1Scaled : Aff := ⟨d * r₁.aQ + r₁.aJ * diffQ, 0, d * r₁.aC + r₁.aJ * diffC⟩
       let r2Scaled : Aff := ⟨d * r₂.aQ, 0, d * r₂.aC⟩
       ltQ r1Scaled r2Scaled)
  else if num₁.aJ == 0 && num₂.aJ > 0 then
    let d := num₂.aJ
    let diffQ := num₁.aQ - num₂.aQ
    let diffC := num₁.aC - num₂.aC
    let rhs : Aff := ⟨diffQ, 0, diffC⟩
    let upper : Aff := ⟨d * (tQ₂ : ℤ), 0, d * tC₂⟩
    ltQ rhs (const 0) || leQ upper rhs ||
      (r₁.aJ == 0 &&
       let r1Scaled : Aff := ⟨d * r₁.aQ, 0, d * r₁.aC⟩
       let r2Scaled : Aff := ⟨d * r₂.aQ + r₂.aJ * diffQ, 0, d * r₂.aC + r₂.aJ * diffC⟩
       ltQ r1Scaled r2Scaled)
  else if num₁.aJ > 0 && num₂.aJ > 0 then
    let d₂ := num₂.aJ
    let diffQ := num₁.aQ - num₂.aQ
    let diffC := num₁.aC - num₂.aC
    let r1Scaled : Aff := ⟨d₂ * r₁.aQ, d₂ * r₁.aJ, d₂ * r₁.aC⟩
    let r2Scaled : Aff := ⟨d₂ * r₂.aQ + r₂.aJ * diffQ, r₂.aJ * num₁.aJ, d₂ * r₂.aC + r₂.aJ * diffC⟩
    let j2Scaled : Aff := ⟨diffQ, num₁.aJ, diffC⟩
    let j2Upper : Aff := ⟨d₂ * (tQ₂ : ℤ), 0, d₂ * tC₂⟩
    ltOn j2Scaled (const 0) tQ₁ tC₁ || leOn j2Upper j2Scaled tQ₁ tC₁ ||
      ltOn r1Scaled r2Scaled tQ₁ tC₁
  else false

theorem checkPhaseRankLt_sound {num₁ r₁ : Aff} {tQ₁ : Nat} {tC₁ : ℤ}
    {num₂ r₂ : Aff} {tQ₂ : Nat} {tC₂ : ℤ}
    (h : checkPhaseRankLt num₁ r₁ tQ₁ tC₁ num₂ r₂ tQ₂ tC₂ = true)
    {q j₁ j₂ : Nat} (hq : 1 ≤ q)
    (hj₁ : (j₁ : ℤ) < (tQ₁ : ℤ) * (q : ℤ) + tC₁)
    (hj₂ : (j₂ : ℤ) < (tQ₂ : ℤ) * (q : ℤ) + tC₂)
    (hnum : num₁.eval q j₁ = num₂.eval q j₂) :
    r₁.eval q j₁ < r₂.eval q j₂ := by
  unfold checkPhaseRankLt at h
  split_ifs at h with hmod h00 h10 h01 h11
  · exact absurd hnum (phaseModDisjoint_sound hmod q j₁ j₂)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h00
    obtain ⟨h1, h2⟩ := h00
    have hnum0 : num₁.eval q 0 = num₂.eval q 0 := by
      simpa [eval, h1, h2] using hnum
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (hlt | hgt) | ⟨⟨hr1, hr2⟩, hrlt⟩
    · exact absurd hnum0 (ne_of_lt (ltQ_sound hlt hq))
    · exact absurd hnum0.symm (ne_of_lt (ltQ_sound hgt hq))
    · have := ltQ_sound hrlt hq
      simpa [eval, hr1, hr2] using this
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h10
    obtain ⟨hdPos, h2⟩ := h10
    have hdj : num₁.aJ * (j₁ : ℤ) = (num₂.aQ - num₁.aQ) * (q : ℤ) + (num₂.aC - num₁.aC) := by
      simp only [eval, h2, zero_mul, add_zero] at hnum; linarith
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (hlo | hhi) | ⟨hr2, hrlt⟩
    · have := ltQ_sound hlo hq; simp only [eval, const, zero_mul, add_zero] at this; nlinarith
    · have := leQ_sound hhi hq; simp only [eval, zero_mul, add_zero] at this; nlinarith
    · have hlt := ltQ_sound hrlt hq
      simp only [eval, zero_mul, add_zero] at hlt
      have h1 : num₁.aJ * r₁.eval q j₁ =
          (num₁.aJ * r₁.aQ + r₁.aJ * (num₂.aQ - num₁.aQ)) * (q : ℤ) +
          (num₁.aJ * r₁.aC + r₁.aJ * (num₂.aC - num₁.aC)) := by
        unfold eval
        calc num₁.aJ * (r₁.aQ * ↑q + r₁.aJ * ↑j₁ + r₁.aC)
            = num₁.aJ * r₁.aQ * ↑q + r₁.aJ * (num₁.aJ * ↑j₁) + num₁.aJ * r₁.aC := by ring
          _ = num₁.aJ * r₁.aQ * ↑q + r₁.aJ * ((num₂.aQ - num₁.aQ) * ↑q + (num₂.aC - num₁.aC)) + num₁.aJ * r₁.aC := by rw [hdj]
          _ = _ := by ring
      have h2' : num₁.aJ * r₂.eval q j₂ = (num₁.aJ * r₂.aQ) * (q : ℤ) + num₁.aJ * r₂.aC := by
        simp [eval, hr2]; ring
      nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h01
    obtain ⟨h1, hdPos⟩ := h01
    have hdj : num₂.aJ * (j₂ : ℤ) = (num₁.aQ - num₂.aQ) * (q : ℤ) + (num₁.aC - num₂.aC) := by
      simp only [eval, h1, zero_mul, add_zero] at hnum; linarith
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (hlo | hhi) | ⟨hr1, hrlt⟩
    · have := ltQ_sound hlo hq; simp only [eval, const, zero_mul, add_zero] at this; nlinarith
    · have := leQ_sound hhi hq; simp only [eval, zero_mul, add_zero] at this; nlinarith
    · have hlt := ltQ_sound hrlt hq
      simp only [eval, zero_mul, add_zero] at hlt
      have h1' : num₂.aJ * r₁.eval q j₁ = (num₂.aJ * r₁.aQ) * (q : ℤ) + num₂.aJ * r₁.aC := by
        simp [eval, hr1]; ring
      have h2' : num₂.aJ * r₂.eval q j₂ =
          (num₂.aJ * r₂.aQ + r₂.aJ * (num₁.aQ - num₂.aQ)) * (q : ℤ) +
          (num₂.aJ * r₂.aC + r₂.aJ * (num₁.aC - num₂.aC)) := by
        unfold eval
        calc num₂.aJ * (r₂.aQ * ↑q + r₂.aJ * ↑j₂ + r₂.aC)
            = num₂.aJ * r₂.aQ * ↑q + r₂.aJ * (num₂.aJ * ↑j₂) + num₂.aJ * r₂.aC := by ring
          _ = num₂.aJ * r₂.aQ * ↑q + r₂.aJ * ((num₁.aQ - num₂.aQ) * ↑q + (num₁.aC - num₂.aC)) + num₂.aJ * r₂.aC := by rw [hdj]
          _ = _ := by ring
      nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h11
    obtain ⟨hd1Pos, hd2Pos⟩ := h11
    have hdj : num₂.aJ * (j₂ : ℤ) =
        num₁.aJ * (j₁ : ℤ) + (num₁.aQ - num₂.aQ) * (q : ℤ) + (num₁.aC - num₂.aC) := by
      unfold eval at hnum; linarith
    simp only [Bool.or_eq_true] at h
    rcases h with (hlo | hhi) | hrlt
    · have := ltOn_sound hlo hq hj₁; simp only [eval, const, zero_mul, add_zero] at this; nlinarith
    · have := leOn_sound hhi hq hj₁; simp only [eval, zero_mul, add_zero] at this; nlinarith
    · have hlt := ltOn_sound hrlt hq hj₁
      unfold eval at hlt ⊢
      have h1' : num₂.aJ * (r₁.aQ * (q : ℤ) + r₁.aJ * (j₁ : ℤ) + r₁.aC) =
          (num₂.aJ * r₁.aQ) * (q : ℤ) + (num₂.aJ * r₁.aJ) * (j₁ : ℤ) + num₂.aJ * r₁.aC := by ring
      have h2' : num₂.aJ * (r₂.aQ * (q : ℤ) + r₂.aJ * (j₂ : ℤ) + r₂.aC) =
          (num₂.aJ * r₂.aQ + r₂.aJ * (num₁.aQ - num₂.aQ)) * (q : ℤ) +
          (r₂.aJ * num₁.aJ) * (j₁ : ℤ) + (num₂.aJ * r₂.aC + r₂.aJ * (num₁.aC - num₂.aC)) := by
        calc num₂.aJ * (r₂.aQ * ↑q + r₂.aJ * ↑j₂ + r₂.aC)
            = num₂.aJ * r₂.aQ * ↑q + r₂.aJ * (num₂.aJ * ↑j₂) + num₂.aJ * r₂.aC := by ring
          _ = num₂.aJ * r₂.aQ * ↑q + r₂.aJ * (num₁.aJ * ↑j₁ + (num₁.aQ - num₂.aQ) * ↑q + (num₁.aC - num₂.aC)) + num₂.aJ * r₂.aC := by rw [hdj]
          _ = _ := by ring
      nlinarith

end Aff

/-! ## 2. Affine Parametric Pipeline Specification (`AffSpec`) -/

/-- A single guard-free affine synchronization operation inside an `AffGroup`. -/
inductive AffOp where
  | contrib (o amt : Nat) (num : Aff) (rank : Aff)
  | waitParity (o par : Nat) (num : Aff) (rank : Aff)
  | waitRound (o : Nat) (num : Aff) (rank : Aff)
  | tmaCopy (o slotBase slotStep bytes : Nat) (num : Aff) (rank : Aff)
  | wgIssue (w : Nat) (round : Aff) (rank : Aff)
  | wgWait (w : Nat) (round : Aff) (rank : Aff)
  deriving DecidableEq, Inhabited, Repr

/-- Per-object ordering rule for `NoEarlyArrival` and `NoLapping`. -/
inductive AffOrderRule where
  | singleShot
  | selfSync
  | pairPingPong (oBack : Nat) (delta : ℤ) (midGrp : Nat) (prodGrp : Nat)
  | ringPingPong (hops : List (Nat × Nat × ℤ)) (prodGrp : Nat) (prodHopIdx : Nat)
  deriving DecidableEq, Inhabited, Repr

/-- One static synchronization object (mbarrier or named barrier) in `AffSpec`. -/
structure AffObj where
  objId : Nat
  need : Nat
  phases : Aff
  rule : AffOrderRule
  cuts : List Aff := []
  stepM : Nat := 1
  roundNeeds : List (Nat × Nat) := []
  periodicNeeds : List Nat := []
  deriving DecidableEq, Inhabited, Repr

/-- Per-round required count for `ob` at phase `J` (`periodicNeeds`, `roundNeeds` override, or default `need`). -/
def AffObj.needAt (ob : AffObj) (J : Nat) : Nat :=
  if ob.periodicNeeds.isEmpty then
    max 1 ((ob.roundNeeds.lookup J).getD ob.need)
  else
    max 1 ((ob.periodicNeeds[J % ob.periodicNeeds.length]?).getD ob.need)

/-- Optional depth-0 loop in an `AffGroup`: `trips(q) = tQ * q + tC`, body `List AffOp`. -/
structure AffLoop where
  tQ : Nat
  tC : ℤ
  body : List AffOp
  deriving DecidableEq, Inhabited, Repr

/-- One thread group in an `AffSpec`. -/
structure AffGroup where
  threads : List Nat
  pre : List AffOp
  loop? : Option AffLoop
  post : List AffOp
  deriving DecidableEq, Inhabited, Repr

/-- Complete affine parametric pipeline schedule for `q ≥ 1`. -/
structure AffSpec where
  ntid : Nat
  groups : List AffGroup
  objects : List AffObj
  wgGroups : List (Nat × List Nat) := []
  deriving DecidableEq, Inhabited, Repr

/-! ### Semantics of `AffSpec` at concrete `q ≥ 1` -/

def AffOp.evalAct (t q j : Nat) : AffOp → (SyncAct × ℤ) × Option (List (SyncAct × ℤ))
  | .contrib o amt num _ => ((.contrib o amt, num.eval q j), none)
  | .waitParity o _ num _ => ((.waitParity o ((num.eval q j) % 2).toNat, num.eval q j), none)
  | .waitRound o num _ => ((.waitRound o, num.eval q j), none)
  | .tmaCopy o slotBase slotStep bytes num _ =>
    let cidObj := copyObjId (2 * (slotBase + t + slotStep * j))
    ((.contrib cidObj 1, 0),
     some [(.waitParity cidObj 0, 0), (.contrib o bytes, num.eval q j)])
  | .wgIssue w round _ =>
    ((.contrib (wgObjId w (round.eval q j).toNat) 1, 0), none)
  | .wgWait w round _ =>
    ((.waitParity (wgObjId w (round.eval q j).toNat) 0, 0), none)

def AffOp.rankOf : AffOp → Aff
  | .contrib _ _ _ r => r
  | .waitParity _ _ _ r => r
  | .waitRound _ _ r => r
  | .tmaCopy _ _ _ _ _ r => r
  | .wgIssue _ _ r => r
  | .wgWait _ _ r => r

def evalAffOps (t q j : Nat) (ops : List AffOp) :
    List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) :=
  (ops.map (fun op => (op.evalAct t q j).1),
   ops.filterMap (fun op => (op.evalAct t q j).2))

def AffGroup.evalThread (g : AffGroup) (t q : Nat) :
    List (SyncAct × ℤ) × List (List (SyncAct × ℤ)) :=
  let (aPre, cPre) := evalAffOps t q 0 g.pre
  let (aLp, cLp) := match g.loop? with
    | none => ([], [])
    | some lp =>
      let nTrips := (lp.tQ * (q : ℤ) + lp.tC).toNat
      (List.range nTrips).foldl (init := ([], [])) fun (aa, cc) j =>
        let (ba, bc) := evalAffOps t q j lp.body
        (aa ++ ba, cc ++ bc)
  let (aPost, cPost) := evalAffOps t q 0 g.post
  (aPre ++ aLp ++ aPost, cPre ++ cLp ++ cPost)

def AffSpec.evalAllThreads (AS : AffSpec) (q : Nat) : Array (List (SyncAct × ℤ)) :=
  let perTid := (List.range AS.ntid).map fun t =>
    match AS.groups.find? (fun g => g.threads.contains t) with
    | none => ([], [])
    | some g => g.evalThread t q
  let ctaActs := perTid.map (·.1)
  let copyActs := perTid.flatMap (·.2)
  (ctaActs ++ copyActs).toArray

def AffSpec.toSyncModel (AS : AffSpec) (q : Nat) : SyncModel (AS.evalAllThreads q).size :=
  let ths := AS.evalAllThreads q
  { prog := fun t => (ths[t.1]'t.2).map (·.1)
    need := fun o J =>
      match AS.objects.find? (·.objId == o) with
      | some ob => ob.needAt J
      | none =>
        if DlfSummary.hasContribTo ths o then
          if o % 5 == 3 then 128 else 1
        else 1 }

def AffSpec.toSyncPlan (AS : AffSpec) (q : Nat) : SyncPlan (AS.evalAllThreads q).size :=
  let ths := AS.evalAllThreads q
  { num := fun e => (((ths[e.1.1]'e.1.2)[e.2]?).map (·.2)).getD 0
    phases := fun o =>
      match AS.objects.find? (·.objId == o) with
      | some ob => (ob.phases.eval q 0).toNat
      | none =>
        if (o % 5 == 2 || o % 5 == 3) && DlfSummary.hasContribTo ths o then 1 else 0 }

/-! ## 3. Provenance-Tagged Evaluation & Rank Function -/

inductive AffOrigin where
  | ctaPre (gi t opIdx : Nat)
  | ctaLoop (gi t j opIdx : Nat)
  | ctaPost (gi t opIdx : Nat)
  | copyWait (gi t : Nat) (sec : Nat) (j opIdx : Nat)
  | copyDone (gi t : Nat) (sec : Nat) (j opIdx : Nat)
  deriving DecidableEq, Repr

private def evalAffOpsWithOrigin (gi t q sec j : Nat) (ops : List AffOp) :
    List (AffOrigin × SyncAct × ℤ) × List (List (AffOrigin × SyncAct × ℤ)) :=
  let cta := ops.zipIdx.map fun (op, oi) =>
    let orig :=
      if sec == 0 then AffOrigin.ctaPre gi t oi
      else if sec == 1 then AffOrigin.ctaLoop gi t j oi
      else AffOrigin.ctaPost gi t oi
    (orig, (op.evalAct t q j).1)
  let cps := ops.zipIdx.filterMap fun (op, oi) =>
    match op with
    | .tmaCopy o slotBase slotStep bytes num _ =>
      let cidObj := copyObjId (2 * (slotBase + t + slotStep * j))
      some [(AffOrigin.copyWait gi t sec j oi, .waitParity cidObj 0, 0),
            (AffOrigin.copyDone gi t sec j oi, .contrib o bytes, num.eval q j)]
    | _ => none
  (cta, cps)

private def AffGroup.evalThreadOrig (gi : Nat) (g : AffGroup) (t q : Nat) :
    List (AffOrigin × SyncAct × ℤ) × List (List (AffOrigin × SyncAct × ℤ)) :=
  let (aPre, cPre) := evalAffOpsWithOrigin gi t q 0 0 g.pre
  let (aLp, cLp) := match g.loop? with
    | none => ([], [])
    | some lp =>
      let nTrips := (lp.tQ * (q : ℤ) + lp.tC).toNat
      (List.range nTrips).foldl (init := ([], [])) fun (aa, cc) j =>
        let (ba, bc) := evalAffOpsWithOrigin gi t q 1 j lp.body
        (aa ++ ba, cc ++ bc)
  let (aPost, cPost) := evalAffOpsWithOrigin gi t q 2 0 g.post
  (aPre ++ aLp ++ aPost, cPre ++ cLp ++ cPost)

private def AffSpec.evalAllThreadsOrig (AS : AffSpec) (q : Nat) :
    Array (List (AffOrigin × SyncAct × ℤ)) :=
  let perTid := (List.range AS.ntid).map fun t =>
    match (AS.groups.zipIdx).find? (fun (g, _) => g.threads.contains t) with
    | none => ([], [])
    | some (g, gi) => g.evalThreadOrig gi t q
  let ctaActs := perTid.map (·.1)
  let copyActs := perTid.flatMap (·.2)
  (ctaActs ++ copyActs).toArray

private theorem map_zipIdx_fst {α β : Type} (xs : List α) (f : α → β) :
    (xs.zipIdx.map fun p => f p.1) = xs.map f := by
  suffices ∀ (k : Nat), ((xs.zipIdx k).map fun p => f p.1) = xs.map f from this 0
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih => intro k; simp [List.zipIdx_cons, ih]

private theorem evalAffOpsWithOrigin_strip (gi t q sec j : Nat) (ops : List AffOp) :
    let r := evalAffOpsWithOrigin gi t q sec j ops
    r.1.map (·.2) = (evalAffOps t q j ops).1 ∧
    r.2.map (fun cp => cp.map (·.2)) = (evalAffOps t q j ops).2 := by
  unfold evalAffOpsWithOrigin evalAffOps
  constructor
  · simp only [List.map_map, Function.comp_def]
    exact map_zipIdx_fst ops (fun op => (op.evalAct t q j).1)
  · induction ops using List.reverseRecOn with
    | nil => simp
    | append_singleton xs x ih =>
      simp only [List.zipIdx_append, List.zipIdx_singleton, List.filterMap_append, List.map_append,
        List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil]
      congr 1
      cases x <;> simp [AffOp.evalAct]

private theorem evalThreadOrig_strip (gi : Nat) (g : AffGroup) (t q : Nat) :
    let r := g.evalThreadOrig gi t q
    r.1.map (·.2) = (g.evalThread t q).1 ∧
    r.2.map (fun cp => cp.map (·.2)) = (g.evalThread t q).2 := by
  unfold AffGroup.evalThreadOrig AffGroup.evalThread
  have hPre := evalAffOpsWithOrigin_strip gi t q 0 0 g.pre
  have hPost := evalAffOpsWithOrigin_strip gi t q 2 0 g.post
  cases hlp : g.loop? with
  | none =>
    simp only [List.map_append, hPre.1, hPre.2, hPost.1, hPost.2, List.map_nil, and_self]
  | some lp =>
    have hfold : ∀ (js : List Nat) (a1 : List (AffOrigin × SyncAct × ℤ))
        (c1 : List (List (AffOrigin × SyncAct × ℤ))),
        let r := js.foldl (init := (a1, c1)) fun (aa, cc) j =>
          let (ba, bc) := evalAffOpsWithOrigin gi t q 1 j lp.body
          (aa ++ ba, cc ++ bc)
        let u := js.foldl (init := (a1.map (·.2), c1.map (fun cp => cp.map (·.2)))) fun (aa, cc) j =>
          let (ba, bc) := evalAffOps t q j lp.body
          (aa ++ ba, cc ++ bc)
        r.1.map (·.2) = u.1 ∧ r.2.map (fun cp => cp.map (·.2)) = u.2 := by
      intro js
      induction js with
      | nil => intro a1 c1; exact ⟨rfl, rfl⟩
      | cons j js ih =>
        intro a1 c1
        have hb := evalAffOpsWithOrigin_strip gi t q 1 j lp.body
        dsimp only [List.foldl_cons]
        have := ih (a1 ++ (evalAffOpsWithOrigin gi t q 1 j lp.body).1)
                   (c1 ++ (evalAffOpsWithOrigin gi t q 1 j lp.body).2)
        simpa [List.map_append, hb.1, hb.2] using this
    have hL := hfold (List.range (lp.tQ * (q : ℤ) + lp.tC).toNat) [] []
    simp only [List.map_append, hPre.1, hPre.2, hPost.1, hPost.2, hL.1, hL.2, List.map_nil, and_self]

private theorem find?_zipIdx_fst {α : Type} (xs : List α) (p : α → Bool) :
    (xs.zipIdx.find? (fun x => p x.1)).map (·.1) = xs.find? p := by
  suffices ∀ (k : Nat), ((xs.zipIdx k).find? (fun x => p x.1)).map (·.1) = xs.find? p from this 0
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    simp only [List.zipIdx_cons, List.find?_cons]
    cases hp : p x <;> simp [ih]

private theorem evalAllThreadsOrig_strip (AS : AffSpec) (q : Nat) :
    (AS.evalAllThreadsOrig q).map (fun xs => xs.map (·.2)) = AS.evalAllThreads q := by
  unfold AffSpec.evalAllThreadsOrig AffSpec.evalAllThreads
  apply Array.toList_inj.mp
  rw [Array.toList_map, List.toList_toArray, List.toList_toArray, List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · simp only [List.map_map]
    apply List.map_congr_left
    intro t _
    dsimp only [Function.comp_apply]
    have hf := find?_zipIdx_fst AS.groups (fun g => g.threads.contains t)
    cases h1 : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) with
    | none =>
      rw [h1] at hf
      have hf' : AS.groups.find? (fun g => g.threads.contains t) = none := by simpa using hf.symm
      rw [hf']; rfl
    | some p =>
      rw [h1] at hf
      have hf' : AS.groups.find? (fun g => g.threads.contains t) = some p.1 := by simpa using hf.symm
      rw [hf']
      exact (evalThreadOrig_strip p.2 p.1 t q).1
  · simp only [List.flatMap_map]
    apply List.flatMap_congr
    intro t _
    have hf := find?_zipIdx_fst AS.groups (fun g => g.threads.contains t)
    cases h1 : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) with
    | none =>
      rw [h1] at hf
      have hf' : AS.groups.find? (fun g => g.threads.contains t) = none := by simpa using hf.symm
      rw [hf']; rfl
    | some p =>
      rw [h1] at hf
      have hf' : AS.groups.find? (fun g => g.threads.contains t) = some p.1 := by simpa using hf.symm
      rw [hf']
      exact (evalThreadOrig_strip p.2 p.1 t q).2

/-! ## 4. General `DescsLaid` TMA Byte-Count Extraction -/

theorem tmapBytes_of_descsLaid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {params : List Param} {binding : Binding} {tensorDescs : List (String × TensorDesc)}
    {L : Launch 𝕜} (hDescs : DescsLaid params binding tensorDescs L)
    {name : String} {desc : TensorDesc} (hMemDesc : (name, desc) ∈ tensorDescs)
    {ptxName : String} {offset : Nat} {target : SrcType}
    (hBind : binding name = some (.tensorMap ptxName offset .base (.pointer target)))
    {p : Param} (hMemP : p ∈ params) (hPName : p.name = ptxName)
    {w : Width} (hW : target.ptxWidth = some w) :
    ∃ m, L.tmaps (p.offset + offset) = some m ∧
      ((m.box.foldl (· * ·) 1 * m.elem.bytes : Nat) : ℤ) =
        ((desc.box.foldl (· * ·) 1 * w.bytes : Nat) : ℤ) := by
  obtain ⟨m, hm, helem, hbox, _⟩ := hDescs (name, desc) hMemDesc ptxName offset target hBind p hMemP hPName
  have hwEq : m.elem = w := Option.some.inj (helem.symm.trans hW)
  exact ⟨m, hm, by rw [hbox, hwEq]⟩

theorem evalInt_tmapBytes_of_some {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal} {t off : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m) :
    evalInt (cutThreadEnv cuts L cid t) M₀ (.var (.tmapBytes off)) =
      some ((m.box.foldl (· * ·) 1 * m.elem.bytes : Nat) : ℤ) := by
  simp [evalInt, SymTerm.evalVal, cutThreadEnv, withCutVal, threadEnv, hm]

/-! ## 5. Group Partition, Origin Invariants, and Conditions W, N, O -/

/-- Structurally recursive merge of two `List Nat`s (preserves permutation; produces sorted output
when both inputs are sorted, with zero well-founded recursion in Lean kernel `whnf`). -/
def mergeSortedAux (x : Nat) (xs : List Nat) (recXs : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: xs
  | y :: ys => if x ≤ y then x :: recXs (y :: ys) else y :: mergeSortedAux x xs recXs ys

def mergeSorted : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => mergeSortedAux x xs (mergeSorted xs) ys

private theorem mergeSorted_perm : ∀ (xs ys : List Nat), (mergeSorted xs ys).Perm (xs ++ ys)
  | [], ys => by simp [mergeSorted]
  | x :: xs, ys => by
    unfold mergeSorted
    induction ys with
    | nil => simp [mergeSortedAux]
    | cons y ys ih =>
      unfold mergeSortedAux
      split_ifs
      · exact List.Perm.cons x (mergeSorted_perm xs (y :: ys))
      · have h1 : (y :: mergeSortedAux x xs (mergeSorted xs) ys).Perm (y :: (x :: xs ++ ys)) :=
          List.Perm.cons y ih
        have h2 : (y :: (x :: xs ++ ys)).Perm (x :: xs ++ y :: ys) := by
          simpa using (List.perm_middle (a := y) (l₁ := x :: xs) (l₂ := ys)).symm
        exact h1.trans h2

private theorem foldl_mergeSorted_perm (gs : List AffGroup) (acc : List Nat) :
    (gs.foldl (fun a g => mergeSorted a g.threads) acc).Perm (acc ++ gs.flatMap (·.threads)) := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    have h1 := ih (mergeSorted acc g.threads)
    have h2 : (mergeSorted acc g.threads ++ gs.flatMap (·.threads)).Perm
        ((acc ++ g.threads) ++ gs.flatMap (·.threads)) :=
      (mergeSorted_perm acc g.threads).append_right _
    simpa [List.append_assoc] using h1.trans h2

/-- O(N) check that a `List Nat` is strictly increasing (implies `Nodup`). -/
def isStrictlyInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyInc (b :: rest)

private theorem isStrictlyInc_lt_all : ∀ {a : Nat} {xs : List Nat},
    isStrictlyInc (a :: xs) = true → ∀ y ∈ xs, a < y
  | _, [], _, _, h => by cases h
  | a, b :: rest, h, y, hy => by
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (isStrictlyInc_lt_all h.2 y hmem)

private theorem isStrictlyInc_nodup : ∀ {xs : List Nat}, isStrictlyInc xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: rest, h => by
    have hlt := isStrictlyInc_lt_all h
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl a (hlt a hm), isStrictlyInc_nodup h.2⟩

/-- Fixed-depth bit-indexed binary trie for O(N) grouping and deduplication in Lean kernel `whnf`
using pure structural recursion on depth (zero well-founded recursion / `Acc.rec`). -/
inductive BinMap (α : Type) where
  | empty : BinMap α
  | leaf (xs : List α) : BinMap α
  | branch (l r : BinMap α) : BinMap α

def BinMap.insertDedup {α : Type} [BEq α] : Nat → Nat → α → BinMap α → BinMap α
  | 0, _, v, .leaf xs => .leaf (if xs.contains v then xs else v :: xs)
  | 0, _, v, _ => .leaf [v]
  | d + 1, k, v, .empty =>
    if k % 2 == 0 then .branch (BinMap.insertDedup d (k / 2) v .empty) .empty
    else .branch .empty (BinMap.insertDedup d (k / 2) v .empty)
  | d + 1, k, v, .branch l r =>
    if k % 2 == 0 then .branch (BinMap.insertDedup d (k / 2) v l) r
    else .branch l (BinMap.insertDedup d (k / 2) v r)
  | _ + 1, _, v, .leaf xs => .leaf (if xs.contains v then xs else v :: xs)

def BinMap.insert {α : Type} : Nat → Nat → α → BinMap α → BinMap α
  | 0, _, v, .leaf xs => .leaf (v :: xs)
  | 0, _, v, _ => .leaf [v]
  | d + 1, k, v, .empty =>
    if k % 2 == 0 then .branch (BinMap.insert d (k / 2) v .empty) .empty
    else .branch .empty (BinMap.insert d (k / 2) v .empty)
  | d + 1, k, v, .branch l r =>
    if k % 2 == 0 then .branch (BinMap.insert d (k / 2) v l) r
    else .branch l (BinMap.insert d (k / 2) v r)
  | _ + 1, _, v, .leaf xs => .leaf (v :: xs)

def BinMap.ofListDedup {α : Type} [BEq α] (d : Nat) (keyFn : α → Nat) (xs : List α) : BinMap α :=
  xs.foldl (fun m x => m.insertDedup d (keyFn x) x) .empty

def BinMap.ofList {α : Type} (d : Nat) (keyFn : α → Nat) (xs : List α) : BinMap α :=
  xs.foldl (fun m x => m.insert d (keyFn x) x) .empty

def BinMap.get {α : Type} : Nat → Nat → BinMap α → List α
  | _, _, .empty => []
  | _, _, .leaf xs => xs
  | 0, _, .branch _ _ => []
  | d + 1, k, .branch l r =>
    if k % 2 == 0 then BinMap.get d (k / 2) l
    else BinMap.get d (k / 2) r

def BinMap.allLeaves {α β : Type} (f : List α → List β → Bool) : BinMap α → BinMap β → Bool
  | .empty, _ => true
  | _, .empty => true
  | .leaf xs, .leaf ys => f xs ys
  | .branch l1 r1, .branch l2 r2 => allLeaves f l1 l2 && allLeaves f r1 r2
  | _, _ => false

def BinMap.allLeaves1 {α : Type} (f : List α → Bool) : BinMap α → Bool
  | .empty => true
  | .leaf xs => f xs
  | .branch l r => allLeaves1 f l && allLeaves1 f r

private def BinMap.WF {α : Type} : Nat → BinMap α → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .branch _ _ => False
  | d + 1, .branch l r => l.WF d ∧ r.WF d

private theorem BinMap.wf_empty {α : Type} (d : Nat) : (BinMap.empty : BinMap α).WF d := by
  cases d <;> trivial

private theorem BinMap.insertDedup_wf {α : Type} [BEq α] : ∀ (d k : Nat) (v : α) (m : BinMap α),
    m.WF d → (m.insertDedup d k v).WF d
  | 0, _, _, .empty, _ => trivial
  | 0, _, _, .leaf _, _ => trivial
  | 0, _, _, .branch _ _, h => h.elim
  | d + 1, k, v, .empty, _ => by
    unfold BinMap.insertDedup; split_ifs
    · exact ⟨insertDedup_wf d (k / 2) v .empty (wf_empty d), wf_empty d⟩
    · exact ⟨wf_empty d, insertDedup_wf d (k / 2) v .empty (wf_empty d)⟩
  | _ + 1, _, _, .leaf _, h => h.elim
  | d + 1, k, v, .branch l r, ⟨hl, hr⟩ => by
    unfold BinMap.insertDedup; split_ifs
    · exact ⟨insertDedup_wf d (k / 2) v l hl, hr⟩
    · exact ⟨hl, insertDedup_wf d (k / 2) v r hr⟩

private theorem BinMap.mem_get_insertDedup_self {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (d k : Nat) (v : α) (m : BinMap α), m.WF d → v ∈ (m.insertDedup d k v).get d k
  | 0, _, v, .empty, _ => by simp [BinMap.insertDedup, BinMap.get]
  | 0, _, v, .leaf xs, _ => by
    unfold BinMap.insertDedup BinMap.get
    split_ifs with hc
    · exact List.contains_iff_mem.mp hc
    · exact List.mem_cons_self
  | 0, _, _, .branch _ _, h => h.elim
  | d + 1, k, v, .empty, _ => by
    unfold BinMap.insertDedup; split_ifs with h
    · simp only [BinMap.get, h, ↓reduceIte]; exact mem_get_insertDedup_self d (k / 2) v .empty (wf_empty d)
    · simp only [BinMap.get, h, ↓reduceIte]; exact mem_get_insertDedup_self d (k / 2) v .empty (wf_empty d)
  | _ + 1, _, _, .leaf _, h => h.elim
  | d + 1, k, v, .branch l r, ⟨hl, hr⟩ => by
    unfold BinMap.insertDedup; split_ifs with h
    · simp only [BinMap.get, h, ↓reduceIte]; exact mem_get_insertDedup_self d (k / 2) v l hl
    · simp only [BinMap.get, h, ↓reduceIte]; exact mem_get_insertDedup_self d (k / 2) v r hr

private theorem BinMap.mem_get_insertDedup_mono {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (d k k' : Nat) (v x : α) (m : BinMap α),
      m.WF d → x ∈ m.get d k' → x ∈ (m.insertDedup d k v).get d k'
  | 0, _, _, _, _, .empty, _, hx => by simp [BinMap.get] at hx
  | 0, _, _, v, x, .leaf xs, _, hx => by
    simp only [BinMap.get] at hx
    unfold BinMap.insertDedup BinMap.get
    split_ifs
    · exact hx
    · exact List.mem_cons_of_mem v hx
  | 0, _, _, _, _, .branch _ _, h, _ => h.elim
  | d + 1, _, _, _, _, .empty, _, hx => by simp [BinMap.get] at hx
  | _ + 1, _, _, _, _, .leaf _, h, _ => h.elim
  | d + 1, k, k', v, x, .branch l r, ⟨hl, hr⟩, hx => by
    unfold BinMap.get at hx
    unfold BinMap.insertDedup; split_ifs with hk
    · unfold BinMap.get; split_ifs with hk'
      · rw [if_pos hk'] at hx; exact mem_get_insertDedup_mono d (k / 2) (k' / 2) v x l hl hx
      · rw [if_neg hk'] at hx; exact hx
    · unfold BinMap.get; split_ifs with hk'
      · rw [if_pos hk'] at hx; exact hx
      · rw [if_neg hk'] at hx; exact mem_get_insertDedup_mono d (k / 2) (k' / 2) v x r hr hx

private theorem BinMap.foldl_insertDedup_spec {α : Type} [BEq α] [LawfulBEq α]
    (d : Nat) (keyFn : α → Nat) (xs : List α) (m0 : BinMap α) (hm0 : m0.WF d) :
    let m := xs.foldl (fun m x => m.insertDedup d (keyFn x) x) m0
    m.WF d ∧
    (∀ k y, y ∈ m0.get d k → y ∈ m.get d k) ∧
    (∀ x ∈ xs, x ∈ m.get d (keyFn x)) := by
  induction xs generalizing m0 with
  | nil => exact ⟨hm0, fun _ _ h => h, fun _ h => by cases h⟩
  | cons a xs ih =>
    simp only [List.foldl_cons]
    have hwf1 := BinMap.insertDedup_wf d (keyFn a) a m0 hm0
    obtain ⟨hwf, hmono, hmem⟩ := ih (m0.insertDedup d (keyFn a) a) hwf1
    refine ⟨hwf, fun k y hy => hmono k y (BinMap.mem_get_insertDedup_mono d (keyFn a) k a y m0 hm0 hy), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact hmono (keyFn x) x (BinMap.mem_get_insertDedup_self d (keyFn x) x m0 hm0)
    · exact hmem x hxs

private theorem BinMap.ofListDedup_spec {α : Type} [BEq α] [LawfulBEq α]
    (d : Nat) (keyFn : α → Nat) (xs : List α) :
    (BinMap.ofListDedup d keyFn xs).WF d ∧
    ∀ x ∈ xs, x ∈ (BinMap.ofListDedup d keyFn xs).get d (keyFn x) := by
  have h := BinMap.foldl_insertDedup_spec d keyFn xs .empty (wf_empty d)
  exact ⟨h.1, h.2.2⟩

private theorem BinMap.allLeaves_sound {α β : Type} {f : List α → List β → Bool} :
    ∀ (d k : Nat) (m1 : BinMap α) (m2 : BinMap β) (x : α) (y : β),
      m1.WF d → m2.WF d → BinMap.allLeaves f m1 m2 = true →
      x ∈ m1.get d k → y ∈ m2.get d k →
      ∃ xs ys, x ∈ xs ∧ y ∈ ys ∧ f xs ys = true
  | _, _, .empty, _, _, _, _, _, _, hx, _ => by simp [BinMap.get] at hx
  | _, _, _, .empty, _, _, _, _, _, _, hy => by simp [BinMap.get] at hy
  | 0, _, .leaf xs, .leaf ys, _, _, _, _, hall, hx, hy =>
    ⟨xs, ys, by simpa [BinMap.get] using hx, by simpa [BinMap.get] using hy, hall⟩
  | _ + 1, _, .leaf _, _, _, _, h1, _, _, _, _ => h1.elim
  | _ + 1, _, _, .leaf _, _, _, _, h2, _, _, _ => h2.elim
  | 0, _, .branch _ _, _, _, _, h1, _, _, _, _ => h1.elim
  | 0, _, _, .branch _ _, _, _, _, h2, _, _, _ => h2.elim
  | d + 1, k, .branch l1 r1, .branch l2 r2, x, y, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩, hall, hx, hy => by
    simp only [BinMap.allLeaves, Bool.and_eq_true] at hall
    simp only [BinMap.get] at hx hy
    split_ifs at hx hy
    · exact allLeaves_sound d (k / 2) l1 l2 x y hl1 hl2 hall.1 hx hy
    · exact allLeaves_sound d (k / 2) r1 r2 x y hr1 hr2 hall.2 hx hy

private theorem BinMap.allLeaves1_sound {α : Type} {f : List α → Bool} :
    ∀ (d k : Nat) (m : BinMap α) (x y : α),
      m.WF d → BinMap.allLeaves1 f m = true →
      x ∈ m.get d k → y ∈ m.get d k →
      ∃ xs, x ∈ xs ∧ y ∈ xs ∧ f xs = true
  | _, _, .empty, _, _, _, _, hx, _ => by simp [BinMap.get] at hx
  | 0, _, .leaf xs, _, _, _, hall, hx, hy =>
    ⟨xs, by simpa [BinMap.get] using hx, by simpa [BinMap.get] using hy, hall⟩
  | _ + 1, _, .leaf _, _, _, h, _, _, _ => h.elim
  | 0, _, .branch _ _, _, _, h, _, _, _ => h.elim
  | d + 1, k, .branch l r, x, y, ⟨hl, hr⟩, hall, hx, hy => by
    simp only [BinMap.allLeaves1, Bool.and_eq_true] at hall
    simp only [BinMap.get] at hx hy
    split_ifs at hx hy
    · exact allLeaves1_sound d (k / 2) l x y hl hall.1 hx hy
    · exact allLeaves1_sound d (k / 2) r x y hr hall.2 hx hy

private theorem BinMap.insert_wf {α : Type} : ∀ (d k : Nat) (v : α) (m : BinMap α),
    m.WF d → (m.insert d k v).WF d
  | 0, _, _, .empty, _ => trivial
  | 0, _, _, .leaf _, _ => trivial
  | 0, _, _, .branch _ _, h => h.elim
  | d + 1, k, v, .empty, _ => by
    unfold BinMap.insert; split_ifs
    · exact ⟨insert_wf d (k / 2) v .empty (wf_empty d), wf_empty d⟩
    · exact ⟨wf_empty d, insert_wf d (k / 2) v .empty (wf_empty d)⟩
  | _ + 1, _, _, .leaf _, h => h.elim
  | d + 1, k, v, .branch l r, ⟨hl, hr⟩ => by
    unfold BinMap.insert; split_ifs
    · exact ⟨insert_wf d (k / 2) v l hl, hr⟩
    · exact ⟨hl, insert_wf d (k / 2) v r hr⟩

private theorem BinMap.mem_get_of_insert {α : Type} :
    ∀ (d k k' : Nat) (v x : α) (m : BinMap α),
      m.WF d → x ∈ (m.insert d k v).get d k' → x = v ∨ x ∈ m.get d k'
  | 0, _, _, _, _, .empty, _, hx => by simp [BinMap.insert, BinMap.get] at hx; exact Or.inl hx
  | 0, _, _, _, _, .leaf _, _, hx => by
    simp only [BinMap.insert, BinMap.get, List.mem_cons] at hx ⊢; exact hx
  | 0, _, _, _, _, .branch _ _, h, _ => h.elim
  | d + 1, k, k', v, x, .empty, _, hx => by
    unfold BinMap.insert at hx; split_ifs at hx with hk
    · unfold BinMap.get at hx; split_ifs at hx with hk'
      · simpa [BinMap.get] using mem_get_of_insert d (k / 2) (k' / 2) v x .empty (wf_empty d) hx
      · simp [BinMap.get] at hx
    · unfold BinMap.get at hx; split_ifs at hx with hk'
      · simp [BinMap.get] at hx
      · simpa [BinMap.get] using mem_get_of_insert d (k / 2) (k' / 2) v x .empty (wf_empty d) hx
  | _ + 1, _, _, _, _, .leaf _, h, _ => h.elim
  | d + 1, k, k', v, x, .branch l r, ⟨hl, hr⟩, hx => by
    unfold BinMap.insert at hx; split_ifs at hx with hk
    · unfold BinMap.get at hx ⊢; split_ifs at hx with hk'
      · rw [if_pos hk']; exact mem_get_of_insert d (k / 2) (k' / 2) v x l hl hx
      · rw [if_neg hk']; exact Or.inr hx
    · unfold BinMap.get at hx ⊢; split_ifs at hx with hk'
      · rw [if_pos hk']; exact Or.inr hx
      · rw [if_neg hk']; exact mem_get_of_insert d (k / 2) (k' / 2) v x r hr hx

private theorem BinMap.mem_of_mem_get_ofList {α : Type} (d : Nat) (keyFn : α → Nat) (xs : List α) :
    ∀ k x, x ∈ (BinMap.ofList d keyFn xs).get d k → x ∈ xs := by
  suffices ∀ (ys : List α) (m0 : BinMap α), m0.WF d →
      ∀ k x, x ∈ (ys.foldl (fun m v => m.insert d (keyFn v) v) m0).get d k →
        x ∈ ys ∨ x ∈ m0.get d k by
    intro k x hx
    rcases this xs .empty (wf_empty d) k x hx with h | h
    · exact h
    · simp [BinMap.get] at h
  intro ys
  induction ys with
  | nil => intro m0 _ k x hx; exact Or.inr hx
  | cons a ys ih =>
    intro m0 hm0 k x hx
    simp only [List.foldl_cons] at hx
    rcases ih (m0.insert d (keyFn a) a) (BinMap.insert_wf d (keyFn a) a m0 hm0) k x hx with h1 | h2
    · exact Or.inl (List.mem_cons_of_mem a h1)
    · rcases BinMap.mem_get_of_insert d (keyFn a) k a x m0 hm0 h2 with rfl | hm
      · exact Or.inl List.mem_cons_self
      · exact Or.inr hm

private theorem BinMap.count_get_insert_self {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (d k : Nat) (v x : α) (m : BinMap α), m.WF d →
      (m.get d k).count x + (if x == v then 1 else 0) ≤ ((m.insert d k v).get d k).count x
  | 0, _, v, x, .empty, _ => by
    simp only [BinMap.get, BinMap.insert, List.count_nil, List.count_cons, zero_add]
    by_cases h : x = v <;> simp [h]
  | 0, _, v, x, .leaf xs, _ => by
    simp only [BinMap.get, BinMap.insert, List.count_cons]
    by_cases h : x = v <;> simp [h]
  | 0, _, _, _, .branch _ _, h => h.elim
  | d + 1, k, v, x, .empty, _ => by
    unfold BinMap.insert
    by_cases hk : (k % 2 == 0) = true
    · rw [if_pos hk]; simp only [BinMap.get, hk, ↓reduceIte]
      have h := count_get_insert_self d (k / 2) v x .empty (wf_empty d)
      simpa only [BinMap.get] using h
    · rw [if_neg hk]; simp only [BinMap.get, hk, Bool.false_eq_true, ↓reduceIte]
      have h := count_get_insert_self d (k / 2) v x .empty (wf_empty d)
      simpa only [BinMap.get] using h
  | _ + 1, _, _, _, .leaf _, h => h.elim
  | d + 1, k, v, x, .branch l r, ⟨hl, hr⟩ => by
    unfold BinMap.insert
    by_cases hk : (k % 2 == 0) = true
    · rw [if_pos hk]; simp only [BinMap.get, hk, ↓reduceIte]; exact count_get_insert_self d (k / 2) v x l hl
    · rw [if_neg hk]; simp only [BinMap.get, hk, Bool.false_eq_true, ↓reduceIte]; exact count_get_insert_self d (k / 2) v x r hr

private theorem BinMap.count_get_insert_mono {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (d k k' : Nat) (v x : α) (m : BinMap α), m.WF d →
      (m.get d k').count x ≤ ((m.insert d k v).get d k').count x
  | 0, _, _, _, _, .empty, _ => Nat.zero_le _
  | 0, _, _, v, x, .leaf xs, _ => by simp [BinMap.get, BinMap.insert, List.count_cons]
  | 0, _, _, _, _, .branch _ _, h => h.elim
  | d + 1, _, _, _, _, .empty, _ => by simp [BinMap.get]
  | _ + 1, _, _, _, _, .leaf _, h => h.elim
  | d + 1, k, k', v, x, .branch l r, ⟨hl, hr⟩ => by
    unfold BinMap.insert; split_ifs with hk
    · unfold BinMap.get; split_ifs with hk'
      · exact count_get_insert_mono d (k / 2) (k' / 2) v x l hl
      · exact Nat.le_refl _
    · unfold BinMap.get; split_ifs with hk'
      · exact Nat.le_refl _
      · exact count_get_insert_mono d (k / 2) (k' / 2) v x r hr

private theorem BinMap.ofList_wf {α : Type} (d : Nat) (keyFn : α → Nat) (xs : List α) :
    (BinMap.ofList d keyFn xs).WF d := by
  suffices ∀ (ys : List α) (m0 : BinMap α), m0.WF d →
      (ys.foldl (fun m v => m.insert d (keyFn v) v) m0).WF d from this xs .empty (wf_empty d)
  intro ys; induction ys with
  | nil => intro _ h; exact h
  | cons a ys ih => intro m0 hm0; exact ih _ (BinMap.insert_wf d (keyFn a) a m0 hm0)

private theorem BinMap.count_le_get_ofList {α : Type} [BEq α] [LawfulBEq α]
    (d : Nat) (keyFn : α → Nat) (xs : List α) (x : α) :
    xs.count x ≤ ((BinMap.ofList d keyFn xs).get d (keyFn x)).count x := by
  suffices ∀ (ys : List α) (m0 : BinMap α), m0.WF d →
      (m0.get d (keyFn x)).count x + ys.count x ≤
        ((ys.foldl (fun m v => m.insert d (keyFn v) v) m0).get d (keyFn x)).count x by
    have h := this xs .empty (wf_empty d)
    simpa [BinMap.ofList, BinMap.get] using h
  intro ys; induction ys with
  | nil => intro m0 _; simp
  | cons a ys ih =>
    intro m0 hm0
    simp only [List.foldl_cons, List.count_cons]
    have h1 := ih (m0.insert d (keyFn a) a) (BinMap.insert_wf d (keyFn a) a m0 hm0)
    by_cases hxa : x = a
    · subst hxa
      have h2 := BinMap.count_get_insert_self d (keyFn x) x x m0 hm0
      simp only [BEq.rfl, ↓reduceIte] at h2 ⊢
      omega
    · have h2 := BinMap.count_get_insert_mono d (keyFn a) (keyFn x) a x m0 hm0
      have hne : (a == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxa)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- O(N) `Nodup` check on `List Nat` using a depth-9 `BinMap` keyed by `(x / 1024) % 257`. -/
def fastNodup (xs : List Nat) : Bool :=
  BinMap.allLeaves1 (fun bs => decide bs.Nodup) (BinMap.ofList 9 (fun x => (x / 1024) % 257) xs)

private theorem fastNodup_nodup {xs : List Nat} (h : fastNodup xs = true) : xs.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro x
  by_cases h0 : xs.count x = 0
  · omega
  · have hpos : 0 < xs.count x := Nat.pos_of_ne_zero h0
    have hle := BinMap.count_le_get_ofList 9 (fun y => (y / 1024) % 257) xs x
    have hmem : x ∈ (BinMap.ofList 9 (fun y => (y / 1024) % 257) xs).get 9 ((x / 1024) % 257) :=
      List.count_pos_iff.mp (Nat.lt_of_lt_of_le hpos hle)
    have hgetEq : ∀ {α : Type} (d k : Nat) (m : BinMap α) (f : List α → Bool),
        m.WF d → BinMap.allLeaves1 f m = true → m.get d k ≠ [] → f (m.get d k) = true := by
      intro α d; induction d with
      | zero =>
        intro k m f hwf hall hne
        cases m with
        | empty => exact absurd rfl hne
        | leaf ys => exact hall
        | branch _ _ => exact hwf.elim
      | succ d ih =>
        intro k m f hwf hall hne
        cases m with
        | empty => exact absurd rfl hne
        | leaf _ => exact hwf.elim
        | branch l r =>
          simp only [BinMap.allLeaves1, Bool.and_eq_true] at hall
          simp only [BinMap.get] at hne ⊢
          split_ifs at hne ⊢
          · exact ih (k / 2) l f hwf.1 hall.1 hne
          · exact ih (k / 2) r f hwf.2 hall.2 hne
    have hgetNd : ((BinMap.ofList 9 (fun y => (y / 1024) % 257) xs).get 9 ((x / 1024) % 257)).Nodup :=
      of_decide_eq_true (hgetEq 9 ((x / 1024) % 257) _ _ (BinMap.ofList_wf 9 _ xs) h (List.ne_nil_of_mem hmem))
    exact Nat.le_trans hle (List.nodup_iff_count_le_one.mp hgetNd x)

private theorem BinMap.mem_get_insert_self {α : Type} :
    ∀ (d k : Nat) (v : α) (m : BinMap α), m.WF d → v ∈ (m.insert d k v).get d k
  | 0, _, _, .empty, _ => by simp [BinMap.insert, BinMap.get]
  | 0, _, _, .leaf _, _ => by simp [BinMap.insert, BinMap.get]
  | 0, _, _, .branch _ _, h => h.elim
  | d + 1, k, v, .empty, _ => by
    unfold BinMap.insert; split_ifs with h
    · simp only [BinMap.get, h, ↓reduceIte]; exact mem_get_insert_self d (k / 2) v .empty (wf_empty d)
    · simp only [BinMap.get, h, ↓reduceIte]; exact mem_get_insert_self d (k / 2) v .empty (wf_empty d)
  | _ + 1, _, _, .leaf _, h => h.elim
  | d + 1, k, v, .branch l r, ⟨hl, hr⟩ => by
    unfold BinMap.insert; split_ifs with h
    · simp only [BinMap.get, h, ↓reduceIte]; exact mem_get_insert_self d (k / 2) v l hl
    · simp only [BinMap.get, h, ↓reduceIte]; exact mem_get_insert_self d (k / 2) v r hr

private theorem BinMap.mem_get_insert_mono {α : Type} :
    ∀ (d k k' : Nat) (v x : α) (m : BinMap α),
      m.WF d → x ∈ m.get d k' → x ∈ (m.insert d k v).get d k'
  | 0, _, _, _, _, .empty, _, hx => by simp [BinMap.get] at hx
  | 0, _, _, v, x, .leaf xs, _, hx => by simp [BinMap.insert, BinMap.get, List.mem_cons]; exact Or.inr hx
  | 0, _, _, _, _, .branch _ _, h, _ => h.elim
  | d + 1, _, _, _, _, .empty, _, hx => by simp [BinMap.get] at hx
  | _ + 1, _, _, _, _, .leaf _, h, _ => h.elim
  | d + 1, k, k', v, x, .branch l r, ⟨hl, hr⟩, hx => by
    unfold BinMap.get at hx
    unfold BinMap.insert; split_ifs with hk
    · unfold BinMap.get; split_ifs with hk'
      · rw [if_pos hk'] at hx; exact mem_get_insert_mono d (k / 2) (k' / 2) v x l hl hx
      · rw [if_neg hk'] at hx; exact hx
    · unfold BinMap.get; split_ifs with hk'
      · rw [if_pos hk'] at hx; exact hx
      · rw [if_neg hk'] at hx; exact mem_get_insert_mono d (k / 2) (k' / 2) v x r hr hx

private theorem BinMap.ofList_spec {α : Type} (d : Nat) (keyFn : α → Nat) (xs : List α) :
    (BinMap.ofList d keyFn xs).WF d ∧
    ∀ x ∈ xs, x ∈ (BinMap.ofList d keyFn xs).get d (keyFn x) := by
  suffices ∀ (ys : List α) (m0 : BinMap α), m0.WF d →
      let m := ys.foldl (fun m v => m.insert d (keyFn v) v) m0
      m.WF d ∧ (∀ k y, y ∈ m0.get d k → y ∈ m.get d k) ∧ (∀ x ∈ ys, x ∈ m.get d (keyFn x)) by
    have h := this xs .empty (wf_empty d)
    exact ⟨h.1, h.2.2⟩
  intro ys; induction ys with
  | nil => intro m0 hm0; exact ⟨hm0, fun _ _ h => h, fun _ h => by cases h⟩
  | cons a ys ih =>
    intro m0 hm0
    simp only [List.foldl_cons]
    have hwf1 := BinMap.insert_wf d (keyFn a) a m0 hm0
    obtain ⟨hwf, hmono, hmem⟩ := ih (m0.insert d (keyFn a) a) hwf1
    refine ⟨hwf, fun k y hy => hmono k y (BinMap.mem_get_insert_mono d (keyFn a) k a y m0 hm0 hy), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hys
    · exact hmono (keyFn x) x (BinMap.mem_get_insert_self d (keyFn x) x m0 hm0)
    · exact hmem x hys

/-- Modular congruence helper: if `S ∣ aQ` and `S ∣ aJ` (`S > 0`), then `num.eval q j % S = num.aC % S`. -/
private theorem Aff.eval_emod_eq_aC_emod {num : Aff} {S : ℤ}
    (hqDiv : num.aQ % S = 0) (hjDiv : num.aJ % S = 0) (q j : Nat) :
    num.eval q j % S = num.aC % S := by
  obtain ⟨kQ, hkQ⟩ := Int.dvd_of_emod_eq_zero hqDiv
  obtain ⟨kJ, hkJ⟩ := Int.dvd_of_emod_eq_zero hjDiv
  have heq : num.eval q j = num.aC + S * (kQ * ↑q + kJ * ↑j) := by
    unfold Aff.eval; rw [hkQ, hkJ]; ring
  rw [heq, Int.add_mul_emod_self_left]

/-- O(N) grouped + mod-`S` bucketed check that every producer site `(id, num₁, r₁, tQ₁, tC₁) ∈ ps`
and consumer site `(id, num₂, r₂, tQ₂, tC₂) ∈ cs` with matching `id` satisfy `checkPhaseRankLt`. -/
def checkPhaseSitePairs (ps cs : List (Nat × Aff × Aff × Nat × ℤ)) : Bool :=
  let checkOne (p c : Nat × Aff × Aff × Nat × ℤ) : Bool :=
    if p.1 == c.1 then
      Aff.checkPhaseRankLt p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
    else true
  let checkBucket (psB csB : List (Nat × Aff × Aff × Nat × ℤ)) : Bool :=
    let gNat := (psB ++ csB).foldl (fun acc s =>
      Aff.fastGcd (Aff.fastGcd acc s.2.1.aQ.natAbs) s.2.1.aJ.natAbs) 0
    if gNat > 1 then
      let S : ℤ := (gNat : ℤ)
      let divOk (s : Nat × Aff × Aff × Nat × ℤ) : Bool :=
        s.2.1.aQ % S == 0 && s.2.1.aJ % S == 0
      if psB.all divOk && csB.all divOk then
        let remKey (s : Nat × Aff × Aff × Nat × ℤ) : Nat := (s.2.1.aC % S).toNat % 257
        let pR := BinMap.ofListDedup 9 remKey psB
        let cR := BinMap.ofListDedup 9 remKey csB
        BinMap.allLeaves (fun xs ys => xs.all fun p => ys.all fun c => checkOne p c) pR cR
      else psB.all fun p => csB.all fun c => checkOne p c
    else psB.all fun p => csB.all fun c => checkOne p c
  let pByObj := BinMap.ofList 9 (fun s => s.1 % 257) ps
  let cByObj := BinMap.ofList 9 (fun s => s.1 % 257) cs
  BinMap.allLeaves checkBucket pByObj cByObj

private theorem checkPhaseSitePairs_sound {ps cs : List (Nat × Aff × Aff × Nat × ℤ)}
    (h : checkPhaseSitePairs ps cs = true)
    {id : Nat} {num₁ r₁ num₂ r₂ : Aff} {tQ₁ tQ₂ : Nat} {tC₁ tC₂ : ℤ}
    (hp : (id, num₁, r₁, tQ₁, tC₁) ∈ ps) (hc : (id, num₂, r₂, tQ₂, tC₂) ∈ cs)
    {q j₁ j₂ : Nat} (hq : 1 ≤ q)
    (hj₁ : (j₁ : ℤ) < (tQ₁ : ℤ) * (q : ℤ) + tC₁)
    (hj₂ : (j₂ : ℤ) < (tQ₂ : ℤ) * (q : ℤ) + tC₂)
    (heq : num₁.eval q j₁ = num₂.eval q j₂) :
    r₁.eval q j₁ < r₂.eval q j₂ := by
  unfold checkPhaseSitePairs at h
  dsimp only at h
  set p := (id, num₁, r₁, tQ₁, tC₁)
  set c := (id, num₂, r₂, tQ₂, tC₂)
  have ⟨hwp, hmp⟩ := BinMap.ofList_spec 9 (fun s : Nat × Aff × Aff × Nat × ℤ => s.1 % 257) ps
  have ⟨hwc, hmc⟩ := BinMap.ofList_spec 9 (fun s : Nat × Aff × Aff × Nat × ℤ => s.1 % 257) cs
  obtain ⟨psB, csB, hpB, hcB, hbk⟩ :=
    BinMap.allLeaves_sound 9 (id % 257) _ _ p c hwp hwc h (hmp p hp) (hmc c hc)
  have hcheckOne : (if p.1 == c.1 then
      Aff.checkPhaseRankLt p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
        c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 else true) = true := by
    set gNat : Nat := (psB ++ csB).foldl (fun acc s =>
      Aff.fastGcd (Aff.fastGcd acc s.2.1.aQ.natAbs) s.2.1.aJ.natAbs) 0
    by_cases hg : gNat > 1
    · rw [if_pos hg] at hbk
      set S : ℤ := (gNat : ℤ)
      by_cases hdiv : (psB.all (fun s => s.2.1.aQ % S == 0 && s.2.1.aJ % S == 0) &&
                       csB.all (fun s => s.2.1.aQ % S == 0 && s.2.1.aJ % S == 0)) = true
      · rw [if_pos hdiv] at hbk
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hdiv
        have hpD := hdiv.1 p hpB
        have hcD := hdiv.2 c hcB
        have hmod1 := Aff.eval_emod_eq_aC_emod hpD.1 hpD.2 q j₁
        have hmod2 := Aff.eval_emod_eq_aC_emod hcD.1 hcD.2 q j₂
        have hremEq : p.2.1.aC % S = c.2.1.aC % S := by
          calc p.2.1.aC % S = num₁.eval q j₁ % S := hmod1.symm
            _ = num₂.eval q j₂ % S := by rw [heq]
            _ = c.2.1.aC % S := hmod2
        have hkeyEq : (p.2.1.aC % S).toNat % 257 = (c.2.1.aC % S).toNat % 257 := by rw [hremEq]
        have ⟨hwpR, hmpR⟩ := BinMap.ofListDedup_spec 9 (fun s : Nat × Aff × Aff × Nat × ℤ => (s.2.1.aC % S).toNat % 257) psB
        have ⟨hwcR, hmcR⟩ := BinMap.ofListDedup_spec 9 (fun s : Nat × Aff × Aff × Nat × ℤ => (s.2.1.aC % S).toNat % 257) csB
        obtain ⟨xs, ys, hpx, hcy, hall⟩ :=
          BinMap.allLeaves_sound 9 ((p.2.1.aC % S).toNat % 257) _ _ p c hwpR hwcR hbk
            (hmpR p hpB) (by rw [hkeyEq]; exact hmcR c hcB)
        exact List.all_eq_true.mp (List.all_eq_true.mp hall p hpx) c hcy
      · rw [if_neg hdiv] at hbk
        exact List.all_eq_true.mp (List.all_eq_true.mp hbk p hpB) c hcB
    · rw [if_neg hg] at hbk
      exact List.all_eq_true.mp (List.all_eq_true.mp hbk p hpB) c hcB
  simp only [p, c, BEq.rfl, ↓reduceIte] at hcheckOne
  exact Aff.checkPhaseRankLt_sound hcheckOne hq hj₁ hj₂ heq

/-- Decidable check that `AS.groups` cleanly partitions `0 .. AS.ntid - 1` (`ntid ≤ 1024`)
and every optional loop has `trips(q) ≥ 1` for all `q ≥ 1` and a non-empty body. -/
def AffSpec.checkPartition (AS : AffSpec) : Bool :=
  AS.ntid ≤ 1024 &&
  AS.groups.all (fun g =>
    match g.loop? with
    | none => true
    | some lp => !lp.body.isEmpty && Aff.leQ (Aff.const 1) ⟨lp.tQ, 0, lp.tC⟩) &&
  (AS.groups.flatMap (·.threads) == List.range AS.ntid ||
   AS.groups.foldl (fun acc g => mergeSorted acc g.threads) [] == List.range AS.ntid ||
   (AS.groups.all (fun g => g.threads.Nodup && g.threads.all (· < AS.ntid)) &&
    (List.range AS.ntid).all fun t =>
      (AS.groups.filter (fun g => g.threads.contains t)).length == 1))

/-- Lookup the `AffOp` referenced by `(gi, sec, oi)`. -/
def AffSpec.opAt? (AS : AffSpec) (gi sec oi : Nat) : Option AffOp :=
  match AS.groups[gi]? with
  | none => none
  | some g =>
    if sec == 0 then g.pre[oi]?
    else if sec == 1 then g.loop?.bind (·.body[oi]?)
    else g.post[oi]?

/-- Trip count of section `sec` (`0 = pre, 1 = loop, 2 = post`) in group `g` at `q`. -/
def AffGroup.secTrips (g : AffGroup) (sec q : Nat) : Nat :=
  if sec == 1 then
    match g.loop? with
    | none => 0
    | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat
  else 1

/-- Affine `(tQ, tC)` domain of section `sec` in group `g`. -/
def AffGroup.secDom (g : AffGroup) (sec : Nat) : Nat × ℤ :=
  if sec == 1 then
    match g.loop? with
    | none => (0, 0)
    | some lp => (lp.tQ, lp.tC)
  else (0, 1)

/-- Operations list of section `sec` (`0 = pre`, `1 = loop body`, `2 = post`) in group `g`. -/
def AffGroup.secOps (g : AffGroup) (sec : Nat) : List AffOp :=
  if sec == 0 then g.pre
  else if sec == 1 then
    match g.loop? with
    | none => []
    | some lp => lp.body
  else g.post

/-- Integer rank of an `AffOrigin` at `q ≥ 1`: CTA ops get `rank`, copyWait gets `rank + 1`,
copyDone gets `rank + 2`. -/
def AffSpec.originRank (AS : AffSpec) (q : Nat) : AffOrigin → Nat
  | .ctaPre gi _ oi =>
    match AS.opAt? gi 0 oi with
    | some op => (op.rankOf.eval q 0).toNat
    | none => 0
  | .ctaLoop gi _ j oi =>
    match AS.opAt? gi 1 oi with
    | some op => (op.rankOf.eval q j).toNat
    | none => 0
  | .ctaPost gi _ oi =>
    match AS.opAt? gi 2 oi with
    | some op => (op.rankOf.eval q 0).toNat
    | none => 0
  | .copyWait gi _ sec j oi =>
    match AS.opAt? gi sec oi with
    | some op => (op.rankOf.eval q j).toNat + 1
    | none => 0
  | .copyDone gi _ sec j oi =>
    match AS.opAt? gi sec oi with
    | some op => (op.rankOf.eval q j).toNat + 2
    | none => 0

/-- Helper: every element of `evalAffOpsWithOrigin` comes from an in-bounds `ops[oi]? = some op`. -/
private theorem evalAffOpsWithOrigin_cta_getElem? (gi t q sec j : Nat) (ops : List AffOp) (oi : Nat) :
    (evalAffOpsWithOrigin gi t q sec j ops).1[oi]? =
      (ops[oi]?).map fun op =>
        (if sec == 0 then AffOrigin.ctaPre gi t oi
         else if sec == 1 then AffOrigin.ctaLoop gi t j oi
         else AffOrigin.ctaPost gi t oi, (op.evalAct t q j).1) := by
  unfold evalAffOpsWithOrigin
  rw [List.getElem?_map, List.getElem?_zipIdx]
  cases h : ops[oi]? <;> simp

private theorem evalAffOpsWithOrigin_copy_mem {gi t q sec j : Nat} {ops : List AffOp}
    {cp : List (AffOrigin × SyncAct × ℤ)}
    (hmem : cp ∈ (evalAffOpsWithOrigin gi t q sec j ops).2) :
    ∃ oi o slotBase slotStep bytes num r,
      ops[oi]? = some (.tmaCopy o slotBase slotStep bytes num r) ∧
      cp = [(AffOrigin.copyWait gi t sec j oi, .waitParity (copyObjId (2 * (slotBase + t + slotStep * j))) 0, 0),
            (AffOrigin.copyDone gi t sec j oi, .contrib o bytes, num.eval q j)] := by
  unfold evalAffOpsWithOrigin at hmem
  obtain ⟨⟨op, oi⟩, hmZip, hfm⟩ := List.mem_filterMap.mp hmem
  have hget : ops[oi]? = some op := by
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hmZip
    simp only [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hkz
    simp only [Nat.zero_add, Prod.mk.injEq] at hkz
    rcases hkz with ⟨rfl, rfl⟩
    exact List.getElem?_eq_getElem hk
  cases op with
  | tmaCopy o sb ss byts num r =>
    simp only [Option.some.injEq] at hfm
    exact ⟨oi, o, sb, ss, byts, num, r, hget, hfm.symm⟩
  | _ => cases hfm

private theorem foldl_append_orig_cta (gi t q : Nat) (body : List AffOp) (n : Nat) :
    let r := (List.range n).foldl (init := ([], [])) fun (aa, cc) j =>
      let (ba, bc) := evalAffOpsWithOrigin gi t q 1 j body
      (aa ++ ba, cc ++ bc)
    r.1 = (List.range n).flatMap (fun j => (evalAffOpsWithOrigin gi t q 1 j body).1) ∧
    r.2 = (List.range n).flatMap (fun j => (evalAffOpsWithOrigin gi t q 1 j body).2) := by
  suffices ∀ (js : List Nat) (a0 : List (AffOrigin × SyncAct × ℤ))
      (c0 : List (List (AffOrigin × SyncAct × ℤ))),
      let r := js.foldl (init := (a0, c0)) fun (aa, cc) j =>
        let (ba, bc) := evalAffOpsWithOrigin gi t q 1 j body
        (aa ++ ba, cc ++ bc)
      r.1 = a0 ++ js.flatMap (fun j => (evalAffOpsWithOrigin gi t q 1 j body).1) ∧
      r.2 = c0 ++ js.flatMap (fun j => (evalAffOpsWithOrigin gi t q 1 j body).2) by
    simpa using this (List.range n) [] []
  intro js
  induction js with
  | nil => intro a0 c0; simp
  | cons j js ih =>
    intro a0 c0
    dsimp only [List.foldl_cons, List.flatMap_cons]
    obtain ⟨h1, h2⟩ := ih (a0 ++ (evalAffOpsWithOrigin gi t q 1 j body).1)
                         (c0 ++ (evalAffOpsWithOrigin gi t q 1 j body).2)
    exact ⟨by simpa [List.flatMap_cons, List.append_assoc] using h1,
           by simpa [List.flatMap_cons, List.append_assoc] using h2⟩

private theorem flatMap_range_getElem? {α : Type} (n L : Nat) (f : Nat → List α)
    (hL : 0 < L) (hlen : ∀ j, (f j).length = L) (idx : Nat) :
    ((List.range n).flatMap f)[idx]? =
      if idx / L < n then (f (idx / L))[idx % L]? else none := by
  induction n generalizing idx with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlenM : ((List.range m).flatMap f).length = m * L := by
      rw [List.length_flatMap]
      have : (List.range m).map (fun j => (f j).length) = List.replicate m L := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp [hlen]
      rw [this, List.sum_replicate, smul_eq_mul]
    by_cases hlt : idx < m * L
    · rw [List.getElem?_append_left (by omega), ih]
      have hdiv : idx / L < m := (Nat.div_lt_iff_lt_mul hL).mpr hlt
      have hdivS : idx / L < m + 1 := by omega
      simp [hdiv, hdivS]
    · rw [List.getElem?_append_right (by omega), hlenM]
      by_cases hlt2 : idx < (m + 1) * L
      · have hdiv : idx / L = m := by
          have h1 : m ≤ idx / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
          have h2 : idx / L < m + 1 := (Nat.div_lt_iff_lt_mul hL).mpr hlt2
          omega
        have hmod : idx - m * L = idx % L := by
          have := Nat.div_add_mod idx L
          have hmul : L * m = m * L := Nat.mul_comm L m
          rw [hdiv] at this; omega
        rw [hdiv, hmod]; simp
      · have hdiv : ¬ (idx / L < m + 1) := by
          intro hc; have := (Nat.div_lt_iff_lt_mul hL).mp hc; omega
        have hge : (f m).length ≤ idx - m * L := by
          rw [hlen]; have hmul : (m + 1) * L = m * L + L := Nat.succ_mul m L; omega
        rw [List.getElem?_eq_none hge]; simp [hdiv]

/-- Look up the exact `AffOrigin`, `SyncAct`, and `num` of a CTA action at index `idx` in `g.evalThreadOrig`. -/
private theorem evalThreadOrig_cta_getElem? {gi t q : Nat} {g : AffGroup}
    (hbody : ∀ lp, g.loop? = some lp → 0 < lp.body.length) {idx : Nat}
    {orig : AffOrigin} {act : SyncAct} {num : ℤ}
    (hget : (g.evalThreadOrig gi t q).1[idx]? = some (orig, act, num)) :
    (idx < g.pre.length ∧ ∃ op, g.pre[idx]? = some op ∧
      orig = .ctaPre gi t idx ∧ (act, num) = (op.evalAct t q 0).1) ∨
    (∃ lp j oi, g.loop? = some lp ∧
      j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length ∧
      idx = g.pre.length + j * lp.body.length + oi ∧
      ∃ op, lp.body[oi]? = some op ∧
      orig = .ctaLoop gi t j oi ∧ (act, num) = (op.evalAct t q j).1) ∨
    (∃ oi, idx = g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi ∧
      oi < g.post.length ∧ ∃ op, g.post[oi]? = some op ∧
      orig = .ctaPost gi t oi ∧ (act, num) = (op.evalAct t q 0).1) := by
  unfold AffGroup.evalThreadOrig at hget
  dsimp only at hget
  have hlenPre : (evalAffOpsWithOrigin gi t q 0 0 g.pre).1.length = g.pre.length := by
    simp [evalAffOpsWithOrigin]
  have hlenPost : (evalAffOpsWithOrigin gi t q 2 0 g.post).1.length = g.post.length := by
    simp [evalAffOpsWithOrigin]
  by_cases h1 : idx < g.pre.length
  · left
    rw [List.append_assoc, List.getElem?_append_left (by omega)] at hget
    rw [evalAffOpsWithOrigin_cta_getElem?] at hget
    cases hop : g.pre[idx]? with
    | none => rw [hop] at hget; cases hget
    | some op =>
      rw [hop] at hget; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
      exact ⟨h1, op, rfl, hget.1.symm, hget.2.symm⟩
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hlenPre] at hget
    cases hlp : g.loop? with
    | none =>
      right; right
      rw [hlp] at hget; dsimp only at hget
      rw [List.nil_append, evalAffOpsWithOrigin_cta_getElem?] at hget
      cases hop : g.post[idx - g.pre.length]? with
      | none => rw [hop] at hget; cases hget
      | some op =>
        rw [hop] at hget; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
        have hltPost : idx - g.pre.length < g.post.length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hop; cases hop
        exact ⟨idx - g.pre.length, by dsimp only; omega, hltPost, op, hop, hget.1.symm, hget.2.symm⟩
    | some lp =>
      rw [hlp] at hget; dsimp only at hget
      have hfl := (foldl_append_orig_cta gi t q lp.body (lp.tQ * (q : ℤ) + lp.tC).toNat).1
      rw [hfl] at hget
      set nT := (lp.tQ * (q : ℤ) + lp.tC).toNat
      set L := lp.body.length
      have hLpos : 0 < L := hbody lp hlp
      have hlenBody : ∀ j, (evalAffOpsWithOrigin gi t q 1 j lp.body).1.length = L := by
        intro j; simp [evalAffOpsWithOrigin, L]
      have hlenLp : ((List.range nT).flatMap (fun j => (evalAffOpsWithOrigin gi t q 1 j lp.body).1)).length = nT * L := by
        rw [List.length_flatMap]
        have : (List.range nT).map (fun j => (evalAffOpsWithOrigin gi t q 1 j lp.body).1.length) = List.replicate nT L := by
          apply List.ext_getElem (by simp)
          intro i hi _; simp [hlenBody]
        rw [this, List.sum_replicate, smul_eq_mul]
      by_cases h2 : idx - g.pre.length < nT * L
      · right; left
        rw [List.getElem?_append_left (by omega)] at hget
        rw [flatMap_range_getElem? nT L _ hLpos hlenBody] at hget
        have hdiv : (idx - g.pre.length) / L < nT := (Nat.div_lt_iff_lt_mul hLpos).mpr h2
        simp only [hdiv, ↓reduceIte, evalAffOpsWithOrigin_cta_getElem?] at hget
        set j := (idx - g.pre.length) / L
        set oi := (idx - g.pre.length) % L
        have hoiLt : oi < L := Nat.mod_lt _ hLpos
        have hidxEq : idx = g.pre.length + j * L + oi := by
          have hdm := Nat.div_add_mod (idx - g.pre.length) L
          have hmul : L * j = j * L := Nat.mul_comm L j
          dsimp only [j, oi] at hmul ⊢; omega
        cases hop : lp.body[oi]? with
        | none => rw [hop] at hget; cases hget
        | some op =>
          rw [hop] at hget; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
          exact ⟨lp, j, oi, rfl, hdiv, hoiLt, hidxEq, op, hop, hget.1.symm, hget.2.symm⟩
      · right; right
        rw [List.getElem?_append_right (by omega), hlenLp, evalAffOpsWithOrigin_cta_getElem?] at hget
        set oi := idx - g.pre.length - nT * L
        cases hop : g.post[oi]? with
        | none => rw [hop] at hget; cases hget
        | some op =>
          rw [hop] at hget; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
          have hltPost : oi < g.post.length := by
            by_contra hc; rw [List.getElem?_eq_none (by omega)] at hop; cases hop
          exact ⟨oi, by dsimp only [oi, nT, L] at h2 ⊢; omega, hltPost, op, hop, hget.1.symm, hget.2.symm⟩

/-- Look up the exact `AffOrigin`, `SyncAct`, and `num` of a copy thread in `g.evalThreadOrig`. -/
private theorem evalThreadOrig_copy_mem {gi t q : Nat} {g : AffGroup}
    {cp : List (AffOrigin × SyncAct × ℤ)}
    (hmem : cp ∈ (g.evalThreadOrig gi t q).2) :
    ∃ sec j oi o slotBase slotStep bytes num r,
      sec < 3 ∧
      (sec = 0 → j = 0 ∧ g.pre[oi]? = some (.tmaCopy o slotBase slotStep bytes num r)) ∧
      (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧
        lp.body[oi]? = some (.tmaCopy o slotBase slotStep bytes num r)) ∧
      (sec = 2 → j = 0 ∧ g.post[oi]? = some (.tmaCopy o slotBase slotStep bytes num r)) ∧
      cp = [(AffOrigin.copyWait gi t sec j oi, .waitParity (copyObjId (2 * (slotBase + t + slotStep * j))) 0, 0),
            (AffOrigin.copyDone gi t sec j oi, .contrib o bytes, num.eval q j)] := by
  unfold AffGroup.evalThreadOrig at hmem
  dsimp only at hmem
  rcases List.mem_append.mp hmem with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨oi, o, sb, ss, byts, num, r, hget, hcp⟩ := evalAffOpsWithOrigin_copy_mem h1
      exact ⟨0, 0, oi, o, sb, ss, byts, num, r, by omega, fun _ => ⟨rfl, hget⟩,
        fun h => absurd h (by omega), fun h => absurd h (by omega), hcp⟩
    · cases hlp : g.loop? with
      | none => rw [hlp] at h2; cases h2
      | some lp =>
        rw [hlp] at h2; dsimp only at h2
        rw [(foldl_append_orig_cta gi t q lp.body (lp.tQ * (q : ℤ) + lp.tC).toNat).2] at h2
        obtain ⟨j, hjMem, hcpMem⟩ := List.mem_flatMap.mp h2
        have hjLt : j < (lp.tQ * (q : ℤ) + lp.tC).toNat := List.mem_range.mp hjMem
        obtain ⟨oi, o, sb, ss, byts, num, r, hget, hcp⟩ := evalAffOpsWithOrigin_copy_mem hcpMem
        exact ⟨1, j, oi, o, sb, ss, byts, num, r, by omega, fun h => absurd h (by omega),
          fun _ => ⟨lp, rfl, hjLt, hget⟩, fun h => absurd h (by omega), hcp⟩
  · obtain ⟨oi, o, sb, ss, byts, num, r, hget, hcp⟩ := evalAffOpsWithOrigin_copy_mem h3
    exact ⟨2, 0, oi, o, sb, ss, byts, num, r, by omega, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun _ => ⟨rfl, hget⟩, hcp⟩

/-- Helper: check `AffOp` parity and monotonicity of `waitParity`, and immediate preceding `contrib` for `waitRound`. -/
private def checkAffOpsWellNumbered (preOps : List AffOp) (loop? : Option AffLoop)
    (sec : Nat) (ops : List AffOp) : Bool :=
  let (tQ, tC) : Nat × ℤ :=
    if sec == 1 then
      match loop? with | some lp => (lp.tQ, lp.tC) | none => (0, 1)
    else (0, 1)
  (ops.zipIdx).all fun (op, oi) =>
    match op with
    | .waitRound o num _ =>
      if oi == 0 then false
      else match ops[oi - 1]? with
        | some (.contrib o' _ num' _) => o' == o && num' == num
        | _ => false
    | .waitParity o _ num _ =>
      (if sec == 0 then
        Aff.leQ num (Aff.const 0) ||
        (ops.take oi).any fun
          | .waitParity o' _ num' _ => o' == o && Aff.leQ num (num'.add (Aff.const 1))
          | _ => false
      else if sec == 1 then
        -- Must hold for `j = 0` AND for `j ≥ 1` (`0 ≤ j - 1` i.e. `1 ≤ j < tQ * q + tC`)
        let okJ0 :=
          Aff.leQ num.atJ0 (Aff.const 0) ||
          (ops.take oi).any (fun
            | .waitParity o' _ num' _ => o' == o && Aff.leQ num.atJ0 (num'.atJ0.add (Aff.const 1))
            | _ => false) ||
          preOps.any (fun
            | .waitParity o' _ num' _ => o' == o && Aff.leQ num.atJ0 (num'.add (Aff.const 1))
            | _ => false)
        let okJPos :=
          -- Either `num ≤ 0` for `1 ≤ j < T`, or earlier in same iter, or in iter `j - 1`!
          Aff.leOn (num.shiftJ 1) (Aff.const 0) tQ (tC - 1) ||
          (ops.take oi).any (fun
            | .waitParity o' _ num' _ =>
              o' == o && Aff.leOn (num.shiftJ 1) ((num'.shiftJ 1).add (Aff.const 1)) tQ (tC - 1)
            | _ => false) ||
          ops.any (fun
            | .waitParity o' _ num' _ =>
              o' == o && Aff.leOn (num.shiftJ 1) (num'.add (Aff.const 1)) tQ (tC - 1)
            | _ => false)
        okJ0 && okJPos
      else
        Aff.leQ num (Aff.const 0) ||
        (ops.take oi).any (fun
          | .waitParity o' _ num' _ => o' == o && Aff.leQ num (num'.add (Aff.const 1))
          | _ => false) ||
        (match loop? with
         | none => false
         | some lp =>
           lp.body.any fun
             | .waitParity o' _ num' _ =>
               let atLast : Aff := ⟨num'.aQ + num'.aJ * (lp.tQ : ℤ), 0, num'.aC + num'.aJ * (lp.tC - 1)⟩
               o' == o && Aff.leQ num (atLast.add (Aff.const 1))
             | _ => false) ||
        preOps.any (fun
          | .waitParity o' _ num' _ => o' == o && Aff.leQ num (num'.add (Aff.const 1))
          | _ => false))
    | _ => true

/-- Build a depth-9 `BinMap` of `(o, num)` for all `.waitParity o _ num _` in `ops`, keyed by `o % 257`. -/
def buildWaitParityMap (ops : List AffOp) : BinMap (Nat × Aff) :=
  BinMap.ofList 9 (fun p => p.1 % 257) (ops.filterMap fun
    | .waitParity o _ num _ => some (o, num)
    | _ => none)

private theorem buildWaitParityMap_mem {ops : List AffOp} {k o : Nat} {num : Aff}
    (h : (o, num) ∈ (buildWaitParityMap ops).get 9 k) :
    ∃ p r, AffOp.waitParity o p num r ∈ ops := by
  have hm := BinMap.mem_of_mem_get_ofList 9 _ _ k _ h
  obtain ⟨op, hop, hfm⟩ := List.mem_filterMap.mp hm
  cases op with
  | waitParity o' p' num' r' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hfm
    obtain ⟨rfl, rfl⟩ := hfm
    exact ⟨p', r', hop⟩
  | _ => cases hfm

private def mkSecDom (loop? : Option AffLoop) (sec : Nat) : Nat × ℤ :=
  if sec == 1 then
    match loop? with | some lp => (lp.tQ, lp.tC) | none => (0, 1)
  else (0, 1)

private def mkLpWaitMap (loop? : Option AffLoop) (sec : Nat) (ops : List AffOp) : BinMap (Nat × Aff) :=
  if sec == 1 then buildWaitParityMap ops
  else if sec == 2 then
    match loop? with | none => .empty | some lp => buildWaitParityMap lp.body
  else .empty

/-- O(N) `BinMap`-indexed version of `checkAffOpsWellNumbered` (avoids O(N²) `(ops.take oi).any`
and O(N) `ops[oi - 1]?` list indexing). -/
private def checkAffOpsWellNumberedFast (preOps : List AffOp) (loop? : Option AffLoop)
    (sec : Nat) (ops : List AffOp) : Bool :=
  let (tQ, tC) : Nat × ℤ := mkSecDom loop? sec
  let preMap : BinMap (Nat × Aff) := if sec == 0 then .empty else buildWaitParityMap preOps
  let lpMap : BinMap (Nat × Aff) := mkLpWaitMap loop? sec ops
  let rec go (prev : Option AffOp) (seen : BinMap (Nat × Aff)) : List AffOp → Bool
    | [] => true
    | op :: rest =>
      let ok : Bool :=
        match op with
        | .waitRound o num _ =>
          match prev with
          | some (.contrib o' _ num' _) => o' == o && num' == num
          | _ => false
        | .waitParity o _ num _ =>
          let seenB := seen.get 9 (o % 257)
          if sec == 0 then
            Aff.leQ num (Aff.const 0) ||
            seenB.any (fun (o', num') => o' == o && Aff.leQ num (num'.add (Aff.const 1)))
          else if sec == 1 then
            let okJ0 :=
              Aff.leQ num.atJ0 (Aff.const 0) ||
              seenB.any (fun (o', num') => o' == o && Aff.leQ num.atJ0 (num'.atJ0.add (Aff.const 1))) ||
              (preMap.get 9 (o % 257)).any (fun (o', num') => o' == o && Aff.leQ num.atJ0 (num'.add (Aff.const 1)))
            let okJPos :=
              Aff.leOn (num.shiftJ 1) (Aff.const 0) tQ (tC - 1) ||
              seenB.any (fun (o', num') =>
                o' == o && Aff.leOn (num.shiftJ 1) ((num'.shiftJ 1).add (Aff.const 1)) tQ (tC - 1)) ||
              (lpMap.get 9 (o % 257)).any (fun (o', num') =>
                o' == o && Aff.leOn (num.shiftJ 1) (num'.add (Aff.const 1)) tQ (tC - 1))
            okJ0 && okJPos
          else
            Aff.leQ num (Aff.const 0) ||
            seenB.any (fun (o', num') => o' == o && Aff.leQ num (num'.add (Aff.const 1))) ||
            (match loop? with
             | none => false
             | some lp =>
               (lpMap.get 9 (o % 257)).any fun (o', num') =>
                 let atLast : Aff := ⟨num'.aQ + num'.aJ * (lp.tQ : ℤ), 0, num'.aC + num'.aJ * (lp.tC - 1)⟩
                 o' == o && Aff.leQ num (atLast.add (Aff.const 1))) ||
            (preMap.get 9 (o % 257)).any (fun (o', num') => o' == o && Aff.leQ num (num'.add (Aff.const 1)))
        | _ => true
      let seen' := match op with
        | .waitParity o _ num _ => seen.insert 9 (o % 257) (o, num)
        | _ => seen
      ok && go (some op) seen' rest
  go none .empty ops

private theorem checkAffOpsWellNumberedFast_implies {preOps : List AffOp} {loop? : Option AffLoop}
    {sec : Nat} {ops : List AffOp} :
    checkAffOpsWellNumberedFast preOps loop? sec ops = true →
    checkAffOpsWellNumbered preOps loop? sec ops = true := by
  let tQ : Nat := (mkSecDom loop? sec).1
  let tC : ℤ := (mkSecDom loop? sec).2
  let preMap : BinMap (Nat × Aff) := if sec == 0 then .empty else buildWaitParityMap preOps
  let lpMap : BinMap (Nat × Aff) := mkLpWaitMap loop? sec ops
  have hgo : ∀ (pfx rest : List AffOp) (prev : Option AffOp) (seen : BinMap (Nat × Aff)),
      ops = pfx ++ rest →
      (pfx = [] → prev = none) →
      (∀ p, prev = some p → pfx.length > 0 ∧ ops[pfx.length - 1]? = some p) →
      seen.WF 9 →
      (∀ k o num, (o, num) ∈ seen.get 9 k → ∃ p r, AffOp.waitParity o p num r ∈ pfx) →
      checkAffOpsWellNumberedFast.go loop? sec tQ tC preMap lpMap prev seen rest = true →
      ∀ (op : AffOp) (oi : Nat), (op, oi) ∈ rest.zipIdx pfx.length →
        (match op with
        | .waitRound o num _ =>
          if oi == 0 then false
          else match ops[oi - 1]? with
            | some (.contrib o' _ num' _) => o' == o && num' == num
            | _ => false
        | .waitParity o _ num _ =>
          (if sec == 0 then
            Aff.leQ num (Aff.const 0) ||
            (ops.take oi).any fun
              | .waitParity o' _ num' _ => o' == o && Aff.leQ num (num'.add (Aff.const 1))
              | _ => false
          else if sec == 1 then
            let okJ0 :=
              Aff.leQ num.atJ0 (Aff.const 0) ||
              (ops.take oi).any (fun
                | .waitParity o' _ num' _ => o' == o && Aff.leQ num.atJ0 (num'.atJ0.add (Aff.const 1))
                | _ => false) ||
              preOps.any (fun
                | .waitParity o' _ num' _ => o' == o && Aff.leQ num.atJ0 (num'.add (Aff.const 1))
                | _ => false)
            let okJPos :=
              Aff.leOn (num.shiftJ 1) (Aff.const 0) tQ (tC - 1) ||
              (ops.take oi).any (fun
                | .waitParity o' _ num' _ =>
                  o' == o && Aff.leOn (num.shiftJ 1) ((num'.shiftJ 1).add (Aff.const 1)) tQ (tC - 1)
                | _ => false) ||
              ops.any (fun
                | .waitParity o' _ num' _ =>
                  o' == o && Aff.leOn (num.shiftJ 1) (num'.add (Aff.const 1)) tQ (tC - 1)
                | _ => false)
            okJ0 && okJPos
          else
            Aff.leQ num (Aff.const 0) ||
            (ops.take oi).any (fun
              | .waitParity o' _ num' _ => o' == o && Aff.leQ num (num'.add (Aff.const 1))
              | _ => false) ||
            (match loop? with
             | none => false
             | some lp =>
               lp.body.any fun
                 | .waitParity o' _ num' _ =>
                   let atLast : Aff := ⟨num'.aQ + num'.aJ * (lp.tQ : ℤ), 0, num'.aC + num'.aJ * (lp.tC - 1)⟩
                   o' == o && Aff.leQ num (atLast.add (Aff.const 1))
                 | _ => false) ||
            preOps.any (fun
              | .waitParity o' _ num' _ => o' == o && Aff.leQ num (num'.add (Aff.const 1))
              | _ => false))
        | _ => true) = true := by
    intro pfx rest
    induction rest generalizing pfx with
    | nil => intro _ _ _ _ _ _ _ _ _ _ hm; cases hm
    | cons x xs ih =>
      intro prev seen hops hp0 hpSome hwf hseen hok op oi hmem
      unfold checkAffOpsWellNumberedFast.go at hok
      simp only [Bool.and_eq_true] at hok
      rw [List.zipIdx_cons] at hmem
      rcases List.mem_cons.mp hmem with heq | htl
      · injection heq with hopEq hoiEq; subst hopEq; subst hoiEq
        have htake : ops.take pfx.length = pfx := by rw [hops, List.take_left]
        cases op with
        | waitRound o num r =>
          cases prev with
          | none => simp at hok
          | some p =>
            obtain ⟨hpos, hgetP⟩ := hpSome p rfl
            have hne0 : (pfx.length == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
            rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte, hgetP]
            exact hok.1
        | waitParity o p num r =>
          have hliftSeen : ∀ (pred : Nat → Aff → Bool),
              (seen.get 9 (o % 257)).any (fun (o', num') => pred o' num') = true →
              (ops.take pfx.length).any (fun | .waitParity o' _ num' _ => pred o' num' | _ => false) = true := by
            intro pred ha
            obtain ⟨⟨o', num'⟩, hms, hpr⟩ := List.any_eq_true.mp ha
            obtain ⟨p', r', hmp⟩ := hseen _ o' num' hms
            rw [htake]; exact List.any_eq_true.mpr ⟨.waitParity o' p' num' r', hmp, hpr⟩
          have hliftPre : sec ≠ 0 → ∀ (pred : Nat → Aff → Bool),
              (preMap.get 9 (o % 257)).any (fun (o', num') => pred o' num') = true →
              preOps.any (fun | .waitParity o' _ num' _ => pred o' num' | _ => false) = true := by
            intro hne pred ha
            have hsecF : (sec == 0) = false := beq_eq_false_iff_ne.mpr hne
            have hpm : preMap = buildWaitParityMap preOps := by simp [preMap, hsecF]
            rw [hpm] at ha
            obtain ⟨⟨o', num'⟩, hms, hpr⟩ := List.any_eq_true.mp ha
            obtain ⟨p', r', hmp⟩ := buildWaitParityMap_mem hms
            exact List.any_eq_true.mpr ⟨.waitParity o' p' num' r', hmp, hpr⟩
          dsimp only at hok
          by_cases hs0 : sec = 0
          · subst hs0
            simp only [BEq.rfl, ↓reduceIte, Bool.or_eq_true] at hok ⊢
            exact hok.1.imp id (hliftSeen _)
          · have hs0F : (sec == 0) = false := beq_eq_false_iff_ne.mpr hs0
            simp only [hs0F, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            by_cases hs1 : sec = 1
            · subst hs1
              simp only [BEq.rfl, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hok ⊢
              have hlm : lpMap = buildWaitParityMap ops := by simp [lpMap, mkLpWaitMap]
              refine ⟨?_, ?_⟩
              · rcases hok.1.1 with (h1 | h2) | h3
                · exact Or.inl (Or.inl h1)
                · exact Or.inl (Or.inr (hliftSeen _ h2))
                · exact Or.inr (hliftPre hs0 _ h3)
              · rcases hok.1.2 with (h1 | h2) | h3
                · exact Or.inl (Or.inl h1)
                · exact Or.inl (Or.inr (hliftSeen _ h2))
                · right
                  rw [hlm] at h3
                  obtain ⟨⟨o', num'⟩, hms, hpr⟩ := List.any_eq_true.mp h3
                  obtain ⟨p', r', hmp⟩ := buildWaitParityMap_mem hms
                  exact List.any_eq_true.mpr ⟨.waitParity o' p' num' r', hmp, hpr⟩
            · have hs1F : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
              simp only [hs1F, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hok ⊢
              rcases hok.1 with ((h1 | h2) | h3) | h4
              · exact Or.inl (Or.inl (Or.inl h1))
              · exact Or.inl (Or.inl (Or.inr (hliftSeen _ h2)))
              · left; right
                have hlpLift : ∀ (l? : Option AffLoop) (lm : BinMap (Nat × Aff)),
                    lm = mkLpWaitMap l? sec ops →
                    (match l? with
                     | none => false
                     | some lp =>
                       (lm.get 9 (o % 257)).any fun (o', num') =>
                         let atLast : Aff := ⟨num'.aQ + num'.aJ * (lp.tQ : ℤ), 0, num'.aC + num'.aJ * (lp.tC - 1)⟩
                         o' == o && Aff.leQ num (atLast.add (Aff.const 1))) = true →
                    (match l? with
                     | none => false
                     | some lp =>
                       lp.body.any fun
                         | .waitParity o' _ num' _ =>
                           let atLast : Aff := ⟨num'.aQ + num'.aJ * (lp.tQ : ℤ), 0, num'.aC + num'.aJ * (lp.tC - 1)⟩
                           o' == o && Aff.leQ num (atLast.add (Aff.const 1))
                         | _ => false) = true := by
                  intro l? lm hlm h3'
                  cases l? with
                  | none => cases h3'
                  | some lp =>
                    by_cases hs2 : sec = 2
                    · subst hs2
                      have hlm2 : lm = buildWaitParityMap lp.body := by
                        rw [hlm]; unfold mkLpWaitMap; rfl
                      rw [hlm2] at h3'
                      obtain ⟨⟨o', num'⟩, hms, hpr⟩ := List.any_eq_true.mp h3'
                      obtain ⟨p', r', hmp⟩ := buildWaitParityMap_mem hms
                      exact List.any_eq_true.mpr ⟨.waitParity o' p' num' r', hmp, hpr⟩
                    · have hs2F : (sec == 2) = false := beq_eq_false_iff_ne.mpr hs2
                      have hlmE : lm = .empty := by
                        rw [hlm]; unfold mkLpWaitMap; simp only [hs1F, hs2F, Bool.false_eq_true, ↓reduceIte]
                      rw [hlmE] at h3'; simp [BinMap.get] at h3'
                exact hlpLift loop? lpMap rfl h3
              · exact Or.inr (hliftPre hs0 _ h4)
        | _ => rfl
      · set pfx' := pfx ++ [x]
        have hops' : ops = pfx' ++ xs := by simp [pfx', hops]
        have hlen' : pfx'.length = pfx.length + 1 := by simp [pfx']
        have hgetX : ops[pfx'.length - 1]? = some x := by
          rw [hlen', Nat.add_sub_cancel, hops, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self]; rfl
        set seen' := match x with | .waitParity o _ num _ => seen.insert 9 (o % 257) (o, num) | _ => seen
        have hwf' : seen'.WF 9 := by
          cases x with
          | waitParity o _ num _ => exact BinMap.insert_wf 9 (o % 257) (o, num) seen hwf
          | _ => exact hwf
        have hseen' : ∀ k o num, (o, num) ∈ seen'.get 9 k → ∃ p r, AffOp.waitParity o p num r ∈ pfx' := by
          intro k o num hm
          cases hx : x with
          | waitParity ox px numx rx =>
            simp only [seen', hx] at hm
            rcases BinMap.mem_get_of_insert 9 (ox % 257) k (ox, numx) (o, num) seen hwf hm with heq | hold
            · injection heq with ho hnum; subst ho; subst hnum
              exact ⟨px, rx, by simp [pfx', hx]⟩
            · obtain ⟨p', r', hmp⟩ := hseen k o num hold
              exact ⟨p', r', List.mem_append_left _ hmp⟩
          | _ =>
            simp only [seen', hx] at hm
            obtain ⟨p', r', hmp⟩ := hseen k o num hm
            exact ⟨p', r', List.mem_append_left _ hmp⟩
        exact ih pfx' (some x) seen' hops' (by simp [pfx'])
          (fun p hp => by injection hp with hpEq; subst hpEq; exact ⟨by omega, hgetX⟩)
          hwf' hseen' hok.2 op oi (by rw [hlen']; exact htl)
  intro h
  unfold checkAffOpsWellNumbered
  have h' : checkAffOpsWellNumberedFast.go loop? sec tQ tC preMap lpMap none .empty ops = true := h
  apply List.all_eq_true.mpr
  intro ⟨op, oi⟩ hmem
  exact hgo [] ops none .empty rfl (fun _ => rfl) (fun _ h => by cases h) (BinMap.wf_empty 9)
    (fun _ _ _ h => by simp [BinMap.get] at h) h' op oi hmem

def AffSpec.checkWellNumbered (AS : AffSpec) : Bool :=
  AS.groups.all fun g =>
    checkAffOpsWellNumberedFast g.pre g.loop? 0 g.pre &&
    (match g.loop? with
     | none => true
     | some lp => checkAffOpsWellNumberedFast g.pre g.loop? 1 lp.body) &&
    checkAffOpsWellNumberedFast g.pre g.loop? 2 g.post

/-- Helper for `checkEnough`: checks `ops` while remembering the immediately preceding op so
consecutive `wgIssue w r; wgWait w r` pairs verify in O(1) without scanning `ops`. -/
def checkOpsEnough (AS : AffSpec) (g : AffGroup) (sec : Nat) (ops : List AffOp) : Bool :=
  let (tQ, tC) := g.secDom sec
  let rec go (prev : Option AffOp) : List AffOp → Bool
    | [] => true
    | op :: rest =>
      let ok : Bool :=
        match op with
        | .waitParity o _ num _ | .waitRound o num _ =>
          match AS.objects.find? (·.objId == o) with
          | some ob => Aff.ltOn num ob.phases tQ tC
          | none => false
        | .wgWait w round _ =>
          Aff.nonnegOn round tQ tC &&
          ((match prev with
            | some (.wgIssue w' r' _) => w' == w && r' == round
            | _ => false) ||
           ops.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false) ||
           (sec == 2 && g.pre.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false)))
        | _ => true
      ok && go (some op) rest
  go none ops

private theorem checkOpsEnough_implies_all {AS : AffSpec} {g : AffGroup} {sec : Nat} {ops : List AffOp}
    (h : checkOpsEnough AS g sec ops = true) :
    (let (tQ, tC) := g.secDom sec
     ops.all fun op =>
      match op with
      | .waitParity o _ num _ | .waitRound o num _ =>
        match AS.objects.find? (·.objId == o) with
        | some ob => Aff.ltOn num ob.phases tQ tC
        | none => false
      | .wgWait w round _ =>
        Aff.nonnegOn round tQ tC &&
        (ops.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false) ||
         (sec == 2 && g.pre.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false)))
      | _ => true) = true := by
  have hgo : ∀ (prev : Option AffOp) (xs : List AffOp),
      (∀ p, prev = some p → p ∈ ops) →
      (∀ x ∈ xs, x ∈ ops) →
      checkOpsEnough.go AS g sec ops (g.secDom sec).1 (g.secDom sec).2 prev xs = true →
      ∀ op ∈ xs,
        (match op with
        | .waitParity o _ num _ | .waitRound o num _ =>
          match AS.objects.find? (·.objId == o) with
          | some ob => Aff.ltOn num ob.phases (g.secDom sec).1 (g.secDom sec).2
          | none => false
        | .wgWait w round _ =>
          Aff.nonnegOn round (g.secDom sec).1 (g.secDom sec).2 &&
          (ops.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false) ||
           (sec == 2 && g.pre.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false)))
        | _ => true) = true := by
    intro prev xs
    induction xs generalizing prev with
    | nil => intro _ _ _ _ hm; cases hm
    | cons x xs ih =>
      intro hprev hsub hok op hop
      unfold checkOpsEnough.go at hok
      simp only [Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hop with rfl | hmem
      · cases op with
        | wgWait w round r =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hok ⊢
          refine ⟨hok.1.1, ?_⟩
          rcases hok.1.2 with (hp | hany) | hpre
          · left
            cases prev with
            | none => cases hp
            | some p =>
              cases p with
              | wgIssue w' r' r'' =>
                exact List.any_eq_true.mpr ⟨.wgIssue w' r' r'', hprev _ rfl, hp⟩
              | _ => cases hp
          · exact Or.inl hany
          · exact Or.inr hpre
        | _ => exact hok.1
      · exact ih (some x) (fun p hp => by cases hp; exact hsub x List.mem_cons_self)
          (fun y hy => hsub y (List.mem_cons_of_mem x hy)) hok.2 op hmem
  exact List.all_eq_true.mpr (hgo none ops (fun _ h => by cases h) (fun _ h => h) h)

/-- Decidable check for `SyncModel.Enough`: every static wait has `num < phases(o)`, and every
`wgWait w r` has a matching `wgIssue w r` in the same group (at same section & `j`) with `r ≥ 0`. -/
def AffSpec.checkEnough (AS : AffSpec) : Bool :=
  AS.objects.all (fun ob => ob.phases.aJ == 0) &&
  AS.groups.all fun g =>
    checkOpsEnough AS g 0 g.pre &&
    (match g.loop? with | none => true | some lp => checkOpsEnough AS g 1 lp.body) &&
    checkOpsEnough AS g 2 g.post

/-- Helper: extract `(objId, num, rank, tQ, tC)` of all static contrib sites across `AS`. -/
def AffSpec.staticContribSites (AS : AffSpec) : List (Nat × Aff × Aff × Nat × ℤ) :=
  AS.groups.flatMap fun g =>
    let fromSec (sec : Nat) (ops : List AffOp) :=
      let (tQ, tC) := g.secDom sec
      ops.filterMap fun
        | .contrib o _ num r => some (o, num, r, tQ, tC)
        | .tmaCopy o _ _ _ num r => some (o, num, r.add (Aff.const 2), tQ, tC)
        | _ => none
    fromSec 0 g.pre ++
    (match g.loop? with | none => [] | some lp => fromSec 1 lp.body) ++
    fromSec 2 g.post

/-- Helper: extract `(objId, num, rank, tQ, tC)` of all static wait sites across `AS`. -/
def AffSpec.staticWaitSites (AS : AffSpec) : List (Nat × Aff × Aff × Nat × ℤ) :=
  AS.groups.flatMap fun g =>
    let fromSec (sec : Nat) (ops : List AffOp) :=
      let (tQ, tC) := g.secDom sec
      ops.filterMap fun
        | .waitParity o _ num r => some (o, num, r, tQ, tC)
        | .waitRound o num r => some (o, num, r, tQ, tC)
        | _ => none
    fromSec 0 g.pre ++
    (match g.loop? with | none => [] | some lp => fromSec 1 lp.body) ++
    fromSec 2 g.post

/-- Helper: extract `(w, round, rank, tQ, tC)` of all `wgIssue` / `wgWait` sites across `AS`. -/
def AffSpec.wgIssueSites (AS : AffSpec) : List (Nat × Aff × Aff × Nat × ℤ) :=
  AS.groups.flatMap fun g =>
    let fromSec (sec : Nat) (ops : List AffOp) :=
      let (tQ, tC) := g.secDom sec
      ops.filterMap fun
        | .wgIssue w rd r => some (w, rd, r, tQ, tC)
        | _ => none
    fromSec 0 g.pre ++
    (match g.loop? with | none => [] | some lp => fromSec 1 lp.body) ++
    fromSec 2 g.post

def AffSpec.wgWaitSites (AS : AffSpec) : List (Nat × Aff × Aff × Nat × ℤ) :=
  AS.groups.flatMap fun g =>
    let fromSec (sec : Nat) (ops : List AffOp) :=
      let (tQ, tC) := g.secDom sec
      ops.filterMap fun
        | .wgWait w rd r => some (w, rd, r, tQ, tC)
        | _ => none
    fromSec 0 g.pre ++
    (match g.loop? with | none => [] | some lp => fromSec 1 lp.body) ++
    fromSec 2 g.post

/-- Check consecutive rank strict increase within a list of ops on domain `(tQ, tC)`. -/
private def checkOpsRankProg (tQ : Nat) (tC : ℤ) : List AffOp → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Aff.ltOn a.rankOf b.rankOf tQ tC && checkOpsRankProg tQ tC (b :: rest)

/-- Check `tmaCopy` slot injectivity for any uniform positive loop stride `stride` (a multiple of 1024):
- every `tmaCopy` has `slotBase % 1024 == 0`, with `slotStep == stride` in loops (`sec == 1`) and `0` outside;
- all non-loop `tmaCopy` ops have pairwise distinct `slotBase`;
- all loop `tmaCopy` ops have pairwise distinct `slotBase % stride`;
- either there are no loop copies, or every non-loop `slotBase` is strictly below every loop `slotBase`
  (head peeling), or all `tmaCopy` ops across all sections have pairwise distinct `slotBase % stride`. -/
def AffSpec.checkCopySlots (AS : AffSpec) : Bool :=
  let allSlots : List (Nat × Nat × Nat) := AS.groups.flatMap fun g =>
    let f (sec : Nat) (ops : List AffOp) := ops.filterMap fun
      | .tmaCopy _ sb ss _ _ _ => some (sec, sb, ss)
      | _ => none
    f 0 g.pre ++ (match g.loop? with | none => [] | some lp => f 1 lp.body) ++ f 2 g.post
  let loopSlots := allSlots.filter (fun x => x.1 == 1)
  let nonLoopSlots := allSlots.filter (fun x => x.1 != 1)
  let stride : Nat := match loopSlots with
    | (_, _, ss) :: _ => ss
    | [] => 1024
  let minLoopSb : Nat := match loopSlots with
    | (_, sb0, _) :: rest => rest.foldl (fun acc x => min acc x.2.1) sb0
    | [] => 0
  let nonLoopBelowLoop : Bool := nonLoopSlots.all (fun x => x.2.1 < minLoopSb)
  0 < stride && stride % 1024 == 0 &&
  allSlots.all (fun (sec, sb, ss) => sb % 1024 == 0 && (if sec == 1 then ss == stride else ss == 0)) &&
  (let nl := nonLoopSlots.map (·.2.1); isStrictlyInc nl || fastNodup nl) &&
  (let lm := loopSlots.map (fun x => x.2.1 % stride); isStrictlyInc lm || fastNodup lm) &&
  (loopSlots.isEmpty || nonLoopBelowLoop ||
    (let am := allSlots.map (fun x => x.2.1 % stride); isStrictlyInc am || fastNodup am))

/-- Decidable check for `SyncModel.NoCircularWait` using each op's affine `rank`. -/
def AffSpec.checkNoCircularWait (AS : AffSpec) : Bool :=
  AS.checkCopySlots &&
  -- 1. All ranks non-negative and strictly increasing along program order within every group
  AS.groups.all (fun g =>
    let preOk := g.pre.all (fun op => Aff.nonnegOn op.rankOf 0 1) && checkOpsRankProg 0 1 g.pre
    let postOk := g.post.all (fun op => Aff.nonnegOn op.rankOf 0 1) && checkOpsRankProg 0 1 g.post
    let lpOk := match g.loop? with
      | none =>
        match g.pre.getLast?, g.post.head? with
        | some a, some b => Aff.ltQ a.rankOf b.rankOf
        | _, _ => true
      | some lp =>
        lp.body.all (fun op => Aff.nonnegOn op.rankOf lp.tQ lp.tC) &&
        checkOpsRankProg lp.tQ lp.tC lp.body &&
        (match g.pre.getLast?, lp.body.head? with
         | some a, some b => Aff.ltQ a.rankOf b.rankOf.atJ0
         | _, _ => true) &&
        (match lp.body.getLast?, lp.body.head? with
         | some a, some b => Aff.ltOn a.rankOf (b.rankOf.shiftJ 1) lp.tQ (lp.tC - 1)
         | _, _ => true) &&
        (match lp.body.getLast?, g.post.head? with
         | some a, some b =>
           let aLast : Aff := ⟨a.rankOf.aQ + a.rankOf.aJ * (lp.tQ : ℤ), 0,
                               a.rankOf.aC + a.rankOf.aJ * (lp.tC - 1)⟩
           Aff.ltQ aLast b.rankOf
         | _, _ => true)
    preOk && postOk && lpOk) &&
  -- 2. All static phase edges strictly increase rank (O(N) grouped + mod-S bucketed)
  checkPhaseSitePairs AS.staticContribSites AS.staticWaitSites &&
  -- 3. All `wgIssue → wgWait` phase edges strictly increase rank (O(N) grouped + mod-S bucketed)
  checkPhaseSitePairs AS.wgIssueSites AS.wgWaitSites &&
  -- 4. Static object IDs don't collide with dynamic copyObjId (`% 5 = 2`) or wgObjId (`% 5 = 3`)
  AS.objects.all (fun ob => ob.objId % 5 != 2 && ob.objId % 5 != 3) &&
  -- 5. All static contrib/wait sites refer to declared objects (not % 5 = 2 or 3)
  AS.staticContribSites.all (fun p => p.1 % 5 != 2 && p.1 % 5 != 3) &&
  AS.staticWaitSites.all (fun p => p.1 % 5 != 2 && p.1 % 5 != 3) &&
  -- 6. All wgIssue/wgWait rounds are non-negative (so `.toNat` is injective!)
  AS.wgIssueSites.all (fun (_, rd, _, tQ, tC) => Aff.nonnegOn rd tQ tC) &&
  AS.wgWaitSites.all (fun (_, rd, _, tQ, tC) => Aff.nonnegOn rd tQ tC)

/-! ## 6. Soundness Proofs of `WellNumbered`, `Enough`, `NoCircularWait` -/

private theorem flatMap_filter_length_eq_one :
    ∀ (gs : List AffGroup) (t : Nat),
      (gs.flatMap (·.threads)).Nodup →
      t ∈ gs.flatMap (·.threads) →
      (gs.filter (fun g => g.threads.contains t)).length = 1
  | [], _, _, hmem => by simp at hmem
  | g :: gs, t, hnd, hmem => by
    simp only [List.flatMap_cons] at hnd hmem
    have ⟨_, hndGs, hdisj⟩ := List.nodup_append.mp hnd
    by_cases ht : t ∈ g.threads
    · simp [ht]
      intro a ha hta
      exact hdisj t ht t (List.mem_flatMap.mpr ⟨a, ha, hta⟩) rfl
    · have hmemGs : t ∈ gs.flatMap (·.threads) := by
        rcases List.mem_append.mp hmem with h1 | h2
        · exact absurd h1 ht
        · exact h2
      simpa [List.filter_cons, ht] using flatMap_filter_length_eq_one gs t hndGs hmemGs

private theorem checkPartition_spec {AS : AffSpec} (hpart : AS.checkPartition = true) :
    AS.ntid ≤ 1024 ∧
    (∀ g ∈ AS.groups, g.threads.Nodup ∧ (∀ t ∈ g.threads, t < AS.ntid) ∧
      ∀ lp, g.loop? = some lp → 0 < lp.body.length ∧ Aff.leQ (Aff.const 1) ⟨lp.tQ, 0, lp.tC⟩ = true) ∧
    (∀ t < AS.ntid, ∃ gi g, AS.groups[gi]? = some g ∧ t ∈ g.threads ∧
      AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some (g, gi) ∧
      ∀ gi' g', AS.groups[gi']? = some g' → t ∈ g'.threads → gi' = gi ∧ g' = g) := by
  unfold AffSpec.checkPartition at hpart
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hpart
  obtain ⟨⟨hntid, hloops⟩, hth⟩ := hpart
  have ⟨hgrpsTh, hunique⟩ :
      (∀ g ∈ AS.groups, g.threads.Nodup ∧ ∀ t ∈ g.threads, t < AS.ntid) ∧
      (∀ t ∈ List.range AS.ntid, (AS.groups.filter (fun g => g.threads.contains t)).length = 1) := by
    rcases hth with (hflat | hmerged) | ⟨h1, h2⟩
    · have hndAll : (AS.groups.flatMap (·.threads)).Nodup := by
        rw [hflat]; exact List.nodup_range
      refine ⟨fun g hg => ⟨(List.nodup_flatMap.mp hndAll).1 g hg, fun t ht => ?_⟩, fun t ht => ?_⟩
      · have : t ∈ List.range AS.ntid := by rw [← hflat]; exact List.mem_flatMap.mpr ⟨g, hg, ht⟩
        exact List.mem_range.mp this
      · exact flatMap_filter_length_eq_one AS.groups t hndAll (by rw [hflat]; exact ht)
    · have hperm : (AS.groups.flatMap (·.threads)).Perm (List.range AS.ntid) := by
        have hp := foldl_mergeSorted_perm AS.groups []
        simp only [List.nil_append] at hp
        rw [hmerged] at hp
        exact hp.symm
      have hndAll : (AS.groups.flatMap (·.threads)).Nodup :=
        hperm.nodup_iff.mpr List.nodup_range
      refine ⟨fun g hg => ⟨(List.nodup_flatMap.mp hndAll).1 g hg, fun t ht => ?_⟩, fun t ht => ?_⟩
      · exact List.mem_range.mp (hperm.mem_iff.mp (List.mem_flatMap.mpr ⟨g, hg, ht⟩))
      · exact flatMap_filter_length_eq_one AS.groups t hndAll (hperm.mem_iff.mpr ht)
    · exact ⟨h1, h2⟩
  refine ⟨hntid, ?_, ?_⟩
  · intro g hg
    have hgTh := hgrpsTh g hg
    refine ⟨hgTh.1, hgTh.2, ?_⟩
    intro lp hlp
    have h2 := hloops g hg
    rw [hlp] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h2
    exact ⟨List.length_pos_iff.mpr h2.1, h2.2⟩
  · intro t ht
    have hlen1 := hunique t (List.mem_range.mpr ht)
    have hne : (AS.groups.filter (fun g => g.threads.contains t)) ≠ [] := by
      intro he; rw [he] at hlen1; cases hlen1
    obtain ⟨g0, hg0Mem⟩ := List.exists_mem_of_ne_nil _ hne
    have hg0F := List.mem_filter.mp hg0Mem
    have hfindSome : ∃ p, AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some p := by
      cases hf : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) with
      | some p => exact ⟨p, rfl⟩
      | none =>
        have hfalse := List.find?_eq_none.mp hf
        obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg0F.1
        have hmemZ : (g0, k) ∈ AS.groups.zipIdx := by
          rw [← hgk]
          have hk' : k < AS.groups.zipIdx.length := by simpa using hk
          have := List.getElem_mem hk'
          simpa [List.getElem_zipIdx] using this
        have hfl := hfalse (g0, k) hmemZ
        exact absurd hg0F.2 (by simpa using hfl)
    obtain ⟨⟨g, gi⟩, hfind⟩ := hfindSome
    have hmemZ := List.mem_of_find?_eq_some hfind
    have hcont : g.threads.contains t = true := by simpa using List.find?_some hfind
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hmemZ
    simp only [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hkz
    simp only [Nat.zero_add, Prod.mk.injEq] at hkz
    rcases hkz with ⟨hgk, hkEq⟩
    have hget : AS.groups[gi]? = some g := by rw [← hkEq, List.getElem?_eq_getElem hk, hgk]
    refine ⟨gi, g, hget, List.mem_of_elem_eq_true hcont, hfind, ?_⟩
    intro gi' g' hget' ht'
    by_cases hneGi : gi' = gi
    · subst hneGi; exact ⟨rfl, Option.some.inj (hget'.symm.trans hget)⟩
    · -- Two distinct indices in `AS.groups` both contain `t`, contradicting `filter.length = 1`
      exfalso
      have hlenZ : (AS.groups.zipIdx.filter (fun p => p.1.threads.contains t)).length = 1 := by
        have : (AS.groups.zipIdx.filter (fun p => p.1.threads.contains t)).map (·.1) =
            AS.groups.filter (fun g => g.threads.contains t) := by
          suffices ∀ (xs : List AffGroup) (off : Nat),
              ((xs.zipIdx off).filter (fun p => p.1.threads.contains t)).map (·.1) =
                xs.filter (fun g => g.threads.contains t) from this AS.groups 0
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro off
            rw [List.zipIdx_cons, List.filter_cons, List.filter_cons]
            dsimp only
            cases hx : x.threads.contains t
            · exact ih (off + 1)
            · exact congrArg (x :: ·) (ih (off + 1))
        rw [← List.length_map (f := (·.1)), this]; exact hlen1
      have hmem1 : (g, gi) ∈ AS.groups.zipIdx.filter (fun p => p.1.threads.contains t) :=
        List.mem_filter.mpr ⟨hmemZ, hcont⟩
      obtain ⟨hk', hgk'⟩ := List.getElem?_eq_some_iff.mp hget'
      have hmemZ' : (g', gi') ∈ AS.groups.zipIdx := by
        rw [← hgk']
        have hk'' : gi' < AS.groups.zipIdx.length := by simpa using hk'
        simpa [List.getElem_zipIdx] using List.getElem_mem hk''
      have hmem2 : (g', gi') ∈ AS.groups.zipIdx.filter (fun p => p.1.threads.contains t) :=
        List.mem_filter.mpr ⟨hmemZ', List.elem_eq_true_of_mem ht'⟩
      cases hfl : AS.groups.zipIdx.filter (fun p => p.1.threads.contains t) with
      | nil => rw [hfl] at hlenZ; cases hlenZ
      | cons a rest =>
        rw [hfl] at hlenZ hmem1 hmem2
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlenZ)
        subst hrest
        simp only [List.mem_singleton] at hmem1 hmem2
        have : (g', gi') = (g, gi) := hmem2.trans hmem1.symm
        exact hneGi (congrArg Prod.snd this)

private theorem evalAllThreadsOrig_cta_get {AS : AffSpec} {q t gi : Nat} {g : AffGroup}
    (ht : t < AS.ntid)
    (hfind : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some (g, gi)) :
    (AS.evalAllThreadsOrig q)[t]? = some (g.evalThreadOrig gi t q).1 := by
  unfold AffSpec.evalAllThreadsOrig
  rw [List.getElem?_toArray]
  rw [List.getElem?_append_left (by simp [ht])]
  simp only [List.getElem?_map, List.getElem?_range ht, Option.map_some, hfind]

private theorem evalAllThreadsOrig_getElem?_cases {AS : AffSpec} {q tid : Nat}
    {xs : List (AffOrigin × SyncAct × ℤ)}
    (hget : (AS.evalAllThreadsOrig q)[tid]? = some xs) :
    (tid < AS.ntid ∧ ∃ gi g, AS.groups.zipIdx.find? (fun x => x.1.threads.contains tid) = some (g, gi) ∧
      xs = (g.evalThreadOrig gi tid q).1) ∨
    (tid < AS.ntid ∧ AS.groups.zipIdx.find? (fun x => x.1.threads.contains tid) = none ∧ xs = []) ∨
    (AS.ntid ≤ tid ∧ ∃ t < AS.ntid, ∃ gi g,
      AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some (g, gi) ∧
      xs ∈ (g.evalThreadOrig gi t q).2) := by
  unfold AffSpec.evalAllThreadsOrig at hget
  rw [List.getElem?_toArray] at hget
  by_cases ht : tid < AS.ntid
  · rw [List.getElem?_append_left (by simp [ht])] at hget
    simp only [List.getElem?_map, List.getElem?_range ht, Option.map_some] at hget
    cases hf : AS.groups.zipIdx.find? (fun x => x.1.threads.contains tid) with
    | none =>
      rw [hf] at hget; simp only [Option.some.injEq] at hget
      exact Or.inr (Or.inl ⟨ht, rfl, hget.symm⟩)
    | some p =>
      rw [hf] at hget; simp only [Option.some.injEq] at hget
      exact Or.inl ⟨ht, p.2, p.1, rfl, hget.symm⟩
  · right; right
    rw [List.getElem?_append_right (by simp; omega)] at hget
    have hmem := List.mem_of_getElem? hget
    obtain ⟨p, hpMem, hxsMem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨t, htMem, rfl⟩ := List.mem_map.mp hpMem
    have htLt : t < AS.ntid := List.mem_range.mp htMem
    cases hf : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) with
    | none => rw [hf] at hxsMem; cases hxsMem
    | some pair =>
      rw [hf] at hxsMem
      exact ⟨by omega, t, htLt, pair.2, pair.1, hf, hxsMem⟩

/-- Forward lookup: `g.pre[oi]? = some op` gives the exact CTA action at index `oi`. -/
private theorem evalThreadOrig_cta_pre {gi t q oi : Nat} {g : AffGroup} {op : AffOp}
    (hop : g.pre[oi]? = some op) :
    (g.evalThreadOrig gi t q).1[oi]? = some (.ctaPre gi t oi, (op.evalAct t q 0).1) := by
  have hoiLt : oi < g.pre.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hop; cases hop
  unfold AffGroup.evalThreadOrig; dsimp only
  rw [List.append_assoc, List.getElem?_append_left (by simp [evalAffOpsWithOrigin, hoiLt])]
  rw [evalAffOpsWithOrigin_cta_getElem?, hop]; rfl

/-- Forward lookup: `lp.body[oi]? = some op` at `j < trips` gives the exact CTA action at
`g.pre.length + j * lp.body.length + oi`. -/
private theorem evalThreadOrig_cta_loop {gi t q j oi : Nat} {g : AffGroup} {lp : AffLoop} {op : AffOp}
    (hlp : g.loop? = some lp) (hj : j < (lp.tQ * (q : ℤ) + lp.tC).toNat)
    (hop : lp.body[oi]? = some op) :
    (g.evalThreadOrig gi t q).1[g.pre.length + j * lp.body.length + oi]? =
      some (.ctaLoop gi t j oi, (op.evalAct t q j).1) := by
  have hoiLt : oi < lp.body.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hop; cases hop
  have hLpos : 0 < lp.body.length := by omega
  unfold AffGroup.evalThreadOrig; dsimp only
  rw [hlp]; dsimp only
  rw [(foldl_append_orig_cta gi t q lp.body (lp.tQ * (q : ℤ) + lp.tC).toNat).1]
  have hlenPre : (evalAffOpsWithOrigin gi t q 0 0 g.pre).1.length = g.pre.length := by
    simp [evalAffOpsWithOrigin]
  rw [List.append_assoc, List.getElem?_append_right (by omega), hlenPre]
  set nT := (lp.tQ * (q : ℤ) + lp.tC).toNat
  set L := lp.body.length
  have hlenBody : ∀ k, (evalAffOpsWithOrigin gi t q 1 k lp.body).1.length = L := by
    intro k; simp [evalAffOpsWithOrigin, L]
  have hlenLp : ((List.range nT).flatMap (fun k => (evalAffOpsWithOrigin gi t q 1 k lp.body).1)).length = nT * L := by
    rw [List.length_flatMap]
    have : (List.range nT).map (fun k => (evalAffOpsWithOrigin gi t q 1 k lp.body).1.length) = List.replicate nT L := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [hlenBody]
    rw [this, List.sum_replicate, smul_eq_mul]
  have hsub : g.pre.length + j * L + oi - g.pre.length = j * L + oi := by omega
  rw [hsub]
  have hlt : j * L + oi < nT * L := by
    have : (j + 1) * L ≤ nT * L := Nat.mul_le_mul_right L (by omega)
    have : (j + 1) * L = j * L + L := Nat.succ_mul j L
    omega
  rw [List.getElem?_append_left (by omega)]
  rw [flatMap_range_getElem? nT L _ hLpos hlenBody]
  have hdiv : (j * L + oi) / L = j := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt hoiLt, Nat.zero_add]
  have hmod : (j * L + oi) % L = oi := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoiLt]
  rw [hdiv, hmod]
  simp only [hj, ↓reduceIte, evalAffOpsWithOrigin_cta_getElem?, hop]; rfl

/-- Forward lookup: `g.post[oi]? = some op` gives the exact CTA action after pre and loop. -/
private theorem evalThreadOrig_cta_post {gi t q oi : Nat} {g : AffGroup} {op : AffOp}
    (hop : g.post[oi]? = some op) :
    (g.evalThreadOrig gi t q).1[g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi]? =
      some (.ctaPost gi t oi, (op.evalAct t q 0).1) := by
  unfold AffGroup.evalThreadOrig; dsimp only
  have hlenPre : (evalAffOpsWithOrigin gi t q 0 0 g.pre).1.length = g.pre.length := by
    simp [evalAffOpsWithOrigin]
  cases hlp : g.loop? with
  | none =>
    simp only [List.append_nil]
    rw [List.getElem?_append_right (by omega), hlenPre]
    have hsub : g.pre.length + 0 + oi - g.pre.length = oi := by omega
    rw [hsub, evalAffOpsWithOrigin_cta_getElem?, hop]; rfl
  | some lp =>
    dsimp only
    rw [(foldl_append_orig_cta gi t q lp.body (lp.tQ * (q : ℤ) + lp.tC).toNat).1]
    set nT := (lp.tQ * (q : ℤ) + lp.tC).toNat
    set L := lp.body.length
    have hlenLp : ((List.range nT).flatMap (fun k => (evalAffOpsWithOrigin gi t q 1 k lp.body).1)).length = nT * L := by
      rw [List.length_flatMap]
      have : (List.range nT).map (fun k => (evalAffOpsWithOrigin gi t q 1 k lp.body).1.length) = List.replicate nT L := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp [evalAffOpsWithOrigin, L]
      rw [this, List.sum_replicate, smul_eq_mul]
    rw [List.getElem?_append_right (by simp [hlenPre, hlenLp])]
    simp only [List.length_append, hlenPre, hlenLp]
    have hsub : g.pre.length + nT * L + oi - (g.pre.length + nT * L) = oi := by omega
    rw [hsub, evalAffOpsWithOrigin_cta_getElem?, hop]; rfl

/-- Helper: `Aff.eval` parity when `aQ` and `aJ` are even. -/
private theorem aff_emod_two {e : Aff} {par : Nat} (q j : Nat)
    (_hpar : par < 2) (hQ : e.aQ % 2 = 0) (hJ : e.aJ % 2 = 0) (hC : e.aC % 2 = (par : ℤ)) :
    (par : ℤ) = e.eval q j % 2 := by
  unfold Aff.eval
  have h1 : (e.aQ * (q : ℤ)) % 2 = 0 := by rw [Int.mul_emod, hQ]; simp
  have h2 : (e.aJ * (j : ℤ)) % 2 = 0 := by rw [Int.mul_emod, hJ]; simp
  have h12 : (e.aQ * (q : ℤ) + e.aJ * (j : ℤ)) % 2 = 0 := by
    rw [Int.add_emod, h1, h2]; rfl
  rw [Int.add_emod, h12, hC]; omega

/-- Soundness of `AffSpec.checkWellNumbered` for all `q ≥ 1`. -/
theorem AffSpec.wellNumbered_of_check {AS : AffSpec} {q : Nat} (hq : 1 ≤ q)
    (hpart : AS.checkPartition = true) (hchk : AS.checkWellNumbered = true) :
    (AS.toSyncModel q).WellNumbered (AS.toSyncPlan q) := by
  have ⟨_, hgrpsP, _⟩ := checkPartition_spec hpart
  have hstrip := evalAllThreadsOrig_strip AS q
  have hsz : (AS.evalAllThreadsOrig q).size = (AS.evalAllThreads q).size := by
    rw [← hstrip, Array.size_map]
  have hactOf : ∀ (tid : Fin (AS.evalAllThreads q).size) (i : Nat) (a : SyncAct),
      (AS.toSyncModel q).act tid i = some a →
      ∃ xs orig, (AS.evalAllThreadsOrig q)[tid.1]? = some xs ∧
        xs[i]? = some (orig, a, (AS.toSyncPlan q).num (tid, i)) := by
    intro tid i a hact
    have hltO : tid.1 < (AS.evalAllThreadsOrig q).size := by omega
    refine ⟨(AS.evalAllThreadsOrig q)[tid.1]'hltO, ?_⟩
    have hxsEq : (AS.evalAllThreads q)[tid.1]'tid.2 =
        ((AS.evalAllThreadsOrig q)[tid.1]'hltO).map (·.2) := by
      have := congrArg (fun arr => arr[tid.1]?) hstrip
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem tid.2, Array.getElem?_eq_getElem hltO,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    unfold SyncModel.act AffSpec.toSyncModel at hact
    dsimp only at hact
    rw [hxsEq, List.map_map, List.getElem?_map] at hact
    cases hget : ((AS.evalAllThreadsOrig q)[tid.1]'hltO)[i]? with
    | none => rw [hget] at hact; cases hact
    | some p =>
      rw [hget] at hact; simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact
      rcases p with ⟨orig, a', n'⟩; dsimp only at hact; subst hact
      have hnum : (AS.toSyncPlan q).num (tid, i) = n' := by
        unfold AffSpec.toSyncPlan; dsimp only
        rw [hxsEq, List.getElem?_map, hget]; rfl
      exact ⟨orig, Array.getElem?_eq_getElem hltO, by rw [hnum]⟩
  have hactFrom : ∀ (tid : Fin (AS.evalAllThreads q).size) (i : Nat) (xs : List (AffOrigin × SyncAct × ℤ))
      (orig : AffOrigin) (a : SyncAct) (n : ℤ),
      (AS.evalAllThreadsOrig q)[tid.1]? = some xs →
      xs[i]? = some (orig, a, n) →
      (AS.toSyncModel q).act tid i = some a ∧ (AS.toSyncPlan q).num (tid, i) = n := by
    intro tid i xs orig a n hxs hget
    have hxsEq : (AS.evalAllThreads q)[tid.1]'tid.2 = xs.map (·.2) := by
      have := congrArg (fun arr => arr[tid.1]?) hstrip
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem tid.2, hxs,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    constructor
    · unfold SyncModel.act AffSpec.toSyncModel; dsimp only
      rw [hxsEq, List.map_map, List.getElem?_map, hget]; rfl
    · unfold AffSpec.toSyncPlan; dsimp only
      rw [hxsEq, List.getElem?_map, hget]; rfl
  have hchkG : ∀ g ∈ AS.groups,
      checkAffOpsWellNumbered g.pre g.loop? 0 g.pre = true ∧
      (∀ lp, g.loop? = some lp → checkAffOpsWellNumbered g.pre g.loop? 1 lp.body = true) ∧
      checkAffOpsWellNumbered g.pre g.loop? 2 g.post = true := by
    intro g hg
    unfold AffSpec.checkWellNumbered at hchk
    have := List.all_eq_true.mp hchk g hg
    simp only [Bool.and_eq_true] at this
    refine ⟨checkAffOpsWellNumberedFast_implies this.1.1,
            fun lp hlp => by have h := this.1.2; rw [hlp] at h ⊢; exact checkAffOpsWellNumberedFast_implies h,
            checkAffOpsWellNumberedFast_implies this.2⟩
  constructor
  · -- `parity`
    intro tid i o p hact
    obtain ⟨xs, orig, hxs, hget⟩ := hactOf tid i (.waitParity o p) hact
    rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨ht, gi, g, hfind, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, t0, _, gi, g, hfind, hcpMem⟩
    · have hgMem : g ∈ AS.groups := by
        have hm := List.mem_of_find?_eq_some hfind
        obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
        simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
        have := (Prod.mk.inj hkz).1; rw [← this]; exact List.getElem_mem hk
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      have ⟨hpreW, hlpW, hpostW⟩ := hchkG g hgMem
      rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
        ⟨hiLt, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, hj, hoiLt, hidxEq, op, hop, _, hEv⟩ | ⟨oi, hidxEq, hoiLt, op, hop, _, hEv⟩
      · -- pre
        cases op with
        | waitParity o' p' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitParity.injEq] at hEv
          obtain ⟨⟨hoEq, hpEq⟩, hnumEq⟩ := hEv; subst o'
          have hzi : (AffOp.waitParity o p' num' r', i) ∈ g.pre.zipIdx := by
            have hk' : i < g.pre.zipIdx.length := by simpa using hiLt
            have h1 := List.getElem_mem hk'
            rw [List.getElem_zipIdx] at h1
            have h2 := List.getElem?_eq_getElem hiLt
            rw [hop] at h2; injection h2 with h2'
            simpa [h2'] using h1
          have hok := List.all_eq_true.mp (by unfold checkAffOpsWellNumbered at hpreW; exact hpreW) _ hzi
          simp only [BEq.rfl, ↓reduceIte, Bool.or_eq_true] at hok
          refine ⟨by rw [hpEq, hnumEq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), ?_⟩
          rcases hok with hle0 | hex
          · left; rw [hnumEq]; simpa [Aff.eval, Aff.const] using Aff.leQ_sound hle0 hq
          · right
            obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hex
            obtain ⟨i', hi'Lt, hi'Eq⟩ := List.getElem_of_mem hop'Mem
            rw [List.length_take] at hi'Lt
            rw [List.getElem_take] at hi'Eq
            cases op' with
            | waitParity o'' p'' num'' r'' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
              obtain ⟨hoeq, hle1⟩ := hop'Ok; subst o''
              have hget' : g.pre[i']? = some (.waitParity o p'' num'' r'') := by
                rw [List.getElem?_eq_getElem (by omega), hi'Eq]
              have hcta' := evalThreadOrig_cta_pre (gi := gi) (t := tid.1) (q := q) hget'
              have ⟨ha', hn'⟩ := hactFrom tid i' _ _ _ _ hxs hcta'
              have hleZ := Aff.leQ_sound hle1 hq
              rw [Aff.eval_add] at hleZ
              have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
              rw [hc1] at hleZ
              exact ⟨i', by omega, ((num''.eval q 0) % 2).toNat, ha', by rw [hnumEq, hn']; linarith⟩
            | _ => cases hop'Ok
        | wgWait w rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitParity.injEq] at hEv
          obtain ⟨⟨hoEq, hpEq⟩, hnumEq⟩ := hEv; subst hoEq; subst hpEq
          exact ⟨by rw [hnumEq]; rfl, Or.inl (by omega)⟩
        | _ => simp [AffOp.evalAct] at hEv
      · -- loop
        cases op with
        | waitParity o' p' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitParity.injEq] at hEv
          obtain ⟨⟨hoEq, hpEq⟩, hnumEq⟩ := hEv; subst o'
          have hzi : (AffOp.waitParity o p' num' r', oi) ∈ lp.body.zipIdx := by
            have hk' : oi < lp.body.zipIdx.length := by simpa using hoiLt
            have h1 := List.getElem_mem hk'
            rw [List.getElem_zipIdx] at h1
            have h2 := List.getElem?_eq_getElem hoiLt
            rw [hop] at h2; injection h2 with h2'
            simpa [h2'] using h1
          have hok := List.all_eq_true.mp (by have h := hlpW lp hlp; unfold checkAffOpsWellNumbered at h; exact h) _ hzi
          simp only [hlp, BEq.rfl, ↓reduceIte, show (1 == 0) = false from rfl, Bool.false_eq_true,
            Bool.and_eq_true] at hok
          obtain ⟨hok0, hokPos⟩ := hok
          refine ⟨by rw [hpEq, hnumEq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), ?_⟩
          have hjZ : (j : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + lp.tC := by
            have h1 := Aff.leQ_sound (hbody lp hlp).2 hq
            simp only [Aff.eval, Aff.const, zero_mul, add_zero] at h1
            omega
          by_cases hj0 : j = 0
          · subst hj0
            simp only [Bool.or_eq_true] at hok0
            rcases hok0 with (hle0 | hexBody) | hexPre
            · left; rw [hnumEq]; have := Aff.leQ_sound hle0 hq; rw [Aff.eval_atJ0] at this; simpa [Aff.eval, Aff.const] using this
            · right
              obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hexBody
              obtain ⟨oi', hoi'Lt, hoi'Eq⟩ := List.getElem_of_mem hop'Mem
              rw [List.length_take] at hoi'Lt; rw [List.getElem_take] at hoi'Eq
              cases op' with
              | waitParity o'' p'' num'' r'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
                obtain ⟨hoeq, hle1⟩ := hop'Ok; subst o''
                have hget' : lp.body[oi']? = some (.waitParity o p'' num'' r'') := by
                  rw [List.getElem?_eq_getElem (by omega), hoi'Eq]
                have hcta' := evalThreadOrig_cta_loop (gi := gi) (t := tid.1) (q := q) hlp hj hget'
                have ⟨ha', hn'⟩ := hactFrom tid (g.pre.length + 0 * lp.body.length + oi') _ _ _ _ hxs hcta'
                have hleZ := Aff.leQ_sound hle1 hq
                rw [Aff.eval_add, Aff.eval_atJ0, Aff.eval_atJ0] at hleZ
                have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
                rw [hc1] at hleZ
                exact ⟨g.pre.length + 0 * lp.body.length + oi', by omega, ((num''.eval q 0) % 2).toNat, ha', by rw [hnumEq, hn']; linarith⟩
              | _ => cases hop'Ok
            · right
              obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hexPre
              obtain ⟨oi', hoi'Lt, hoi'Eq⟩ := List.getElem_of_mem hop'Mem
              cases op' with
              | waitParity o'' p'' num'' r'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
                obtain ⟨hoeq, hle1⟩ := hop'Ok; subst o''
                have hget' : g.pre[oi']? = some (.waitParity o p'' num'' r'') := by
                  rw [List.getElem?_eq_getElem hoi'Lt, hoi'Eq]
                have hcta' := evalThreadOrig_cta_pre (gi := gi) (t := tid.1) (q := q) hget'
                have ⟨ha', hn'⟩ := hactFrom tid oi' _ _ _ _ hxs hcta'
                have hleZ := Aff.leQ_sound hle1 hq
                rw [Aff.eval_add, Aff.eval_atJ0] at hleZ
                have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
                rw [hc1] at hleZ
                exact ⟨oi', by omega, ((num''.eval q 0) % 2).toNat, ha', by rw [hnumEq, hn']; linarith⟩
              | _ => cases hop'Ok
          · -- `j ≥ 1`: set `j' = j - 1`
            have hj'Lt : ((j - 1 : Nat) : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + (lp.tC - 1) := by omega
            have hsh : ∀ (e : Aff), (e.shiftJ 1).eval q (j - 1) = e.eval q j := by
              intro e; rw [Aff.eval_shiftJ]; unfold Aff.eval
              have : ((j - 1 : Nat) : ℤ) + 1 = (j : ℤ) := by omega
              rw [this]
            simp only [Bool.or_eq_true] at hokPos
            rcases hokPos with (hle0 | hexSame) | hexPrev
            · left; rw [hnumEq]
              have := Aff.leOn_sound hle0 hq hj'Lt
              rw [hsh] at this; simpa [Aff.eval, Aff.const] using this
            · right
              obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hexSame
              obtain ⟨oi', hoi'Lt, hoi'Eq⟩ := List.getElem_of_mem hop'Mem
              rw [List.length_take] at hoi'Lt; rw [List.getElem_take] at hoi'Eq
              cases op' with
              | waitParity o'' p'' num'' r'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
                obtain ⟨hoeq, hle1⟩ := hop'Ok; subst o''
                have hget' : lp.body[oi']? = some (.waitParity o p'' num'' r'') := by
                  rw [List.getElem?_eq_getElem (by omega), hoi'Eq]
                have hcta' := evalThreadOrig_cta_loop (gi := gi) (t := tid.1) (q := q) hlp hj hget'
                have ⟨ha', hn'⟩ := hactFrom tid (g.pre.length + j * lp.body.length + oi') _ _ _ _ hxs hcta'
                have hleZ := Aff.leOn_sound hle1 hq hj'Lt
                rw [Aff.eval_add, hsh, hsh] at hleZ
                have hc1 : (Aff.const 1).eval q (j - 1) = 1 := by simp [Aff.eval, Aff.const]
                rw [hc1] at hleZ
                exact ⟨g.pre.length + j * lp.body.length + oi', by omega, ((num''.eval q j) % 2).toNat, ha', by rw [hnumEq, hn']; linarith⟩
              | _ => cases hop'Ok
            · right
              obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hexPrev
              obtain ⟨oi', hoi'Lt, hoi'Eq⟩ := List.getElem_of_mem hop'Mem
              cases op' with
              | waitParity o'' p'' num'' r'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
                obtain ⟨hoeq, hle1⟩ := hop'Ok; subst o''
                have hget' : lp.body[oi']? = some (.waitParity o p'' num'' r'') := by
                  rw [List.getElem?_eq_getElem hoi'Lt, hoi'Eq]
                have hcta' := evalThreadOrig_cta_loop (gi := gi) (t := tid.1) (q := q) hlp (by omega : j - 1 < _) hget'
                have ⟨ha', hn'⟩ := hactFrom tid (g.pre.length + (j - 1) * lp.body.length + oi') _ _ _ _ hxs hcta'
                have hleZ := Aff.leOn_sound hle1 hq hj'Lt
                rw [Aff.eval_add, hsh] at hleZ
                have hc1 : (Aff.const 1).eval q (j - 1) = 1 := by simp [Aff.eval, Aff.const]
                rw [hc1] at hleZ
                have hmulLt : (j - 1) * lp.body.length + oi' < j * lp.body.length := by
                  have h1 : j * lp.body.length = (j - 1 + 1) * lp.body.length := by congr 1; omega
                  rw [h1, Nat.succ_mul]; omega
                exact ⟨g.pre.length + (j - 1) * lp.body.length + oi', by omega, ((num''.eval q (j - 1)) % 2).toNat, ha', by rw [hnumEq, hn']; linarith⟩
              | _ => cases hop'Ok
        | wgWait w rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitParity.injEq] at hEv
          obtain ⟨⟨hoEq, hpEq⟩, hnumEq⟩ := hEv; subst hoEq; subst hpEq
          exact ⟨by rw [hnumEq]; rfl, Or.inl (by omega)⟩
        | _ => simp [AffOp.evalAct] at hEv
      · -- post
        cases op with
        | waitParity o' p' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitParity.injEq] at hEv
          obtain ⟨⟨hoEq, hpEq⟩, hnumEq⟩ := hEv; subst o'
          have hzi : (AffOp.waitParity o p' num' r', oi) ∈ g.post.zipIdx := by
            have hk' : oi < g.post.zipIdx.length := by simpa using hoiLt
            have h1 := List.getElem_mem hk'
            rw [List.getElem_zipIdx] at h1
            have h2 := List.getElem?_eq_getElem hoiLt
            rw [hop] at h2; injection h2 with h2'
            simpa [h2'] using h1
          have hok := List.all_eq_true.mp (by unfold checkAffOpsWellNumbered at hpostW; exact hpostW) _ hzi
          simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true,
            ↓reduceIte, Bool.or_eq_true] at hok
          refine ⟨by rw [hpEq, hnumEq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), ?_⟩
          rcases hok with ((hle0 | hexPost) | hexLp) | hexPre
          · left; rw [hnumEq]; simpa [Aff.eval, Aff.const] using Aff.leQ_sound hle0 hq
          · right
            obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hexPost
            obtain ⟨oi', hoi'Lt, hoi'Eq⟩ := List.getElem_of_mem hop'Mem
            rw [List.length_take] at hoi'Lt; rw [List.getElem_take] at hoi'Eq
            cases op' with
            | waitParity o'' p'' num'' r'' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
              obtain ⟨hoeq, hle1⟩ := hop'Ok; subst o''
              have hget' : g.post[oi']? = some (.waitParity o p'' num'' r'') := by
                rw [List.getElem?_eq_getElem (by omega), hoi'Eq]
              have hcta' := evalThreadOrig_cta_post (gi := gi) (t := tid.1) (q := q) hget'
              have ⟨ha', hn'⟩ := hactFrom tid _ _ _ _ _ hxs hcta'
              have hleZ := Aff.leQ_sound hle1 hq
              rw [Aff.eval_add] at hleZ
              have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
              rw [hc1] at hleZ
              exact ⟨g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi',
                by omega, ((num''.eval q 0) % 2).toNat, ha', by rw [hnumEq, hn']; linarith⟩
            | _ => cases hop'Ok
          · right
            cases hlp : g.loop? with
            | none => rw [hlp] at hexLp; cases hexLp
            | some lp =>
              rw [hlp] at hexLp
              obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hexLp
              obtain ⟨oi', hoi'Lt, hoi'Eq⟩ := List.getElem_of_mem hop'Mem
              cases op' with
              | waitParity o'' p'' num'' r'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
                obtain ⟨hoeq, hle1⟩ := hop'Ok; subst o''
                have hget' : lp.body[oi']? = some (.waitParity o p'' num'' r'') := by
                  rw [List.getElem?_eq_getElem hoi'Lt, hoi'Eq]
                have hpos := Aff.leQ_sound (hbody lp hlp).2 hq
                simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hpos
                set nT := (lp.tQ * (q : ℤ) + lp.tC).toNat
                have hnTpos : 1 ≤ nT := by omega
                have hcta' := evalThreadOrig_cta_loop (gi := gi) (t := tid.1) (q := q) hlp (j := nT - 1) (by omega) hget'
                have ⟨ha', hn'⟩ := hactFrom tid _ _ _ _ _ hxs hcta'
                have hleZ := Aff.leQ_sound hle1 hq
                rw [Aff.eval_add] at hleZ
                have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
                rw [hc1] at hleZ
                have hlastEq : ((nT - 1 : Nat) : ℤ) = (lp.tQ : ℤ) * (q : ℤ) + (lp.tC - 1) := by omega
                have hatLast : ({ aQ := num''.aQ + num''.aJ * (lp.tQ : ℤ), aJ := 0, aC := num''.aC + num''.aJ * (lp.tC - 1) } : Aff).eval q 0 =
                    num''.eval q (nT - 1) := by
                  unfold Aff.eval; rw [hlastEq]; ring
                rw [hatLast] at hleZ
                have hmulLt : (nT - 1) * lp.body.length + oi' < nT * lp.body.length := by
                  have h1 : nT * lp.body.length = (nT - 1 + 1) * lp.body.length := by congr 1; omega
                  rw [h1, Nat.succ_mul]; omega
                rw [hlp] at hidxEq; dsimp only at hidxEq
                exact ⟨g.pre.length + (nT - 1) * lp.body.length + oi',
                  by dsimp only [nT] at hmulLt ⊢; omega, ((num''.eval q (nT - 1)) % 2).toNat, ha', by rw [hnumEq, hn']; linarith⟩
              | _ => cases hop'Ok
          · right
            obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hexPre
            obtain ⟨oi', hoi'Lt, hoi'Eq⟩ := List.getElem_of_mem hop'Mem
            cases op' with
            | waitParity o'' p'' num'' r'' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
              obtain ⟨hoeq, hle1⟩ := hop'Ok; subst o''
              have hget' : g.pre[oi']? = some (.waitParity o p'' num'' r'') := by
                rw [List.getElem?_eq_getElem hoi'Lt, hoi'Eq]
              have hcta' := evalThreadOrig_cta_pre (gi := gi) (t := tid.1) (q := q) hget'
              have ⟨ha', hn'⟩ := hactFrom tid oi' _ _ _ _ hxs hcta'
              have hleZ := Aff.leQ_sound hle1 hq
              rw [Aff.eval_add] at hleZ
              have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
              rw [hc1] at hleZ
              exact ⟨oi', by omega, ((num''.eval q 0) % 2).toNat, ha', by rw [hnumEq, hn']; linarith⟩
            | _ => cases hop'Ok
        | wgWait w rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitParity.injEq] at hEv
          obtain ⟨⟨hoEq, hpEq⟩, hnumEq⟩ := hEv; subst hoEq; subst hpEq
          exact ⟨by rw [hnumEq]; rfl, Or.inl (by omega)⟩
        | _ => simp [AffOp.evalAct] at hEv
    · simp at hget
    · -- copy thread: `[waitParity cidObj 0 @ 0, contrib o bytes @ num]`
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
      subst hcpEq
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, SyncAct.waitParity.injEq] at hget
        obtain ⟨_, ⟨rfl, rfl⟩, hnum0⟩ := hget
        exact ⟨by rw [← hnum0]; rfl, Or.inl (by omega)⟩
      | succ i' =>
        cases i' with
        | zero => simp at hget
        | succ _ => simp at hget
  · -- `round`
    intro tid i o hact
    obtain ⟨xs, orig, hxs, hget⟩ := hactOf tid i (.waitRound o) hact
    rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨ht, gi, g, hfind, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, t0, _, gi, g, hfind, hcpMem⟩
    · have hgMem : g ∈ AS.groups := by
        have hm := List.mem_of_find?_eq_some hfind
        obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
        simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
        have := (Prod.mk.inj hkz).1; rw [← this]; exact List.getElem_mem hk
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      have ⟨hpreW, hlpW, hpostW⟩ := hchkG g hgMem
      rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
        ⟨hiLt, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, hj, hoiLt, hidxEq, op, hop, _, hEv⟩ | ⟨oi, hidxEq, hoiLt, op, hop, _, hEv⟩
      · cases op with
        | waitRound o' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitRound.injEq] at hEv
          obtain ⟨rfl, hnumEq⟩ := hEv
          have hzi : (AffOp.waitRound o num' r', i) ∈ g.pre.zipIdx := by
            have hk' : i < g.pre.zipIdx.length := by simpa using hiLt
            have h1 := List.getElem_mem hk'; rw [List.getElem_zipIdx] at h1
            have h2 := List.getElem?_eq_getElem hiLt; rw [hop] at h2; injection h2 with h2'
            simpa [h2'] using h1
          have hok := List.all_eq_true.mp (by unfold checkAffOpsWellNumbered at hpreW; exact hpreW) _ hzi
          dsimp only at hok
          by_cases hi0 : i = 0
          · subst hi0; simp at hok
          · have hne0 : (i == 0) = false := beq_eq_false_iff_ne.mpr hi0
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok
            cases hpv : g.pre[i - 1]? with
            | none => rw [hpv] at hok; cases hok
            | some prevOp =>
              rw [hpv] at hok
              cases prevOp with
              | contrib o'' amt'' num'' r'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                obtain ⟨hoEq, hnEq⟩ := hok; subst hoEq; subst hnEq
                have hcta' := evalThreadOrig_cta_pre (gi := gi) (t := tid.1) (q := q) hpv
                have ⟨ha', hn'⟩ := hactFrom tid (i - 1) _ _ _ _ hxs hcta'
                exact ⟨amt'', by omega, ha', by rw [hn', hnumEq]⟩
              | _ => cases hok
        | _ => simp [AffOp.evalAct] at hEv
      · cases op with
        | waitRound o' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitRound.injEq] at hEv
          obtain ⟨rfl, hnumEq⟩ := hEv
          have hzi : (AffOp.waitRound o num' r', oi) ∈ lp.body.zipIdx := by
            have hk' : oi < lp.body.zipIdx.length := by simpa using hoiLt
            have h1 := List.getElem_mem hk'; rw [List.getElem_zipIdx] at h1
            have h2 := List.getElem?_eq_getElem hoiLt; rw [hop] at h2; injection h2 with h2'
            simpa [h2'] using h1
          have hok := List.all_eq_true.mp (by have h := hlpW lp hlp; unfold checkAffOpsWellNumbered at h; exact h) _ hzi
          dsimp only at hok
          by_cases hoi0 : oi = 0
          · subst hoi0; simp at hok
          · have hne0 : (oi == 0) = false := beq_eq_false_iff_ne.mpr hoi0
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok
            cases hpv : lp.body[oi - 1]? with
            | none => rw [hpv] at hok; cases hok
            | some prevOp =>
              rw [hpv] at hok
              cases prevOp with
              | contrib o'' amt'' num'' r'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                obtain ⟨hoEq, hnEq⟩ := hok; subst hoEq; subst hnEq
                have hcta' := evalThreadOrig_cta_loop (gi := gi) (t := tid.1) (q := q) hlp hj hpv
                have hidxPrev : g.pre.length + j * lp.body.length + (oi - 1) = i - 1 := by omega
                rw [hidxPrev] at hcta'
                have ⟨ha', hn'⟩ := hactFrom tid (i - 1) _ _ _ _ hxs hcta'
                exact ⟨amt'', by omega, ha', by rw [hn', hnumEq]⟩
              | _ => cases hok
        | _ => simp [AffOp.evalAct] at hEv
      · cases op with
        | waitRound o' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, SyncAct.waitRound.injEq] at hEv
          obtain ⟨rfl, hnumEq⟩ := hEv
          have hzi : (AffOp.waitRound o num' r', oi) ∈ g.post.zipIdx := by
            have hk' : oi < g.post.zipIdx.length := by simpa using hoiLt
            have h1 := List.getElem_mem hk'; rw [List.getElem_zipIdx] at h1
            have h2 := List.getElem?_eq_getElem hoiLt; rw [hop] at h2; injection h2 with h2'
            simpa [h2'] using h1
          have hok := List.all_eq_true.mp (by unfold checkAffOpsWellNumbered at hpostW; exact hpostW) _ hzi
          dsimp only at hok
          by_cases hoi0 : oi = 0
          · subst hoi0; simp at hok
          · have hne0 : (oi == 0) = false := beq_eq_false_iff_ne.mpr hoi0
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hok
            cases hpv : g.post[oi - 1]? with
            | none => rw [hpv] at hok; cases hok
            | some prevOp =>
              rw [hpv] at hok
              cases prevOp with
              | contrib o'' amt'' num'' r'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                obtain ⟨hoEq, hnEq⟩ := hok; subst hoEq; subst hnEq
                have hcta' := evalThreadOrig_cta_post (gi := gi) (t := tid.1) (q := q) hpv
                have hidxPrev : g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + (oi - 1) = i - 1 := by omega
                rw [hidxPrev] at hcta'
                have ⟨ha', hn'⟩ := hactFrom tid (i - 1) _ _ _ _ hxs hcta'
                exact ⟨amt'', by omega, ha', by rw [hn', hnumEq]⟩
              | _ => cases hok
        | _ => simp [AffOp.evalAct] at hEv
    · simp at hget
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
      subst hcpEq
      cases i with
      | zero => simp at hget
      | succ i' => cases i' with | zero => simp at hget | succ _ => simp at hget

/-- Helper: `hasContribTo (AS.evalAllThreads q) o = true` whenever some event in `evalAllThreadsOrig`
has `SyncAct.contrib o a`. -/
private theorem hasContribTo_of_orig_mem {AS : AffSpec} {q tid i o a : Nat} {n : ℤ}
    {xs : List (AffOrigin × SyncAct × ℤ)} {orig : AffOrigin}
    (hxs : (AS.evalAllThreadsOrig q)[tid]? = some xs)
    (hget : xs[i]? = some (orig, .contrib o a, n)) :
    DlfSummary.hasContribTo (AS.evalAllThreads q) o = true := by
  have hstrip := evalAllThreadsOrig_strip AS q
  have hxsU : (AS.evalAllThreads q)[tid]? = some (xs.map (·.2)) := by
    rw [← hstrip, Array.getElem?_map, hxs]; rfl
  obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp hxsU
  unfold DlfSummary.hasContribTo
  rw [Array.any_eq_true]
  refine ⟨tid, hlt, ?_⟩
  rw [heq, List.any_eq_true]
  refine ⟨(.contrib o a, n), List.mem_map.mpr ⟨(orig, .contrib o a, n), List.mem_of_getElem? hget, rfl⟩, by simp⟩

/-- Soundness of `AffSpec.checkEnough` for all `q ≥ 1`. -/
theorem AffSpec.enough_of_check {AS : AffSpec} {q : Nat} (hq : 1 ≤ q)
    (hpart : AS.checkPartition = true)
    (hnoCol : AS.objects.all (fun ob => ob.objId % 5 != 2 && ob.objId % 5 != 3) = true)
    (hchk : AS.checkEnough = true) :
    (AS.toSyncModel q).Enough (AS.toSyncPlan q) := by
  have ⟨_, hgrpsP, _⟩ := checkPartition_spec hpart
  have hstrip := evalAllThreadsOrig_strip AS q
  have hsz : (AS.evalAllThreadsOrig q).size = (AS.evalAllThreads q).size := by
    rw [← hstrip, Array.size_map]
  have hnotStatic23 : ∀ o, (o % 5 = 2 ∨ o % 5 = 3) → AS.objects.find? (·.objId == o) = none := by
    intro o ho
    rw [List.find?_eq_none]
    intro ob hob
    have h1 := List.all_eq_true.mp hnoCol ob hob
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1 ⊢
    intro heq; subst heq; rcases ho with h2 | h3 <;> [exact h1.1 h2; exact h1.2 h3]
  have hphAJ0 : ∀ ob ∈ AS.objects, ob.phases.aJ = 0 := by
    unfold AffSpec.checkEnough at hchk
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hchk
    exact hchk.1
  have hchkGrps : ∀ g ∈ AS.groups,
      let chkOps (sec : Nat) (ops : List AffOp) : Bool :=
        let (tQ, tC) := g.secDom sec
        ops.all fun op =>
          match op with
          | .waitParity o _ num _ | .waitRound o num _ =>
            match AS.objects.find? (·.objId == o) with
            | some ob => Aff.ltOn num ob.phases tQ tC
            | none => false
          | .wgWait w round _ =>
            Aff.nonnegOn round tQ tC &&
            (ops.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false) ||
             (sec == 2 && g.pre.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false)))
          | _ => true
      chkOps 0 g.pre = true ∧
      (∀ lp, g.loop? = some lp → chkOps 1 lp.body = true) ∧
      chkOps 2 g.post = true := by
    intro g hg
    unfold AffSpec.checkEnough at hchk
    have h2 : (AS.groups.all _ = true) := (Bool.and_eq_true _ _).mp hchk |>.2
    have hg' := List.all_eq_true.mp h2 g hg
    simp only [Bool.and_eq_true] at hg'
    refine ⟨?_, ?_, ?_⟩
    · simpa only [] using checkOpsEnough_implies_all hg'.1.1
    · intro lp hlp; have h := hg'.1.2; rw [hlp] at h; simpa only [] using checkOpsEnough_implies_all h
    · simpa only [] using checkOpsEnough_implies_all hg'.2
  -- Unified helper for any CTA op wait at `(gi, g, t, sec, j)`
  have hctaWait : ∀ {t gi sec j : Nat} {g : AffGroup} {ops : List AffOp} {op : AffOp}
      {o : Nat} {a : SyncAct} {n : ℤ},
      t < AS.ntid →
      AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some (g, gi) →
      (∀ (op' : AffOp), op' ∈ ops → ∃ (idx : Nat) (orig : AffOrigin), (g.evalThreadOrig gi t q).1[idx]? = some (orig, (op'.evalAct t q j).1)) →
      (j : ℤ) < ((g.secDom sec).1 : ℤ) * (q : ℤ) + (g.secDom sec).2 →
      ((op.evalAct t q j).1 = (a, n)) →
      ((∃ p, a = .waitParity o p) ∨ a = .waitRound o) →
      (match op with
        | .waitParity o' _ num _ | .waitRound o' num _ =>
          match AS.objects.find? (·.objId == o') with
          | some ob => Aff.ltOn num ob.phases (g.secDom sec).1 (g.secDom sec).2
          | none => false
        | .wgWait w round _ =>
          Aff.nonnegOn round (g.secDom sec).1 (g.secDom sec).2 &&
          (ops.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false) ||
           (sec == 2 && g.pre.any (fun | .wgIssue w' r' _ => w' == w && r' == round | _ => false)))
        | _ => true) = true →
      n < ((AS.toSyncPlan q).phases o : ℤ) := by
    intro t gi sec j g ops op o a n ht hfind hexOps hjZ hEv haW hopChk
    cases op with
    | waitParity o' p' num' r' =>
      simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
      have hoEq : o' = o := by
        rcases haW with ⟨p, hp⟩ | hr
        · rw [← hEv.1] at hp; injection hp
        · rw [← hEv.1] at hr; cases hr
      subst hoEq
      dsimp only at hopChk
      cases hfo : AS.objects.find? (·.objId == o') with
      | none => rw [hfo] at hopChk; cases hopChk
      | some ob =>
        rw [hfo] at hopChk
        have hlt := Aff.ltOn_sound hopChk hq hjZ
        have haJ0 := hphAJ0 ob (List.mem_of_find?_eq_some hfo)
        have hphEq : ob.phases.eval q j = ob.phases.eval q 0 := by simp [Aff.eval, haJ0]
        rw [hphEq] at hlt
        unfold AffSpec.toSyncPlan; dsimp only; rw [hfo, ← hEv.2]; dsimp only; omega
    | waitRound o' num' r' =>
      simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
      have hoEq : o' = o := by
        rcases haW with ⟨p, hp⟩ | hr
        · rw [← hEv.1] at hp; cases hp
        · rw [← hEv.1] at hr; injection hr
      subst hoEq
      dsimp only at hopChk
      cases hfo : AS.objects.find? (·.objId == o') with
      | none => rw [hfo] at hopChk; cases hopChk
      | some ob =>
        rw [hfo] at hopChk
        have hlt := Aff.ltOn_sound hopChk hq hjZ
        have haJ0 := hphAJ0 ob (List.mem_of_find?_eq_some hfo)
        have hphEq : ob.phases.eval q j = ob.phases.eval q 0 := by simp [Aff.eval, haJ0]
        rw [hphEq] at hlt
        unfold AffSpec.toSyncPlan; dsimp only; rw [hfo, ← hEv.2]; dsimp only; omega
    | wgWait w rd r' =>
      simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
      have hoEq : wgObjId w (rd.eval q j).toNat = o := by
        rcases haW with ⟨p, hp⟩ | hr
        · rw [← hEv.1] at hp; injection hp
        · rw [← hEv.1] at hr; cases hr
      subst hoEq
      dsimp only at hopChk
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hopChk
      have hcTo : DlfSummary.hasContribTo (AS.evalAllThreads q) (wgObjId w (rd.eval q j).toNat) = true := by
        rcases hopChk.2 with h1 | h2
        · obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp h1
          cases op' with
          | wgIssue w' rd' r'' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
            obtain ⟨rfl, rfl⟩ := hop'Ok
            obtain ⟨idx', orig', hget'⟩ := hexOps (.wgIssue w' rd' r'') hop'Mem
            exact hasContribTo_of_orig_mem (evalAllThreadsOrig_cta_get ht hfind) hget'
          | _ => cases hop'Ok
        · obtain ⟨hsec2, hpreAny⟩ := h2
          have hsecEq : sec = 2 := beq_iff_eq.mp hsec2
          subst hsecEq
          have hj0 : j = 0 := by simp [AffGroup.secDom] at hjZ; omega
          subst hj0
          obtain ⟨op', hop'Mem, hop'Ok⟩ := List.any_eq_true.mp hpreAny
          obtain ⟨oi', hoi'Lt, hoi'Eq⟩ := List.getElem_of_mem hop'Mem
          cases op' with
          | wgIssue w' rd' r'' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hop'Ok
            obtain ⟨rfl, rfl⟩ := hop'Ok
            have hgetIss : g.pre[oi']? = some (.wgIssue w' rd' r'') := by
              rw [List.getElem?_eq_getElem hoi'Lt, hoi'Eq]
            exact hasContribTo_of_orig_mem (evalAllThreadsOrig_cta_get ht hfind)
              (evalThreadOrig_cta_pre hgetIss)
          | _ => cases hop'Ok
      have hmod3 : wgObjId w (rd.eval q j).toNat % 5 = 3 := by unfold wgObjId; omega
      unfold AffSpec.toSyncPlan; dsimp only
      rw [hnotStatic23 _ (Or.inr hmod3), hcTo, ← hEv.2]
      simp [hmod3]
    | _ =>
      simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
      rcases haW with ⟨p, hp⟩ | hr <;> (rw [← hEv.1] at *; cases ‹_›)
  intro o e hw
  have hltO : e.1.1 < (AS.evalAllThreadsOrig q).size := by omega
  have hxsEq : (AS.evalAllThreads q)[e.1.1]'e.1.2 =
      ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).map (·.2) := by
    have := congrArg (fun arr => arr[e.1.1]?) hstrip
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem e.1.2, Array.getElem?_eq_getElem hltO,
      Option.map_some, Option.some.injEq] at this
    exact this.symm
  have hxs : (AS.evalAllThreadsOrig q)[e.1.1]? = some ((AS.evalAllThreadsOrig q)[e.1.1]'hltO) :=
    Array.getElem?_eq_getElem hltO
  have hwaitEq := SyncModel.waitObj?_eq.mp hw
  cases hget : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]? with
  | none =>
    rcases hwaitEq with ⟨p, hact⟩ | hact <;>
      (unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact;
       rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact; cases hact)
  | some triple =>
    rcases triple with ⟨orig, a', n'⟩
    have haW : (∃ p, a' = .waitParity o p) ∨ a' = .waitRound o := by
      rcases hwaitEq with ⟨p, hact⟩ | hact
      · unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
        rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact
        exact Or.inl ⟨p, hact⟩
      · unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
        rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact
        exact Or.inr hact
    have hnum : (AS.toSyncPlan q).num e = n' := by
      unfold AffSpec.toSyncPlan; dsimp only
      rw [hxsEq, List.getElem?_map, hget]; rfl
    rw [hnum]
    rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨ht, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, t0, ht0, gi, g, hfind, hcpMem⟩
    · have hgMem : g ∈ AS.groups := by
        have hm := List.mem_of_find?_eq_some hfind
        obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
        simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
        have := (Prod.mk.inj hkz).1; rw [← this]; exact List.getElem_mem hk
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      have ⟨hgPre, hgLp, hgPost⟩ := hchkGrps g hgMem
      rw [hxsDef] at hget
      rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
        ⟨_, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, hj, _, _, op, hop, _, hEv⟩ | ⟨_, _, _, op, hop, _, hEv⟩
      · exact hctaWait (sec := 0) (j := 0) (ops := g.pre) (op := op) ht hfind
          (fun op' hm => by
            obtain ⟨oi', hoi', heq'⟩ := List.getElem_of_mem hm
            exact ⟨oi', _, evalThreadOrig_cta_pre (by rw [List.getElem?_eq_getElem hoi', heq'])⟩)
          (by simp [AffGroup.secDom]) hEv.symm haW
          (List.all_eq_true.mp hgPre op (List.mem_of_getElem? hop))
      · have hjZ : (j : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + lp.tC := by
          have h1 := Aff.leQ_sound (hbody lp hlp).2 hq
          simp only [Aff.eval, Aff.const, zero_mul, add_zero] at h1; omega
        exact hctaWait (sec := 1) (j := j) (ops := lp.body) (op := op) ht hfind
          (fun op' hm => by
            obtain ⟨oi', hoi', heq'⟩ := List.getElem_of_mem hm
            exact ⟨_, _, evalThreadOrig_cta_loop hlp hj (by rw [List.getElem?_eq_getElem hoi', heq'])⟩)
          (by simp [AffGroup.secDom, hlp]; exact hjZ) hEv.symm haW
          (List.all_eq_true.mp (hgLp lp hlp) op (List.mem_of_getElem? hop))
      · exact hctaWait (sec := 2) (j := 0) (ops := g.post) (op := op) ht hfind
          (fun op' hm => by
            obtain ⟨oi', hoi', heq'⟩ := List.getElem_of_mem hm
            exact ⟨_, _, evalThreadOrig_cta_post (by rw [List.getElem?_eq_getElem hoi', heq'])⟩)
          (by simp [AffGroup.secDom]) hEv.symm haW
          (List.all_eq_true.mp hgPost op (List.mem_of_getElem? hop))
    · rw [hxsNil] at hget; cases hget
    · obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', _, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
      rw [hcpEq] at hget
      cases hi0 : e.2 with
      | zero =>
        rw [hi0] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
        have hoEq : copyObjId (2 * (sb + t0 + ss * j)) = o := by
          rcases haW with ⟨p, hp⟩ | hr
          · rw [← hget.2.1] at hp; injection hp
          · rw [← hget.2.1] at hr; cases hr
        subst hoEq
        have hcta0 : (AS.evalAllThreadsOrig q)[t0]? = some (g.evalThreadOrig gi t0 q).1 :=
          evalAllThreadsOrig_cta_get ht0 hfind
        have hcTo : DlfSummary.hasContribTo (AS.evalAllThreads q) (copyObjId (2 * (sb + t0 + ss * j))) = true := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · obtain ⟨rfl, hpre⟩ := h0 rfl
            exact hasContribTo_of_orig_mem hcta0 (evalThreadOrig_cta_pre hpre)
          · obtain ⟨lp, hlp, hj, hbd⟩ := h1 rfl
            exact hasContribTo_of_orig_mem hcta0 (evalThreadOrig_cta_loop hlp hj hbd)
          · obtain ⟨rfl, hpst⟩ := h2 rfl
            exact hasContribTo_of_orig_mem hcta0 (evalThreadOrig_cta_post hpst)
        have hmod2 : copyObjId (2 * (sb + t0 + ss * j)) % 5 = 2 := by unfold copyObjId; omega
        unfold AffSpec.toSyncPlan; dsimp only
        rw [hnotStatic23 _ (Or.inl hmod2), hcTo, ← hget.2.2]
        simp [hmod2]
      | succ i' =>
        rw [hi0] at hget
        cases i' with
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
          rcases haW with ⟨p, hp⟩ | hr <;> (rw [← hget.2.1] at *; cases ‹_›)
        | succ _ => simp at hget

private theorem checkOpsRankProg_step {tQ : Nat} {tC : ℤ} {ops : List AffOp}
    (h : checkOpsRankProg tQ tC ops = true) {i : Nat} {a b : AffOp}
    (ha : ops[i]? = some a) (hb : ops[i + 1]? = some b) :
    Aff.ltOn a.rankOf b.rankOf tQ tC = true := by
  induction ops generalizing i with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil => cases i <;> simp at ha hb
    | cons y rest =>
      unfold checkOpsRankProg at h
      simp only [Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb
        subst ha; subst hb; exact h.1
      | succ i' =>
        simp only [List.getElem?_cons_succ] at ha hb
        exact ih h.2 ha hb

private theorem foldl_min_le_init (xs : List (Nat × Nat × Nat)) (acc : Nat) :
    xs.foldl (fun a x => min a x.2.1) acc ≤ acc := by
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min acc x.2.1)) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem (xs : List (Nat × Nat × Nat)) (acc : Nat) {y : Nat × Nat × Nat} (hy : y ∈ xs) :
    xs.foldl (fun a x => min a x.2.1) acc ≤ y.2.1 := by
  induction xs generalizing acc with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact le_trans (foldl_min_le_init xs (min acc y.2.1)) (Nat.min_le_right _ _)
    · exact ih (min acc x.2.1) hmem

private theorem list_nodup_key_eq {α β : Type} {xs : List α} {f : α → β}
    (hnd : (xs.map f).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hfeq : f a = f b) : a = b := by
  obtain ⟨k1, hk1, heq1⟩ := List.getElem_of_mem ha
  obtain ⟨k2, hk2, heq2⟩ := List.getElem_of_mem hb
  have hkeq : k1 = k2 := by
    have hmEq : (xs.map f)[k1]'(by simpa using hk1) = (xs.map f)[k2]'(by simpa using hk2) := by
      simp only [List.getElem_map, heq1, heq2]; exact hfeq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨k1, by simpa using hk1⟩) (a₂ := ⟨k2, by simpa using hk2⟩) hmEq)
  subst hkeq; exact heq1.symm.trans heq2

/-- Unified `copySlot` injectivity across all `tmaCopy` ops in `AS.groups`. -/
private theorem checkCopySlots_inj_all {AS : AffSpec} (hcs : AS.checkCopySlots = true)
    {gi₁ gi₂ sec₁ sec₂ oi₁ oi₂ t₁ t₂ j₁ j₂ : Nat} {o₁ o₂ sb₁ sb₂ ss₁ ss₂ b₁ b₂ : Nat} {n₁ n₂ r₁ r₂ : Aff}
    (hop1 : AS.opAt? gi₁ sec₁ oi₁ = some (.tmaCopy o₁ sb₁ ss₁ b₁ n₁ r₁)) (hs1 : sec₁ < 3)
    (hj01 : sec₁ ≠ 1 → j₁ = 0) (ht1 : t₁ < 1024)
    (hop2 : AS.opAt? gi₂ sec₂ oi₂ = some (.tmaCopy o₂ sb₂ ss₂ b₂ n₂ r₂)) (hs2 : sec₂ < 3)
    (hj02 : sec₂ ≠ 1 → j₂ = 0) (ht2 : t₂ < 1024)
    (heq : copyObjId (2 * (sb₁ + t₁ + ss₁ * j₁)) = copyObjId (2 * (sb₂ + t₂ + ss₂ * j₂))) :
    gi₁ = gi₂ ∧ sec₁ = sec₂ ∧ oi₁ = oi₂ ∧ t₁ = t₂ ∧ j₁ = j₂ := by
  unfold AffSpec.checkCopySlots at hcs
  set allSlots : List (Nat × Nat × Nat) := AS.groups.flatMap fun g =>
    let f (sec : Nat) (ops : List AffOp) := ops.filterMap fun
      | .tmaCopy _ sb ss _ _ _ => some (sec, sb, ss)
      | _ => none
    f 0 g.pre ++ (match g.loop? with | none => [] | some lp => f 1 lp.body) ++ f 2 g.post
  set loopSlots := allSlots.filter (fun x => x.1 == 1)
  set nonLoopSlots := allSlots.filter (fun x => x.1 != 1)
  set stride : Nat := match loopSlots with | (_, _, ss) :: _ => ss | [] => 1024
  set minLoopSb : Nat := match loopSlots with | (_, sb0, _) :: rest => rest.foldl (fun acc x => min acc x.2.1) sb0 | [] => 0
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hcs
  obtain ⟨⟨⟨⟨⟨hStrPos, hStrMod⟩, hAllOk⟩, hNdNonLoop0⟩, hNdLoop0⟩, hSep0⟩ := hcs
  have hNdNonLoop : (nonLoopSlots.map (·.2.1)).Nodup :=
    hNdNonLoop0.elim isStrictlyInc_nodup fastNodup_nodup
  have hNdLoop : (loopSlots.map (fun x => x.2.1 % stride)).Nodup :=
    hNdLoop0.elim isStrictlyInc_nodup fastNodup_nodup
  have hSep : (loopSlots.isEmpty = true ∨ ∀ x ∈ nonLoopSlots, x.2.1 < minLoopSb) ∨
      (allSlots.map (fun x => x.2.1 % stride)).Nodup :=
    hSep0.imp id (fun h => h.elim isStrictlyInc_nodup fastNodup_nodup)
  -- Tagged list `(gi, sec, oi, sb, ss)` whose projection to `(sec, sb, ss)` equals `allSlots`
  let tagList : List (Nat × Nat × Nat × Nat × Nat) :=
    (AS.groups.zipIdx).flatMap fun (g, gi) =>
      let f (sec : Nat) (ops : List AffOp) := ops.zipIdx.filterMap fun
        | (.tmaCopy _ sb ss _ _ _, oi) => some (gi, sec, oi, sb, ss)
        | _ => none
      f 0 g.pre ++ (match g.loop? with | none => [] | some lp => f 1 lp.body) ++ f 2 g.post
  have hproj : tagList.map (fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2)) = allSlots := by
    have hfMap : ∀ (gi sec : Nat) (ops : List AffOp),
        ((ops.zipIdx.filterMap fun
          | (.tmaCopy _ sb ss _ _ _, oi) => some (gi, sec, oi, sb, ss)
          | _ => none).map (fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2))) =
        (ops.filterMap fun
          | .tmaCopy _ sb ss _ _ _ => some (sec, sb, ss)
          | _ => none) := by
      intro gi sec ops
      suffices ∀ (off : Nat),
          (((ops.zipIdx off).filterMap fun
            | (.tmaCopy _ sb ss _ _ _, oi) => some (gi, sec, oi, sb, ss)
            | _ => none).map (fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2))) =
          (ops.filterMap fun
            | .tmaCopy _ sb ss _ _ _ => some (sec, sb, ss)
            | _ => none) from this 0
      induction ops with
      | nil => intro _; rfl
      | cons x xs ih => intro off; cases x <;> simp [List.zipIdx_cons, ih]
    suffices ∀ (gs : List AffGroup) (off : Nat),
        (((gs.zipIdx off).flatMap fun (g, gi) =>
          let f (sec : Nat) (ops : List AffOp) := ops.zipIdx.filterMap fun
            | (.tmaCopy _ sb ss _ _ _, oi) => some (gi, sec, oi, sb, ss)
            | _ => none
          f 0 g.pre ++ (match g.loop? with | none => [] | some lp => f 1 lp.body) ++ f 2 g.post).map
            (fun x => (x.2.1, x.2.2.2.1, x.2.2.2.2))) =
        (gs.flatMap fun g =>
          let f (sec : Nat) (ops : List AffOp) := ops.filterMap fun
            | .tmaCopy _ sb ss _ _ _ => some (sec, sb, ss)
            | _ => none
          f 0 g.pre ++ (match g.loop? with | none => [] | some lp => f 1 lp.body) ++ f 2 g.post) from this AS.groups 0
    intro gs; induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
      intro off
      simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append]
      rw [hfMap, hfMap, ih (off + 1)]
      cases g.loop? with
      | none => simp
      | some lp => simp [hfMap]
  have hmemTag : ∀ {gi sec oi o sb ss b : Nat} {n r : Aff},
      AS.opAt? gi sec oi = some (.tmaCopy o sb ss b n r) → sec < 3 →
      (gi, sec, oi, sb, ss) ∈ tagList := by
    intro gi sec oi o sb ss b n r hop hsec
    unfold AffSpec.opAt? at hop
    cases hgi : AS.groups[gi]? with
    | none => rw [hgi] at hop; cases hop
    | some g =>
      rw [hgi] at hop
      obtain ⟨hgiLt, hgiEq⟩ := List.getElem?_eq_some_iff.mp hgi
      have hgzMem : (g, gi) ∈ AS.groups.zipIdx := by
        have hk' : gi < AS.groups.zipIdx.length := by simpa using hgiLt
        simpa [List.getElem_zipIdx, hgiEq] using List.getElem_mem hk'
      apply List.mem_flatMap.mpr
      refine ⟨(g, gi), hgzMem, ?_⟩
      have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
      rcases hsec3 with rfl | rfl | rfl
      · simp only [BEq.rfl, ↓reduceIte] at hop
        obtain ⟨hoiLt, hoiEq⟩ := List.getElem?_eq_some_iff.mp hop
        have hzMem : (.tmaCopy o sb ss b n r, oi) ∈ g.pre.zipIdx := by
          have hk' : oi < g.pre.zipIdx.length := by simpa using hoiLt
          simpa [List.getElem_zipIdx, hoiEq] using List.getElem_mem hk'
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hzMem, rfl⟩))
      · simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, BEq.rfl, ↓reduceIte] at hop
        cases hlp : g.loop? with
        | none => rw [hlp] at hop; cases hop
        | some lp =>
          rw [hlp] at hop; simp only [Option.bind_some] at hop
          obtain ⟨hoiLt, hoiEq⟩ := List.getElem?_eq_some_iff.mp hop
          have hzMem : (.tmaCopy o sb ss b n r, oi) ∈ lp.body.zipIdx := by
            have hk' : oi < lp.body.zipIdx.length := by simpa using hoiLt
            simpa [List.getElem_zipIdx, hoiEq] using List.getElem_mem hk'
          dsimp only; rw [hlp]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hzMem, rfl⟩))
      · simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hop
        obtain ⟨hoiLt, hoiEq⟩ := List.getElem?_eq_some_iff.mp hop
        have hzMem : (.tmaCopy o sb ss b n r, oi) ∈ g.post.zipIdx := by
          have hk' : oi < g.post.zipIdx.length := by simpa using hoiLt
          simpa [List.getElem_zipIdx, hoiEq] using List.getElem_mem hk'
        exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hzMem, rfl⟩)
  have hmTag1 := hmemTag hop1 hs1
  have hmTag2 := hmemTag hop2 hs2
  have hmAll1 : (sec₁, sb₁, ss₁) ∈ allSlots := hproj ▸ List.mem_map.mpr ⟨_, hmTag1, rfl⟩
  have hmAll2 : (sec₂, sb₂, ss₂) ∈ allSlots := hproj ▸ List.mem_map.mpr ⟨_, hmTag2, rfl⟩
  have hok1 := hAllOk _ hmAll1
  have hok2 := hAllOk _ hmAll2
  have hsb1Mod : sb₁ % 1024 = 0 := hok1.1
  have hsb2Mod : sb₂ % 1024 = 0 := hok2.1
  have hss1Eq : ss₁ = if sec₁ = 1 then stride else 0 := by
    have h := hok1.2; split_ifs at h ⊢ <;> exact beq_iff_eq.mp h
  have hss2Eq : ss₂ = if sec₂ = 1 then stride else 0 := by
    have h := hok2.2; split_ifs at h ⊢ <;> exact beq_iff_eq.mp h
  have hss1Mod : ss₁ % 1024 = 0 := by rw [hss1Eq]; split_ifs <;> [exact hStrMod; rfl]
  have hss2Mod : ss₂ % 1024 = 0 := by rw [hss2Eq]; split_ifs <;> [exact hStrMod; rfl]
  unfold copyObjId at heq
  have hslot : sb₁ + t₁ + ss₁ * j₁ = sb₂ + t₂ + ss₂ * j₂ := by omega
  have htEq : t₁ = t₂ := by
    have hmod1024 : (sb₁ + t₁ + ss₁ * j₁) % 1024 = (sb₂ + t₂ + ss₂ * j₂) % 1024 := by rw [hslot]
    have h1 : (sb₁ + t₁ + ss₁ * j₁) % 1024 = t₁ := by
      have hssj : (ss₁ * j₁) % 1024 = 0 := by rw [Nat.mul_mod, hss1Mod]; simp
      omega
    have h2 : (sb₂ + t₂ + ss₂ * j₂) % 1024 = t₂ := by
      have hssj : (ss₂ * j₂) % 1024 = 0 := by rw [Nat.mul_mod, hss2Mod]; simp
      omega
    omega
  have hbaseEq : sb₁ + ss₁ * j₁ = sb₂ + ss₂ * j₂ := by omega
  -- Helper: `minLoopSb ≤ sb` for any `(1, sb, ss) ∈ loopSlots`
  have hminLe : ∀ {sb ss}, (1, sb, ss) ∈ loopSlots → minLoopSb ≤ sb := by
    intro sb ss hmem
    cases hl : loopSlots with
    | nil => rw [hl] at hmem; cases hmem
    | cons hd tl =>
      rcases hd with ⟨s0, sb0, ss0⟩
      rw [hl] at hmem
      simp only [minLoopSb, hl]
      rcases List.mem_cons.mp hmem with h0 | htl
      · injection h0 with _ h0'; injection h0' with hsbEq _; subst hsbEq
        exact foldl_min_le_init tl sb
      · exact foldl_min_le_mem tl sb0 htl
  -- Helper: cross-section collision `(secA ≠ 1, secB = 1)` is impossible
  have hCrossImp : ∀ {giA secA oiA sbA ssA giB oiB sbB ssB jB},
      (giA, secA, oiA, sbA, ssA) ∈ tagList → secA ≠ 1 → ssA = 0 →
      (giB, 1, oiB, sbB, ssB) ∈ tagList → ssB = stride →
      sbA = sbB + stride * jB → False := by
    intro giA secA oiA sbA ssA giB oiB sbB ssB jB hTA hne1 hssA0 hTB hssBS heqAB
    have hAllA : (secA, sbA, ssA) ∈ allSlots := hproj ▸ List.mem_map.mpr ⟨_, hTA, rfl⟩
    have hAllB : (1, sbB, ssB) ∈ allSlots := hproj ▸ List.mem_map.mpr ⟨_, hTB, rfl⟩
    have hLoopB : (1, sbB, ssB) ∈ loopSlots := List.mem_filter.mpr ⟨hAllB, rfl⟩
    have hNonLoopA : (secA, sbA, ssA) ∈ nonLoopSlots := List.mem_filter.mpr ⟨hAllA, by simp [hne1]⟩
    rcases hSep with (hEmp | hBelow) | hNdAll
    · have hL : loopSlots = [] := List.isEmpty_iff.mp hEmp
      rw [hL] at hLoopB; cases hLoopB
    · have hlt : sbA < minLoopSb := hBelow (secA, sbA, ssA) hNonLoopA
      have hge : minLoopSb ≤ sbB := hminLe hLoopB
      omega
    · have hNdTagAll : (tagList.map (fun x => x.2.2.2.1 % stride)).Nodup := by
        have hmapEq : tagList.map (fun x => x.2.2.2.1 % stride) = allSlots.map (fun x => x.2.1 % stride) := by
          rw [← hproj, List.map_map]; rfl
        rw [hmapEq]; exact hNdAll
      have hmodEq : sbA % stride = sbB % stride := by
        rw [heqAB, Nat.add_mul_mod_self_left]
      have hEq5 := list_nodup_key_eq hNdTagAll hTA hTB hmodEq
      injection hEq5 with _ hrest
      injection hrest with hsecEq _
      exact hne1 hsecEq
  by_cases hs1Eq : sec₁ = 1
  · by_cases hs2Eq : sec₂ = 1
    · subst hs1Eq; subst hs2Eq
      simp only [↓reduceIte] at hss1Eq hss2Eq
      have hNdTagLoop : ((tagList.filter (fun x => x.2.1 == 1)).map (fun x => x.2.2.2.1 % stride)).Nodup := by
        have hmapEq : (tagList.filter (fun x => x.2.1 == 1)).map (fun x => x.2.2.2.1 % stride) =
            loopSlots.map (fun x => x.2.1 % stride) := by
          dsimp only [loopSlots]; rw [← hproj, List.filter_map, List.map_map]; rfl
        rw [hmapEq]; exact hNdLoop
      have hmodEq : sb₁ % stride = sb₂ % stride := by
        have h := congrArg (· % stride) hbaseEq
        rw [hss1Eq, hss2Eq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h
        exact h
      have hEq5 := list_nodup_key_eq hNdTagLoop
        (List.mem_filter.mpr ⟨hmTag1, rfl⟩) (List.mem_filter.mpr ⟨hmTag2, rfl⟩) hmodEq
      injection hEq5 with hgi hrest
      injection hrest with hsec hrest2
      injection hrest2 with hoi hrest3
      injection hrest3 with hsbEq _
      subst hsbEq
      rw [hss1Eq, hss2Eq] at hbaseEq
      have hjEq : j₁ = j₂ := by
        have hmul : stride * j₁ = stride * j₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left hStrPos hmul
      exact ⟨hgi, rfl, hoi, htEq, hjEq⟩
    · subst hs1Eq
      simp only [↓reduceIte] at hss1Eq
      have hss2Z : ss₂ = 0 := by rw [hss2Eq, if_neg hs2Eq]
      rw [hss1Eq, hss2Z] at hbaseEq; simp only [Nat.zero_mul, Nat.add_zero] at hbaseEq
      exact absurd (hCrossImp hmTag2 hs2Eq hss2Z hmTag1 hss1Eq hbaseEq.symm) id
  · by_cases hs2Eq : sec₂ = 1
    · subst hs2Eq
      simp only [↓reduceIte] at hss2Eq
      have hss1Z : ss₁ = 0 := by rw [hss1Eq, if_neg hs1Eq]
      rw [hss1Z, hss2Eq] at hbaseEq; simp only [Nat.zero_mul, Nat.add_zero] at hbaseEq
      exact absurd (hCrossImp hmTag1 hs1Eq hss1Z hmTag2 hss2Eq hbaseEq) id
    · have hss1Z : ss₁ = 0 := by rw [hss1Eq, if_neg hs1Eq]
      have hss2Z : ss₂ = 0 := by rw [hss2Eq, if_neg hs2Eq]
      rw [hss1Z, hss2Z] at hbaseEq; simp only [Nat.zero_mul, Nat.add_zero] at hbaseEq
      have hNdTagNonLoop : ((tagList.filter (fun x => x.2.1 != 1)).map (fun x => x.2.2.2.1)).Nodup := by
        have hmapEq : (tagList.filter (fun x => x.2.1 != 1)).map (fun x => x.2.2.2.1) =
            nonLoopSlots.map (·.2.1) := by
          dsimp only [nonLoopSlots]; rw [← hproj, List.filter_map, List.map_map]; rfl
        rw [hmapEq]; exact hNdNonLoop
      have hEq5 := list_nodup_key_eq hNdTagNonLoop
        (List.mem_filter.mpr ⟨hmTag1, by simp [hs1Eq]⟩) (List.mem_filter.mpr ⟨hmTag2, by simp [hs2Eq]⟩) hbaseEq
      injection hEq5 with hgi hrest
      injection hrest with hsec hrest2
      injection hrest2 with hoi _
      exact ⟨hgi, hsec, hoi, htEq, (hj01 hs1Eq).trans (hj02 hs2Eq).symm⟩

/-- Soundness of `AffSpec.checkNoCircularWait` for all `q ≥ 1`. -/
theorem AffSpec.noCircularWait_of_check {AS : AffSpec} {q : Nat} (hq : 1 ≤ q)
    (hpart : AS.checkPartition = true) (hchk : AS.checkNoCircularWait = true) :
    (AS.toSyncModel q).NoCircularWait (AS.toSyncPlan q) := by
  have ⟨hntidLe, hgrpsP, _⟩ := checkPartition_spec hpart
  have hstrip := evalAllThreadsOrig_strip AS q
  have hsz : (AS.evalAllThreadsOrig q).size = (AS.evalAllThreads q).size := by
    rw [← hstrip, Array.size_map]
  unfold AffSpec.checkNoCircularWait at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcs, hgrpProg⟩, hstPhase⟩, hwgPhase⟩, hobjNo23⟩, hcsNo23⟩, hwsNo23⟩, hwgIssNN⟩, hwgWtNN⟩ := hchk
  -- Define rank on every event `e` via its `AffOrigin`
  let rankEv : SyncEv (AS.evalAllThreads q).size → Nat := fun e =>
    match (AS.evalAllThreadsOrig q)[e.1.1]?.bind (·[e.2]?) with
    | some (orig, _, _) => AS.originRank q orig
    | none => 0
  refine ⟨rankEv, fun a b hedge => ?_⟩
  have horigOf : ∀ (e : SyncEv (AS.evalAllThreads q).size),
      e.2 < ((AS.toSyncModel q).prog e.1).length →
      ∃ xs orig act num,
        (AS.evalAllThreadsOrig q)[e.1.1]? = some xs ∧
        xs[e.2]? = some (orig, act, num) ∧
        (AS.toSyncModel q).actAt e = some act ∧
        (AS.toSyncPlan q).num e = num ∧
        rankEv e = AS.originRank q orig := by
    intro e hlt
    have hltO : e.1.1 < (AS.evalAllThreadsOrig q).size := by omega
    have hxsEq : (AS.evalAllThreads q)[e.1.1]'e.1.2 =
        ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).map (·.2) := by
      have := congrArg (fun arr => arr[e.1.1]?) hstrip
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem e.1.2, Array.getElem?_eq_getElem hltO,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hlt2 : e.2 < ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).length := by
      unfold AffSpec.toSyncModel at hlt; dsimp only at hlt
      rw [hxsEq, List.length_map, List.length_map] at hlt; exact hlt
    have hxs : (AS.evalAllThreadsOrig q)[e.1.1]? = some ((AS.evalAllThreadsOrig q)[e.1.1]'hltO) :=
      Array.getElem?_eq_getElem hltO
    rcases hval : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]'hlt2 with ⟨orig, act, num⟩
    have hget : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]? = some (orig, act, num) := by
      rw [List.getElem?_eq_getElem hlt2, hval]
    refine ⟨_, orig, act, num, hxs, hget, ?_, ?_, ?_⟩
    · unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel; dsimp only
      rw [hxsEq, List.map_map, List.getElem?_map, hget]; rfl
    · unfold AffSpec.toSyncPlan; dsimp only
      rw [hxsEq, List.getElem?_map, hget]; rfl
    · dsimp only [rankEv]; rw [hxs, Option.bind_some, hget]
  have hvalid := SyncModel.edge_valid hedge
  obtain ⟨xsA, origA, actA, numA, hxsA, hgetA, hactA, hnumA, hrankA⟩ := horigOf a hvalid.1
  obtain ⟨xsB, origB, actB, numB, hxsB, hgetB, hactB, hnumB, hrankB⟩ := horigOf b hvalid.2
  rw [hrankA, hrankB]
  -- Helper: get `AS.groups[gi]? = some g` from `find?` on `AS.groups.zipIdx`
  have hgrpOfFind : ∀ {t gi : Nat} {g : AffGroup},
      AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some (g, gi) →
      AS.groups[gi]? = some g ∧ g ∈ AS.groups := by
    intro t gi g hfind
    have hm := List.mem_of_find?_eq_some hfind
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
    simp only [Nat.zero_add, Prod.mk.injEq] at hkz
    rcases hkz with ⟨hgk, hkEq⟩
    exact ⟨by rw [← hkEq, List.getElem?_eq_getElem hk, hgk], by rw [← hgk]; exact List.getElem_mem hk⟩
  -- Helper: `Aff.nonnegOn` for any op's rank in a group
  have hrankNN : ∀ {g : AffGroup} (hg : g ∈ AS.groups),
      (∀ op ∈ g.pre, 0 ≤ op.rankOf.eval q 0) ∧
      (∀ lp, g.loop? = some lp → ∀ op ∈ lp.body, ∀ j < (lp.tQ * (q : ℤ) + lp.tC).toNat, 0 ≤ op.rankOf.eval q j) ∧
      (∀ op ∈ g.post, 0 ≤ op.rankOf.eval q 0) := by
    intro g hg
    have hgc := List.all_eq_true.mp hgrpProg g hg
    simp only [Bool.and_eq_true] at hgc
    refine ⟨fun op hop => Aff.nonnegOn_sound (List.all_eq_true.mp hgc.1.1.1 op hop) hq (by omega),
            fun lp hlp op hop j hj => ?_,
            fun op hop => Aff.nonnegOn_sound (List.all_eq_true.mp hgc.1.2.1 op hop) hq (by omega)⟩
    have hlpc := hgc.2; rw [hlp] at hlpc
    simp only [Bool.and_eq_true] at hlpc
    have hpos := Aff.leQ_sound ((hgrpsP g hg).2.2 lp hlp).2 hq
    simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hpos
    exact Aff.nonnegOn_sound (List.all_eq_true.mp hlpc.1.1.1.1 op hop) hq (by omega)
  -- Helper: `toNat` strictly monotone on non-negative integers
  have htoNatLt : ∀ {x y : ℤ}, 0 ≤ x → x < y → x.toNat < y.toNat := by intro x y hx hlt; omega
  rcases SyncModel.edge_iff.mp hedge with ⟨htidEq, hidxEq, _⟩ | ⟨o, hca, hwb, hnumEq⟩
  · -- Case 1: Program-order edge `a.1 = b.1 ∧ b.2 = a.2 + 1`
    have hxsSame : xsA = xsB := Option.some.inj (hxsA.symm.trans (by rw [htidEq]; exact hxsB))
    subst hxsSame
    rcases evalAllThreadsOrig_getElem?_cases hxsA with ⟨ht, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, t0, ht0, gi, g, hfind, hcpMem⟩
    · have ⟨hgiGet, hgMem⟩ := hgrpOfFind hfind
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      have hgc := List.all_eq_true.mp hgrpProg g hgMem
      simp only [Bool.and_eq_true] at hgc
      have ⟨hnnPre, hnnLp, hnnPost⟩ := hrankNN hgMem
      rw [hxsDef] at hgetA hgetB
      have hA := evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hgetA
      have hB := evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hgetB
      rcases hA with ⟨haLt, opA, hopA, rfl, _⟩ | ⟨lp, jA, oiA, hlp, hjA, hoiALt, hidxA, opA, hopA, rfl, _⟩ | ⟨oiA, hidxA, hoiALt, opA, hopA, rfl, _⟩
      · -- a in pre
        have hopAtA : AS.opAt? gi 0 a.2 = some opA := by simp [AffSpec.opAt?, hgiGet, hopA]
        rcases hB with ⟨hbLt, opB, hopB, rfl, _⟩ | ⟨lp, jB, oiB, hlp, hjB, hoiBLt, hidxB, opB, hopB, rfl, _⟩ | ⟨oiB, hidxB, hoiBLt, opB, hopB, rfl, _⟩
        · -- pre → pre
          have hopAtB : AS.opAt? gi 0 b.2 = some opB := by simp [AffSpec.opAt?, hgiGet, hopB]
          simp only [AffSpec.originRank, hopAtA, hopAtB]
          rw [hidxEq] at hopB
          have hlt := Aff.ltOn_sound (checkOpsRankProg_step hgc.1.1.2 hopA hopB) hq (by omega : (0 : ℤ) < 0 * ↑q + 1)
          exact htoNatLt (hnnPre opA (List.mem_of_getElem? hopA)) hlt
        · -- pre.last → loop[0] @ j=0
          have haLast : a.2 + 1 = g.pre.length := by omega
          have hjB0 : jB = 0 := by
            have hLpos := (hbody lp hlp).1
            have : jB * lp.body.length + oiB = 0 := by omega
            have : jB * lp.body.length = 0 := by omega
            exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
          have hoiB0 : oiB = 0 := by rw [hjB0] at hidxB; omega
          subst hjB0; subst hoiB0
          have hopAtB : AS.opAt? gi 1 0 = some opB := by simp [AffSpec.opAt?, hgiGet, hlp, hopB]
          simp only [AffSpec.originRank, hopAtA, hopAtB]
          have hlastA : g.pre.getLast? = some opA := by
            rw [List.getLast?_eq_getElem?, show g.pre.length - 1 = a.2 by omega]; exact hopA
          have hheadB : lp.body.head? = some opB := by
            rw [List.head?_eq_getElem?]; exact hopB
          have hlpc := hgc.2; rw [hlp] at hlpc
          simp only [Bool.and_eq_true] at hlpc
          have htr := hlpc.1.1.2; rw [hlastA, hheadB] at htr
          have hlt := Aff.ltQ_sound htr hq
          rw [Aff.eval_atJ0] at hlt
          exact htoNatLt (hnnPre opA (List.mem_of_getElem? hopA)) hlt
        · -- pre.last → post[0] (only possible if loop? = none)
          cases hlp : g.loop? with
          | some lp =>
            exfalso
            have hLpos := (hbody lp hlp).1
            have hTpos := Aff.leQ_sound (hbody lp hlp).2 hq
            simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
            have hmulPos : 1 ≤ (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length :=
              Nat.mul_pos (by omega) hLpos
            rw [hlp] at hidxB; dsimp only at hidxB; omega
          | none =>
            rw [hlp] at hidxB; dsimp only at hidxB
            have hoiB0 : oiB = 0 := by omega
            have haLast : a.2 + 1 = g.pre.length := by omega
            subst hoiB0
            have hopAtB : AS.opAt? gi 2 0 = some opB := by simp [AffSpec.opAt?, hgiGet, hopB]
            simp only [AffSpec.originRank, hopAtA, hopAtB]
            have hlastA : g.pre.getLast? = some opA := by
              rw [List.getLast?_eq_getElem?, show g.pre.length - 1 = a.2 by omega]; exact hopA
            have hheadB : g.post.head? = some opB := by rw [List.head?_eq_getElem?]; exact hopB
            have htr := hgc.2; rw [hlp, hlastA, hheadB] at htr
            exact htoNatLt (hnnPre opA (List.mem_of_getElem? hopA)) (Aff.ltQ_sound htr hq)
      · -- a in loop
        have hopAtA : AS.opAt? gi 1 oiA = some opA := by simp [AffSpec.opAt?, hgiGet, hlp, hopA]
        have hTpos := Aff.leQ_sound (hbody lp hlp).2 hq
        simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
        have hjAZ : (jA : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + lp.tC := by omega
        have hlpc := hgc.2; rw [hlp] at hlpc; simp only [Bool.and_eq_true] at hlpc
        rcases hB with ⟨hbLt, _, _, _, _⟩ | ⟨lp', jB, oiB, hlp', hjB, hoiBLt, hidxB, opB, hopB, rfl, _⟩ | ⟨oiB, hidxB, hoiBLt, opB, hopB, rfl, _⟩
        · omega
        · have hlpEq : lp' = lp := Option.some.inj (hlp'.symm.trans hlp); subst lp'
          have hopAtB : AS.opAt? gi 1 oiB = some opB := by simp [AffSpec.opAt?, hgiGet, hlp, hopB]
          simp only [AffSpec.originRank, hopAtA, hopAtB]
          by_cases hsameJ : jA = jB
          · subst hsameJ
            have hoiEq : oiB = oiA + 1 := by omega
            subst hoiEq
            have hlt := Aff.ltOn_sound (checkOpsRankProg_step hlpc.1.1.1.2 hopA hopB) hq hjAZ
            exact htoNatLt (hnnLp lp hlp opA (List.mem_of_getElem? hopA) jA hjA) hlt
          · -- loop.last @ jA → loop[0] @ jA + 1
            have hjBEq : jB = jA + 1 ∧ oiA + 1 = lp.body.length ∧ oiB = 0 := by
              have h1 : jB * lp.body.length + oiB = jA * lp.body.length + oiA + 1 := by omega
              have hjLe : jA < jB := by
                by_contra hc
                have : jB + 1 ≤ jA := by omega
                have h2 : (jB + 1) * lp.body.length ≤ jA * lp.body.length := Nat.mul_le_mul_right _ this
                rw [Nat.succ_mul] at h2; omega
              have hjLe2 : jB ≤ jA + 1 := by
                by_contra hc
                have : jA + 2 ≤ jB := by omega
                have h2 : (jA + 2) * lp.body.length ≤ jB * lp.body.length := Nat.mul_le_mul_right _ this
                have h3 : (jA + 2) * lp.body.length = jA * lp.body.length + lp.body.length + lp.body.length := by ring
                omega
              have hjEq' : jB = jA + 1 := by omega
              rw [hjEq', Nat.succ_mul] at h1
              exact ⟨hjEq', by omega, by omega⟩
            obtain ⟨rfl, hoiALast, rfl⟩ := hjBEq
            have hlastA : lp.body.getLast? = some opA := by
              rw [List.getLast?_eq_getElem?, show lp.body.length - 1 = oiA by omega]; exact hopA
            have hheadB : lp.body.head? = some opB := by rw [List.head?_eq_getElem?]; exact hopB
            have htr := hlpc.1.2; rw [hlastA, hheadB] at htr
            have hjA1Z : (jA : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + (lp.tC - 1) := by omega
            have hlt := Aff.ltOn_sound htr hq hjA1Z
            rw [Aff.eval_shiftJ] at hlt
            have hev1 : opB.rankOf.aQ * ↑q + opB.rankOf.aJ * (↑jA + 1) + opB.rankOf.aC =
                opB.rankOf.eval q (jA + 1) := by unfold Aff.eval; push_cast; ring
            rw [hev1] at hlt
            exact htoNatLt (hnnLp lp hlp opA (List.mem_of_getElem? hopA) jA hjA) hlt
        · -- loop.last @ (nT - 1) → post[0]
          rw [hlp] at hidxB; dsimp only at hidxB
          set nT := (lp.tQ * (q : ℤ) + lp.tC).toNat
          have hjLast : jA = nT - 1 ∧ oiA + 1 = lp.body.length ∧ oiB = 0 := by
            have h1 : nT * lp.body.length + oiB = jA * lp.body.length + oiA + 1 := by omega
            have hge : jA + 1 ≥ nT := by
              by_contra hc
              have : jA + 2 ≤ nT := by omega
              have h2 : (jA + 2) * lp.body.length ≤ nT * lp.body.length := Nat.mul_le_mul_right _ this
              have h3 : (jA + 2) * lp.body.length = jA * lp.body.length + lp.body.length + lp.body.length := by ring
              omega
            have hjEq' : jA = nT - 1 := by omega
            have hmulN : nT * lp.body.length = jA * lp.body.length + lp.body.length := by
              rw [show nT = jA + 1 by omega, Nat.succ_mul]
            rw [hmulN] at h1
            exact ⟨hjEq', by omega, by omega⟩
          obtain ⟨hjAEq, hoiALast, rfl⟩ := hjLast
          have hopAtB : AS.opAt? gi 2 0 = some opB := by simp [AffSpec.opAt?, hgiGet, hopB]
          simp only [AffSpec.originRank, hopAtA, hopAtB]
          have hlastA : lp.body.getLast? = some opA := by
            rw [List.getLast?_eq_getElem?, show lp.body.length - 1 = oiA by omega]; exact hopA
          have hheadB : g.post.head? = some opB := by rw [List.head?_eq_getElem?]; exact hopB
          have htr := hlpc.2; rw [hlastA, hheadB] at htr
          have hlt := Aff.ltQ_sound htr hq
          have hjAEqZ : (jA : ℤ) = (lp.tQ : ℤ) * (q : ℤ) + (lp.tC - 1) := by dsimp only [nT] at hjAEq; omega
          have hatLast : (⟨opA.rankOf.aQ + opA.rankOf.aJ * (lp.tQ : ℤ), 0,
              opA.rankOf.aC + opA.rankOf.aJ * (lp.tC - 1)⟩ : Aff).eval q 0 =
              opA.rankOf.eval q jA := by unfold Aff.eval; rw [hjAEqZ]; ring
          rw [hatLast] at hlt
          exact htoNatLt (hnnLp lp hlp opA (List.mem_of_getElem? hopA) jA hjA) hlt
      · -- a in post → b must be in post
        have hopAtA : AS.opAt? gi 2 oiA = some opA := by simp [AffSpec.opAt?, hgiGet, hopA]
        rcases hB with ⟨hbLt, _, _, _, _⟩ | ⟨lp, jB, oiB, hlp, hjB, hoiBLt, hidxB, _, _, _, _⟩ | ⟨oiB, hidxB, hoiBLt, opB, hopB, rfl, _⟩
        · omega
        · exfalso; rw [hlp] at hidxA; dsimp only at hidxA
          have : jB * lp.body.length + oiB < (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length := by
            have h1 : (jB + 1) * lp.body.length ≤ (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.succ_mul] at h1; omega
          omega
        · have hoiEq : oiB = oiA + 1 := by omega
          subst hoiEq
          have hopAtB : AS.opAt? gi 2 (oiA + 1) = some opB := by simp [AffSpec.opAt?, hgiGet, hopB]
          simp only [AffSpec.originRank, hopAtA, hopAtB]
          have hlt := Aff.ltOn_sound (checkOpsRankProg_step hgc.1.2.2 hopA hopB) hq (by omega : (0 : ℤ) < 0 * ↑q + 1)
          exact htoNatLt (hnnPost opA (List.mem_of_getElem? hopA)) hlt
    · rw [hxsNil] at hgetA; cases hgetA
    · -- Copy thread: `0 → 1` (`copyWait → copyDone`), rank `r + 1 < r + 2`!
      have ⟨hgiGet, _⟩ := hgrpOfFind hfind
      obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
      have hopAt : AS.opAt? gi sec oi = some (.tmaCopy o' sb ss byts num' r') := by
        have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
        rcases hsec3 with rfl | rfl | rfl
        · obtain ⟨rfl, hp⟩ := h0 rfl; simp [AffSpec.opAt?, hgiGet, hp]
        · obtain ⟨lp, hlp, _, hp⟩ := h1 rfl; simp [AffSpec.opAt?, hgiGet, hlp, hp]
        · obtain ⟨rfl, hp⟩ := h2 rfl; simp [AffSpec.opAt?, hgiGet, hp]
      rw [hcpEq] at hgetA hgetB
      cases ha0 : a.2 with
      | zero =>
        rw [ha0] at hgetA hidxEq; rw [hidxEq] at hgetB
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hgetA hgetB
        rw [← hgetA.1, ← hgetB.1]
        simp only [AffSpec.originRank, hopAt]
        omega
      | succ a' =>
        rw [ha0] at hidxEq; rw [hidxEq] at hgetB
        cases a' <;> simp at hgetB
  · -- Case 2: Phase edge `(a, b)` on object `o` with `numA = numB`
    rw [hnumA, hnumB] at hnumEq
    obtain ⟨amtA, hcaAct⟩ := SyncModel.contribObj?_eq.mp hca
    have hactAEq : actA = .contrib o amtA := Option.some.inj (hactA.symm.trans hcaAct)
    have hwbAct := SyncModel.waitObj?_eq.mp hwb
    have hactBW : (∃ p, actB = .waitParity o p) ∨ actB = .waitRound o := by
      rcases hwbAct with ⟨p, hp⟩ | hr
      · exact Or.inl ⟨p, Option.some.inj (hactB.symm.trans hp)⟩
      · exact Or.inr (Option.some.inj (hactB.symm.trans hr))
    -- Classify `a` (contrib) and `b` (wait) into static / copy / wgmma
    -- Helper: classify any contrib event `a`
    have hcontribInfo :
        ((∃ (numS rS : Aff) (tQ : Nat) (tC : ℤ) (j : Nat), (o, numS, rS, tQ, tC) ∈ AS.staticContribSites ∧
            (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC ∧ numA = numS.eval q j ∧
            0 ≤ rS.eval q j ∧ AS.originRank q origA = (rS.eval q j).toNat) ∨
         (∃ gi sec j oi t0 o' sb ss byts num' r',
            sec < 3 ∧ (sec ≠ 1 → j = 0) ∧ t0 < AS.ntid ∧ AS.opAt? gi sec oi = some (.tmaCopy o' sb ss byts num' r') ∧
            o = copyObjId (2 * (sb + t0 + ss * j)) ∧
            AS.originRank q origA = (r'.eval q j).toNat) ∨
         (∃ (w : Nat) (rd rS : Aff) (tQ : Nat) (tC : ℤ) (j : Nat), (w, rd, rS, tQ, tC) ∈ AS.wgIssueSites ∧
            (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC ∧ 0 ≤ rd.eval q j ∧
            o = wgObjId w (rd.eval q j).toNat ∧
            0 ≤ rS.eval q j ∧ AS.originRank q origA = (rS.eval q j).toNat)) := by
      rcases evalAllThreadsOrig_getElem?_cases hxsA with ⟨ht, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, t0, ht0, gi, g, hfind, hcpMem⟩
      · have ⟨hgiGet, hgMem⟩ := hgrpOfFind hfind
        have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
        have ⟨hnnPre, hnnLp, hnnPost⟩ := hrankNN hgMem
        rw [hxsDef] at hgetA
        rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hgetA with
          ⟨_, op, hop, rfl, hEv⟩ | ⟨lp, j, oi, hlp, hj, _, _, op, hop, rfl, hEv⟩ | ⟨oi, _, _, op, hop, rfl, hEv⟩
        · have hopAt : AS.opAt? gi 0 a.2 = some op := by simp [AffSpec.opAt?, hgiGet, hop]
          cases op with
          | contrib o' amt' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hEv
            left; refine ⟨num', r', 0, 1, 0, ?_, by simp, rfl, hnnPre _ (List.mem_of_getElem? hop), ?_⟩
            · unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | tmaCopy o' sb ss byts num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨hoEq, _⟩, _⟩ := hEv
            right; left
            exact ⟨gi, 0, 0, a.2, a.1.1, o', sb, ss, byts, num', r', by omega, fun _ => rfl, ht, hopAt, hoEq, by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | wgIssue w rd r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨hoEq, _⟩, _⟩ := hEv
            have hmemW : (w, rd, r', 0, 1) ∈ AS.wgIssueSites := by
              unfold AffSpec.wgIssueSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
            have hnnRd := Aff.nonnegOn_sound (j := 0) (List.all_eq_true.mp hwgIssNN _ hmemW) hq (by simp)
            right; right
            exact ⟨w, rd, r', 0, 1, 0, hmemW, by simp, hnnRd, hoEq, hnnPre _ (List.mem_of_getElem? hop), by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | _ => simp [AffOp.evalAct, hactAEq] at hEv
        · have hopAt : AS.opAt? gi 1 oi = some op := by simp [AffSpec.opAt?, hgiGet, hlp, hop]
          have hTpos := Aff.leQ_sound (hbody lp hlp).2 hq
          simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
          have hjZ : (j : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + lp.tC := by omega
          cases op with
          | contrib o' amt' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hEv
            left; refine ⟨num', r', lp.tQ, lp.tC, j, ?_, hjZ, rfl, hnnLp lp hlp _ (List.mem_of_getElem? hop) j hj, ?_⟩
            · unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | tmaCopy o' sb ss byts num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨hoEq, _⟩, _⟩ := hEv
            right; left
            exact ⟨gi, 1, j, oi, a.1.1, o', sb, ss, byts, num', r', by omega, fun h => (h rfl).elim, ht, hopAt, hoEq, by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | wgIssue w rd r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨hoEq, _⟩, _⟩ := hEv
            have hmemW : (w, rd, r', lp.tQ, lp.tC) ∈ AS.wgIssueSites := by
              unfold AffSpec.wgIssueSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [hlp]⟩))⟩
            have hnnRd := Aff.nonnegOn_sound (List.all_eq_true.mp hwgIssNN _ hmemW) hq hjZ
            right; right
            exact ⟨w, rd, r', lp.tQ, lp.tC, j, hmemW, hjZ, hnnRd, hoEq, hnnLp lp hlp _ (List.mem_of_getElem? hop) j hj, by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | _ => simp [AffOp.evalAct, hactAEq] at hEv
        · have hopAt : AS.opAt? gi 2 oi = some op := by simp [AffSpec.opAt?, hgiGet, hop]
          cases op with
          | contrib o' amt' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨rfl, _⟩, rfl⟩ := hEv
            left; refine ⟨num', r', 0, 1, 0, ?_, by simp, rfl, hnnPost _ (List.mem_of_getElem? hop), ?_⟩
            · unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | tmaCopy o' sb ss byts num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨hoEq, _⟩, _⟩ := hEv
            right; left
            exact ⟨gi, 2, 0, oi, a.1.1, o', sb, ss, byts, num', r', by omega, fun _ => rfl, ht, hopAt, hoEq, by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | wgIssue w rd r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq, hactAEq, SyncAct.contrib.injEq] at hEv
            obtain ⟨⟨hoEq, _⟩, _⟩ := hEv
            have hmemW : (w, rd, r', 0, 1) ∈ AS.wgIssueSites := by
              unfold AffSpec.wgIssueSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
            have hnnRd := Aff.nonnegOn_sound (j := 0) (List.all_eq_true.mp hwgIssNN _ hmemW) hq (by simp)
            right; right
            exact ⟨w, rd, r', 0, 1, 0, hmemW, by simp, hnnRd, hoEq, hnnPost _ (List.mem_of_getElem? hop), by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | _ => simp [AffOp.evalAct, hactAEq] at hEv
      · rw [hxsNil] at hgetA; cases hgetA
      · -- copyDone contrib to static `o'`
        have ⟨hgiGet, hgMem⟩ := hgrpOfFind hfind
        have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
        have ⟨hnnPre, hnnLp, hnnPost⟩ := hrankNN hgMem
        obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
        rw [hcpEq] at hgetA
        cases ha0 : a.2 with
        | zero => rw [ha0] at hgetA; simp [hactAEq] at hgetA
        | succ a' =>
          rw [ha0] at hgetA
          cases a' with
          | succ _ => simp at hgetA
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
              hactAEq, SyncAct.contrib.injEq] at hgetA
            obtain ⟨rfl, ⟨ho'Eq, _⟩, rfl⟩ := hgetA
            subst o'
            left
            have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
            rcases hsec3 with rfl | rfl | rfl
            · obtain ⟨rfl, hop⟩ := h0 rfl
              have hopAt : AS.opAt? gi 0 oi = some (.tmaCopy o sb ss byts num' r') := by simp [AffSpec.opAt?, hgiGet, hop]
              have hnn := hnnPre _ (List.mem_of_getElem? hop)
              refine ⟨num', r'.add (Aff.const 2), 0, 1, 0, ?_, by simp, rfl, ?_, ?_⟩
              · unfold AffSpec.staticContribSites
                exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                  (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
              · rw [Aff.eval_add]; have : (Aff.const 2).eval q 0 = 2 := by simp [Aff.eval, Aff.const]
                rw [this]; dsimp only [AffOp.rankOf] at hnn; omega
              · simp only [AffSpec.originRank, hopAt, AffOp.rankOf]; rw [Aff.eval_add]
                have : (Aff.const 2).eval q 0 = 2 := by simp [Aff.eval, Aff.const]
                rw [this]; dsimp only [AffOp.rankOf] at hnn; omega
            · obtain ⟨lp, hlp, hj, hop⟩ := h1 rfl
              have hopAt : AS.opAt? gi 1 oi = some (.tmaCopy o sb ss byts num' r') := by simp [AffSpec.opAt?, hgiGet, hlp, hop]
              have hTpos := Aff.leQ_sound (hbody lp hlp).2 hq
              simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
              have hjZ : (j : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + lp.tC := by omega
              have hnn := hnnLp lp hlp _ (List.mem_of_getElem? hop) j hj
              refine ⟨num', r'.add (Aff.const 2), lp.tQ, lp.tC, j, ?_, hjZ, rfl, ?_, ?_⟩
              · unfold AffSpec.staticContribSites
                exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                  (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [hlp]⟩))⟩
              · rw [Aff.eval_add]; have : (Aff.const 2).eval q j = 2 := by simp [Aff.eval, Aff.const]
                rw [this]; dsimp only [AffOp.rankOf] at hnn; omega
              · simp only [AffSpec.originRank, hopAt, AffOp.rankOf]; rw [Aff.eval_add]
                have : (Aff.const 2).eval q j = 2 := by simp [Aff.eval, Aff.const]
                rw [this]; dsimp only [AffOp.rankOf] at hnn; omega
            · obtain ⟨rfl, hop⟩ := h2 rfl
              have hopAt : AS.opAt? gi 2 oi = some (.tmaCopy o sb ss byts num' r') := by simp [AffSpec.opAt?, hgiGet, hop]
              have hnn := hnnPost _ (List.mem_of_getElem? hop)
              refine ⟨num', r'.add (Aff.const 2), 0, 1, 0, ?_, by simp, rfl, ?_, ?_⟩
              · unfold AffSpec.staticContribSites
                exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                  (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
              · rw [Aff.eval_add]; have : (Aff.const 2).eval q 0 = 2 := by simp [Aff.eval, Aff.const]
                rw [this]; dsimp only [AffOp.rankOf] at hnn; omega
              · simp only [AffSpec.originRank, hopAt, AffOp.rankOf]; rw [Aff.eval_add]
                have : (Aff.const 2).eval q 0 = 2 := by simp [Aff.eval, Aff.const]
                rw [this]; dsimp only [AffOp.rankOf] at hnn; omega
    -- Helper: classify any wait event `b`
    have hwaitInfo :
        ((∃ (numS rS : Aff) (tQ : Nat) (tC : ℤ) (j : Nat), (o, numS, rS, tQ, tC) ∈ AS.staticWaitSites ∧
            (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC ∧ numB = numS.eval q j ∧
            0 ≤ rS.eval q j ∧ AS.originRank q origB = (rS.eval q j).toNat) ∨
         (∃ gi sec j oi t0 o' sb ss byts num' r',
            sec < 3 ∧ (sec ≠ 1 → j = 0) ∧ t0 < AS.ntid ∧ AS.opAt? gi sec oi = some (.tmaCopy o' sb ss byts num' r') ∧
            o = copyObjId (2 * (sb + t0 + ss * j)) ∧
            AS.originRank q origB = (r'.eval q j).toNat + 1) ∨
         (∃ (w : Nat) (rd rS : Aff) (tQ : Nat) (tC : ℤ) (j : Nat), (w, rd, rS, tQ, tC) ∈ AS.wgWaitSites ∧
            (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC ∧ 0 ≤ rd.eval q j ∧
            o = wgObjId w (rd.eval q j).toNat ∧
            0 ≤ rS.eval q j ∧ AS.originRank q origB = (rS.eval q j).toNat)) := by
      rcases evalAllThreadsOrig_getElem?_cases hxsB with ⟨ht, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, t0, ht0, gi, g, hfind, hcpMem⟩
      · have ⟨hgiGet, hgMem⟩ := hgrpOfFind hfind
        have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
        have ⟨hnnPre, hnnLp, hnnPost⟩ := hrankNN hgMem
        rw [hxsDef] at hgetB
        rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hgetB with
          ⟨_, op, hop, rfl, hEv⟩ | ⟨lp, j, oi, hlp, hj, _, _, op, hop, rfl, hEv⟩ | ⟨oi, _, _, op, hop, rfl, hEv⟩
        · have hopAt : AS.opAt? gi 0 b.2 = some op := by simp [AffSpec.opAt?, hgiGet, hop]
          cases op with
          | waitParity o' p' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp
              · rw [hEv.1] at hr; cases hr
            subst hoEq
            left; refine ⟨num', r', 0, 1, 0, ?_, by simp, hEv.2, hnnPre _ (List.mem_of_getElem? hop), ?_⟩
            · unfold AffSpec.staticWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | waitRound o' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; cases hp
              · rw [hEv.1] at hr; injection hr
            subst hoEq
            left; refine ⟨num', r', 0, 1, 0, ?_, by simp, hEv.2, hnnPre _ (List.mem_of_getElem? hop), ?_⟩
            · unfold AffSpec.staticWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | wgWait w rd r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o = wgObjId w (rd.eval q 0).toNat := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp with ho _; exact ho.symm
              · rw [hEv.1] at hr; cases hr
            have hmemW : (w, rd, r', 0, 1) ∈ AS.wgWaitSites := by
              unfold AffSpec.wgWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
            have hnnRd := Aff.nonnegOn_sound (j := 0) (List.all_eq_true.mp hwgWtNN _ hmemW) hq (by simp)
            right; right
            exact ⟨w, rd, r', 0, 1, 0, hmemW, by simp, hnnRd, hoEq, hnnPre _ (List.mem_of_getElem? hop), by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | _ =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            rcases hactBW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; cases hp
            · rw [hEv.1] at hr; cases hr
        · have hopAt : AS.opAt? gi 1 oi = some op := by simp [AffSpec.opAt?, hgiGet, hlp, hop]
          have hTpos := Aff.leQ_sound (hbody lp hlp).2 hq
          simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
          have hjZ : (j : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + lp.tC := by omega
          cases op with
          | waitParity o' p' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp
              · rw [hEv.1] at hr; cases hr
            subst hoEq
            left; refine ⟨num', r', lp.tQ, lp.tC, j, ?_, hjZ, hEv.2, hnnLp lp hlp _ (List.mem_of_getElem? hop) j hj, ?_⟩
            · unfold AffSpec.staticWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [hlp]⟩))⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | waitRound o' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; cases hp
              · rw [hEv.1] at hr; injection hr
            subst hoEq
            left; refine ⟨num', r', lp.tQ, lp.tC, j, ?_, hjZ, hEv.2, hnnLp lp hlp _ (List.mem_of_getElem? hop) j hj, ?_⟩
            · unfold AffSpec.staticWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [hlp]⟩))⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | wgWait w rd r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o = wgObjId w (rd.eval q j).toNat := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp with ho _; exact ho.symm
              · rw [hEv.1] at hr; cases hr
            have hmemW : (w, rd, r', lp.tQ, lp.tC) ∈ AS.wgWaitSites := by
              unfold AffSpec.wgWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [hlp]⟩))⟩
            have hnnRd := Aff.nonnegOn_sound (List.all_eq_true.mp hwgWtNN _ hmemW) hq hjZ
            right; right
            exact ⟨w, rd, r', lp.tQ, lp.tC, j, hmemW, hjZ, hnnRd, hoEq, hnnLp lp hlp _ (List.mem_of_getElem? hop) j hj, by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | _ =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            rcases hactBW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; cases hp
            · rw [hEv.1] at hr; cases hr
        · have hopAt : AS.opAt? gi 2 oi = some op := by simp [AffSpec.opAt?, hgiGet, hop]
          cases op with
          | waitParity o' p' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp
              · rw [hEv.1] at hr; cases hr
            subst hoEq
            left; refine ⟨num', r', 0, 1, 0, ?_, by simp, hEv.2, hnnPost _ (List.mem_of_getElem? hop), ?_⟩
            · unfold AffSpec.staticWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | waitRound o' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; cases hp
              · rw [hEv.1] at hr; injection hr
            subst hoEq
            left; refine ⟨num', r', 0, 1, 0, ?_, by simp, hEv.2, hnnPost _ (List.mem_of_getElem? hop), ?_⟩
            · unfold AffSpec.staticWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
            · simp [AffSpec.originRank, hopAt, AffOp.rankOf]
          | wgWait w rd r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o = wgObjId w (rd.eval q 0).toNat := by
              rcases hactBW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp with ho _; exact ho.symm
              · rw [hEv.1] at hr; cases hr
            have hmemW : (w, rd, r', 0, 1) ∈ AS.wgWaitSites := by
              unfold AffSpec.wgWaitSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
            have hnnRd := Aff.nonnegOn_sound (j := 0) (List.all_eq_true.mp hwgWtNN _ hmemW) hq (by simp)
            right; right
            exact ⟨w, rd, r', 0, 1, 0, hmemW, by simp, hnnRd, hoEq, hnnPost _ (List.mem_of_getElem? hop), by simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
          | _ =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            rcases hactBW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; cases hp
            · rw [hEv.1] at hr; cases hr
      · rw [hxsNil] at hgetB; cases hgetB
      · have ⟨hgiGet, _⟩ := hgrpOfFind hfind
        obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
        rw [hcpEq] at hgetB
        cases hb0 : b.2 with
        | zero =>
          rw [hb0] at hgetB
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hgetB
          have hoEq : o = copyObjId (2 * (sb + t0 + ss * j)) := by
            rcases hactBW with ⟨p, hp⟩ | hr
            · rw [← hgetB.2.1] at hp; injection hp with ho _; exact ho.symm
            · rw [← hgetB.2.1] at hr; cases hr
          have hopAt : AS.opAt? gi sec oi = some (.tmaCopy o' sb ss byts num' r') := by
            have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
            rcases hsec3 with rfl | rfl | rfl
            · obtain ⟨rfl, hp⟩ := h0 rfl; simp [AffSpec.opAt?, hgiGet, hp]
            · obtain ⟨lp, hlp, _, hp⟩ := h1 rfl; simp [AffSpec.opAt?, hgiGet, hlp, hp]
            · obtain ⟨rfl, hp⟩ := h2 rfl; simp [AffSpec.opAt?, hgiGet, hp]
          have hsecJ0 : sec ≠ 1 → j = 0 := by
            intro hne
            have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
            rcases hsec3 with rfl | rfl | rfl
            · exact (h0 rfl).1
            · exact (hne rfl).elim
            · exact (h2 rfl).1
          right; left
          exact ⟨gi, sec, j, oi, t0, o', sb, ss, byts, num', r', hsec, hsecJ0, ht0, hopAt, hoEq,
            by rw [← hgetB.1]; simp [AffSpec.originRank, hopAt, AffOp.rankOf]⟩
        | succ b' =>
          rw [hb0] at hgetB
          cases b' with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hgetB
            rcases hactBW with ⟨p, hp⟩ | hr
            · rw [← hgetB.2.1] at hp; cases hp
            · rw [← hgetB.2.1] at hr; cases hr
          | succ _ => simp at hgetB
    -- Combine the 3 disjoint object classes (`o % 5 ∉ {2,3}`, `o % 5 = 2`, `o % 5 = 3`)!
    rcases hcontribInfo with ⟨num1, r1, tQ1, tC1, j1, hm1, hj1, hna, hnn1, hrA⟩ |
        ⟨gi1, sec1, j1, oi1, t1, o1, sb1, ss1, by1, n1, r1, hs1, hj01, ht1, hop1, ho1, hrA⟩ |
        ⟨w1, rd1, r1, tQ1, tC1, j1, hm1, hj1, hrd1, ho1, hnn1, hrA⟩
    · have hno23 := List.all_eq_true.mp hcsNo23 _ hm1
      simp only [Bool.and_eq_true, bne_iff_ne] at hno23
      rcases hwaitInfo with ⟨num2, r2, tQ2, tC2, j2, hm2, hj2, hnb, _, hrB⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ho2, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, ho2, _, _⟩
      · have hlt := checkPhaseSitePairs_sound hstPhase hm1 hm2 hq hj1 hj2 (by rw [← hna, ← hnb, hnumEq])
        rw [hrA, hrB]; exact htoNatLt hnn1 hlt
      · exfalso; rw [ho2] at hno23; unfold copyObjId at hno23; omega
      · exfalso; rw [ho2] at hno23; unfold wgObjId at hno23; omega
    · have hmod2 : o % 5 = 2 := by rw [ho1]; unfold copyObjId; omega
      rcases hwaitInfo with ⟨_, _, _, _, _, hm2, _, _, _, _⟩ |
          ⟨gi2, sec2, j2, oi2, t2, o2, sb2, ss2, by2, n2, r2, hs2, hj02, ht2, hop2, ho2, hrB⟩ |
          ⟨_, _, _, _, _, _, _, _, _, ho2, _, _⟩
      · exfalso; have hno23 := List.all_eq_true.mp hwsNo23 _ hm2
        simp only [Bool.and_eq_true, bne_iff_ne] at hno23; exact hno23.1 hmod2
      · -- Both `copyObjId`: by `checkCopySlots_inj_all`, same op and same `j`!
        have ⟨rfl, rfl, rfl, _, hjEq⟩ :=
          checkCopySlots_inj_all hcs hop1 hs1 hj01 (by omega) hop2 hs2 hj02 (by omega) (ho1.symm.trans ho2)
        have hopEq := Option.some.inj (hop1.symm.trans hop2)
        injection hopEq with _ _ _ _ _ hrEq
        subst hrEq
        rw [hrA, hrB, hjEq]; omega
      · exfalso; rw [ho2] at hmod2; unfold wgObjId at hmod2; omega
    · have hmod3 : o % 5 = 3 := by rw [ho1]; unfold wgObjId; omega
      rcases hwaitInfo with ⟨_, _, _, _, _, hm2, _, _, _, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ho2, _⟩ |
          ⟨w2, rd2, r2, tQ2, tC2, j2, hm2, hj2, hrd2, ho2, _, hrB⟩
      · exfalso; have hno23 := List.all_eq_true.mp hwsNo23 _ hm2
        simp only [Bool.and_eq_true, bne_iff_ne] at hno23; exact hno23.2 hmod3
      · exfalso; rw [ho2] at hmod3; unfold copyObjId at hmod3; omega
      · have hwgEq : wgObjId w1 (rd1.eval q j1).toNat = wgObjId w2 (rd2.eval q j2).toNat := ho1.symm.trans ho2
        have hpairEq : Nat.pair w1 (rd1.eval q j1).toNat = Nat.pair w2 (rd2.eval q j2).toNat := by
          unfold wgObjId at hwgEq; omega
        have hunpair := congrArg Nat.unpair hpairEq
        rw [Nat.unpair_pair, Nat.unpair_pair, Prod.mk.injEq] at hunpair
        obtain ⟨rfl, hrdNatEq⟩ := hunpair
        have hrdEq : rd1.eval q j1 = rd2.eval q j2 := by omega
        have hlt := checkPhaseSitePairs_sound hwgPhase hm1 hm2 hq hj1 hj2 hrdEq
        rw [hrA, hrB]; exact htoNatLt hnn1 hlt

/-! ## 6. Condition E (`SyncModel.Exact`) -/

/-- Sum of `contrib` amounts to object `o` at phase `J` in a single thread's action list. -/
def listContribSum (xs : List (SyncAct × ℤ)) (o : Nat) (J : ℤ) : Nat :=
  (xs.map fun (a, n) =>
    match a with
    | .contrib o' amt => if o' == o && n == J then amt else 0
    | _ => 0).sum

private theorem listContribSum_append (xs ys : List (SyncAct × ℤ)) (o : Nat) (J : ℤ) :
    listContribSum (xs ++ ys) o J = listContribSum xs o J + listContribSum ys o J := by
  unfold listContribSum; rw [List.map_append, List.sum_append]

private theorem listContribSum_nil (o : Nat) (J : ℤ) : listContribSum [] o J = 0 := rfl

private theorem listContribSum_cons (x : SyncAct × ℤ) (xs : List (SyncAct × ℤ)) (o : Nat) (J : ℤ) :
    listContribSum (x :: xs) o J =
      (match x.1 with | .contrib o' amt => if o' == o && x.2 == J then amt else 0 | _ => 0) +
      listContribSum xs o J := rfl

private theorem finset_sum_range_eq_list_sum {α : Type} (xs : List α) (f : α → Nat) :
    ∑ i ∈ Finset.range xs.length, (match xs[i]? with | some x => f x | none => 0) =
      (xs.map f).sum := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]
    have h1 : ∑ i ∈ Finset.range xs.length,
        (match (xs ++ [x])[i]? with | some y => f y | none => 0) =
        ∑ i ∈ Finset.range xs.length, (match xs[i]? with | some y => f y | none => 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [List.getElem?_append_left (Finset.mem_range.mp hi)]
    rw [h1, ih, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl

private theorem sum_events_eq_list_sum (AS : AffSpec) (q o : Nat) (J : ℤ) :
    ∑ e ∈ (AS.toSyncModel q).events.filter
        (fun e => (AS.toSyncModel q).contribObj? e = some o ∧ (AS.toSyncPlan q).num e = J),
      (AS.toSyncModel q).amount e =
    ((AS.evalAllThreads q).toList.map fun xs => listContribSum xs o J).sum := by
  set ths := AS.evalAllThreads q
  set M := AS.toSyncModel q
  set P := AS.toSyncPlan q
  rw [Finset.sum_filter]
  unfold SyncModel.events
  rw [Finset.sum_biUnion]
  · have hperT : ∀ (t : Fin ths.size),
        ∑ e ∈ (Finset.range (M.prog t).length).image (fun i => (t, i)),
          (if M.contribObj? e = some o ∧ P.num e = J then M.amount e else 0) =
        listContribSum (ths[t.1]'t.2) o J := by
      intro t
      rw [Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
      have hlen : (M.prog t).length = (ths[t.1]'t.2).length := by
        simp [M, AffSpec.toSyncModel, ths]
      rw [hlen]
      unfold listContribSum
      rw [← finset_sum_range_eq_list_sum (ths[t.1]'t.2)
        (fun p => match p.1 with | .contrib o' amt => if o' == o && p.2 == J then amt else 0 | _ => 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hget : (ths[t.1]'t.2)[i]? with
      | none =>
        have hact : M.actAt (t, i) = none := by
          simp [M, SyncModel.actAt, SyncModel.act, AffSpec.toSyncModel, ths, List.getElem?_map, hget]
        simp [SyncModel.contribObj?, SyncModel.amount, hact]
      | some p =>
        rcases p with ⟨a, n⟩
        have hact : M.actAt (t, i) = some a := by
          simp [M, SyncModel.actAt, SyncModel.act, AffSpec.toSyncModel, ths, List.getElem?_map, hget]
        have hnum : P.num (t, i) = n := by
          simp [P, AffSpec.toSyncPlan, ths, hget]
        cases a with
        | contrib o' amt =>
          simp only [SyncModel.contribObj?, SyncModel.amount, hact, hnum, Option.some.injEq]
          by_cases hcond : o' = o ∧ n = J
          · simp [hcond]
          · have hb : (o' == o && n == J) = false := by
              cases h1 : (o' == o) <;> cases h2 : (n == J) <;> simp_all
            simp [hcond, hb]
        | waitParity _ _ =>
          have hcn : M.contribObj? (t, i) = none := by simp [SyncModel.contribObj?, hact]
          rw [hcn, if_neg (by simp)]
        | waitRound _ =>
          have hcn : M.contribObj? (t, i) = none := by simp [SyncModel.contribObj?, hact]
          rw [hcn, if_neg (by simp)]
    rw [Finset.sum_congr rfl fun t _ => hperT t]
    let fTh : Nat → Nat := fun k => match ths[k]? with | some xs => listContribSum xs o J | none => 0
    have hfinEq : (∑ t : Fin ths.size, listContribSum (ths[t.1]'t.2) o J) =
        ∑ t : Fin ths.size, fTh t.1 :=
      Finset.sum_congr rfl fun t _ => by simp [fTh, Array.getElem?_eq_getElem t.2]
    rw [hfinEq, Fin.sum_univ_eq_sum_range fTh]
    have hlenT : ths.toList.length = ths.size := Array.length_toList
    rw [← hlenT, ← finset_sum_range_eq_list_sum ths.toList (fun xs => listContribSum xs o J)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [fTh]
    rw [Array.getElem?_toList]
    cases ths[k]? <;> rfl
  · intro t1 _ t2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private theorem list_sum_map_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
    (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih2 =>
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem sum_range_contains_nodup {ntid : Nat} {ts : List Nat}
    (hnd : ts.Nodup) (hlt : ∀ t ∈ ts, t < ntid) (c : Nat) :
    ((List.range ntid).map fun t => if ts.contains t then c else 0).sum = ts.length * c := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxLt : x < ntid := hlt x List.mem_cons_self
    have hsplit : ∀ t, (if (x :: xs).contains t then c else 0) =
        (if t == x then c else 0) + (if xs.contains t then c else 0) := by
      intro t
      by_cases htx : t = x
      · subst htx
        have hnot : xs.contains t = false := by
          cases h : xs.contains t with
          | false => rfl
          | true => exact absurd (List.mem_of_elem_eq_true h) hnd.1
        simp only [List.contains_cons, BEq.rfl, Bool.true_or, ↓reduceIte, hnot, Bool.false_eq_true, add_zero]
      · have hne : (t == x) = false := beq_eq_false_iff_ne.mpr htx
        have hne' : (x == t) = false := beq_eq_false_iff_ne.mpr (Ne.symm htx)
        simp only [List.contains_cons, hne, hne', Bool.false_or, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hsumAdd : ∀ (ls : List Nat) (f g : Nat → Nat),
        (ls.map fun t => f t + g t).sum = (ls.map f).sum + (ls.map g).sum := by
      intro ls f g; induction ls with
      | nil => simp
      | cons a as iha => simp only [List.map_cons, List.sum_cons, iha]; omega
    simp_rw [hsplit]
    rw [hsumAdd, ih hnd.2 (fun t ht => hlt t (List.mem_cons_of_mem _ ht))]
    have hsingle : ((List.range ntid).map fun t => if t == x then c else 0).sum = c := by
      clear ih hsplit hsumAdd hnd hlt
      induction ntid with
      | zero => omega
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        by_cases hxn : x = n
        · subst hxn
          have hz : ((List.range x).map fun t => if t == x then c else 0).sum = 0 := by
            apply List.sum_eq_zero; intro y hy
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
            have htLt : t < x := List.mem_range.mp ht
            have hne : (t == x) = false := beq_eq_false_iff_ne.mpr (by omega)
            simp [hne]
          rw [hz]; simp
        · have hne : (n == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxn)
          rw [ihn (by omega)]; simp [hne]
    rw [hsingle, List.length_cons, Nat.succ_mul]
    omega

private theorem sum_over_partition {AS : AffSpec} (hpart : AS.checkPartition = true) (F : AffGroup → Nat) :
    ((List.range AS.ntid).map fun t =>
      match AS.groups.find? (fun g => g.threads.contains t) with
      | none => 0
      | some g => F g).sum =
    (AS.groups.map fun g => g.threads.length * F g).sum := by
  have ⟨_, hgrpsP, _⟩ := checkPartition_spec hpart
  have hlen1All : ∀ t < AS.ntid, (AS.groups.filter (fun g => g.threads.contains t)).length = 1 := by
    intro t ht
    unfold AffSpec.checkPartition at hpart
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at hpart
    rcases hpart.2 with (hflat | hmerged) | ⟨_, h2⟩
    · have hndAll : (AS.groups.flatMap (·.threads)).Nodup := by
        rw [hflat]; exact List.nodup_range
      exact flatMap_filter_length_eq_one AS.groups t hndAll (by rw [hflat]; exact List.mem_range.mpr ht)
    · have hperm : (AS.groups.flatMap (·.threads)).Perm (List.range AS.ntid) := by
        have hp := foldl_mergeSorted_perm AS.groups []
        simp only [List.nil_append] at hp
        rw [hmerged] at hp
        exact hp.symm
      have hndAll : (AS.groups.flatMap (·.threads)).Nodup :=
        hperm.nodup_iff.mpr List.nodup_range
      exact flatMap_filter_length_eq_one AS.groups t hndAll (hperm.mem_iff.mpr (List.mem_range.mpr ht))
    · exact h2 t (List.mem_range.mpr ht)
  have hpoint : ∀ t ∈ List.range AS.ntid,
      (match AS.groups.find? (fun g => g.threads.contains t) with
       | none => 0
       | some g => F g) =
      (AS.groups.map fun g => if g.threads.contains t then F g else 0).sum := by
    intro t htMem
    have ht : t < AS.ntid := List.mem_range.mp htMem
    have hlen1 : (AS.groups.filter (fun g => g.threads.contains t)).length = 1 := hlen1All t ht
    suffices ∀ (gs : List AffGroup), (gs.filter (fun g => g.threads.contains t)).length = 1 →
        (match gs.find? (fun g => g.threads.contains t) with | none => 0 | some g => F g) =
        (gs.map fun g => if g.threads.contains t then F g else 0).sum from this AS.groups hlen1
    intro gs
    induction gs with
    | nil => intro h; simp at h
    | cons g gs ih =>
      intro hlen
      simp only [List.filter_cons, List.find?_cons, List.map_cons, List.sum_cons] at hlen ⊢
      cases hc : g.threads.contains t with
      | false =>
        rw [hc] at hlen; simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hlen ⊢
        exact ih hlen
      | true =>
        rw [hc] at hlen; simp only [↓reduceIte, List.length_cons] at hlen ⊢
        have hzero : (gs.filter (fun g => g.threads.contains t)) = [] :=
          List.eq_nil_of_length_eq_zero (by omega)
        have hrest0 : (gs.map fun g => if g.threads.contains t then F g else 0).sum = 0 := by
          apply List.sum_eq_zero; intro y hy
          obtain ⟨g', hg'Mem, rfl⟩ := List.mem_map.mp hy
          cases hc' : g'.threads.contains t with
          | false => simp
          | true =>
            have : g' ∈ gs.filter (fun g => g.threads.contains t) := List.mem_filter.mpr ⟨hg'Mem, hc'⟩
            rw [hzero] at this; cases this
        omega
  rw [List.map_congr_left hpoint, list_sum_map_comm]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hgMem
  exact sum_range_contains_nodup (hgrpsP g hgMem).1 (hgrpsP g hgMem).2.1 (F g)

/-- Helper: static contribution of a single `AffOp` at `(q, j)` to static object `o` (`o % 5 ∉ {2,3}`) at phase `J`. -/
def AffOp.staticContribAt (op : AffOp) (o : Nat) (q j : Nat) (J : ℤ) : Nat :=
  match op with
  | .contrib o' amt num _ => if o' == o && num.eval q j == J then amt else 0
  | .tmaCopy o' _ _ bytes num _ => if o' == o && num.eval q j == J then bytes else 0
  | _ => 0

private theorem list_sum_map_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem evalAffOps_staticContribSum {t q j o : Nat} (ho2 : o % 5 ≠ 2) (ho3 : o % 5 ≠ 3)
    (ops : List AffOp) (J : ℤ) :
    listContribSum (evalAffOps t q j ops).1 o J +
    ((evalAffOps t q j ops).2.map fun cp => listContribSum cp o J).sum =
    (ops.map fun op => op.staticContribAt o q j J).sum := by
  induction ops with
  | nil => simp [evalAffOps, listContribSum]
  | cons op ops ih =>
    unfold evalAffOps at ih ⊢
    cases op with
    | contrib o' amt num r =>
      simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
        List.sum_cons, AffOp.staticContribAt] at ih ⊢
      omega
    | waitParity o' p num r =>
      simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
        List.sum_cons, AffOp.staticContribAt] at ih ⊢
      omega
    | waitRound o' num r =>
      simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
        List.sum_cons, AffOp.staticContribAt] at ih ⊢
      omega
    | tmaCopy o' sb ss byts num r =>
      have hne : (copyObjId (2 * (sb + t + ss * j)) == o) = false := by
        apply beq_eq_false_iff_ne.mpr; intro heq; unfold copyObjId at heq; omega
      simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
        listContribSum_nil, List.sum_cons, AffOp.staticContribAt, hne, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at ih ⊢
      omega
    | wgIssue w rd r =>
      have hne : (wgObjId w (rd.eval q j).toNat == o) = false := by
        apply beq_eq_false_iff_ne.mpr; intro heq; unfold wgObjId at heq; omega
      simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
        List.sum_cons, AffOp.staticContribAt, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add] at ih ⊢
      omega
    | wgWait w rd r =>
      simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
        List.sum_cons, AffOp.staticContribAt] at ih ⊢
      omega

private theorem foldl_append_evalAffOps (t q : Nat) (body : List AffOp) (n : Nat) :
    let r := (List.range n).foldl (init := ([], [])) fun (aa, cc) j =>
      let (ba, bc) := evalAffOps t q j body
      (aa ++ ba, cc ++ bc)
    r.1 = (List.range n).flatMap (fun j => (evalAffOps t q j body).1) ∧
    r.2 = (List.range n).flatMap (fun j => (evalAffOps t q j body).2) := by
  suffices ∀ (js : List Nat) (a0 : List (SyncAct × ℤ)) (c0 : List (List (SyncAct × ℤ))),
      let r := js.foldl (init := (a0, c0)) fun (aa, cc) j =>
        let (ba, bc) := evalAffOps t q j body
        (aa ++ ba, cc ++ bc)
      r.1 = a0 ++ js.flatMap (fun j => (evalAffOps t q j body).1) ∧
      r.2 = c0 ++ js.flatMap (fun j => (evalAffOps t q j body).2) by
    simpa using this (List.range n) [] []
  intro js
  induction js with
  | nil => intro a0 c0; simp
  | cons j js ih =>
    intro a0 c0
    dsimp only [List.foldl_cons, List.flatMap_cons]
    obtain ⟨h1, h2⟩ := ih (a0 ++ (evalAffOps t q j body).1) (c0 ++ (evalAffOps t q j body).2)
    exact ⟨by simpa [List.flatMap_cons, List.append_assoc] using h1,
           by simpa [List.flatMap_cons, List.append_assoc] using h2⟩

private theorem listContribSum_flatMap {α : Type} (xs : List α) (f : α → List (SyncAct × ℤ)) (o : Nat) (J : ℤ) :
    listContribSum (xs.flatMap f) o J = (xs.map fun x => listContribSum (f x) o J).sum := by
  induction xs with
  | nil => simp [listContribSum]
  | cons x xs ih =>
    rw [List.flatMap_cons, listContribSum_append, ih, List.map_cons, List.sum_cons]

/-- Static contribution of group `g` (independent of `t`) to static object `o` at `(q, J)`. -/
def AffGroup.staticContribAt (g : AffGroup) (o q : Nat) (J : ℤ) : Nat :=
  (g.pre.map fun op => op.staticContribAt o q 0 J).sum +
  (match g.loop? with
   | none => 0
   | some lp =>
     ((List.range (lp.tQ * (q : ℤ) + lp.tC).toNat).map fun j =>
       (lp.body.map fun op => op.staticContribAt o q j J).sum).sum) +
  (g.post.map fun op => op.staticContribAt o q 0 J).sum

private theorem evalThread_staticContribSum {g : AffGroup} {t q o : Nat} (ho2 : o % 5 ≠ 2) (ho3 : o % 5 ≠ 3)
    (J : ℤ) :
    listContribSum (g.evalThread t q).1 o J +
    ((g.evalThread t q).2.map fun cp => listContribSum cp o J).sum =
    g.staticContribAt o q J := by
  unfold AffGroup.evalThread AffGroup.staticContribAt
  dsimp only
  rw [listContribSum_append, listContribSum_append, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  have hpre := evalAffOps_staticContribSum (t := t) (q := q) (j := 0) ho2 ho3 g.pre J
  have hpost := evalAffOps_staticContribSum (t := t) (q := q) (j := 0) ho2 ho3 g.post J
  have hlp :
      (let p := match g.loop? with
        | none => ([], [])
        | some lp => (List.range (lp.tQ * (q : ℤ) + lp.tC).toNat).foldl (init := ([], [])) fun (aa, cc) j =>
            let (ba, bc) := evalAffOps t q j lp.body
            (aa ++ ba, cc ++ bc)
       listContribSum p.1 o J + (p.2.map fun cp => listContribSum cp o J).sum) =
      match g.loop? with
      | none => 0
      | some lp =>
        ((List.range (lp.tQ * (q : ℤ) + lp.tC).toNat).map fun j =>
          (lp.body.map fun op => op.staticContribAt o q j J).sum).sum := by
    cases h : g.loop? with
    | none => simp [listContribSum]
    | some lp =>
      dsimp only
      have ⟨h1, h2⟩ := foldl_append_evalAffOps t q lp.body (lp.tQ * (q : ℤ) + lp.tC).toNat
      rw [h1, h2, listContribSum_flatMap, list_sum_map_flatMap]
      have hadd : ∀ (ls : List Nat) (f g : Nat → Nat),
          (ls.map f).sum + (ls.map g).sum = (ls.map fun x => f x + g x).sum := by
        intro ls f g; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega
      rw [hadd]
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      exact evalAffOps_staticContribSum (t := t) (q := q) (j := j) ho2 ho3 lp.body J
  dsimp only at hlp
  omega

private theorem totalStaticContribSum {AS : AffSpec} {q o : Nat}
    (hpart : AS.checkPartition = true) (ho2 : o % 5 ≠ 2) (ho3 : o % 5 ≠ 3) (J : ℤ) :
    ((AS.evalAllThreads q).toList.map fun xs => listContribSum xs o J).sum =
    (AS.groups.map fun g => g.threads.length * g.staticContribAt o q J).sum := by
  unfold AffSpec.evalAllThreads
  rw [List.toList_toArray, List.map_append, List.sum_append, List.map_map, list_sum_map_flatMap,
    List.map_map]
  have hadd : ∀ (ls : List Nat) (f g : Nat → Nat),
      (ls.map f).sum + (ls.map g).sum = (ls.map fun x => f x + g x).sum := by
    intro ls f g; induction ls with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega
  rw [List.map_map, hadd]
  have hcongr : ∀ t ∈ List.range AS.ntid,
      listContribSum (match AS.groups.find? (fun (g : AffGroup) => g.threads.contains t) with
        | none => ([], []) | some g => g.evalThread t q).1 o J +
      (List.map (fun cp => listContribSum cp o J) (match AS.groups.find? (fun (g : AffGroup) => g.threads.contains t) with
        | none => ([], []) | some g => g.evalThread t q).2).sum =
      match AS.groups.find? (fun (g : AffGroup) => g.threads.contains t) with
      | none => 0
      | some g => g.staticContribAt o q J := by
    intro t _
    cases h : AS.groups.find? (fun (g : AffGroup) => g.threads.contains t) with
    | none => simp [listContribSum]
    | some g => exact evalThread_staticContribSum ho2 ho3 J
  simp only [Function.comp_apply]
  rw [List.map_congr_left hcongr]
  exact sum_over_partition hpart (fun g => g.staticContribAt o q J)

/-- Exact closed form for a single strictly-increasing affine loop site's sum over `j ∈ 0 .. nT-1`. -/
private theorem loop_site_sum_pos {num : Aff} {q nT amt : Nat} {J : ℤ} (hpos : 0 < num.aJ) :
    ((List.range nT).map fun j => if num.eval q j == J then amt else 0).sum =
    if num.atJ0.eval q 0 ≤ J ∧ J < num.atJ0.eval q 0 + num.aJ * (nT : ℤ) ∧
       (J - num.atJ0.eval q 0) % num.aJ = 0
    then amt else 0 := by
  have hbase : ∀ j : Nat, num.eval q j = num.atJ0.eval q 0 + num.aJ * (j : ℤ) := by
    intro j; simp [Aff.eval, Aff.atJ0]; ring
  by_cases hcond : num.atJ0.eval q 0 ≤ J ∧ J < num.atJ0.eval q 0 + num.aJ * (nT : ℤ) ∧
      (J - num.atJ0.eval q 0) % num.aJ = 0
  · rw [if_pos hcond]
    obtain ⟨hlo, hhi, hmod⟩ := hcond
    set j0 : Nat := ((J - num.atJ0.eval q 0) / num.aJ).toNat
    have hj0Eq : num.aJ * (j0 : ℤ) = J - num.atJ0.eval q 0 := by
      have hdiv0 : 0 ≤ (J - num.atJ0.eval q 0) / num.aJ := Int.ediv_nonneg (by omega) (by omega)
      have hdm := Int.mul_ediv_add_emod (J - num.atJ0.eval q 0) num.aJ
      have hj0Z : (j0 : ℤ) = (J - num.atJ0.eval q 0) / num.aJ := Int.toNat_of_nonneg hdiv0
      rw [hj0Z]; linarith
    have hj0Lt : j0 < nT := by nlinarith
    have hiff : ∀ j : Nat, (num.eval q j == J) = (j == j0) := by
      intro j
      rw [hbase]
      by_cases hjj0 : j = j0
      · subst hjj0; simp [hj0Eq]
      · have hne : num.atJ0.eval q 0 + num.aJ * (j : ℤ) ≠ J := by
          intro heq
          have : num.aJ * ((j : ℤ) - (j0 : ℤ)) = 0 := by linarith
          rcases Int.mul_eq_zero.mp this with h0 | h0
          · omega
          · exact hjj0 (by omega)
        simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hjj0]
    simp_rw [hiff]
    clear hiff hj0Eq hlo hhi hmod hbase hpos
    induction nT with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      by_cases hjn : j0 = n
      · subst hjn
        have hz : ((List.range j0).map fun j => if j == j0 then amt else 0).sum = 0 := by
          apply List.sum_eq_zero; intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          have hjLt : j < j0 := List.mem_range.mp hj
          simp [beq_eq_false_iff_ne.mpr (by omega : j ≠ j0)]
        rw [hz]; simp
      · rw [ih (by omega)]; simp [beq_eq_false_iff_ne.mpr (Ne.symm hjn)]
  · rw [if_neg hcond]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have hjLt : j < nT := List.mem_range.mp hj
    by_cases heq : num.eval q j = J
    · exfalso; apply hcond
      rw [hbase] at heq
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      have : J - num.atJ0.eval q 0 = num.aJ * (j : ℤ) := by linarith
      rw [this, Int.mul_emod_right]
    · simp [beq_eq_false_iff_ne.mpr heq]

/-- Helper: extract all static contrib sites for object `o` as `(weight, sec, amt, num, tQ, tC)`. -/
def AffSpec.staticContribSitesFor (AS : AffSpec) (o : Nat) : List (Nat × Nat × Nat × Aff × Nat × ℤ) :=
  AS.groups.flatMap fun g =>
    let w := g.threads.length
    let fromSec (sec : Nat) (ops : List AffOp) :=
      let (tQ, tC) := g.secDom sec
      ops.filterMap fun
        | .contrib o' amt num _ => if o' == o then some (w, sec, amt, num, tQ, tC) else none
        | .tmaCopy o' _ _ bytes num _ => if o' == o then some (w, sec, bytes, num, tQ, tC) else none
        | _ => none
    fromSec 0 g.pre ++
    (match g.loop? with | none => [] | some lp => fromSec 1 lp.body) ++
    fromSec 2 g.post

/-- Classification of a static contrib site on interval `[cLo, cHi)` and residue `rem (mod stepM)`:
`0` = definitely miss (contributes `0`), `1` = definitely hit (contributes `w * amt`), `2` = unknown.
Short-circuits disjoint intervals (`cHi ≤ lo` or `hi ≤ cLo`) BEFORE computing any `Int.emod`. -/
def classifySiteOnInterval (sec : Nat) (num : Aff) (tQ : Nat) (tC : ℤ)
    (cLo cHi : Aff) (stepM rem : Nat) : Nat :=
  let lo := num.atJ0
  if Aff.leQ cHi lo then 0
  else
    let hi : Aff :=
      if sec == 1 then ⟨lo.aQ + num.aJ * (tQ : ℤ), 0, lo.aC + num.aJ * tC⟩
      else lo.add (Aff.const 1)
    if Aff.leQ hi cLo then 0
    else
      let step : ℤ := if sec == 1 then num.aJ else 1
      let modMiss : Bool :=
        step > 1 && lo.aQ % step == 0 && ((rem : ℤ) % step != lo.aC % step)
      if modMiss then 0
      else
        let modHit : Bool :=
          step == 1 || (lo.aQ % step == 0 && (rem : ℤ) % step == lo.aC % step)
        if Aff.leQ lo cLo && Aff.leQ cHi hi && modHit then 1
        else 2

private theorem classifySiteOnInterval_eq_flat (sec : Nat) (num : Aff) (tQ : Nat) (tC : ℤ)
    (cLo cHi : Aff) (stepM rem : Nat) :
    classifySiteOnInterval sec num tQ tC cLo cHi stepM rem =
      let lo := num.atJ0
      let hi : Aff := if sec == 1 then ⟨lo.aQ + num.aJ * (tQ : ℤ), 0, lo.aC + num.aJ * tC⟩
        else lo.add (Aff.const 1)
      let step : ℤ := if sec == 1 then num.aJ else 1
      let modMiss : Bool := step > 1 && lo.aQ % step == 0 && ((rem : ℤ) % step != lo.aC % step)
      let modHit : Bool := step == 1 || (lo.aQ % step == 0 && (rem : ℤ) % step == lo.aC % step)
      if Aff.leQ hi cLo || Aff.leQ cHi lo || modMiss then 0
      else if Aff.leQ lo cLo && Aff.leQ cHi hi && modHit then 1
      else 2 := by
  unfold classifySiteOnInterval
  dsimp only
  split_ifs <;> simp_all

/-- Check if an interval `[cLo, cHi)` is guaranteed to contain NO `J` with `J % stepM = rem` for any `q ≥ 1`. -/
def intervalEmptyAtRem (cLo cHi : Aff) (stepM rem : Nat) : Bool :=
  Aff.leQ cHi cLo ||
  (cHi == cLo.add (Aff.const 1) && cLo.aQ % (stepM : ℤ) == 0 && cLo.aC % (stepM : ℤ) != (rem : ℤ))

/-- Fast unit-interval-aware residue checker for `[cLo, cHi) (mod stepM)`: when `cHi = cLo + 1`
and `stepM ∣ cLo.aQ`, only the unique residue `cLo.aC % stepM` can be non-empty. -/
def checkIntervalRems (cLo cHi : Aff) (stepM : Nat) (f : Nat → Bool) : Bool :=
  if cHi == cLo.add (Aff.const 1) && cLo.aQ % (stepM : ℤ) == 0 then
    let r := (cLo.aC % (stepM : ℤ)).toNat
    if intervalEmptyAtRem cLo cHi stepM r then true else f r
  else
    (List.range stepM).all fun rem =>
      if intervalEmptyAtRem cLo cHi stepM rem then true else f rem

private theorem checkIntervalRems_sound {cLo cHi : Aff} {stepM : Nat} {f : Nat → Bool}
    (hstep : 0 < stepM) (h : checkIntervalRems cLo cHi stepM f = true)
    {rem : Nat} (hrem : rem < stepM) (hne : intervalEmptyAtRem cLo cHi stepM rem = false) :
    f rem = true := by
  unfold checkIntervalRems at h
  by_cases hu : (cHi == cLo.add (Aff.const 1) && cLo.aQ % (stepM : ℤ) == 0) = true
  · rw [if_pos hu] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    have hmodNN : 0 ≤ cLo.aC % (stepM : ℤ) := Int.emod_nonneg _ (by omega)
    have hremEq : rem = (cLo.aC % (stepM : ℤ)).toNat := by
      by_contra hneq
      have hneZ : cLo.aC % (stepM : ℤ) ≠ (rem : ℤ) := by omega
      have hemp : intervalEmptyAtRem cLo cHi stepM rem = true := by
        unfold intervalEmptyAtRem; simp [hu.1, hu.2, hneZ]
      rw [hemp] at hne; cases hne
    dsimp only at h
    rw [← hremEq, hne] at h; exact h
  · rw [if_neg hu] at h
    have h1 := List.all_eq_true.mp h rem (List.mem_range.mpr hrem)
    rw [hne] at h1; exact h1

/-- Adjacent pairs of a list. -/
def adjPairs {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: adjPairs (b :: rest)
  | _ => []

/-- Decidable check for `Exact` on a single static object `ob`. -/
def AffSpec.checkObjExact (AS : AffSpec) (ob : AffObj) : Bool :=
  let need := max 1 ob.need
  let sites := AS.staticContribSitesFor ob.objId
  let cutsOk : Bool :=
    ob.stepM > 0 &&
    (ob.periodicNeeds.isEmpty || ob.stepM % ob.periodicNeeds.length == 0) &&
    ob.phases.aJ == 0 &&
    ob.objId % 5 != 2 && ob.objId % 5 != 3 &&
    !ob.cuts.isEmpty &&
    ob.cuts.head? == some (Aff.const 0) &&
    ob.cuts.getLast? == some ob.phases &&
    ob.cuts.all (fun c => c.aJ == 0) &&
    (adjPairs ob.cuts).all (fun (a, b) => Aff.leQ a b)
  let sitesOk : Bool :=
    sites.all fun (_, sec, amt, num, tQ, tC) =>
      amt > 0 &&
      Aff.nonnegOn num tQ tC &&
      Aff.leOn num ob.phases tQ tC &&
      (if sec == 1 then
        num.aJ > 0 && (ob.stepM : ℤ) % num.aJ == 0 && num.aQ % num.aJ == 0
       else true)
  let intervalsOk : Bool :=
    (adjPairs ob.cuts).all fun (cLo, cHi) =>
      let isUnitConst := cHi == cLo.add (Aff.const 1) && cLo.aQ == 0 && decide (0 ≤ cLo.aC)
      let rnOk := if !ob.periodicNeeds.isEmpty || isUnitConst then true else
        ob.roundNeeds.all fun (r, _) =>
          Aff.leQ (Aff.const (Int.ofNat (r + 1))) cLo || Aff.leQ cHi (Aff.const (Int.ofNat r))
      rnOk &&
      checkIntervalRems cLo cHi ob.stepM fun rem =>
        let targetNeed :=
          if !ob.periodicNeeds.isEmpty then ob.needAt rem
          else if isUnitConst then ob.needAt cLo.aC.toNat
          else need
        let cls := sites.map fun (w, sec, amt, num, tQ, tC) =>
          (w * amt, classifySiteOnInterval sec num tQ tC cLo cHi ob.stepM rem)
        cls.all (fun p => p.2 != 2) &&
        (cls.map fun p => if p.2 == 1 then p.1 else 0).sum == targetNeed
  let restOk : Bool :=
    let isConstPh := ob.phases.aQ == 0 && decide (0 ≤ ob.phases.aC)
    let restNeed :=
      if isConstPh then ob.needAt ob.phases.aC.toNat
      else if ob.periodicNeeds.isEmpty then need
      else ob.periodicNeeds.foldl (fun acc x => min acc (max 1 x)) need
    let restRnOk := if !ob.periodicNeeds.isEmpty || isConstPh then true else
      ob.roundNeeds.all fun (r, _) => Aff.ltQ (Aff.const (Int.ofNat r)) ob.phases
    let upper := (sites.map fun (w, sec, amt, num, tQ, tC) =>
      let lo := num.atJ0
      let hi : Aff :=
        if sec == 1 then ⟨lo.aQ + num.aJ * (tQ : ℤ), 0, lo.aC + num.aJ * (tC - 1) + 1⟩
        else lo.add (Aff.const 1)
      if Aff.leQ hi ob.phases || Aff.ltQ ob.phases lo then 0 else w * amt).sum
    restRnOk && upper < restNeed
  cutsOk && sitesOk && intervalsOk && restOk

/-- Signature of all `wgIssue w` ops in a group: `(sec, tQ, tC, rd)`. -/
def AffGroup.wgIssueSigs (g : AffGroup) (w : Nat) : List (Nat × Nat × ℤ × Aff) :=
  let fromSec (sec : Nat) (ops : List AffOp) :=
    let (tQ, tC) := g.secDom sec
    ops.filterMap fun
      | .wgIssue w' rd _ => if w' == w then some (sec, tQ, tC, rd) else none
      | _ => none
  fromSec 0 g.pre ++
  (match g.loop? with | none => [] | some lp => fromSec 1 lp.body) ++
  fromSec 2 g.post

/-- Decidable check that two `(tQ1, tC1, rd1)` and `(tQ2, tC2, rd2)` affine ranges are disjoint for all `q ≥ 1`. -/
def Aff.checkDisjoint (rd1 : Aff) (tQ1 : Nat) (tC1 : ℤ) (rd2 : Aff) (tQ2 : Nat) (tC2 : ℤ) : Bool :=
  -- `checkPhaseRankLt` already checks `phaseModDisjoint` first, then checks `1 < 0` (impossible)
  -- whenever `rd1(q, j1) = rd2(q, j2)` is reachable, so it returns true iff disjoint on domain!
  Aff.checkPhaseRankLt rd1 (Aff.const 1) tQ1 tC1 rd2 (Aff.const 0) tQ2 tC2

/-- O(N) mod-`S` bucketed pairwise disjointness check on indexed `wgIssueSigs`. -/
def checkWgSigsDisjoint (sigs : List (Nat × Nat × ℤ × Aff)) : Bool :=
  let idxSigs := sigs.zipIdx
  let checkPair (a b : (Nat × Nat × ℤ × Aff) × Nat) : Bool :=
    if a.2 == b.2 then true
    else Aff.checkDisjoint a.1.2.2.2 a.1.2.1 a.1.2.2.1 b.1.2.2.2 b.1.2.1 b.1.2.2.1
  let gNat := sigs.foldl (fun acc s =>
    Aff.fastGcd (Aff.fastGcd acc s.2.2.2.aQ.natAbs) s.2.2.2.aJ.natAbs) 0
  if gNat > 1 then
    let S : ℤ := (gNat : ℤ)
    let divOk (s : Nat × Nat × ℤ × Aff) : Bool :=
      s.2.2.2.aQ % S == 0 && s.2.2.2.aJ % S == 0
    if sigs.all divOk then
      let m := BinMap.ofListDedup 9 (fun p : (Nat × Nat × ℤ × Aff) × Nat => (p.1.2.2.2.aC % S).toNat % 257) idxSigs
      BinMap.allLeaves1 (fun xs => xs.all fun a => xs.all fun b => checkPair a b) m
    else idxSigs.all fun a => idxSigs.all fun b => checkPair a b
  else idxSigs.all fun a => idxSigs.all fun b => checkPair a b

/-- Decidable check for `Exact` on all `wgObjId w r` dynamic objects. -/
def AffSpec.checkWgExact (AS : AffSpec) : Bool :=
  let allW : List Nat := (AS.wgIssueSites.map (·.1)).eraseDups
  allW.all fun w =>
    let gsW := AS.groups.filter (fun g => !(g.wgIssueSigs w).isEmpty)
    let totThreads := (gsW.map (·.threads.length)).sum
    match gsW with
    | [] => true
    | g0 :: rest =>
      let sigs := g0.wgIssueSigs w
      totThreads == 128 &&
      rest.all (fun g => g.wgIssueSigs w == sigs) &&
      -- Each site in `sigs` has non-negative `rd`, strictly increasing if in loop (`aJ > 0`),
      -- and distinct sites have disjoint `rd` ranges (O(N) mod-S bucketed)!
      sigs.all (fun (sec1, tQ1, tC1, rd1) =>
        Aff.nonnegOn rd1 tQ1 tC1 && (if sec1 == 1 then rd1.aJ > 0 else true)) &&
      checkWgSigsDisjoint sigs

/-- Exact check without duplicating `checkCopySlots` (used inside `checkAll` where
`checkNoCircularWait` already verifies `checkCopySlots`). -/
def AffSpec.checkExactBody (AS : AffSpec) : Bool :=
  AS.objects.all (fun ob => AS.checkObjExact ob) &&
  AS.staticContribSites.all (fun (o, _, _, _, _) => AS.objects.any (·.objId == o)) &&
  AS.checkWgExact

/-- Complete decidable check for `SyncModel.Exact`. -/
def AffSpec.checkExact (AS : AffSpec) : Bool :=
  AS.checkCopySlots && AS.checkExactBody

/-- Helper: decompose `g.staticContribAt o q J` into `sites.map ...`. -/
private theorem group_staticContrib_eq_sites_sum (AS : AffSpec) (o q : Nat) (J : ℤ)
    (hLoopPos : ∀ g ∈ AS.groups, ∀ lp, g.loop? = some lp → ∀ op ∈ lp.body,
      match op with
      | .contrib o' _ num _ => o' = o → 0 < num.aJ
      | .tmaCopy o' _ _ _ num _ => o' = o → 0 < num.aJ
      | _ => True) :
    (AS.groups.map fun g => g.threads.length * g.staticContribAt o q J).sum =
    ((AS.staticContribSitesFor o).map fun (w, sec, amt, num, tQ, tC) =>
      let lo := num.atJ0.eval q 0
      if sec == 1 then
        let nT := (tQ * (q : ℤ) + tC).toNat
        if lo ≤ J ∧ J < lo + num.aJ * (nT : ℤ) ∧ (J - lo) % num.aJ = 0 then w * amt else 0
      else
        if lo = J then w * amt else 0).sum := by
  have hmulSum : ∀ (w : Nat) (xs : List Nat), w * xs.sum = (xs.map (w * ·)).sum := by
    intro w xs; induction xs with
    | nil => simp
    | cons x xs ih => simp [List.sum_cons, Nat.mul_add, ih]
  have hsec02 : ∀ (w : Nat) (sec : Nat) (hsec : sec ≠ 1) (ops : List AffOp),
      w * (ops.map fun op => op.staticContribAt o q 0 J).sum =
      ((ops.filterMap fun
        | .contrib o' amt num _ => if o' == o then some (w, sec, amt, num, (0 : Nat), (1 : ℤ)) else none
        | .tmaCopy o' _ _ bytes num _ => if o' == o then some (w, sec, bytes, num, (0 : Nat), (1 : ℤ)) else none
        | _ => none).map fun (w, sec, amt, num, tQ, tC) =>
          let lo := num.atJ0.eval q 0
          if sec == 1 then
            let nT := (tQ * (q : ℤ) + tC).toNat
            if lo ≤ J ∧ J < lo + num.aJ * (nT : ℤ) ∧ (J - lo) % num.aJ = 0 then w * amt else 0
          else
            if lo = J then w * amt else 0).sum := by
    intro w sec hsec ops
    have hsecF : (sec == 1) = false := beq_eq_false_iff_ne.mpr hsec
    induction ops with
    | nil => simp
    | cons op ops ih =>
      rw [List.map_cons, List.sum_cons, Nat.mul_add, ih]
      cases op with
      | contrib o' amt num r =>
        simp only [AffOp.staticContribAt, List.filterMap_cons]
        by_cases ho : o' = o
        · subst ho
          simp only [BEq.rfl, Bool.true_and, List.map_cons, List.sum_cons, hsecF,
            Bool.false_eq_true, ↓reduceIte, Aff.eval_atJ0]
          by_cases hJ : num.eval q 0 = J
          · simp [hJ]
          · simp [hJ, beq_eq_false_iff_ne.mpr hJ]
        · simp [beq_eq_false_iff_ne.mpr ho]
      | tmaCopy o' sb ss byts num r =>
        simp only [AffOp.staticContribAt, List.filterMap_cons]
        by_cases ho : o' = o
        · subst ho
          simp only [BEq.rfl, Bool.true_and, List.map_cons, List.sum_cons, hsecF,
            Bool.false_eq_true, ↓reduceIte, Aff.eval_atJ0]
          by_cases hJ : num.eval q 0 = J
          · simp [hJ]
          · simp [hJ, beq_eq_false_iff_ne.mpr hJ]
        · simp [beq_eq_false_iff_ne.mpr ho]
      | _ => simp [AffOp.staticContribAt]
  have hsec1 : ∀ (w : Nat) (lp : AffLoop) (ops : List AffOp)
      (hPos : ∀ op ∈ ops, match op with
        | .contrib o' _ num _ => o' = o → 0 < num.aJ
        | .tmaCopy o' _ _ _ num _ => o' = o → 0 < num.aJ
        | _ => True),
      w * ((List.range (lp.tQ * (q : ℤ) + lp.tC).toNat).map fun j =>
            (ops.map fun op => op.staticContribAt o q j J).sum).sum =
      ((ops.filterMap fun
        | .contrib o' amt num _ => if o' == o then some (w, 1, amt, num, lp.tQ, lp.tC) else none
        | .tmaCopy o' _ _ bytes num _ => if o' == o then some (w, 1, bytes, num, lp.tQ, lp.tC) else none
        | _ => none).map fun (w, sec, amt, num, tQ, tC) =>
          let lo := num.atJ0.eval q 0
          if sec == 1 then
            let nT := (tQ * (q : ℤ) + tC).toNat
            if lo ≤ J ∧ J < lo + num.aJ * (nT : ℤ) ∧ (J - lo) % num.aJ = 0 then w * amt else 0
          else
            if lo = J then w * amt else 0).sum := by
    intro w lp ops hPos
    rw [list_sum_map_comm]
    induction ops with
    | nil => simp
    | cons op ops ih =>
      rw [List.map_cons, List.sum_cons, Nat.mul_add, ih (fun op' h => hPos op' (List.mem_cons_of_mem _ h))]
      have hopP := hPos op List.mem_cons_self
      cases op with
      | contrib o' amt num r =>
        simp only [AffOp.staticContribAt, List.filterMap_cons]
        by_cases ho : o' = o
        · subst ho
          simp only [BEq.rfl, Bool.true_and, List.map_cons, List.sum_cons, ↓reduceIte]
          rw [loop_site_sum_pos (hopP rfl)]
          split_ifs <;> simp
        · have hne : (o' == o) = false := beq_eq_false_iff_ne.mpr ho
          simp [hne]
      | tmaCopy o' sb ss byts num r =>
        simp only [AffOp.staticContribAt, List.filterMap_cons]
        by_cases ho : o' = o
        · subst ho
          simp only [BEq.rfl, Bool.true_and, List.map_cons, List.sum_cons, ↓reduceIte]
          rw [loop_site_sum_pos (hopP rfl)]
          split_ifs <;> simp
        · have hne : (o' == o) = false := beq_eq_false_iff_ne.mpr ho
          simp [hne]
      | _ => simp [AffOp.staticContribAt]
  unfold AffSpec.staticContribSitesFor
  rw [list_sum_map_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hgMem
  dsimp only
  unfold AffGroup.staticContribAt
  rw [Nat.mul_add, Nat.mul_add, List.map_append, List.map_append, List.sum_append, List.sum_append]
  congr 1
  · congr 1
    · simpa [AffGroup.secDom] using hsec02 g.threads.length 0 (by omega) g.pre
    · cases hlp : g.loop? with
      | none => simp
      | some lp =>
        simpa [AffGroup.secDom, hlp] using hsec1 g.threads.length lp lp.body (hLoopPos g hgMem lp hlp)
  · simpa [AffGroup.secDom] using hsec02 g.threads.length 2 (by omega) g.post

/-- Helper: find an interval `[cLo, cHi)` in `adjPairs cuts` containing `J` when `head = 0 ≤ J < last`. -/
private theorem mem_adjPairs_interval {cuts : List Aff} {q : Nat} {J : ℤ} {c0 cN : Aff}
    (hhead : cuts.head? = some c0) (hlast : cuts.getLast? = some cN)
    (hlo : c0.eval q 0 ≤ J) (hhi : J < cN.eval q 0) :
    ∃ cLo cHi, (cLo, cHi) ∈ adjPairs cuts ∧ cLo.eval q 0 ≤ J ∧ J < cHi.eval q 0 := by
  induction cuts generalizing c0 with
  | nil => simp at hhead
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; omega
    | cons b bs =>
      by_cases hJb : J < b.eval q 0
      · exact ⟨a, b, List.mem_cons_self, hlo, hJb⟩
      · have hlast' : (b :: bs).getLast? = some cN := by simpa using hlast
        obtain ⟨cLo, cHi, hm, h1, h2⟩ := ih rfl hlast' (by omega)
        exact ⟨cLo, cHi, List.mem_cons_of_mem _ hm, h1, h2⟩

private theorem list_lookup_eq_none_of_ne {α : Type} :
    ∀ (xs : List (Nat × α)) (J : Nat), (∀ p ∈ xs, p.1 ≠ J) → xs.lookup J = none
  | [], _, _ => rfl
  | (r, v) :: rest, J, hne => by
    have h1 : r ≠ J := hne (r, v) List.mem_cons_self
    have hbeq : (J == r) = false := beq_eq_false_iff_ne.mpr h1.symm
    simp [List.lookup, hbeq, list_lookup_eq_none_of_ne rest J (fun p hp => hne p (List.mem_cons_of_mem _ hp))]

private theorem foldl_min_max1_le_init (xs : List Nat) (a : Nat) :
    xs.foldl (fun acc x => min acc (max 1 x)) a ≤ a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

private theorem foldl_min_max1_le_mem (xs : List Nat) (a x : Nat) (hx : x ∈ xs) :
    xs.foldl (fun acc y => min acc (max 1 y)) a ≤ max 1 x := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (foldl_min_max1_le_init ys _) (Nat.min_le_right _ _)
    · exact ih _ hmem

private theorem foldl_min_max1_le_getElem? (xs : List Nat) (k d : Nat) :
    xs.foldl (fun acc x => min acc (max 1 x)) (max 1 d) ≤ max 1 ((xs[k]?).getD d) := by
  cases h : xs[k]? with
  | none => exact foldl_min_max1_le_init xs (max 1 d)
  | some v => exact foldl_min_max1_le_mem xs (max 1 d) v (List.mem_of_getElem? h)

/-- Soundness of `AffSpec.checkObjExact` for a static object `ob` at `q ≥ 1`. -/
private theorem checkObjExact_sound {AS : AffSpec} {ob : AffObj} {q : Nat} (hq : 1 ≤ q)
    (hpart : AS.checkPartition = true) (hob : AS.checkObjExact ob = true) :
    (∀ J : Nat, J < (ob.phases.eval q 0).toNat →
      ((AS.evalAllThreads q).toList.map fun xs => listContribSum xs ob.objId (J : ℤ)).sum =
        ob.needAt J) ∧
    ((AS.evalAllThreads q).toList.map fun xs =>
      listContribSum xs ob.objId ((ob.phases.eval q 0).toNat : ℤ)).sum <
        ob.needAt (ob.phases.eval q 0).toNat := by
  have ⟨_, hgrpsP, _⟩ := checkPartition_spec hpart
  unfold AffSpec.checkObjExact at hob
  simp only [Bool.and_eq_true] at hob
  obtain ⟨⟨⟨hcuts, hsites⟩, hint⟩, hrest⟩ := hob
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', Bool.or_eq_true] at hcuts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hstepPos, hperDvd⟩, hphAJ0⟩, ho2⟩, ho3⟩, hneCuts⟩, hhead0⟩, hlastPh⟩, hcutsAJ0⟩, hcutsMono⟩ := hcuts
  have hsitesAll := List.all_eq_true.mp hsites
  have hLoopPos : ∀ g ∈ AS.groups, ∀ lp, g.loop? = some lp → ∀ op ∈ lp.body,
      match op with
      | .contrib o' _ num _ => o' = ob.objId → 0 < num.aJ
      | .tmaCopy o' _ _ _ num _ => o' = ob.objId → 0 < num.aJ
      | _ => True := by
    intro g hgMem lp hlp op hopMem
    cases op with
    | contrib o' amt num r =>
      intro hoEq; subst o'
      have hm : (g.threads.length, 1, amt, num, lp.tQ, lp.tC) ∈ AS.staticContribSitesFor ob.objId := by
        unfold AffSpec.staticContribSitesFor
        exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
          (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, hopMem, by simp [AffGroup.secDom, hlp]⟩))⟩
      have hok := hsitesAll _ hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, BEq.rfl, ↓reduceIte] at hok
      exact hok.2.1.1
    | tmaCopy o' sb ss byts num r =>
      intro hoEq; subst o'
      have hm : (g.threads.length, 1, byts, num, lp.tQ, lp.tC) ∈ AS.staticContribSitesFor ob.objId := by
        unfold AffSpec.staticContribSitesFor
        exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
          (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, hopMem, by simp [AffGroup.secDom, hlp]⟩))⟩
      have hok := hsitesAll _ hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, BEq.rfl, ↓reduceIte] at hok
      exact hok.2.1.1
    | _ => trivial
  -- Helper: for any `s ∈ staticContribSitesFor ob.objId` with `sec = 1`, `tQ * q + tC ≥ 1`!
  have hsiteTripPos : ∀ w sec amt num tQ tC,
      (w, sec, amt, num, tQ, tC) ∈ AS.staticContribSitesFor ob.objId → sec = 1 →
      1 ≤ (tQ : ℤ) * (q : ℤ) + tC := by
    intro w sec amt num tQ tC hm hsec1
    subst hsec1
    unfold AffSpec.staticContribSitesFor at hm
    obtain ⟨g, hgMem, hgm⟩ := List.mem_flatMap.mp hm
    rcases List.mem_append.mp hgm with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h1
        cases op <;> simp at hop
      · cases hlp : g.loop? with
        | none => rw [hlp] at h2; cases h2
        | some lp =>
          rw [hlp] at h2
          obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h2
          have hT := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
          simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hT
          cases op with
          | contrib o' _ _ _ | tmaCopy o' _ _ _ _ _ =>
            simp only [AffGroup.secDom, hlp, ↓reduceIte] at hop
            split_ifs at hop; cases hop; exact hT
          | _ => cases hop
    · obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h3
      cases op <;> simp at hop
  -- Helper: evaluate a single site's term
  let siteTerm (J : ℤ) (s : Nat × Nat × Nat × Aff × Nat × ℤ) : Nat :=
    let (w, sec, amt, num, tQ, tC) := s
    let lo := num.atJ0.eval q 0
    if sec == 1 then
      let nT := (tQ * (q : ℤ) + tC).toNat
      if lo ≤ J ∧ J < lo + num.aJ * (nT : ℤ) ∧ (J - lo) % num.aJ = 0 then w * amt else 0
    else
      if lo = J then w * amt else 0
  constructor
  · -- Part 1: `J < (ob.phases.eval q 0).toNat` → sum = `max 1 ob.need`
    intro J hJlt
    rw [totalStaticContribSum hpart ho2 ho3, group_staticContrib_eq_sites_sum AS ob.objId q J hLoopPos]
    have hJZlt : (J : ℤ) < ob.phases.eval q 0 := by omega
    have h0le : (Aff.const 0).eval q 0 ≤ (J : ℤ) := by simp [Aff.eval, Aff.const]
    obtain ⟨cLo, cHi, hpairMem, hcLoLe, hJltHi⟩ := mem_adjPairs_interval hhead0 hlastPh h0le hJZlt
    set rem : Nat := J % ob.stepM
    have hremLt : rem < ob.stepM := Nat.mod_lt J hstepPos
    have hremMem : rem ∈ List.range ob.stepM := List.mem_range.mpr hremLt
    have hintC := List.all_eq_true.mp hint (cLo, cHi) hpairMem
    have ⟨hrnRaw, hintRem⟩ := Bool.and_eq_true_iff.mp hintC
    set isU : Bool := cHi == cLo.add (Aff.const 1) && cLo.aQ == 0 && decide (0 ≤ cLo.aC)
    have htargetEq : (if (!ob.periodicNeeds.isEmpty) = true then ob.needAt rem
        else if isU = true then ob.needAt cLo.aC.toNat else max 1 ob.need) = ob.needAt J := by
      by_cases hper : ob.periodicNeeds.isEmpty = true
      · simp only [hper, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcLoAJ0 : cLo.aJ = 0 := by
          have hmemLo : cLo ∈ ob.cuts := by
            have : ∀ (cs : List Aff), (cLo, cHi) ∈ adjPairs cs → cLo ∈ cs := by
              intro cs; induction cs with
              | nil => intro h; simp [adjPairs] at h
              | cons x rest ih =>
                cases rest with
                | nil => intro h; simp [adjPairs] at h
                | cons y ys =>
                  intro h; rcases List.mem_cons.mp h with heq | htl
                  · injection heq with h1 _; rw [h1]; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ih htl)
            exact this ob.cuts hpairMem
          exact beq_iff_eq.mp (List.all_eq_true.mp hcutsAJ0 cLo hmemLo)
        by_cases hu : isU = true
        · rw [if_pos hu]
          simp only [isU, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hu
          have hhiE : cHi.eval q 0 = cLo.eval q 0 + 1 := by
            rw [hu.1.1, Aff.eval_add]; simp [Aff.eval, Aff.const]
          have hloE : cLo.eval q 0 = cLo.aC := by simp [Aff.eval, hu.1.2, hcLoAJ0]
          have hJeq : J = cLo.aC.toNat := by omega
          rw [hJeq]
        · rw [if_neg hu]
          have hrn : ob.roundNeeds.all (fun p =>
              Aff.leQ (Aff.const (Int.ofNat (p.1 + 1))) cLo || Aff.leQ cHi (Aff.const (Int.ofNat p.1))) = true := by
            have hcond : ¬((!ob.periodicNeeds.isEmpty) = true ∨ isU = true) := by
              simp [hper, hu]
            simp only [Bool.or_eq_true] at hrnRaw
            rw [if_neg hcond] at hrnRaw
            exact hrnRaw
          have hnone : ob.roundNeeds.lookup J = none := by
            apply list_lookup_eq_none_of_ne
            intro p hp hpeq
            have hok := List.all_eq_true.mp hrn p hp
            simp only [Bool.or_eq_true] at hok
            rcases hok with h1 | h2
            · have hl := Aff.leQ_sound h1 hq
              have hc1 : (Aff.const (Int.ofNat (p.1 + 1))).eval q 0 = (p.1 : ℤ) + 1 := by
                simp [Aff.eval, Aff.const]
              rw [hc1] at hl; omega
            · have hl := Aff.leQ_sound h2 hq
              have hc2 : (Aff.const (Int.ofNat p.1)).eval q 0 = (p.1 : ℤ) := by
                simp [Aff.eval, Aff.const]
              rw [hc2] at hl; omega
          simp [AffObj.needAt, hper, hnone]
      · have hperF : ob.periodicNeeds.isEmpty = false := by cases h : ob.periodicNeeds.isEmpty <;> simp_all
        simp only [hperF, Bool.not_false, ↓reduceIte]
        have hdvd : ob.periodicNeeds.length ∣ ob.stepM := by
          rcases hperDvd with h1 | h2
          · rw [hperF] at h1; cases h1
          · exact Nat.dvd_of_mod_eq_zero h2
        unfold AffObj.needAt
        simp only [hperF, Bool.false_eq_true, ↓reduceIte, rem]
        rw [Nat.mod_mod_of_dvd J hdvd]
    -- `intervalEmptyAtRem cLo cHi ob.stepM rem` MUST be false because `J` is in `[cLo, cHi)` with `J % stepM = rem`!
    have hnotEmpty : intervalEmptyAtRem cLo cHi ob.stepM rem = false := by
      unfold intervalEmptyAtRem
      have h1 : Aff.leQ cHi cLo = false := by
        cases h : Aff.leQ cHi cLo with
        | false => rfl
        | true => have := Aff.leQ_sound h hq; omega
      rw [h1, Bool.false_or]
      cases h2 : (cHi == cLo.add (Aff.const 1)) with
      | false => simp
      | true =>
        cases h3 : (cLo.aQ % (ob.stepM : ℤ) == 0) with
        | false => simp
        | true =>
          have hhiEq : cHi = cLo.add (Aff.const 1) := beq_iff_eq.mp h2
          have hJeq : (J : ℤ) = cLo.eval q 0 := by
            have : cHi.eval q 0 = cLo.eval q 0 + 1 := by
              rw [hhiEq, Aff.eval_add]; simp [Aff.eval, Aff.const]
            omega
          have haQ0 : cLo.aQ % (ob.stepM : ℤ) = 0 := beq_iff_eq.mp h3
          have hmodEq : cLo.aC % (ob.stepM : ℤ) = (rem : ℤ) := by
            have hremZ : (rem : ℤ) = (J : ℤ) % (ob.stepM : ℤ) := by simp [rem]
            rw [hremZ, hJeq]
            unfold Aff.eval
            simp only [Nat.cast_zero, mul_zero, add_zero]
            rw [Int.add_emod, Int.mul_emod, haQ0, zero_mul, Int.zero_emod, zero_add, Int.emod_emod]
          simp [hmodEq]
    have hintPair := checkIntervalRems_sound hstepPos hintRem hremLt hnotEmpty
    simp only [Bool.and_eq_true] at hintPair
    rcases hintPair with ⟨hno2, hsumEqB⟩
    have hsumEq : ((AS.staticContribSitesFor ob.objId).map fun s =>
        if classifySiteOnInterval s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 cLo cHi ob.stepM rem == 1 then s.1 * s.2.2.1 else 0).sum =
        (if (!ob.periodicNeeds.isEmpty) = true then ob.needAt rem
         else if isU = true then ob.needAt cLo.aC.toNat else max 1 ob.need) := by
      simpa [isU, List.map_map, Function.comp_def] using beq_iff_eq.mp hsumEqB
    rw [← htargetEq, ← hsumEq]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hsMem
    rcases s with ⟨w, sec, amt, num, tQ, tC⟩
    have hsOk := hsitesAll _ hsMem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsOk
    have hclsNe2 : classifySiteOnInterval sec num tQ tC cLo cHi ob.stepM rem ≠ 2 := by
      have hmCls : (w * amt, classifySiteOnInterval sec num tQ tC cLo cHi ob.stepM rem) ∈
          (AS.staticContribSitesFor ob.objId).map (fun (w, sec, amt, num, tQ, tC) =>
            (w * amt, classifySiteOnInterval sec num tQ tC cLo cHi ob.stepM rem)) :=
        List.mem_map.mpr ⟨_, hsMem, rfl⟩
      exact bne_iff_ne.mp (List.all_eq_true.mp hno2 _ hmCls)
    dsimp only [Function.comp_apply]
    -- Show `siteTerm J = if classifySiteOnInterval ... == 1 then w * amt else 0`
    rw [classifySiteOnInterval_eq_flat] at hclsNe2 ⊢
    dsimp only at hclsNe2 ⊢
    have hhiEq :
        (if sec == 1 then (⟨num.atJ0.aQ + num.aJ * ↑tQ, 0, num.atJ0.aC + num.aJ * tC⟩ : Aff).eval q 0
         else (num.atJ0.add (Aff.const 1)).eval q 0) =
        if sec == 1 then num.atJ0.eval q 0 + num.aJ * ((tQ * (q : ℤ) + tC).toNat : ℤ)
        else num.atJ0.eval q 0 + 1 := by
      by_cases hs1 : sec = 1
      · subst hs1
        have hT1 := hsiteTripPos w 1 amt num tQ tC hsMem rfl
        have htoNat : ((tQ * (q : ℤ) + tC).toNat : ℤ) = (tQ : ℤ) * (q : ℤ) + tC := by omega
        simp only [BEq.rfl, ↓reduceIte, htoNat, Aff.eval, Aff.atJ0]
        ring
      · have hne : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Aff.eval_add]
        simp [Aff.eval, Aff.const]
    have hJmod : ∀ (step : ℤ), 0 < step → (ob.stepM : ℤ) % step = 0 →
        (J : ℤ) % step = (rem : ℤ) % step := by
      intro step hstPos hdvd
      have hdiv : step ∣ (ob.stepM : ℤ) := Int.dvd_of_emod_eq_zero hdvd
      have hremZ : (rem : ℤ) = (J : ℤ) % (ob.stepM : ℤ) := by simp [rem]
      rw [hremZ]
      exact (Int.emod_emod_of_dvd (J : ℤ) hdiv).symm
    have hdiffMod : ∀ (step : ℤ), 0 < step → (ob.stepM : ℤ) % step = 0 → num.atJ0.aQ % step = 0 →
        (((J : ℤ) - num.atJ0.eval q 0) % step = 0 ↔ (rem : ℤ) % step = num.atJ0.aC % step) := by
      intro step hstPos hdvd haQ0
      have hloMod : num.atJ0.eval q 0 % step = num.atJ0.aC % step := by
        unfold Aff.eval; simp only [Nat.cast_zero, mul_zero, add_zero]
        rw [Int.add_emod, Int.mul_emod, haQ0, zero_mul, Int.zero_emod, zero_add, Int.emod_emod]
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, hJmod step hstPos hdvd, hloMod]
    set hiA : Aff := if sec == 1 then ⟨num.atJ0.aQ + num.aJ * ↑tQ, 0, num.atJ0.aC + num.aJ * tC⟩
                     else num.atJ0.add (Aff.const 1)
    set stepA : ℤ := if sec == 1 then num.aJ else 1
    set modMissA : Bool := stepA > 1 && num.atJ0.aQ % stepA == 0 && ((rem : ℤ) % stepA != num.atJ0.aC % stepA)
    set modHitA : Bool := stepA == 1 || (num.atJ0.aQ % stepA == 0 && (rem : ℤ) % stepA == num.atJ0.aC % stepA)
    by_cases hmiss : (hiA.leQ cLo || cHi.leQ num.atJ0 || modMissA) = true
    · -- Miss case (`0`): prove `siteTerm = 0`
      rw [if_pos hmiss]
      change _ = 0
      simp only [Bool.or_eq_true] at hmiss
      rcases hmiss with (hle1 | hle2) | hmodM
      · have h1 := Aff.leQ_sound hle1 hq
        dsimp only [hiA] at h1
        by_cases hs1 : sec = 1
        · subst hs1; simp only [BEq.rfl, ↓reduceIte] at h1 hhiEq ⊢
          rw [hhiEq] at h1; rw [ite_eq_right (fun h => by omega)]
        · have hne : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h1 hhiEq ⊢
          rw [hhiEq] at h1; rw [ite_eq_right (fun h => by omega)]
      · have h2 := Aff.leQ_sound hle2 hq
        by_cases hs1 : sec = 1
        · subst hs1; simp only [BEq.rfl, ↓reduceIte]; rw [ite_eq_right (fun h => by omega)]
        · have hne : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; rw [ite_eq_right (fun h => by omega)]
      · simp only [modMissA, stepA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hmodM
        obtain ⟨⟨hstGt1, haQ0⟩, hneMod⟩ := hmodM
        by_cases hs1 : sec = 1
        · subst hs1
          simp only [BEq.rfl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstGt1 haQ0 hneMod hsOk ⊢
          have hdvd := hsOk.2.1.2
          have hiff := hdiffMod num.aJ (by omega) hdvd haQ0
          rw [ite_eq_right (fun hc => False.elim (hneMod (hiff.mp hc.2.2)))]
        · rw [ite_eq_right (fun h => absurd h hs1)] at hstGt1; omega
    · rw [if_neg hmiss] at hclsNe2 ⊢
      by_cases hhit : (num.atJ0.leQ cLo && cHi.leQ hiA && modHitA) = true
      · -- Hit case (`1`): prove `siteTerm = w * amt`
        rw [if_pos hhit]
        simp only [BEq.rfl, ↓reduceIte]
        simp only [modHitA, stepA, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hhit
        obtain ⟨⟨hloLe, hhiGe⟩, hmodH⟩ := hhit
        have h1 := Aff.leQ_sound hloLe hq
        have h2 := Aff.leQ_sound hhiGe hq
        dsimp only [hiA] at h2
        by_cases hs1 : sec = 1
        · subst hs1
          simp only [BEq.rfl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2 hhiEq hmodH hsOk ⊢
          rw [hhiEq] at h2
          have hmod0 : ((J : ℤ) - num.atJ0.eval q 0) % num.aJ = 0 := by
            rcases hmodH with hst1 | ⟨haQ0, hremEq⟩
            · rw [hst1]; exact Int.emod_one _
            · exact (hdiffMod num.aJ hsOk.2.1.1 hsOk.2.1.2 haQ0).mpr hremEq
          rw [if_pos ⟨by omega, by omega, hmod0⟩]
        · have hne : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2 hhiEq ⊢
          rw [hhiEq] at h2
          rw [if_pos (by omega)]
      · rw [if_neg hhit] at hclsNe2; exact (hclsNe2 rfl).elim
  · -- Part 2: `rest` at `J = (ob.phases.eval q 0).toNat` → sum < `max 1 ob.need`
    rw [totalStaticContribSum hpart ho2 ho3, group_staticContrib_eq_sites_sum AS ob.objId q _ hLoopPos]
    have hphNonneg : 0 ≤ ob.phases.eval q 0 := by
      have hmono : ∀ (cs : List Aff) (a b : Aff), cs.head? = some a → cs.getLast? = some b →
          (adjPairs cs).all (fun p => Aff.leQ p.1 p.2) = true → a.eval q 0 ≤ b.eval q 0 := by
        intro cs
        induction cs with
        | nil => intro _ _ h; simp at h
        | cons x rest ih =>
          intro a b hh hl hm
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          cases rest with
          | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; omega
          | cons y ys =>
            simp only [adjPairs, List.all_cons, Bool.and_eq_true] at hm
            have hxy := Aff.leQ_sound hm.1 hq
            have hyb := ih y b rfl (by simpa using hl) hm.2
            omega
      have h0le := hmono ob.cuts (Aff.const 0) ob.phases hhead0 hlastPh hcutsMono
      simp only [Aff.eval, Aff.const, zero_mul, add_zero] at h0le; exact h0le
    have hphEq : ((ob.phases.eval q 0).toNat : ℤ) = ob.phases.eval q 0 := Int.toNat_of_nonneg hphNonneg
    rcases hrest with ⟨hrestRnRaw, hltRestB⟩
    have hltRest :
        ((AS.staticContribSitesFor ob.objId).map fun (w, sec, amt, num, tQ, tC) =>
          let lo := num.atJ0
          let hi : Aff :=
            if sec == 1 then ⟨lo.aQ + num.aJ * (tQ : ℤ), 0, lo.aC + num.aJ * (tC - 1) + 1⟩
            else lo.add (Aff.const 1)
          if Aff.leQ hi ob.phases || Aff.ltQ ob.phases lo then 0 else w * amt).sum <
          (if (ob.phases.aQ == 0) = true ∧ decide (0 ≤ ob.phases.aC) = true then
            ob.needAt ob.phases.aC.toNat
           else if ob.periodicNeeds.isEmpty = true then max 1 ob.need
           else ob.periodicNeeds.foldl (fun acc x => min acc (max 1 x)) (max 1 ob.need)) :=
      decide_eq_true_eq.mp hltRestB
    have hrestNeedLe :
        (if (ob.phases.aQ == 0) = true ∧ decide (0 ≤ ob.phases.aC) = true then
          ob.needAt ob.phases.aC.toNat
         else if ob.periodicNeeds.isEmpty = true then max 1 ob.need
         else ob.periodicNeeds.foldl (fun acc x => min acc (max 1 x)) (max 1 ob.need)) ≤
        ob.needAt (ob.phases.eval q 0).toNat := by
      by_cases hc : (ob.phases.aQ == 0) = true ∧ decide (0 ≤ ob.phases.aC) = true
      · rw [if_pos hc]
        simp only [beq_iff_eq, decide_eq_true_eq] at hc
        have hev : ob.phases.eval q 0 = ob.phases.aC := by simp [Aff.eval, hc.1, hphAJ0]
        rw [hev]
      · rw [if_neg hc]
        by_cases hper : ob.periodicNeeds.isEmpty = true
        · rw [if_pos hper]
          have hrestRn : ob.roundNeeds.all (fun p => Aff.ltQ (Aff.const (Int.ofNat p.1)) ob.phases) = true := by
            have hcond : ¬((!ob.periodicNeeds.isEmpty) = true ∨ ((ob.phases.aQ == 0) = true ∧ decide (0 ≤ ob.phases.aC) = true)) := by
              intro h; rcases h with h1 | h2
              · simp [hper] at h1
              · exact hc h2
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hrestRnRaw
            rw [if_neg hcond] at hrestRnRaw
            exact hrestRnRaw
          have hnone : ob.roundNeeds.lookup (ob.phases.eval q 0).toNat = none := by
            apply list_lookup_eq_none_of_ne
            intro p hp hpeq
            have hlt := Aff.ltQ_sound (List.all_eq_true.mp hrestRn p hp) hq
            have hc1 : (Aff.const (Int.ofNat p.1)).eval q 0 = (p.1 : ℤ) := by
              simp [Aff.eval, Aff.const]
            rw [hc1] at hlt; omega
          simp [AffObj.needAt, hper, hnone]
        · rw [if_neg hper]
          have hperF : ob.periodicNeeds.isEmpty = false := by cases h : ob.periodicNeeds.isEmpty <;> simp_all
          unfold AffObj.needAt
          simp only [hperF, Bool.false_eq_true, ↓reduceIte]
          exact foldl_min_max1_le_getElem? ob.periodicNeeds ((ob.phases.eval q 0).toNat % ob.periodicNeeds.length) ob.need
    have hltRest := Nat.lt_of_lt_of_le hltRest hrestNeedLe
    suffices hle :
        ((AS.staticContribSitesFor ob.objId).map fun (w, sec, amt, num, tQ, tC) =>
          let lo := num.atJ0.eval q 0
          if sec == 1 then
            let nT := (tQ * (q : ℤ) + tC).toNat
            if lo ≤ ((ob.phases.eval q 0).toNat : ℤ) ∧
               ((ob.phases.eval q 0).toNat : ℤ) < lo + num.aJ * (nT : ℤ) ∧
               (((ob.phases.eval q 0).toNat : ℤ) - lo) % num.aJ = 0 then w * amt else 0
          else
            if lo = ((ob.phases.eval q 0).toNat : ℤ) then w * amt else 0).sum ≤
        ((AS.staticContribSitesFor ob.objId).map fun (w, sec, amt, num, tQ, tC) =>
          let lo := num.atJ0
          let hi : Aff :=
            if sec == 1 then ⟨lo.aQ + num.aJ * (tQ : ℤ), 0, lo.aC + num.aJ * (tC - 1) + 1⟩
            else lo.add (Aff.const 1)
          if Aff.leQ hi ob.phases || Aff.ltQ ob.phases lo then 0 else w * amt).sum by
      omega
    have hlistLe : ∀ {α : Type} (xs : List α) (f g : α → Nat), (∀ x ∈ xs, f x ≤ g x) →
        (xs.map f).sum ≤ (xs.map g).sum := by
      intro α xs f g hle
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := hle x List.mem_cons_self
        have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
        omega
    apply hlistLe
    intro s hsMem
    rcases s with ⟨w, sec, amt, num, tQ, tC⟩
    dsimp only
    rw [hphEq]
    set hiR : Aff := if sec == 1 then ⟨num.atJ0.aQ + num.aJ * ↑tQ, 0, num.atJ0.aC + num.aJ * (tC - 1) + 1⟩
                     else num.atJ0.add (Aff.const 1)
    by_cases hmiss : (hiR.leQ ob.phases || ob.phases.ltQ num.atJ0) = true
    · rw [if_pos hmiss]
      simp only [Bool.or_eq_true] at hmiss
      rcases hmiss with h1 | h2
      · have hle1 := Aff.leQ_sound h1 hq
        dsimp only [hiR] at hle1
        by_cases hs1 : sec = 1
        · subst hs1
          have hT1 := hsiteTripPos w 1 amt num tQ tC hsMem rfl
          have hsOk := hsitesAll _ hsMem
          simp only [BEq.rfl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsOk hle1 ⊢
          have haJPos : 0 < num.aJ := hsOk.2.1.1
          have htoNat : ((tQ * (q : ℤ) + tC).toNat : ℤ) = (tQ : ℤ) * (q : ℤ) + tC := by omega
          have hhiEval : (⟨num.atJ0.aQ + num.aJ * ↑tQ, 0, num.atJ0.aC + num.aJ * (tC - 1) + 1⟩ : Aff).eval q 0 =
              num.atJ0.eval q 0 + num.aJ * (((tQ * (q : ℤ) + tC).toNat : ℤ) - 1) + 1 := by
            rw [htoNat]; simp [Aff.eval, Aff.atJ0]; ring
          rw [hhiEval] at hle1
          rw [if_neg]
          rintro ⟨_, hltN, hmod0⟩
          have hdiv := Int.mul_ediv_add_emod (ob.phases.eval q 0 - num.atJ0.eval q 0) num.aJ
          rw [hmod0, add_zero] at hdiv
          set k := (ob.phases.eval q 0 - num.atJ0.eval q 0) / num.aJ
          have h1k : num.aJ * (((tQ * (q : ℤ) + tC).toNat : ℤ) - 1) < num.aJ * k := by linarith
          have h2k : num.aJ * k < num.aJ * ((tQ * (q : ℤ) + tC).toNat : ℤ) := by linarith
          have h1k' : ((tQ * (q : ℤ) + tC).toNat : ℤ) - 1 < k := lt_of_mul_lt_mul_left h1k (le_of_lt haJPos)
          have h2k' : k < ((tQ * (q : ℤ) + tC).toNat : ℤ) := lt_of_mul_lt_mul_left h2k (le_of_lt haJPos)
          omega
        · have hne : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hle1 ⊢
          have : (num.atJ0.add (Aff.const 1)).eval q 0 = num.atJ0.eval q 0 + 1 := by
            rw [Aff.eval_add]; simp [Aff.eval, Aff.const]
          rw [this] at hle1
          rw [if_neg (by omega)]
      · have hlt2 := Aff.ltQ_sound h2 hq
        by_cases hs1 : sec = 1
        · subst hs1; simp only [BEq.rfl, ↓reduceIte]; rw [if_neg (by omega)]
        · have hne : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; rw [if_neg (by omega)]
    · rw [if_neg hmiss]
      by_cases hs1 : sec = 1
      · subst hs1; simp only [BEq.rfl, ↓reduceIte]; split_ifs <;> omega
      · have hne : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

/-- Helper: `Aff.checkDisjoint` soundness. -/
private theorem Aff.checkDisjoint_sound {rd1 rd2 : Aff} {tQ1 tQ2 : Nat} {tC1 tC2 : ℤ}
    (h : Aff.checkDisjoint rd1 tQ1 tC1 rd2 tQ2 tC2 = true) {q j1 j2 : Nat} (hq : 1 ≤ q)
    (hj1 : (j1 : ℤ) < (tQ1 : ℤ) * (q : ℤ) + tC1) (hj2 : (j2 : ℤ) < (tQ2 : ℤ) * (q : ℤ) + tC2) :
    rd1.eval q j1 ≠ rd2.eval q j2 := by
  intro heq
  have hlt' := Aff.checkPhaseRankLt_sound h hq hj1 hj2 heq
  simp [Aff.eval, Aff.const] at hlt'

private theorem checkWgSigsDisjoint_sound {sigs : List (Nat × Nat × ℤ × Aff)}
    (h : checkWgSigsDisjoint sigs = true)
    {s1 s2 : Nat × Nat × ℤ × Aff} {i1 i2 : Nat}
    (h1 : (s1, i1) ∈ sigs.zipIdx) (h2 : (s2, i2) ∈ sigs.zipIdx) (hne : i1 ≠ i2)
    {q j1 j2 : Nat} (hq : 1 ≤ q)
    (hj1 : (j1 : ℤ) < (s1.2.1 : ℤ) * (q : ℤ) + s1.2.2.1)
    (hj2 : (j2 : ℤ) < (s2.2.1 : ℤ) * (q : ℤ) + s2.2.2.1) :
    s1.2.2.2.eval q j1 ≠ s2.2.2.2.eval q j2 := by
  intro heq
  have hmemOfZip : ∀ {s : Nat × Nat × ℤ × Aff} {idx : Nat}, (s, idx) ∈ sigs.zipIdx → s ∈ sigs := by
    intro s idx hm
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hkz
    injection hkz with hs _
    rw [← hs]; exact List.getElem_mem hk
  unfold checkWgSigsDisjoint at h
  dsimp only at h
  have hpair : (if i1 == i2 then true
      else Aff.checkDisjoint s1.2.2.2 s1.2.1 s1.2.2.1 s2.2.2.2 s2.2.1 s2.2.2.1) = true := by
    set gNat : Nat := sigs.foldl (fun acc s =>
      Aff.fastGcd (Aff.fastGcd acc s.2.2.2.aQ.natAbs) s.2.2.2.aJ.natAbs) 0
    by_cases hg : gNat > 1
    · rw [if_pos hg] at h
      set S : ℤ := (gNat : ℤ)
      by_cases hdiv : sigs.all (fun s => s.2.2.2.aQ % S == 0 && s.2.2.2.aJ % S == 0) = true
      · rw [if_pos hdiv] at h
        simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hdiv
        have h1d := hdiv s1 (hmemOfZip h1)
        have h2d := hdiv s2 (hmemOfZip h2)
        have hm1 := Aff.eval_emod_eq_aC_emod h1d.1 h1d.2 q j1
        have hm2 := Aff.eval_emod_eq_aC_emod h2d.1 h2d.2 q j2
        have hremEq : s1.2.2.2.aC % S = s2.2.2.2.aC % S := by
          calc s1.2.2.2.aC % S = s1.2.2.2.eval q j1 % S := hm1.symm
            _ = s2.2.2.2.eval q j2 % S := by rw [heq]
            _ = s2.2.2.2.aC % S := hm2
        have hkeyEq : (s1.2.2.2.aC % S).toNat % 257 = (s2.2.2.2.aC % S).toNat % 257 := by rw [hremEq]
        have ⟨hwm, hmm⟩ := BinMap.ofListDedup_spec 9
          (fun p : (Nat × Nat × ℤ × Aff) × Nat => (p.1.2.2.2.aC % S).toNat % 257) sigs.zipIdx
        obtain ⟨xs, hx1, hx2, hall⟩ := BinMap.allLeaves1_sound 9 ((s1.2.2.2.aC % S).toNat % 257) _
          (s1, i1) (s2, i2) hwm h (hmm _ h1) (by rw [hkeyEq]; exact hmm _ h2)
        exact List.all_eq_true.mp (List.all_eq_true.mp hall _ hx1) _ hx2
      · rw [if_neg hdiv] at h
        exact List.all_eq_true.mp (List.all_eq_true.mp h _ h1) _ h2
    · rw [if_neg hg] at h
      exact List.all_eq_true.mp (List.all_eq_true.mp h _ h1) _ h2
  rw [if_neg (by simpa [beq_iff_eq] using hne)] at hpair
  exact Aff.checkDisjoint_sound hpair hq hj1 hj2 heq

set_option maxHeartbeats 800000 in
/-- Soundness of `AffSpec.checkExact` for all `q ≥ 1`. -/
theorem AffSpec.exact_of_check {AS : AffSpec} {q : Nat} (hq : 1 ≤ q)
    (hpart : AS.checkPartition = true) (hchk : AS.checkExact = true) :
    (AS.toSyncModel q).Exact (AS.toSyncPlan q) := by
  have ⟨hntidLe, hgrpsP, hcov⟩ := checkPartition_spec hpart
  have hstrip := evalAllThreadsOrig_strip AS q
  have hsz : (AS.evalAllThreadsOrig q).size = (AS.evalAllThreads q).size := by
    rw [← hstrip, Array.size_map]
  unfold AffSpec.checkExact AffSpec.checkExactBody at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hcs, ⟨hobjsExact, hstDeclared⟩, hwgExact⟩ := hchk
  have hobjsAll := List.all_eq_true.mp hobjsExact
  have hobjNo23 : ∀ ob ∈ AS.objects, ob.objId % 5 ≠ 2 ∧ ob.objId % 5 ≠ 3 := by
    intro ob hobMem
    have h := hobjsAll ob hobMem
    unfold AffSpec.checkObjExact at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2⟩
  have hnotStatic23 : ∀ o, (o % 5 = 2 ∨ o % 5 = 3) → AS.objects.find? (·.objId == o) = none := by
    intro o h23
    cases hf : AS.objects.find? (·.objId == o) with
    | none => rfl
    | some ob =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : ob.objId = o := beq_iff_eq.mp (by simpa using List.find?_some hf)
      have ⟨h2, h3⟩ := hobjNo23 ob hmem
      rcases h23 with h | h <;> omega
  -- Helper: get `g ∈ AS.groups` from `zipIdx.find?`
  have hgrpOfFind : ∀ {t gi : Nat} {g : AffGroup},
      AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some (g, gi) →
      AS.groups[gi]? = some g ∧ g ∈ AS.groups := by
    intro t gi g hfind
    have hm := List.mem_of_find?_eq_some hfind
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
    simp only [Nat.zero_add, Prod.mk.injEq] at hkz
    rcases hkz with ⟨hgk, hkEq⟩
    exact ⟨by rw [← hkEq, List.getElem?_eq_getElem hk, hgk], by rw [← hgk]; exact List.getElem_mem hk⟩
  -- Helper: static site check properties
  have hstaticSiteBounds : ∀ {o amt : Nat} {num : Aff} {tQ : Nat} {tC : ℤ} {j : Nat},
      (∃ w sec, (w, sec, amt, num, tQ, tC) ∈ AS.staticContribSitesFor o) →
      (∃ ob, AS.objects.find? (·.objId == o) = some ob) →
      (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC →
      0 < amt ∧ 0 ≤ num.eval q j ∧ num.eval q j ≤ ((AS.toSyncPlan q).phases o : ℤ) := by
    intro o amt num tQ tC j ⟨w, sec, hsm⟩ ⟨ob, hfo⟩ hjZ
    have hobMem := List.mem_of_find?_eq_some hfo
    have hoEq : ob.objId = o := beq_iff_eq.mp (by simpa using List.find?_some hfo)
    have hobChk := hobjsAll ob hobMem
    unfold AffSpec.checkObjExact at hobChk
    simp only [Bool.and_eq_true] at hobChk
    have hphAJ0 : ob.phases.aJ = 0 := beq_iff_eq.mp hobChk.1.1.1.1.1.1.1.1.1.1.2
    have hsOk := List.all_eq_true.mp hobChk.1.1.2 _ (hoEq.symm ▸ hsm)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsOk
    have hamt : 0 < amt := hsOk.1.1.1
    have hnn := Aff.nonnegOn_sound hsOk.1.1.2 hq hjZ
    have hle := Aff.leOn_sound hsOk.1.2 hq hjZ
    have hphEq : ob.phases.eval q j = ob.phases.eval q 0 := by simp [Aff.eval, hphAJ0]
    rw [hphEq] at hle
    refine ⟨hamt, hnn, ?_⟩
    unfold AffSpec.toSyncPlan; dsimp only; rw [hfo]; dsimp only; omega
  constructor
  · -- 1. `need_pos`
    intro o J
    unfold AffSpec.toSyncModel; dsimp only
    cases hfo : AS.objects.find? (·.objId == o) with
    | some ob => dsimp only; unfold AffObj.needAt; split_ifs <;> omega
    | none => dsimp only; split_ifs <;> omega
  · -- 2. `contrib`: every contrib event has `0 < amount`, `0 ≤ num ≤ phases o`
    intro o e hc
    obtain ⟨amt, hact⟩ := SyncModel.contribObj?_eq.mp hc
    have hlt : e.2 < ((AS.toSyncModel q).prog e.1).length := by
      unfold SyncModel.actAt SyncModel.act at hact
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hact; cases hact
    have hltO : e.1.1 < (AS.evalAllThreadsOrig q).size := by omega
    have hxsEq : (AS.evalAllThreads q)[e.1.1]'e.1.2 =
        ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).map (·.2) := by
      have := congrArg (fun arr => arr[e.1.1]?) hstrip
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem e.1.2, Array.getElem?_eq_getElem hltO,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hlt2 : e.2 < ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).length := by
      unfold AffSpec.toSyncModel at hlt; dsimp only at hlt
      rw [hxsEq, List.length_map, List.length_map] at hlt; exact hlt
    have hxs : (AS.evalAllThreadsOrig q)[e.1.1]? = some ((AS.evalAllThreadsOrig q)[e.1.1]'hltO) :=
      Array.getElem?_eq_getElem hltO
    rcases hval : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]'hlt2 with ⟨orig, act, num⟩
    have hget : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]? = some (orig, act, num) := by
      rw [List.getElem?_eq_getElem hlt2, hval]
    have hactEq : act = .contrib o amt := by
      unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
      rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
      simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact
      exact hact
    have hamtEq : (AS.toSyncModel q).amount e = amt := by simp [SyncModel.amount, hact]
    have hnumEq : (AS.toSyncPlan q).num e = num := by
      unfold AffSpec.toSyncPlan; dsimp only; rw [hxsEq, List.getElem?_map, hget]; rfl
    rw [hamtEq, hnumEq]
    have hhasTo : DlfSummary.hasContribTo (AS.evalAllThreads q) o = true := by
      have hmemAct : (SyncAct.contrib o amt, num) ∈ (AS.evalAllThreads q)[e.1.1]'e.1.2 := by
        rw [hxsEq]
        exact List.mem_map.mpr ⟨(orig, act, num), List.mem_of_getElem? hget, by simp [hactEq]⟩
      unfold DlfSummary.hasContribTo
      exact Array.any_iff_exists.mpr ⟨e.1.1, e.1.2, Nat.zero_le _, e.1.2,
        List.any_eq_true.mpr ⟨(SyncAct.contrib o amt, num), hmemAct, by simp⟩⟩
    have hdeclObj : ∀ num' r' tQ tC, (o, num', r', tQ, tC) ∈ AS.staticContribSites →
        ∃ ob, AS.objects.find? (·.objId == o) = some ob := by
      intro num' r' tQ tC hm
      have hany := List.all_eq_true.mp hstDeclared _ hm
      obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp hany
      cases hf : AS.objects.find? (·.objId == o) with
      | some ob' => exact ⟨ob', rfl⟩
      | none =>
        have hfalse := List.find?_eq_none.mp hf ob hobMem
        exact absurd hobEq hfalse
    rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨ht, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, t0, ht0, gi, g, hfind, hcpMem⟩
    · have ⟨_, hgMem⟩ := hgrpOfFind hfind
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      rw [hxsDef] at hget
      rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
        ⟨_, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, hj, _, _, op, hop, _, hEv⟩ | ⟨_, _, _, op, hop, _, hEv⟩
      · cases op with
        | contrib o' amt' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEv
          have hmemF : (g.threads.length, 0, amt, num', 0, 1) ∈ AS.staticContribSitesFor o := by
            unfold AffSpec.staticContribSitesFor
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
              (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom]⟩))⟩
          have hmemS : (o, num', r', 0, 1) ∈ AS.staticContribSites := by
            unfold AffSpec.staticContribSites
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
              (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
          exact hstaticSiteBounds ⟨_, _, hmemF⟩ (hdeclObj _ _ _ _ hmemS) (by simp)
        | tmaCopy o' sb ss byts num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨hoEq, rfl⟩, rfl⟩ := hEv
          have hmod2 : o % 5 = 2 := by rw [hoEq]; unfold copyObjId; omega
          unfold AffSpec.toSyncPlan; dsimp only; rw [hnotStatic23 _ (Or.inl hmod2), hhasTo]
          simp [hmod2]
        | wgIssue w rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨hoEq, rfl⟩, rfl⟩ := hEv
          have hmod3 : o % 5 = 3 := by rw [hoEq]; unfold wgObjId; omega
          unfold AffSpec.toSyncPlan; dsimp only; rw [hnotStatic23 _ (Or.inr hmod3), hhasTo]
          simp [hmod3]
        | _ => simp [AffOp.evalAct, hactEq] at hEv
      · have hTpos := Aff.leQ_sound (hbody lp hlp).2 hq
        simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
        have hjZ : (j : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + lp.tC := by omega
        cases op with
        | contrib o' amt' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEv
          have hmemF : (g.threads.length, 1, amt, num', lp.tQ, lp.tC) ∈ AS.staticContribSitesFor o := by
            unfold AffSpec.staticContribSitesFor
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
              (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
          have hmemS : (o, num', r', lp.tQ, lp.tC) ∈ AS.staticContribSites := by
            unfold AffSpec.staticContribSites
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
              (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
          exact hstaticSiteBounds ⟨_, _, hmemF⟩ (hdeclObj _ _ _ _ hmemS) hjZ
        | tmaCopy o' sb ss byts num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨hoEq, rfl⟩, rfl⟩ := hEv
          have hmod2 : o % 5 = 2 := by rw [hoEq]; unfold copyObjId; omega
          unfold AffSpec.toSyncPlan; dsimp only; rw [hnotStatic23 _ (Or.inl hmod2), hhasTo]
          simp [hmod2]
        | wgIssue w rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨hoEq, rfl⟩, rfl⟩ := hEv
          have hmod3 : o % 5 = 3 := by rw [hoEq]; unfold wgObjId; omega
          unfold AffSpec.toSyncPlan; dsimp only; rw [hnotStatic23 _ (Or.inr hmod3), hhasTo]
          simp [hmod3]
        | _ => simp [AffOp.evalAct, hactEq] at hEv
      · cases op with
        | contrib o' amt' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEv
          have hmemF : (g.threads.length, 2, amt, num', 0, 1) ∈ AS.staticContribSitesFor o := by
            unfold AffSpec.staticContribSitesFor
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
              (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom]⟩)⟩
          have hmemS : (o, num', r', 0, 1) ∈ AS.staticContribSites := by
            unfold AffSpec.staticContribSites
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
              (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
          exact hstaticSiteBounds ⟨_, _, hmemF⟩ (hdeclObj _ _ _ _ hmemS) (by simp)
        | tmaCopy o' sb ss byts num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨hoEq, rfl⟩, rfl⟩ := hEv
          have hmod2 : o % 5 = 2 := by rw [hoEq]; unfold copyObjId; omega
          unfold AffSpec.toSyncPlan; dsimp only; rw [hnotStatic23 _ (Or.inl hmod2), hhasTo]
          simp [hmod2]
        | wgIssue w rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨hoEq, rfl⟩, rfl⟩ := hEv
          have hmod3 : o % 5 = 3 := by rw [hoEq]; unfold wgObjId; omega
          unfold AffSpec.toSyncPlan; dsimp only; rw [hnotStatic23 _ (Or.inr hmod3), hhasTo]
          simp [hmod3]
        | _ => simp [AffOp.evalAct, hactEq] at hEv
    · rw [hxsNil] at hget; cases hget
    · have ⟨_, hgMem⟩ := hgrpOfFind hfind
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
      rw [hcpEq] at hget
      cases hi0 : e.2 with
      | zero => rw [hi0] at hget; simp [hactEq] at hget
      | succ i' =>
        rw [hi0] at hget
        cases i' with
        | succ _ => simp at hget
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
            hactEq, SyncAct.contrib.injEq] at hget
          obtain ⟨_, ⟨ho'Eq, rfl⟩, rfl⟩ := hget
          subst o'
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · obtain ⟨rfl, hop⟩ := h0 rfl
            have hmemF : (g.threads.length, 0, byts, num', 0, 1) ∈ AS.staticContribSitesFor o := by
              unfold AffSpec.staticContribSitesFor
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom]⟩))⟩
            have hmemS : (o, num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
              unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
            exact hstaticSiteBounds ⟨_, _, hmemF⟩ (hdeclObj _ _ _ _ hmemS) (by simp)
          · obtain ⟨lp, hlp, hj, hop⟩ := h1 rfl
            have hTpos := Aff.leQ_sound (hbody lp hlp).2 hq
            simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
            have hjZ : (j : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + lp.tC := by omega
            have hmemF : (g.threads.length, 1, byts, num', lp.tQ, lp.tC) ∈ AS.staticContribSitesFor o := by
              unfold AffSpec.staticContribSitesFor
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
            have hmemS : (o, num', r'.add (Aff.const 2), lp.tQ, lp.tC) ∈ AS.staticContribSites := by
              unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
            exact hstaticSiteBounds ⟨_, _, hmemF⟩ (hdeclObj _ _ _ _ hmemS) hjZ
          · obtain ⟨rfl, hop⟩ := h2 rfl
            have hmemF : (g.threads.length, 2, byts, num', 0, 1) ∈ AS.staticContribSitesFor o := by
              unfold AffSpec.staticContribSitesFor
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom]⟩)⟩
            have hmemS : (o, num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
              unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
            exact hstaticSiteBounds ⟨_, _, hmemF⟩ (hdeclObj _ _ _ _ hmemS) (by simp)
  · -- 3. `sum`: `∀ o J, J < phases o → ∑ amount = need o J`
    intro o J hJlt
    rw [sum_events_eq_list_sum]
    cases hfo : AS.objects.find? (·.objId == o) with
    | some ob =>
      have hobMem := List.mem_of_find?_eq_some hfo
      have hoEq : ob.objId = o := beq_iff_eq.mp (by simpa using List.find?_some hfo)
      have hJlt' : J < (ob.phases.eval q 0).toNat := by
        unfold AffSpec.toSyncPlan at hJlt; dsimp only at hJlt; rw [hfo] at hJlt; exact hJlt
      have hsum := (checkObjExact_sound hq hpart (hobjsAll ob hobMem)).1 J hJlt'
      unfold AffSpec.toSyncModel; dsimp only; rw [hfo, ← hoEq]; exact hsum
    | none =>
      unfold AffSpec.toSyncPlan at hJlt; dsimp only at hJlt; rw [hfo] at hJlt; dsimp only at hJlt
      cases hhas : DlfSummary.hasContribTo (AS.evalAllThreads q) o with
      | false => rw [hhas] at hJlt; simp at hJlt
      | true =>
        rw [hhas] at hJlt
        have h23 : o % 5 = 2 ∨ o % 5 = 3 := by
          cases h2 : (o % 5 == 2) <;> cases h3 : (o % 5 == 3)
          · rw [h2, h3] at hJlt; simp at hJlt
          · exact Or.inr (beq_iff_eq.mp h3)
          · exact Or.inl (beq_iff_eq.mp h2)
          · exact Or.inl (beq_iff_eq.mp h2)
        have hJ0 : J = 0 := by
          rcases h23 with h2 | h3
          · simp [h2] at hJlt; omega
          · simp [h3] at hJlt; omega
        subst hJ0
        -- Extract one witness contrib event for `o` from `hhas`
        obtain ⟨tIdx, htIdx, _, _, hhasList⟩ := Array.any_iff_exists.mp hhas
        obtain ⟨⟨a0, n0⟩, hm0, ha0⟩ := List.any_eq_true.mp hhasList
        have hltO : tIdx < (AS.evalAllThreadsOrig q).size := by omega
        have hxsEq : (AS.evalAllThreads q)[tIdx]'htIdx =
            ((AS.evalAllThreadsOrig q)[tIdx]'hltO).map (·.2) := by
          have := congrArg (fun arr => arr[tIdx]?) hstrip
          simp only [Array.getElem?_map, Array.getElem?_eq_getElem htIdx, Array.getElem?_eq_getElem hltO,
            Option.map_some, Option.some.injEq] at this
          exact this.symm
        rw [hxsEq] at hm0
        obtain ⟨⟨orig0, act0, num0⟩, hmOrig0, hpair0⟩ := List.mem_map.mp hm0
        injection hpair0 with hact0 hnum0
        subst hact0; subst hnum0
        have ha0Eq : ∃ amt0, act0 = .contrib o amt0 := by
          cases act0 with
          | contrib o' amt0 => exact ⟨amt0, by simp at ha0; rw [ha0]⟩
          | _ => simp at ha0
        obtain ⟨amt0, rfl⟩ := ha0Eq
        obtain ⟨idx0, hidx0, hget0'⟩ := List.getElem_of_mem hmOrig0
        have hget0 : ((AS.evalAllThreadsOrig q)[tIdx]'hltO)[idx0]? = some (orig0, .contrib o amt0, num0) := by
          rw [List.getElem?_eq_getElem hidx0, hget0']
        have hxs0 : (AS.evalAllThreadsOrig q)[tIdx]? = some ((AS.evalAllThreadsOrig q)[tIdx]'hltO) :=
          Array.getElem?_eq_getElem hltO
        rcases h23 with hmod2 | hmod3
        · -- Subcase 3a: `o % 5 = 2` (`copyObjId`): unique `(gi, sec, oi, t, j)` contributes `1`!
          unfold AffSpec.toSyncModel; dsimp only; rw [hfo, hhas]
          simp only [hmod2, ↓reduceIte, show (2 == 3) = false from rfl, Bool.false_eq_true]
          -- Prove by returning to `Finset.sum` over events: every event contributing to `o` has `amount = 1`
          -- and must equal the unique `(tIdx, idx0)`!
          rw [← sum_events_eq_list_sum]
          have hevUniq : ∀ e1 e2 : SyncEv (AS.evalAllThreads q).size,
              (AS.toSyncModel q).contribObj? e1 = some o →
              (AS.toSyncModel q).contribObj? e2 = some o → e1 = e2 := by
            -- Extract `(gi, sec, j, oi, t0, sb, ss)` for any contrib event to `o` (`o % 5 = 2`)
            have hcopyOf : ∀ e : SyncEv (AS.evalAllThreads q).size,
                (AS.toSyncModel q).contribObj? e = some o →
                ∃ gi sec j oi o' sb ss byts num' r' g,
                  e.1.1 < AS.ntid ∧ sec < 3 ∧ (sec ≠ 1 → j = 0) ∧
                  AS.groups.zipIdx.find? (fun x => x.1.threads.contains e.1.1) = some (g, gi) ∧
                  AS.opAt? gi sec oi = some (.tmaCopy o' sb ss byts num' r') ∧
                  o = copyObjId (2 * (sb + e.1.1 + ss * j)) ∧
                  e.2 = (if sec = 0 then oi
                         else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oi
                         else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi) := by
              intro e hce
              obtain ⟨am, hactE⟩ := SyncModel.contribObj?_eq.mp hce
              have hltE : e.2 < ((AS.toSyncModel q).prog e.1).length := by
                unfold SyncModel.actAt SyncModel.act at hactE
                by_contra hge; rw [List.getElem?_eq_none (by omega)] at hactE; cases hactE
              have hltOE : e.1.1 < (AS.evalAllThreadsOrig q).size := by omega
              have hxsEqE : (AS.evalAllThreads q)[e.1.1]'e.1.2 =
                  ((AS.evalAllThreadsOrig q)[e.1.1]'hltOE).map (·.2) := by
                have := congrArg (fun arr => arr[e.1.1]?) hstrip
                simp only [Array.getElem?_map, Array.getElem?_eq_getElem e.1.2, Array.getElem?_eq_getElem hltOE,
                  Option.map_some, Option.some.injEq] at this
                exact this.symm
              have hlt2E : e.2 < ((AS.evalAllThreadsOrig q)[e.1.1]'hltOE).length := by
                unfold AffSpec.toSyncModel at hltE; dsimp only at hltE
                rw [hxsEqE, List.length_map, List.length_map] at hltE; exact hltE
              have hxsE : (AS.evalAllThreadsOrig q)[e.1.1]? = some ((AS.evalAllThreadsOrig q)[e.1.1]'hltOE) :=
                Array.getElem?_eq_getElem hltOE
              rcases hvalE : ((AS.evalAllThreadsOrig q)[e.1.1]'hltOE)[e.2]'hlt2E with ⟨origE, actE, numE⟩
              have hgetE : ((AS.evalAllThreadsOrig q)[e.1.1]'hltOE)[e.2]? = some (origE, actE, numE) := by
                rw [List.getElem?_eq_getElem hlt2E, hvalE]
              have hactEqE : actE = .contrib o am := by
                unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hactE; dsimp only at hactE
                rw [hxsEqE, List.map_map, List.getElem?_map, hgetE] at hactE
                simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hactE; exact hactE
              rcases evalAllThreadsOrig_getElem?_cases hxsE with ⟨htE, gi, g, hfindE, hxsDefE⟩ | ⟨_, _, hxsNilE⟩ | ⟨_, t0', _, gi, g, hfindE, hcpMemE⟩
              · have ⟨hgiGet, hgMem⟩ := hgrpOfFind hfindE
                have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
                rw [hxsDefE] at hgetE
                rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hgetE with
                  ⟨_, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, hj, _, hidxE, op, hop, _, hEv⟩ | ⟨oi, hidxE, _, op, hop, _, hEv⟩
                · cases op with
                  | tmaCopy o' sb ss byts num' r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    exact ⟨gi, 0, 0, e.2, o', sb, ss, byts, num', r', g, htE, by omega, fun _ => rfl, hfindE,
                      by simp [AffSpec.opAt?, hgiGet, hop], hEv.1.1, by simp⟩
                  | contrib o' _ num' r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                    have hmemS : (o, num', r', 0, 1) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                        (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                  | wgIssue w rd r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    have := hEv.1.1; unfold wgObjId at this; omega
                  | _ => simp [AffOp.evalAct, hactEqE] at hEv
                · cases op with
                  | tmaCopy o' sb ss byts num' r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    exact ⟨gi, 1, j, oi, o', sb, ss, byts, num', r', g, htE, by omega, fun h => (h rfl).elim, hfindE,
                      by simp [AffSpec.opAt?, hgiGet, hlp, hop], hEv.1.1, by simp [hlp, hidxE]⟩
                  | contrib o' _ num' r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                    have hmemS : (o, num', r', lp.tQ, lp.tC) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                        (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                  | wgIssue w rd r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    have := hEv.1.1; unfold wgObjId at this; omega
                  | _ => simp [AffOp.evalAct, hactEqE] at hEv
                · cases op with
                  | tmaCopy o' sb ss byts num' r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    exact ⟨gi, 2, 0, oi, o', sb, ss, byts, num', r', g, htE, by omega, fun _ => rfl, hfindE,
                      by simp [AffSpec.opAt?, hgiGet, hop], hEv.1.1, by simp [hidxE]⟩
                  | contrib o' _ num' r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                    have hmemS : (o, num', r', 0, 1) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                        (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                  | wgIssue w rd r' =>
                    simp only [AffOp.evalAct, Prod.mk.injEq, hactEqE, SyncAct.contrib.injEq] at hEv
                    have := hEv.1.1; unfold wgObjId at this; omega
                  | _ => simp [AffOp.evalAct, hactEqE] at hEv
              · rw [hxsNilE] at hgetE; cases hgetE
              · exfalso
                have ⟨_, hgMem⟩ := hgrpOfFind hfindE
                obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMemE
                rw [hcpEq] at hgetE
                cases hiE : e.2 with
                | zero => rw [hiE] at hgetE; simp [hactEqE] at hgetE
                | succ i' =>
                  rw [hiE] at hgetE
                  cases i' with
                  | succ _ => simp at hgetE
                  | zero =>
                    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
                      hactEqE, SyncAct.contrib.injEq] at hgetE
                    obtain ⟨_, ⟨ho'Eq, _⟩, _⟩ := hgetE
                    subst o'
                    have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
                    rcases hsec3 with rfl | rfl | rfl
                    · obtain ⟨rfl, hop⟩ := h0 rfl
                      have hmemS : (o, num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
                        unfold AffSpec.staticContribSites
                        exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                          (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
                      obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                      exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                    · obtain ⟨lp, hlp, _, hop⟩ := h1 rfl
                      have hmemS : (o, num', r'.add (Aff.const 2), lp.tQ, lp.tC) ∈ AS.staticContribSites := by
                        unfold AffSpec.staticContribSites
                        exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                          (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
                      obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                      exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                    · obtain ⟨rfl, hop⟩ := h2 rfl
                      have hmemS : (o, num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
                        unfold AffSpec.staticContribSites
                        exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                          (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
                      obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                      exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
            intro e1 e2 hc1 hc2
            obtain ⟨gi1, sec1, j1, oi1, o1, sb1, ss1, by1, n1, r1, g1, ht1, hs1, hj01, hfind1, hop1, ho1, he2_1⟩ := hcopyOf e1 hc1
            obtain ⟨gi2, sec2, j2, oi2, o2, sb2, ss2, by2, n2, r2, g2, ht2, hs2, hj02, hfind2, hop2, ho2, he2_2⟩ := hcopyOf e2 hc2
            have ⟨rfl, rfl, rfl, htEq, hjEq⟩ :=
              checkCopySlots_inj_all hcs hop1 hs1 hj01 (by omega) hop2 hs2 hj02 (by omega) (ho1.symm.trans ho2)
            subst hjEq
            have he1Eq : e1.1 = e2.1 := Fin.ext htEq
            have hgEq : g1 = g2 := by
              rw [htEq] at hfind1; exact (Prod.mk.inj (Option.some.inj (hfind1.symm.trans hfind2))).1
            subst hgEq
            exact Prod.ext he1Eq (he2_1.trans he2_2.symm)
          -- Construct witness event `e0 = (⟨tIdx, htIdx⟩, idx0)` and show `amt0 = 1, num0 = 0`!
          let e0 : SyncEv (AS.evalAllThreads q).size := (⟨tIdx, htIdx⟩, idx0)
          have hact0E : (AS.toSyncModel q).actAt e0 = some (.contrib o amt0) := by
            unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel; dsimp only [e0]
            rw [hxsEq, List.map_map, List.getElem?_map, hget0]; rfl
          have hc0E : (AS.toSyncModel q).contribObj? e0 = some o := by
            simp [SyncModel.contribObj?, hact0E]
          have hnum0E : (AS.toSyncPlan q).num e0 = num0 := by
            unfold AffSpec.toSyncPlan; dsimp only [e0]; rw [hxsEq, List.getElem?_map, hget0]; rfl
          have hmemEv0 : e0 ∈ (AS.toSyncModel q).events := by
            unfold SyncModel.events
            apply Finset.mem_biUnion.mpr
            refine ⟨⟨tIdx, htIdx⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨idx0, ?_, rfl⟩⟩
            apply Finset.mem_range.mpr
            unfold AffSpec.toSyncModel; dsimp only; rw [hxsEq, List.length_map, List.length_map]; exact hidx0
          -- Prove `amt0 = 1` and `num0 = 0` (since `o % 5 = 2` only comes from `tmaCopy` CTA op)
          have hamt0Num0 : amt0 = 1 ∧ num0 = 0 := by
            rcases evalAllThreadsOrig_getElem?_cases hxs0 with ⟨_, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, _, _, gi, g, hfind, hcpMem⟩
            · have ⟨_, hgMem⟩ := hgrpOfFind hfind
              have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
              rw [hxsDef] at hget0
              rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget0 with
                ⟨_, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, _, _, _, op, hop, _, hEv⟩ | ⟨_, _, _, op, hop, _, hEv⟩
              · cases op with
                | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct] at hEv; exact ⟨hEv.1.2, hEv.2⟩
                | contrib o' _ num' r' =>
                  simp [AffOp.evalAct] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                  have hmemS : (o, num', r', 0, 1) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                | wgIssue _ _ _ => simp [AffOp.evalAct] at hEv; have := hEv.1.1; unfold wgObjId at this; omega
                | _ => simp [AffOp.evalAct] at hEv
              · cases op with
                | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct] at hEv; exact ⟨hEv.1.2, hEv.2⟩
                | contrib o' _ num' r' =>
                  simp [AffOp.evalAct] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                  have hmemS : (o, num', r', lp.tQ, lp.tC) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                      (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                | wgIssue _ _ _ => simp [AffOp.evalAct] at hEv; have := hEv.1.1; unfold wgObjId at this; omega
                | _ => simp [AffOp.evalAct] at hEv
              · cases op with
                | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct] at hEv; exact ⟨hEv.1.2, hEv.2⟩
                | contrib o' _ num' r' =>
                  simp [AffOp.evalAct] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                  have hmemS : (o, num', r', 0, 1) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                | wgIssue _ _ _ => simp [AffOp.evalAct] at hEv; have := hEv.1.1; unfold wgObjId at this; omega
                | _ => simp [AffOp.evalAct] at hEv
            · rw [hxsNil] at hget0; cases hget0
            · exfalso
              have ⟨_, hgMem⟩ := hgrpOfFind hfind
              obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
              rw [hcpEq] at hget0
              cases hi0 : idx0 with
              | zero => rw [hi0] at hget0; simp at hget0
              | succ i' =>
                rw [hi0] at hget0
                cases i' with
                | succ _ => simp at hget0
                | zero =>
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
                    SyncAct.contrib.injEq] at hget0
                  obtain ⟨_, ⟨ho'Eq, _⟩, _⟩ := hget0
                  subst o'
                  have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
                  rcases hsec3 with rfl | rfl | rfl
                  · obtain ⟨rfl, hop⟩ := h0 rfl
                    have hmemS : (o, num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                        (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                  · obtain ⟨lp, hlp, _, hop⟩ := h1 rfl
                    have hmemS : (o, num', r'.add (Aff.const 2), lp.tQ, lp.tC) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                        (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
                  · obtain ⟨rfl, hop⟩ := h2 rfl
                    have hmemS : (o, num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                        (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod2) (hobjNo23 ob hobMem).1
          have hfiltEq : (AS.toSyncModel q).events.filter
              (fun e => (AS.toSyncModel q).contribObj? e = some o ∧ (AS.toSyncPlan q).num e = 0) = {e0} := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro ⟨_, hce, _⟩; exact hevUniq e e0 hce hc0E
            · rintro rfl; exact ⟨hmemEv0, hc0E, by rw [hnum0E, hamt0Num0.2]⟩
          simp only [Nat.cast_zero]
          rw [hfiltEq, Finset.sum_singleton]
          simp [SyncModel.amount, hact0E, hamt0Num0.1]
        · -- Subcase 3b: `o % 5 = 3` (`wgObjId w r`): every group in `gsW` contributes `1`, others `0`, total = `128`!
          unfold AffSpec.toSyncModel; dsimp only; rw [hfo, hhas]
          simp only [hmod3, ↓reduceIte, BEq.rfl]
          -- Extract `w` and `r` from witness `e0`
          have hwgWit : ∃ w r, o = wgObjId w r ∧ (∃ rd r' tQ tC, (w, rd, r', tQ, tC) ∈ AS.wgIssueSites) ∧
              ∃ g0 ∈ AS.groups, ∃ sig ∈ g0.wgIssueSigs w,
                (if sig.1 == 1 then
                   ∃ j < (sig.2.1 * (q : ℤ) + sig.2.2.1).toNat, (sig.2.2.2.eval q j).toNat = r
                 else (sig.2.2.2.eval q 0).toNat = r) := by
            rcases evalAllThreadsOrig_getElem?_cases hxs0 with ⟨_, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, _, _, gi, g, hfind, hcpMem⟩
            · have ⟨_, hgMem⟩ := hgrpOfFind hfind
              have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
              rw [hxsDef] at hget0
              rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget0 with
                ⟨_, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, hj, _, _, op, hop, _, hEv⟩ | ⟨_, _, _, op, hop, _, hEv⟩
              · cases op with
                | wgIssue w rd r' =>
                  simp [AffOp.evalAct] at hEv
                  refine ⟨w, (rd.eval q 0).toNat, hEv.1.1, ⟨rd, r', 0, 1, ?_⟩, g, hgMem, (0, 0, 1, rd), ?_, by simp⟩
                  · unfold AffSpec.wgIssueSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
                  · unfold AffGroup.wgIssueSigs
                    exact List.mem_append_left _ (List.mem_append_left _
                      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom]⟩))
                | contrib o' _ num' r' =>
                  simp [AffOp.evalAct] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                  have hmemS : (o, num', r', 0, 1) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  exact absurd (beq_iff_eq.mp hobEq ▸ hmod3) (hobjNo23 ob hobMem).2
                | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct] at hEv; have := hEv.1.1; unfold copyObjId at this; omega
                | _ => simp [AffOp.evalAct] at hEv
              · cases op with
                | wgIssue w rd r' =>
                  simp [AffOp.evalAct] at hEv
                  refine ⟨w, (rd.eval q j).toNat, hEv.1.1, ⟨rd, r', lp.tQ, lp.tC, ?_⟩, g, hgMem, (1, lp.tQ, lp.tC, rd), ?_, ?_⟩
                  · unfold AffSpec.wgIssueSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                      (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
                  · unfold AffGroup.wgIssueSigs
                    exact List.mem_append_left _ (List.mem_append_right _
                      (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))
                  · simp only [BEq.rfl, ↓reduceIte]; exact ⟨j, hj, rfl⟩
                | contrib o' _ num' r' =>
                  simp [AffOp.evalAct] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                  have hmemS : (o, num', r', lp.tQ, lp.tC) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                      (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  exact absurd (beq_iff_eq.mp hobEq ▸ hmod3) (hobjNo23 ob hobMem).2
                | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct] at hEv; have := hEv.1.1; unfold copyObjId at this; omega
                | _ => simp [AffOp.evalAct] at hEv
              · cases op with
                | wgIssue w rd r' =>
                  simp [AffOp.evalAct] at hEv
                  refine ⟨w, (rd.eval q 0).toNat, hEv.1.1, ⟨rd, r', 0, 1, ?_⟩, g, hgMem, (2, 0, 1, rd), ?_, by simp⟩
                  · unfold AffSpec.wgIssueSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
                  · unfold AffGroup.wgIssueSigs
                    exact List.mem_append_right _
                      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom]⟩)
                | contrib o' _ num' r' =>
                  simp [AffOp.evalAct] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
                  have hmemS : (o, num', r', 0, 1) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  exact absurd (beq_iff_eq.mp hobEq ▸ hmod3) (hobjNo23 ob hobMem).2
                | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct] at hEv; have := hEv.1.1; unfold copyObjId at this; omega
                | _ => simp [AffOp.evalAct] at hEv
            · rw [hxsNil] at hget0; cases hget0
            · exfalso
              have ⟨_, hgMem⟩ := hgrpOfFind hfind
              obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
              rw [hcpEq] at hget0
              cases hi0 : idx0 with
              | zero => rw [hi0] at hget0; simp at hget0
              | succ i' =>
                rw [hi0] at hget0
                cases i' with
                | succ _ => simp at hget0
                | zero =>
                  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
                    SyncAct.contrib.injEq] at hget0
                  obtain ⟨_, ⟨ho'Eq, _⟩, _⟩ := hget0
                  subst o'
                  have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
                  rcases hsec3 with rfl | rfl | rfl
                  · obtain ⟨rfl, hop⟩ := h0 rfl
                    have hmemS : (o, num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                        (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod3) (hobjNo23 ob hobMem).2
                  · obtain ⟨lp, hlp, _, hop⟩ := h1 rfl
                    have hmemS : (o, num', r'.add (Aff.const 2), lp.tQ, lp.tC) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                        (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod3) (hobjNo23 ob hobMem).2
                  · obtain ⟨rfl, hop⟩ := h2 rfl
                    have hmemS : (o, num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
                      unfold AffSpec.staticContribSites
                      exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                        (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩
                    obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                    exact absurd (beq_iff_eq.mp hobEq ▸ hmod3) (hobjNo23 ob hobMem).2
          obtain ⟨w, r, rfl, ⟨rdW, r'W, tQW, tCW, hmemWgSite⟩, gWit, hgWitMem, sigWit, hsigWitMem, hsigHit⟩ := hwgWit
          -- Decompose `listContribSum` for `wgObjId w r` at `0` by groups via `sum_over_partition`!
          have hmemAllW : w ∈ (AS.wgIssueSites.map (·.1)).eraseDups := by
            rw [List.mem_eraseDups]
            exact List.mem_map.mpr ⟨(w, rdW, r'W, tQW, tCW), hmemWgSite, rfl⟩
          unfold AffSpec.checkWgExact at hwgExact
          have hwChk := List.all_eq_true.mp hwgExact w hmemAllW
          dsimp only at hwChk
          set gsW := AS.groups.filter (fun g => !(g.wgIssueSigs w).isEmpty)
          have hgWitIn : gWit ∈ gsW := by
            apply List.mem_filter.mpr; refine ⟨hgWitMem, ?_⟩
            cases he : gWit.wgIssueSigs w with
            | nil => rw [he] at hsigWitMem; cases hsigWitMem
            | cons _ _ => rfl
          cases hgsW : gsW with
          | nil => rw [hgsW] at hgWitIn; cases hgWitIn
          | cons g0 rest =>
            rw [hgsW] at hwChk
            simp only [Bool.and_eq_true, beq_iff_eq] at hwChk
            obtain ⟨⟨⟨htot128, hrestEq⟩, hsigsOk⟩, hsigsDisj⟩ := hwChk
            have hsigEqAll : ∀ g ∈ gsW, g.wgIssueSigs w = g0.wgIssueSigs w := by
              intro g hg
              rw [hgsW] at hg
              rcases List.mem_cons.mp hg with rfl | hmemR
              · rfl
              · exact beq_iff_eq.mp (List.all_eq_true.mp hrestEq g hmemR)
            -- Compute any `g`'s thread contribution to `wgObjId w r` at `0`: independent of `t`!
            have hwgOpContrib : ∀ (t j : Nat) (ops : List AffOp),
                (∀ op ∈ ops, match op with
                  | .contrib o' _ _ _ => o' % 5 ≠ 3
                  | .tmaCopy o' _ _ _ _ _ => o' % 5 ≠ 3
                  | _ => True) →
                listContribSum (evalAffOps t q j ops).1 (wgObjId w r) 0 +
                ((evalAffOps t q j ops).2.map fun cp => listContribSum cp (wgObjId w r) 0).sum =
                (ops.map fun
                  | .wgIssue w' rd _ => if w' == w && (rd.eval q j).toNat == r then 1 else 0
                  | _ => 0).sum := by
              intro t j ops hno3
              induction ops with
              | nil => simp [evalAffOps, listContribSum]
              | cons op ops ih =>
                have hopNo3 := hno3 op List.mem_cons_self
                have ih' := ih (fun op' h => hno3 op' (List.mem_cons_of_mem _ h))
                unfold evalAffOps at ih' ⊢
                cases op with
                | wgIssue w' rd r' =>
                  have hiff : (wgObjId w' (rd.eval q j).toNat == wgObjId w r) =
                      (w' == w && (rd.eval q j).toNat == r) := by
                    by_cases hcond : w' = w ∧ (rd.eval q j).toNat = r
                    · simp [hcond]
                    · have hne : wgObjId w' (rd.eval q j).toNat ≠ wgObjId w r := by
                        intro heq
                        have hp : Nat.pair w' (rd.eval q j).toNat = Nat.pair w r := by
                          unfold wgObjId at heq; omega
                        have hu := congrArg Nat.unpair hp
                        rw [Nat.unpair_pair, Nat.unpair_pair, Prod.mk.injEq] at hu
                        exact hcond hu
                      have hb : (w' == w && (rd.eval q j).toNat == r) = false := by
                        by_cases h1 : w' = w
                        · have h2 : (rd.eval q j).toNat ≠ r := fun h => hcond ⟨h1, h⟩
                          simp [beq_eq_false_iff_ne.mpr h2]
                        · simp [beq_eq_false_iff_ne.mpr h1]
                      rw [beq_eq_false_iff_ne.mpr hne, hb]
                  simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
                    List.sum_cons, BEq.rfl, Bool.and_true, hiff] at ih' ⊢
                  omega
                | tmaCopy o' sb ss byts num' r' =>
                  have hne1 : (copyObjId (2 * (sb + t + ss * j)) == wgObjId w r) = false := by
                    apply beq_eq_false_iff_ne.mpr; intro heq; unfold copyObjId wgObjId at heq; omega
                  have hne2 : (o' == wgObjId w r) = false := by
                    apply beq_eq_false_iff_ne.mpr; intro heq; rw [heq] at hopNo3; unfold wgObjId at hopNo3; omega
                  simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
                    listContribSum_nil, List.sum_cons, hne1, hne2, Bool.false_and,
                    Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at ih' ⊢
                  omega
                | contrib o' amt num' r' =>
                  have hne : (o' == wgObjId w r) = false := by
                    apply beq_eq_false_iff_ne.mpr; intro heq; rw [heq] at hopNo3; unfold wgObjId at hopNo3; omega
                  simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
                    List.sum_cons, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add] at ih' ⊢
                  omega
                | waitParity _ _ _ _ | waitRound _ _ _ | wgWait _ _ _ =>
                  simp only [List.map_cons, List.filterMap_cons, AffOp.evalAct, listContribSum_cons,
                    List.sum_cons, zero_add] at ih' ⊢
                  omega
            let sigContrib (sig : Nat × Nat × ℤ × Aff) : Nat :=
              let (sec, tQ, tC, rd) := sig
              if sec == 1 then
                ((List.range (tQ * (q : ℤ) + tC).toNat).map fun j =>
                  if (rd.eval q j).toNat == r then 1 else 0).sum
              else
                if (rd.eval q 0).toNat == r then 1 else 0
            let grpWgContrib (g : AffGroup) : Nat := ((g.wgIssueSigs w).map sigContrib).sum
            -- Express every group's thread sum as `grpWgContrib g`
            have hgrpWgEq : ∀ g ∈ AS.groups, ∀ t,
                listContribSum (g.evalThread t q).1 (wgObjId w r) 0 +
                ((g.evalThread t q).2.map fun cp => listContribSum cp (wgObjId w r) 0).sum =
                grpWgContrib g := by
              intro g hgMem t
              have hno3Pre : ∀ op ∈ g.pre, match op with
                  | .contrib o' _ _ _ | .tmaCopy o' _ _ _ _ _ => o' % 5 ≠ 3 | _ => True := by
                intro op hop
                cases op with
                | contrib o' _ num' r' =>
                  dsimp only
                  have hmemS : (o', num', r', 0, 1) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                      (List.mem_filterMap.mpr ⟨_, hop, rfl⟩))⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  have hEq : ob.objId = o' := beq_iff_eq.mp hobEq
                  rw [← hEq]; exact (hobjNo23 ob hobMem).2
                | tmaCopy o' _ _ _ num' r' =>
                  dsimp only
                  have hmemS : (o', num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                      (List.mem_filterMap.mpr ⟨_, hop, rfl⟩))⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  have hEq : ob.objId = o' := beq_iff_eq.mp hobEq
                  rw [← hEq]; exact (hobjNo23 ob hobMem).2
                | _ => trivial
              have hno3Post : ∀ op ∈ g.post, match op with
                  | .contrib o' _ _ _ | .tmaCopy o' _ _ _ _ _ => o' % 5 ≠ 3 | _ => True := by
                intro op hop
                cases op with
                | contrib o' _ num' r' =>
                  dsimp only
                  have hmemS : (o', num', r', 0, 1) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                      (List.mem_filterMap.mpr ⟨_, hop, rfl⟩)⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  have hEq : ob.objId = o' := beq_iff_eq.mp hobEq
                  rw [← hEq]; exact (hobjNo23 ob hobMem).2
                | tmaCopy o' _ _ _ num' r' =>
                  dsimp only
                  have hmemS : (o', num', r'.add (Aff.const 2), 0, 1) ∈ AS.staticContribSites := by
                    unfold AffSpec.staticContribSites
                    exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                      (List.mem_filterMap.mpr ⟨_, hop, rfl⟩)⟩
                  obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                  have hEq : ob.objId = o' := beq_iff_eq.mp hobEq
                  rw [← hEq]; exact (hobjNo23 ob hobMem).2
                | _ => trivial
              have hsec02Wg : ∀ (sec : Nat) (hsec : sec ≠ 1) (ops : List AffOp),
                  (ops.map fun | .wgIssue w' rd _ => if w' == w && (rd.eval q 0).toNat == r then 1 else 0 | _ => 0).sum =
                  ((ops.filterMap fun | .wgIssue w' rd _ => if w' == w then some (sec, (0 : Nat), (1 : ℤ), rd) else none | _ => none).map sigContrib).sum := by
                intro sec hsec ops
                have hsecF : (sec == 1) = false := beq_eq_false_iff_ne.mpr hsec
                induction ops with
                | nil => simp
                | cons op ops ih =>
                  rw [List.map_cons, List.sum_cons, ih, List.filterMap_cons]
                  cases op with
                  | wgIssue w' rd r' =>
                    by_cases hw' : w' = w
                    · subst hw'; simp [sigContrib, hsecF]
                    · simp [beq_eq_false_iff_ne.mpr hw']
                  | _ => simp
              have hsec1Wg : ∀ (lp : AffLoop) (ops : List AffOp),
                  ((List.range (lp.tQ * (q : ℤ) + lp.tC).toNat).map fun j =>
                    (ops.map fun | .wgIssue w' rd _ => if w' == w && (rd.eval q j).toNat == r then 1 else 0 | _ => 0).sum).sum =
                  ((ops.filterMap fun | .wgIssue w' rd _ => if w' == w then some (1, lp.tQ, lp.tC, rd) else none | _ => none).map sigContrib).sum := by
                intro lp ops
                rw [list_sum_map_comm]
                induction ops with
                | nil => simp
                | cons op ops ih =>
                  rw [List.map_cons, List.sum_cons, ih, List.filterMap_cons]
                  cases op with
                  | wgIssue w' rd r' =>
                    by_cases hw' : w' = w
                    · subst hw'; simp [sigContrib]
                    · have hne : (w' == w) = false := beq_eq_false_iff_ne.mpr hw'
                      simp [hne]
                  | _ => simp
              unfold AffGroup.evalThread grpWgContrib AffGroup.wgIssueSigs
              dsimp only
              rw [listContribSum_append, listContribSum_append, List.map_append, List.map_append,
                List.sum_append, List.sum_append, List.map_append, List.map_append, List.sum_append, List.sum_append]
              have h1 := hwgOpContrib t 0 g.pre hno3Pre
              have h3 := hwgOpContrib t 0 g.post hno3Post
              have h2 :
                  (let p := match g.loop? with
                    | none => ([], [])
                    | some lp => (List.range (lp.tQ * (q : ℤ) + lp.tC).toNat).foldl (init := ([], [])) fun (aa, cc) j =>
                        let (ba, bc) := evalAffOps t q j lp.body
                        (aa ++ ba, cc ++ bc)
                   listContribSum p.1 (wgObjId w r) 0 + (p.2.map fun cp => listContribSum cp (wgObjId w r) 0).sum) =
                  ((match g.loop? with
                    | none => []
                    | some lp => lp.body.filterMap fun | AffOp.wgIssue w' rd _ => if w' == w then some (1, lp.tQ, lp.tC, rd) else none | _ => none).map sigContrib).sum := by
                cases hlp : g.loop? with
                | none => simp [listContribSum]
                | some lp =>
                  dsimp only
                  have hno3Lp : ∀ op ∈ lp.body, match op with
                      | .contrib o' _ _ _ | .tmaCopy o' _ _ _ _ _ => o' % 5 ≠ 3 | _ => True := by
                    intro op hop
                    cases op with
                    | contrib o' _ num' r' =>
                      dsimp only
                      have hmemS : (o', num', r', lp.tQ, lp.tC) ∈ AS.staticContribSites := by
                        unfold AffSpec.staticContribSites
                        exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                          (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, hop, by simp [hlp]⟩))⟩
                      obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                      have hEq : ob.objId = o' := beq_iff_eq.mp hobEq
                      rw [← hEq]; exact (hobjNo23 ob hobMem).2
                    | tmaCopy o' _ _ _ num' r' =>
                      dsimp only
                      have hmemS : (o', num', r'.add (Aff.const 2), lp.tQ, lp.tC) ∈ AS.staticContribSites := by
                        unfold AffSpec.staticContribSites
                        exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                          (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, hop, by simp [hlp]⟩))⟩
                      obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hmemS)
                      have hEq : ob.objId = o' := beq_iff_eq.mp hobEq
                      rw [← hEq]; exact (hobjNo23 ob hobMem).2
                    | _ => trivial
                  have ⟨ha, hc⟩ := foldl_append_evalAffOps t q lp.body (lp.tQ * (q : ℤ) + lp.tC).toNat
                  rw [ha, hc, listContribSum_flatMap, list_sum_map_flatMap]
                  have hadd : ∀ (ls : List Nat) (f1 f2 : Nat → Nat),
                      (ls.map f1).sum + (ls.map f2).sum = (ls.map fun x => f1 x + f2 x).sum := by
                    intro ls f1 f2; induction ls with
                    | nil => simp
                    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega
                  rw [hadd]
                  have hcon : ∀ j ∈ List.range (lp.tQ * (q : ℤ) + lp.tC).toNat,
                      listContribSum (evalAffOps t q j lp.body).1 (wgObjId w r) 0 +
                      (List.map (fun cp => listContribSum cp (wgObjId w r) 0) (evalAffOps t q j lp.body).2).sum =
                      (lp.body.map fun | .wgIssue w' rd _ => if w' == w && (rd.eval q j).toNat == r then 1 else 0 | _ => 0).sum :=
                    fun j _ => hwgOpContrib t j lp.body hno3Lp
                  rw [List.map_congr_left hcon]
                  exact hsec1Wg lp lp.body
              dsimp only at h2
              have hs0 := hsec02Wg 0 (by omega) g.pre
              have hs2 := hsec02Wg 2 (by omega) g.post
              have hlpSec : (match g.loop? with
                  | none => []
                  | some lp => lp.body.filterMap fun | AffOp.wgIssue w' rd _ => if w' == w then some (1, (g.secDom 1).1, (g.secDom 1).2, rd) else none | _ => none) =
                (match g.loop? with
                  | none => []
                  | some lp => lp.body.filterMap fun | AffOp.wgIssue w' rd _ => if w' == w then some (1, lp.tQ, lp.tC, rd) else none | _ => none) := by
                cases hlp : g.loop? <;> simp [AffGroup.secDom, hlp]
              rw [hlpSec]
              simp only [AffGroup.secDom, show (0 == 1) = false from rfl, show (2 == 1) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at hs0 hs2 ⊢
              omega
            -- Rewrite the whole thread-array sum via `sum_over_partition`!
            have htotWg :
                ((AS.evalAllThreads q).toList.map fun xs => listContribSum xs (wgObjId w r) 0).sum =
                (AS.groups.map fun g => g.threads.length * grpWgContrib g).sum := by
              unfold AffSpec.evalAllThreads
              rw [List.toList_toArray, List.map_append, List.sum_append, List.map_map, list_sum_map_flatMap,
                List.map_map]
              have hadd : ∀ (ls : List Nat) (f1 f2 : Nat → Nat),
                  (ls.map f1).sum + (ls.map f2).sum = (ls.map fun x => f1 x + f2 x).sum := by
                intro ls f1 f2; induction ls with
                | nil => simp
                | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; omega
              rw [List.map_map, hadd]
              have hcon : ∀ t ∈ List.range AS.ntid,
                  listContribSum (match AS.groups.find? (fun (g : AffGroup) => g.threads.contains t) with
                    | none => ([], []) | some g => g.evalThread t q).1 (wgObjId w r) 0 +
                  (List.map (fun cp => listContribSum cp (wgObjId w r) 0) (match AS.groups.find? (fun (g : AffGroup) => g.threads.contains t) with
                    | none => ([], []) | some g => g.evalThread t q).2).sum =
                  match AS.groups.find? (fun (g : AffGroup) => g.threads.contains t) with
                  | none => 0
                  | some g => grpWgContrib g := by
                intro t _
                cases hf : AS.groups.find? (fun (g : AffGroup) => g.threads.contains t) with
                | none => simp [listContribSum]
                | some g => exact hgrpWgEq g (List.mem_of_find?_eq_some hf) t
              simp only [Function.comp_apply]
              rw [List.map_congr_left hcon]
              exact sum_over_partition hpart grpWgContrib
            simp only [Nat.cast_zero]
            rw [htotWg]
            -- Prove `grpWgContrib g0 = 1` (since `sigWit ∈ g0.wgIssueSigs w` hits `r` and all sigs are disjoint & injective!)
            have hg0Mem : g0 ∈ AS.groups := by
              have : g0 ∈ gsW := by rw [hgsW]; exact List.mem_cons_self
              exact (List.mem_filter.mp this).1
            have hsigWitInG0 : sigWit ∈ g0.wgIssueSigs w := by
              rw [← hsigEqAll gWit hgWitIn]; exact hsigWitMem
            obtain ⟨iWit, hiWitLt, hiWitEq⟩ := List.getElem_of_mem hsigWitInG0
            have hsigTpos : ∀ sig ∈ g0.wgIssueSigs w, sig.1 = 1 → 1 ≤ (sig.2.1 : ℤ) * (q : ℤ) + sig.2.2.1 := by
              intro sig hsm hs1
              unfold AffGroup.wgIssueSigs at hsm
              rcases List.mem_append.mp hsm with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h1
                  cases op with
                  | wgIssue w' rd _ => dsimp only at hop; split_ifs at hop <;> cases hop; simp at hs1
                  | _ => cases hop
                · cases hlp : g0.loop? with
                  | none => rw [hlp] at h2; cases h2
                  | some lp =>
                    rw [hlp] at h2
                    obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h2
                    have hT := Aff.leQ_sound ((hgrpsP g0 hg0Mem).2.2 lp hlp).2 hq
                    simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hT
                    cases op with
                    | wgIssue w' rd _ =>
                      dsimp only at hop
                      simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at hop
                      split_ifs at hop <;> cases hop; exact hT
                    | _ => cases hop
              · obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h3
                cases op with
                | wgIssue w' rd _ => dsimp only at hop; split_ifs at hop <;> cases hop; simp at hs1
                | _ => cases hop
            have hsigEval : ∀ i (hi : i < (g0.wgIssueSigs w).length),
                sigContrib ((g0.wgIssueSigs w)[i]'hi) = if i = iWit then 1 else 0 := by
              intro i hi
              set sig := (g0.wgIssueSigs w)[i]'hi
              have hzi : (sig, i) ∈ (g0.wgIssueSigs w).zipIdx := by
                have hk' : i < (g0.wgIssueSigs w).zipIdx.length := by simpa using hi
                simpa [List.getElem_zipIdx, sig] using List.getElem_mem hk'
              have hzw : (sigWit, iWit) ∈ (g0.wgIssueSigs w).zipIdx := by
                have hk' : iWit < (g0.wgIssueSigs w).zipIdx.length := by simpa using hiWitLt
                simpa [List.getElem_zipIdx, hiWitEq] using List.getElem_mem hk'
              have hokI := List.all_eq_true.mp hsigsOk sig (List.getElem_mem hi)
              have hokW := List.all_eq_true.mp hsigsOk sigWit hsigWitInG0
              simp only [Bool.and_eq_true] at hokI hokW
              rcases hsigDef : sig with ⟨secI, tQI, tCI, rdI⟩
              rcases hsigWDef : sigWit with ⟨secW, tQW, tCW, rdW⟩
              rw [hsigDef] at hokI
              rw [hsigWDef] at hokW hsigHit
              -- Extract witness `(jW, hjWZ, hrdW)` that `rdW.eval q jW = r`
              have ⟨jW, hjWZ, hrdWEq⟩ : ∃ jW : Nat, (jW : ℤ) < (tQW : ℤ) * (q : ℤ) + tCW ∧ rdW.eval q jW = (r : ℤ) := by
                by_cases hsw1 : secW = 1
                · subst hsw1
                  simp only [BEq.rfl, ↓reduceIte] at hsigHit
                  obtain ⟨jW, hjW, hrdW⟩ := hsigHit
                  have hT1 := hsigTpos sigWit hsigWitInG0 (by rw [hsigWDef])
                  rw [hsigWDef] at hT1
                  have hjWZ : (jW : ℤ) < (tQW : ℤ) * (q : ℤ) + tCW := by omega
                  have hnn := Aff.nonnegOn_sound hokW.1 hq hjWZ
                  exact ⟨jW, hjWZ, by rw [← hrdW, Int.toNat_of_nonneg hnn]⟩
                · have hne : (secW == 1) = false := beq_eq_false_iff_ne.mpr hsw1
                  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hsigHit
                  -- `tQW = 0, tCW = 1` when `secW ≠ 1`
                  have hdom01 : tQW = 0 ∧ tCW = 1 := by
                    have hm := hsigWitInG0; rw [hsigWDef] at hm
                    unfold AffGroup.wgIssueSigs at hm
                    rcases List.mem_append.mp hm with h12 | h3
                    · rcases List.mem_append.mp h12 with h1 | h2
                      · obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h1
                        cases op with
                        | wgIssue _ _ _ => dsimp only at hop; split_ifs at hop <;> cases hop; simp [AffGroup.secDom]
                        | _ => cases hop
                      · cases hlp : g0.loop? with
                        | none => rw [hlp] at h2; cases h2
                        | some lp =>
                          rw [hlp] at h2; obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h2
                          cases op with
                          | wgIssue _ _ _ => dsimp only at hop; split_ifs at hop <;> cases hop; exact absurd rfl hsw1
                          | _ => cases hop
                    · obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h3
                      cases op with
                      | wgIssue _ _ _ => dsimp only at hop; split_ifs at hop <;> cases hop; simp [AffGroup.secDom]
                      | _ => cases hop
                  have hnn := Aff.nonnegOn_sound (j := 0) hokW.1 hq (by rw [hdom01.1, hdom01.2]; simp)
                  exact ⟨0, by rw [hdom01.1, hdom01.2]; simp, by rw [← hsigHit, Int.toNat_of_nonneg hnn]⟩
              by_cases hiiw : i = iWit
              · subst hiiw
                have hseq : sig = sigWit := hiWitEq
                rw [hsigDef, hsigWDef] at hseq
                injection hseq with h1 hrest; injection hrest with h2 hrest2; injection hrest2 with h3 h4
                subst h1; subst h2; subst h3; subst h4
                simp only [↓reduceIte, sigContrib]
                by_cases hsw1 : secI = 1
                · subst hsw1
                  simp only [BEq.rfl, ↓reduceIte] at hokI ⊢
                  have haJPos : 0 < rdI.aJ := decide_eq_true_eq.mp hokI.2
                  have hT1 := hsigTpos sigWit hsigWitInG0 (by rw [hsigWDef])
                  rw [hsigWDef] at hT1
                  have hiffEq : ∀ j ∈ List.range (tQI * (q : ℤ) + tCI).toNat,
                      (if (rdI.eval q j).toNat == r then 1 else 0) = (if rdI.eval q j == (r : ℤ) then 1 else 0) := by
                    intro j hjMem
                    have hjLt : j < (tQI * (q : ℤ) + tCI).toNat := List.mem_range.mp hjMem
                    have hnn := Aff.nonnegOn_sound (j := j) hokI.1 hq (by omega)
                    by_cases hEq : rdI.eval q j = (r : ℤ)
                    · simp [hEq]
                    · have hneNat : (rdI.eval q j).toNat ≠ r := by
                        intro hc; apply hEq; rw [← hc, Int.toNat_of_nonneg hnn]
                      simp [beq_eq_false_iff_ne.mpr hEq, beq_eq_false_iff_ne.mpr hneNat]
                  rw [List.map_congr_left hiffEq, loop_site_sum_pos haJPos]
                  have hbase : rdI.eval q jW = rdI.atJ0.eval q 0 + rdI.aJ * (jW : ℤ) := by
                    simp [Aff.eval, Aff.atJ0]; ring
                  have hmod0 : ((r : ℤ) - rdI.atJ0.eval q 0) % rdI.aJ = 0 := by
                    have : (r : ℤ) - rdI.atJ0.eval q 0 = rdI.aJ * (jW : ℤ) := by linarith
                    rw [this, Int.mul_emod_right]
                  have htoNat : ((tQI * (q : ℤ) + tCI).toNat : ℤ) = (tQI : ℤ) * (q : ℤ) + tCI := by omega
                  rw [if_pos ⟨by nlinarith, by rw [htoNat]; nlinarith, hmod0⟩]
                · have hne : (secI == 1) = false := beq_eq_false_iff_ne.mpr hsw1
                  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hsigHit ⊢
                  simp [hsigHit]
              · rw [if_neg hiiw]
                simp only [sigContrib]
                by_cases hsi1 : secI = 1
                · subst hsi1
                  simp only [BEq.rfl, ↓reduceIte]
                  apply List.sum_eq_zero; intro y hy
                  obtain ⟨j, hjMem, rfl⟩ := List.mem_map.mp hy
                  have hjLt : j < (tQI * (q : ℤ) + tCI).toNat := List.mem_range.mp hjMem
                  have hT1 := hsigTpos sig (List.getElem_mem hi) (by rw [hsigDef])
                  rw [hsigDef] at hT1
                  have hjZ : (j : ℤ) < (tQI : ℤ) * (q : ℤ) + tCI := by omega
                  have hnn := Aff.nonnegOn_sound hokI.1 hq hjZ
                  have hneRd : rdI.eval q j ≠ rdW.eval q jW :=
                    checkWgSigsDisjoint_sound hsigsDisj (s1 := (1, tQI, tCI, rdI)) (s2 := (secW, tQW, tCW, rdW))
                      (hsigDef ▸ hzi) (hsigWDef ▸ hzw) hiiw hq hjZ hjWZ
                  have hneNat : (rdI.eval q j).toNat ≠ r := by
                    intro hc; apply hneRd; rw [hrdWEq, ← hc, Int.toNat_of_nonneg hnn]
                  simp [beq_eq_false_iff_ne.mpr hneNat]
                · have hne : (secI == 1) = false := beq_eq_false_iff_ne.mpr hsi1
                  simp only [hne, Bool.false_eq_true, ↓reduceIte]
                  have hdom01 : tQI = 0 ∧ tCI = 1 := by
                    have hm : sig ∈ g0.wgIssueSigs w := List.getElem_mem hi
                    rw [hsigDef] at hm
                    unfold AffGroup.wgIssueSigs at hm
                    rcases List.mem_append.mp hm with h12 | h3
                    · rcases List.mem_append.mp h12 with h1 | h2
                      · obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h1
                        cases op with
                        | wgIssue _ _ _ => dsimp only at hop; split_ifs at hop <;> cases hop; simp [AffGroup.secDom]
                        | _ => cases hop
                      · cases hlp : g0.loop? with
                        | none => rw [hlp] at h2; cases h2
                        | some lp =>
                          rw [hlp] at h2; obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h2
                          cases op with
                          | wgIssue _ _ _ => dsimp only at hop; split_ifs at hop <;> cases hop; exact absurd rfl hsi1
                          | _ => cases hop
                    · obtain ⟨op, _, hop⟩ := List.mem_filterMap.mp h3
                      cases op with
                      | wgIssue _ _ _ => dsimp only at hop; split_ifs at hop <;> cases hop; simp [AffGroup.secDom]
                      | _ => cases hop
                  have h0Z : (0 : ℤ) < (tQI : ℤ) * (q : ℤ) + tCI := by rw [hdom01.1, hdom01.2]; simp
                  have hnn := Aff.nonnegOn_sound (j := 0) hokI.1 hq h0Z
                  have hneRd : rdI.eval q 0 ≠ rdW.eval q jW :=
                    checkWgSigsDisjoint_sound hsigsDisj (s1 := (secI, tQI, tCI, rdI)) (s2 := (secW, tQW, tCW, rdW))
                      (hsigDef ▸ hzi) (hsigWDef ▸ hzw) hiiw hq h0Z hjWZ
                  have hneNat : (rdI.eval q 0).toNat ≠ r := by
                    intro hc; apply hneRd; rw [hrdWEq, ← hc, Int.toNat_of_nonneg hnn]
                  simp [beq_eq_false_iff_ne.mpr hneNat]
            have hg0One : grpWgContrib g0 = 1 := by
              change ((g0.wgIssueSigs w).map sigContrib).sum = 1
              rw [← finset_sum_range_eq_list_sum (g0.wgIssueSigs w) sigContrib]
              trans (∑ i ∈ Finset.range (g0.wgIssueSigs w).length, if i = iWit then 1 else 0)
              · refine Finset.sum_congr rfl fun i hi => ?_
                have hiLt : i < (g0.wgIssueSigs w).length := Finset.mem_range.mp hi
                rw [List.getElem?_eq_getElem hiLt]
                exact hsigEval i hiLt
              · rw [Finset.sum_ite_eq' _ iWit (fun _ => 1), if_pos (Finset.mem_range.mpr hiWitLt)]
            -- Finally sum `g.threads.length * grpWgContrib g` over `AS.groups`: equals `totThreads = 128`!
            have hsumFilt : ∀ (gs : List AffGroup),
                (∀ g ∈ gs, (!(g.wgIssueSigs w).isEmpty) = true → grpWgContrib g = 1) →
                (gs.map fun g => g.threads.length * grpWgContrib g).sum =
                ((gs.filter fun g => !(g.wgIssueSigs w).isEmpty).map (·.threads.length)).sum := by
              intro gs h1
              induction gs with
              | nil => simp
              | cons g gs ih =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                cases he : (g.wgIssueSigs w).isEmpty with
                | true =>
                  have hnil : g.wgIssueSigs w = [] := List.isEmpty_iff.mp he
                  have hz : grpWgContrib g = 0 := by simp [grpWgContrib, hnil]
                  simp [hz, ih (fun g' hg' => h1 g' (List.mem_cons_of_mem _ hg'))]
                | false =>
                  have hone : grpWgContrib g = 1 := h1 g List.mem_cons_self (by simp [he])
                  simp [hone, ih (fun g' hg' => h1 g' (List.mem_cons_of_mem _ hg'))]
            rw [hsumFilt AS.groups (fun g hg hne => by
              have hmem : g ∈ gsW := List.mem_filter.mpr ⟨hg, hne⟩
              unfold grpWgContrib; rw [hsigEqAll g hmem]; exact hg0One)]
            change (gsW.map (·.threads.length)).sum = 128
            rw [hgsW]; exact htot128
  · -- 4. `rest`: `∀ o, ∑ amount at phases o < need o (phases o)`
    intro o
    rw [sum_events_eq_list_sum]
    cases hfo : AS.objects.find? (·.objId == o) with
    | some ob =>
      have hobMem := List.mem_of_find?_eq_some hfo
      have hoEq : ob.objId = o := beq_iff_eq.mp (by simpa using List.find?_some hfo)
      have hrest := (checkObjExact_sound hq hpart (hobjsAll ob hobMem)).2
      unfold AffSpec.toSyncModel AffSpec.toSyncPlan; dsimp only; rw [hfo, ← hoEq]; exact hrest
    | none =>
      unfold AffSpec.toSyncModel AffSpec.toSyncPlan; dsimp only; rw [hfo]; dsimp only
      -- Every contrib to an undeclared object (`copyObjId` or `wgObjId`) has `num = 0`, whereas
      -- if `hasContribTo = true` then `phases = 1 ≠ 0` (so sum = `0 < need`),
      -- and if `hasContribTo = false` then sum = `0 < 1 = need`!
      have hzero : ((AS.evalAllThreads q).toList.map fun xs =>
          listContribSum xs o (if ((o % 5 == 2 || o % 5 == 3) && DlfSummary.hasContribTo (AS.evalAllThreads q) o) = true then 1 else 0)).sum = 0 := by
        rw [← sum_events_eq_list_sum]
        apply Finset.sum_eq_zero
        intro e he
        rw [Finset.mem_filter] at he
        obtain ⟨_, hce, hnumE⟩ := he
        obtain ⟨amt, hact⟩ := SyncModel.contribObj?_eq.mp hce
        -- Show `hasContribTo = true` and `o % 5 ∈ {2,3}` and `P.num e = 0`, contradicting `hnumE` (`= 1`)!
        have hhasTo : DlfSummary.hasContribTo (AS.evalAllThreads q) o = true := by
          have hltE : e.2 < ((AS.toSyncModel q).prog e.1).length := by
            unfold SyncModel.actAt SyncModel.act at hact
            by_contra hge; rw [List.getElem?_eq_none (by omega)] at hact; cases hact
          have hlt2 : e.2 < ((AS.evalAllThreads q)[e.1.1]'e.1.2).length := by
            unfold AffSpec.toSyncModel at hltE; dsimp only at hltE; rw [List.length_map] at hltE; exact hltE
          rcases hv : ((AS.evalAllThreads q)[e.1.1]'e.1.2)[e.2]'hlt2 with ⟨a', n'⟩
          have hget : ((AS.evalAllThreads q)[e.1.1]'e.1.2)[e.2]? = some (a', n') := by
            rw [List.getElem?_eq_getElem hlt2, hv]
          have haEq : a' = .contrib o amt := by
            unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
            rw [List.getElem?_map, hget] at hact; simpa using hact
          unfold DlfSummary.hasContribTo
          exact Array.any_iff_exists.mpr ⟨e.1.1, e.1.2, Nat.zero_le _, e.1.2,
            List.any_eq_true.mpr ⟨(a', n'), List.mem_of_getElem? hget, by simp [haEq]⟩⟩
        -- Extract `(orig, act, num)` to show `o % 5 ∈ {2,3}` and `P.num e = 0`
        have hltO : e.1.1 < (AS.evalAllThreadsOrig q).size := by omega
        have hxsEq : (AS.evalAllThreads q)[e.1.1]'e.1.2 =
            ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).map (·.2) := by
          have := congrArg (fun arr => arr[e.1.1]?) hstrip
          simp only [Array.getElem?_map, Array.getElem?_eq_getElem e.1.2, Array.getElem?_eq_getElem hltO,
            Option.map_some, Option.some.injEq] at this
          exact this.symm
        have hltE : e.2 < ((AS.toSyncModel q).prog e.1).length := by
          unfold SyncModel.actAt SyncModel.act at hact
          by_contra hge; rw [List.getElem?_eq_none (by omega)] at hact; cases hact
        have hlt2 : e.2 < ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).length := by
          unfold AffSpec.toSyncModel at hltE; dsimp only at hltE
          rw [hxsEq, List.length_map, List.length_map] at hltE; exact hltE
        have hxs : (AS.evalAllThreadsOrig q)[e.1.1]? = some ((AS.evalAllThreadsOrig q)[e.1.1]'hltO) :=
          Array.getElem?_eq_getElem hltO
        rcases hval : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]'hlt2 with ⟨orig, act, num⟩
        have hget : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]? = some (orig, act, num) := by
          rw [List.getElem?_eq_getElem hlt2, hval]
        have hactEq : act = .contrib o amt := by
          unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
          rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
          simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact; exact hact
        have hnumP : (AS.toSyncPlan q).num e = num := by
          unfold AffSpec.toSyncPlan; dsimp only; rw [hxsEq, List.getElem?_map, hget]; rfl
        rw [hnumP] at hnumE
        have hdeclContra : ∀ num' r' tQ tC, (o, num', r', tQ, tC) ∈ AS.staticContribSites → False := by
          intro num' r' tQ tC hm
          obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hm)
          exact absurd hobEq (List.find?_eq_none.mp hfo ob hobMem)
        exfalso
        rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨_, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, _, _, gi, g, hfind, hcpMem⟩
        · have ⟨_, hgMem⟩ := hgrpOfFind hfind
          have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
          rw [hxsDef] at hget
          rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
            ⟨_, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, _, _, _, op, hop, _, hEv⟩ | ⟨_, _, _, op, hop, _, hEv⟩
          · cases op with
            | tmaCopy _ _ _ _ _ _ =>
              simp [AffOp.evalAct, hactEq] at hEv
              have hmod2 : o % 5 = 2 := by rw [hEv.1.1]; unfold copyObjId; omega
              rw [hEv.2] at hnumE; simp [hmod2, hhasTo] at hnumE
            | wgIssue _ _ _ =>
              simp [AffOp.evalAct, hactEq] at hEv
              have hmod3 : o % 5 = 3 := by rw [hEv.1.1]; unfold wgObjId; omega
              rw [hEv.2] at hnumE; simp [hmod3, hhasTo] at hnumE
            | contrib o' _ num' r' =>
              simp [AffOp.evalAct, hactEq] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
              exact hdeclContra num' r' 0 1 (by
                unfold AffSpec.staticContribSites
                exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                  (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩)
            | _ => simp [AffOp.evalAct, hactEq] at hEv
          · cases op with
            | tmaCopy _ _ _ _ _ _ =>
              simp [AffOp.evalAct, hactEq] at hEv
              have hmod2 : o % 5 = 2 := by rw [hEv.1.1]; unfold copyObjId; omega
              rw [hEv.2] at hnumE; simp [hmod2, hhasTo] at hnumE
            | wgIssue _ _ _ =>
              simp [AffOp.evalAct, hactEq] at hEv
              have hmod3 : o % 5 = 3 := by rw [hEv.1.1]; unfold wgObjId; omega
              rw [hEv.2] at hnumE; simp [hmod3, hhasTo] at hnumE
            | contrib o' _ num' r' =>
              simp [AffOp.evalAct, hactEq] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
              exact hdeclContra num' r' lp.tQ lp.tC (by
                unfold AffSpec.staticContribSites
                exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                  (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩)
            | _ => simp [AffOp.evalAct, hactEq] at hEv
          · cases op with
            | tmaCopy _ _ _ _ _ _ =>
              simp [AffOp.evalAct, hactEq] at hEv
              have hmod2 : o % 5 = 2 := by rw [hEv.1.1]; unfold copyObjId; omega
              rw [hEv.2] at hnumE; simp [hmod2, hhasTo] at hnumE
            | wgIssue _ _ _ =>
              simp [AffOp.evalAct, hactEq] at hEv
              have hmod3 : o % 5 = 3 := by rw [hEv.1.1]; unfold wgObjId; omega
              rw [hEv.2] at hnumE; simp [hmod3, hhasTo] at hnumE
            | contrib o' _ num' r' =>
              simp [AffOp.evalAct, hactEq] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
              exact hdeclContra num' r' 0 1 (by
                unfold AffSpec.staticContribSites
                exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                  (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩)
            | _ => simp [AffOp.evalAct, hactEq] at hEv
        · rw [hxsNil] at hget; cases hget
        · have ⟨_, hgMem⟩ := hgrpOfFind hfind
          obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
          rw [hcpEq] at hget
          cases hi0 : e.2 with
          | zero => rw [hi0] at hget; simp [hactEq] at hget
          | succ i' =>
            rw [hi0] at hget
            cases i' with
            | succ _ => simp at hget
            | zero =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
                hactEq, SyncAct.contrib.injEq] at hget
              obtain ⟨_, ⟨ho'Eq, _⟩, _⟩ := hget
              subst o'
              have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
              rcases hsec3 with rfl | rfl | rfl
              · obtain ⟨rfl, hop⟩ := h0 rfl
                exact hdeclContra num' (r'.add (Aff.const 2)) 0 1 (by
                  unfold AffSpec.staticContribSites
                  exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                    (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩)
              · obtain ⟨lp, hlp, _, hop⟩ := h1 rfl
                exact hdeclContra num' (r'.add (Aff.const 2)) lp.tQ lp.tC (by
                  unfold AffSpec.staticContribSites
                  exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                    (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [AffGroup.secDom, hlp]⟩))⟩)
              · obtain ⟨rfl, hop⟩ := h2 rfl
                exact hdeclContra num' (r'.add (Aff.const 2)) 0 1 (by
                  unfold AffSpec.staticContribSites
                  exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                    (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩)
      -- Now finish `rest` since the sum is `0` and `need` is `1` or `128`!
      have hcast : (((if ((o % 5 == 2 || o % 5 == 3) && DlfSummary.hasContribTo (AS.evalAllThreads q) o) = true then 1 else 0 : Nat) : ℤ)) =
          if ((o % 5 == 2 || o % 5 == 3) && DlfSummary.hasContribTo (AS.evalAllThreads q) o) = true then 1 else 0 := by
        split_ifs <;> rfl
      rw [hcast, hzero]
      split_ifs <;> omega

/-! ## 7. Conditions G1 (`NoEarlyArrival`), G2 (`NoLapping`), and Master Theorems -/

namespace Aff

def eqQ (a b : Aff) : Bool := Aff.leQ a b && Aff.leQ b a

def eqOn (a b : Aff) (tQ : Nat) (tC : ℤ) : Bool :=
  Aff.leOn a b tQ tC && Aff.leOn b a tQ tC

def atLast (a : Aff) (lp : AffLoop) : Aff :=
  ⟨a.aQ + a.aJ * (lp.tQ : ℤ), 0, a.aC + a.aJ * (lp.tC - 1)⟩

theorem eqQ_sound {a b : Aff} (h : a.eqQ b = true) {q : Nat} (hq : 1 ≤ q) :
    a.eval q 0 = b.eval q 0 := by
  unfold eqQ at h; simp only [Bool.and_eq_true] at h
  have h1 := leQ_sound h.1 hq; have h2 := leQ_sound h.2 hq; omega

theorem eqOn_sound {a b : Aff} {tQ : Nat} {tC : ℤ} (h : a.eqOn b tQ tC = true)
    {q j : Nat} (hq : 1 ≤ q) (hj : (j : ℤ) < (tQ : ℤ) * (q : ℤ) + tC) :
    a.eval q j = b.eval q j := by
  unfold eqOn at h; simp only [Bool.and_eq_true] at h
  have h1 := leOn_sound h.1 hq hj; have h2 := leOn_sound h.2 hq hj; omega

theorem eval_atLast (a : Aff) (lp : AffLoop) {q : Nat}
    (hT : 1 ≤ (lp.tQ : ℤ) * (q : ℤ) + lp.tC) :
    (a.atLast lp).eval q 0 = a.eval q ((lp.tQ * (q : ℤ) + lp.tC).toNat - 1) := by
  have hj : (((lp.tQ * (q : ℤ) + lp.tC).toNat - 1 : Nat) : ℤ) = (lp.tQ : ℤ) * (q : ℤ) + (lp.tC - 1) := by omega
  unfold eval atLast; rw [hj]; ring

end Aff

/-- Match any static wait op (`waitParity` or `waitRound`). -/
def AffOp.waitMatch? : AffOp → Option (Nat × Aff)
  | .waitParity o _ num _ => some (o, num)
  | .waitRound o num _ => some (o, num)
  | _ => none

/-- Match any static contrib op (`contrib` or `tmaCopy`). -/
def AffOp.staticContribMatch? : AffOp → Option (Nat × Aff)
  | .contrib o _ num _ => some (o, num)
  | .tmaCopy o _ _ _ num _ => some (o, num)
  | _ => none

/-- Check whether inside group `g`, an op at `(sec, oi)` with phase `numY` is preceded in the same
CTA thread by a static wait on `targetObj` at phase `targetNum`, whenever `minVal ≤ numY`. -/
def AffGroup.hasPriorWaitFrom (g : AffGroup) (minVal : ℤ) (sec oi : Nat)
    (numY : Aff) (targetObj : Nat) (targetNum : Aff) : Bool :=
  let matchQ (op : AffOp) (tNum : Aff) : Bool :=
    match op.waitMatch? with
    | some (o', n') => o' == targetObj && Aff.eqQ n' tNum
    | none => false
  let matchAtJ0 (op : AffOp) (tNum : Aff) : Bool :=
    match op.waitMatch? with
    | some (o', n') => o' == targetObj && Aff.eqQ n'.atJ0 tNum
    | none => false
  if sec == 0 then
    Aff.ltQ numY (Aff.const minVal) ||
    (g.pre.take oi).any (fun op => matchQ op targetNum)
  else if sec == 1 then
    match g.loop? with
    | none => true
    | some lp =>
      let okJ0 :=
        Aff.ltQ numY.atJ0 (Aff.const minVal) ||
        (lp.body.take oi).any (fun op => matchAtJ0 op targetNum.atJ0) ||
        g.pre.any (fun op => matchQ op targetNum.atJ0)
      let okJPos :=
        Aff.ltOn (numY.shiftJ 1) (Aff.const minVal) lp.tQ (lp.tC - 1) ||
        (lp.body.take oi).any (fun op =>
          match op.waitMatch? with
          | some (o', n') => o' == targetObj && Aff.eqOn (n'.shiftJ 1) (targetNum.shiftJ 1) lp.tQ (lp.tC - 1)
          | none => false) ||
        lp.body.any (fun op =>
          match op.waitMatch? with
          | some (o', n') => o' == targetObj && Aff.eqOn n' (targetNum.shiftJ 1) lp.tQ (lp.tC - 1)
          | none => false)
      okJ0 && okJPos
  else
    Aff.ltQ numY (Aff.const minVal) ||
    (g.post.take oi).any (fun op => matchQ op targetNum) ||
    (match g.loop? with
     | none => false
     | some lp => lp.body.any fun op =>
       match op.waitMatch? with
       | some (o', n') => o' == targetObj && Aff.eqQ (n'.atLast lp) targetNum
       | none => false) ||
    g.pre.any (fun op => matchQ op targetNum)

/-- Check whether inside group `g`, a static wait at `(sec, oi)` with phase `numW` is followed
(in the same CTA thread, or via a `tmaCopy` launched later in the same CTA thread) by a static
contrib on `targetObj` at phase `targetNum`, whenever `numW + 1 < boundPh`. -/
def AffGroup.hasLaterContrib (g : AffGroup) (sec oi : Nat) (boundPh numW : Aff)
    (targetObj : Nat) (targetNum : Aff) : Bool :=
  let matchQ (op : AffOp) (tNum : Aff) : Bool :=
    match op.staticContribMatch? with
    | some (o', n') => o' == targetObj && Aff.eqQ n' tNum
    | none => false
  let matchAtJ0 (op : AffOp) (tNum : Aff) : Bool :=
    match op.staticContribMatch? with
    | some (o', n') => o' == targetObj && Aff.eqQ n'.atJ0 tNum
    | none => false
  if sec == 0 then
    Aff.leQ boundPh (numW.add (Aff.const 1)) ||
    (g.pre.drop (oi + 1)).any (fun op => matchQ op targetNum) ||
    (match g.loop? with
     | none => false
     | some lp => lp.body.any (fun op => matchAtJ0 op targetNum)) ||
    g.post.any (fun op => matchQ op targetNum)
  else if sec == 1 then
    match g.loop? with
    | none => true
    | some lp =>
      let okNotLast :=
        Aff.leOn boundPh (numW.add (Aff.const 1)) lp.tQ (lp.tC - 1) ||
        (lp.body.drop (oi + 1)).any (fun op =>
          match op.staticContribMatch? with
          | some (o', n') => o' == targetObj && Aff.eqOn n' targetNum lp.tQ (lp.tC - 1)
          | none => false) ||
        lp.body.any (fun op =>
          match op.staticContribMatch? with
          | some (o', n') => o' == targetObj && Aff.eqOn (n'.shiftJ 1) targetNum lp.tQ (lp.tC - 1)
          | none => false)
      let okLast :=
        Aff.leQ boundPh ((numW.atLast lp).add (Aff.const 1)) ||
        (lp.body.drop (oi + 1)).any (fun op =>
          match op.staticContribMatch? with
          | some (o', n') => o' == targetObj && Aff.eqQ (n'.atLast lp) (targetNum.atLast lp)
          | none => false) ||
        g.post.any (fun op => matchQ op (targetNum.atLast lp))
      okNotLast && okLast
  else
    Aff.leQ boundPh (numW.add (Aff.const 1)) ||
    (g.post.drop (oi + 1)).any (fun op => matchQ op targetNum)

/-- Pre-check whether group `g` contains any static contrib on `targetObj`. -/
def AffGroup.hasStaticContrib (g : AffGroup) (targetObj : Nat) : Bool :=
  let hasIn (ops : List AffOp) : Bool :=
    ops.any fun op => match op.staticContribMatch? with | some (o', _) => o' == targetObj | none => false
  hasIn g.pre || (match g.loop? with | none => false | some lp => hasIn lp.body) || hasIn g.post

/-- Pre-check whether group `g` contains any static wait on `targetObj`. -/
def AffGroup.hasStaticWait (g : AffGroup) (targetObj : Nat) : Bool :=
  let hasIn (ops : List AffOp) : Bool :=
    ops.any fun op => match op.waitMatch? with | some (o', _) => o' == targetObj | none => false
  hasIn g.pre || (match g.loop? with | none => false | some lp => hasIn lp.body) || hasIn g.post

/-- Precomputed depth-8 `BinMap` of `(giR, w, rd, oiW)` for all `.wgWait w rd _` in section `sec`
of non-empty relay groups that contribute to `targetObj`. -/
def AffSpec.buildWgWaitMap (AS : AffSpec) (targetObj sec : Nat) :
    BinMap (Nat × Nat × Aff × Nat) :=
  let entries : List (Nat × Nat × Aff × Nat) :=
    (AS.groups.zipIdx).flatMap fun (gR, giR) =>
      if !gR.threads.isEmpty && gR.hasStaticContrib targetObj then
        ((gR.secOps sec).zipIdx).filterMap fun (opW, oiW) =>
          match opW with
          | .wgWait w rd _ => some (giR, w, rd, oiW)
          | _ => none
      else []
  BinMap.ofList 8 (fun e => (e.2.1 * 257 + e.2.2.1.aC.natAbs) % 256) entries

/-- Fast O(1)-lookup equivalent of `hasLaterContribViaWg` using a precomputed `wgWaitMap` and
`(ops.drop (oi + 1))`. -/
def AffSpec.hasLaterContribViaWgMap (AS : AffSpec) (wgMap : BinMap (Nat × Nat × Aff × Nat))
    (g : AffGroup) (sec oi : Nat) (boundPh numW : Aff) (targetObj : Nat) (targetNum : Aff) : Bool :=
  let ops := g.secOps sec
  let (tQ, tC) := g.secDom sec
  (ops.drop (oi + 1)).any fun opI =>
    match opI with
    | .wgIssue w rd _ =>
      (wgMap.get 8 ((w * 257 + rd.aC.natAbs) % 256)).any fun (giR, w', rd', oiW) =>
        w == w' && rd == rd' &&
        match AS.groups[giR]? with
        | some gR =>
          !gR.threads.isEmpty &&
          gR.secDom sec == (tQ, tC) &&
          gR.hasLaterContrib sec oiW boundPh numW targetObj targetNum
        | none => false
    | _ => false

/-- Check that every instance of operation `(sec, oi)` in group `g` is followed in the same section
by a `.wgIssue w rd`, which synchronizes via `wgObjId w rd` with a `.wgWait w rd` in a non-empty
partner group `gR` (with identical section domain), which in turn is followed by a static contrib
on `targetObj` at phase `targetNum` (whenever `numW + 1 < boundPh`). -/
def AffSpec.hasLaterContribViaWg (AS : AffSpec) (g : AffGroup) (sec oi : Nat)
    (boundPh numW : Aff) (targetObj : Nat) (targetNum : Aff) : Bool :=
  let ops := g.secOps sec
  let (tQ, tC) := g.secDom sec
  (ops.zipIdx).any fun (opI, oiI) =>
    oi < oiI &&
    match opI with
    | .wgIssue w rd _ =>
      AS.groups.any fun gR =>
        !gR.threads.isEmpty &&
        gR.secDom sec == (tQ, tC) &&
        ((gR.secOps sec).zipIdx).any fun (opW, oiW) =>
          match opW with
          | .wgWait w' rd' _ =>
            w == w' && rd == rd' &&
            gR.hasLaterContrib sec oiW boundPh numW targetObj targetNum
          | _ => false
    | _ => false

/-- Precomputed depth-8 `BinMap` of `(giR, oSync, rd, oiW)` for all static waits (`waitMatch?`) in
section `sec` of non-empty relay groups that contribute to `targetObj`. -/
def AffSpec.buildStaticWaitMap (AS : AffSpec) (targetObj sec : Nat) :
    BinMap (Nat × Nat × Aff × Nat) :=
  let entries : List (Nat × Nat × Aff × Nat) :=
    (AS.groups.zipIdx).flatMap fun (gR, giR) =>
      if !gR.threads.isEmpty && gR.hasStaticContrib targetObj then
        ((gR.secOps sec).zipIdx).filterMap fun (opW, oiW) =>
          match opW.waitMatch? with
          | some (oSync, rd) => some (giR, oSync, rd, oiW)
          | none => none
      else []
  BinMap.ofList 8 (fun e => (e.2.1 * 257 + e.2.2.1.aC.natAbs) % 256) entries

/-- Fast O(1)-lookup equivalent of `hasLaterContribViaStatic` using a precomputed `staticWaitMap`
and `(ops.drop (oi + 1))`. -/
def AffSpec.hasLaterContribViaStaticMap (AS : AffSpec) (stMap : BinMap (Nat × Nat × Aff × Nat))
    (g : AffGroup) (sec oi : Nat) (boundPh numW : Aff) (targetObj : Nat) (targetNum : Aff) : Bool :=
  let ops := g.secOps sec
  let (tQ, tC) := g.secDom sec
  (ops.drop (oi + 1)).any fun opI =>
    match opI with
    | .contrib oSync _ rd _ =>
      (stMap.get 8 ((oSync * 257 + rd.aC.natAbs) % 256)).any fun (giR, oSync', rd', oiW) =>
        oSync == oSync' && rd == rd' &&
        match AS.groups[giR]? with
        | some gR =>
          !gR.threads.isEmpty &&
          gR.secDom sec == (tQ, tC) &&
          gR.hasLaterContrib sec oiW boundPh numW targetObj targetNum
        | none => false
    | _ => false

/-- Check that every instance of operation `(sec, oi)` in group `g` is followed in the same section
by a static `.contrib oSync _ rd`, which synchronizes via phase `rd` of `oSync` with a static wait
on `oSync` at `rd` in a non-empty partner group `gR` (with identical section domain), which in turn
is followed by a static contrib on `targetObj` at phase `targetNum` (whenever `numW + 1 < boundPh`). -/
def AffSpec.hasLaterContribViaStatic (AS : AffSpec) (g : AffGroup) (sec oi : Nat)
    (boundPh numW : Aff) (targetObj : Nat) (targetNum : Aff) : Bool :=
  let ops := g.secOps sec
  let (tQ, tC) := g.secDom sec
  (ops.zipIdx).any fun (opI, oiI) =>
    oi < oiI &&
    match opI with
    | .contrib oSync _ rd _ =>
      AS.groups.any fun gR =>
        !gR.threads.isEmpty &&
        gR.secDom sec == (tQ, tC) &&
        ((gR.secOps sec).zipIdx).any fun (opW, oiW) =>
          match opW.waitMatch? with
          | some (oSync', rd') =>
            oSync == oSync' && rd == rd' &&
            gR.hasLaterContrib sec oiW boundPh numW targetObj targetNum
          | none => false
    | _ => false

/-- Check that a list of `(sec, num, tQ, tC)` sites covers every integer `K` with
`minK ≤ K < maxK` (within `[0, ob.phases)`) using `ob.cuts` and `ob.stepM`. -/
def checkSitesCover (sites : List (Nat × Aff × Nat × ℤ)) (minK : ℤ) (maxK : Aff) (ob : AffObj) : Bool :=
  sites.all (fun (sec, num, _, _) =>
    if sec == 1 then num.aJ > 0 && (ob.stepM : ℤ) % num.aJ == 0 && num.aQ % num.aJ == 0 else true) &&
  (adjPairs ob.cuts).all fun (cLo, cHi) =>
    if Aff.leQ cHi (Aff.const minK) || Aff.leQ maxK cLo then true
    else
      Aff.leQ (Aff.const minK) cLo &&
      checkIntervalRems cLo cHi ob.stepM fun rem =>
        sites.any fun (sec, num, tQ, tC) =>
          classifySiteOnInterval sec num tQ tC cLo cHi ob.stepM rem == 1

/-- Reachable `(targetObj, cumulativeShift)` milestones along a cyclic ring of relay hops. -/
def ringMilestones (cumShift : ℤ) : List (Nat × Nat × ℤ) → List (Nat × ℤ)
  | [] => []
  | (_, oNext, dStep) :: rest =>
    (oNext, cumShift + dStep) :: ringMilestones (cumShift + dStep) rest

/-- Check that each relay hop `(midGrp, oNext, dStep)` in a ring covers `[0, midMaxK)` via
a wait on `oCur @ (p + cumShift)` followed by a static contrib on `oNext @ (p + cumShift + dStep)`. -/
def AffSpec.checkRingHops (AS : AffSpec) (ob : AffObj) (midBound midMaxK : Aff) :
    Nat → ℤ → List (Nat × Nat × ℤ) → Bool
  | _, _, [] => true
  | oCur, cumShift, (midGrp, oNext, dStep) :: rest =>
    (match AS.groups[midGrp]? with
     | none => false
     | some gMid =>
       !gMid.threads.isEmpty &&
       let midSites (sec : Nat) (ops : List AffOp) :=
         let (tQ, tC) := gMid.secDom sec
         ops.zipIdx.filterMap fun (op, oi) =>
           match op.waitMatch? with
           | some (o', num) =>
             let numBase := num.add (Aff.const (-cumShift))
             if o' == oCur &&
                gMid.hasLaterContrib sec oi midBound numBase oNext (num.add (Aff.const dStep))
             then some (sec, numBase, tQ, tC)
             else none
           | none => none
       let allMid := midSites 0 gMid.pre ++
         (match gMid.loop? with | none => [] | some lp => midSites 1 lp.body) ++
         midSites 2 gMid.post
       checkSitesCover allMid 0 midMaxK ob) &&
    AS.checkRingHops ob midBound midMaxK oNext (cumShift + dStep) rest

/-- Check `NoEarlyArrival` and `NoLapping` rules for a single static object `ob`. -/
def AffSpec.checkObjOrderRule (AS : AffSpec) (ob : AffObj) : Bool :=
  let o := ob.objId
  match ob.rule with
  | .singleShot =>
    Aff.leQ ob.phases (Aff.const 1) &&
    AS.groups.all fun g =>
      let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
        let (tQ, tC) := g.secDom sec
        ops.all fun op =>
          (match op.staticContribMatch? with
           | some (o', num) => if o' == o then Aff.leOn num (Aff.const 0) tQ tC else true
           | none => true) &&
          (match op.waitMatch? with
           | some (o', num) => if o' == o then Aff.leOn ob.phases (num.add (Aff.const 1)) tQ tC else true
           | none => true)
      chkSec 0 g.pre &&
      (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
      chkSec 2 g.post
  | .selfSync =>
    AS.groups.all fun g =>
      let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
        (ops.zipIdx).all fun (op, oi) =>
          (match op.staticContribMatch? with
           | some (o', num) =>
             if o' == o then g.hasPriorWaitFrom 1 sec oi num o (num.add (Aff.const (-1))) else true
           | none => true) &&
          (match op.waitMatch? with
           | some (o', num) =>
             if o' == o then g.hasLaterContrib sec oi ob.phases num o (num.add (Aff.const 1)) else true
           | none => true)
      chkSec 0 g.pre &&
      (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
      chkSec 2 g.post
  | .pairPingPong oBack delta midGrp prodGrp =>
    let allContribsOk : Bool :=
      AS.groups.all fun g =>
        let hasWaitO := g.hasStaticWait o
        let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
          (ops.zipIdx).all fun (op, oi) =>
            match op.staticContribMatch? with
            | some (o', num) =>
              if o' == o then
                g.hasPriorWaitFrom 1 sec oi num oBack (num.add (Aff.const delta)) ||
                (hasWaitO && g.hasPriorWaitFrom 1 sec oi num o (num.add (Aff.const (-1))))
              else true
            | none => true
        chkSec 0 g.pre &&
        (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
        chkSec 2 g.post
    let strictLtPh : Bool :=
      AS.groups.all fun g =>
        let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
          let (tQ, tC) := g.secDom sec
          ops.all fun op =>
            match op.staticContribMatch? with
            | some (o', num) => if o' == o then Aff.ltOn num ob.phases tQ tC else true
            | none => true
        chkSec 0 g.pre &&
        (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
        chkSec 2 g.post
    let midBound : Aff := if strictLtPh then ob.phases else ob.phases.add (Aff.const 1)
    let midMaxK : Aff := if strictLtPh then ob.phases.add (Aff.const (-1)) else ob.phases
    let midOk : Bool :=
      match AS.groups[midGrp]? with
      | none => false
      | some gMid =>
        !gMid.threads.isEmpty &&
        let midSites (sec : Nat) (ops : List AffOp) :=
          let (tQ, tC) := gMid.secDom sec
          ops.zipIdx.filterMap fun (op, oi) =>
            match op.waitMatch? with
            | some (o', num) =>
              if o' == o && gMid.hasLaterContrib sec oi midBound num oBack (num.add (Aff.const (1 + delta)))
              then some (sec, num, tQ, tC)
              else none
            | none => none
        let allMid := midSites 0 gMid.pre ++
          (match gMid.loop? with | none => [] | some lp => midSites 1 lp.body) ++
          midSites 2 gMid.post
        checkSitesCover allMid 0 midMaxK ob
    -- Check if any wait on `o` needs the ping-pong `NoLapping` path, and compute `prodMin` (`0` or `1`)
    let anyWaitPingPong : Bool :=
      AS.groups.any fun g =>
        let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
          (ops.zipIdx).any fun (op, oi) =>
            match op.waitMatch? with
            | some (o', num) =>
              o' == o && !g.hasLaterContrib sec oi ob.phases num o (num.add (Aff.const 1))
            | none => false
        chkSec 0 g.pre ||
        (match g.loop? with | none => false | some lp => chkSec 1 lp.body) ||
        chkSec 2 g.post
    let allWaitsGe0 : Bool :=
      AS.groups.all fun g =>
        let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
          let (tQ, tC) := g.secDom sec
          ops.all fun op =>
            match op.waitMatch? with
            | some (o', num) => if o' == o then Aff.nonnegOn num tQ tC else true
            | none => true
        chkSec 0 g.pre &&
        (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
        chkSec 2 g.post
    let prodMin : ℤ := if allWaitsGe0 then 1 else 0
    let wgMap0 := AS.buildWgWaitMap oBack 0
    let wgMap1 := AS.buildWgWaitMap oBack 1
    let wgMap2 := AS.buildWgWaitMap oBack 2
    let stMap0 := AS.buildStaticWaitMap oBack 0
    let stMap1 := AS.buildStaticWaitMap oBack 1
    let stMap2 := AS.buildStaticWaitMap oBack 2
    let allWaitsOk : Bool :=
      AS.groups.all fun g =>
        let hasO := g.hasStaticContrib o
        let hasBack := g.hasStaticContrib oBack
        let chkSec (sec : Nat) (wgMap stMap : BinMap (Nat × Nat × Aff × Nat)) (ops : List AffOp) : Bool :=
          let (tQ, tC) := g.secDom sec
          (ops.zipIdx).all fun (op, oi) =>
            match op.waitMatch? with
            | some (o', num) =>
              if o' == o then
                (hasO && g.hasLaterContrib sec oi ob.phases num o (num.add (Aff.const 1))) ||
                (Aff.nonnegOn (num.add (Aff.const 1)) tQ tC &&
                 ((hasBack && g.hasLaterContrib sec oi ob.phases num oBack (num.add (Aff.const (1 + delta)))) ||
                  AS.hasLaterContribViaWgMap wgMap g sec oi ob.phases num oBack (num.add (Aff.const (1 + delta))) ||
                  AS.hasLaterContribViaStaticMap stMap g sec oi ob.phases num oBack (num.add (Aff.const (1 + delta)))))
              else true
            | none => true
        chkSec 0 wgMap0 stMap0 g.pre &&
        (match g.loop? with | none => true | some lp => chkSec 1 wgMap1 stMap1 lp.body) &&
        chkSec 2 wgMap2 stMap2 g.post
    let prodOk : Bool :=
      if !anyWaitPingPong then true
      else
        match AS.groups[prodGrp]? with
        | none => false
        | some gProd =>
          !gProd.threads.isEmpty &&
          let prodSites (sec : Nat) (ops : List AffOp) :=
            let (tQ, tC) := gProd.secDom sec
            ops.zipIdx.filterMap fun (op, oi) =>
              match op.staticContribMatch? with
              | some (o', num) =>
                if o' == o && gProd.hasPriorWaitFrom prodMin sec oi num oBack (num.add (Aff.const delta))
                then some (sec, num, tQ, tC)
                else none
              | none => none
          let allProd := prodSites 0 gProd.pre ++
            (match gProd.loop? with | none => [] | some lp => prodSites 1 lp.body) ++
            prodSites 2 gProd.post
          checkSitesCover allProd prodMin ob.phases ob
    allContribsOk && midOk && allWaitsOk && prodOk
  | .ringPingPong hops prodGrp prodHopIdx =>
    match hops with
    | [] => false
    | (_, oFirst, dFirst) :: _ =>
      let milestones := ringMilestones 0 hops
      match milestones[prodHopIdx]? with
      | none => false
      | some (oProd, sProd) =>
        let allContribsOk : Bool :=
          AS.groups.all fun g =>
            let hasWaitO := g.hasStaticWait o
            let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
              (ops.zipIdx).all fun (op, oi) =>
                match op.staticContribMatch? with
                | some (o', num) =>
                  if o' == o then
                    (hasWaitO && g.hasPriorWaitFrom 1 sec oi num o (num.add (Aff.const (-1)))) ||
                    milestones.any fun (oM, sM) =>
                      g.hasPriorWaitFrom 1 sec oi num oM (num.add (Aff.const (sM - 1)))
                  else true
                | none => true
            chkSec 0 g.pre &&
            (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
            chkSec 2 g.post
        let strictLtPh : Bool :=
          AS.groups.all fun g =>
            let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
              let (tQ, tC) := g.secDom sec
              ops.all fun op =>
                match op.staticContribMatch? with
                | some (o', num) => if o' == o then Aff.ltOn num ob.phases tQ tC else true
                | none => true
            chkSec 0 g.pre &&
            (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
            chkSec 2 g.post
        let midBound : Aff := if strictLtPh then ob.phases else ob.phases.add (Aff.const 1)
        let midMaxK : Aff := if strictLtPh then ob.phases.add (Aff.const (-1)) else ob.phases
        let hopsOk : Bool := AS.checkRingHops ob midBound midMaxK o 0 hops
        let anyWaitRing : Bool :=
          AS.groups.any fun g =>
            let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
              (ops.zipIdx).any fun (op, oi) =>
                match op.waitMatch? with
                | some (o', num) =>
                  o' == o && !g.hasLaterContrib sec oi ob.phases num o (num.add (Aff.const 1))
                | none => false
            chkSec 0 g.pre ||
            (match g.loop? with | none => false | some lp => chkSec 1 lp.body) ||
            chkSec 2 g.post
        let allWaitsGe0 : Bool :=
          AS.groups.all fun g =>
            let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
              let (tQ, tC) := g.secDom sec
              ops.all fun op =>
                match op.waitMatch? with
                | some (o', num) => if o' == o then Aff.nonnegOn num tQ tC else true
                | none => true
            chkSec 0 g.pre &&
            (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
            chkSec 2 g.post
        let prodMin : ℤ := if allWaitsGe0 then 1 else 0
        let wgMap0 := AS.buildWgWaitMap oFirst 0
        let wgMap1 := AS.buildWgWaitMap oFirst 1
        let wgMap2 := AS.buildWgWaitMap oFirst 2
        let stMap0 := AS.buildStaticWaitMap oFirst 0
        let stMap1 := AS.buildStaticWaitMap oFirst 1
        let stMap2 := AS.buildStaticWaitMap oFirst 2
        let allWaitsOk : Bool :=
          AS.groups.all fun g =>
            let hasO := g.hasStaticContrib o
            let hasFirst := g.hasStaticContrib oFirst
            let chkSec (sec : Nat) (wgMap stMap : BinMap (Nat × Nat × Aff × Nat)) (ops : List AffOp) : Bool :=
              let (tQ, tC) := g.secDom sec
              (ops.zipIdx).all fun (op, oi) =>
                match op.waitMatch? with
                | some (o', num) =>
                  if o' == o then
                    (hasO && g.hasLaterContrib sec oi ob.phases num o (num.add (Aff.const 1))) ||
                    (Aff.nonnegOn num tQ tC &&
                     ((hasFirst && g.hasLaterContrib sec oi ob.phases num oFirst (num.add (Aff.const dFirst))) ||
                      AS.hasLaterContribViaWgMap wgMap g sec oi ob.phases num oFirst (num.add (Aff.const dFirst)) ||
                      AS.hasLaterContribViaStaticMap stMap g sec oi ob.phases num oFirst (num.add (Aff.const dFirst))))
                  else true
                | none => true
            chkSec 0 wgMap0 stMap0 g.pre &&
            (match g.loop? with | none => true | some lp => chkSec 1 wgMap1 stMap1 lp.body) &&
            chkSec 2 wgMap2 stMap2 g.post
        let prodOk : Bool :=
          if !anyWaitRing then true
          else
            match AS.groups[prodGrp]? with
            | none => false
            | some gProd =>
              !gProd.threads.isEmpty &&
              let prodSites (sec : Nat) (ops : List AffOp) :=
                let (tQ, tC) := gProd.secDom sec
                ops.zipIdx.filterMap fun (op, oi) =>
                  match op.staticContribMatch? with
                  | some (o', num) =>
                    if o' == o && gProd.hasPriorWaitFrom prodMin sec oi num oProd (num.add (Aff.const (sProd - 1)))
                    then some (sec, num, tQ, tC)
                    else none
                  | none => none
              let allProd := prodSites 0 gProd.pre ++
                (match gProd.loop? with | none => [] | some lp => prodSites 1 lp.body) ++
                prodSites 2 gProd.post
              checkSitesCover allProd prodMin ob.phases ob
        allContribsOk && hopsOk && allWaitsOk && prodOk

/-- Complete decidable check for `NoEarlyArrival` and `NoLapping`. -/
def AffSpec.checkOrderRules (AS : AffSpec) : Bool :=
  AS.objects.all (fun ob => AS.checkObjOrderRule ob)

/-- Helper: prove `xs.all p = true` from per-index checks `0 .. n - 1`, allowing large `decide +kernel`
goals to release their Lean kernel `whnf` cache between elements. -/
theorem list_all_of_idx {α : Type} {xs : List α} {p : α → Bool} {n : Nat}
    (hlen : xs.length = n)
    (h : ∀ i < n, (match xs[i]? with | some x => p x | none => true) = true) :
    xs.all p = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' := h i (hlen ▸ hi)
  rw [List.getElem?_eq_getElem hi] at hi'
  exact hi'

/-- Component-wise constructor for `AffSpec.checkAll = true` so large schedules can verify each
sub-check and object in separate `decide +kernel` theorems with bounded kernel memory. -/
def AffSpec.checkNoCircularWaitGrpProg (AS : AffSpec) : Bool :=
  AS.groups.all fun g =>
    let preOk := g.pre.all (fun op => Aff.nonnegOn op.rankOf 0 1) && checkOpsRankProg 0 1 g.pre
    let postOk := g.post.all (fun op => Aff.nonnegOn op.rankOf 0 1) && checkOpsRankProg 0 1 g.post
    let lpOk := match g.loop? with
      | none =>
        match g.pre.getLast?, g.post.head? with
        | some a, some b => Aff.ltQ a.rankOf b.rankOf
        | _, _ => true
      | some lp =>
        lp.body.all (fun op => Aff.nonnegOn op.rankOf lp.tQ lp.tC) &&
        checkOpsRankProg lp.tQ lp.tC lp.body &&
        (match g.pre.getLast?, lp.body.head? with
         | some a, some b => Aff.ltQ a.rankOf b.rankOf.atJ0
         | _, _ => true) &&
        (match lp.body.getLast?, lp.body.head? with
         | some a, some b => Aff.ltOn a.rankOf (b.rankOf.shiftJ 1) lp.tQ (lp.tC - 1)
         | _, _ => true) &&
        (match lp.body.getLast?, g.post.head? with
         | some a, some b =>
           let aLast : Aff := ⟨a.rankOf.aQ + a.rankOf.aJ * (lp.tQ : ℤ), 0,
                               a.rankOf.aC + a.rankOf.aJ * (lp.tC - 1)⟩
           Aff.ltQ aLast b.rankOf
         | _, _ => true)
    preOk && postOk && lpOk

def AffSpec.checkNoCircularWaitTail (AS : AffSpec) : Bool :=
  AS.objects.all (fun ob => ob.objId % 5 != 2 && ob.objId % 5 != 3) &&
  AS.staticContribSites.all (fun p => p.1 % 5 != 2 && p.1 % 5 != 3) &&
  AS.staticWaitSites.all (fun p => p.1 % 5 != 2 && p.1 % 5 != 3) &&
  AS.wgIssueSites.all (fun (_, rd, _, tQ, tC) => Aff.nonnegOn rd tQ tC) &&
  AS.wgWaitSites.all (fun (_, rd, _, tQ, tC) => Aff.nonnegOn rd tQ tC)

/-- Complete decidable check for ALL six DLF conditions (W, N, O, E, G1, G2). -/
def AffSpec.checkAll (AS : AffSpec) : Bool :=
  AS.checkPartition &&
  AS.checkWellNumbered &&
  AS.checkEnough &&
  AS.checkNoCircularWait &&
  AS.checkExactBody &&
  AS.checkOrderRules

theorem AffSpec.checkAll_of_split {AS : AffSpec}
    (hpart : AS.checkPartition = true)
    (hwn : AS.checkWellNumbered = true)
    (hen : AS.checkEnough = true)
    (hcs : AS.checkCopySlots = true)
    (hgrpProg : AS.checkNoCircularWaitGrpProg = true)
    (hstPairs : checkPhaseSitePairs AS.staticContribSites AS.staticWaitSites = true)
    (hwgPairs : checkPhaseSitePairs AS.wgIssueSites AS.wgWaitSites = true)
    (hncwTail : AS.checkNoCircularWaitTail = true)
    (hexObs : AS.objects.all (fun ob => AS.checkObjExact ob) = true)
    (hexSt : AS.staticContribSites.all (fun (o, _, _, _, _) => AS.objects.any (·.objId == o)) = true)
    (hexWg : AS.checkWgExact = true)
    (hordObs : AS.objects.all (fun ob => AS.checkObjOrderRule ob) = true) :
    AS.checkAll = true := by
  unfold AffSpec.checkAll AffSpec.checkNoCircularWait AffSpec.checkExactBody AffSpec.checkOrderRules
  unfold AffSpec.checkNoCircularWaitGrpProg at hgrpProg
  unfold AffSpec.checkNoCircularWaitTail at hncwTail
  simp only [Bool.and_eq_true] at hncwTail ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hncwTail
  exact ⟨⟨⟨⟨⟨hpart, hwn⟩, hen⟩, ⟨⟨⟨⟨⟨⟨⟨⟨hcs, hgrpProg⟩, hstPairs⟩, hwgPairs⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩⟩,
    ⟨⟨hexObs, hexSt⟩, hexWg⟩⟩, hordObs⟩

/-! ### Soundness of `AffSpec.checkOrderRules` -/

private theorem before_of_prog_lt {T : Nat} {M : SyncModel T} {P : SyncPlan T}
    {t : Fin T} {i1 i2 : Nat} (hlt : i1 < i2) (hbd : i2 < (M.prog t).length) :
    M.Before P (t, i1) (t, i2) := by
  intro ts hax
  induction i2 with
  | zero => omega
  | succ k ih =>
    by_cases h : i1 = k
    · subst h; exact hax (t, i1) (t, i1 + 1) (.prog hbd)
    · exact lt_trans (ih (by omega) (by omega)) (hax (t, k) (t, k + 1) (.prog hbd))

private theorem before_of_phase {T : Nat} {M : SyncModel T} {P : SyncPlan T}
    {a b : SyncEv T} {o : Nat}
    (ha : M.contribObj? a = some o) (hb : M.waitObj? b = some o) (hnum : P.num a = P.num b) :
    M.Before P a b :=
  fun ts hax => hax a b (.phase ha hb hnum)

private theorem before_trans {T : Nat} {M : SyncModel T} {P : SyncPlan T}
    {a b c : SyncEv T} (h1 : M.Before P a b) (h2 : M.Before P b c) : M.Before P a c :=
  fun ts hax => lt_trans (h1 ts hax) (h2 ts hax)

/-- Helper: given a CTA op at `(gi, t0, idx)` in `AS`, construct the corresponding `SyncEv`
and its `actAt` / `num` facts. -/
private theorem cta_ev_of_orig {AS : AffSpec} {q t0 gi idx : Nat} {g : AffGroup}
    {orig : AffOrigin} {act : SyncAct} {num : ℤ}
    (ht0 : t0 < AS.ntid)
    (hfind : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t0) = some (g, gi))
    (hget : (g.evalThreadOrig gi t0 q).1[idx]? = some (orig, act, num)) :
    ∃ (htFin : t0 < (AS.evalAllThreads q).size),
      let e : SyncEv (AS.evalAllThreads q).size := (⟨t0, htFin⟩, idx)
      idx < ((AS.toSyncModel q).prog e.1).length ∧
      (AS.toSyncModel q).actAt e = some act ∧
      (AS.toSyncPlan q).num e = num := by
  have hstrip := evalAllThreadsOrig_strip AS q
  have hsz : (AS.evalAllThreadsOrig q).size = (AS.evalAllThreads q).size := by
    rw [← hstrip, Array.size_map]
  have hcta := evalAllThreadsOrig_cta_get (AS := AS) (q := q) ht0 hfind
  have htO : t0 < (AS.evalAllThreadsOrig q).size := by
    by_contra hge; rw [Array.getElem?_eq_none (by omega)] at hcta; cases hcta
  have htFin : t0 < (AS.evalAllThreads q).size := by omega
  have hxsEq : (AS.evalAllThreads q)[t0]'htFin = (g.evalThreadOrig gi t0 q).1.map (·.2) := by
    have h1 := congrArg (fun arr => arr[t0]?) hstrip
    rw [Array.getElem?_map, hcta, Array.getElem?_eq_getElem htFin] at h1
    exact (Option.some.inj h1).symm
  refine ⟨htFin, ?_, ?_, ?_⟩
  · unfold AffSpec.toSyncModel; dsimp only
    rw [hxsEq, List.length_map, List.length_map]
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  · unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel; dsimp only
    rw [hxsEq, List.map_map, List.getElem?_map, hget]; rfl
  · unfold AffSpec.toSyncPlan; dsimp only
    rw [hxsEq, List.getElem?_map, hget]; rfl

/-- Helper: given a `tmaCopy` op at `(gi, t0, sec, j, oi)` in `AS`, construct its spawned `copyDone`
event `eDone` and prove `Before eLaunch eDone`. -/
private theorem copyDone_ev_of_tmaCopy {AS : AffSpec} {q t0 gi sec j oi idxL o sb ss byts : Nat}
    {g : AffGroup} {num r : Aff}
    (ht0 : t0 < AS.ntid)
    (hfind : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t0) = some (g, gi))
    (hsec : sec < 3)
    (h0 : sec = 0 → j = 0 ∧ g.pre[oi]? = some (.tmaCopy o sb ss byts num r))
    (h1 : sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧
      lp.body[oi]? = some (.tmaCopy o sb ss byts num r))
    (h2 : sec = 2 → j = 0 ∧ g.post[oi]? = some (.tmaCopy o sb ss byts num r))
    (hLget : (g.evalThreadOrig gi t0 q).1[idxL]? =
      some (if sec == 0 then AffOrigin.ctaPre gi t0 oi
            else if sec == 1 then AffOrigin.ctaLoop gi t0 j oi
            else AffOrigin.ctaPost gi t0 oi,
            .contrib (copyObjId (2 * (sb + t0 + ss * j))) 1, 0)) :
    ∃ (htFin : t0 < (AS.evalAllThreads q).size) (eDone : SyncEv (AS.evalAllThreads q).size),
      (AS.toSyncModel q).contribObj? eDone = some o ∧
      (AS.toSyncPlan q).num eDone = num.eval q j ∧
      (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨t0, htFin⟩, idxL) eDone := by
  obtain ⟨htFin, _, hactL, hnumL⟩ := cta_ev_of_orig ht0 hfind hLget
  have hcL : (AS.toSyncModel q).contribObj? (⟨t0, htFin⟩, idxL) = some (copyObjId (2 * (sb + t0 + ss * j))) := by
    simp [SyncModel.contribObj?, hactL]
  -- Show the copy thread `[(copyWait ...), (copyDone ...)]` is in `(g.evalThreadOrig gi t0 q).2`
  let cp : List (AffOrigin × SyncAct × ℤ) :=
    [(AffOrigin.copyWait gi t0 sec j oi, .waitParity (copyObjId (2 * (sb + t0 + ss * j))) 0, 0),
     (AffOrigin.copyDone gi t0 sec j oi, .contrib o byts, num.eval q j)]
  have hcpInOps : ∀ (ops : List AffOp), ops[oi]? = some (.tmaCopy o sb ss byts num r) →
      cp ∈ (evalAffOpsWithOrigin gi t0 q sec j ops).2 := by
    intro ops hop
    obtain ⟨hoiLt, hoiEq⟩ := List.getElem?_eq_some_iff.mp hop
    have hz : (.tmaCopy o sb ss byts num r, oi) ∈ ops.zipIdx := by
      have hk' : oi < ops.zipIdx.length := by simpa using hoiLt
      simpa [List.getElem_zipIdx, hoiEq] using List.getElem_mem hk'
    unfold evalAffOpsWithOrigin
    exact List.mem_filterMap.mpr ⟨_, hz, rfl⟩
  have hcpMem : cp ∈ (g.evalThreadOrig gi t0 q).2 := by
    unfold AffGroup.evalThreadOrig; dsimp only
    have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
    rcases hsec3 with rfl | rfl | rfl
    · obtain ⟨rfl, hop⟩ := h0 rfl
      exact List.mem_append_left _ (List.mem_append_left _ (hcpInOps g.pre hop))
    · obtain ⟨lp, hlp, hj, hop⟩ := h1 rfl
      apply List.mem_append_left; apply List.mem_append_right
      rw [hlp]; dsimp only
      rw [(foldl_append_orig_cta gi t0 q lp.body (lp.tQ * (q : ℤ) + lp.tC).toNat).2]
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hcpInOps lp.body hop⟩
    · obtain ⟨rfl, hop⟩ := h2 rfl
      exact List.mem_append_right _ (hcpInOps g.post hop)
  -- Locate `cp` inside `AS.evalAllThreadsOrig q`
  have hcpInArr : cp ∈ (AS.evalAllThreadsOrig q).toList := by
    unfold AffSpec.evalAllThreadsOrig
    rw [List.toList_toArray]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨(g.evalThreadOrig gi t0 q), ?_, hcpMem⟩
    apply List.mem_map.mpr
    exact ⟨t0, List.mem_range.mpr ht0, by rw [hfind]⟩
  obtain ⟨cIdx, hcIdxLt, hcIdxEq⟩ := List.getElem_of_mem hcpInArr
  have hstrip := evalAllThreadsOrig_strip AS q
  have hcIdxO : cIdx < (AS.evalAllThreadsOrig q).size := by simpa using hcIdxLt
  have hcIdxF : cIdx < (AS.evalAllThreads q).size := by rw [← hstrip, Array.size_map]; exact hcIdxO
  have hcpXs : (AS.evalAllThreads q)[cIdx]'hcIdxF = cp.map (·.2) := by
    have h1 := congrArg (fun arr => arr[cIdx]?) hstrip
    rw [Array.getElem?_map, Array.getElem?_eq_getElem hcIdxO, Array.getElem?_eq_getElem hcIdxF] at h1
    have hcEq : (AS.evalAllThreadsOrig q)[cIdx]'hcIdxO = cp := by
      simpa using hcIdxEq
    rw [hcEq] at h1
    exact (Option.some.inj h1).symm
  let eW : SyncEv (AS.evalAllThreads q).size := (⟨cIdx, hcIdxF⟩, 0)
  let eD : SyncEv (AS.evalAllThreads q).size := (⟨cIdx, hcIdxF⟩, 1)
  have hwW : (AS.toSyncModel q).waitObj? eW = some (copyObjId (2 * (sb + t0 + ss * j))) := by
    unfold SyncModel.waitObj? SyncModel.actAt SyncModel.act AffSpec.toSyncModel
    dsimp only [eW]; rw [hcpXs]; rfl
  have hnumW : (AS.toSyncPlan q).num eW = 0 := by
    unfold AffSpec.toSyncPlan; dsimp only [eW]; rw [hcpXs]; rfl
  have hcD : (AS.toSyncModel q).contribObj? eD = some o := by
    unfold SyncModel.contribObj? SyncModel.actAt SyncModel.act AffSpec.toSyncModel
    dsimp only [eD]; rw [hcpXs]; rfl
  have hnumD : (AS.toSyncPlan q).num eD = num.eval q j := by
    unfold AffSpec.toSyncPlan; dsimp only [eD]; rw [hcpXs]; rfl
  have hprogLen : 1 < ((AS.toSyncModel q).prog ⟨cIdx, hcIdxF⟩).length := by
    unfold AffSpec.toSyncModel; dsimp only; rw [hcpXs]; simp [cp]
  refine ⟨htFin, eD, hcD, hnumD, before_trans (before_of_phase hcL hwW (hnumL.trans hnumW.symm))
    (before_of_prog_lt (by omega) hprogLen)⟩

/-- Soundness of `AffGroup.hasPriorWaitFrom`: given a CTA index `idxY` at `(sec, j, oi)` with
`minVal ≤ numY.eval q j`, produces a preceding CTA wait event `eW` on `targetObj` at `targetNum.eval q j`. -/
private theorem hasPriorWaitFrom_sound {AS : AffSpec} {q t0 gi sec j oi idxY : Nat} {g : AffGroup}
    {minVal : ℤ} {numY targetNum : Aff} {targetObj : Nat}
    (hq : 1 ≤ q) (hpart : AS.checkPartition = true)
    (ht0 : t0 < AS.ntid)
    (hfind : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t0) = some (g, gi))
    (hsec : sec < 3)
    (hidxDef : idxY = if sec = 0 then oi
      else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oi
      else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi)
    (hsecDom : (sec = 0 → j = 0 ∧ oi < g.pre.length) ∧
      (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length) ∧
      (sec = 2 → j = 0 ∧ oi < g.post.length))
    (hmin : minVal ≤ numY.eval q j)
    (hchk : g.hasPriorWaitFrom minVal sec oi numY targetObj targetNum = true) :
    ∃ (htFin : t0 < (AS.evalAllThreads q).size) (idxW : Nat),
      idxW < idxY ∧
      idxY < ((AS.toSyncModel q).prog ⟨t0, htFin⟩).length ∧
      (AS.toSyncModel q).waitObj? (⟨t0, htFin⟩, idxW) = some targetObj ∧
      (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxW) = targetNum.eval q j := by
  have ⟨_, hgrpsP, _⟩ := checkPartition_spec hpart
  have hgMem : g ∈ AS.groups := by
    have hm := List.mem_of_find?_eq_some hfind
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
    have := (Prod.mk.inj hkz).1; rw [← this]; exact List.getElem_mem hk
  -- Compute CTA length of `g.evalThreadOrig gi t0 q`
  have hlenCTA : (g.evalThreadOrig gi t0 q).1.length =
      g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + g.post.length := by
    unfold AffGroup.evalThreadOrig; dsimp only
    rw [List.length_append, List.length_append]
    have hpreL : (evalAffOpsWithOrigin gi t0 q 0 0 g.pre).1.length = g.pre.length := by simp [evalAffOpsWithOrigin]
    have hpostL : (evalAffOpsWithOrigin gi t0 q 2 0 g.post).1.length = g.post.length := by simp [evalAffOpsWithOrigin]
    rw [hpreL, hpostL]
    cases hlp : g.loop? with
    | none => simp
    | some lp =>
      dsimp only
      rw [(foldl_append_orig_cta gi t0 q lp.body (lp.tQ * (q : ℤ) + lp.tC).toNat).1, List.length_flatMap]
      have hrep : (List.range (lp.tQ * (q : ℤ) + lp.tC).toNat).map
          (fun j => (evalAffOpsWithOrigin gi t0 q 1 j lp.body).1.length) =
          List.replicate (lp.tQ * (q : ℤ) + lp.tC).toNat lp.body.length := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp [evalAffOpsWithOrigin]
      rw [hrep, List.sum_replicate, smul_eq_mul]
  have hidxLtLen : idxY < (g.evalThreadOrig gi t0 q).1.length := by
    rw [hlenCTA, hidxDef]
    have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
    rcases hsec3 with rfl | rfl | rfl
    · obtain ⟨_, hoi⟩ := hsecDom.1 rfl; simp only [↓reduceIte]; omega
    · obtain ⟨lp, hlp, hj, hoi⟩ := hsecDom.2.1 rfl
      simp only [show (1 : Nat) ≠ 0 from by decide, ↓reduceIte, hlp]
      have h1 : (j + 1) * lp.body.length ≤ (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h1; omega
    · obtain ⟨_, hoi⟩ := hsecDom.2.2 rfl
      simp only [show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte]; omega
  -- Helper: build wait witness from a matched wait op at `(orig, act, num)` in CTA
  have mkWait : ∀ {idxW : Nat} {origW : AffOrigin} {opW : AffOp} {jW : Nat} {oW : Nat} {nW : Aff},
      idxW < idxY →
      (g.evalThreadOrig gi t0 q).1[idxW]? = some (origW, (opW.evalAct t0 q jW).1) →
      opW.waitMatch? = some (oW, nW) → oW = targetObj → nW.eval q jW = targetNum.eval q j →
      ∃ (htFin : t0 < (AS.evalAllThreads q).size) (idxW' : Nat),
        idxW' < idxY ∧ idxY < ((AS.toSyncModel q).prog ⟨t0, htFin⟩).length ∧
        (AS.toSyncModel q).waitObj? (⟨t0, htFin⟩, idxW') = some targetObj ∧
        (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxW') = targetNum.eval q j := by
    intro idxW origW opW jW oW nW hlt hgetW hwm hoEq hnEq
    obtain ⟨htFin, _, hactW, hnumW⟩ := cta_ev_of_orig ht0 hfind hgetW
    have hstrip := evalAllThreadsOrig_strip AS q
    have hcta := evalAllThreadsOrig_cta_get (AS := AS) (q := q) ht0 hfind
    have hxsEq : (AS.evalAllThreads q)[t0]'htFin = (g.evalThreadOrig gi t0 q).1.map (·.2) := by
      have h1 := congrArg (fun arr => arr[t0]?) hstrip
      rw [Array.getElem?_map, hcta, Array.getElem?_eq_getElem htFin] at h1
      exact (Option.some.inj h1).symm
    have hlenProg : ((AS.toSyncModel q).prog ⟨t0, htFin⟩).length = (g.evalThreadOrig gi t0 q).1.length := by
      unfold AffSpec.toSyncModel; dsimp only; rw [hxsEq, List.length_map, List.length_map]
    refine ⟨htFin, idxW, hlt, by rw [hlenProg]; exact hidxLtLen, ?_, ?_⟩
    · cases opW with
      | waitParity o' p' num' r' =>
        simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwm
        obtain ⟨rfl, rfl⟩ := hwm; subst hoEq
        simp [SyncModel.waitObj?, hactW, AffOp.evalAct]
      | waitRound o' num' r' =>
        simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwm
        obtain ⟨rfl, rfl⟩ := hwm; subst hoEq
        simp [SyncModel.waitObj?, hactW, AffOp.evalAct]
      | _ => simp [AffOp.waitMatch?] at hwm
    · cases opW with
      | waitParity o' p' num' r' =>
        simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwm
        obtain ⟨rfl, rfl⟩ := hwm; rw [hnumW]; simpa [AffOp.evalAct] using hnEq
      | waitRound o' num' r' =>
        simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwm
        obtain ⟨rfl, rfl⟩ := hwm; rw [hnumW]; simpa [AffOp.evalAct] using hnEq
      | _ => simp [AffOp.waitMatch?] at hwm
  unfold AffGroup.hasPriorWaitFrom at hchk
  have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
  rcases hsec3 with rfl | rfl | rfl
  · -- sec = 0 (pre)
    obtain ⟨rfl, hoiLt⟩ := hsecDom.1 rfl
    simp only [BEq.rfl, ↓reduceIte, Bool.or_eq_true] at hchk
    simp only [↓reduceIte] at hidxDef
    rcases hchk with hltM | hany
    · exfalso
      have hlt := Aff.ltQ_sound hltM hq
      have hc : (Aff.const minVal).eval q 0 = minVal := by simp [Aff.eval, Aff.const]
      rw [hc] at hlt; omega
    · obtain ⟨opW, hmTake, hokW⟩ := List.any_eq_true.mp hany
      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmTake
      have hkOi : k < oi := by rw [List.length_take] at hkLt; omega
      have hgetPre : g.pre[k]? = some opW := by
        rw [List.getElem?_eq_getElem (by omega)]
        rw [List.getElem_take] at hkEq; exact congrArg some hkEq
      cases hwm : opW.waitMatch? with
      | none => rw [hwm] at hokW; cases hokW
      | some p =>
        rcases p with ⟨oW, nW⟩; rw [hwm] at hokW
        simp only [Bool.and_eq_true, beq_iff_eq] at hokW
        exact mkWait (by omega) (evalThreadOrig_cta_pre hgetPre) hwm hokW.1 (Aff.eqQ_sound hokW.2 hq)
  · -- sec = 1 (loop)
    obtain ⟨lp, hlp, hjLt, hoiLt⟩ := hsecDom.2.1 rfl
    have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
    simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, BEq.rfl, ↓reduceIte, hlp,
      Bool.and_eq_true, Bool.or_eq_true] at hchk
    simp only [show (1 : Nat) ≠ 0 from by decide, ↓reduceIte, hlp] at hidxDef
    by_cases hj0 : j = 0
    · subst hj0
      rcases hchk.1 with (hltM | hanyTake) | hanyPre
      · exfalso
        have hlt := Aff.ltQ_sound hltM hq
        rw [Aff.eval_atJ0] at hlt
        have hc : (Aff.const minVal).eval q 0 = minVal := by simp [Aff.eval, Aff.const]
        rw [hc] at hlt; omega
      · obtain ⟨opW, hmTake, hokW⟩ := List.any_eq_true.mp hanyTake
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmTake
        have hkOi : k < oi := by rw [List.length_take] at hkLt; omega
        have hgetBd : lp.body[k]? = some opW := by
          rw [List.getElem?_eq_getElem (by omega)]; rw [List.getElem_take] at hkEq; exact congrArg some hkEq
        cases hwm : opW.waitMatch? with
        | none => rw [hwm] at hokW; cases hokW
        | some p =>
          rcases p with ⟨oW, nW⟩; rw [hwm] at hokW
          simp only [Bool.and_eq_true, beq_iff_eq] at hokW
          have heq := Aff.eqQ_sound hokW.2 hq
          rw [Aff.eval_atJ0, Aff.eval_atJ0] at heq
          exact mkWait (by omega) (evalThreadOrig_cta_loop hlp hjLt hgetBd) hwm hokW.1 heq
      · obtain ⟨opW, hmPre, hokW⟩ := List.any_eq_true.mp hanyPre
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmPre
        have hgetPre : g.pre[k]? = some opW := by rw [List.getElem?_eq_getElem hkLt, hkEq]
        cases hwm : opW.waitMatch? with
        | none => rw [hwm] at hokW; cases hokW
        | some p =>
          rcases p with ⟨oW, nW⟩; rw [hwm] at hokW
          simp only [Bool.and_eq_true, beq_iff_eq] at hokW
          have heq := Aff.eqQ_sound hokW.2 hq; rw [Aff.eval_atJ0] at heq
          exact mkWait (by omega) (evalThreadOrig_cta_pre hgetPre) hwm hokW.1 heq
    · -- j ≥ 1: set j' = j - 1
      set j' : Nat := j - 1
      have hjEq : j = j' + 1 := by omega
      have hj'Z : (j' : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + (lp.tC - 1) := by omega
      rcases hchk.2 with (hltM | hanyTake) | hanyPrev
      · exfalso
        have hlt := Aff.ltOn_sound hltM hq hj'Z
        rw [Aff.eval_shiftJ] at hlt
        have hev : numY.aQ * (q : ℤ) + numY.aJ * ((j' : ℤ) + 1) + numY.aC = numY.eval q j := by
          unfold Aff.eval; rw [hjEq]; push_cast; ring
        rw [hev] at hlt
        have hc : (Aff.const minVal).eval q j' = minVal := by simp [Aff.eval, Aff.const]
        rw [hc] at hlt; omega
      · obtain ⟨opW, hmTake, hokW⟩ := List.any_eq_true.mp hanyTake
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmTake
        have hkOi : k < oi := by rw [List.length_take] at hkLt; omega
        have hgetBd : lp.body[k]? = some opW := by
          rw [List.getElem?_eq_getElem (by omega)]; rw [List.getElem_take] at hkEq; exact congrArg some hkEq
        cases hwm : opW.waitMatch? with
        | none => rw [hwm] at hokW; cases hokW
        | some p =>
          rcases p with ⟨oW, nW⟩; rw [hwm] at hokW
          simp only [Bool.and_eq_true, beq_iff_eq] at hokW
          have heq := Aff.eqOn_sound hokW.2 hq hj'Z
          rw [Aff.eval_shiftJ, Aff.eval_shiftJ] at heq
          have heq' : nW.eval q j = targetNum.eval q j := by
            unfold Aff.eval; rw [hjEq]; push_cast; linarith
          exact mkWait (by omega) (evalThreadOrig_cta_loop hlp hjLt hgetBd) hwm hokW.1 heq'
      · obtain ⟨opW, hmBd, hokW⟩ := List.any_eq_true.mp hanyPrev
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmBd
        have hgetBd : lp.body[k]? = some opW := by rw [List.getElem?_eq_getElem hkLt, hkEq]
        cases hwm : opW.waitMatch? with
        | none => rw [hwm] at hokW; cases hokW
        | some p =>
          rcases p with ⟨oW, nW⟩; rw [hwm] at hokW
          simp only [Bool.and_eq_true, beq_iff_eq] at hokW
          have heq := Aff.eqOn_sound hokW.2 hq hj'Z
          rw [Aff.eval_shiftJ] at heq
          have heq' : nW.eval q j' = targetNum.eval q j := by
            unfold Aff.eval at heq ⊢; rw [hjEq]; push_cast; linarith
          have hltIdx : g.pre.length + j' * lp.body.length + k < idxY := by
            rw [hidxDef, hjEq, Nat.succ_mul]; omega
          exact mkWait hltIdx (evalThreadOrig_cta_loop hlp (by omega) hgetBd) hwm hokW.1 heq'
  · -- sec = 2 (post)
    obtain ⟨rfl, hoiLt⟩ := hsecDom.2.2 rfl
    simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, Bool.or_eq_true] at hchk
    simp only [show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte] at hidxDef
    rcases hchk with ((hltM | hanyTake) | hanyLp) | hanyPre
    · exfalso
      have hlt := Aff.ltQ_sound hltM hq
      have hc : (Aff.const minVal).eval q 0 = minVal := by simp [Aff.eval, Aff.const]
      rw [hc] at hlt; omega
    · obtain ⟨opW, hmTake, hokW⟩ := List.any_eq_true.mp hanyTake
      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmTake
      have hkOi : k < oi := by rw [List.length_take] at hkLt; omega
      have hgetPost : g.post[k]? = some opW := by
        rw [List.getElem?_eq_getElem (by omega)]; rw [List.getElem_take] at hkEq; exact congrArg some hkEq
      cases hwm : opW.waitMatch? with
      | none => rw [hwm] at hokW; cases hokW
      | some p =>
        rcases p with ⟨oW, nW⟩; rw [hwm] at hokW
        simp only [Bool.and_eq_true, beq_iff_eq] at hokW
        exact mkWait (by omega) (evalThreadOrig_cta_post hgetPost) hwm hokW.1 (Aff.eqQ_sound hokW.2 hq)
    · cases hlp : g.loop? with
      | none => rw [hlp] at hanyLp; cases hanyLp
      | some lp =>
        rw [hlp] at hanyLp hidxDef
        have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
        simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
        obtain ⟨opW, hmBd, hokW⟩ := List.any_eq_true.mp hanyLp
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmBd
        have hgetBd : lp.body[k]? = some opW := by rw [List.getElem?_eq_getElem hkLt, hkEq]
        cases hwm : opW.waitMatch? with
        | none => rw [hwm] at hokW; cases hokW
        | some p =>
          rcases p with ⟨oW, nW⟩; rw [hwm] at hokW
          simp only [Bool.and_eq_true, beq_iff_eq] at hokW
          set jLast := (lp.tQ * (q : ℤ) + lp.tC).toNat - 1
          have heq := Aff.eqQ_sound hokW.2 hq
          rw [Aff.eval_atLast nW lp hTpos] at heq
          have hltIdx : g.pre.length + jLast * lp.body.length + k < idxY := by
            have hmul : (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length = jLast * lp.body.length + lp.body.length := by
              rw [show (lp.tQ * (q : ℤ) + lp.tC).toNat = jLast + 1 by omega, Nat.succ_mul]
            rw [hidxDef]; dsimp only; rw [hmul]; omega
          exact mkWait hltIdx (evalThreadOrig_cta_loop hlp (by omega) hgetBd) hwm hokW.1 heq
    · obtain ⟨opW, hmPre, hokW⟩ := List.any_eq_true.mp hanyPre
      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmPre
      have hgetPre : g.pre[k]? = some opW := by rw [List.getElem?_eq_getElem hkLt, hkEq]
      cases hwm : opW.waitMatch? with
      | none => rw [hwm] at hokW; cases hokW
      | some p =>
        rcases p with ⟨oW, nW⟩; rw [hwm] at hokW
        simp only [Bool.and_eq_true, beq_iff_eq] at hokW
        exact mkWait (by omega) (evalThreadOrig_cta_pre hgetPre) hwm hokW.1 (Aff.eqQ_sound hokW.2 hq)

/-- Soundness of `AffGroup.hasLaterContrib`: given a CTA wait index `idxW` at `(sec, j, oi)` with
`numW.eval q j + 1 < boundPh.eval q 0` (and `boundPh.aJ = 0`), produces a later contrib event `eC`
(either CTA `contrib` or `copyDone` of a later CTA `tmaCopy`) on `targetObj` at `targetNum.eval q j`
satisfying `Before (t0, idxW) eC`. -/
private theorem hasLaterContrib_sound {AS : AffSpec} {q t0 gi sec j oi idxW : Nat} {g : AffGroup}
    {boundPh numW targetNum : Aff} {targetObj : Nat}
    (hq : 1 ≤ q) (hpart : AS.checkPartition = true) (hbdAJ0 : boundPh.aJ = 0)
    (ht0 : t0 < AS.ntid)
    (hfind : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t0) = some (g, gi))
    (hsec : sec < 3)
    (hidxDef : idxW = if sec = 0 then oi
      else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oi
      else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi)
    (hsecDom : (sec = 0 → j = 0 ∧ oi < g.pre.length) ∧
      (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length) ∧
      (sec = 2 → j = 0 ∧ oi < g.post.length))
    (hbound : numW.eval q j + 1 < boundPh.eval q 0)
    (hchk : g.hasLaterContrib sec oi boundPh numW targetObj targetNum = true) :
    ∃ (htFin : t0 < (AS.evalAllThreads q).size) (eC : SyncEv (AS.evalAllThreads q).size),
      (AS.toSyncModel q).contribObj? eC = some targetObj ∧
      (AS.toSyncPlan q).num eC = targetNum.eval q j ∧
      (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨t0, htFin⟩, idxW) eC := by
  have ⟨_, hgrpsP, _⟩ := checkPartition_spec hpart
  have hgMem : g ∈ AS.groups := by
    have hm := List.mem_of_find?_eq_some hfind
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
    have := (Prod.mk.inj hkz).1; rw [← this]; exact List.getElem_mem hk
  -- Helper: from a CTA static contrib op at `(secC, jC, oiC, idxC)` with `idxW < idxC`, build `eC` & `Before`!
  have mkContrib : ∀ {secC jC oiC idxC : Nat} {opC : AffOp} {oC : Nat} {nC : Aff},
      idxW < idxC → secC < 3 →
      (secC = 0 → jC = 0 ∧ g.pre[oiC]? = some opC) →
      (secC = 1 → ∃ lp, g.loop? = some lp ∧ jC < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ lp.body[oiC]? = some opC) →
      (secC = 2 → jC = 0 ∧ g.post[oiC]? = some opC) →
      (g.evalThreadOrig gi t0 q).1[idxC]? =
        some (if secC == 0 then AffOrigin.ctaPre gi t0 oiC
              else if secC == 1 then AffOrigin.ctaLoop gi t0 jC oiC
              else AffOrigin.ctaPost gi t0 oiC, (opC.evalAct t0 q jC).1) →
      opC.staticContribMatch? = some (oC, nC) → oC = targetObj → nC.eval q jC = targetNum.eval q j →
      ∃ (htFin : t0 < (AS.evalAllThreads q).size) (eC : SyncEv (AS.evalAllThreads q).size),
        (AS.toSyncModel q).contribObj? eC = some targetObj ∧
        (AS.toSyncPlan q).num eC = targetNum.eval q j ∧
        (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨t0, htFin⟩, idxW) eC := by
    intro secC jC oiC idxC opC oC nC hlt hsc h0c h1c h2c hgetC hcm hoEq hnEq
    cases opC with
    | contrib o' amt' num' r' =>
      simp only [AffOp.staticContribMatch?, Option.some.injEq, Prod.mk.injEq] at hcm
      obtain ⟨rfl, rfl⟩ := hcm; subst hoEq
      obtain ⟨htFin, hlenC, hactC, hnumC⟩ := cta_ev_of_orig ht0 hfind hgetC
      refine ⟨htFin, (⟨t0, htFin⟩, idxC), ?_, ?_, before_of_prog_lt hlt hlenC⟩
      · simp [SyncModel.contribObj?, hactC, AffOp.evalAct]
      · rw [hnumC]; simpa [AffOp.evalAct] using hnEq
    | tmaCopy o' sb ss byts num' r' =>
      simp only [AffOp.staticContribMatch?, Option.some.injEq, Prod.mk.injEq] at hcm
      obtain ⟨rfl, rfl⟩ := hcm; subst hoEq
      obtain ⟨htFin, hlenL, _, _⟩ := cta_ev_of_orig ht0 hfind hgetC
      obtain ⟨htFin', eDone, hcD, hnumD, hbefD⟩ := copyDone_ev_of_tmaCopy ht0 hfind hsc h0c h1c h2c
        (by simpa [AffOp.evalAct] using hgetC)
      refine ⟨htFin, eDone, hcD, hnumD.trans hnEq,
        before_trans (before_of_prog_lt hlt hlenL) (by simpa using hbefD)⟩
    | _ => simp [AffOp.staticContribMatch?] at hcm
  have hbdEval : ∀ j0 : Nat, boundPh.eval q j0 = boundPh.eval q 0 := by intro j0; simp [Aff.eval, hbdAJ0]
  unfold AffGroup.hasLaterContrib at hchk
  have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
  rcases hsec3 with rfl | rfl | rfl
  · -- sec = 0 (pre)
    obtain ⟨rfl, hoiLt⟩ := hsecDom.1 rfl
    simp only [BEq.rfl, ↓reduceIte, Bool.or_eq_true] at hchk
    simp only [↓reduceIte] at hidxDef
    rcases hchk with ((hleB | hanyDrop) | hanyLp) | hanyPost
    · exfalso
      have hle := Aff.leQ_sound hleB hq; rw [Aff.eval_add] at hle
      have hc : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
      rw [hc] at hle; omega
    · obtain ⟨opC, hmDrop, hokC⟩ := List.any_eq_true.mp hanyDrop
      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmDrop
      have hk' : oi + 1 + k < g.pre.length := by rw [List.length_drop] at hkLt; omega
      have hgetPre : g.pre[oi + 1 + k]? = some opC := by
        rw [List.getElem?_eq_getElem hk']; rw [List.getElem_drop] at hkEq; exact congrArg some hkEq
      cases hcm : opC.staticContribMatch? with
      | none => rw [hcm] at hokC; cases hokC
      | some p =>
        rcases p with ⟨oC, nC⟩; rw [hcm] at hokC
        simp only [Bool.and_eq_true, beq_iff_eq] at hokC
        exact mkContrib (secC := 0) (jC := 0) (oiC := oi + 1 + k) (idxC := oi + 1 + k) (by omega) (by omega)
          (fun _ => ⟨rfl, hgetPre⟩) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
          (by simpa using evalThreadOrig_cta_pre hgetPre) hcm hokC.1 (Aff.eqQ_sound hokC.2 hq)
    · cases hlp : g.loop? with
      | none => rw [hlp] at hanyLp; cases hanyLp
      | some lp =>
        rw [hlp] at hanyLp
        have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
        simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
        obtain ⟨opC, hmBd, hokC⟩ := List.any_eq_true.mp hanyLp
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmBd
        have hgetBd : lp.body[k]? = some opC := by rw [List.getElem?_eq_getElem hkLt, hkEq]
        cases hcm : opC.staticContribMatch? with
        | none => rw [hcm] at hokC; cases hokC
        | some p =>
          rcases p with ⟨oC, nC⟩; rw [hcm] at hokC
          simp only [Bool.and_eq_true, beq_iff_eq] at hokC
          have heq := Aff.eqQ_sound hokC.2 hq; rw [Aff.eval_atJ0] at heq
          have h0lt : 0 < (lp.tQ * (q : ℤ) + lp.tC).toNat := by omega
          exact mkContrib (secC := 1) (jC := 0) (oiC := k) (idxC := g.pre.length + 0 * lp.body.length + k)
            (by omega) (by omega) (fun h => absurd h (by omega)) (fun _ => ⟨lp, hlp, h0lt, hgetBd⟩)
            (fun h => absurd h (by omega)) (by simpa using evalThreadOrig_cta_loop hlp h0lt hgetBd)
            hcm hokC.1 heq
    · obtain ⟨opC, hmPost, hokC⟩ := List.any_eq_true.mp hanyPost
      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmPost
      have hgetPost : g.post[k]? = some opC := by rw [List.getElem?_eq_getElem hkLt, hkEq]
      cases hcm : opC.staticContribMatch? with
      | none => rw [hcm] at hokC; cases hokC
      | some p =>
        rcases p with ⟨oC, nC⟩; rw [hcm] at hokC
        simp only [Bool.and_eq_true, beq_iff_eq] at hokC
        exact mkContrib (secC := 2) (jC := 0) (oiC := k)
          (idxC := g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + k)
          (by omega) (by omega) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
          (fun _ => ⟨rfl, hgetPost⟩) (by simpa using evalThreadOrig_cta_post hgetPost)
          hcm hokC.1 (Aff.eqQ_sound hokC.2 hq)
  · -- sec = 1 (loop)
    obtain ⟨lp, hlp, hjLt, hoiLt⟩ := hsecDom.2.1 rfl
    have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
    simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, BEq.rfl, ↓reduceIte, hlp,
      Bool.and_eq_true, Bool.or_eq_true] at hchk
    simp only [show (1 : Nat) ≠ 0 from by decide, ↓reduceIte, hlp] at hidxDef
    set nT := (lp.tQ * (q : ℤ) + lp.tC).toNat
    by_cases hlast : j + 1 < nT
    · -- Not last iteration (`j < nT - 1`)
      have hjZ1 : (j : ℤ) < (lp.tQ : ℤ) * (q : ℤ) + (lp.tC - 1) := by dsimp only [nT] at hlast; omega
      rcases hchk.1 with (hleB | hanyDrop) | hanyNext
      · exfalso
        have hle := Aff.leOn_sound hleB hq hjZ1
        rw [hbdEval, Aff.eval_add] at hle
        have hc : (Aff.const 1).eval q j = 1 := by simp [Aff.eval, Aff.const]
        rw [hc] at hle; omega
      · obtain ⟨opC, hmDrop, hokC⟩ := List.any_eq_true.mp hanyDrop
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmDrop
        have hk' : oi + 1 + k < lp.body.length := by rw [List.length_drop] at hkLt; omega
        have hgetBd : lp.body[oi + 1 + k]? = some opC := by
          rw [List.getElem?_eq_getElem hk']; rw [List.getElem_drop] at hkEq; exact congrArg some hkEq
        cases hcm : opC.staticContribMatch? with
        | none => rw [hcm] at hokC; cases hokC
        | some p =>
          rcases p with ⟨oC, nC⟩; rw [hcm] at hokC
          simp only [Bool.and_eq_true, beq_iff_eq] at hokC
          exact mkContrib (secC := 1) (jC := j) (oiC := oi + 1 + k) (idxC := g.pre.length + j * lp.body.length + (oi + 1 + k))
            (by omega) (by omega) (fun h => absurd h (by omega)) (fun _ => ⟨lp, hlp, hjLt, hgetBd⟩)
            (fun h => absurd h (by omega)) (by simpa using evalThreadOrig_cta_loop hlp hjLt hgetBd)
            hcm hokC.1 (Aff.eqOn_sound hokC.2 hq hjZ1)
      · obtain ⟨opC, hmBd, hokC⟩ := List.any_eq_true.mp hanyNext
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmBd
        have hgetBd : lp.body[k]? = some opC := by rw [List.getElem?_eq_getElem hkLt, hkEq]
        cases hcm : opC.staticContribMatch? with
        | none => rw [hcm] at hokC; cases hokC
        | some p =>
          rcases p with ⟨oC, nC⟩; rw [hcm] at hokC
          simp only [Bool.and_eq_true, beq_iff_eq] at hokC
          have heq := Aff.eqOn_sound hokC.2 hq hjZ1
          rw [Aff.eval_shiftJ] at heq
          have heq' : nC.eval q (j + 1) = targetNum.eval q j := by
            unfold Aff.eval at heq ⊢; push_cast; linarith
          have hltIdx : idxW < g.pre.length + (j + 1) * lp.body.length + k := by
            rw [hidxDef, Nat.succ_mul]; omega
          exact mkContrib (secC := 1) (jC := j + 1) (oiC := k) (idxC := g.pre.length + (j + 1) * lp.body.length + k)
            hltIdx (by omega) (fun h => absurd h (by omega)) (fun _ => ⟨lp, hlp, hlast, hgetBd⟩)
            (fun h => absurd h (by omega)) (by simpa using evalThreadOrig_cta_loop hlp hlast hgetBd)
            hcm hokC.1 heq'
    · -- Last iteration (`j = nT - 1`)
      have hjEqLast : j = nT - 1 := by omega
      rcases hchk.2 with (hleB | hanyDrop) | hanyPost
      · exfalso
        have hle := Aff.leQ_sound hleB hq
        rw [Aff.eval_add, Aff.eval_atLast numW lp hTpos] at hle
        have : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
        rw [this, ← hjEqLast] at hle; omega
      · obtain ⟨opC, hmDrop, hokC⟩ := List.any_eq_true.mp hanyDrop
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmDrop
        have hk' : oi + 1 + k < lp.body.length := by rw [List.length_drop] at hkLt; omega
        have hgetBd : lp.body[oi + 1 + k]? = some opC := by
          rw [List.getElem?_eq_getElem hk']; rw [List.getElem_drop] at hkEq; exact congrArg some hkEq
        cases hcm : opC.staticContribMatch? with
        | none => rw [hcm] at hokC; cases hokC
        | some p =>
          rcases p with ⟨oC, nC⟩; rw [hcm] at hokC
          simp only [Bool.and_eq_true, beq_iff_eq] at hokC
          have heq := Aff.eqQ_sound hokC.2 hq
          rw [Aff.eval_atLast nC lp hTpos, Aff.eval_atLast targetNum lp hTpos, ← hjEqLast] at heq
          exact mkContrib (secC := 1) (jC := j) (oiC := oi + 1 + k) (idxC := g.pre.length + j * lp.body.length + (oi + 1 + k))
            (by omega) (by omega) (fun h => absurd h (by omega)) (fun _ => ⟨lp, hlp, hjLt, hgetBd⟩)
            (fun h => absurd h (by omega)) (by simpa using evalThreadOrig_cta_loop hlp hjLt hgetBd)
            hcm hokC.1 heq
      · obtain ⟨opC, hmPost, hokC⟩ := List.any_eq_true.mp hanyPost
        obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmPost
        have hgetPost : g.post[k]? = some opC := by rw [List.getElem?_eq_getElem hkLt, hkEq]
        cases hcm : opC.staticContribMatch? with
        | none => rw [hcm] at hokC; cases hokC
        | some p =>
          rcases p with ⟨oC, nC⟩; rw [hcm] at hokC
          simp only [Bool.and_eq_true, beq_iff_eq] at hokC
          have heq := Aff.eqQ_sound hokC.2 hq
          rw [Aff.eval_atLast targetNum lp hTpos, ← hjEqLast] at heq
          have hltIdx : idxW < g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + k := by
            rw [hlp, hidxDef]; dsimp only
            have hmul : nT * lp.body.length = j * lp.body.length + lp.body.length := by
              rw [show nT = j + 1 by omega, Nat.succ_mul]
            dsimp only [nT] at hmul; rw [hmul]; omega
          exact mkContrib (secC := 2) (jC := 0) (oiC := k)
            (idxC := g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + k)
            hltIdx (by omega) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
            (fun _ => ⟨rfl, hgetPost⟩) (by simpa using evalThreadOrig_cta_post hgetPost)
            hcm hokC.1 heq
  · -- sec = 2 (post)
    obtain ⟨rfl, hoiLt⟩ := hsecDom.2.2 rfl
    simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, Bool.or_eq_true] at hchk
    simp only [show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte] at hidxDef
    rcases hchk with hleB | hanyDrop
    · exfalso
      have hle := Aff.leQ_sound hleB hq; rw [Aff.eval_add] at hle
      have hc : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
      rw [hc] at hle; omega
    · obtain ⟨opC, hmDrop, hokC⟩ := List.any_eq_true.mp hanyDrop
      obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmDrop
      have hk' : oi + 1 + k < g.post.length := by rw [List.length_drop] at hkLt; omega
      have hgetPost : g.post[oi + 1 + k]? = some opC := by
        rw [List.getElem?_eq_getElem hk']; rw [List.getElem_drop] at hkEq; exact congrArg some hkEq
      cases hcm : opC.staticContribMatch? with
      | none => rw [hcm] at hokC; cases hokC
      | some p =>
        rcases p with ⟨oC, nC⟩; rw [hcm] at hokC
        simp only [Bool.and_eq_true, beq_iff_eq] at hokC
        exact mkContrib (secC := 2) (jC := 0) (oiC := oi + 1 + k)
          (idxC := g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + (oi + 1 + k))
          (by omega) (by omega) (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
          (fun _ => ⟨rfl, hgetPost⟩) (by simpa using evalThreadOrig_cta_post hgetPost)
          hcm hokC.1 (Aff.eqQ_sound hokC.2 hq)

/-- Soundness of `checkSitesCover`: for any `K : ℤ` with `0 ≤ K`, `minK ≤ K`, `K < ob.phases(q, 0)`,
and `K < maxK(q, 0)`, produces a matching `(sec, num, tQ, tC) ∈ sites` and `j < (tQ * q + tC).toNat`
(with `j = 0` if `sec ≠ 1`) such that `num.eval q j = K`. -/
private theorem checkSitesCover_sound {sites : List (Nat × Aff × Nat × ℤ)} {minK : ℤ} {maxK : Aff} {ob : AffObj}
    {q : Nat} (hq : 1 ≤ q)
    (hstepPos : 0 < ob.stepM) (hhead0 : ob.cuts.head? = some (Aff.const 0))
    (hlastPh : ob.cuts.getLast? = some ob.phases)
    (hcov : checkSitesCover sites minK maxK ob = true)
    (hTripPos : ∀ sec num tQ tC, (sec, num, tQ, tC) ∈ sites → sec = 1 → 1 ≤ (tQ : ℤ) * (q : ℤ) + tC)
    {K : ℤ} (hKnn : 0 ≤ K) (hKmin : minK ≤ K) (hKlt : K < ob.phases.eval q 0)
    (hKltMax : K < maxK.eval q 0) :
    ∃ (sec : Nat) (num : Aff) (tQ : Nat) (tC : ℤ) (j : Nat), (sec, num, tQ, tC) ∈ sites ∧
      (sec = 1 → j < (tQ * (q : ℤ) + tC).toNat) ∧
      (sec ≠ 1 → j = 0) ∧
      num.eval q j = K := by
  unfold checkSitesCover at hcov
  simp only [Bool.and_eq_true] at hcov
  obtain ⟨hsitesOk, hintOk⟩ := hcov
  have h0le : (Aff.const 0).eval q 0 ≤ K := by simp [Aff.eval, Aff.const]; omega
  obtain ⟨cLo, cHi, hpairMem, hcLoLe, hKltHi⟩ := mem_adjPairs_interval hhead0 hlastPh h0le hKlt
  have hpairOk := List.all_eq_true.mp hintOk (cLo, cHi) hpairMem
  have hnotSkip : (Aff.leQ cHi (Aff.const minK) || Aff.leQ maxK cLo) = false := by
    have h1 : Aff.leQ cHi (Aff.const minK) = false := by
      cases h : Aff.leQ cHi (Aff.const minK) with
      | false => rfl
      | true =>
        have hle := Aff.leQ_sound h hq
        have hc : (Aff.const minK).eval q 0 = minK := by simp [Aff.eval, Aff.const]
        rw [hc] at hle; omega
    have h2 : Aff.leQ maxK cLo = false := by
      cases h : Aff.leQ maxK cLo with
      | false => rfl
      | true =>
        have hle := Aff.leQ_sound h hq; omega
    simp [h1, h2]
  rw [hnotSkip] at hpairOk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hpairOk
  set rem : Nat := K.toNat % ob.stepM
  have hKZ : (K.toNat : ℤ) = K := Int.toNat_of_nonneg hKnn
  have hremLt : rem < ob.stepM := Nat.mod_lt _ hstepPos
  have hnotEmpty : intervalEmptyAtRem cLo cHi ob.stepM rem = false := by
    unfold intervalEmptyAtRem
    have h1 : Aff.leQ cHi cLo = false := by
      cases h : Aff.leQ cHi cLo with
      | false => rfl
      | true => have := Aff.leQ_sound h hq; omega
    rw [h1, Bool.false_or]
    cases h2 : (cHi == cLo.add (Aff.const 1)) with
    | false => simp
    | true =>
      cases h3 : (cLo.aQ % (ob.stepM : ℤ) == 0) with
      | false => simp
      | true =>
        have hhiEq : cHi = cLo.add (Aff.const 1) := beq_iff_eq.mp h2
        have hKeq : K = cLo.eval q 0 := by
          have : cHi.eval q 0 = cLo.eval q 0 + 1 := by
            rw [hhiEq, Aff.eval_add]; simp [Aff.eval, Aff.const]
          omega
        have haQ0 : cLo.aQ % (ob.stepM : ℤ) = 0 := beq_iff_eq.mp h3
        have hmodEq : cLo.aC % (ob.stepM : ℤ) = (rem : ℤ) := by
          have hremZ : (rem : ℤ) = K % (ob.stepM : ℤ) := by
            have : (rem : ℤ) = (K.toNat : ℤ) % (ob.stepM : ℤ) := by simp [rem]
            rw [this, hKZ]
          rw [hremZ, hKeq]
          unfold Aff.eval; simp only [Nat.cast_zero, mul_zero, add_zero]
          rw [Int.add_emod, Int.mul_emod, haQ0, zero_mul, Int.zero_emod, zero_add, Int.emod_emod]
        simp [hmodEq]
  have hremOk := checkIntervalRems_sound hstepPos hpairOk.2 hremLt hnotEmpty
  obtain ⟨⟨sec, num, tQ, tC⟩, hsMem, hcls1⟩ := List.any_eq_true.mp hremOk
  have hsOk := List.all_eq_true.mp hsitesOk (sec, num, tQ, tC) hsMem
  rw [classifySiteOnInterval_eq_flat] at hcls1
  dsimp only at hcls1
  set hiA : Aff := if sec == 1 then ⟨num.atJ0.aQ + num.aJ * ↑tQ, 0, num.atJ0.aC + num.aJ * tC⟩
                   else num.atJ0.add (Aff.const 1)
  set stepA : ℤ := if sec == 1 then num.aJ else 1
  set modMissA : Bool := stepA > 1 && num.atJ0.aQ % stepA == 0 && ((rem : ℤ) % stepA != num.atJ0.aC % stepA)
  set modHitA : Bool := stepA == 1 || (num.atJ0.aQ % stepA == 0 && (rem : ℤ) % stepA == num.atJ0.aC % stepA)
  by_cases hmiss : (hiA.leQ cLo || cHi.leQ num.atJ0 || modMissA) = true
  · rw [if_pos hmiss] at hcls1; cases hcls1
  · rw [if_neg hmiss] at hcls1
    by_cases hhit : (num.atJ0.leQ cLo && cHi.leQ hiA && modHitA) = true
    · simp only [modHitA, stepA, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hhit
      obtain ⟨⟨hloLe, hhiGe⟩, hmodH⟩ := hhit
      have h1 := Aff.leQ_sound hloLe hq
      have h2 := Aff.leQ_sound hhiGe hq
      dsimp only [hiA] at h2
      by_cases hs1 : sec = 1
      · subst hs1
        simp only [BEq.rfl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsOk h2 hmodH
        have haJPos : 0 < num.aJ := hsOk.1.1
        have hdvd : (ob.stepM : ℤ) % num.aJ = 0 := hsOk.1.2
        have hT1 := hTripPos 1 num tQ tC hsMem rfl
        have hhiEval : (⟨num.atJ0.aQ + num.aJ * ↑tQ, 0, num.atJ0.aC + num.aJ * tC⟩ : Aff).eval q 0 =
            num.atJ0.eval q 0 + num.aJ * ((tQ * (q : ℤ) + tC).toNat : ℤ) := by
          have htoNat : ((tQ * (q : ℤ) + tC).toNat : ℤ) = (tQ : ℤ) * (q : ℤ) + tC := by omega
          rw [htoNat]; simp [Aff.eval, Aff.atJ0]; ring
        rw [hhiEval] at h2
        have hmod0 : (K - num.atJ0.eval q 0) % num.aJ = 0 := by
          rcases hmodH with hst1 | ⟨haQ0, hremEq⟩
          · rw [hst1]; exact Int.emod_one _
          · have hdiv : num.aJ ∣ (ob.stepM : ℤ) := Int.dvd_of_emod_eq_zero hdvd
            have hKmod : K % num.aJ = (rem : ℤ) % num.aJ := by
              have hremZ : (rem : ℤ) = K % (ob.stepM : ℤ) := by
                have : (rem : ℤ) = (K.toNat : ℤ) % (ob.stepM : ℤ) := by simp [rem]
                rw [this, hKZ]
              rw [hremZ]; exact (Int.emod_emod_of_dvd K hdiv).symm
            have hloMod : num.atJ0.eval q 0 % num.aJ = num.atJ0.aC % num.aJ := by
              unfold Aff.eval; simp only [Nat.cast_zero, mul_zero, add_zero]
              rw [Int.add_emod, Int.mul_emod, haQ0, zero_mul, Int.zero_emod, zero_add, Int.emod_emod]
            rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, hKmod, hloMod]; exact hremEq
        set j0 : Nat := ((K - num.atJ0.eval q 0) / num.aJ).toNat
        have hj0Eq : num.aJ * (j0 : ℤ) = K - num.atJ0.eval q 0 := by
          have hdiv0 : 0 ≤ (K - num.atJ0.eval q 0) / num.aJ := Int.ediv_nonneg (by omega) (by omega)
          have hdm := Int.mul_ediv_add_emod (K - num.atJ0.eval q 0) num.aJ
          have hj0Z : (j0 : ℤ) = (K - num.atJ0.eval q 0) / num.aJ := Int.toNat_of_nonneg hdiv0
          rw [hj0Z]; linarith
        have hj0Lt : j0 < (tQ * (q : ℤ) + tC).toNat := by nlinarith
        have heval : num.eval q j0 = K := by
          have : num.eval q j0 = num.atJ0.eval q 0 + num.aJ * (j0 : ℤ) := by simp [Aff.eval, Aff.atJ0]; ring
          linarith
        exact ⟨1, num, tQ, tC, j0, hsMem, fun _ => hj0Lt, fun h => (h rfl).elim, heval⟩
      · have hne : (sec == 1) = false := beq_eq_false_iff_ne.mpr hs1
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h2
        have hhiEval : (num.atJ0.add (Aff.const 1)).eval q 0 = num.atJ0.eval q 0 + 1 := by
          rw [Aff.eval_add]; simp [Aff.eval, Aff.const]
        rw [hhiEval] at h2
        have heval : num.eval q 0 = K := by
          have h0 := Aff.eval_atJ0 num q 0; omega
        exact ⟨sec, num, tQ, tC, 0, hsMem, fun h => absurd h hs1, fun _ => rfl, heval⟩
    · rw [if_neg hhit] at hcls1; cases hcls1

/-- Helper: given `AS.checkPartition`, any `g ∈ AS.groups` with `g = AS.groups[gi]?` and `t ∈ g.threads`
has `t < AS.ntid` and `AS.groups.zipIdx.find? (·.1.threads.contains t) = some (g, gi)`. -/
private theorem find_of_group_mem {AS : AffSpec} (hpart : AS.checkPartition = true)
    {gi t : Nat} {g : AffGroup} (hgi : AS.groups[gi]? = some g) (htMem : t ∈ g.threads) :
    t < AS.ntid ∧ AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some (g, gi) := by
  have ⟨_, hgrpsP, hcov⟩ := checkPartition_spec hpart
  have hgMem : g ∈ AS.groups := List.mem_of_getElem? hgi
  have htLt : t < AS.ntid := (hgrpsP g hgMem).2.1 t htMem
  obtain ⟨gi', g', hgi', _, hfind, huniq⟩ := hcov t htLt
  have ⟨hgiEq, hgEq⟩ := huniq gi g hgi htMem
  subst hgiEq; subst hgEq
  exact ⟨htLt, hfind⟩

/-- `hasLaterContribViaWgMap` with `buildWgWaitMap` implies `hasLaterContribViaWg`. -/
private theorem hasLaterContribViaWgMap_implies {AS : AffSpec} {g : AffGroup}
    {sec oi : Nat} {boundPh numW targetNum : Aff} {targetObj : Nat}
    (h : AS.hasLaterContribViaWgMap (AS.buildWgWaitMap targetObj sec) g sec oi boundPh numW targetObj targetNum = true) :
    AS.hasLaterContribViaWg g sec oi boundPh numW targetObj targetNum = true := by
  unfold AffSpec.hasLaterContribViaWgMap at h
  obtain ⟨opI, hmemDrop, hokI⟩ := List.any_eq_true.mp h
  obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmemDrop
  simp only [List.length_drop] at hkLt
  rw [List.getElem_drop] at hkEq
  have hoiILt : oi + 1 + k < (g.secOps sec).length := by omega
  have hmemZipI : (opI, oi + 1 + k) ∈ (g.secOps sec).zipIdx := by
    have hk' : oi + 1 + k < (g.secOps sec).zipIdx.length := by simpa using hoiILt
    have hm := List.getElem_mem hk'
    simpa [List.getElem_zipIdx, hkEq] using hm
  cases opI with
  | wgIssue w rd rI =>
    obtain ⟨⟨giR, w', rd', oiW⟩, hmemGet, hokW⟩ := List.any_eq_true.mp hokI
    unfold AffSpec.buildWgWaitMap at hmemGet
    have hmemEnt := BinMap.mem_of_mem_get_ofList 8 _ _ _ _ hmemGet
    obtain ⟨⟨gR, giR'⟩, hmemZipG, hmemF⟩ := List.mem_flatMap.mp hmemEnt
    dsimp only at hmemF
    split_ifs at hmemF with hfl
    · obtain ⟨⟨opW, oiW'⟩, hmemZipW, hfmW⟩ := List.mem_filterMap.mp hmemF
      cases opW with
      | wgWait w'' rd'' rW =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hfmW
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hfmW
        obtain ⟨mG, hmGLt, hmGEq⟩ := List.getElem_of_mem hmemZipG
        simp only [List.length_zipIdx] at hmGLt
        rw [List.getElem_zipIdx] at hmGEq
        simp only [Nat.zero_add, Prod.mk.injEq] at hmGEq
        obtain ⟨hgREq, hgiEq⟩ := hmGEq
        have hgetGR : AS.groups[giR']? = some gR := by
          rw [← hgiEq, List.getElem?_eq_getElem hmGLt, hgREq]
        have hgRMem : gR ∈ AS.groups := by rw [← hgREq]; exact List.getElem_mem hmGLt
        dsimp only at hokW
        rw [hgetGR] at hokW
        simp only [Bool.and_eq_true] at hokW
        unfold AffSpec.hasLaterContribViaWg
        apply List.any_eq_true.mpr
        refine ⟨(.wgIssue w rd rI, oi + 1 + k), hmemZipI, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        apply List.any_eq_true.mpr
        refine ⟨gR, hgRMem, ?_⟩
        simp only [Bool.and_eq_true]
        refine ⟨⟨hokW.2.1.1, hokW.2.1.2⟩, ?_⟩
        apply List.any_eq_true.mpr
        refine ⟨(.wgWait w'' rd'' rW, oiW'), hmemZipW, ?_⟩
        simp only [Bool.and_eq_true]
        exact ⟨⟨hokW.1.1, hokW.1.2⟩, hokW.2.2⟩
      | _ => cases hfmW
    · cases hmemF
  | _ => simp at hokI

/-- Soundness of `hasLaterContribViaWg`: produces the exact same target contrib event `eC` as
`hasLaterContrib_sound`, chained via `w ≤_prog wgIssue(w, rd) <_{wgObjId} wgWait(w, rd) ≤_prog eC`. -/
private theorem hasLaterContribViaWg_sound {AS : AffSpec} {q t0 gi sec j oi idxW : Nat} {g : AffGroup}
    {boundPh numW targetNum : Aff} {targetObj : Nat}
    (hq : 1 ≤ q) (hpart : AS.checkPartition = true) (hbdAJ0 : boundPh.aJ = 0)
    (ht0 : t0 < AS.ntid)
    (hfind : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t0) = some (g, gi))
    (hsec : sec < 3)
    (hidxDef : idxW = if sec = 0 then oi
      else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oi
      else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi)
    (hsecDom : (sec = 0 → j = 0 ∧ oi < g.pre.length) ∧
      (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length) ∧
      (sec = 2 → j = 0 ∧ oi < g.post.length))
    (hbound : numW.eval q j + 1 < boundPh.eval q 0)
    (hchk : AS.hasLaterContribViaWg g sec oi boundPh numW targetObj targetNum = true) :
    ∃ (htFin : t0 < (AS.evalAllThreads q).size) (eC : SyncEv (AS.evalAllThreads q).size),
      (AS.toSyncModel q).contribObj? eC = some targetObj ∧
      (AS.toSyncPlan q).num eC = targetNum.eval q j ∧
      (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨t0, htFin⟩, idxW) eC := by
  have hzipGet : ∀ {α : Type} {xs : List α} {a : α} {k : Nat},
      (a, k) ∈ xs.zipIdx → k < xs.length ∧ xs[k]? = some a := by
    intro α xs a k hm
    obtain ⟨m, hmLt, hmeq⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hmLt
    rw [List.getElem_zipIdx] at hmeq
    simp only [Nat.zero_add] at hmeq
    injection hmeq with ha hk; subst ha; subst hk
    exact ⟨hmLt, by rw [List.getElem?_eq_getElem hmLt]⟩
  unfold AffSpec.hasLaterContribViaWg at hchk
  obtain ⟨⟨opI, oiI⟩, hmemI, hokI⟩ := List.any_eq_true.mp hchk
  have ⟨hltI, hmatchI⟩ := Bool.and_eq_true_iff.mp hokI
  have hoiLt : oi < oiI := of_decide_eq_true hltI
  cases opI with
  | wgIssue wg rd rI =>
    have ⟨hoiILt, hgetIop⟩ := hzipGet hmemI
    obtain ⟨gR, hgRMem, hokR⟩ := List.any_eq_true.mp hmatchI
    have ⟨hR1, hhasW⟩ := Bool.and_eq_true_iff.mp hokR
    have ⟨hRne, hdomEqB⟩ := Bool.and_eq_true_iff.mp hR1
    have hdomEq : gR.secDom sec = g.secDom sec := beq_iff_eq.mp hdomEqB
    obtain ⟨⟨opW, oiW⟩, hmemW, hokW⟩ := List.any_eq_true.mp hhasW
    cases opW with
    | wgWait wg' rd' rW =>
      have ⟨hWR1, hlatR⟩ := Bool.and_eq_true_iff.mp hokW
      have ⟨hwgEqB, hrdEqB⟩ := Bool.and_eq_true_iff.mp hWR1
      have hwgEq : wg = wg' := beq_iff_eq.mp hwgEqB
      have hrdEq : rd = rd' := beq_iff_eq.mp hrdEqB
      subst hwgEq; subst hrdEq
      have ⟨hoiWLt, hgetWop⟩ := hzipGet hmemW
      obtain ⟨giR, hgiRLt, hgiREq⟩ := List.getElem_of_mem hgRMem
      have hgiRGet : AS.groups[giR]? = some gR := by rw [List.getElem?_eq_getElem hgiRLt, hgiREq]
      rw [Bool.not_eq_true'] at hRne
      cases htRL : gR.threads with
      | nil => rw [htRL] at hRne; cases hRne
      | cons tR _ =>
        have ⟨htRLt, hfindR⟩ := find_of_group_mem (t := tR) hpart hgiRGet (by rw [htRL]; exact List.mem_cons_self)
        set idxI : Nat := if sec = 0 then oiI
          else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oiI
          else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiI
        set idxWt : Nat := if sec = 0 then oiW
          else if sec = 1 then gR.pre.length + j * (match gR.loop? with | some lp => lp.body.length | none => 0) + oiW
          else gR.pre.length + (match gR.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiW
        have hltIdx : idxW < idxI := by rw [hidxDef]; dsimp only [idxI]; split_ifs <;> omega
        have ⟨hgetI, hgetW, hsecDomR⟩ :
            (∃ origI, (g.evalThreadOrig gi t0 q).1[idxI]? = some (origI, ((AffOp.wgIssue wg rd rI).evalAct t0 q j).1)) ∧
            (∃ origW, (gR.evalThreadOrig giR tR q).1[idxWt]? = some (origW, ((AffOp.wgWait wg rd rW).evalAct tR q j).1)) ∧
            ((sec = 0 → j = 0 ∧ oiW < gR.pre.length) ∧
             (sec = 1 → ∃ lpR, gR.loop? = some lpR ∧ j < (lpR.tQ * (q : ℤ) + lpR.tC).toNat ∧ oiW < lpR.body.length) ∧
             (sec = 2 → j = 0 ∧ oiW < gR.post.length)) := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · have hj0 : j = 0 := (hsecDom.1 rfl).1
            simp only [AffGroup.secOps, BEq.rfl, ↓reduceIte] at hgetIop hgetWop hoiWLt
            refine ⟨⟨_, by subst hj0; simpa [idxI] using evalThreadOrig_cta_pre hgetIop⟩,
              ⟨_, by subst hj0; simpa [idxWt] using evalThreadOrig_cta_pre hgetWop⟩,
              ⟨fun _ => ⟨hj0, hoiWLt⟩, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩
          · obtain ⟨lp, hlp, hjLt, _⟩ := hsecDom.2.1 rfl
            simp only [AffGroup.secOps, show (1 == 0) = false from rfl, BEq.rfl, ↓reduceIte, hlp] at hgetIop
            simp only [AffGroup.secOps, show (1 == 0) = false from rfl, BEq.rfl, ↓reduceIte] at hgetWop hoiWLt
            cases hlpR : gR.loop? with
            | none => rw [hlpR] at hoiWLt; simp at hoiWLt
            | some lpR =>
              rw [hlpR] at hgetWop hoiWLt
              simp only [AffGroup.secDom, BEq.rfl, ↓reduceIte, hlp, hlpR, Prod.mk.injEq] at hdomEq
              have hjLtR : j < (lpR.tQ * (q : ℤ) + lpR.tC).toNat := by rw [hdomEq.1, hdomEq.2]; exact hjLt
              refine ⟨⟨_, by simpa [idxI, hlp] using evalThreadOrig_cta_loop hlp hjLt hgetIop⟩,
                ⟨_, by simpa [idxWt, hlpR] using evalThreadOrig_cta_loop hlpR hjLtR hgetWop⟩,
                ⟨fun h => absurd h (by omega), fun _ => ⟨lpR, rfl, hjLtR, hoiWLt⟩, fun h => absurd h (by omega)⟩⟩
          · have hj0 : j = 0 := (hsecDom.2.2 rfl).1
            simp only [AffGroup.secOps, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, ↓reduceIte] at hgetIop hgetWop hoiWLt
            refine ⟨⟨_, by subst hj0; simpa [idxI] using evalThreadOrig_cta_post hgetIop⟩,
              ⟨_, by subst hj0; simpa [idxWt] using evalThreadOrig_cta_post hgetWop⟩,
              ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ⟨hj0, hoiWLt⟩⟩⟩
        obtain ⟨_, hgetI'⟩ := hgetI
        obtain ⟨_, hgetW'⟩ := hgetW
        obtain ⟨htFin, hbdI, hactI, hnumI⟩ := cta_ev_of_orig ht0 hfind hgetI'
        obtain ⟨htFinR, _, hactW, hnumW'⟩ := cta_ev_of_orig htRLt hfindR hgetW'
        have hbefWI := before_of_prog_lt (M := AS.toSyncModel q) (P := AS.toSyncPlan q) (t := ⟨t0, htFin⟩) hltIdx hbdI
        have hcI : (AS.toSyncModel q).contribObj? (⟨t0, htFin⟩, idxI) = some (wgObjId wg (rd.eval q j).toNat) := by
          simp [SyncModel.contribObj?, hactI, AffOp.evalAct]
        have hwW : (AS.toSyncModel q).waitObj? (⟨tR, htFinR⟩, idxWt) = some (wgObjId wg (rd.eval q j).toNat) := by
          simp [SyncModel.waitObj?, hactW, AffOp.evalAct]
        have hnumIW : (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxI) = (AS.toSyncPlan q).num (⟨tR, htFinR⟩, idxWt) := by
          rw [hnumI, hnumW']
        have hbefIW := before_of_phase hcI hwW hnumIW
        obtain ⟨htFinR', eC, hcC, hnumC, hbefWC⟩ :=
          hasLaterContrib_sound hq hpart hbdAJ0 htRLt hfindR hsec rfl hsecDomR hbound hlatR
        have heqR : ((⟨tR, htFinR⟩ : Fin (AS.evalAllThreads q).size), idxWt) = (⟨tR, htFinR'⟩, idxWt) :=
          Prod.ext (Fin.ext rfl) rfl
        rw [← heqR] at hbefWC
        exact ⟨htFin, eC, hcC, hnumC, before_trans hbefWI (before_trans hbefIW hbefWC)⟩
    | _ => simp at hokW
  | _ => simp at hmatchI

/-- `hasLaterContribViaStaticMap` with `buildStaticWaitMap` implies `hasLaterContribViaStatic`. -/
private theorem hasLaterContribViaStaticMap_implies {AS : AffSpec} {g : AffGroup}
    {sec oi : Nat} {boundPh numW targetNum : Aff} {targetObj : Nat}
    (h : AS.hasLaterContribViaStaticMap (AS.buildStaticWaitMap targetObj sec) g sec oi boundPh numW targetObj targetNum = true) :
    AS.hasLaterContribViaStatic g sec oi boundPh numW targetObj targetNum = true := by
  unfold AffSpec.hasLaterContribViaStaticMap at h
  obtain ⟨opI, hmemDrop, hokI⟩ := List.any_eq_true.mp h
  obtain ⟨k, hkLt, hkEq⟩ := List.getElem_of_mem hmemDrop
  simp only [List.length_drop] at hkLt
  rw [List.getElem_drop] at hkEq
  have hoiILt : oi + 1 + k < (g.secOps sec).length := by omega
  have hmemZipI : (opI, oi + 1 + k) ∈ (g.secOps sec).zipIdx := by
    have hk' : oi + 1 + k < (g.secOps sec).zipIdx.length := by simpa using hoiILt
    have hm := List.getElem_mem hk'
    simpa [List.getElem_zipIdx, hkEq] using hm
  cases opI with
  | contrib oSync amt rd rI =>
    obtain ⟨⟨giR, oSync', rd', oiW⟩, hmemGet, hokW⟩ := List.any_eq_true.mp hokI
    unfold AffSpec.buildStaticWaitMap at hmemGet
    have hmemEnt := BinMap.mem_of_mem_get_ofList 8 _ _ _ _ hmemGet
    obtain ⟨⟨gR, giR'⟩, hmemZipG, hmemF⟩ := List.mem_flatMap.mp hmemEnt
    dsimp only at hmemF
    split_ifs at hmemF with hfl
    · obtain ⟨⟨opW, oiW'⟩, hmemZipW, hfmW⟩ := List.mem_filterMap.mp hmemF
      cases hwm : opW.waitMatch? with
      | none => rw [hwm] at hfmW; cases hfmW
      | some p =>
        rcases p with ⟨oSync'', rd''⟩
        rw [hwm] at hfmW
        simp only [Option.some.injEq, Prod.mk.injEq] at hfmW
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hfmW
        obtain ⟨mG, hmGLt, hmGEq⟩ := List.getElem_of_mem hmemZipG
        simp only [List.length_zipIdx] at hmGLt
        rw [List.getElem_zipIdx] at hmGEq
        simp only [Nat.zero_add, Prod.mk.injEq] at hmGEq
        obtain ⟨hgREq, hgiEq⟩ := hmGEq
        have hgetGR : AS.groups[giR']? = some gR := by
          rw [← hgiEq, List.getElem?_eq_getElem hmGLt, hgREq]
        have hgRMem : gR ∈ AS.groups := by rw [← hgREq]; exact List.getElem_mem hmGLt
        dsimp only at hokW
        rw [hgetGR] at hokW
        simp only [Bool.and_eq_true] at hokW
        unfold AffSpec.hasLaterContribViaStatic
        apply List.any_eq_true.mpr
        refine ⟨(.contrib oSync amt rd rI, oi + 1 + k), hmemZipI, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        apply List.any_eq_true.mpr
        refine ⟨gR, hgRMem, ?_⟩
        simp only [Bool.and_eq_true]
        refine ⟨⟨hokW.2.1.1, hokW.2.1.2⟩, ?_⟩
        apply List.any_eq_true.mpr
        refine ⟨(opW, oiW'), hmemZipW, ?_⟩
        rw [hwm]
        simp only [Bool.and_eq_true]
        exact ⟨⟨hokW.1.1, hokW.1.2⟩, hokW.2.2⟩
    · cases hmemF
  | _ => simp at hokI

/-- Soundness of `hasLaterContribViaStatic`: produces the exact same target contrib event `eC` as
`hasLaterContrib_sound`, chained via `w ≤_prog contrib(oSync, rd) <_{oSync@rd} wait(oSync, rd) ≤_prog eC`. -/
private theorem hasLaterContribViaStatic_sound {AS : AffSpec} {q t0 gi sec j oi idxW : Nat} {g : AffGroup}
    {boundPh numW targetNum : Aff} {targetObj : Nat}
    (hq : 1 ≤ q) (hpart : AS.checkPartition = true) (hbdAJ0 : boundPh.aJ = 0)
    (ht0 : t0 < AS.ntid)
    (hfind : AS.groups.zipIdx.find? (fun x => x.1.threads.contains t0) = some (g, gi))
    (hsec : sec < 3)
    (hidxDef : idxW = if sec = 0 then oi
      else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oi
      else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi)
    (hsecDom : (sec = 0 → j = 0 ∧ oi < g.pre.length) ∧
      (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length) ∧
      (sec = 2 → j = 0 ∧ oi < g.post.length))
    (hbound : numW.eval q j + 1 < boundPh.eval q 0)
    (hchk : AS.hasLaterContribViaStatic g sec oi boundPh numW targetObj targetNum = true) :
    ∃ (htFin : t0 < (AS.evalAllThreads q).size) (eC : SyncEv (AS.evalAllThreads q).size),
      (AS.toSyncModel q).contribObj? eC = some targetObj ∧
      (AS.toSyncPlan q).num eC = targetNum.eval q j ∧
      (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨t0, htFin⟩, idxW) eC := by
  have hzipGet : ∀ {α : Type} {xs : List α} {a : α} {k : Nat},
      (a, k) ∈ xs.zipIdx → k < xs.length ∧ xs[k]? = some a := by
    intro α xs a k hm
    obtain ⟨m, hmLt, hmeq⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hmLt
    rw [List.getElem_zipIdx] at hmeq
    simp only [Nat.zero_add] at hmeq
    injection hmeq with ha hk; subst ha; subst hk
    exact ⟨hmLt, by rw [List.getElem?_eq_getElem hmLt]⟩
  unfold AffSpec.hasLaterContribViaStatic at hchk
  obtain ⟨⟨opI, oiI⟩, hmemI, hokI⟩ := List.any_eq_true.mp hchk
  have ⟨hltI, hmatchI⟩ := Bool.and_eq_true_iff.mp hokI
  have hoiLt : oi < oiI := of_decide_eq_true hltI
  cases opI with
  | contrib oSync amt rd rI =>
    have ⟨hoiILt, hgetIop⟩ := hzipGet hmemI
    obtain ⟨gR, hgRMem, hokR⟩ := List.any_eq_true.mp hmatchI
    have ⟨hR1, hhasW⟩ := Bool.and_eq_true_iff.mp hokR
    have ⟨hRne, hdomEqB⟩ := Bool.and_eq_true_iff.mp hR1
    have hdomEq : gR.secDom sec = g.secDom sec := beq_iff_eq.mp hdomEqB
    obtain ⟨⟨opW, oiW⟩, hmemW, hokW⟩ := List.any_eq_true.mp hhasW
    dsimp only at hokW
    cases hwm : opW.waitMatch? with
    | none => rw [hwm] at hokW; cases hokW
    | some p =>
      rcases p with ⟨oSync', rd'⟩
      rw [hwm] at hokW
      have ⟨hWR1, hlatR⟩ := Bool.and_eq_true_iff.mp hokW
      have ⟨hoEqB, hrdEqB⟩ := Bool.and_eq_true_iff.mp hWR1
      have hoEq : oSync = oSync' := beq_iff_eq.mp hoEqB
      have hrdEq : rd = rd' := beq_iff_eq.mp hrdEqB
      subst hoEq; subst hrdEq
      have ⟨hoiWLt, hgetWop⟩ := hzipGet hmemW
      obtain ⟨giR, hgiRLt, hgiREq⟩ := List.getElem_of_mem hgRMem
      have hgiRGet : AS.groups[giR]? = some gR := by rw [List.getElem?_eq_getElem hgiRLt, hgiREq]
      rw [Bool.not_eq_true'] at hRne
      cases htRL : gR.threads with
      | nil => rw [htRL] at hRne; cases hRne
      | cons tR _ =>
        have ⟨htRLt, hfindR⟩ := find_of_group_mem (t := tR) hpart hgiRGet (by rw [htRL]; exact List.mem_cons_self)
        set idxI : Nat := if sec = 0 then oiI
          else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oiI
          else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiI
        set idxWt : Nat := if sec = 0 then oiW
          else if sec = 1 then gR.pre.length + j * (match gR.loop? with | some lp => lp.body.length | none => 0) + oiW
          else gR.pre.length + (match gR.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiW
        have hltIdx : idxW < idxI := by rw [hidxDef]; dsimp only [idxI]; split_ifs <;> omega
        have ⟨hgetI, hgetW, hsecDomR⟩ :
            (∃ origI, (g.evalThreadOrig gi t0 q).1[idxI]? = some (origI, ((AffOp.contrib oSync amt rd rI).evalAct t0 q j).1)) ∧
            (∃ origW, (gR.evalThreadOrig giR tR q).1[idxWt]? = some (origW, (opW.evalAct tR q j).1)) ∧
            ((sec = 0 → j = 0 ∧ oiW < gR.pre.length) ∧
             (sec = 1 → ∃ lpR, gR.loop? = some lpR ∧ j < (lpR.tQ * (q : ℤ) + lpR.tC).toNat ∧ oiW < lpR.body.length) ∧
             (sec = 2 → j = 0 ∧ oiW < gR.post.length)) := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · have hj0 : j = 0 := (hsecDom.1 rfl).1
            simp only [AffGroup.secOps, BEq.rfl, ↓reduceIte] at hgetIop hgetWop hoiWLt
            refine ⟨⟨_, by subst hj0; simpa [idxI] using evalThreadOrig_cta_pre hgetIop⟩,
              ⟨_, by subst hj0; simpa [idxWt] using evalThreadOrig_cta_pre hgetWop⟩,
              ⟨fun _ => ⟨hj0, hoiWLt⟩, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩
          · obtain ⟨lp, hlp, hjLt, _⟩ := hsecDom.2.1 rfl
            simp only [AffGroup.secOps, show (1 == 0) = false from rfl, BEq.rfl, ↓reduceIte, hlp] at hgetIop
            simp only [AffGroup.secOps, show (1 == 0) = false from rfl, BEq.rfl, ↓reduceIte] at hgetWop hoiWLt
            cases hlpR : gR.loop? with
            | none => rw [hlpR] at hoiWLt; simp at hoiWLt
            | some lpR =>
              rw [hlpR] at hgetWop hoiWLt
              simp only [AffGroup.secDom, BEq.rfl, ↓reduceIte, hlp, hlpR, Prod.mk.injEq] at hdomEq
              have hjLtR : j < (lpR.tQ * (q : ℤ) + lpR.tC).toNat := by rw [hdomEq.1, hdomEq.2]; exact hjLt
              refine ⟨⟨_, by simpa [idxI, hlp] using evalThreadOrig_cta_loop hlp hjLt hgetIop⟩,
                ⟨_, by simpa [idxWt, hlpR] using evalThreadOrig_cta_loop hlpR hjLtR hgetWop⟩,
                ⟨fun h => absurd h (by omega), fun _ => ⟨lpR, rfl, hjLtR, hoiWLt⟩, fun h => absurd h (by omega)⟩⟩
          · have hj0 : j = 0 := (hsecDom.2.2 rfl).1
            simp only [AffGroup.secOps, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, ↓reduceIte] at hgetIop hgetWop hoiWLt
            refine ⟨⟨_, by subst hj0; simpa [idxI] using evalThreadOrig_cta_post hgetIop⟩,
              ⟨_, by subst hj0; simpa [idxWt] using evalThreadOrig_cta_post hgetWop⟩,
              ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ⟨hj0, hoiWLt⟩⟩⟩
        obtain ⟨_, hgetI'⟩ := hgetI
        obtain ⟨_, hgetW'⟩ := hgetW
        obtain ⟨htFin, hbdI, hactI, hnumI⟩ := cta_ev_of_orig ht0 hfind hgetI'
        obtain ⟨htFinR, _, hactW, hnumW'⟩ := cta_ev_of_orig htRLt hfindR hgetW'
        have hbefWI := before_of_prog_lt (M := AS.toSyncModel q) (P := AS.toSyncPlan q) (t := ⟨t0, htFin⟩) hltIdx hbdI
        have hcI : (AS.toSyncModel q).contribObj? (⟨t0, htFin⟩, idxI) = some oSync := by
          simp [SyncModel.contribObj?, hactI, AffOp.evalAct]
        have ⟨hwW, hnumWRd⟩ :
            (AS.toSyncModel q).waitObj? (⟨tR, htFinR⟩, idxWt) = some oSync ∧
            (AS.toSyncPlan q).num (⟨tR, htFinR⟩, idxWt) = rd.eval q j := by
          cases opW with
          | waitParity o' p' n' _ =>
            simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwm
            obtain ⟨rfl, rfl⟩ := hwm
            exact ⟨by simp [SyncModel.waitObj?, hactW, AffOp.evalAct], by simpa [AffOp.evalAct] using hnumW'⟩
          | waitRound o' n' _ =>
            simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwm
            obtain ⟨rfl, rfl⟩ := hwm
            exact ⟨by simp [SyncModel.waitObj?, hactW, AffOp.evalAct], by simpa [AffOp.evalAct] using hnumW'⟩
          | _ => simp [AffOp.waitMatch?] at hwm
        have hnumIW : (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxI) = (AS.toSyncPlan q).num (⟨tR, htFinR⟩, idxWt) := by
          rw [hnumI, hnumWRd]
        have hbefIW := before_of_phase hcI hwW hnumIW
        obtain ⟨htFinR', eC, hcC, hnumC, hbefWC⟩ :=
          hasLaterContrib_sound hq hpart hbdAJ0 htRLt hfindR hsec rfl hsecDomR hbound hlatR
        have heqR : ((⟨tR, htFinR⟩ : Fin (AS.evalAllThreads q).size), idxWt) = (⟨tR, htFinR'⟩, idxWt) :=
          Prod.ext (Fin.ext rfl) rfl
        rw [← heqR] at hbefWC
        exact ⟨htFin, eC, hcC, hnumC, before_trans hbefWI (before_trans hbefIW hbefWC)⟩
  | _ => simp at hmatchI

/-- Soundness of `AffSpec.checkRingHops`: from a static contrib on `oCur` at phase `p + cumShift`,
walks the checked relay hops to reach any milestone `(oM, sM) ∈ ringMilestones cumShift hops`
with a `SyncModel.Before` chain. -/
private theorem checkRingHops_sound {AS : AffSpec} {ob : AffObj} {q : Nat}
    {midBound midMaxK : Aff} {p : ℤ}
    (hq : 1 ≤ q) (hpart : AS.checkPartition = true)
    (hstepPos : 0 < ob.stepM) (hhead0 : ob.cuts.head? = some (Aff.const 0))
    (hlastPh : ob.cuts.getLast? = some ob.phases) (hbdAJ0 : midBound.aJ = 0)
    (hp0 : 0 ≤ p) (hpPh : p < ob.phases.eval q 0) (hpMax : p < midMaxK.eval q 0)
    (hpBd : p + 1 < midBound.eval q 0) :
    ∀ (hops : List (Nat × Nat × ℤ)) (oCur : Nat) (cumShift : ℤ)
      (e : SyncEv (AS.evalAllThreads q).size) (oM : Nat) (sM : ℤ),
      AS.checkRingHops ob midBound midMaxK oCur cumShift hops = true →
      (AS.toSyncModel q).contribObj? e = some oCur →
      (AS.toSyncPlan q).num e = p + cumShift →
      (oM, sM) ∈ ringMilestones cumShift hops →
      ∃ eM, (AS.toSyncModel q).contribObj? eM = some oM ∧
            (AS.toSyncPlan q).num eM = p + sM ∧
            (AS.toSyncModel q).Before (AS.toSyncPlan q) e eM := by
  have ⟨_, hgrpsP, _⟩ := checkPartition_spec hpart
  have hzipGet : ∀ {ops : List AffOp} {op : AffOp} {oi : Nat},
      (op, oi) ∈ ops.zipIdx → oi < ops.length ∧ ops[oi]? = some op := by
    intro ops op oi hm
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
    simp only [Nat.zero_add, Prod.mk.injEq] at hkz
    rcases hkz with ⟨rfl, rfl⟩
    exact ⟨hk, List.getElem?_eq_getElem hk⟩
  intro hops
  induction hops with
  | nil => intro _ _ _ _ _ _ _ _ hmem; cases hmem
  | cons hd rest ih =>
    rcases hd with ⟨midGrp, oNext, dStep⟩
    intro oCur cumShift e oM sM hchk he hnum hmem
    unfold AffSpec.checkRingHops at hchk
    have ⟨hheadOk, hrestOk⟩ := Bool.and_eq_true_iff.mp hchk
    cases hgMid : AS.groups[midGrp]? with
    | none => rw [hgMid] at hheadOk; cases hheadOk
    | some gMid =>
      rw [hgMid] at hheadOk
      have ⟨hmidNE, hmidCov⟩ := Bool.and_eq_true_iff.mp hheadOk
      rw [Bool.not_eq_true'] at hmidNE
      have hgMidMem : gMid ∈ AS.groups := List.mem_of_getElem? hgMid
      cases htMidL : gMid.threads with
      | nil => rw [htMidL] at hmidNE; cases hmidNE
      | cons tMid _ =>
        have ⟨htMidLt, hfindMid⟩ := find_of_group_mem (t := tMid) hpart hgMid (by rw [htMidL]; exact List.mem_cons_self)
        have hmidTripPos : ∀ (secM : Nat) (numM : Aff) (tQM : Nat) (tCM : ℤ),
            (secM, numM, tQM, tCM) ∈
              ((let midSites (sec : Nat) (ops : List AffOp) :=
                  let (tQ, tC) := gMid.secDom sec
                  ops.zipIdx.filterMap fun (op, oi) =>
                    match op.waitMatch? with
                    | some (o', num) =>
                      let numBase := num.add (Aff.const (-cumShift))
                      if o' == oCur &&
                         gMid.hasLaterContrib sec oi midBound numBase oNext (num.add (Aff.const dStep))
                      then some (sec, numBase, tQ, tC)
                      else none
                    | none => none
                midSites 0 gMid.pre ++
                (match gMid.loop? with | none => [] | some lp => midSites 1 lp.body) ++
                midSites 2 gMid.post)) →
            secM = 1 → 1 ≤ (tQM : ℤ) * (q : ℤ) + tCM := by
          intro secM numM tQM tCM hsm hs1; subst hs1
          dsimp only at hsm
          rcases List.mem_append.mp hsm with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h1
              cases hwm : op.waitMatch? with
              | none => rw [hwm] at hf; cases hf
              | some _ => rw [hwm] at hf; dsimp only at hf; split_ifs at hf <;> cases hf
            · cases hlp : gMid.loop? with
              | none => rw [hlp] at h2; cases h2
              | some lp =>
                rw [hlp] at h2
                obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h2
                have hT := Aff.leQ_sound ((hgrpsP gMid hgMidMem).2.2 lp hlp).2 hq
                simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hT
                cases hwm : op.waitMatch? with
                | none => rw [hwm] at hf; cases hf
                | some pr =>
                  rcases pr with ⟨o', num'⟩
                  rw [hwm] at hf; dsimp only at hf
                  by_cases hc : (o' == oCur && gMid.hasLaterContrib 1 oi midBound (num'.add (Aff.const (-cumShift))) oNext (num'.add (Aff.const dStep))) = true
                  · rw [if_pos hc] at hf
                    injection hf with hf'; injection hf' with _ hr1; injection hr1 with _ hr2; injection hr2 with htQEq htCEq
                    simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at htQEq htCEq
                    subst htQEq; subst htCEq; exact hT
                  · rw [if_neg hc] at hf; cases hf
          · obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h3
            cases hwm : op.waitMatch? with
            | none => rw [hwm] at hf; cases hf
            | some _ => rw [hwm] at hf; dsimp only at hf; split_ifs at hf <;> cases hf
        obtain ⟨secM, numBaseM, tQM, tCM, jM, hsmM, hjM1, hjM0, hnumBaseEq⟩ :=
          checkSitesCover_sound hq hstepPos hhead0 hlastPh hmidCov hmidTripPos hp0 hp0 hpPh hpMax
        have ⟨oiM, opM, numM, hsecMLt, hdomM, hwmM, hbaseDef, hlatM, hgetMid⟩ :
            ∃ (oiM : Nat) (opM : AffOp) (numM : Aff), secM < 3 ∧
              ((secM = 0 → jM = 0 ∧ oiM < gMid.pre.length) ∧
               (secM = 1 → ∃ lp, gMid.loop? = some lp ∧ jM < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oiM < lp.body.length) ∧
               (secM = 2 → jM = 0 ∧ oiM < gMid.post.length)) ∧
              opM.waitMatch? = some (oCur, numM) ∧
              numBaseM = numM.add (Aff.const (-cumShift)) ∧
              gMid.hasLaterContrib secM oiM midBound numBaseM oNext (numM.add (Aff.const dStep)) = true ∧
              ∃ origM, (gMid.evalThreadOrig midGrp tMid q).1[
                if secM = 0 then oiM
                else if secM = 1 then gMid.pre.length + jM * (match gMid.loop? with | some lp => lp.body.length | none => 0) + oiM
                else gMid.pre.length + (match gMid.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiM]? =
                some (origM, (opM.evalAct tMid q jM).1) := by
          dsimp only at hsmM
          rcases List.mem_append.mp hsmM with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨⟨opM, oiM⟩, hmz, hf⟩ := List.mem_filterMap.mp h1
              have ⟨hoiLt, hop⟩ := hzipGet hmz
              cases hwm : opM.waitMatch? with
              | none => rw [hwm] at hf; cases hf
              | some pr =>
                rcases pr with ⟨o', n'⟩; rw [hwm] at hf; dsimp only at hf
                by_cases hc : (o' == oCur && gMid.hasLaterContrib 0 oiM midBound (n'.add (Aff.const (-cumShift))) oNext (n'.add (Aff.const dStep))) = true
                · rw [if_pos hc] at hf; injection hf with hf'
                  injection hf' with hsEq hr1; injection hr1 with hnEq _
                  subst hsEq; subst hnEq
                  simp only [Bool.and_eq_true, beq_iff_eq] at hc
                  obtain ⟨rfl, hlat⟩ := hc
                  have hj0 := hjM0 (by omega); subst hj0
                  exact ⟨oiM, opM, n', by omega, ⟨fun _ => ⟨rfl, hoiLt⟩, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩,
                    hwm, rfl, hlat, _, by simpa using evalThreadOrig_cta_pre hop⟩
                · rw [if_neg hc] at hf; cases hf
            · cases hlp : gMid.loop? with
              | none => rw [hlp] at h2; cases h2
              | some lp =>
                rw [hlp] at h2
                obtain ⟨⟨opM, oiM⟩, hmz, hf⟩ := List.mem_filterMap.mp h2
                have ⟨hoiLt, hop⟩ := hzipGet hmz
                cases hwm : opM.waitMatch? with
                | none => rw [hwm] at hf; cases hf
                | some pr =>
                  rcases pr with ⟨o', n'⟩; rw [hwm] at hf; dsimp only at hf
                  by_cases hc : (o' == oCur && gMid.hasLaterContrib 1 oiM midBound (n'.add (Aff.const (-cumShift))) oNext (n'.add (Aff.const dStep))) = true
                  · rw [if_pos hc] at hf; injection hf with hf'
                    injection hf' with hsEq hr1; injection hr1 with hnEq hr2
                    injection hr2 with htQEq htCEq
                    subst hsEq; subst hnEq
                    simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at htQEq htCEq
                    subst htQEq; subst htCEq
                    simp only [Bool.and_eq_true, beq_iff_eq] at hc
                    obtain ⟨rfl, hlat⟩ := hc
                    have hjLt := hjM1 rfl
                    exact ⟨oiM, opM, n', by omega, ⟨fun h => absurd h (by omega), fun _ => ⟨lp, rfl, hjLt, hoiLt⟩, fun h => absurd h (by omega)⟩,
                      hwm, rfl, hlat, _, by simpa [hlp] using evalThreadOrig_cta_loop hlp hjLt hop⟩
                  · rw [if_neg hc] at hf; cases hf
          · obtain ⟨⟨opM, oiM⟩, hmz, hf⟩ := List.mem_filterMap.mp h3
            have ⟨hoiLt, hop⟩ := hzipGet hmz
            cases hwm : opM.waitMatch? with
            | none => rw [hwm] at hf; cases hf
            | some pr =>
              rcases pr with ⟨o', n'⟩; rw [hwm] at hf; dsimp only at hf
              by_cases hc : (o' == oCur && gMid.hasLaterContrib 2 oiM midBound (n'.add (Aff.const (-cumShift))) oNext (n'.add (Aff.const dStep))) = true
              · rw [if_pos hc] at hf; injection hf with hf'
                injection hf' with hsEq hr1; injection hr1 with hnEq _
                subst hsEq; subst hnEq
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨rfl, hlat⟩ := hc
                have hj0 := hjM0 (by omega); subst hj0
                exact ⟨oiM, opM, n', by omega, ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ⟨rfl, hoiLt⟩⟩,
                  hwm, rfl, hlat, _, by simpa using evalThreadOrig_cta_post hop⟩
              · rw [if_neg hc] at hf; cases hf
        set idxMid : Nat := if secM = 0 then oiM
          else if secM = 1 then gMid.pre.length + jM * (match gMid.loop? with | some lp => lp.body.length | none => 0) + oiM
          else gMid.pre.length + (match gMid.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiM
        obtain ⟨origM, hgetM⟩ := hgetMid
        obtain ⟨htFinM, _, hactM, hnumM⟩ := cta_ev_of_orig htMidLt hfindMid hgetM
        have hwMid : (AS.toSyncModel q).waitObj? (⟨tMid, htFinM⟩, idxMid) = some oCur := by
          cases opM with
          | waitParity o' p' n' r' =>
            simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwmM
            obtain ⟨rfl, rfl⟩ := hwmM; simp [SyncModel.waitObj?, hactM, AffOp.evalAct]
          | waitRound o' n' r' =>
            simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwmM
            obtain ⟨rfl, rfl⟩ := hwmM; simp [SyncModel.waitObj?, hactM, AffOp.evalAct]
          | _ => simp [AffOp.waitMatch?] at hwmM
        have hnumMid : (AS.toSyncPlan q).num (⟨tMid, htFinM⟩, idxMid) = numM.eval q jM := by
          cases opM with
          | waitParity o' p' n' r' =>
            simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwmM
            obtain ⟨rfl, rfl⟩ := hwmM; rw [hnumM]; rfl
          | waitRound o' n' r' =>
            simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwmM
            obtain ⟨rfl, rfl⟩ := hwmM; rw [hnumM]; rfl
          | _ => simp [AffOp.waitMatch?] at hwmM
        have hnumMEq : numM.eval q jM = p + cumShift := by
          have hb : numBaseM.eval q jM = numM.eval q jM + (-cumShift) := by
            rw [hbaseDef, Aff.eval_add]; simp [Aff.eval, Aff.const]
          linarith
        obtain ⟨htFinM', e1, hc1, hnum1, hbefMid1⟩ :=
          hasLaterContrib_sound hq hpart hbdAJ0 htMidLt hfindMid hsecMLt rfl hdomM (by linarith) hlatM
        have hnum1Eq : (AS.toSyncPlan q).num e1 = p + (cumShift + dStep) := by
          rw [hnum1, Aff.eval_add, hnumMEq]; simp only [Aff.eval, Aff.const, zero_mul, zero_add]; omega
        have hbefE1 : (AS.toSyncModel q).Before (AS.toSyncPlan q) e e1 :=
          before_trans (before_of_phase he hwMid (by rw [hnum, hnumMid, hnumMEq])) (by simpa using hbefMid1)
        simp only [ringMilestones, List.mem_cons] at hmem
        rcases hmem with hhd | htl
        · injection hhd with hoEq hsEq; subst hoEq; subst hsEq
          exact ⟨e1, hc1, hnum1Eq, hbefE1⟩
        · obtain ⟨eM, hcM, hnumM', hbef1M⟩ := ih oNext (cumShift + dStep) e1 oM sM hrestOk hc1 hnum1Eq htl
          exact ⟨eM, hcM, hnumM', before_trans hbefE1 hbef1M⟩

set_option maxHeartbeats 800000 in
/-- Soundness of `AffSpec.checkOrderRules` for `NoEarlyArrival` and `NoLapping` at all `q ≥ 1`. -/
theorem AffSpec.orderRules_of_check {AS : AffSpec} {q : Nat} (hq : 1 ≤ q)
    (hpart : AS.checkPartition = true) (hen : AS.checkEnough = true) (hEX : AS.checkExact = true)
    (hord : AS.checkOrderRules = true) :
    (AS.toSyncModel q).NoEarlyArrival (AS.toSyncPlan q) ∧
    (AS.toSyncModel q).NoLapping (AS.toSyncPlan q) := by
  have hExact := AffSpec.exact_of_check hq hpart hEX
  have ⟨_, hgrpsP, _⟩ := checkPartition_spec hpart
  have hstrip := evalAllThreadsOrig_strip AS q
  have hsz : (AS.evalAllThreadsOrig q).size = (AS.evalAllThreads q).size := by
    rw [← hstrip, Array.size_map]
  unfold AffSpec.checkExact AffSpec.checkExactBody at hEX; simp only [Bool.and_eq_true] at hEX
  obtain ⟨_, ⟨hobjsExact, hstDeclared⟩, _⟩ := hEX
  have hobjsAll := List.all_eq_true.mp hobjsExact
  have hordAll := List.all_eq_true.mp hord
  have hobjCutsInfo : ∀ ob ∈ AS.objects,
      0 < ob.stepM ∧ ob.phases.aJ = 0 ∧ ob.objId % 5 ≠ 2 ∧ ob.objId % 5 ≠ 3 ∧
      ob.cuts.head? = some (Aff.const 0) ∧ ob.cuts.getLast? = some ob.phases ∧ 0 ≤ ob.phases.eval q 0 := by
    intro ob hobMem
    have h := hobjsAll ob hobMem
    unfold AffSpec.checkObjExact at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    have hphNN : 0 ≤ ob.phases.eval q 0 := by
      have hmono : ∀ (cs : List Aff) (a b : Aff), cs.head? = some a → cs.getLast? = some b →
          (adjPairs cs).all (fun p => Aff.leQ p.1 p.2) = true → a.eval q 0 ≤ b.eval q 0 := by
        intro cs
        induction cs with
        | nil => intro _ _ hh; simp at hh
        | cons x rest ih =>
          intro a b hh hl hm
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
          cases rest with
          | nil => simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; omega
          | cons y ys =>
            simp only [adjPairs, List.all_cons, Bool.and_eq_true] at hm
            have hxy := Aff.leQ_sound hm.1 hq
            have hyb := ih y b rfl (by simpa using hl) hm.2
            omega
      have h0le := hmono ob.cuts (Aff.const 0) ob.phases h.1.1.1.1.1.1.2 h.1.1.1.1.1.2 h.1.1.1.2
      simp only [Aff.eval, Aff.const, zero_mul, add_zero] at h0le; exact h0le
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.2,
           h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, hphNN⟩
  have hgrpOfFind : ∀ {t gi : Nat} {g : AffGroup},
      AS.groups.zipIdx.find? (fun x => x.1.threads.contains t) = some (g, gi) →
      AS.groups[gi]? = some g ∧ g ∈ AS.groups := by
    intro t gi g hfind
    have hm := List.mem_of_find?_eq_some hfind
    obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
    simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
    simp only [Nat.zero_add, Prod.mk.injEq] at hkz
    rcases hkz with ⟨hgk, hkEq⟩
    exact ⟨by rw [← hkEq, List.getElem?_eq_getElem hk, hgk], by rw [← hgk]; exact List.getElem_mem hk⟩
  -- Helper: classify any contrib event `e` on a static object `ob ∈ AS.objects`
  have hclassifyContrib : ∀ (ob : AffObj) (hobMem : ob ∈ AS.objects) (e : SyncEv (AS.evalAllThreads q).size),
      (AS.toSyncModel q).contribObj? e = some ob.objId →
      ∃ (t0 gi sec j oi idxY : Nat) (g : AffGroup) (op : AffOp) (numY : Aff),
        t0 < AS.ntid ∧ sec < 3 ∧
        AS.groups.zipIdx.find? (fun x => x.1.threads.contains t0) = some (g, gi) ∧
        g ∈ AS.groups ∧
        (sec = 0 → j = 0 ∧ oi < g.pre.length ∧ g.pre[oi]? = some op) ∧
        (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length ∧ lp.body[oi]? = some op) ∧
        (sec = 2 → j = 0 ∧ oi < g.post.length ∧ g.post[oi]? = some op) ∧
        idxY = (if sec = 0 then oi
          else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oi
          else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi) ∧
        op.staticContribMatch? = some (ob.objId, numY) ∧
        (AS.toSyncPlan q).num e = numY.eval q j ∧
        (∀ (htFin : t0 < (AS.evalAllThreads q).size) (idxW : Nat),
          idxW < idxY → idxY < ((AS.toSyncModel q).prog ⟨t0, htFin⟩).length →
          (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨t0, htFin⟩, idxW) e) := by
    intro ob hobMem e hce
    have ⟨_, _, ho2, ho3, _, _, _⟩ := hobjCutsInfo ob hobMem
    obtain ⟨amt, hact⟩ := SyncModel.contribObj?_eq.mp hce
    have hltE : e.2 < ((AS.toSyncModel q).prog e.1).length := by
      unfold SyncModel.actAt SyncModel.act at hact
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hact; cases hact
    have hltO : e.1.1 < (AS.evalAllThreadsOrig q).size := by omega
    have hxsEq : (AS.evalAllThreads q)[e.1.1]'e.1.2 =
        ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).map (·.2) := by
      have := congrArg (fun arr => arr[e.1.1]?) hstrip
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem e.1.2, Array.getElem?_eq_getElem hltO,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hlt2 : e.2 < ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).length := by
      unfold AffSpec.toSyncModel at hltE; dsimp only at hltE
      rw [hxsEq, List.length_map, List.length_map] at hltE; exact hltE
    have hxs : (AS.evalAllThreadsOrig q)[e.1.1]? = some ((AS.evalAllThreadsOrig q)[e.1.1]'hltO) :=
      Array.getElem?_eq_getElem hltO
    rcases hval : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]'hlt2 with ⟨orig, act, num⟩
    have hget : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]? = some (orig, act, num) := by
      rw [List.getElem?_eq_getElem hlt2, hval]
    have hactEq : act = .contrib ob.objId amt := by
      unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
      rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
      simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact; exact hact
    have hnumEq : (AS.toSyncPlan q).num e = num := by
      unfold AffSpec.toSyncPlan; dsimp only; rw [hxsEq, List.getElem?_map, hget]; rfl
    rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨ht, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, t0, ht0, gi, g, hfind, hcpMem⟩
    · have ⟨_, hgMem⟩ := hgrpOfFind hfind
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      rw [hxsDef] at hget
      rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
        ⟨hoiLt, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, hj, hoiLt, hidxE, op, hop, _, hEv⟩ | ⟨oi, hidxE, hoiLt, op, hop, _, hEv⟩
      · cases op with
        | contrib o' amt' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEv
          refine ⟨e.1.1, gi, 0, 0, e.2, e.2, g, .contrib ob.objId amt num' r', num', ht, by omega, hfind, hgMem,
            fun _ => ⟨rfl, hoiLt, hop⟩, fun h => absurd h (by omega), fun h => absurd h (by omega),
            by simp, rfl, hnumEq, fun htFin idxW hlt hbd => ?_⟩
          have he1 : (⟨e.1.1, htFin⟩ : Fin (AS.evalAllThreads q).size) = e.1 := Fin.ext rfl
          rw [he1]; exact before_of_prog_lt hlt (by rw [← he1]; exact hbd)
        | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; have := hEv.1.1; unfold copyObjId at this; omega
        | wgIssue _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; have := hEv.1.1; unfold wgObjId at this; omega
        | _ => simp [AffOp.evalAct, hactEq] at hEv
      · cases op with
        | contrib o' amt' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEv
          refine ⟨e.1.1, gi, 1, j, oi, e.2, g, .contrib ob.objId amt num' r', num', ht, by omega, hfind, hgMem,
            fun h => absurd h (by omega), fun _ => ⟨lp, hlp, hj, hoiLt, hop⟩, fun h => absurd h (by omega),
            by simp [hlp, hidxE], rfl, hnumEq, fun htFin idxW hlt hbd => ?_⟩
          have he1 : (⟨e.1.1, htFin⟩ : Fin (AS.evalAllThreads q).size) = e.1 := Fin.ext rfl
          rw [he1]; exact before_of_prog_lt hlt (by rw [← he1]; exact hbd)
        | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; have := hEv.1.1; unfold copyObjId at this; omega
        | wgIssue _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; have := hEv.1.1; unfold wgObjId at this; omega
        | _ => simp [AffOp.evalAct, hactEq] at hEv
      · cases op with
        | contrib o' amt' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq, hactEq, SyncAct.contrib.injEq] at hEv
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hEv
          refine ⟨e.1.1, gi, 2, 0, oi, e.2, g, .contrib ob.objId amt num' r', num', ht, by omega, hfind, hgMem,
            fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ⟨rfl, hoiLt, hop⟩,
            by simp [hidxE], rfl, hnumEq, fun htFin idxW hlt hbd => ?_⟩
          have he1 : (⟨e.1.1, htFin⟩ : Fin (AS.evalAllThreads q).size) = e.1 := Fin.ext rfl
          rw [he1]; exact before_of_prog_lt hlt (by rw [← he1]; exact hbd)
        | tmaCopy _ _ _ _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; have := hEv.1.1; unfold copyObjId at this; omega
        | wgIssue _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; have := hEv.1.1; unfold wgObjId at this; omega
        | _ => simp [AffOp.evalAct, hactEq] at hEv
    · rw [hxsNil] at hget; cases hget
    · -- `copyDone` event! `e` is `(cIdx, 1)` and its `copyWait` is `(cIdx, 0)`, triggered by CTA `tmaCopy` at `(t0, idxL)`!
      have ⟨_, hgMem⟩ := hgrpOfFind hfind
      obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
      rw [hcpEq] at hget
      cases hi0 : e.2 with
      | zero => rw [hi0] at hget; simp [hactEq] at hget
      | succ i' =>
        rw [hi0] at hget
        cases i' with
        | succ _ => simp at hget
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
            hactEq, SyncAct.contrib.injEq] at hget
          obtain ⟨_, ⟨ho'Eq, rfl⟩, rfl⟩ := hget
          subst o'
          let idxL : Nat := if sec = 0 then oi
            else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oi
            else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi
          -- Show `Before (t0, idxL) e` directly via `(t0, idxL) →_{phase(copyObj)} (e.1, 0) <_{prog} (e.1, 1) = e`!
          have hLget : ∃ origL, (g.evalThreadOrig gi t0 q).1[idxL]? =
              some (origL, .contrib (copyObjId (2 * (sb + t0 + ss * j))) 1, 0) := by
            have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
            rcases hsec3 with rfl | rfl | rfl
            · obtain ⟨rfl, hop⟩ := h0 rfl
              exact ⟨_, by simpa [idxL, AffOp.evalAct] using evalThreadOrig_cta_pre hop⟩
            · obtain ⟨lp, hlp, hj, hop⟩ := h1 rfl
              exact ⟨_, by simpa [idxL, hlp, AffOp.evalAct] using evalThreadOrig_cta_loop hlp hj hop⟩
            · obtain ⟨rfl, hop⟩ := h2 rfl
              exact ⟨_, by simpa [idxL, AffOp.evalAct] using evalThreadOrig_cta_post hop⟩
          obtain ⟨origL, hLg⟩ := hLget
          obtain ⟨htFin0, _, hactL, hnumL⟩ := cta_ev_of_orig ht0 hfind hLg
          have hcL : (AS.toSyncModel q).contribObj? (⟨t0, htFin0⟩, idxL) = some (copyObjId (2 * (sb + t0 + ss * j))) := by
            simp [SyncModel.contribObj?, hactL]
          have hcw : (AS.toSyncModel q).waitObj? (e.1, 0) = some (copyObjId (2 * (sb + t0 + ss * j))) := by
            unfold SyncModel.waitObj? SyncModel.actAt SyncModel.act AffSpec.toSyncModel
            dsimp only; rw [hxsEq, hcpEq]; rfl
          have hnumW0 : (AS.toSyncPlan q).num (e.1, 0) = 0 := by
            unfold AffSpec.toSyncPlan; dsimp only; rw [hxsEq, hcpEq]; rfl
          have hprogLenE : 1 < ((AS.toSyncModel q).prog e.1).length := by
            unfold AffSpec.toSyncModel; dsimp only; rw [hxsEq, hcpEq]; simp
          have hbefLE : (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨t0, htFin0⟩, idxL) e := by
            have heEq : (e.1, 1) = e := Prod.ext rfl hi0.symm
            rw [← heEq]
            exact before_trans (before_of_phase hcL hcw (hnumL.trans hnumW0.symm))
              (before_of_prog_lt (by omega) hprogLenE)
          refine ⟨t0, gi, sec, j, oi, idxL, g, .tmaCopy ob.objId sb ss byts num' r', num',
            ht0, hsec, hfind, hgMem,
            fun hs => by obtain ⟨rfl, hp⟩ := h0 hs; exact ⟨rfl, (List.getElem?_eq_some_iff.mp hp).1, hp⟩,
            fun hs => by obtain ⟨lp, hlp, hj, hp⟩ := h1 hs; exact ⟨lp, hlp, hj, (List.getElem?_eq_some_iff.mp hp).1, hp⟩,
            fun hs => by obtain ⟨rfl, hp⟩ := h2 hs; exact ⟨rfl, (List.getElem?_eq_some_iff.mp hp).1, hp⟩,
            rfl, rfl, hnumEq, fun htFin idxW hlt hbd => ?_⟩
          exact before_trans (before_of_prog_lt hlt hbd) (by simpa using hbefLE)
  -- Helper: classify any wait event `w` on a static object `ob ∈ AS.objects`
  have hclassifyWait : ∀ (ob : AffObj) (hobMem : ob ∈ AS.objects) (w : SyncEv (AS.evalAllThreads q).size),
      (AS.toSyncModel q).waitObj? w = some ob.objId →
      ∃ (gi sec j oi : Nat) (g : AffGroup) (op : AffOp) (numW : Aff),
        w.1.1 < AS.ntid ∧ sec < 3 ∧
        AS.groups.zipIdx.find? (fun x => x.1.threads.contains w.1.1) = some (g, gi) ∧
        g ∈ AS.groups ∧
        (sec = 0 → j = 0 ∧ oi < g.pre.length ∧ g.pre[oi]? = some op) ∧
        (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length ∧ lp.body[oi]? = some op) ∧
        (sec = 2 → j = 0 ∧ oi < g.post.length ∧ g.post[oi]? = some op) ∧
        w.2 = (if sec = 0 then oi
          else if sec = 1 then g.pre.length + j * (match g.loop? with | some lp => lp.body.length | none => 0) + oi
          else g.pre.length + (match g.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oi) ∧
        op.waitMatch? = some (ob.objId, numW) ∧
        (AS.toSyncPlan q).num w = numW.eval q j := by
    intro ob hobMem w hwb
    have ⟨_, _, ho2, ho3, _, _, _⟩ := hobjCutsInfo ob hobMem
    have hwbAct := SyncModel.waitObj?_eq.mp hwb
    have hltW : w.2 < ((AS.toSyncModel q).prog w.1).length := by
      rcases hwbAct with ⟨p, hact⟩ | hact <;>
        (unfold SyncModel.actAt SyncModel.act at hact; by_contra hge; rw [List.getElem?_eq_none (by omega)] at hact; cases hact)
    have hltO : w.1.1 < (AS.evalAllThreadsOrig q).size := by omega
    have hxsEq : (AS.evalAllThreads q)[w.1.1]'w.1.2 =
        ((AS.evalAllThreadsOrig q)[w.1.1]'hltO).map (·.2) := by
      have := congrArg (fun arr => arr[w.1.1]?) hstrip
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem w.1.2, Array.getElem?_eq_getElem hltO,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hlt2 : w.2 < ((AS.evalAllThreadsOrig q)[w.1.1]'hltO).length := by
      unfold AffSpec.toSyncModel at hltW; dsimp only at hltW
      rw [hxsEq, List.length_map, List.length_map] at hltW; exact hltW
    have hxs : (AS.evalAllThreadsOrig q)[w.1.1]? = some ((AS.evalAllThreadsOrig q)[w.1.1]'hltO) :=
      Array.getElem?_eq_getElem hltO
    rcases hval : ((AS.evalAllThreadsOrig q)[w.1.1]'hltO)[w.2]'hlt2 with ⟨orig, act, num⟩
    have hget : ((AS.evalAllThreadsOrig q)[w.1.1]'hltO)[w.2]? = some (orig, act, num) := by
      rw [List.getElem?_eq_getElem hlt2, hval]
    have hactW : (∃ p, act = .waitParity ob.objId p) ∨ act = .waitRound ob.objId := by
      rcases hwbAct with ⟨p, hact⟩ | hact
      · unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
        rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact
        exact Or.inl ⟨p, hact⟩
      · unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
        rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact
        exact Or.inr hact
    have hnumEq : (AS.toSyncPlan q).num w = num := by
      unfold AffSpec.toSyncPlan; dsimp only; rw [hxsEq, List.getElem?_map, hget]; rfl
    rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨ht, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, _, _, _, _, _, hcpMem⟩
    · have ⟨_, hgMem⟩ := hgrpOfFind hfind
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      rw [hxsDef] at hget
      rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
        ⟨hoiLt, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, hj, hoiLt, hidxW, op, hop, _, hEv⟩ | ⟨oi, hidxW, hoiLt, op, hop, _, hEv⟩
      · cases op with
        | waitParity o' p' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          have hoEq : o' = ob.objId := by
            rcases hactW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; injection hp
            · rw [hEv.1] at hr; cases hr
          subst o'
          exact ⟨gi, 0, 0, w.2, g, .waitParity ob.objId p' num' r', num', ht, by omega, hfind, hgMem,
            fun _ => ⟨rfl, hoiLt, hop⟩, fun h => absurd h (by omega), fun h => absurd h (by omega),
            by simp, rfl, hnumEq.trans hEv.2⟩
        | waitRound o' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          have hoEq : o' = ob.objId := by
            rcases hactW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; cases hp
            · rw [hEv.1] at hr; injection hr
          subst o'
          exact ⟨gi, 0, 0, w.2, g, .waitRound ob.objId num' r', num', ht, by omega, hfind, hgMem,
            fun _ => ⟨rfl, hoiLt, hop⟩, fun h => absurd h (by omega), fun h => absurd h (by omega),
            by simp, rfl, hnumEq.trans hEv.2⟩
        | wgWait w' rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          exfalso; rcases hactW with ⟨p, hp⟩ | hr
          · rw [hEv.1] at hp; injection hp with ho _; unfold wgObjId at ho; omega
          · rw [hEv.1] at hr; cases hr
        | _ =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          exfalso; rcases hactW with ⟨p, hp⟩ | hr <;> (rw [hEv.1] at *; cases ‹_›)
      · cases op with
        | waitParity o' p' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          have hoEq : o' = ob.objId := by
            rcases hactW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; injection hp
            · rw [hEv.1] at hr; cases hr
          subst o'
          exact ⟨gi, 1, j, oi, g, .waitParity ob.objId p' num' r', num', ht, by omega, hfind, hgMem,
            fun h => absurd h (by omega), fun _ => ⟨lp, hlp, hj, hoiLt, hop⟩, fun h => absurd h (by omega),
            by simp [hlp, hidxW], rfl, hnumEq.trans hEv.2⟩
        | waitRound o' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          have hoEq : o' = ob.objId := by
            rcases hactW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; cases hp
            · rw [hEv.1] at hr; injection hr
          subst o'
          exact ⟨gi, 1, j, oi, g, .waitRound ob.objId num' r', num', ht, by omega, hfind, hgMem,
            fun h => absurd h (by omega), fun _ => ⟨lp, hlp, hj, hoiLt, hop⟩, fun h => absurd h (by omega),
            by simp [hlp, hidxW], rfl, hnumEq.trans hEv.2⟩
        | wgWait w' rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          exfalso; rcases hactW with ⟨p, hp⟩ | hr
          · rw [hEv.1] at hp; injection hp with ho _; unfold wgObjId at ho; omega
          · rw [hEv.1] at hr; cases hr
        | _ =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          exfalso; rcases hactW with ⟨p, hp⟩ | hr <;> (rw [hEv.1] at *; cases ‹_›)
      · cases op with
        | waitParity o' p' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          have hoEq : o' = ob.objId := by
            rcases hactW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; injection hp
            · rw [hEv.1] at hr; cases hr
          subst o'
          exact ⟨gi, 2, 0, oi, g, .waitParity ob.objId p' num' r', num', ht, by omega, hfind, hgMem,
            fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ⟨rfl, hoiLt, hop⟩,
            by simp [hidxW], rfl, hnumEq.trans hEv.2⟩
        | waitRound o' num' r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          have hoEq : o' = ob.objId := by
            rcases hactW with ⟨p, hp⟩ | hr
            · rw [hEv.1] at hp; cases hp
            · rw [hEv.1] at hr; injection hr
          subst o'
          exact ⟨gi, 2, 0, oi, g, .waitRound ob.objId num' r', num', ht, by omega, hfind, hgMem,
            fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ⟨rfl, hoiLt, hop⟩,
            by simp [hidxW], rfl, hnumEq.trans hEv.2⟩
        | wgWait w' rd r' =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          exfalso; rcases hactW with ⟨p, hp⟩ | hr
          · rw [hEv.1] at hp; injection hp with ho _; unfold wgObjId at ho; omega
          · rw [hEv.1] at hr; cases hr
        | _ =>
          simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
          exfalso; rcases hactW with ⟨p, hp⟩ | hr <;> (rw [hEv.1] at *; cases ‹_›)
    · rw [hxsNil] at hget; cases hget
    · exfalso
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
      rw [hcpEq] at hget
      cases hi0 : w.2 with
      | zero =>
        rw [hi0] at hget; simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hactW with ⟨p, hp⟩ | hr
        · rw [← hget.2.1] at hp; injection hp with ho _
          have hm2 : ob.objId % 5 = 2 := by rw [← ho]; unfold copyObjId; omega
          exact ho2 hm2
        · rw [← hget.2.1] at hr; cases hr
      | succ i' =>
        rw [hi0] at hget; cases i' with
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
          rcases hactW with ⟨p, hp⟩ | hr <;> (rw [← hget.2.1] at *; cases ‹_›)
        | succ _ => simp at hget
  -- Helper: lookup zipIdx membership for `op` at `oi` in `ops`
  have hmemZip : ∀ {α : Type} {ops : List α} {oi : Nat} {op : α}, ops[oi]? = some op → (op, oi) ∈ ops.zipIdx := by
    intro α ops oi op hget
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
    have hk' : oi < ops.zipIdx.length := by simpa using hlt
    simpa [List.getElem_zipIdx, heq] using List.getElem_mem hk'
  -- Helper: any undeclared object (`find? = none`) has all contribs at `num = 0` and `phases ≤ 1`!
  have hundeclNum0 : ∀ o e, AS.objects.find? (·.objId == o) = none →
      (AS.toSyncModel q).contribObj? e = some o → (AS.toSyncPlan q).num e = 0 := by
    intro o e hfo hce
    have hbd := (hExact.contrib o e hce)
    -- Wait: if `o` is undeclared, its `phases` is `0` or `1`; wait we want `num = 0` directly!
    obtain ⟨amt, hact⟩ := SyncModel.contribObj?_eq.mp hce
    have hltE : e.2 < ((AS.toSyncModel q).prog e.1).length := by
      unfold SyncModel.actAt SyncModel.act at hact
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hact; cases hact
    have hltO : e.1.1 < (AS.evalAllThreadsOrig q).size := by omega
    have hxsEq : (AS.evalAllThreads q)[e.1.1]'e.1.2 =
        ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).map (·.2) := by
      have := congrArg (fun arr => arr[e.1.1]?) hstrip
      simp only [Array.getElem?_map, Array.getElem?_eq_getElem e.1.2, Array.getElem?_eq_getElem hltO,
        Option.map_some, Option.some.injEq] at this
      exact this.symm
    have hlt2 : e.2 < ((AS.evalAllThreadsOrig q)[e.1.1]'hltO).length := by
      unfold AffSpec.toSyncModel at hltE; dsimp only at hltE
      rw [hxsEq, List.length_map, List.length_map] at hltE; exact hltE
    have hxs : (AS.evalAllThreadsOrig q)[e.1.1]? = some ((AS.evalAllThreadsOrig q)[e.1.1]'hltO) :=
      Array.getElem?_eq_getElem hltO
    rcases hval : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]'hlt2 with ⟨orig, act, num⟩
    have hget : ((AS.evalAllThreadsOrig q)[e.1.1]'hltO)[e.2]? = some (orig, act, num) := by
      rw [List.getElem?_eq_getElem hlt2, hval]
    have hactEq : act = .contrib o amt := by
      unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
      rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
      simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact; exact hact
    have hnumEq : (AS.toSyncPlan q).num e = num := by
      unfold AffSpec.toSyncPlan; dsimp only; rw [hxsEq, List.getElem?_map, hget]; rfl
    rw [hnumEq]
    have hdeclContra : ∀ num' r' tQ tC, (o, num', r', tQ, tC) ∈ AS.staticContribSites → False := by
      intro num' r' tQ tC hm
      obtain ⟨ob, hobMem, hobEq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hstDeclared _ hm)
      exact absurd hobEq (List.find?_eq_none.mp hfo ob hobMem)
    rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨_, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, _, _, gi, g, hfind, hcpMem⟩
    · have ⟨_, hgMem⟩ := hgrpOfFind hfind
      have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
      rw [hxsDef] at hget
      rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
        ⟨_, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, _, _, _, op, hop, _, hEv⟩ | ⟨_, _, _, op, hop, _, hEv⟩
      · cases op with
        | tmaCopy _ _ _ _ _ _ | wgIssue _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; exact hEv.2
        | contrib o' _ num' r' =>
          simp [AffOp.evalAct, hactEq] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
          exact (hdeclContra num' r' 0 1 (by
            unfold AffSpec.staticContribSites
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
              (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩)).elim
        | _ => simp [AffOp.evalAct, hactEq] at hEv
      · cases op with
        | tmaCopy _ _ _ _ _ _ | wgIssue _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; exact hEv.2
        | contrib o' _ num' r' =>
          simp [AffOp.evalAct, hactEq] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
          exact (hdeclContra num' r' lp.tQ lp.tC (by
            unfold AffSpec.staticContribSites
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
              (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [hlp]⟩))⟩)).elim
        | _ => simp [AffOp.evalAct, hactEq] at hEv
      · cases op with
        | tmaCopy _ _ _ _ _ _ | wgIssue _ _ _ => simp [AffOp.evalAct, hactEq] at hEv; exact hEv.2
        | contrib o' _ num' r' =>
          simp [AffOp.evalAct, hactEq] at hEv; obtain ⟨⟨rfl, _⟩, _⟩ := hEv
          exact (hdeclContra num' r' 0 1 (by
            unfold AffSpec.staticContribSites
            exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
              (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩)).elim
        | _ => simp [AffOp.evalAct, hactEq] at hEv
    · rw [hxsNil] at hget; cases hget
    · exfalso
      have ⟨_, hgMem⟩ := hgrpOfFind hfind
      obtain ⟨sec, j, oi, o', sb, ss, byts, num', r', hsec, h0, h1, h2, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
      rw [hcpEq] at hget
      cases hi0 : e.2 with
      | zero => rw [hi0] at hget; simp [hactEq] at hget
      | succ i' =>
        rw [hi0] at hget; cases i' with
        | succ _ => simp at hget
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq,
            hactEq, SyncAct.contrib.injEq] at hget
          obtain ⟨_, ⟨ho'Eq, _⟩, _⟩ := hget; subst o'
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · obtain ⟨rfl, hop⟩ := h0 rfl
            exact hdeclContra num' (r'.add (Aff.const 2)) 0 1 (by
              unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩))⟩)
          · obtain ⟨lp, hlp, _, hop⟩ := h1 rfl
            exact hdeclContra num' (r'.add (Aff.const 2)) lp.tQ lp.tC (by
              unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_left _ (List.mem_append_right _
                (by rw [hlp]; exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, by simp [hlp]⟩))⟩)
          · obtain ⟨rfl, hop⟩ := h2 rfl
            exact hdeclContra num' (r'.add (Aff.const 2)) 0 1 (by
              unfold AffSpec.staticContribSites
              exact List.mem_flatMap.mpr ⟨g, hgMem, List.mem_append_right _
                (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hop, rfl⟩)⟩)
  constructor
  · -- G1: `NoEarlyArrival`
    intro o x y hcx hcy hnumXY
    cases hfo : AS.objects.find? (·.objId == o) with
    | none =>
      have hx0 := hundeclNum0 o x hfo hcx
      have hy0 := hundeclNum0 o y hfo hcy
      omega
    | some ob =>
      have hobMem := List.mem_of_find?_eq_some hfo
      have hoEq : ob.objId = o := beq_iff_eq.mp (by simpa using List.find?_some hfo)
      subst o
      have hxb := hExact.contrib ob.objId x hcx
      have hyb := hExact.contrib ob.objId y hcy
      have hphEq : ((AS.toSyncPlan q).phases ob.objId : ℤ) = ((ob.phases.eval q 0).toNat : ℤ) := by
        unfold AffSpec.toSyncPlan; dsimp only; rw [hfo]
      have ⟨hstepPos, hphAJ0, _, _, hhead0, hlastPh, hphNN⟩ := hobjCutsInfo ob hobMem
      obtain ⟨t0, gi, sec, j, oi, idxY, g, op, numY, ht0, hsec, hfind, hgMem, h0, h1, h2, hidxDef, hcm, hnumY, hbefY⟩ :=
        hclassifyContrib ob hobMem y hcy
      have hsecDom : (sec = 0 → j = 0 ∧ oi < g.pre.length) ∧
          (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length) ∧
          (sec = 2 → j = 0 ∧ oi < g.post.length) :=
        ⟨fun h => let ⟨a, b, _⟩ := h0 h; ⟨a, b⟩,
         fun h => let ⟨lp, a, b, c, _⟩ := h1 h; ⟨lp, a, b, c⟩,
         fun h => let ⟨a, b, _⟩ := h2 h; ⟨a, b⟩⟩
      have hordOb := hordAll ob hobMem
      unfold AffSpec.checkObjOrderRule at hordOb
      cases hrule : ob.rule with
      | singleShot =>
        rw [hrule] at hordOb
        simp only [Bool.and_eq_true] at hordOb
        have hphLe1 := Aff.leQ_sound hordOb.1 hq
        have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
        rw [hc1] at hphLe1
        have hgChk := List.all_eq_true.mp hordOb.2 g hgMem
        simp only [Bool.and_eq_true] at hgChk
        have hle0 : numY.eval q j ≤ 0 := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · obtain ⟨rfl, _, hop⟩ := h0 rfl
            have hok := List.all_eq_true.mp hgChk.1.1 op (List.mem_of_getElem? hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok
            have hle := Aff.leOn_sound (j := 0) hok.1 hq (by simp [AffGroup.secDom])
            simpa [Aff.eval, Aff.const] using hle
          · obtain ⟨lp, hlp, hj, _, hop⟩ := h1 rfl
            have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
            simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
            have hlpChk := hgChk.1.2; rw [hlp] at hlpChk
            have hok := List.all_eq_true.mp hlpChk op (List.mem_of_getElem? hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok
            have hle := Aff.leOn_sound (j := j) hok.1 hq (by simp [AffGroup.secDom, hlp]; omega)
            simpa [Aff.eval, Aff.const] using hle
          · obtain ⟨rfl, _, hop⟩ := h2 rfl
            have hok := List.all_eq_true.mp hgChk.2 op (List.mem_of_getElem? hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok
            have hle := Aff.leOn_sound (j := 0) hok.1 hq (by simp [AffGroup.secDom])
            simpa [Aff.eval, Aff.const] using hle
        have hx0 := hxb.2.1; omega
      | selfSync =>
        rw [hrule] at hordOb
        have hgChk := List.all_eq_true.mp hordOb g hgMem
        simp only [Bool.and_eq_true] at hgChk
        have hpw : g.hasPriorWaitFrom 1 sec oi numY ob.objId (numY.add (Aff.const (-1))) = true := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · obtain ⟨_, _, hop⟩ := h0 rfl
            have hok := List.all_eq_true.mp hgChk.1.1 (op, oi) (hmemZip hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok; exact hok.1
          · obtain ⟨lp, hlp, _, _, hop⟩ := h1 rfl
            have hlpChk := hgChk.1.2; rw [hlp] at hlpChk
            have hok := List.all_eq_true.mp hlpChk (op, oi) (hmemZip hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok; exact hok.1
          · obtain ⟨_, _, hop⟩ := h2 rfl
            have hok := List.all_eq_true.mp hgChk.2 (op, oi) (hmemZip hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok; exact hok.1
        obtain ⟨htFin, idxW, hltW, hbdY, hwW, hnumW⟩ :=
          hasPriorWaitFrom_sound hq hpart ht0 hfind hsec hidxDef hsecDom (by omega) hpw
        have hnumXW : (AS.toSyncPlan q).num x = (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxW) := by
          rw [hnumW, Aff.eval_add]; simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnumY ⊢; omega
        exact before_trans (before_of_phase hcx hwW hnumXW) (hbefY htFin idxW hltW hbdY)
      | pairPingPong oBack delta midGrp prodGrp =>
        rw [hrule] at hordOb
        have ⟨hord123, _⟩ := Bool.and_eq_true_iff.mp hordOb
        have ⟨hord12, _⟩ := Bool.and_eq_true_iff.mp hord123
        have ⟨hcontribsOk, hmidOk⟩ := Bool.and_eq_true_iff.mp hord12
        have hgChk := List.all_eq_true.mp hcontribsOk g hgMem
        simp only [Bool.and_eq_true] at hgChk
        have hpwOr : g.hasPriorWaitFrom 1 sec oi numY ob.objId (numY.add (Aff.const (-1))) = true ∨
            g.hasPriorWaitFrom 1 sec oi numY oBack (numY.add (Aff.const delta)) = true := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · obtain ⟨_, _, hop⟩ := h0 rfl
            have hok := List.all_eq_true.mp hgChk.1.1 (op, oi) (hmemZip hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
            exact hok.elim Or.inr (fun h => Or.inl h.2)
          · obtain ⟨lp, hlp, _, _, hop⟩ := h1 rfl
            have hlpChk := hgChk.1.2; rw [hlp] at hlpChk
            have hok := List.all_eq_true.mp hlpChk (op, oi) (hmemZip hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
            exact hok.elim Or.inr (fun h => Or.inl h.2)
          · obtain ⟨_, _, hop⟩ := h2 rfl
            have hok := List.all_eq_true.mp hgChk.2 (op, oi) (hmemZip hop)
            simp only [hcm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
            exact hok.elim Or.inr (fun h => Or.inl h.2)
        rcases hpwOr with hpwSelf | hpwBack
        · obtain ⟨htFin, idxW, hltW, hbdY, hwW, hnumW⟩ :=
            hasPriorWaitFrom_sound hq hpart ht0 hfind hsec hidxDef hsecDom (by omega) hpwSelf
          have hnumXW : (AS.toSyncPlan q).num x = (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxW) := by
            rw [hnumW, Aff.eval_add]; simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnumY ⊢; omega
          exact before_trans (before_of_phase hcx hwW hnumXW) (hbefY htFin idxW hltW hbdY)
        · -- Ping-pong chain: `x → wMid (gMid: wait ob @ numX) < cBack (gMid: contrib oBack @ numX+1+delta) → wBack (g: wait oBack @ numY+delta) < y`!
          obtain ⟨htFin, idxWB, hltWB, hbdY, hwWB, hnumWB⟩ :=
            hasPriorWaitFrom_sound hq hpart ht0 hfind hsec hidxDef hsecDom (by omega) hpwBack
          set strictLtPh : Bool :=
            AS.groups.all fun g' =>
              let chkSec (sec' : Nat) (ops' : List AffOp) : Bool :=
                let (tQ', tC') := g'.secDom sec'
                ops'.all fun op' =>
                  match op'.staticContribMatch? with
                  | some (o', num') => if o' == ob.objId then Aff.ltOn num' ob.phases tQ' tC' else true
                  | none => true
              chkSec 0 g'.pre &&
              (match g'.loop? with | none => true | some lp' => chkSec 1 lp'.body) &&
              chkSec 2 g'.post
          set midBound : Aff := if strictLtPh then ob.phases else ob.phases.add (Aff.const 1)
          set midMaxK : Aff := if strictLtPh then ob.phases.add (Aff.const (-1)) else ob.phases
          cases hgMid : AS.groups[midGrp]? with
          | none => rw [hgMid] at hmidOk; cases hmidOk
          | some gMid =>
            rw [hgMid] at hmidOk
            have ⟨hmidNE, hmidCov⟩ := Bool.and_eq_true_iff.mp hmidOk
            rw [Bool.not_eq_true'] at hmidNE
            have hgMidMem : gMid ∈ AS.groups := List.mem_of_getElem? hgMid
            cases htMidL : gMid.threads with
            | nil => rw [htMidL] at hmidNE; cases hmidNE
            | cons tMid _ =>
              have ⟨htMidLt, hfindMid⟩ := find_of_group_mem (t := tMid) hpart hgMid (by rw [htMidL]; exact List.mem_cons_self)
              have hXltPh : (AS.toSyncPlan q).num x < ob.phases.eval q 0 := by
                have hyLe := hyb.2.2; rw [hphEq] at hyLe
                have htoN : ((ob.phases.eval q 0).toNat : ℤ) = ob.phases.eval q 0 := Int.toNat_of_nonneg hphNN
                rw [htoN] at hyLe; linarith
              have hStrictImp : strictLtPh = true → numY.eval q j < ob.phases.eval q 0 := by
                intro hst
                have hgSt := List.all_eq_true.mp hst g hgMem
                simp only [Bool.and_eq_true] at hgSt
                have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
                rcases hsec3 with rfl | rfl | rfl
                · obtain ⟨rfl, _, hop⟩ := h0 rfl
                  have hok := List.all_eq_true.mp hgSt.1.1 op (List.mem_of_getElem? hop)
                  simp only [hcm, BEq.rfl, ↓reduceIte] at hok
                  have hlt := Aff.ltOn_sound (j := 0) hok hq (by simp [AffGroup.secDom])
                  simpa [Aff.eval, hphAJ0] using hlt
                · obtain ⟨lp, hlp, hj, _, hop⟩ := h1 rfl
                  have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
                  simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
                  have hlpSt := hgSt.1.2; rw [hlp] at hlpSt
                  have hok := List.all_eq_true.mp hlpSt op (List.mem_of_getElem? hop)
                  simp only [hcm, BEq.rfl, ↓reduceIte] at hok
                  have hlt := Aff.ltOn_sound (j := j) hok hq (by simp [AffGroup.secDom, hlp]; omega)
                  simpa [Aff.eval, hphAJ0] using hlt
                · obtain ⟨rfl, _, hop⟩ := h2 rfl
                  have hok := List.all_eq_true.mp hgSt.2 op (List.mem_of_getElem? hop)
                  simp only [hcm, BEq.rfl, ↓reduceIte] at hok
                  have hlt := Aff.ltOn_sound (j := 0) hok hq (by simp [AffGroup.secDom])
                  simpa [Aff.eval, hphAJ0] using hlt
              have hXltMax : (AS.toSyncPlan q).num x < midMaxK.eval q 0 := by
                cases hst : strictLtPh with
                | false => simpa [midMaxK, hst] using hXltPh
                | true =>
                  have hyLt := hStrictImp hst
                  simp only [midMaxK, hst, ↓reduceIte, Aff.eval_add]
                  have hc1 : (Aff.const (-1)).eval q 0 = -1 := by simp [Aff.eval, Aff.const]
                  linarith
              have hmidTripPos : ∀ (secM : Nat) (numM : Aff) (tQM : Nat) (tCM : ℤ),
                  (secM, numM, tQM, tCM) ∈
                    ((let midSites (sec : Nat) (ops : List AffOp) :=
                        let (tQ, tC) := gMid.secDom sec
                        ops.zipIdx.filterMap fun (op, oi) =>
                          match op.waitMatch? with
                          | some (o', num) =>
                            if o' == ob.objId && gMid.hasLaterContrib sec oi midBound num oBack (num.add (Aff.const (1 + delta)))
                            then some (sec, num, tQ, tC) else none
                          | none => none
                      midSites 0 gMid.pre ++
                      (match gMid.loop? with | none => [] | some lp => midSites 1 lp.body) ++
                      midSites 2 gMid.post)) →
                  secM = 1 → 1 ≤ (tQM : ℤ) * (q : ℤ) + tCM := by
                intro secM numM tQM tCM hsm hs1; subst hs1
                dsimp only at hsm
                rcases List.mem_append.mp hsm with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h1
                    cases hwm : op.waitMatch? with
                    | none => rw [hwm] at hf; cases hf
                    | some _ => rw [hwm] at hf; dsimp only at hf; split_ifs at hf <;> cases hf
                  · cases hlp : gMid.loop? with
                    | none => rw [hlp] at h2; cases h2
                    | some lp =>
                      rw [hlp] at h2
                      obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h2
                      have hT := Aff.leQ_sound ((hgrpsP gMid hgMidMem).2.2 lp hlp).2 hq
                      simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hT
                      cases hwm : op.waitMatch? with
                      | none => rw [hwm] at hf; cases hf
                      | some p =>
                        rcases p with ⟨o', num'⟩
                        rw [hwm] at hf; dsimp only at hf
                        by_cases hc : (o' == ob.objId && gMid.hasLaterContrib 1 oi midBound num' oBack (num'.add (Aff.const (1 + delta)))) = true
                        · rw [if_pos hc] at hf
                          injection hf with hf'; injection hf' with _ hr1; injection hr1 with _ hr2; injection hr2 with htQEq htCEq
                          simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at htQEq htCEq
                          subst htQEq; subst htCEq; exact hT
                        · rw [if_neg hc] at hf; cases hf
                · obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h3
                  cases hwm : op.waitMatch? with
                  | none => rw [hwm] at hf; cases hf
                  | some _ => rw [hwm] at hf; dsimp only at hf; split_ifs at hf <;> cases hf
              obtain ⟨secM, numM, tQM, tCM, jM, hsmM, hjM1, hjM0, hnumMEq⟩ :=
                checkSitesCover_sound hq hstepPos hhead0 hlastPh hmidCov hmidTripPos hxb.2.1 hxb.2.1 hXltPh hXltMax
              -- Extract the exact `(oiM, opM)` in `gMid` and its `hasLaterContrib` proof!
              have ⟨oiM, opM, hsecMLt, hdomM, hwmM, hlatM, hgetMid⟩ :
                  ∃ (oiM : Nat) (opM : AffOp), secM < 3 ∧
                    ((secM = 0 → jM = 0 ∧ oiM < gMid.pre.length) ∧
                     (secM = 1 → ∃ lp, gMid.loop? = some lp ∧ jM < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oiM < lp.body.length) ∧
                     (secM = 2 → jM = 0 ∧ oiM < gMid.post.length)) ∧
                    opM.waitMatch? = some (ob.objId, numM) ∧
                    gMid.hasLaterContrib secM oiM midBound numM oBack (numM.add (Aff.const (1 + delta))) = true ∧
                    ∃ origM, (gMid.evalThreadOrig midGrp tMid q).1[
                      if secM = 0 then oiM
                      else if secM = 1 then gMid.pre.length + jM * (match gMid.loop? with | some lp => lp.body.length | none => 0) + oiM
                      else gMid.pre.length + (match gMid.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiM]? =
                      some (origM, (opM.evalAct tMid q jM).1) := by
                dsimp only at hsmM
                have hzipGet : ∀ {ops : List AffOp} {op : AffOp} {oi : Nat},
                    (op, oi) ∈ ops.zipIdx → oi < ops.length ∧ ops[oi]? = some op := by
                  intro ops op oi hm
                  obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
                  simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
                  simp only [Nat.zero_add, Prod.mk.injEq] at hkz
                  rcases hkz with ⟨rfl, rfl⟩
                  exact ⟨hk, List.getElem?_eq_getElem hk⟩
                rcases List.mem_append.mp hsmM with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · obtain ⟨⟨opM, oiM⟩, hmz, hf⟩ := List.mem_filterMap.mp h1
                    have ⟨hoiLt, hop⟩ := hzipGet hmz
                    cases hwm : opM.waitMatch? with
                    | none => rw [hwm] at hf; cases hf
                    | some p =>
                      rcases p with ⟨o', n'⟩; rw [hwm] at hf; dsimp only at hf
                      by_cases hc : (o' == ob.objId && gMid.hasLaterContrib 0 oiM midBound n' oBack (n'.add (Aff.const (1 + delta)))) = true
                      · rw [if_pos hc] at hf; injection hf with hf'
                        injection hf' with hsEq hr1; injection hr1 with hnEq _
                        subst hsEq; subst hnEq
                        simp only [Bool.and_eq_true, beq_iff_eq] at hc
                        obtain ⟨rfl, hlat⟩ := hc
                        have hj0 := hjM0 (by omega); subst hj0
                        exact ⟨oiM, opM, by omega, ⟨fun _ => ⟨rfl, hoiLt⟩, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩,
                          hwm, hlat, _, by simpa using evalThreadOrig_cta_pre hop⟩
                      · rw [if_neg hc] at hf; cases hf
                  · cases hlp : gMid.loop? with
                    | none => rw [hlp] at h2; cases h2
                    | some lp =>
                      rw [hlp] at h2
                      obtain ⟨⟨opM, oiM⟩, hmz, hf⟩ := List.mem_filterMap.mp h2
                      have ⟨hoiLt, hop⟩ := hzipGet hmz
                      cases hwm : opM.waitMatch? with
                      | none => rw [hwm] at hf; cases hf
                      | some p =>
                        rcases p with ⟨o', n'⟩; rw [hwm] at hf; dsimp only at hf
                        by_cases hc : (o' == ob.objId && gMid.hasLaterContrib 1 oiM midBound n' oBack (n'.add (Aff.const (1 + delta)))) = true
                        · rw [if_pos hc] at hf; injection hf with hf'
                          injection hf' with hsEq hr1; injection hr1 with hnEq hr2
                          injection hr2 with htQEq htCEq
                          subst hsEq; subst hnEq
                          simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at htQEq htCEq
                          subst htQEq; subst htCEq
                          simp only [Bool.and_eq_true, beq_iff_eq] at hc
                          obtain ⟨rfl, hlat⟩ := hc
                          have hjLt := hjM1 rfl
                          exact ⟨oiM, opM, by omega, ⟨fun h => absurd h (by omega), fun _ => ⟨lp, rfl, hjLt, hoiLt⟩, fun h => absurd h (by omega)⟩,
                            hwm, hlat, _, by simpa [hlp] using evalThreadOrig_cta_loop hlp hjLt hop⟩
                        · rw [if_neg hc] at hf; cases hf
                · obtain ⟨⟨opM, oiM⟩, hmz, hf⟩ := List.mem_filterMap.mp h3
                  have ⟨hoiLt, hop⟩ := hzipGet hmz
                  cases hwm : opM.waitMatch? with
                  | none => rw [hwm] at hf; cases hf
                  | some p =>
                    rcases p with ⟨o', n'⟩; rw [hwm] at hf; dsimp only at hf
                    by_cases hc : (o' == ob.objId && gMid.hasLaterContrib 2 oiM midBound n' oBack (n'.add (Aff.const (1 + delta)))) = true
                    · rw [if_pos hc] at hf; injection hf with hf'
                      injection hf' with hsEq hr1; injection hr1 with hnEq _
                      subst hsEq; subst hnEq
                      simp only [Bool.and_eq_true, beq_iff_eq] at hc
                      obtain ⟨rfl, hlat⟩ := hc
                      have hj0 := hjM0 (by omega); subst hj0
                      exact ⟨oiM, opM, by omega, ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => ⟨rfl, hoiLt⟩⟩,
                        hwm, hlat, _, by simpa using evalThreadOrig_cta_post hop⟩
                    · rw [if_neg hc] at hf; cases hf
              set idxMid : Nat := if secM = 0 then oiM
                else if secM = 1 then gMid.pre.length + jM * (match gMid.loop? with | some lp => lp.body.length | none => 0) + oiM
                else gMid.pre.length + (match gMid.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiM
              obtain ⟨origM, hgetM⟩ := hgetMid
              obtain ⟨htFinM, _, hactM, hnumM⟩ := cta_ev_of_orig htMidLt hfindMid hgetM
              have hwMid : (AS.toSyncModel q).waitObj? (⟨tMid, htFinM⟩, idxMid) = some ob.objId := by
                cases opM with
                | waitParity o' p' n' r' =>
                  simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwmM
                  obtain ⟨rfl, rfl⟩ := hwmM; simp [SyncModel.waitObj?, hactM, AffOp.evalAct]
                | waitRound o' n' r' =>
                  simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwmM
                  obtain ⟨rfl, rfl⟩ := hwmM; simp [SyncModel.waitObj?, hactM, AffOp.evalAct]
                | _ => simp [AffOp.waitMatch?] at hwmM
              have hnumMid : (AS.toSyncPlan q).num (⟨tMid, htFinM⟩, idxMid) = numM.eval q jM := by
                cases opM with
                | waitParity o' p' n' r' =>
                  simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwmM
                  obtain ⟨rfl, rfl⟩ := hwmM; rw [hnumM]; rfl
                | waitRound o' n' r' =>
                  simp only [AffOp.waitMatch?, Option.some.injEq, Prod.mk.injEq] at hwmM
                  obtain ⟨rfl, rfl⟩ := hwmM; rw [hnumM]; rfl
                | _ => simp [AffOp.waitMatch?] at hwmM
              have hmidBdAJ0 : midBound.aJ = 0 := by
                cases hst : strictLtPh <;> simp [midBound, hst, Aff.add, Aff.const, hphAJ0]
              have hbd1Lt : numM.eval q jM + 1 < midBound.eval q 0 := by
                cases hst : strictLtPh with
                | true =>
                  have hyLt := hStrictImp hst
                  simp only [midBound, hst, ↓reduceIte]; linarith
                | false =>
                  simp only [midBound, hst, Bool.false_eq_true, ↓reduceIte, Aff.eval_add]
                  have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
                  linarith
              obtain ⟨htFinM', eCB, hcCB, hnumCB, hbefMidCB⟩ :=
                hasLaterContrib_sound hq hpart hmidBdAJ0 htMidLt hfindMid hsecMLt rfl hdomM hbd1Lt hlatM
              have hnumXMid : (AS.toSyncPlan q).num x = (AS.toSyncPlan q).num (⟨tMid, htFinM⟩, idxMid) := by
                rw [hnumMid, hnumMEq]
              have hnumCBWB : (AS.toSyncPlan q).num eCB = (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxWB) := by
                rw [hnumCB, hnumWB, Aff.eval_add, Aff.eval_add]
                simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnumY hnumMEq ⊢; omega
              exact before_trans (before_of_phase hcx hwMid hnumXMid)
                (before_trans (by simpa using hbefMidCB)
                  (before_trans (before_of_phase hcCB hwWB hnumCBWB) (hbefY htFin idxWB hltWB hbdY)))
      | ringPingPong hops prodGrp prodHopIdx =>
        rw [hrule] at hordOb
        cases hops with
        | nil => cases hordOb
        | cons hdH restH =>
          rcases hdH with ⟨gFirst, oFirst, dFirst⟩
          dsimp only at hordOb
          cases hmProd : (ringMilestones 0 ((gFirst, oFirst, dFirst) :: restH))[prodHopIdx]? with
          | none => rw [hmProd] at hordOb; cases hordOb
          | some pProd =>
            rw [hmProd] at hordOb; dsimp only at hordOb
            have ⟨hord123, _⟩ := Bool.and_eq_true_iff.mp hordOb
            have ⟨hord12, _⟩ := Bool.and_eq_true_iff.mp hord123
            have ⟨hcontribsOk, hhopsOk⟩ := Bool.and_eq_true_iff.mp hord12
            have hgChk := List.all_eq_true.mp hcontribsOk g hgMem
            simp only [Bool.and_eq_true] at hgChk
            have hpwOr : g.hasPriorWaitFrom 1 sec oi numY ob.objId (numY.add (Aff.const (-1))) = true ∨
                ∃ oM sM, (oM, sM) ∈ ringMilestones 0 ((gFirst, oFirst, dFirst) :: restH) ∧
                  g.hasPriorWaitFrom 1 sec oi numY oM (numY.add (Aff.const (sM - 1))) = true := by
              have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
              rcases hsec3 with rfl | rfl | rfl
              · obtain ⟨_, _, hop⟩ := h0 rfl
                have hok := List.all_eq_true.mp hgChk.1.1 (op, oi) (hmemZip hop)
                simp only [hcm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hok
                exact hok.elim (fun h => Or.inl h.2) (fun ⟨⟨oM, sM⟩, hm, hp⟩ => Or.inr ⟨oM, sM, hm, hp⟩)
              · obtain ⟨lp, hlp, _, _, hop⟩ := h1 rfl
                have hlpChk := hgChk.1.2; rw [hlp] at hlpChk
                have hok := List.all_eq_true.mp hlpChk (op, oi) (hmemZip hop)
                simp only [hcm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hok
                exact hok.elim (fun h => Or.inl h.2) (fun ⟨⟨oM, sM⟩, hm, hp⟩ => Or.inr ⟨oM, sM, hm, hp⟩)
              · obtain ⟨_, _, hop⟩ := h2 rfl
                have hok := List.all_eq_true.mp hgChk.2 (op, oi) (hmemZip hop)
                simp only [hcm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hok
                exact hok.elim (fun h => Or.inl h.2) (fun ⟨⟨oM, sM⟩, hm, hp⟩ => Or.inr ⟨oM, sM, hm, hp⟩)
            rcases hpwOr with hpwSelf | ⟨oM, sM, hmM, hpwM⟩
            · obtain ⟨htFin, idxW, hltW, hbdY, hwW, hnumW⟩ :=
                hasPriorWaitFrom_sound hq hpart ht0 hfind hsec hidxDef hsecDom (by omega) hpwSelf
              have hnumXW : (AS.toSyncPlan q).num x = (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxW) := by
                rw [hnumW, Aff.eval_add]; simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnumY ⊢; omega
              exact before_trans (before_of_phase hcx hwW hnumXW) (hbefY htFin idxW hltW hbdY)
            · obtain ⟨htFin, idxWM, hltWM, hbdY, hwWM, hnumWM⟩ :=
                hasPriorWaitFrom_sound hq hpart ht0 hfind hsec hidxDef hsecDom (by omega) hpwM
              set strictLtPh : Bool :=
                AS.groups.all fun g' =>
                  let chkSec (sec' : Nat) (ops' : List AffOp) : Bool :=
                    let (tQ', tC') := g'.secDom sec'
                    ops'.all fun op' =>
                      match op'.staticContribMatch? with
                      | some (o', num') => if o' == ob.objId then Aff.ltOn num' ob.phases tQ' tC' else true
                      | none => true
                  chkSec 0 g'.pre &&
                  (match g'.loop? with | none => true | some lp' => chkSec 1 lp'.body) &&
                  chkSec 2 g'.post
              set midBound : Aff := if strictLtPh then ob.phases else ob.phases.add (Aff.const 1)
              set midMaxK : Aff := if strictLtPh then ob.phases.add (Aff.const (-1)) else ob.phases
              have hXltPh : (AS.toSyncPlan q).num x < ob.phases.eval q 0 := by
                have hyLe := hyb.2.2; rw [hphEq] at hyLe
                have htoN : ((ob.phases.eval q 0).toNat : ℤ) = ob.phases.eval q 0 := Int.toNat_of_nonneg hphNN
                rw [htoN] at hyLe; linarith
              have hStrictImp : strictLtPh = true → numY.eval q j < ob.phases.eval q 0 := by
                intro hst
                have hgSt := List.all_eq_true.mp hst g hgMem
                simp only [Bool.and_eq_true] at hgSt
                have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
                rcases hsec3 with rfl | rfl | rfl
                · obtain ⟨rfl, _, hop⟩ := h0 rfl
                  have hok := List.all_eq_true.mp hgSt.1.1 op (List.mem_of_getElem? hop)
                  simp only [hcm, BEq.rfl, ↓reduceIte] at hok
                  have hlt := Aff.ltOn_sound (j := 0) hok hq (by simp [AffGroup.secDom])
                  simpa [Aff.eval, hphAJ0] using hlt
                · obtain ⟨lp, hlp, hj, _, hop⟩ := h1 rfl
                  have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
                  simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
                  have hlpSt := hgSt.1.2; rw [hlp] at hlpSt
                  have hok := List.all_eq_true.mp hlpSt op (List.mem_of_getElem? hop)
                  simp only [hcm, BEq.rfl, ↓reduceIte] at hok
                  have hlt := Aff.ltOn_sound (j := j) hok hq (by simp [AffGroup.secDom, hlp]; omega)
                  simpa [Aff.eval, hphAJ0] using hlt
                · obtain ⟨rfl, _, hop⟩ := h2 rfl
                  have hok := List.all_eq_true.mp hgSt.2 op (List.mem_of_getElem? hop)
                  simp only [hcm, BEq.rfl, ↓reduceIte] at hok
                  have hlt := Aff.ltOn_sound (j := 0) hok hq (by simp [AffGroup.secDom])
                  simpa [Aff.eval, hphAJ0] using hlt
              have hXltMax : (AS.toSyncPlan q).num x < midMaxK.eval q 0 := by
                cases hst : strictLtPh with
                | false => simpa [midMaxK, hst] using hXltPh
                | true =>
                  have hyLt := hStrictImp hst
                  simp only [midMaxK, hst, ↓reduceIte, Aff.eval_add]
                  have hc1 : (Aff.const (-1)).eval q 0 = -1 := by simp [Aff.eval, Aff.const]
                  linarith
              have hmidBdAJ0 : midBound.aJ = 0 := by
                cases hst : strictLtPh <;> simp [midBound, hst, Aff.add, Aff.const, hphAJ0]
              have hXbd : (AS.toSyncPlan q).num x + 1 < midBound.eval q 0 := by
                cases hst : strictLtPh with
                | true =>
                  have hyLt := hStrictImp hst
                  simp only [midBound, hst, ↓reduceIte]; linarith
                | false =>
                  simp only [midBound, hst, Bool.false_eq_true, ↓reduceIte, Aff.eval_add]
                  have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
                  linarith
              obtain ⟨eM, hcM, hnumM, hbefXM⟩ :=
                checkRingHops_sound hq hpart hstepPos hhead0 hlastPh hmidBdAJ0 hxb.2.1 hXltPh hXltMax hXbd
                  ((gFirst, oFirst, dFirst) :: restH) ob.objId 0 x oM sM hhopsOk hcx (by simp) hmM
              have hnumMWM : (AS.toSyncPlan q).num eM = (AS.toSyncPlan q).num (⟨t0, htFin⟩, idxWM) := by
                rw [hnumM, hnumWM, Aff.eval_add]
                simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnumY ⊢; omega
              exact before_trans hbefXM (before_trans (before_of_phase hcM hwWM hnumMWM) (hbefY htFin idxWM hltWM hbdY))
  · -- G2: `NoLapping`
    intro o w hwb hwLt
    cases hfo : AS.objects.find? (·.objId == o) with
    | none =>
      -- Undeclared object: `phases ≤ 1` and every wait on `copyObjId`/`wgObjId` has `num = 0`, so `0 + 1 < 1` is False!
      exfalso
      have hphLe1 : ((AS.toSyncPlan q).phases o : ℤ) ≤ 1 := by
        unfold AffSpec.toSyncPlan; dsimp only; rw [hfo]; dsimp only; split_ifs <;> omega
      -- Show `(AS.toSyncPlan q).num w = 0` for any wait on an undeclared object
      have hwbAct := SyncModel.waitObj?_eq.mp hwb
      have hltW : w.2 < ((AS.toSyncModel q).prog w.1).length := by
        rcases hwbAct with ⟨p, hact⟩ | hact <;>
          (unfold SyncModel.actAt SyncModel.act at hact; by_contra hge; rw [List.getElem?_eq_none (by omega)] at hact; cases hact)
      have hltO : w.1.1 < (AS.evalAllThreadsOrig q).size := by omega
      have hxsEq : (AS.evalAllThreads q)[w.1.1]'w.1.2 =
          ((AS.evalAllThreadsOrig q)[w.1.1]'hltO).map (·.2) := by
        have := congrArg (fun arr => arr[w.1.1]?) hstrip
        simp only [Array.getElem?_map, Array.getElem?_eq_getElem w.1.2, Array.getElem?_eq_getElem hltO,
          Option.map_some, Option.some.injEq] at this
        exact this.symm
      have hlt2 : w.2 < ((AS.evalAllThreadsOrig q)[w.1.1]'hltO).length := by
        unfold AffSpec.toSyncModel at hltW; dsimp only at hltW
        rw [hxsEq, List.length_map, List.length_map] at hltW; exact hltW
      have hxs : (AS.evalAllThreadsOrig q)[w.1.1]? = some ((AS.evalAllThreadsOrig q)[w.1.1]'hltO) :=
        Array.getElem?_eq_getElem hltO
      rcases hval : ((AS.evalAllThreadsOrig q)[w.1.1]'hltO)[w.2]'hlt2 with ⟨orig, act, num⟩
      have hget : ((AS.evalAllThreadsOrig q)[w.1.1]'hltO)[w.2]? = some (orig, act, num) := by
        rw [List.getElem?_eq_getElem hlt2, hval]
      have hactW : (∃ p, act = .waitParity o p) ∨ act = .waitRound o := by
        rcases hwbAct with ⟨p, hact⟩ | hact
        · unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
          rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
          simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact; exact Or.inl ⟨p, hact⟩
        · unfold SyncModel.actAt SyncModel.act AffSpec.toSyncModel at hact; dsimp only at hact
          rw [hxsEq, List.map_map, List.getElem?_map, hget] at hact
          simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hact; exact Or.inr hact
      have hnumEq : (AS.toSyncPlan q).num w = num := by
        unfold AffSpec.toSyncPlan; dsimp only; rw [hxsEq, List.getElem?_map, hget]; rfl
      have hstaticWaitDeclared : ∀ (g : AffGroup) (hgMem : g ∈ AS.groups) (sec : Nat) (op : AffOp),
          (sec = 0 → op ∈ g.pre) → (sec = 1 → ∃ lp, g.loop? = some lp ∧ op ∈ lp.body) → (sec = 2 → op ∈ g.post) →
          sec < 3 → (∀ p num r, op = .waitParity o p num r → False) ∧ (∀ num r, op = .waitRound o num r → False) := by
        intro g hgMem sec op h0m h1m h2m hsc
        unfold AffSpec.checkEnough at hen
        simp only [Bool.and_eq_true] at hen
        have hgEn := List.all_eq_true.mp hen.2 g hgMem
        simp only [Bool.and_eq_true] at hgEn
        have hopEn : (match op with
            | .waitParity o' _ num _ | .waitRound o' num _ =>
              match AS.objects.find? (·.objId == o') with
              | some ob => Aff.ltOn num ob.phases (g.secDom sec).1 (g.secDom sec).2
              | none => false
            | _ => true) = true := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · have hok := List.all_eq_true.mp (checkOpsEnough_implies_all hgEn.1.1) op (h0m rfl)
            cases op with | waitParity _ _ _ _ | waitRound _ _ _ => exact hok | _ => rfl
          · obtain ⟨lp, hlp, hm⟩ := h1m rfl
            have hlpEn := hgEn.1.2; rw [hlp] at hlpEn
            have hok := List.all_eq_true.mp (checkOpsEnough_implies_all hlpEn) op hm
            cases op with | waitParity _ _ _ _ | waitRound _ _ _ => exact hok | _ => rfl
          · have hok := List.all_eq_true.mp (checkOpsEnough_implies_all hgEn.2) op (h2m rfl)
            cases op with | waitParity _ _ _ _ | waitRound _ _ _ => exact hok | _ => rfl
        constructor
        · intro p num r heq; subst heq; simp [hfo] at hopEn
        · intro num r heq; subst heq; simp [hfo] at hopEn
      rcases evalAllThreadsOrig_getElem?_cases hxs with ⟨_, gi, g, hfind, hxsDef⟩ | ⟨_, _, hxsNil⟩ | ⟨_, _, _, _, _, _, hcpMem⟩
      · have ⟨_, hgMem⟩ := hgrpOfFind hfind
        have hbody := fun lp hlp => (hgrpsP g hgMem).2.2 lp hlp
        rw [hxsDef] at hget
        rcases evalThreadOrig_cta_getElem? (fun lp hlp => (hbody lp hlp).1) hget with
          ⟨_, op, hop, _, hEv⟩ | ⟨lp, j, oi, hlp, _, _, _, op, hop, _, hEv⟩ | ⟨_, _, _, op, hop, _, hEv⟩
        · cases op with
          | wgWait _ _ _ => simp only [AffOp.evalAct, Prod.mk.injEq] at hEv; omega
          | waitParity o' p' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp
              · rw [hEv.1] at hr; cases hr
            subst o'
            exact (hstaticWaitDeclared g hgMem 0 _ (fun _ => List.mem_of_getElem? hop) (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (by omega)).1 p' num' r' rfl
          | waitRound o' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; cases hp
              · rw [hEv.1] at hr; injection hr
            subst o'
            exact (hstaticWaitDeclared g hgMem 0 _ (fun _ => List.mem_of_getElem? hop) (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (by omega)).2 num' r' rfl
          | _ => simp only [AffOp.evalAct, Prod.mk.injEq] at hEv; rcases hactW with ⟨p, hp⟩ | hr <;> (rw [hEv.1] at *; cases ‹_›)
        · cases op with
          | wgWait _ _ _ => simp only [AffOp.evalAct, Prod.mk.injEq] at hEv; omega
          | waitParity o' p' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp
              · rw [hEv.1] at hr; cases hr
            subst o'
            exact (hstaticWaitDeclared g hgMem 1 _ (fun h => absurd h (by omega)) (fun _ => ⟨lp, hlp, List.mem_of_getElem? hop⟩) (fun h => absurd h (by omega)) (by omega)).1 p' num' r' rfl
          | waitRound o' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; cases hp
              · rw [hEv.1] at hr; injection hr
            subst o'
            exact (hstaticWaitDeclared g hgMem 1 _ (fun h => absurd h (by omega)) (fun _ => ⟨lp, hlp, List.mem_of_getElem? hop⟩) (fun h => absurd h (by omega)) (by omega)).2 num' r' rfl
          | _ => simp only [AffOp.evalAct, Prod.mk.injEq] at hEv; rcases hactW with ⟨p, hp⟩ | hr <;> (rw [hEv.1] at *; cases ‹_›)
        · cases op with
          | wgWait _ _ _ => simp only [AffOp.evalAct, Prod.mk.injEq] at hEv; omega
          | waitParity o' p' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; injection hp
              · rw [hEv.1] at hr; cases hr
            subst o'
            exact (hstaticWaitDeclared g hgMem 2 _ (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (fun _ => List.mem_of_getElem? hop) (by omega)).1 p' num' r' rfl
          | waitRound o' num' r' =>
            simp only [AffOp.evalAct, Prod.mk.injEq] at hEv
            have hoEq : o' = o := by
              rcases hactW with ⟨p, hp⟩ | hr
              · rw [hEv.1] at hp; cases hp
              · rw [hEv.1] at hr; injection hr
            subst o'
            exact (hstaticWaitDeclared g hgMem 2 _ (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) (fun _ => List.mem_of_getElem? hop) (by omega)).2 num' r' rfl
          | _ => simp only [AffOp.evalAct, Prod.mk.injEq] at hEv; rcases hactW with ⟨p, hp⟩ | hr <;> (rw [hEv.1] at *; cases ‹_›)
      · rw [hxsNil] at hget; cases hget
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcpEq⟩ := evalThreadOrig_copy_mem hcpMem
        rw [hcpEq] at hget
        cases hi0 : w.2 with
        | zero =>
          rw [hi0] at hget; simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
          omega
        | succ i' =>
          rw [hi0] at hget; cases i' with
          | zero =>
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
            rcases hactW with ⟨p, hp⟩ | hr <;> (rw [← hget.2.1] at *; cases ‹_›)
          | succ _ => simp at hget
    | some ob =>
      have hobMem := List.mem_of_find?_eq_some hfo
      have hoEq : ob.objId = o := beq_iff_eq.mp (by simpa using List.find?_some hfo)
      subst o
      have hphEq : ((AS.toSyncPlan q).phases ob.objId : ℤ) = ((ob.phases.eval q 0).toNat : ℤ) := by
        unfold AffSpec.toSyncPlan; dsimp only; rw [hfo]
      have ⟨hstepPos, hphAJ0, _, _, hhead0, hlastPh, hphNN⟩ := hobjCutsInfo ob hobMem
      obtain ⟨gi, sec, j, oi, g, op, numW, ht0, hsec, hfind, hgMem, h0, h1, h2, hidxDef, hwm, hnumW⟩ :=
        hclassifyWait ob hobMem w hwb
      have hsecDom : (sec = 0 → j = 0 ∧ oi < g.pre.length) ∧
          (sec = 1 → ∃ lp, g.loop? = some lp ∧ j < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oi < lp.body.length) ∧
          (sec = 2 → j = 0 ∧ oi < g.post.length) :=
        ⟨fun h => let ⟨a, b, _⟩ := h0 h; ⟨a, b⟩,
         fun h => let ⟨lp, a, b, c, _⟩ := h1 h; ⟨lp, a, b, c⟩,
         fun h => let ⟨a, b, _⟩ := h2 h; ⟨a, b⟩⟩
      have hWltPh : numW.eval q j + 1 < ob.phases.eval q 0 := by
        have hto : ((ob.phases.eval q 0).toNat : ℤ) = ob.phases.eval q 0 := Int.toNat_of_nonneg hphNN
        linarith
      have hordOb := hordAll ob hobMem
      unfold AffSpec.checkObjOrderRule at hordOb
      cases hrule : ob.rule with
      | singleShot =>
        exfalso
        rw [hrule] at hordOb
        simp only [Bool.and_eq_true] at hordOb
        have hgChk := List.all_eq_true.mp hordOb.2 g hgMem
        simp only [Bool.and_eq_true] at hgChk
        have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
        rcases hsec3 with rfl | rfl | rfl
        · obtain ⟨rfl, _, hop⟩ := h0 rfl
          have hok := List.all_eq_true.mp hgChk.1.1 op (List.mem_of_getElem? hop)
          simp only [hwm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok
          have hle := Aff.leOn_sound (j := 0) hok.2 hq (by simp [AffGroup.secDom])
          rw [Aff.eval_add] at hle
          have h1e : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
          rw [h1e] at hle; omega
        · obtain ⟨lp, hlp, hj, _, hop⟩ := h1 rfl
          have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
          simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
          have hlpChk := hgChk.1.2; rw [hlp] at hlpChk
          have hok := List.all_eq_true.mp hlpChk op (List.mem_of_getElem? hop)
          simp only [hwm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok
          have hle := Aff.leOn_sound (j := j) hok.2 hq (by simp [AffGroup.secDom, hlp]; omega)
          rw [Aff.eval_add] at hle
          have hphJ : ob.phases.eval q j = ob.phases.eval q 0 := by simp [Aff.eval, hphAJ0]
          have h1e : (Aff.const 1).eval q j = 1 := by simp [Aff.eval, Aff.const]
          rw [hphJ, h1e] at hle; omega
        · obtain ⟨rfl, _, hop⟩ := h2 rfl
          have hok := List.all_eq_true.mp hgChk.2 op (List.mem_of_getElem? hop)
          simp only [hwm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok
          have hle := Aff.leOn_sound (j := 0) hok.2 hq (by simp [AffGroup.secDom])
          rw [Aff.eval_add] at hle
          have h1e : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
          rw [h1e] at hle; omega
      | selfSync =>
        rw [hrule] at hordOb
        have hgChk := List.all_eq_true.mp hordOb g hgMem
        simp only [Bool.and_eq_true] at hgChk
        have hlat : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) = true := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · obtain ⟨_, _, hop⟩ := h0 rfl
            have hok := List.all_eq_true.mp hgChk.1.1 (op, oi) (hmemZip hop)
            simp only [hwm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok; exact hok.2
          · obtain ⟨lp, hlp, _, _, hop⟩ := h1 rfl
            have hlpChk := hgChk.1.2; rw [hlp] at hlpChk
            have hok := List.all_eq_true.mp hlpChk (op, oi) (hmemZip hop)
            simp only [hwm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok; exact hok.2
          · obtain ⟨_, _, hop⟩ := h2 rfl
            have hok := List.all_eq_true.mp hgChk.2 (op, oi) (hmemZip hop)
            simp only [hwm, BEq.rfl, ↓reduceIte, Bool.and_eq_true] at hok; exact hok.2
        obtain ⟨htFin, eC, hcC, hnumC, hbefWC⟩ :=
          hasLaterContrib_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlat
        have hwEq : (⟨w.1.1, htFin⟩, w.2) = w := Prod.ext (Fin.ext rfl) rfl
        rw [hwEq] at hbefWC
        refine ⟨eC, hcC, ?_, hbefWC⟩
        rw [hnumC, hnumW, Aff.eval_add]; simp [Aff.eval, Aff.const]
      | pairPingPong oBack delta midGrp prodGrp =>
        rw [hrule] at hordOb
        have ⟨hord123, hprodOk⟩ := Bool.and_eq_true_iff.mp hordOb
        have ⟨_, hwaitsOk⟩ := Bool.and_eq_true_iff.mp hord123
        have hgChk := List.all_eq_true.mp hwaitsOk g hgMem
        simp only [Bool.and_eq_true] at hgChk
        have hwaitBranch : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) = true ∨
            (0 ≤ numW.eval q j + 1 ∧
              (g.hasLaterContrib sec oi ob.phases numW oBack (numW.add (Aff.const (1 + delta))) = true ∨
               AS.hasLaterContribViaWg g sec oi ob.phases numW oBack (numW.add (Aff.const (1 + delta))) = true ∨
               AS.hasLaterContribViaStatic g sec oi ob.phases numW oBack (numW.add (Aff.const (1 + delta))) = true)) := by
          have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
          rcases hsec3 with rfl | rfl | rfl
          · obtain ⟨rfl, _, hop⟩ := h0 rfl
            have hok := List.all_eq_true.mp hgChk.1.1 (op, oi) (hmemZip hop)
            simp only [hwm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
            rcases hok with ⟨_, h1⟩ | ⟨hnn, h2⟩
            · exact Or.inl h1
            · have hnn' := Aff.nonnegOn_sound (j := 0) hnn hq (by simp [AffGroup.secDom])
              rw [Aff.eval_add] at hnn'; simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnn'
              exact Or.inr ⟨hnn', h2.elim (fun x => x.elim (fun y => Or.inl y.2) (fun y => Or.inr (Or.inl (hasLaterContribViaWgMap_implies y))))
                (fun y => Or.inr (Or.inr (hasLaterContribViaStaticMap_implies y)))⟩
          · obtain ⟨lp, hlp, hj, _, hop⟩ := h1 rfl
            have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
            simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
            have hlpChk := hgChk.1.2; rw [hlp] at hlpChk
            have hok := List.all_eq_true.mp hlpChk (op, oi) (hmemZip hop)
            simp only [hwm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
            rcases hok with ⟨_, h1⟩ | ⟨hnn, h2⟩
            · exact Or.inl h1
            · have hnn' := Aff.nonnegOn_sound (j := j) hnn hq (by simp [AffGroup.secDom, hlp]; omega)
              rw [Aff.eval_add] at hnn'
              have h1e : (Aff.const 1).eval q j = 1 := by simp [Aff.eval, Aff.const]
              rw [h1e] at hnn'
              exact Or.inr ⟨hnn', h2.elim (fun x => x.elim (fun y => Or.inl y.2) (fun y => Or.inr (Or.inl (hasLaterContribViaWgMap_implies y))))
                (fun y => Or.inr (Or.inr (hasLaterContribViaStaticMap_implies y)))⟩
          · obtain ⟨rfl, _, hop⟩ := h2 rfl
            have hok := List.all_eq_true.mp hgChk.2 (op, oi) (hmemZip hop)
            simp only [hwm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
            rcases hok with ⟨_, h1⟩ | ⟨hnn, h2⟩
            · exact Or.inl h1
            · have hnn' := Aff.nonnegOn_sound (j := 0) hnn hq (by simp [AffGroup.secDom])
              rw [Aff.eval_add] at hnn'; simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnn'
              exact Or.inr ⟨hnn', h2.elim (fun x => x.elim (fun y => Or.inl y.2) (fun y => Or.inr (Or.inl (hasLaterContribViaWgMap_implies y))))
                (fun y => Or.inr (Or.inr (hasLaterContribViaStaticMap_implies y)))⟩
        rcases hwaitBranch with hlatSelf | ⟨hW1nn, hlatBack⟩
        · obtain ⟨htFin, eC, hcC, hnumC, hbefWC⟩ :=
            hasLaterContrib_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlatSelf
          have hwEq : (⟨w.1.1, htFin⟩, w.2) = w := Prod.ext (Fin.ext rfl) rfl
          rw [hwEq] at hbefWC
          refine ⟨eC, hcC, ?_, hbefWC⟩
          rw [hnumC, hnumW, Aff.eval_add]; simp [Aff.eval, Aff.const]
        · -- Ping-pong `NoLapping`: `w < cBack (contrib oBack @ numW+1+delta) → wBack (gProd: wait oBack @ numW+1+delta) < y (gProd: contrib ob @ numW+1)`!
          by_cases hself : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) = true
          · obtain ⟨htFin, eC, hcC, hnumC, hbefWC⟩ :=
              hasLaterContrib_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hself
            have hwEq : (⟨w.1.1, htFin⟩, w.2) = w := Prod.ext (Fin.ext rfl) rfl
            rw [hwEq] at hbefWC
            refine ⟨eC, hcC, ?_, hbefWC⟩
            rw [hnumC, hnumW, Aff.eval_add]; simp [Aff.eval, Aff.const]
          · have hselfF : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) = false := by
              cases h : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) with
              | false => rfl | true => exact absurd h hself
            -- So `anyWaitPingPong = true`!
            have hanyPP : (AS.groups.any fun g =>
                let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
                  (ops.zipIdx).any fun (op, oi) =>
                    match op.waitMatch? with
                    | some (o', num) =>
                      o' == ob.objId && !g.hasLaterContrib sec oi ob.phases num ob.objId (num.add (Aff.const 1))
                    | none => false
                chkSec 0 g.pre ||
                (match g.loop? with | none => false | some lp => chkSec 1 lp.body) ||
                chkSec 2 g.post) = true := by
              apply List.any_eq_true.mpr; refine ⟨g, hgMem, ?_⟩
              have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
              rcases hsec3 with rfl | rfl | rfl
              · obtain ⟨_, _, hop⟩ := h0 rfl
                apply Bool.or_eq_true_iff.mpr; left; apply Bool.or_eq_true_iff.mpr; left
                exact List.any_eq_true.mpr ⟨(op, oi), hmemZip hop, by simp [hwm, hselfF]⟩
              · obtain ⟨lp, hlp, _, _, hop⟩ := h1 rfl
                apply Bool.or_eq_true_iff.mpr; left; apply Bool.or_eq_true_iff.mpr; right
                rw [hlp]; exact List.any_eq_true.mpr ⟨(op, oi), hmemZip hop, by simp [hwm, hselfF]⟩
              · obtain ⟨_, _, hop⟩ := h2 rfl
                apply Bool.or_eq_true_iff.mpr; right
                exact List.any_eq_true.mpr ⟨(op, oi), hmemZip hop, by simp [hwm, hselfF]⟩
            rw [hanyPP] at hprodOk
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprodOk
            -- Compute `prodMin` bound on `numW.eval q j + 1`
            set allGe0 : Bool := AS.groups.all fun g =>
              let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
                let (tQ, tC) := g.secDom sec
                ops.all fun op =>
                  match op.waitMatch? with
                  | some (o', num) => if o' == ob.objId then Aff.nonnegOn num tQ tC else true
                  | none => true
              chkSec 0 g.pre &&
              (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
              chkSec 2 g.post
            set prodMin : ℤ := if allGe0 then 1 else 0
            have hminBound : prodMin ≤ numW.eval q j + 1 := by
              cases hge : allGe0 with
              | false => simp [prodMin, hge]; exact hW1nn
              | true =>
                simp only [prodMin, hge, ↓reduceIte]
                have hgAll := List.all_eq_true.mp hge g hgMem
                simp only [Bool.and_eq_true] at hgAll
                have hnn : 0 ≤ numW.eval q j := by
                  have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
                  rcases hsec3 with rfl | rfl | rfl
                  · obtain ⟨rfl, _, hop⟩ := h0 rfl
                    have hok := List.all_eq_true.mp hgAll.1.1 op (List.mem_of_getElem? hop)
                    simp only [hwm, BEq.rfl, ↓reduceIte] at hok
                    exact Aff.nonnegOn_sound (j := 0) hok hq (by simp [AffGroup.secDom])
                  · obtain ⟨lp, hlp, hj, _, hop⟩ := h1 rfl
                    have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
                    simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
                    have hlpAll := hgAll.1.2; rw [hlp] at hlpAll
                    have hok := List.all_eq_true.mp hlpAll op (List.mem_of_getElem? hop)
                    simp only [hwm, BEq.rfl, ↓reduceIte] at hok
                    exact Aff.nonnegOn_sound (j := j) hok hq (by simp [AffGroup.secDom, hlp]; omega)
                  · obtain ⟨rfl, _, hop⟩ := h2 rfl
                    have hok := List.all_eq_true.mp hgAll.2 op (List.mem_of_getElem? hop)
                    simp only [hwm, BEq.rfl, ↓reduceIte] at hok
                    exact Aff.nonnegOn_sound (j := 0) hok hq (by simp [AffGroup.secDom])
                omega
            obtain ⟨htFin, eCB, hcCB, hnumCB, hbefWCB⟩ :
                ∃ (htFin : w.1.1 < (AS.evalAllThreads q).size) (eCB : SyncEv (AS.evalAllThreads q).size),
                  (AS.toSyncModel q).contribObj? eCB = some oBack ∧
                  (AS.toSyncPlan q).num eCB = (numW.add (Aff.const (1 + delta))).eval q j ∧
                  (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨w.1.1, htFin⟩, w.2) eCB := by
              rcases hlatBack with hlatDirect | hlatWg | hlatSt
              · exact hasLaterContrib_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlatDirect
              · exact hasLaterContribViaWg_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlatWg
              · exact hasLaterContribViaStatic_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlatSt
            have hwEq : (⟨w.1.1, htFin⟩, w.2) = w := Prod.ext (Fin.ext rfl) rfl
            rw [hwEq] at hbefWCB
            cases hgProd : AS.groups[prodGrp]? with
            | none => rw [hgProd] at hprodOk; cases hprodOk
            | some gProd =>
              rw [hgProd] at hprodOk
              have ⟨hprodNE, hprodCov⟩ := Bool.and_eq_true_iff.mp hprodOk
              rw [Bool.not_eq_true'] at hprodNE
              have hgProdMem : gProd ∈ AS.groups := List.mem_of_getElem? hgProd
              cases htProdL : gProd.threads with
              | nil => rw [htProdL] at hprodNE; cases hprodNE
              | cons tProd _ =>
                have ⟨htProdLt, hfindProd⟩ := find_of_group_mem (t := tProd) hpart hgProd (by rw [htProdL]; exact List.mem_cons_self)
                have hprodTripPos : ∀ (secP : Nat) (numP : Aff) (tQP : Nat) (tCP : ℤ),
                    (secP, numP, tQP, tCP) ∈
                      ((let prodSites (sec : Nat) (ops : List AffOp) :=
                          let (tQ, tC) := gProd.secDom sec
                          ops.zipIdx.filterMap fun (op, oi) =>
                            match op.staticContribMatch? with
                            | some (o', num) =>
                              if o' == ob.objId && gProd.hasPriorWaitFrom prodMin sec oi num oBack (num.add (Aff.const delta))
                              then some (sec, num, tQ, tC) else none
                            | none => none
                        prodSites 0 gProd.pre ++
                        (match gProd.loop? with | none => [] | some lp => prodSites 1 lp.body) ++
                        prodSites 2 gProd.post)) →
                    secP = 1 → 1 ≤ (tQP : ℤ) * (q : ℤ) + tCP := by
                  intro secP numP tQP tCP hsm hs1; subst hs1
                  dsimp only at hsm
                  rcases List.mem_append.mp hsm with h12 | h3
                  · rcases List.mem_append.mp h12 with h1 | h2
                    · obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h1
                      cases hcm : op.staticContribMatch? with
                      | none => rw [hcm] at hf; cases hf
                      | some _ => rw [hcm] at hf; dsimp only at hf; split_ifs at hf <;> cases hf
                    · cases hlp : gProd.loop? with
                      | none => rw [hlp] at h2; cases h2
                      | some lp =>
                        rw [hlp] at h2
                        obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h2
                        have hT := Aff.leQ_sound ((hgrpsP gProd hgProdMem).2.2 lp hlp).2 hq
                        simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hT
                        cases hcm : op.staticContribMatch? with
                        | none => rw [hcm] at hf; cases hf
                        | some p =>
                          rcases p with ⟨o', num'⟩
                          rw [hcm] at hf; dsimp only at hf
                          by_cases hc : (o' == ob.objId && gProd.hasPriorWaitFrom prodMin 1 oi num' oBack (num'.add (Aff.const delta))) = true
                          · rw [if_pos hc] at hf
                            injection hf with hf'; injection hf' with _ hr1; injection hr1 with _ hr2; injection hr2 with htQEq htCEq
                            simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at htQEq htCEq
                            subst htQEq; subst htCEq; exact hT
                          · rw [if_neg hc] at hf; cases hf
                  · obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h3
                    cases hcm : op.staticContribMatch? with
                    | none => rw [hcm] at hf; cases hf
                    | some _ => rw [hcm] at hf; dsimp only at hf; split_ifs at hf <;> cases hf
                obtain ⟨secP, numP, tQP, tCP, jP, hsmP, hjP1, hjP0, hnumPEq⟩ :=
                  checkSitesCover_sound hq hstepPos hhead0 hlastPh hprodCov hprodTripPos hW1nn hminBound hWltPh hWltPh
                -- Extract `(oiP, opP)` in `gProd` and construct `eY` + `wBack < eY`!
                have hzipGet : ∀ {ops : List AffOp} {op : AffOp} {oi : Nat},
                    (op, oi) ∈ ops.zipIdx → oi < ops.length ∧ ops[oi]? = some op := by
                  intro ops op oi hm
                  obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
                  simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
                  simp only [Nat.zero_add, Prod.mk.injEq] at hkz
                  rcases hkz with ⟨rfl, rfl⟩
                  exact ⟨hk, List.getElem?_eq_getElem hk⟩
                have ⟨oiP, opP, hsecPLt, h0P, h1P, h2P, hcmP, hpwP, hgetP⟩ :
                    ∃ oiP opP, secP < 3 ∧
                      (secP = 0 → jP = 0 ∧ oiP < gProd.pre.length ∧ gProd.pre[oiP]? = some opP) ∧
                      (secP = 1 → ∃ lp, gProd.loop? = some lp ∧ jP < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oiP < lp.body.length ∧ lp.body[oiP]? = some opP) ∧
                      (secP = 2 → jP = 0 ∧ oiP < gProd.post.length ∧ gProd.post[oiP]? = some opP) ∧
                      opP.staticContribMatch? = some (ob.objId, numP) ∧
                      gProd.hasPriorWaitFrom prodMin secP oiP numP oBack (numP.add (Aff.const delta)) = true ∧
                      (gProd.evalThreadOrig prodGrp tProd q).1[
                        if secP = 0 then oiP
                        else if secP = 1 then gProd.pre.length + jP * (match gProd.loop? with | some lp => lp.body.length | none => 0) + oiP
                        else gProd.pre.length + (match gProd.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiP]? =
                        some (if secP == 0 then AffOrigin.ctaPre prodGrp tProd oiP
                              else if secP == 1 then AffOrigin.ctaLoop prodGrp tProd jP oiP
                              else AffOrigin.ctaPost prodGrp tProd oiP, (opP.evalAct tProd q jP).1) := by
                  rcases List.mem_append.mp hsmP with h12 | h3
                  · rcases List.mem_append.mp h12 with h1 | h2
                    · obtain ⟨⟨opP, oiP⟩, hmz, hf⟩ := List.mem_filterMap.mp h1
                      have ⟨hoiLt, hop⟩ := hzipGet hmz
                      cases hcm : opP.staticContribMatch? with
                      | none => rw [hcm] at hf; cases hf
                      | some p =>
                        rcases p with ⟨o', n'⟩; rw [hcm] at hf; dsimp only at hf
                        by_cases hc : (o' == ob.objId && gProd.hasPriorWaitFrom prodMin 0 oiP n' oBack (n'.add (Aff.const delta))) = true
                        · rw [if_pos hc] at hf; injection hf with hf'
                          injection hf' with hsEq hr1; injection hr1 with hnEq _
                          subst hsEq; subst hnEq
                          simp only [Bool.and_eq_true, beq_iff_eq] at hc
                          obtain ⟨rfl, hpw⟩ := hc
                          have hj0 := hjP0 (by omega); subst hj0
                          exact ⟨oiP, opP, by omega, fun _ => ⟨rfl, hoiLt, hop⟩, fun h => absurd h (by omega),
                            fun h => absurd h (by omega), hcm, hpw, by simpa using evalThreadOrig_cta_pre hop⟩
                        · rw [if_neg hc] at hf; cases hf
                    · cases hlp : gProd.loop? with
                      | none => rw [hlp] at h2; cases h2
                      | some lp =>
                        rw [hlp] at h2
                        obtain ⟨⟨opP, oiP⟩, hmz, hf⟩ := List.mem_filterMap.mp h2
                        have ⟨hoiLt, hop⟩ := hzipGet hmz
                        cases hcm : opP.staticContribMatch? with
                        | none => rw [hcm] at hf; cases hf
                        | some p =>
                          rcases p with ⟨o', n'⟩; rw [hcm] at hf; dsimp only at hf
                          by_cases hc : (o' == ob.objId && gProd.hasPriorWaitFrom prodMin 1 oiP n' oBack (n'.add (Aff.const delta))) = true
                          · rw [if_pos hc] at hf; injection hf with hf'
                            injection hf' with hsEq hr1; injection hr1 with hnEq hr2
                            injection hr2 with htQEq htCEq
                            subst hsEq; subst hnEq
                            simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at htQEq htCEq
                            subst htQEq; subst htCEq
                            simp only [Bool.and_eq_true, beq_iff_eq] at hc
                            obtain ⟨rfl, hpw⟩ := hc
                            have hjLt := hjP1 rfl
                            exact ⟨oiP, opP, by omega, fun h => absurd h (by omega), fun _ => ⟨lp, rfl, hjLt, hoiLt, hop⟩,
                              fun h => absurd h (by omega), hcm, hpw, by simpa [hlp] using evalThreadOrig_cta_loop hlp hjLt hop⟩
                          · rw [if_neg hc] at hf; cases hf
                  · obtain ⟨⟨opP, oiP⟩, hmz, hf⟩ := List.mem_filterMap.mp h3
                    have ⟨hoiLt, hop⟩ := hzipGet hmz
                    cases hcm : opP.staticContribMatch? with
                    | none => rw [hcm] at hf; cases hf
                    | some p =>
                      rcases p with ⟨o', n'⟩; rw [hcm] at hf; dsimp only at hf
                      by_cases hc : (o' == ob.objId && gProd.hasPriorWaitFrom prodMin 2 oiP n' oBack (n'.add (Aff.const delta))) = true
                      · rw [if_pos hc] at hf; injection hf with hf'
                        injection hf' with hsEq hr1; injection hr1 with hnEq _
                        subst hsEq; subst hnEq
                        simp only [Bool.and_eq_true, beq_iff_eq] at hc
                        obtain ⟨rfl, hpw⟩ := hc
                        have hj0 := hjP0 (by omega); subst hj0
                        exact ⟨oiP, opP, by omega, fun h => absurd h (by omega), fun h => absurd h (by omega),
                          fun _ => ⟨rfl, hoiLt, hop⟩, hcm, hpw, by simpa using evalThreadOrig_cta_post hop⟩
                      · rw [if_neg hc] at hf; cases hf
                set idxP : Nat := if secP = 0 then oiP
                  else if secP = 1 then gProd.pre.length + jP * (match gProd.loop? with | some lp => lp.body.length | none => 0) + oiP
                  else gProd.pre.length + (match gProd.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiP
                have hdomP : (secP = 0 → jP = 0 ∧ oiP < gProd.pre.length) ∧
                    (secP = 1 → ∃ lp, gProd.loop? = some lp ∧ jP < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oiP < lp.body.length) ∧
                    (secP = 2 → jP = 0 ∧ oiP < gProd.post.length) :=
                  ⟨fun h => let ⟨a, b, _⟩ := h0P h; ⟨a, b⟩,
                   fun h => let ⟨lp, a, b, c, _⟩ := h1P h; ⟨lp, a, b, c⟩,
                   fun h => let ⟨a, b, _⟩ := h2P h; ⟨a, b⟩⟩
                obtain ⟨htFinP, idxWP, hltWP, hbdP, hwWP, hnumWP⟩ :=
                  hasPriorWaitFrom_sound hq hpart htProdLt hfindProd hsecPLt rfl hdomP (by rw [hnumPEq]; exact hminBound) hpwP
                -- Build target contrib event `eY` at `(tProd, idxP)` (CTA `contrib` or `copyDone`) and connect `wBack < eY`!
                have ⟨eY, hcY, hnumY, hbefWPY⟩ :
                    ∃ eY, (AS.toSyncModel q).contribObj? eY = some ob.objId ∧
                      (AS.toSyncPlan q).num eY = numP.eval q jP ∧
                      (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨tProd, htFinP⟩, idxWP) eY := by
                  cases opP with
                  | contrib o' amt' num' r' =>
                    simp only [AffOp.staticContribMatch?, Option.some.injEq, Prod.mk.injEq] at hcmP
                    obtain ⟨rfl, rfl⟩ := hcmP
                    obtain ⟨htFinP', _, hactP, hnumP'⟩ := cta_ev_of_orig htProdLt hfindProd hgetP
                    refine ⟨(⟨tProd, htFinP⟩, idxP), ?_, ?_, before_of_prog_lt hltWP hbdP⟩
                    · have : (⟨tProd, htFinP⟩ : Fin (AS.evalAllThreads q).size) = ⟨tProd, htFinP'⟩ := Fin.ext rfl
                      rw [this]; simp [SyncModel.contribObj?, hactP, AffOp.evalAct]
                    · have : (⟨tProd, htFinP⟩ : Fin (AS.evalAllThreads q).size) = ⟨tProd, htFinP'⟩ := Fin.ext rfl
                      rw [this, hnumP']
                  | tmaCopy o' sb ss byts num' r' =>
                    simp only [AffOp.staticContribMatch?, Option.some.injEq, Prod.mk.injEq] at hcmP
                    obtain ⟨rfl, rfl⟩ := hcmP
                    obtain ⟨htFinP', eDone, hcD, hnumD, hbefD⟩ := copyDone_ev_of_tmaCopy htProdLt hfindProd hsecPLt
                      (fun h => let ⟨a, _, b⟩ := h0P h; ⟨a, b⟩)
                      (fun h => let ⟨lp, a, b, _, c⟩ := h1P h; ⟨lp, a, b, c⟩)
                      (fun h => let ⟨a, _, b⟩ := h2P h; ⟨a, b⟩)
                      (by simpa [AffOp.evalAct] using hgetP)
                    exact ⟨eDone, hcD, hnumD, before_trans (before_of_prog_lt hltWP hbdP) (by simpa using hbefD)⟩
                  | _ => simp [AffOp.staticContribMatch?] at hcmP
                have hnumCBWP : (AS.toSyncPlan q).num eCB = (AS.toSyncPlan q).num (⟨tProd, htFinP⟩, idxWP) := by
                  rw [hnumCB, hnumWP, Aff.eval_add, Aff.eval_add]
                  simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnumPEq ⊢; omega
                refine ⟨eY, hcY, ?_,
                  before_trans hbefWCB (before_trans (before_of_phase hcCB hwWP hnumCBWP) hbefWPY)⟩
                rw [hnumY, hnumPEq, hnumW]
      | ringPingPong hops prodGrp prodHopIdx =>
        rw [hrule] at hordOb
        cases hops with
        | nil => cases hordOb
        | cons hdH restH =>
          rcases hdH with ⟨gFirst, oFirst, dFirst⟩
          dsimp only at hordOb
          cases hmProd : (ringMilestones 0 ((gFirst, oFirst, dFirst) :: restH))[prodHopIdx]? with
          | none => rw [hmProd] at hordOb; cases hordOb
          | some pProd =>
            rcases pProd with ⟨oProd, sProd⟩
            rw [hmProd] at hordOb; dsimp only at hordOb
            have ⟨hord123, hprodOk⟩ := Bool.and_eq_true_iff.mp hordOb
            have ⟨hord12, hwaitsOk⟩ := Bool.and_eq_true_iff.mp hord123
            have ⟨_, hhopsOk⟩ := Bool.and_eq_true_iff.mp hord12
            have hgChk := List.all_eq_true.mp hwaitsOk g hgMem
            simp only [Bool.and_eq_true] at hgChk
            have hwaitBranch : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) = true ∨
                (0 ≤ numW.eval q j ∧
                  (g.hasLaterContrib sec oi ob.phases numW oFirst (numW.add (Aff.const dFirst)) = true ∨
                   AS.hasLaterContribViaWg g sec oi ob.phases numW oFirst (numW.add (Aff.const dFirst)) = true ∨
                   AS.hasLaterContribViaStatic g sec oi ob.phases numW oFirst (numW.add (Aff.const dFirst)) = true)) := by
              have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
              rcases hsec3 with rfl | rfl | rfl
              · obtain ⟨rfl, _, hop⟩ := h0 rfl
                have hok := List.all_eq_true.mp hgChk.1.1 (op, oi) (hmemZip hop)
                simp only [hwm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
                rcases hok with ⟨_, h1⟩ | ⟨hnn, h2⟩
                · exact Or.inl h1
                · have hnn' := Aff.nonnegOn_sound (j := 0) hnn hq (by simp [AffGroup.secDom])
                  exact Or.inr ⟨hnn', h2.elim (fun x => x.elim (fun y => Or.inl y.2) (fun y => Or.inr (Or.inl (hasLaterContribViaWgMap_implies y))))
                    (fun y => Or.inr (Or.inr (hasLaterContribViaStaticMap_implies y)))⟩
              · obtain ⟨lp, hlp, hj, _, hop⟩ := h1 rfl
                have hTpos := Aff.leQ_sound ((hgrpsP g hgMem).2.2 lp hlp).2 hq
                simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hTpos
                have hlpChk := hgChk.1.2; rw [hlp] at hlpChk
                have hok := List.all_eq_true.mp hlpChk (op, oi) (hmemZip hop)
                simp only [hwm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
                rcases hok with ⟨_, h1⟩ | ⟨hnn, h2⟩
                · exact Or.inl h1
                · have hnn' := Aff.nonnegOn_sound (j := j) hnn hq (by simp [AffGroup.secDom, hlp]; omega)
                  exact Or.inr ⟨hnn', h2.elim (fun x => x.elim (fun y => Or.inl y.2) (fun y => Or.inr (Or.inl (hasLaterContribViaWgMap_implies y))))
                    (fun y => Or.inr (Or.inr (hasLaterContribViaStaticMap_implies y)))⟩
              · obtain ⟨rfl, _, hop⟩ := h2 rfl
                have hok := List.all_eq_true.mp hgChk.2 (op, oi) (hmemZip hop)
                simp only [hwm, BEq.rfl, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hok
                rcases hok with ⟨_, h1⟩ | ⟨hnn, h2⟩
                · exact Or.inl h1
                · have hnn' := Aff.nonnegOn_sound (j := 0) hnn hq (by simp [AffGroup.secDom])
                  exact Or.inr ⟨hnn', h2.elim (fun x => x.elim (fun y => Or.inl y.2) (fun y => Or.inr (Or.inl (hasLaterContribViaWgMap_implies y))))
                    (fun y => Or.inr (Or.inr (hasLaterContribViaStaticMap_implies y)))⟩
            rcases hwaitBranch with hlatSelf | ⟨hWnn, hlatFirst⟩
            · obtain ⟨htFin, eC, hcC, hnumC, hbefWC⟩ :=
                hasLaterContrib_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlatSelf
              have hwEq : (⟨w.1.1, htFin⟩, w.2) = w := Prod.ext (Fin.ext rfl) rfl
              rw [hwEq] at hbefWC
              refine ⟨eC, hcC, ?_, hbefWC⟩
              rw [hnumC, hnumW, Aff.eval_add]; simp [Aff.eval, Aff.const]
            · by_cases hself : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) = true
              · obtain ⟨htFin, eC, hcC, hnumC, hbefWC⟩ :=
                  hasLaterContrib_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hself
                have hwEq : (⟨w.1.1, htFin⟩, w.2) = w := Prod.ext (Fin.ext rfl) rfl
                rw [hwEq] at hbefWC
                refine ⟨eC, hcC, ?_, hbefWC⟩
                rw [hnumC, hnumW, Aff.eval_add]; simp [Aff.eval, Aff.const]
              · have hselfF : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) = false := by
                  cases h : g.hasLaterContrib sec oi ob.phases numW ob.objId (numW.add (Aff.const 1)) with
                  | false => rfl | true => exact absurd h hself
                have hanyRing : (AS.groups.any fun g =>
                    let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
                      (ops.zipIdx).any fun (op, oi) =>
                        match op.waitMatch? with
                        | some (o', num) =>
                          o' == ob.objId && !g.hasLaterContrib sec oi ob.phases num ob.objId (num.add (Aff.const 1))
                        | none => false
                    chkSec 0 g.pre ||
                    (match g.loop? with | none => false | some lp => chkSec 1 lp.body) ||
                    chkSec 2 g.post) = true := by
                  apply List.any_eq_true.mpr; refine ⟨g, hgMem, ?_⟩
                  have hsec3 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by omega
                  rcases hsec3 with rfl | rfl | rfl
                  · obtain ⟨_, _, hop⟩ := h0 rfl
                    apply Bool.or_eq_true_iff.mpr; left; apply Bool.or_eq_true_iff.mpr; left
                    exact List.any_eq_true.mpr ⟨(op, oi), hmemZip hop, by simp [hwm, hselfF]⟩
                  · obtain ⟨lp, hlp, _, _, hop⟩ := h1 rfl
                    apply Bool.or_eq_true_iff.mpr; left; apply Bool.or_eq_true_iff.mpr; right
                    rw [hlp]; exact List.any_eq_true.mpr ⟨(op, oi), hmemZip hop, by simp [hwm, hselfF]⟩
                  · obtain ⟨_, _, hop⟩ := h2 rfl
                    apply Bool.or_eq_true_iff.mpr; right
                    exact List.any_eq_true.mpr ⟨(op, oi), hmemZip hop, by simp [hwm, hselfF]⟩
                rw [hanyRing] at hprodOk
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprodOk
                set allGe0 : Bool := AS.groups.all fun g =>
                  let chkSec (sec : Nat) (ops : List AffOp) : Bool :=
                    let (tQ, tC) := g.secDom sec
                    ops.all fun op =>
                      match op.waitMatch? with
                      | some (o', num) => if o' == ob.objId then Aff.nonnegOn num tQ tC else true
                      | none => true
                  chkSec 0 g.pre &&
                  (match g.loop? with | none => true | some lp => chkSec 1 lp.body) &&
                  chkSec 2 g.post
                set prodMin : ℤ := if allGe0 then 1 else 0
                have hminBound : prodMin ≤ numW.eval q j + 1 := by
                  cases hge : allGe0 <;> simp [prodMin, hge] <;> omega
                obtain ⟨htFin, eC1, hcC1, hnumC1, hbefWC1⟩ :
                    ∃ (htFin : w.1.1 < (AS.evalAllThreads q).size) (eC1 : SyncEv (AS.evalAllThreads q).size),
                      (AS.toSyncModel q).contribObj? eC1 = some oFirst ∧
                      (AS.toSyncPlan q).num eC1 = (numW.add (Aff.const dFirst)).eval q j ∧
                      (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨w.1.1, htFin⟩, w.2) eC1 := by
                  rcases hlatFirst with hlatDirect | hlatWg | hlatSt
                  · exact hasLaterContrib_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlatDirect
                  · exact hasLaterContribViaWg_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlatWg
                  · exact hasLaterContribViaStatic_sound hq hpart hphAJ0 ht0 hfind hsec hidxDef hsecDom hWltPh hlatSt
                have hwEq : (⟨w.1.1, htFin⟩, w.2) = w := Prod.ext (Fin.ext rfl) rfl
                rw [hwEq] at hbefWC1
                have hnumC1' : (AS.toSyncPlan q).num eC1 = numW.eval q j + dFirst := by
                  rw [hnumC1, Aff.eval_add]; simp [Aff.eval, Aff.const]
                -- Walk `restH` from `eC1` to `eCB` at `(oProd, sProd)`!
                have ⟨eCB, hcCB, hnumCB, hbefWCB⟩ :
                    ∃ eCB, (AS.toSyncModel q).contribObj? eCB = some oProd ∧
                      (AS.toSyncPlan q).num eCB = numW.eval q j + sProd ∧
                      (AS.toSyncModel q).Before (AS.toSyncPlan q) w eCB := by
                  cases prodHopIdx with
                  | zero =>
                    simp only [ringMilestones, zero_add, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hmProd
                    obtain ⟨rfl, rfl⟩ := hmProd
                    exact ⟨eC1, hcC1, hnumC1', hbefWC1⟩
                  | succ kProd =>
                    simp only [ringMilestones, zero_add, List.getElem?_cons_succ] at hmProd
                    have hmemRest : (oProd, sProd) ∈ ringMilestones dFirst restH := List.mem_of_getElem? hmProd
                    unfold AffSpec.checkRingHops at hhopsOk
                    have ⟨_, hrestHopsOk⟩ := Bool.and_eq_true_iff.mp hhopsOk
                    set strictLtPh : Bool :=
                      AS.groups.all fun g' =>
                        let chkSec (sec' : Nat) (ops' : List AffOp) : Bool :=
                          let (tQ', tC') := g'.secDom sec'
                          ops'.all fun op' =>
                            match op'.staticContribMatch? with
                            | some (o', num') => if o' == ob.objId then Aff.ltOn num' ob.phases tQ' tC' else true
                            | none => true
                        chkSec 0 g'.pre &&
                        (match g'.loop? with | none => true | some lp' => chkSec 1 lp'.body) &&
                        chkSec 2 g'.post
                    set midBound : Aff := if strictLtPh then ob.phases else ob.phases.add (Aff.const 1)
                    set midMaxK : Aff := if strictLtPh then ob.phases.add (Aff.const (-1)) else ob.phases
                    have hmidBdAJ0 : midBound.aJ = 0 := by
                      cases hst : strictLtPh <;> simp [midBound, hst, Aff.add, Aff.const, hphAJ0]
                    have hWltMax : numW.eval q j < midMaxK.eval q 0 := by
                      cases hst : strictLtPh with
                      | false => simp only [midMaxK, hst, Bool.false_eq_true, ↓reduceIte]; linarith
                      | true =>
                        simp only [midMaxK, hst, ↓reduceIte, Aff.eval_add]
                        have hc1 : (Aff.const (-1)).eval q 0 = -1 := by simp [Aff.eval, Aff.const]
                        linarith
                    have hWbd : numW.eval q j + 1 < midBound.eval q 0 := by
                      cases hst : strictLtPh with
                      | true => simp only [midBound, hst, ↓reduceIte]; exact hWltPh
                      | false =>
                        simp only [midBound, hst, Bool.false_eq_true, ↓reduceIte, Aff.eval_add]
                        have hc1 : (Aff.const 1).eval q 0 = 1 := by simp [Aff.eval, Aff.const]
                        linarith
                    obtain ⟨eCB, hcCB, hnumCB, hbefC1CB⟩ :=
                      checkRingHops_sound hq hpart hstepPos hhead0 hlastPh hmidBdAJ0 hWnn (by linarith) hWltMax hWbd
                        restH oFirst dFirst eC1 oProd sProd (by simpa using hrestHopsOk) hcC1 hnumC1' hmemRest
                    exact ⟨eCB, hcCB, hnumCB, before_trans hbefWC1 hbefC1CB⟩
                cases hgProd : AS.groups[prodGrp]? with
                | none => rw [hgProd] at hprodOk; cases hprodOk
                | some gProd =>
                  rw [hgProd] at hprodOk
                  have ⟨hprodNE, hprodCov⟩ := Bool.and_eq_true_iff.mp hprodOk
                  rw [Bool.not_eq_true'] at hprodNE
                  have hgProdMem : gProd ∈ AS.groups := List.mem_of_getElem? hgProd
                  cases htProdL : gProd.threads with
                  | nil => rw [htProdL] at hprodNE; cases hprodNE
                  | cons tProd _ =>
                    have ⟨htProdLt, hfindProd⟩ := find_of_group_mem (t := tProd) hpart hgProd (by rw [htProdL]; exact List.mem_cons_self)
                    have hprodTripPos : ∀ (secP : Nat) (numP : Aff) (tQP : Nat) (tCP : ℤ),
                        (secP, numP, tQP, tCP) ∈
                          ((let prodSites (sec : Nat) (ops : List AffOp) :=
                              let (tQ, tC) := gProd.secDom sec
                              ops.zipIdx.filterMap fun (op, oi) =>
                                match op.staticContribMatch? with
                                | some (o', num) =>
                                  if o' == ob.objId && gProd.hasPriorWaitFrom prodMin sec oi num oProd (num.add (Aff.const (sProd - 1)))
                                  then some (sec, num, tQ, tC) else none
                                | none => none
                            prodSites 0 gProd.pre ++
                            (match gProd.loop? with | none => [] | some lp => prodSites 1 lp.body) ++
                            prodSites 2 gProd.post)) →
                        secP = 1 → 1 ≤ (tQP : ℤ) * (q : ℤ) + tCP := by
                      intro secP numP tQP tCP hsm hs1; subst hs1
                      dsimp only at hsm
                      rcases List.mem_append.mp hsm with h12 | h3
                      · rcases List.mem_append.mp h12 with h1 | h2
                        · obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h1
                          cases hcm : op.staticContribMatch? with
                          | none => rw [hcm] at hf; cases hf
                          | some _ => rw [hcm] at hf; dsimp only at hf; split_ifs at hf <;> cases hf
                        · cases hlp : gProd.loop? with
                          | none => rw [hlp] at h2; cases h2
                          | some lp =>
                            rw [hlp] at h2
                            obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h2
                            have hT := Aff.leQ_sound ((hgrpsP gProd hgProdMem).2.2 lp hlp).2 hq
                            simp only [Aff.eval, Aff.const, zero_mul, add_zero] at hT
                            cases hcm : op.staticContribMatch? with
                            | none => rw [hcm] at hf; cases hf
                            | some p =>
                              rcases p with ⟨o', num'⟩
                              rw [hcm] at hf; dsimp only at hf
                              by_cases hc : (o' == ob.objId && gProd.hasPriorWaitFrom prodMin 1 oi num' oProd (num'.add (Aff.const (sProd - 1)))) = true
                              · rw [if_pos hc] at hf
                                injection hf with hf'; injection hf' with _ hr1; injection hr1 with _ hr2; injection hr2 with htQEq htCEq
                                simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at htQEq htCEq
                                subst htQEq; subst htCEq; exact hT
                              · rw [if_neg hc] at hf; cases hf
                      · obtain ⟨⟨op, oi⟩, _, hf⟩ := List.mem_filterMap.mp h3
                        cases hcm : op.staticContribMatch? with
                        | none => rw [hcm] at hf; cases hf
                        | some _ => rw [hcm] at hf; dsimp only at hf; split_ifs at hf <;> cases hf
                    obtain ⟨secP, numP, tQP, tCP, jP, hsmP, hjP1, hjP0, hnumPEq⟩ :=
                      checkSitesCover_sound hq hstepPos hhead0 hlastPh hprodCov hprodTripPos (by omega) hminBound hWltPh hWltPh
                    have hzipGet : ∀ {ops : List AffOp} {op : AffOp} {oi : Nat},
                        (op, oi) ∈ ops.zipIdx → oi < ops.length ∧ ops[oi]? = some op := by
                      intro ops op oi hm
                      obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hm
                      simp only [List.length_zipIdx] at hk; rw [List.getElem_zipIdx] at hkz
                      simp only [Nat.zero_add, Prod.mk.injEq] at hkz
                      rcases hkz with ⟨rfl, rfl⟩
                      exact ⟨hk, List.getElem?_eq_getElem hk⟩
                    have ⟨oiP, opP, hsecPLt, h0P, h1P, h2P, hcmP, hpwP, hgetP⟩ :
                        ∃ oiP opP, secP < 3 ∧
                          (secP = 0 → jP = 0 ∧ oiP < gProd.pre.length ∧ gProd.pre[oiP]? = some opP) ∧
                          (secP = 1 → ∃ lp, gProd.loop? = some lp ∧ jP < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oiP < lp.body.length ∧ lp.body[oiP]? = some opP) ∧
                          (secP = 2 → jP = 0 ∧ oiP < gProd.post.length ∧ gProd.post[oiP]? = some opP) ∧
                          opP.staticContribMatch? = some (ob.objId, numP) ∧
                          gProd.hasPriorWaitFrom prodMin secP oiP numP oProd (numP.add (Aff.const (sProd - 1))) = true ∧
                          (gProd.evalThreadOrig prodGrp tProd q).1[
                            if secP = 0 then oiP
                            else if secP = 1 then gProd.pre.length + jP * (match gProd.loop? with | some lp => lp.body.length | none => 0) + oiP
                            else gProd.pre.length + (match gProd.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiP]? =
                            some (if secP == 0 then AffOrigin.ctaPre prodGrp tProd oiP
                                  else if secP == 1 then AffOrigin.ctaLoop prodGrp tProd jP oiP
                                  else AffOrigin.ctaPost prodGrp tProd oiP, (opP.evalAct tProd q jP).1) := by
                      rcases List.mem_append.mp hsmP with h12 | h3
                      · rcases List.mem_append.mp h12 with h1 | h2
                        · obtain ⟨⟨opP, oiP⟩, hmz, hf⟩ := List.mem_filterMap.mp h1
                          have ⟨hoiLt, hop⟩ := hzipGet hmz
                          cases hcm : opP.staticContribMatch? with
                          | none => rw [hcm] at hf; cases hf
                          | some p =>
                            rcases p with ⟨o', n'⟩; rw [hcm] at hf; dsimp only at hf
                            by_cases hc : (o' == ob.objId && gProd.hasPriorWaitFrom prodMin 0 oiP n' oProd (n'.add (Aff.const (sProd - 1)))) = true
                            · rw [if_pos hc] at hf; injection hf with hf'
                              injection hf' with hsEq hr1; injection hr1 with hnEq _
                              subst hsEq; subst hnEq
                              simp only [Bool.and_eq_true, beq_iff_eq] at hc
                              obtain ⟨rfl, hpw⟩ := hc
                              have hj0 := hjP0 (by omega); subst hj0
                              exact ⟨oiP, opP, by omega, fun _ => ⟨rfl, hoiLt, hop⟩, fun h => absurd h (by omega),
                                fun h => absurd h (by omega), hcm, hpw, by simpa using evalThreadOrig_cta_pre hop⟩
                            · rw [if_neg hc] at hf; cases hf
                        · cases hlp : gProd.loop? with
                          | none => rw [hlp] at h2; cases h2
                          | some lp =>
                            rw [hlp] at h2
                            obtain ⟨⟨opP, oiP⟩, hmz, hf⟩ := List.mem_filterMap.mp h2
                            have ⟨hoiLt, hop⟩ := hzipGet hmz
                            cases hcm : opP.staticContribMatch? with
                            | none => rw [hcm] at hf; cases hf
                            | some p =>
                              rcases p with ⟨o', n'⟩; rw [hcm] at hf; dsimp only at hf
                              by_cases hc : (o' == ob.objId && gProd.hasPriorWaitFrom prodMin 1 oiP n' oProd (n'.add (Aff.const (sProd - 1)))) = true
                              · rw [if_pos hc] at hf; injection hf with hf'
                                injection hf' with hsEq hr1; injection hr1 with hnEq hr2
                                injection hr2 with htQEq htCEq
                                subst hsEq; subst hnEq
                                simp only [AffGroup.secDom, hlp, BEq.rfl, ↓reduceIte] at htQEq htCEq
                                subst htQEq; subst htCEq
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                                obtain ⟨rfl, hpw⟩ := hc
                                have hjLt := hjP1 rfl
                                exact ⟨oiP, opP, by omega, fun h => absurd h (by omega), fun _ => ⟨lp, rfl, hjLt, hoiLt, hop⟩,
                                  fun h => absurd h (by omega), hcm, hpw, by simpa [hlp] using evalThreadOrig_cta_loop hlp hjLt hop⟩
                              · rw [if_neg hc] at hf; cases hf
                      · obtain ⟨⟨opP, oiP⟩, hmz, hf⟩ := List.mem_filterMap.mp h3
                        have ⟨hoiLt, hop⟩ := hzipGet hmz
                        cases hcm : opP.staticContribMatch? with
                        | none => rw [hcm] at hf; cases hf
                        | some p =>
                          rcases p with ⟨o', n'⟩; rw [hcm] at hf; dsimp only at hf
                          by_cases hc : (o' == ob.objId && gProd.hasPriorWaitFrom prodMin 2 oiP n' oProd (n'.add (Aff.const (sProd - 1)))) = true
                          · rw [if_pos hc] at hf; injection hf with hf'
                            injection hf' with hsEq hr1; injection hr1 with hnEq _
                            subst hsEq; subst hnEq
                            simp only [Bool.and_eq_true, beq_iff_eq] at hc
                            obtain ⟨rfl, hpw⟩ := hc
                            have hj0 := hjP0 (by omega); subst hj0
                            exact ⟨oiP, opP, by omega, fun h => absurd h (by omega), fun h => absurd h (by omega),
                              fun _ => ⟨rfl, hoiLt, hop⟩, hcm, hpw, by simpa using evalThreadOrig_cta_post hop⟩
                          · rw [if_neg hc] at hf; cases hf
                    set idxP : Nat := if secP = 0 then oiP
                      else if secP = 1 then gProd.pre.length + jP * (match gProd.loop? with | some lp => lp.body.length | none => 0) + oiP
                      else gProd.pre.length + (match gProd.loop? with | none => 0 | some lp => (lp.tQ * (q : ℤ) + lp.tC).toNat * lp.body.length) + oiP
                    have hdomP : (secP = 0 → jP = 0 ∧ oiP < gProd.pre.length) ∧
                        (secP = 1 → ∃ lp, gProd.loop? = some lp ∧ jP < (lp.tQ * (q : ℤ) + lp.tC).toNat ∧ oiP < lp.body.length) ∧
                        (secP = 2 → jP = 0 ∧ oiP < gProd.post.length) :=
                      ⟨fun h => let ⟨a, b, _⟩ := h0P h; ⟨a, b⟩,
                       fun h => let ⟨lp, a, b, c, _⟩ := h1P h; ⟨lp, a, b, c⟩,
                       fun h => let ⟨a, b, _⟩ := h2P h; ⟨a, b⟩⟩
                    obtain ⟨htFinP, idxWP, hltWP, hbdP, hwWP, hnumWP⟩ :=
                      hasPriorWaitFrom_sound hq hpart htProdLt hfindProd hsecPLt rfl hdomP (by rw [hnumPEq]; exact hminBound) hpwP
                    have ⟨eY, hcY, hnumY, hbefWPY⟩ :
                        ∃ eY, (AS.toSyncModel q).contribObj? eY = some ob.objId ∧
                          (AS.toSyncPlan q).num eY = numP.eval q jP ∧
                          (AS.toSyncModel q).Before (AS.toSyncPlan q) (⟨tProd, htFinP⟩, idxWP) eY := by
                      cases opP with
                      | contrib o' amt' num' r' =>
                        simp only [AffOp.staticContribMatch?, Option.some.injEq, Prod.mk.injEq] at hcmP
                        obtain ⟨rfl, rfl⟩ := hcmP
                        obtain ⟨htFinP', _, hactP, hnumP'⟩ := cta_ev_of_orig htProdLt hfindProd hgetP
                        refine ⟨(⟨tProd, htFinP⟩, idxP), ?_, ?_, before_of_prog_lt hltWP hbdP⟩
                        · have : (⟨tProd, htFinP⟩ : Fin (AS.evalAllThreads q).size) = ⟨tProd, htFinP'⟩ := Fin.ext rfl
                          rw [this]; simp [SyncModel.contribObj?, hactP, AffOp.evalAct]
                        · have : (⟨tProd, htFinP⟩ : Fin (AS.evalAllThreads q).size) = ⟨tProd, htFinP'⟩ := Fin.ext rfl
                          rw [this, hnumP']
                      | tmaCopy o' sb ss byts num' r' =>
                        simp only [AffOp.staticContribMatch?, Option.some.injEq, Prod.mk.injEq] at hcmP
                        obtain ⟨rfl, rfl⟩ := hcmP
                        obtain ⟨htFinP', eDone, hcD, hnumD, hbefD⟩ := copyDone_ev_of_tmaCopy htProdLt hfindProd hsecPLt
                          (fun h => let ⟨a, _, b⟩ := h0P h; ⟨a, b⟩)
                          (fun h => let ⟨lp, a, b, _, c⟩ := h1P h; ⟨lp, a, b, c⟩)
                          (fun h => let ⟨a, _, b⟩ := h2P h; ⟨a, b⟩)
                          (by simpa [AffOp.evalAct] using hgetP)
                        exact ⟨eDone, hcD, hnumD, before_trans (before_of_prog_lt hltWP hbdP) (by simpa using hbefD)⟩
                      | _ => simp [AffOp.staticContribMatch?] at hcmP
                    have hnumCBWP : (AS.toSyncPlan q).num eCB = (AS.toSyncPlan q).num (⟨tProd, htFinP⟩, idxWP) := by
                      rw [hnumCB, hnumWP, Aff.eval_add]
                      simp only [Aff.eval, Aff.const, zero_mul, zero_add] at hnumPEq ⊢; omega
                    refine ⟨eY, hcY, ?_,
                      before_trans hbefWCB (before_trans (before_of_phase hcCB hwWP hnumCBWP) hbefWPY)⟩
                    rw [hnumY, hnumPEq, hnumW]

/-- Master soundness theorem (all 6 `SyncModel` conditions): `AS.checkAll = true` implies
`Exact`, `Enough`, `NoEarlyArrival`, `NoLapping`, `NoCircularWait`, `WellNumbered` for every `q ≥ 1`. -/
theorem AffSpec.conditionsHold_of_checkAll {AS : AffSpec} {q : Nat} (hq : 1 ≤ q)
    (hchk : AS.checkAll = true) :
    (AS.toSyncModel q).Exact (AS.toSyncPlan q) ∧
    (AS.toSyncModel q).Enough (AS.toSyncPlan q) ∧
    (AS.toSyncModel q).NoEarlyArrival (AS.toSyncPlan q) ∧
    (AS.toSyncModel q).NoLapping (AS.toSyncPlan q) ∧
    (AS.toSyncModel q).NoCircularWait (AS.toSyncPlan q) ∧
    (AS.toSyncModel q).WellNumbered (AS.toSyncPlan q) := by
  unfold AffSpec.checkAll at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hpart, hwn⟩, hen⟩, hncw⟩, hexBody⟩, hord⟩ := hchk
  have hcs : AS.checkCopySlots = true := by
    unfold AffSpec.checkNoCircularWait at hncw
    simp only [Bool.and_eq_true] at hncw
    exact hncw.1.1.1.1.1.1.1.1
  have hex : AS.checkExact = true := by
    unfold AffSpec.checkExact; exact Bool.and_eq_true_iff.mpr ⟨hcs, hexBody⟩
  have hE := AffSpec.exact_of_check hq hpart hex
  have hno23 : (AS.objects.all fun ob => ob.objId % 5 != 2 && ob.objId % 5 != 3) = true := by
    apply List.all_eq_true.mpr
    intro ob hobMem
    unfold AffSpec.checkExact AffSpec.checkExactBody at hex; simp only [Bool.and_eq_true] at hex
    have h := List.all_eq_true.mp hex.2.1.1 ob hobMem
    unfold AffSpec.checkObjExact at h; simp only [Bool.and_eq_true] at h
    exact Bool.and_eq_true_iff.mpr ⟨h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2⟩
  have hN := AffSpec.enough_of_check hq hpart hno23 hen
  have hO := AffSpec.noCircularWait_of_check hq hpart hncw
  have hW := AffSpec.wellNumbered_of_check hq hpart hwn
  have ⟨hG1, hG2⟩ := AffSpec.orderRules_of_check hq hpart hen hex hord
  exact ⟨hE, hN, hG1, hG2, hO, hW⟩

/-- Master soundness theorem: `AS.checkAll = true` implies `DeadlockFree` and `Terminates`
for every `q ≥ 1`! -/
theorem AffSpec.deadlockFree_of_checkAll {AS : AffSpec} {q : Nat} (hq : 1 ≤ q)
    (hchk : AS.checkAll = true) :
    (AS.toSyncModel q).DeadlockFree ∧ (AS.toSyncModel q).Terminates := by
  obtain ⟨hE, hN, hG1, hG2, hO, hW⟩ := AffSpec.conditionsHold_of_checkAll hq hchk
  exact ⟨SyncModel.deadlockFree hE hN hG1 hG2 hO hW,
         SyncModel.terminates hE hN hG1 hG2 hO hW⟩

end PipeDlfCore
end PtxSem.Symbolic.Reconstruct.DlfDrf
