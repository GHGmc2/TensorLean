import Smt
import Smt.Real
import Auto
import Std.Tactic.BVDecide
import Reconstruct.Tactic
import Reconstruct.CertRules

/-! Release-boundary external-tactic bridge for `ProofCore` proof reconstruction.

Provides clean, general tactics backed by standard Lean 4 proof automation:
- `recon_smt_int`: kernel-reconstructed `lean-smt` (`smt`, no `+trust`) over first-order
  `ℤ`/`ℕ`/`Bool`/`Prop` hypotheses (with `Finset`/`Real`/`ExtReal`/`BitVec` filtered out).
- `recon_smt_real`: kernel-reconstructed `lean-smt` (`smt`, no `+trust`) over `ℝ` after
  abstracting higher-order subterms (`Finset.sum`, `Finset.sup`, `Real.exp`, `Real.sqrt`,
  `Real.tanh`, `Real.log`) into fresh `ℝ` variables (matching `ptxsem check`'s first-order
  skeleton abstraction).
- `recon_bv_or_simp`: general disjoint-bit `BitVec.ofNat w` OR-to-addition normalization
  backed by `Nat.eq_of_testBit_eq`.
- `recon_auto_smt`: unified late fallback (`grind` → `recon_smt_int` → `recon_smt_real`).
-/

namespace PtxSem.Symbolic.Reconstruct
open Lean Elab Tactic Meta PtxSem.Semantics PtxSem.Symbolic SymValue

-- `import Auto` registers `Auto.instToExprInt_auto`, which quotes `(0 : ℤ)` as `Int.ofNat 0`
-- instead of `OfNat.ofNat ℤ 0`, breaking `Omega.omega` on generated `0 : ℤ` bounds.
-- Restore Lean's standard `Lean.instToExprInt` at higher priority.
attribute [instance 2000] Lean.instToExprInt

/-! ## 1. General Disjoint-Bit `BitVec` OR-to-Addition Law -/

/-- Disjoint bit-OR on natural numbers: `(a * 2^k) ||| r = a * 2^k + r` whenever `r < 2^k`. -/
theorem nat_lor_mul_pow2 {a r k : ℕ} (hr : r < 2 ^ k) :
    (a * 2 ^ k) ||| r = a * 2 ^ k + r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.mul_comm a (2 ^ k), Nat.testBit_two_pow_mul_add _ hr,
    Nat.testBit_two_pow_mul]
  by_cases hi : k ≤ i
  · have hr0 : r.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hi))
    simp [hi, hr0]
  · simp [hi]

/-- Disjoint bit-OR on `BitVec w` lifted to `ℤ`: for `0 ≤ a`, `a * 2^k + r < 2^w`, `0 ≤ r < 2^k`,
`((BitVec.ofNat w (a * 2^k).toNat ||| BitVec.ofNat w r.toNat).toNat : ℤ) = a * 2^k + r`. -/
theorem bv_or_mul_pow2_int {w k : ℕ} {a r : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * (((2 ^ k : ℕ) : ℤ)) + r < (((2 ^ w : ℕ) : ℤ)))
    (hr0 : 0 ≤ r) (hr1 : r < (((2 ^ k : ℕ) : ℤ))) :
    (((BitVec.ofNat w (a * (((2 ^ k : ℕ) : ℤ))).toNat ||| BitVec.ofNat w r.toNat).toNat : ℤ)) =
      a * (((2 ^ k : ℕ) : ℤ)) + r := by
  have h1 : ((a.toNat : ℤ)) = a := Int.toNat_of_nonneg ha0
  have h2 : ((r.toNat : ℤ)) = r := Int.toNat_of_nonneg hr0
  have hr_nat : r.toNat < 2 ^ k := by omega
  have ha_cast : (((a.toNat * 2 ^ k : ℕ) : ℤ)) = a * ((2 ^ k : ℕ) : ℤ) := by
    push_cast; rw [h1]
  have ha_nat : (a * ((2 ^ k : ℕ) : ℤ)).toNat = a.toNat * 2 ^ k := by
    rw [← ha_cast, Int.toNat_natCast]
  have hsum_cast : (((a.toNat * 2 ^ k + r.toNat : ℕ) : ℤ)) = a * ((2 ^ k : ℕ) : ℤ) + r := by
    push_cast; rw [h1, h2]
  have hsum_lt : a.toNat * 2 ^ k + r.toNat < 2 ^ w := by omega
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha_nat,
      Nat.mod_eq_of_lt (by omega : a.toNat * 2 ^ k < 2 ^ w),
      Nat.mod_eq_of_lt (by omega : r.toNat < 2 ^ w),
      nat_lor_mul_pow2 hr_nat, hsum_cast]

/-- Specialized `k = 4` (`16 = 2^4`) instance of `bv_or_mul_pow2_int` for direct `simp` rewriting. -/
theorem bv64_or_mul_16_int {a r : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * 16 + r < 18446744073709551616)
    (hr0 : 0 ≤ r) (hr1 : r < 16) :
    (((BitVec.ofNat 64 (a * 16).toNat ||| BitVec.ofNat 64 r.toNat).toNat : ℤ)) = a * 16 + r :=
  bv_or_mul_pow2_int (w := 64) (k := 4) ha0 (by simpa using ha1) hr0 (by simpa using hr1)

/-- Specialized `k = 3` (`8 = 2^3`) instance of `bv_or_mul_pow2_int`. -/
theorem bv64_or_mul_8_int {a r : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * 8 + r < 18446744073709551616)
    (hr0 : 0 ≤ r) (hr1 : r < 8) :
    (((BitVec.ofNat 64 (a * 8).toNat ||| BitVec.ofNat 64 r.toNat).toNat : ℤ)) = a * 8 + r :=
  bv_or_mul_pow2_int (w := 64) (k := 3) ha0 (by simpa using ha1) hr0 (by simpa using hr1)

/-- Specialized `k = 5` (`32 = 2^5`) instance of `bv_or_mul_pow2_int`. -/
theorem bv64_or_mul_32_int {a r : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * 32 + r < 18446744073709551616)
    (hr0 : 0 ≤ r) (hr1 : r < 32) :
    (((BitVec.ofNat 64 (a * 32).toNat ||| BitVec.ofNat 64 r.toNat).toNat : ℤ)) = a * 32 + r :=
  bv_or_mul_pow2_int (w := 64) (k := 5) ha0 (by simpa using ha1) hr0 (by simpa using hr1)

/-- Ground `BitVec.ofNat` OR simplification on `ℤ` (`a ||| 0 = a` and `0 ||| r = r`). -/
theorem bv_or_zero_right_int {w : ℕ} {a : ℤ} (ha0 : 0 ≤ a) (ha1 : a < ((2 ^ w : ℕ) : ℤ)) :
    (((BitVec.ofNat w a.toNat ||| BitVec.ofNat w (0 : ℤ).toNat).toNat : ℤ)) = a := by
  have h1 : ((a.toNat : ℤ)) = a := Int.toNat_of_nonneg ha0
  have hlt : a.toNat < 2 ^ w := by omega
  simp only [Int.toNat_zero, BitVec.or_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h1]

theorem bv32_or_zero_const_int {r : ℤ} (hr0 : 0 ≤ r) (hr1 : r < 4294967296) :
    (((BitVec.ofNat 32 (0 : ℤ).toNat ||| BitVec.ofNat 32 r.toNat).toNat : ℤ)) = r := by
  have h1 : ((r.toNat : ℤ)) = r := Int.toNat_of_nonneg hr0
  have hlt : r.toNat < 2 ^ 32 := by omega
  simp only [Int.toNat_zero, BitVec.zero_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h1]

/-- Commuted disjoint bit-OR on `BitVec w` lifted to `ℤ`: `(r ||| a * 2^k) = r + a * 2^k`
whenever `0 ≤ r < 2^k`, `0 ≤ a`, and `a * 2^k + r < 2^w`. -/
theorem bv_or_right_mul_pow2_int {w k : ℕ} {a r : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * (((2 ^ k : ℕ) : ℤ)) + r < (((2 ^ w : ℕ) : ℤ)))
    (hr0 : 0 ≤ r) (hr1 : r < (((2 ^ k : ℕ) : ℤ))) :
    (((BitVec.ofNat w r.toNat ||| BitVec.ofNat w (a * (((2 ^ k : ℕ) : ℤ))).toNat).toNat : ℤ)) =
      r + a * (((2 ^ k : ℕ) : ℤ)) := by
  rw [BitVec.or_comm, bv_or_mul_pow2_int ha0 ha1 hr0 hr1, add_comm]

/-- Specialized 32-bit `r ||| 8 = r + 8` for `0 ≤ r < 8` (both `(8 : ℤ).toNat` and `8` forms). -/
theorem bv32_or_const_8_int {r : ℤ} (hr0 : 0 ≤ r) (hr1 : r < 8) :
    (((BitVec.ofNat 32 r.toNat ||| BitVec.ofNat 32 (8 : ℤ).toNat).toNat : ℤ)) = r + 8 := by
  have h := bv_or_right_mul_pow2_int (w := 32) (k := 3) (a := 1) (r := r)
    (by omega) (by norm_num; omega) hr0 (by norm_num; omega)
  simpa using h

theorem bv32_or_const_8_nat_int {r : ℤ} (hr0 : 0 ≤ r) (hr1 : r < 8) :
    (((BitVec.ofNat 32 r.toNat ||| BitVec.ofNat 32 8).toNat : ℤ)) = r + 8 := by
  simpa using bv32_or_const_8_int hr0 hr1

/-- Specialized 32-bit `k = 7` (`128 = 2^7`) disjoint bit-OR lifted to `ℤ` (both argument orders). -/
theorem bv32_or_mul_128_int {a r : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * 128 + r < 4294967296)
    (hr0 : 0 ≤ r) (hr1 : r < 128) :
    (((BitVec.ofNat 32 (a * 128).toNat ||| BitVec.ofNat 32 r.toNat).toNat : ℤ)) = a * 128 + r :=
  bv_or_mul_pow2_int (w := 32) (k := 7) ha0 (by simpa using ha1) hr0 (by simpa using hr1)

theorem bv32_or_right_mul_128_int {a r : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * 128 + r < 4294967296)
    (hr0 : 0 ≤ r) (hr1 : r < 128) :
    (((BitVec.ofNat 32 r.toNat ||| BitVec.ofNat 32 (a * 128).toNat).toNat : ℤ)) = r + a * 128 :=
  bv_or_right_mul_pow2_int (w := 32) (k := 7) ha0 (by simpa using ha1) hr0 (by simpa using hr1)

/-- Disjoint 3-range bit-OR on 32-bit values: `(r + a * 128) ||| c = r + a * 128 + c`
whenever `0 ≤ r < 8` (bits 0..2), `0 ≤ c < 128` with `8 ∣ c` (bits 3..6), and `a * 128 + c + r < 2^32`. -/
theorem bv32_or_add_mul_128_mid_int {a r c : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * 128 + c + r < 4294967296)
    (hr0 : 0 ≤ r) (hr1 : r < 8)
    (hc0 : 0 ≤ c) (hc1 : c < 128) (hcdvd : c % 8 = 0) :
    (((BitVec.ofNat 32 (r + a * 128).toNat ||| BitVec.ofNat 32 c.toNat).toNat : ℤ)) =
      r + a * 128 + c := by
  have haN : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
  have hrN : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hcN : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc0
  have h1 : (r + a * 128).toNat = r.toNat + a.toNat * 128 := by omega
  have hsum : (r.toNat + a.toNat * 128) ||| c.toNat = r.toNat + a.toNat * 128 + c.toNat := by
    have hcr : c.toNat = (c.toNat / 8) * 8 := by omega
    have hlow : (c.toNat / 8) * 8 + r.toNat < 128 := by omega
    have hmid : (c.toNat / 8) * 8 ||| r.toNat = (c.toNat / 8) * 8 + r.toNat :=
      nat_lor_mul_pow2 (a := c.toNat / 8) (r := r.toNat) (k := 3) (by omega)
    have htop1 : a.toNat * 128 ||| r.toNat = a.toNat * 128 + r.toNat :=
      nat_lor_mul_pow2 (a := a.toNat) (r := r.toNat) (k := 7) (by omega)
    have htop2 : a.toNat * 128 ||| (c.toNat + r.toNat) = a.toNat * 128 + (c.toNat + r.toNat) :=
      nat_lor_mul_pow2 (a := a.toNat) (r := c.toNat + r.toNat) (k := 7) (by omega)
    calc (r.toNat + a.toNat * 128) ||| c.toNat
        = (a.toNat * 128 + r.toNat) ||| c.toNat := by rw [Nat.add_comm]
      _ = (a.toNat * 128 ||| r.toNat) ||| c.toNat := by rw [htop1]
      _ = a.toNat * 128 ||| (r.toNat ||| c.toNat) := by rw [Nat.or_assoc]
      _ = a.toNat * 128 ||| (c.toNat ||| r.toNat) := by rw [Nat.or_comm r.toNat c.toNat]
      _ = a.toNat * 128 ||| (c.toNat + r.toNat) := by rw [hcr, hmid]
      _ = a.toNat * 128 + (c.toNat + r.toNat) := htop2
      _ = r.toNat + a.toNat * 128 + c.toNat := by omega
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
      Nat.mod_eq_of_lt (by omega : r.toNat + a.toNat * 128 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32), hsum]
  omega

theorem bv32_or_mul_128_add_mid_int {a r c : ℤ}
    (ha0 : 0 ≤ a) (ha1 : a * 128 + c + r < 4294967296)
    (hr0 : 0 ≤ r) (hr1 : r < 8)
    (hc0 : 0 ≤ c) (hc1 : c < 128) (hcdvd : c % 8 = 0) :
    (((BitVec.ofNat 32 (a * 128 + r).toNat ||| BitVec.ofNat 32 c.toNat).toNat : ℤ)) =
      a * 128 + r + c := by
  have h := bv32_or_add_mul_128_mid_int ha0 ha1 hr0 hr1 hc0 hc1 hcdvd
  rw [add_comm (a * 128) r] at *
  exact h

/-- Truncated div/mod linear-index reassembly modulo `M` (`Int.mul_tdiv_add_tmod`). -/
theorem int_add_tdiv_tmod_emod_mul {p x d k dk M : ℤ} (hdk : dk = d * k) :
    ((p + (x.tdiv d % M) * dk) + (x.tmod d % M) * k) % M = (p + x * k) % M := by
  subst hdk
  rw [Int.add_emod, Int.add_emod p,
      Int.mul_emod (x.tdiv d % M), Int.emod_emod, ← Int.mul_emod,
      Int.mul_emod (x.tmod d % M), Int.emod_emod, ← Int.mul_emod,
      ← Int.add_emod p, ← Int.add_emod]
  have h : p + x.tdiv d * (d * k) + x.tmod d * k = p + (d * x.tdiv d + x.tmod d) * k := by ring
  rw [h, Int.mul_tdiv_add_tmod]

/-- Signed 64-bit reinterpretation preserves residue modulo `2^64` under affine scaling. -/
theorem int_toSigned_w64_emod_mul {p x k : ℤ} :
    (p + toSigned .w64 (x % 18446744073709551616) * k) % 18446744073709551616 =
      (p + x * k) % 18446744073709551616 := by
  have hs : toSigned .w64 (x % 18446744073709551616) % 18446744073709551616 =
      x % 18446744073709551616 := by
    unfold toSigned; simp only [Width.bits]; split_ifs <;> omega
  rw [Int.add_emod, Int.mul_emod (toSigned .w64 _), hs, ← Int.mul_emod, ← Int.add_emod]

/-- If `x ∈ [0, 2^64)` has nonnegative `toSigned .w64 x`, then `toSigned .w64 x = x`. -/
theorem toSigned_w64_of_nonneg {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 18446744073709551616)
    (h2 : 0 ≤ toSigned .w64 x) : toSigned .w64 x = x := by
  unfold toSigned at h2 ⊢
  simp only [Width.bits] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

/-! ## 1b. General Integer Division / Modulo & Non-Contextual `Finset.Ico` Sum Simplification -/

/-- Symmetric form of `int_mul_add_ediv_self`: `(a * c + b) / c = a` for `0 < c` and `0 ≤ b < c`. -/
theorem int_mul_right_add_ediv_self {a b c : ℤ} (hc : 0 < c) (hb0 : 0 ≤ b) (hb1 : b < c) :
    (a * c + b) / c = a := by
  rw [mul_comm]; exact int_mul_add_ediv_self hc hb0 hb1

/-- Remainder in the second period `[k, 2k)`: `x % k = x - k` for `0 < k`, `k ≤ x < 2 * k`. -/
theorem int_emod_eq_sub_of_bounds {x k : ℤ} (_hk : 0 < k) (h1 : k ≤ x) (h2 : x < 2 * k) :
    x % k = x - k := by
  rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

theorem int_add_sub_cancel_left (a b : ℤ) : a + (b - a) = b := by omega

theorem int_sub_add_cancel_right (a b : ℤ) : (b - a) + a = b := by omega

/-- Pointwise `Finset.Ico` sum congruence with explicit `a ≤ j` and `j < b` bounds. -/
theorem finset_sum_Ico_congr_bounds {α : Type*} [AddCommMonoid α] {a b : ℤ} {f g : ℤ → α}
    (h : ∀ j : ℤ, a ≤ j → j < b → f j = g j) :
    (∑ j ∈ Finset.Ico a b, f j) = (∑ j ∈ Finset.Ico a b, g j) :=
  Finset.sum_congr rfl fun j hj => h j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2

private partial def collectIcoSums (e : Expr) (acc : Array Expr) : Array Expr :=
  let eC := e.consumeMData
  if eC.isAppOfArity ``Finset.sum 5 && (eC.getArg! 3).consumeMData.isAppOfArity ``Finset.Ico 5 then
    if acc.contains eC then acc else acc.push eC
  else match eC with
  | .app f a => collectIcoSums a (collectIcoSums f acc)
  | _ => acc

/-- Find a `j`-free linear `Int` atomic `ite` condition inside a `Finset.sum` body for clean case splitting. -/
private partial def findSplitCondInSums (e : Expr) : Option Expr :=
  let sums := collectIcoSums e #[]
  Id.run do
    for s in sums do
      match (s.getArg! 4).consumeMData with
      | .lam _ _ b _ =>
        let hit := b.find? fun x =>
          let xC := x.consumeMData
          if xC.isAppOfArity ``ite 5 then
            let c := (xC.getArg! 1).consumeMData
            !c.hasLooseBVars &&
            (c.isAppOfArity ``Eq 3 || c.isAppOfArity ``LT.lt 4 || c.isAppOfArity ``LE.le 4) &&
            (c.find? fun t => t.isConstOf ``Real || t.isConstOf ``Finset.sum || t.isConstOf ``BitVec).isNone
          else false
        if let some x := hit then
          return some (x.consumeMData.getArg! 1).consumeMData
      | _ => pure ()
    return none

private partial def collectFVarsSimple (e : Expr) (acc : Std.HashSet FVarId) : Std.HashSet FVarId :=
  match e with
  | .fvar fv => acc.insert fv
  | .app f a => collectFVarsSimple a (collectFVarsSimple f acc)
  | .mdata _ b | .proj _ _ b => collectFVarsSimple b acc
  | .letE _ t v b _ => collectFVarsSimple b (collectFVarsSimple v (collectFVarsSimple t acc))
  | .lam _ d b _ | .forallE _ d b _ => collectFVarsSimple b (collectFVarsSimple d acc)
  | _ => acc

/-- Simplify `Finset.sum (Finset.Ico a b)` bodies non-contextually using pure `MetaM` `Meta.simp`
with cone-of-influence filtered `Omega.omega` discharging, without pushing outer `0 < ∑ ...` `ite`
guards into the contextual simp set. -/
elab "recon_simp_ico_sums" : tactic => do
  let tgt ← withMainContext do instantiateMVars (← getMainTarget)
  let sums := collectIcoSums tgt #[]
  if sums.isEmpty then return
  let mut st : SimpTheorems := {}
  for n in #[
      ``toSigned_w32_of_bounds, ``toSigned_w64_of_bounds, ``Int.emod_eq_of_lt, ``Int.ediv_eq_zero_of_lt,
      ``int_emod_eq_sub_of_bounds, ``int_add_sub_cancel_left, ``int_sub_add_cancel_right,
      ``Int.tdiv_eq_ediv_of_nonneg, ``Int.tmod_eq_emod_of_nonneg,
      ``int_ediv_mul_lt_iff_of_dvd, ``int_emod_add_ediv_mul, ``Int.mul_add_emod_self_right,
      ``int_mul_right_add_ediv_self,
      ``eq_true, ``eq_false,
      ``Int.cast_zero, ``Int.cast_one, ``zero_add, ``add_zero, ``ite_true, ``ite_false,
      ``true_and, ``and_true, ``false_and, ``and_false, ``true_or, ``or_true, ``false_or, ``or_false,
      ``not_true_eq_false, ``not_false_eq_true, ``Int.add_assoc, ``Int.add_zero, ``Int.zero_add] do
    try st ← st.addConst n catch _ => pure ()
  let simpCfg : Simp.Config := { zeta := false, zetaDelta := false, contextual := false }
  for s in sums do
    if (← getGoals).isEmpty then return
    let g ← getMainGoal
    let ico := (s.getArg! 3).consumeMData
    let f := s.getArg! 4
    let a := ico.getArg! 3
    let b := ico.getArg! 4
    let savedGs ← getGoals
    let saved ← Meta.saveState
    try
      let res? ← g.withContext do
        withLocalDeclD `_j (mkConst ``Int) fun jFv => do
        let loTy ← mkAppM ``LE.le #[a, jFv]
        let hiTy ← mkAppM ``LT.lt #[jFv, b]
        withLocalDeclD `_hj_lo loTy fun loFv => do
        withLocalDeclD `_hj_hi hiTy fun hiFv => do
        let mut pureFactArr : Array (Expr × Std.HashSet FVarId) := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail || decl.isLet then continue
          let ty ← instantiateMVars decl.type
          if !(← isProp ty) then continue
          if ty.consumeMData.isForall ||
             (ty.find? fun x =>
               x.isConstOf ``Real || x.isConstOf ``ExtReal || x.isConstOf ``BitVec ||
               x.isConstOf ``Finset.sum || x.isConstOf ``Finset.Ico ||
               x.isConstOf ``PtxSem.Semantics.toSigned || x.isConstOf ``ite ||
               x.isConstOf ``Int.tdiv || x.isConstOf ``Int.tmod).isSome then
            continue
          let fvs := collectFVarsSimple ty {}
          if !fvs.isEmpty then
            pureFactArr := pureFactArr.push (decl.toExpr, fvs)
        let body := (mkApp f jFv).headBeta
        let ctx ← Simp.mkContext simpCfg (simpTheorems := #[st]) (congrTheorems := ← getSimpCongrTheorems)
        let disch (e : Expr) : SimpM (Option Expr) := do
          let eC := (← instantiateMVars e).consumeMData
          let inner := if eC.isAppOfArity ``Not 1 then (eC.getArg! 0).consumeMData else eC
          let isIntRel :=
            (inner.isAppOfArity ``LE.le 4 && (inner.getArg! 0).isConstOf ``Int) ||
            (inner.isAppOfArity ``LT.lt 4 && (inner.getArg! 0).isConstOf ``Int) ||
            (inner.isAppOfArity ``Eq 3 && (inner.getArg! 0).isConstOf ``Int) ||
            (inner.isAppOfArity ``Ne 3 && (inner.getArg! 0).isConstOf ``Int)
          if !isIntRel then return none
          if (inner.find? fun x => x.isConstOf ``Real || x.isConstOf ``BitVec || x.isConstOf ``Finset.sum ||
              x.isConstOf ``PtxSem.Semantics.toSigned || x.isConstOf ``ite ||
              x.isConstOf ``Int.tdiv || x.isConstOf ``Int.tmod).isSome then
            return none
          let s0 ← Meta.saveState
          try
            let mvar ← mkFreshExprMVar e
            match ← mvar.mvarId!.falseOrByContra with
            | none => return some (← instantiateMVars mvar)
            | some m1 =>
              m1.withContext do
                let eFvs := collectFVarsSimple inner {}
                let relFacts : List Expr := pureFactArr.foldl (init := []) fun acc (fx, fvs) =>
                  if eFvs.any (fun fv => fvs.contains fv) then fx :: acc else acc
                let hNot := (← getLCtx).lastDecl.get!.toExpr
                Lean.Elab.Tactic.Omega.omega (hNot :: relFacts) m1
              return some (← instantiateMVars mvar)
          catch _ =>
            s0.restore
            return none
        let (r, _) ← Meta.simp body ctx (discharge? := some disch)
        if r.expr == body then return none
        let eqPrf ← match r.proof? with
          | some p => pure p
          | none => mkEqRefl body
        let rhsVal ← instantiateMVars r.expr
        let eqPrf ← instantiateMVars eqPrf
        if rhsVal.containsFVar loFv.fvarId! || rhsVal.containsFVar hiFv.fvarId! || eqPrf.hasExprMVar then
          return none
        let gLam ← mkLambdaFVars #[jFv] rhsVal
        let congrBody ← mkLambdaFVars #[jFv, loFv, hiFv] eqPrf
        let sumEqPrf ← mkAppOptM ``finset_sum_Ico_congr_bounds #[
          some (s.getArg! 1), some (s.getArg! 2), some a, some b, some f, some gLam, some congrBody]
        let fullEqTy ← inferType sumEqPrf
        return some (fullEqTy, sumEqPrf)
      if let some (fullEqTy, sumEqPrf) := res? then
        setGoals savedGs
        let (hFv, g1) ← (← (← getMainGoal).assert `_hsum fullEqTy sumEqPrf).intro1P
        replaceMainGoal [g1]
        let hId := mkIdent (← g1.withContext do hFv.getUserName)
        evalTactic (← `(tactic| rw [$hId:ident]; try clear $hId:ident))
        if (← getGoals).isEmpty then return
      else
        saved.restore; setGoals savedGs
    catch _ =>
      saved.restore; setGoals savedGs

/-- Case-split on a `j`-free linear `Int` `ite` condition appearing inside a `Finset.sum` body. -/
elab "recon_split_sum_ite_cond" : tactic => do
  let tgt ← withMainContext do instantiateMVars (← getMainTarget)
  let some cond := findSplitCondInSums tgt | throwError "recon_split_sum_ite_cond: no j-free Int ite cond"
  let g ← getMainGoal
  let emPrf ← g.withContext do mkAppM ``Classical.em #[cond]
  let (hFv, g1) ← (← g.assert `_hsplit_em (← g.withContext do inferType emPrf) emPrf).intro1P
  replaceMainGoal [g1]
  let hId := mkIdent (← g1.withContext do hFv.getUserName)
  evalTactic (← `(tactic| rcases $hId:ident with _hsum_c | _hsum_c))

/-! ## 1c. Bounded-Domain `native_decide` Closer (`recon_bounded_native_decide`) -/

theorem bounded_int_apply_1 (lo hi : ℤ) (len : ℕ) (hlen : (hi - lo).toNat = len) (P : ℤ → Prop)
    (hAll : ∀ k : Fin len, P (lo + (k.val : ℤ)))
    {v : ℤ} (hlo : lo ≤ v) (hhi : v < hi) : P v := by
  have hk : (v - lo).toNat < len := by omega
  have heq : lo + (((v - lo).toNat : ℤ)) = v := by omega
  rw [← heq]
  exact hAll ⟨(v - lo).toNat, hk⟩

theorem bounded_int_apply_2 (lo₁ hi₁ : ℤ) (len₁ : ℕ) (hlen₁ : (hi₁ - lo₁).toNat = len₁)
    (lo₂ hi₂ : ℤ) (len₂ : ℕ) (hlen₂ : (hi₂ - lo₂).toNat = len₂) (P : ℤ → ℤ → Prop)
    (hAll : ∀ k₁ : Fin len₁, ∀ k₂ : Fin len₂, P (lo₁ + (k₁.val : ℤ)) (lo₂ + (k₂.val : ℤ)))
    {v₁ v₂ : ℤ} (hlo₁ : lo₁ ≤ v₁) (hhi₁ : v₁ < hi₁)
    (hlo₂ : lo₂ ≤ v₂) (hhi₂ : v₂ < hi₂) : P v₁ v₂ := by
  have hk₁ : (v₁ - lo₁).toNat < len₁ := by omega
  have hk₂ : (v₂ - lo₂).toNat < len₂ := by omega
  have heq₁ : lo₁ + (((v₁ - lo₁).toNat : ℤ)) = v₁ := by omega
  have heq₂ : lo₂ + (((v₂ - lo₂).toNat : ℤ)) = v₂ := by omega
  rw [← heq₁, ← heq₂]
  exact hAll ⟨(v₁ - lo₁).toNat, hk₁⟩ ⟨(v₂ - lo₂).toNat, hk₂⟩

/-- Construct a canonical `OfNat.ofNat ℤ n (instOfNat n)` (or negated) numeral recognized by `omega`. -/
private def mkIntExpr (z : ℤ) : MetaM Expr := do
  if z ≥ 0 then
    let n := mkRawNatLit z.toNat
    return mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Int) n
      (mkApp (mkConst ``instOfNat) n)
  else
    let n := mkRawNatLit (-z).toNat
    let pos := mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) (mkConst ``Int) n
      (mkApp (mkConst ``instOfNat) n)
    mkAppM ``Neg.neg #[pos]

private partial def getIntLitSimple? (e : Expr) : Option ℤ :=
  let eC := e.consumeMData
  if eC.isAppOfArity ``OfNat.ofNat 3 then
    match (eC.getArg! 1).consumeMData with
    | .lit (.natVal n) => some (n : ℤ)
    | _ => none
  else if eC.isAppOfArity ``Int.ofNat 1 then
    getIntLitSimple? (eC.getArg! 0)
  else if eC.isAppOfArity ``Neg.neg 3 then
    match getIntLitSimple? (eC.getArg! 2) with
    | some z => some (-z)
    | none => none
  else none

private def tryOmegaSimple (facts : List Expr) (e : Expr) : MetaM (Option Expr) := do
  let saved ← Meta.saveState
  try
    let mvar ← mkFreshExprMVar e
    match ← mvar.mvarId!.falseOrByContra with
    | none => return some (← instantiateMVars mvar)
    | some m1 =>
      m1.withContext do
        let hNot := (← getLCtx).lastDecl.get!.toExpr
        Lean.Elab.Tactic.Omega.omega (hNot :: facts) m1
      return some (← instantiateMVars mvar)
  catch _ =>
    saved.restore
    return none

private def findTightIntBounds (pureFactArr : Array (Expr × Expr × Std.HashSet FVarId))
    (vFv : FVarId) (maxLen : Nat := 1024) : MetaM (Option (ℤ × Expr × Expr × Nat × Expr × Expr)) := do
  let vE := Expr.fvar vFv
  let mut relFacts : List Expr := []
  let mut loCands : Array ℤ := #[0]
  let mut hiCands : Array ℤ := #[]
  for (fx, ty, fvs) in pureFactArr do
    if !fvs.contains vFv then continue
    relFacts := fx :: relFacts
    let tyC := ty.consumeMData
    -- Scan `c ≤ v`, `v < c`, `v ≤ c`, `v / d = k`, `(v / d) % m = k`
    if tyC.isAppOfArity ``LE.le 4 then
      if tyC.getArg! 3 == vE then
        if let some c := getIntLitSimple? (tyC.getArg! 2) then
          if !loCands.contains c then loCands := loCands.push c
      else if tyC.getArg! 2 == vE then
        if let some c := getIntLitSimple? (tyC.getArg! 3) then
          let hi := c + 1
          if !hiCands.contains hi then hiCands := hiCands.push hi
    else if tyC.isAppOfArity ``LT.lt 4 then
      if tyC.getArg! 2 == vE then
        if let some c := getIntLitSimple? (tyC.getArg! 3) then
          if !hiCands.contains c then hiCands := hiCands.push c
      else if tyC.getArg! 3 == vE then
        if let some c := getIntLitSimple? (tyC.getArg! 2) then
          let lo := c + 1
          if !loCands.contains lo then loCands := loCands.push lo
    else if tyC.isAppOfArity ``Not 1 then
      let inner := (tyC.getArg! 0).consumeMData
      if inner.isAppOfArity ``GT.gt 4 && inner.getArg! 2 == vE then
        if let some c := getIntLitSimple? (inner.getArg! 3) then
          let hi := c + 1
          if !hiCands.contains hi then hiCands := hiCands.push hi
      else if inner.isAppOfArity ``LT.lt 4 && inner.getArg! 3 == vE then
        if let some c := getIntLitSimple? (inner.getArg! 2) then
          let hi := c + 1
          if !hiCands.contains hi then hiCands := hiCands.push hi
      else if inner.isAppOfArity ``LT.lt 4 && inner.getArg! 2 == vE then
        if let some c := getIntLitSimple? (inner.getArg! 3) then
          if !loCands.contains c then loCands := loCands.push c
    else if tyC.isAppOfArity ``Eq 3 then
      let lhs := (tyC.getArg! 1).consumeMData
      let rhs := (tyC.getArg! 2).consumeMData
      if let some k := getIntLitSimple? rhs then
        -- `v / d = k` → `[k * d, (k + 1) * d)`
        if lhs.isAppOfArity ``HDiv.hDiv 6 && lhs.getArg! 4 == vE then
          if let some d := getIntLitSimple? (lhs.getArg! 5) then
            if d > 0 then
              let lo := k * d
              let hi := (k + 1) * d
              if !loCands.contains lo then loCands := loCands.push lo
              if !hiCands.contains hi then hiCands := hiCands.push hi
        -- `(v / d) % m = k` → if `0 ≤ k < m`, candidate `lo = k * d`, `hi = (k + 1) * d`
        else if lhs.isAppOfArity ``HMod.hMod 6 then
          let q := (lhs.getArg! 4).consumeMData
          if q.isAppOfArity ``HDiv.hDiv 6 && q.getArg! 4 == vE then
            if let some d := getIntLitSimple? (q.getArg! 5) then
              if d > 0 && k ≥ 0 then
                let lo := k * d
                let hi := (k + 1) * d
                if !loCands.contains lo then loCands := loCands.push lo
                if !hiCands.contains hi then hiCands := hiCands.push hi
  -- Sort `loCands` descending (tightest lower bound first), `hiCands` ascending (tightest upper bound first)
  let loSorted := loCands.qsort (· > ·)
  let hiSorted := hiCands.qsort (· < ·)
  let mut bestLo? : Option (ℤ × Expr × Expr) := none
  for lo in loSorted do
    let loE ← mkIntExpr lo
    let ty ← mkAppM ``LE.le #[loE, vE]
    if let some prf ← tryOmegaSimple relFacts ty then
      bestLo? := some (lo, loE, prf)
      break
  let some (lo, loE, hLo) := bestLo? | return none
  for hi in hiSorted do
    if hi ≤ lo then continue
    let len := (hi - lo).toNat
    if len == 0 || len > maxLen then continue
    let hiE ← mkIntExpr hi
    let ty ← mkAppM ``LT.lt #[vE, hiE]
    if let some prf ← tryOmegaSimple relFacts ty then
      return some (lo, loE, hiE, len, hLo, prf)
  return none

/-- Prove any closed or 1–2 bounded-`ℤ`-variable decidable `Prop` (product `≤ 1024`), including
`BitVec` / `bfe` / `toSigned` / `let`-DAG swizzle identities, via a single compiled `native_decide`
check over `Fin len` in an empty local context, transferred back to the goal via `bounded_int_apply_{1,2}`. -/
elab "recon_bounded_native_decide" : tactic => do
  let savedGs ← getGoals
  let saved ← Meta.saveState
  try
    let g0 ← getMainGoal
    let tgt0 ← g0.withContext do instantiateMVars (← g0.getType)
    -- Reject goals containing non-decidable / real / higher-order / classical constructs
    let unsupported := (tgt0.find? fun x =>
      x.isConstOf ``Real || x.isConstOf ``ExtReal || x.isConstOf ``SymValue ||
      x.isConstOf ``Finset.sum || x.isConstOf ``Finset.sup || x.isConstOf ``Finset.prod ||
      x.isConstOf ``Finset.Ico || x.isConstOf ``Classical.propDecidable ||
      x.isConstOf ``Exists).isSome
    if unsupported then throwError "recon_bounded_native_decide: unsupported construct"
    -- Revert any transitively used local `let` decls into the goal (preserving DAG sharing!)
    let localLetFvs : Array FVarId ← g0.withContext do
      let mut used := collectFVarsSimple tgt0 {}
      let decls := (← getLCtx).decls.toArray.filterMap id
      for decl in decls.reverse do
        if decl.isLet && used.contains decl.fvarId then
          if let some v := decl.value? then
            used := collectFVarsSimple v used
      let mut out : Array FVarId := #[]
      for decl in decls do
        if !decl.isImplementationDetail && decl.isLet && used.contains decl.fvarId then
          out := out.push decl.fvarId
      return out
    let g ← if localLetFvs.isEmpty then pure g0 else do
      -- Clear any unused local decls (e.g. `ite_congr` branch guards like `toSigned .w32 _s4 < p_80`
      -- or unused downstream `let`s) that transitively depend on `localLetFvs`, so `revert` only
      -- reverts `localLetFvs` themselves and never drags unrelated unbounded variables into `tgt`.
      let depToClear : Array FVarId ← g0.withContext do
        let keepSet : Std.HashSet FVarId := localLetFvs.foldl (fun s fv => s.insert fv) {}
        let mut depSet : Std.HashSet FVarId := keepSet
        let mut toClr : Array FVarId := #[]
        for decl in ← getLCtx do
          if decl.isImplementationDetail || keepSet.contains decl.fvarId then continue
          let mut fvs := collectFVarsSimple (← instantiateMVars decl.type) {}
          if let some v := decl.value? then
            fvs := collectFVarsSimple (← instantiateMVars v) fvs
          if fvs.toList.any (depSet.contains ·) then
            depSet := depSet.insert decl.fvarId
            toClr := toClr.push decl.fvarId
        return toClr.reverse
      let gClr ← if depToClear.isEmpty then pure g0 else g0.tryClearMany depToClear
      let (_, gRev) ← gClr.revert localLetFvs (preserveOrder := true)
      pure gRev
    replaceMainGoal [g]
    let prf ← g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      -- Collect all free variables occurring in `tgt`
      let fvsSet := collectFVarsSimple tgt {}
      let mut intVars : Array FVarId := #[]
      for decl in ← getLCtx do
        if !fvsSet.contains decl.fvarId then continue
        let dTy ← instantiateMVars decl.type
        if dTy.isConstOf ``Int then
          intVars := intVars.push decl.fvarId
        else
          -- Any non-Int free variable (e.g. uninterpreted function or Prop hyp in term) prevents closed native_decide
          throwError "recon_bounded_native_decide: non-Int free variable in target"
      if intVars.size > 2 then
        throwError "recon_bounded_native_decide: more than 2 Int free variables"
      if intVars.isEmpty then
        if tgt.hasFVar then throwError "recon_bounded_native_decide: residual FVar"
        let mv ← withLCtx {} {} do mkFreshExprMVar tgt
        setGoals [mv.mvarId!]
        evalTactic (← `(tactic| native_decide))
        if !(← getGoals).isEmpty then throwError "recon_bounded_native_decide: native_decide failed"
        return ← instantiateMVars mv
      -- Collect pure linear Int facts once
      let mut pureFactArr : Array (Expr × Expr × Std.HashSet FVarId) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail || decl.isLet then continue
        let ty ← instantiateMVars decl.type
        if !(← isProp ty) then continue
        if ty.consumeMData.isForall ||
           (ty.find? fun x =>
             x.isConstOf ``Real || x.isConstOf ``ExtReal || x.isConstOf ``BitVec ||
             x.isConstOf ``Finset.sum || x.isConstOf ``Finset.Ico ||
             x.isConstOf ``PtxSem.Semantics.toSigned || x.isConstOf ``ite ||
             x.isConstOf ``Int.tdiv || x.isConstOf ``Int.tmod).isSome then
          continue
        let fvs := collectFVarsSimple ty {}
        if !fvs.isEmpty then
          pureFactArr := pureFactArr.push (decl.toExpr, ty, fvs)
      if intVars.size == 1 then
        let v1 := intVars[0]!
        let some (_, lo1E, hi1E, len1, hLo1, hHi1) ← findTightIntBounds pureFactArr v1 1024
          | throwError "recon_bounded_native_decide: no tight bound for var 1"
        let pLam ← mkLambdaFVars #[Expr.fvar v1] tgt
        if pLam.hasFVar then throwError "recon_bounded_native_decide: residual FVar in predicate"
        let len1E := toExpr len1
        let fin1Ty := mkApp (mkConst ``Fin) len1E
        let allProp ← withLCtx {} {} do
          withLocalDeclD `_k fin1Ty fun kFv => do
            let kNat := mkApp2 (mkConst ``Fin.val) len1E kFv
            let kInt := mkApp (mkConst ``Int.ofNat) kNat
            let arg ← mkAppM ``HAdd.hAdd #[lo1E, kInt]
            let body := (mkApp pLam arg).headBeta
            mkForallFVars #[kFv] body
        let mv ← withLCtx {} {} do mkFreshExprMVar allProp
        setGoals [mv.mvarId!]
        evalTactic (← `(tactic| native_decide))
        if !(← getGoals).isEmpty then throwError "recon_bounded_native_decide: native_decide failed"
        let hAll ← instantiateMVars mv
        let hLen1 ← mkEqRefl len1E
        mkAppOptM ``bounded_int_apply_1 #[
          some lo1E, some hi1E, some len1E, some hLen1, some pLam, some hAll,
          some (Expr.fvar v1), some hLo1, some hHi1]
      else
        let v1 := intVars[0]!
        let v2 := intVars[1]!
        let some (_, lo1E, hi1E, len1, hLo1, hHi1) ← findTightIntBounds pureFactArr v1 1024
          | throwError "recon_bounded_native_decide: no tight bound for var 1"
        let some (_, lo2E, hi2E, len2, hLo2, hHi2) ← findTightIntBounds pureFactArr v2 (1024 / len1)
          | throwError "recon_bounded_native_decide: no tight bound for var 2"
        if len1 * len2 > 1024 then throwError "recon_bounded_native_decide: domain product > 1024"
        let pLam ← mkLambdaFVars #[Expr.fvar v1, Expr.fvar v2] tgt
        if pLam.hasFVar then throwError "recon_bounded_native_decide: residual FVar in predicate"
        let len1E := toExpr len1
        let len2E := toExpr len2
        let fin1Ty := mkApp (mkConst ``Fin) len1E
        let fin2Ty := mkApp (mkConst ``Fin) len2E
        let allProp ← withLCtx {} {} do
          withLocalDeclD `_k1 fin1Ty fun k1Fv => do
          withLocalDeclD `_k2 fin2Ty fun k2Fv => do
            let arg1 ← mkAppM ``HAdd.hAdd #[lo1E, mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``Fin.val) len1E k1Fv)]
            let arg2 ← mkAppM ``HAdd.hAdd #[lo2E, mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``Fin.val) len2E k2Fv)]
            let body := (mkApp2 pLam arg1 arg2).headBeta
            mkForallFVars #[k1Fv, k2Fv] body
        let mv ← withLCtx {} {} do mkFreshExprMVar allProp
        setGoals [mv.mvarId!]
        evalTactic (← `(tactic| native_decide))
        if !(← getGoals).isEmpty then throwError "recon_bounded_native_decide: native_decide failed"
        let hAll ← instantiateMVars mv
        let hLen1 ← mkEqRefl len1E
        let hLen2 ← mkEqRefl len2E
        mkAppOptM ``bounded_int_apply_2 #[
          some lo1E, some hi1E, some len1E, some hLen1,
          some lo2E, some hi2E, some len2E, some hLen2,
          some pLam, some hAll, some (Expr.fvar v1), some (Expr.fvar v2),
          some hLo1, some hHi1, some hLo2, some hHi2]
    g.assign prf
    setGoals savedGs.tail!
  catch e =>
    saved.restore
    setGoals savedGs
    throw e

/-- Collect maximal `ℤ` subexpressions containing `BitVec.ofNat` (including enclosing `toSigned`)
whose only free variable is a single `FVarId` from `allowed`. -/
private partial def collectUnivarBvIntTerms (e : Expr) (v : FVarId) (acc : Array Expr) : MetaM (Array Expr) := do
  let eC := (← instantiateMVars e).consumeMData
  if eC.hasLooseBVars then return acc
  let hasBv := (eC.find? fun t => t.isConstOf ``BitVec.ofNat).isSome
  if !hasBv then return acc
  let fvs := collectFVarsSimple eC {}
  if fvs.size == 1 && fvs.contains v then
    if let some ty ← (try some <$> inferType eC catch _ => pure none) then
      if ty.isConstOf ``Int then
        return if acc.contains eC then acc else acc.push eC
  match eC with
  | .app f a =>
    let acc ← collectUnivarBvIntTerms f v acc
    collectUnivarBvIntTerms a v acc
  | .mdata _ b | .proj _ _ b => collectUnivarBvIntTerms b v acc
  | _ => return acc

/-- For any univariate `BitVec`-containing `ℤ` subterm `e(v)` in the target where `v` has a tight
finite bound `lo ≤ v < hi` (`hi - lo ≤ 1024`), compare `e(v)` via `native_decide` against any
univariate `v`-only LHS `g(v)` of a local `<`/`≤` hypothesis (recording `e ≤ g` or `g ≤ e` in context)
so downstream `omega` / `smt` can discharge `e(v) < param` by transitivity without unfolding `BitVec`. -/
elab "recon_bv_bound_tid" : tactic => do
  let g0 ← getMainGoal
  let tgt0 ← g0.withContext do instantiateMVars (← g0.getType)
  if (tgt0.find? fun t => t.isConstOf ``BitVec.ofNat).isNone then return
  let (pureFactArr, candVars) ← g0.withContext do
    let mut pureFacts : Array (Expr × Expr × Std.HashSet FVarId) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty ← instantiateMVars decl.type
      if !(← isProp ty) then continue
      if ty.consumeMData.isForall ||
         (ty.find? fun x =>
           x.isConstOf ``Real || x.isConstOf ``ExtReal || x.isConstOf ``BitVec ||
           x.isConstOf ``Finset.sum || x.isConstOf ``Finset.Ico ||
           x.isConstOf ``PtxSem.Semantics.toSigned || x.isConstOf ``ite ||
           x.isConstOf ``Int.tdiv || x.isConstOf ``Int.tmod).isSome then
        continue
      let fvs := collectFVarsSimple ty {}
      if !fvs.isEmpty then
        pureFacts := pureFacts.push (decl.toExpr, ty, fvs)
    let tgtFvs := collectFVarsSimple tgt0 {}
    let mut cands : Array (FVarId × Expr × Expr × Nat × Expr × Expr) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet || !tgtFvs.contains decl.fvarId then continue
      let dTy ← instantiateMVars decl.type
      if !dTy.isConstOf ``Int then continue
      if let some (_, loE, hiE, len, hLo, hHi) ← findTightIntBounds pureFacts decl.fvarId 1024 then
        cands := cands.push (decl.fvarId, loE, hiE, len, hLo, hHi)
    return (pureFacts, cands)
  let _ := pureFactArr
  let mut gCur := g0
  let mut added := 0
  for (v, loE, hiE, len, hLo, hHi) in candVars do
    let (bvTerms, hypSides) ← gCur.withContext do
      let tgt ← instantiateMVars (← gCur.getType)
      let bvs ← collectUnivarBvIntTerms tgt v #[]
      if bvs.isEmpty then return (#[], #[])
      -- Collect `(lhsH, rhsH, isStrict, hypExpr)` from `lhsH < rhsH` / `lhsH ≤ rhsH` where `lhsH` depends only on `v`
      let mut hs : Array (Expr × Expr × Bool × Expr) := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail || decl.isLet then continue
        let ty := (← instantiateMVars decl.type).consumeMData
        let rel? : Option (Expr × Expr × Bool) :=
          if ty.isAppOfArity ``LT.lt 4 && (ty.getArg! 0).isConstOf ``Int then
            some (ty.getArg! 2, ty.getArg! 3, true)
          else if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 0).isConstOf ``Int then
            some (ty.getArg! 2, ty.getArg! 3, false)
          else none
        if let some (sL, sR, isLt) := rel? then
          let sC := sL.consumeMData
          if !sC.hasLooseBVars &&
             (sC.find? fun t => t.isConstOf ``Real || t.isConstOf ``Finset.sum || t.isConstOf ``Classical.propDecidable).isNone then
            let sfvs := collectFVarsSimple sC {}
            if sfvs.size == 1 && sfvs.contains v then
              hs := hs.push (sC, sR.consumeMData, isLt, decl.toExpr)
      return (bvs, hs)
    for bvE in bvTerms do
      for (hSide, _hRhs, isLt, hExpr) in hypSides do
        if bvE == hSide then continue
        let savedGs ← getGoals
        let saved ← Meta.saveState
        let prf? ← try
          let prf ← gCur.withContext do
            let claim ← mkAppM ``LE.le #[bvE, hSide]
            let pLam ← mkLambdaFVars #[Expr.fvar v] claim
            if pLam.hasFVar then throwError "residual fvar"
            let lenE := toExpr len
            let finTy := mkApp (mkConst ``Fin) lenE
            let allProp ← withLCtx {} {} do
              withLocalDeclD `_k finTy fun kFv => do
                let arg ← mkAppM ``HAdd.hAdd #[loE, mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``Fin.val) lenE kFv)]
                mkForallFVars #[kFv] (mkApp pLam arg).headBeta
            let mv ← withLCtx {} {} do mkFreshExprMVar allProp
            setGoals [mv.mvarId!]
            evalTactic (← `(tactic| native_decide))
            if !(← getGoals).isEmpty then throwError "native_decide failed"
            let hAll ← instantiateMVars mv
            let hLen ← mkEqRefl lenE
            let hLe ← mkAppOptM ``bounded_int_apply_1 #[
              some loE, some hiE, some lenE, some hLen, some pLam, some hAll,
              some (Expr.fvar v), some hLo, some hHi]
            -- Chain directly with `hExpr : hSide < hRhs` (or `≤`) to obtain `bvE < hRhs` (or `≤`)
            if isLt then mkAppM ``lt_of_le_of_lt #[hLe, hExpr]
            else mkAppM ``le_trans #[hLe, hExpr]
          setGoals savedGs
          pure (some prf)
        catch _ =>
          saved.restore
          setGoals savedGs
          pure none
        if let some prf := prf? then
          let (fv, gNext) ← gCur.withContext do gCur.note (Name.mkSimple s!"_h_bv_bnd_{added}") prf
          gCur := gNext
          replaceMainGoal [gCur]
          let bndId := mkIdent (← gCur.withContext do fv.getUserName)
          try
            evalTactic (← `(tactic| set_option maxRecDepth 200000 in
              try simp (config := { zeta := false, zetaDelta := false }) only [eq_true $bndId:ident, not_true_eq_false, or_false, false_or, and_true, true_and]))
            if (← getGoals).isEmpty then return
            gCur ← getMainGoal
          catch _ => pure ()
          added := added + 1

/-! ## 2. Kernel-Reconstructed `lean-smt` Tactics (`recon_smt_int`, `recon_smt_real`) -/

/-- Whether an expression contains constructs outside `lean-smt`'s clean first-order integer fragment. -/
private def hasUnsupportedIntSmt (e : Expr) : Bool :=
  (e.find? fun x =>
    x.isConstOf ``Real || x.isConstOf ``ExtReal || x.isConstOf ``SymValue ||
    x.isConstOf ``Finset.sum || x.isConstOf ``Finset.sup || x.isConstOf ``Finset.Ico ||
    x.isConstOf ``BitVec || x.isConstOf ``BitVec.ofNat || x.isConstOf ``BitVec.toNat ||
    x.isConstOf ``PtxSem.Semantics.bfe ||
    x.isConstOf ``PtxSem.Semantics.toSigned ||
    x.isConstOf ``Int.tdiv || x.isConstOf ``Int.tmod).isSome

/-- Whether an expression contains constructs outside `lean-smt`'s clean first-order real/int fragment. -/
private def hasUnsupportedRealSmt (e : Expr) : Bool :=
  (e.find? fun x =>
    x.isConstOf ``ExtReal || x.isConstOf ``SymValue ||
    x.isConstOf ``Finset.sum || x.isConstOf ``Finset.sup || x.isConstOf ``Finset.Ico ||
    x.isConstOf ``BitVec || x.isConstOf ``BitVec.ofNat || x.isConstOf ``BitVec.toNat ||
    x.isConstOf ``PtxSem.Semantics.bfe ||
    x.isConstOf ``Real.exp || x.isConstOf ``Real.sqrt || x.isConstOf ``Real.log ||
    x.isConstOf ``Real.tanh || x.isConstOf ``PtxSem.Semantics.toSigned ||
    x.isConstOf ``Int.tdiv || x.isConstOf ``Int.tmod).isSome

/-- Check `pred` on `e` AND transitively across any local `let` values in `lctx` referenced by `e`,
so `smt` never wastes timeout seconds unfolding DAG-shared `BitVec`/`toSigned`/`tdiv` local `let`s. -/
private def hasUnsupportedThroughLets (pred : Expr → Bool) (lctx : LocalContext) (e : Expr) : Bool :=
  if pred e then true
  else Id.run do
    let mut badLets : Std.HashSet FVarId := {}
    for d in lctx do
      if d.isImplementationDetail || !d.isLet then continue
      if let some v := d.value? then
        if pred v || (v.find? fun t => match t with | .fvar fv => badLets.contains fv | _ => false).isSome then
          badLets := badLets.insert d.fvarId
    return (e.find? fun t => match t with | .fvar fv => badLets.contains fv | _ => false).isSome

/-- Kernel-reconstructed `lean-smt` (`smt`, no `+trust`) over first-order `ℤ`/`ℕ`/`Bool`/`Prop`
hypotheses. Filters out `Real`/`ExtReal`/`Finset`/`BitVec`/quantified hypotheses (including
transitively through local `let`s) so `cvc5` receives a crisp first-order problem, then closes
any remaining Euclidean div/mod side-goals by `omega`/`ring1`. -/
elab "recon_smt_int" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let lctx0 ← getLCtx
  if hasUnsupportedThroughLets hasUnsupportedIntSmt lctx0 tgt then
    throwError "recon_smt_int: target outside first-order integer fragment"
  let mut g ← getMainGoal
  let mut hintIdents : Array Ident := #[]
  let lctx ← g.withContext getLCtx
  for d in lctx do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← g.withContext do instantiateMVars d.type
    if !(← g.withContext do isProp ty) then continue
    if ty.consumeMData.isForall || hasUnsupportedThroughLets hasUnsupportedIntSmt lctx ty then continue
    let nm := Name.mkSimple s!"_rsmt_{hintIdents.size}"
    g ← g.rename d.fvarId nm
    hintIdents := hintIdents.push (mkIdent nm)
  replaceMainGoal [g]
  let elems ← hintIdents.mapM fun h => `(Smt.Tactic.smtHintElem| $h:ident)
  let hs : Syntax.TSepArray `Smt.Tactic.smtHintElem "," := .ofElems elems
  evalTactic (← `(tactic| (
    smt (timeout := some 3) [$hs,*]
    all_goals (first | done | omega | ring1))))

/-- Collect maximal higher-order `ℝ` subterms (`Finset.sum`, `Finset.sup`, `Real.exp`, `Real.sqrt`,
`Real.log`, `Real.tanh`) in `e` that contain no loose bound variables, so they can be abstracted
into fresh `ℝ` variables before invoking `smt` (first-order skeleton abstraction). -/
private partial def collectHigherOrderRealAtoms (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let eC := (← instantiateMVars e).consumeMData
  if eC.hasLooseBVars then return acc
  let isHOHead :=
    eC.isAppOfArity ``Finset.sum 5 || eC.isAppOfArity ``Finset.sup 6 ||
    eC.isAppOfArity ``Real.exp 1 || eC.isAppOfArity ``Real.sqrt 1 ||
    eC.isAppOfArity ``Real.log 1 || eC.isAppOfArity ``Real.tanh 1
  if isHOHead then
    if let some ty ← (try some <$> inferType eC catch _ => pure none) then
      if ty.isConstOf ``Real then
        return if acc.contains eC then acc else acc.push eC
  match eC with
  | .app f a =>
    let acc ← collectHigherOrderRealAtoms f acc
    collectHigherOrderRealAtoms a acc
  | .mdata _ b | .proj _ _ b => collectHigherOrderRealAtoms b acc
  | _ => return acc

/-- Kernel-reconstructed `lean-smt` (`smt`, no `+trust`) over `ℝ` after abstracting higher-order
real atoms (`Finset.sum`, `Real.exp`, `Real.sqrt`, etc.) into fresh `ℝ` variables and unfolding
`min_def`/`max_def`. -/
elab "recon_smt_real" : tactic => withMainContext do
  evalTactic (← `(tactic| try simp (config := { zeta := false, zetaDelta := false }) only [min_def, max_def, Int.cast_zero, Int.cast_one]))
  let atoms ← (← getMainGoal).withContext do
    collectHigherOrderRealAtoms (← getMainTarget) #[]
  let mut idx := 0
  for a in atoms do
    let g ← getMainGoal
    let nm := Name.mkSimple s!"_ho_r_{idx}"
    try
      let (_, g') ← g.generalize #[{ expr := a, xName? := some nm }]
      replaceMainGoal [g']
      idx := idx + 1
    catch _ => pure ()
  let tgt ← instantiateMVars (← getMainTarget)
  let lctx0 ← getLCtx
  if hasUnsupportedThroughLets hasUnsupportedRealSmt lctx0 tgt then
    throwError "recon_smt_real: target still contains unsupported constructs after abstraction"
  let mut g ← getMainGoal
  let mut hintIdents : Array Ident := #[]
  let lctx ← g.withContext getLCtx
  for d in lctx do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← g.withContext do instantiateMVars d.type
    if !(← g.withContext do isProp ty) then continue
    if ty.consumeMData.isForall || hasUnsupportedThroughLets hasUnsupportedRealSmt lctx ty then continue
    let nm := Name.mkSimple s!"_rsmtr_{hintIdents.size}"
    g ← g.rename d.fvarId nm
    hintIdents := hintIdents.push (mkIdent nm)
  replaceMainGoal [g]
  let elems ← hintIdents.mapM fun h => `(Smt.Tactic.smtHintElem| $h:ident)
  let hs : Syntax.TSepArray `Smt.Tactic.smtHintElem "," := .ofElems elems
  evalTactic (← `(tactic| (
    smt (timeout := some 3) [$hs,*]
    all_goals (first | done | omega | linarith | ring1))))

/-- Universal signed 32-bit upper bound for `toSigned .w32 (x % 2^32)`. -/
theorem toSigned_w32_emod_lt_bound (x : ℤ) : toSigned .w32 (x % 4294967296) < 2147483648 := by
  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega

theorem toSigned_w32_emod_lt_of_eq {x v : ℤ} (h : toSigned .w32 (x % 4294967296) = v) :
    v < 2147483648 := by
  rw [← h]; exact toSigned_w32_emod_lt_bound x

theorem toSigned_w32_emod_lt_of_eq_symm {x v : ℤ} (h : v = toSigned .w32 (x % 4294967296)) :
    v < 2147483648 := by
  rw [h]; exact toSigned_w32_emod_lt_bound x

/-- Note pure linear `v < 2^31` for any `toSigned .w32 (x % 2^32) = v` hypothesis and
convert nonnegative `Int.tdiv` hypotheses to Euclidean `/` so COI preserves them and `omega`
derives tight upper bounds on grid indices (e.g. `ctaidX < (e_sz_n + 127) / 128`). -/
elab "recon_bv_or_prep" : tactic => do
  let mut gCur ← getMainGoal
  let cands ← gCur.withContext do
    let isTs32Mod (e : Expr) : Bool :=
      let eC := e.consumeMData
      eC.isAppOfArity ``PtxSem.Semantics.toSigned 2 &&
      (eC.getArg! 0).consumeMData.isConstOf ``PtxSem.Semantics.Width.w32 &&
      (eC.getArg! 1).consumeMData.isAppOfArity ``HMod.hMod 6
    let mut out : Array (Expr × Bool) := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty := (← instantiateMVars decl.type).consumeMData
      if let some (_, l, r) := ty.eq? then
        if r.consumeMData.isFVar && isTs32Mod l then
          out := out.push (decl.toExpr, false)
        else if l.consumeMData.isFVar && isTs32Mod r then
          out := out.push (decl.toExpr, true)
    return out
  let mut idx := 0
  for (hExpr, isSymm) in cands do
    let prf? ← gCur.withContext do
      let fn := if isSymm then ``toSigned_w32_emod_lt_of_eq_symm else ``toSigned_w32_emod_lt_of_eq
      try some <$> mkAppM fn #[hExpr] catch _ => pure none
    if let some prf := prf? then
      let (_, gN) ← gCur.withContext do gCur.note (Name.mkSimple s!"_h_ts32_lt_{idx}") prf
      gCur := gN; idx := idx + 1
  replaceMainGoal [gCur]
  evalTactic (← `(tactic|
    try simp (config := { zeta := false, zetaDelta := false }) (disch := omega) only [Int.tdiv_eq_ediv_of_nonneg] at *))
  -- Also normalize any non-quantified `BitVec` OR guard/inView hypotheses (together with
  -- `toSigned .w32 (x % 2^32) = v` hypotheses so `toSigned .w32 x` matches across both)
  -- into pure linear arithmetic BEFORE `recon_clear_heavy_hyps_coi` runs.
  let mut gSimp ← getMainGoal
  let (hasBvOrHyp, simpFvs) : (Bool × Array FVarId) ← gSimp.withContext do
    let isTs32Mod (e : Expr) : Bool :=
      let eC := e.consumeMData
      eC.isAppOfArity ``PtxSem.Semantics.toSigned 2 &&
      (eC.getArg! 0).consumeMData.isConstOf ``PtxSem.Semantics.Width.w32 &&
      (eC.getArg! 1).consumeMData.isAppOfArity ``HMod.hMod 6
    let mut foundBvOr := false
    let mut fvs : Array FVarId := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then continue
      let ty := (← instantiateMVars decl.type).consumeMData
      if ty.isForall then continue
      if (ty.find? (·.isConstOf ``BitVec.ofNat)).isSome && (ty.find? (·.isConstOf ``HOr.hOr)).isSome then
        foundBvOr := true
        fvs := fvs.push decl.fvarId
      else if let some (_, l, r) := ty.eq? then
        if (r.consumeMData.isFVar && isTs32Mod l) || (l.consumeMData.isFVar && isTs32Mod r) then
          fvs := fvs.push decl.fvarId
    return (foundBvOr, fvs)
  if hasBvOrHyp && !simpFvs.isEmpty then
    let mut ids : Array Ident := #[]
    for fv in simpFvs do
      let nm := Name.mkSimple s!"_hbvor_{ids.size}"
      gSimp ← gSimp.rename fv nm
      ids := ids.push (mkIdent nm)
    replaceMainGoal [gSimp]
    evalTactic (← `(tactic|
      try simp (config := { zeta := false, zetaDelta := false }) (disch := omega) only [
        Int.emod_eq_of_lt, Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg,
        bv32_or_zero_const_int, bv_or_zero_right_int,
        bv32_or_const_8_int, bv32_or_const_8_nat_int,
        bv32_or_mul_128_int, bv32_or_right_mul_128_int,
        bv32_or_add_mul_128_mid_int, bv32_or_mul_128_add_mid_int,
        bv64_or_mul_16_int, bv64_or_mul_8_int, bv64_or_mul_32_int,
        int_add_tdiv_tmod_emod_mul, int_toSigned_w64_emod_mul,
        toSigned_w32_of_bounds, toSigned_w64_of_bounds] at $[$ids:ident]*))
    -- Substitute simplified `toSigned .w32 x = v` equalities into the simplified guard hypotheses
    -- so `recon_clear_heavy_hyps_coi` preserves pure linear bounds like `tid / 16 + ctaidX * 128 + 16 < e_sz_n`.
    let gSub ← getMainGoal
    let (eqIds, guardIds) : (Array Ident × Array Ident) ← gSub.withContext do
      let mut eqs : Array Ident := #[]
      let mut grds : Array Ident := #[]
      for id in ids do
        if let some decl := (← getLCtx).findFromUserName? id.getId then
          let ty := (← instantiateMVars decl.type).consumeMData
          if let some (_, l, r) := ty.eq? then
            if (l.consumeMData.isAppOfArity ``PtxSem.Semantics.toSigned 2 && r.consumeMData.isFVar) then
              eqs := eqs.push id
            else
              grds := grds.push id
          else
            grds := grds.push id
      return (eqs, grds)
    if !eqIds.isEmpty && !guardIds.isEmpty then
      evalTactic (← `(tactic|
        try simp (config := { zeta := false, zetaDelta := false }) only [$[$eqIds:ident],*] at $[$guardIds:ident]*))

/-- Disjoint-bit `BitVec` OR-to-addition and `tdiv`/`tmod` modulo normalization tactic. -/
macro "recon_bv_or_simp" : tactic =>
  `(tactic| (
    try recon_bv_or_prep
    try simp (disch := omega) only [
      Int.emod_eq_of_lt, Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg,
      bv32_or_zero_const_int, bv_or_zero_right_int,
      bv32_or_const_8_int, bv32_or_const_8_nat_int,
      bv32_or_mul_128_int, bv32_or_right_mul_128_int,
      bv32_or_add_mul_128_mid_int, bv32_or_mul_128_add_mid_int,
      bv64_or_mul_16_int, bv64_or_mul_8_int, bv64_or_mul_32_int,
      int_add_tdiv_tmod_emod_mul, int_toSigned_w64_emod_mul,
      toSigned_w32_of_bounds, toSigned_w64_of_bounds]))

/-- Unified external-automation late fallback (`grind` → `recon_smt_int` → `recon_smt_real`). -/
macro "recon_auto_smt" : tactic =>
  `(tactic| first
    | grind
    | recon_smt_int
    | recon_smt_real)

end PtxSem.Symbolic.Reconstruct
