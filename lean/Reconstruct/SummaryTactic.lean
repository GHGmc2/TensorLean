import Reconstruct.Summary
import Reconstruct.Bridge
import Spec.TensorOps.Indexing

/-!
# Zero-Check, Zero-SMT Proof Tactics for `Reconstruct.Summary` (`Reconstruct.SummaryTactic`)

Kernel-checked, completely `Check/`-free and SMT-free tactics for discharging structural and
value-level `KernelSummary` obligations (`HasViewForms`, `WritesLandAt`, `ReadsLandAt`,
`OutputPlaces`, `ElementsWritten`, `OneWriter`, `FinalValuesAt`):

- `summary_vc [$defs,*]`: closes `HasViewForms`, `OutputPlaces`, and `OneWriter` subgoals via
  `LoweredSimp` + `omega` / `ring_nf` / `grind` (zero SMT).
- `summary_structural_vc [$defs,*]`: closes `WritesLandAt`, `ReadsLandAt`, and `ElementsWritten`
  via `LoweredSimp` + `omega` / `ring_nf` / `grind` (zero SMT).
- `summary_final_values [$defs,*]`: closes `FinalValuesAt` at `𝕜 = ℝ` using `Reconstruct.Bridge`'s
  `PtxSem.Semantics.exec`-derived `Fn*.evalVal_*` lemmas and Lean's kernel-checked algebra
  (zero `field_smt`, zero `cvc5`, zero `sorryAx`).

Lives strictly inside `ProofCore` with zero dependency on `Check.*` or `Smt`. -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.Bridge Spec Spec.Lowering Frontend

/-! ## 1. Pure Integer, Modular, Bit-Mask, and `evalVal` Lemmas -/

theorem forall_le_zero_iff {P : ℕ → Prop} : (∀ k ≤ 0, P k) ↔ P 0 :=
  ⟨fun h => h 0 (by decide), fun h k hk => by
    obtain rfl : k = 0 := by omega
    exact h⟩

theorem forall_le_one_iff {P : ℕ → Prop} : (∀ k ≤ 1, P k) ↔ P 0 ∧ P 1 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, fun ⟨h0, h1⟩ k hk => by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> assumption⟩

theorem forall_le_three_iff {P : ℕ → Prop} : (∀ k ≤ 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩,
   fun ⟨h0, h1, h2, h3⟩ k hk => by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> assumption⟩

theorem forall_le_seven_iff {P : ℕ → Prop} :
    (∀ k ≤ 7, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ k hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩

theorem forall_lt_eight_iff {P : ℕ → Prop} :
    (∀ k < 8, P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 :=
  ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
      h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ k hk => by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩

theorem dim3_eq_iff (a b : Dim3) : a = b ↔ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z := by
  cases a; cases b; simp

theorem var_beq_eq_decide (a b : Var) : (a == b) = decide (a = b) := by
  cases h : decide (a = b) <;> simp_all

theorem ite_of_cond {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem toSigned_emod (w : Width) (z : ℤ) :
    toSigned w z % 2 ^ w.bits = z % 2 ^ w.bits := by
  unfold toSigned; split
  · rw [Int.sub_emod_right]
  · rfl

theorem toSigned_add_toSigned_emod (w : Width) (a b : ℤ) :
    (toSigned w a + toSigned w b) % 2 ^ w.bits = (a + b) % 2 ^ w.bits := by
  rw [Int.add_emod, toSigned_emod, toSigned_emod, ← Int.add_emod]

theorem toSigned_sub_toSigned_emod (w : Width) (a b : ℤ) :
    (toSigned w a - toSigned w b) % 2 ^ w.bits = (a - b) % 2 ^ w.bits := by
  rw [Int.sub_emod, toSigned_emod, toSigned_emod, ← Int.sub_emod]

theorem toSigned_mul_toSigned_emod (w : Width) (a b : ℤ) :
    (toSigned w a * toSigned w b) % 2 ^ w.bits = (a * b) % 2 ^ w.bits := by
  rw [Int.mul_emod, toSigned_emod, toSigned_emod, ← Int.mul_emod]

theorem emod_mul_emod (a b m : ℤ) : a % m * b % m = a * b % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem mul_emod_emod (a b m : ℤ) : a * (b % m) % m = a * b % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem fn2_eval_add (t : ITy) (x y : ℤ) :
    Fn2.eval (.ibin .add t) x y = some ((x + y) % 2 ^ t.width.bits) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq]
  split
  · exact toSigned_add_toSigned_emod _ x y
  · rfl

theorem fn2_eval_sub (t : ITy) (x y : ℤ) :
    Fn2.eval (.ibin .sub t) x y = some ((x - y) % 2 ^ t.width.bits) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq]
  split
  · exact toSigned_sub_toSigned_emod _ x y
  · rfl

theorem fn2_eval_mulLo (t : ITy) (x y : ℤ) :
    Fn2.eval (.ibin .mulLo t) x y = some ((x * y) % 2 ^ t.width.bits) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.map_some, Option.some.injEq]
  split
  · exact toSigned_mul_toSigned_emod _ x y
  · rfl

theorem signedBits_eq_toSigned (w : Width) (z : ℤ) : signedBits w z = toSigned w z := by
  unfold signedBits toSigned; split_ifs <;> omega

theorem toSigned_w8_of_lt {z : ℤ} (h : z < 128) : toSigned .w8 z = z := by
  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega

theorem toSigned_w16_of_lt {z : ℤ} (h : z < 32768) : toSigned .w16 z = z := by
  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega

theorem toSigned_w32_of_lt {z : ℤ} (h : z < 2147483648) : toSigned .w32 z = z := by
  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega

theorem toSigned_w64_of_lt {z : ℤ} (h : z < 9223372036854775808) : toSigned .w64 z = z := by
  unfold toSigned; simp only [Width.bits]; split_ifs <;> omega

theorem signedBits_w32_eq_natCast {z : ℤ} {n : ℕ} (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    signedBits .w32 z = (n : ℤ) ↔ z = n ∧ (n : ℤ) < 2147483648 := by
  unfold signedBits; simp only [Width.bits]; split_ifs <;> omega

theorem natCast_eq_signedBits_w32 {z : ℤ} {n : ℕ} (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    (n : ℤ) = signedBits .w32 z ↔ z = n ∧ (n : ℤ) < 2147483648 := by
  unfold signedBits; simp only [Width.bits]; split_ifs <;> omega

theorem signedBits_w64_eq_natCast {z : ℤ} {n : ℕ} (h0 : 0 ≤ z) (h1 : z < 18446744073709551616) :
    signedBits .w64 z = (n : ℤ) ↔ z = n ∧ (n : ℤ) < 9223372036854775808 := by
  unfold signedBits; simp only [Width.bits]; split_ifs <;> omega

theorem signedBits_w32_pos {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    0 < signedBits .w32 z ↔ 0 < z ∧ z < 2147483648 := by
  unfold signedBits; simp only [Width.bits]; split_ifs <;> omega

theorem dvd_signedBits_w32 {k z : ℤ} (hk : k ∣ 4294967296) : k ∣ signedBits .w32 z ↔ k ∣ z := by
  unfold signedBits; split
  · rfl
  · rw [show (2 : ℤ) ^ Width.w32.bits = 4294967296 by norm_num [Width.bits]]
    exact ⟨fun h' => by simpa using dvd_add h' hk, fun h' => dvd_sub h' hk⟩

theorem dvd_signedBits_w64 {k z : ℤ} (hk : k ∣ 18446744073709551616) : k ∣ signedBits .w64 z ↔ k ∣ z := by
  unfold signedBits; split
  · rfl
  · rw [show (2 : ℤ) ^ Width.w64.bits = 18446744073709551616 by norm_num [Width.bits]]
    exact ⟨fun h' => by simpa using dvd_add h' hk, fun h' => dvd_sub h' hk⟩

theorem signedBits_w32_of_lt {z : ℤ} (h : z < 2147483648) : signedBits .w32 z = z := by
  unfold signedBits; simp only [Width.bits]; split_ifs <;> omega

theorem signedBits_w64_of_lt {z : ℤ} (h : z < 9223372036854775808) : signedBits .w64 z = z := by
  unfold signedBits; simp only [Width.bits]; split_ifs <;> omega

theorem dvd_toSigned_of_dvd {w : Width} {k x : ℤ}
    (hk : k ∣ (2 ^ w.bits : ℤ)) (hx : k ∣ x) : k ∣ toSigned w x := by
  unfold toSigned; split_ifs
  · exact dvd_sub hx hk
  · exact hx

theorem toSigned_eq_self {w : Width} {z : ℤ} (_h0 : 0 ≤ z) (h1 : z < 2 ^ (w.bits - 1)) :
    toSigned w z = z := by
  unfold toSigned
  have hlt : ¬ (2 ^ (w.bits - 1) ≤ z) := not_le.mpr h1
  simp [hlt]

theorem or_eq_add_of_dvd {a b : ℕ} (k : ℕ) (ha : 2 ^ k ∣ a) (hb : b < 2 ^ k) : a ||| b = a + b := by
  obtain ⟨q, rfl⟩ := ha
  exact (Nat.two_pow_add_eq_or_of_lt hb q).symm

theorem nat_and_two_pow_sub_two_pow (x n k : ℕ) (h : k ≤ n) :
    x &&& (2 ^ n - 2 ^ k) = x / 2 ^ k % 2 ^ (n - k) * 2 ^ k := by
  have hm : 2 ^ n - 2 ^ k = (2 ^ (n - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel h]
  rw [hm, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases hi : k ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    rw [show k + (i - k) = i by omega]
    cases x.testBit i <;> simp
  · simp [hi]

theorem nat_and_mask_eq (x m n k : ℕ) (hm : 2 ^ n - 2 ^ k = m) (h : k ≤ n) :
    x &&& m = x / 2 ^ k % 2 ^ (n - k) * 2 ^ k := by
  subst hm; exact nat_and_two_pow_sub_two_pow x n k h

open Lean Meta Simp in
simproc_decl reduceAndMaskS ((_ : ℕ) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ x c := e | return .continue
  let some m ← Nat.fromExpr? c | return .continue
  if m = 0 then return .continue
  let low := m - (m &&& (m - 1))
  let (k, n) := (low.log2, (m + low).log2)
  unless m + low = 2 ^ n do return .continue
  let pow (j : ℕ) := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit j]
  let hm ← mkDecideProof (← mkEq (← mkAppM ``HSub.hSub #[← pow n, ← pow k]) c)
  let h ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit k, mkNatLit n])
  let proof := mkAppN (mkConst ``nat_and_mask_eq) #[x, c, mkNatLit n, mkNatLit k, hm, h]
  return .visit { expr := (← inferType proof).appArg!, proof? := some proof }

section EvalLemmas
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem fn2_evalVal_ibin (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (op : IBin) (t : ITy) (x y : ℤ) :
    Fn2.evalVal env M (.ibin op t) (.int x) (.int y) = (Fn2.eval (.ibin op t) x y).map .int := rfl
theorem fn2_evalVal_shl (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : ITy) (x y : ℤ) :
    Fn2.evalVal env M (.shl t) (.int x) (.int y) = (Fn2.eval (.shl t) x y).map .int := rfl
theorem fn2_evalVal_shr (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : ITy) (x y : ℤ) :
    Fn2.evalVal env M (.shr t) (.int x) (.int y) = (Fn2.eval (.shr t) x y).map .int := rfl
theorem fn2_evalVal_mulWide (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : ITy) (x y : ℤ) :
    Fn2.evalVal env M (.mulWide t) (.int x) (.int y) = (Fn2.eval (.mulWide t) x y).map .int := rfl
theorem fn2_evalVal_setp (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (c : Cmp) (t : ITy) (x y : ℤ) :
    Fn2.evalVal env M (.setp c t) (.int x) (.int y) = (Fn2.eval (.setp c t) x y).map .int := rfl
theorem fn2_evalVal_pbin (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (op : PBin) (x y : ℤ) :
    Fn2.evalVal env M (.pbin op) (.int x) (.int y) = (Fn2.eval (.pbin op) x y).map .int := rfl
theorem fn2_evalVal_pack (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (p : PackTy) (x y : ℤ) :
    Fn2.evalVal env M (.pack p) (.int x) (.int y) = (Fn2.eval (.pack p) x y).map .int := rfl
theorem fn2_evalVal_addx2 (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (sub : Bool) (x y : ℤ) :
    Fn2.evalVal env M (.addx2 sub) (.int x) (.int y) = (Fn2.eval (.addx2 sub) x y).map .int := rfl
theorem fn2_evalVal_zbin (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (op : ZBin) (t : ZTy) (a b : ℤ) :
    Fn2.evalVal env M (.zbin op t) (.int a) (.int b) = (op.evalInt t a b).map .int := rfl
theorem fn2_evalVal_zcmp (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (c : Cmp) (a b : ℤ) :
    Fn2.evalVal env M (.zcmp c) (.int a) (.int b) = some (.int (if c.eval a b then 1 else 0)) := rfl

theorem fn1_evalVal_iun (M : Mem 𝕜) (op : IUn) (t : ITy) (x : ℤ) :
    Fn1.evalVal M (.iun op t) (.int x) = (Fn1.eval (.iun op t) x).map .int := rfl
theorem fn1_evalVal_popc (M : Mem 𝕜) (t : ITy) (x : ℤ) :
    Fn1.evalVal M (.popc t) (.int x) = (Fn1.eval (.popc t) x).map .int := rfl
theorem fn1_evalVal_cvt (M : Mem 𝕜) (ss : Bool) (st : Width) (sd : Bool) (dt dw : Width) (x : ℤ) :
    Fn1.evalVal M (.cvt ss st sd dt dw) (.int x) = (Fn1.eval (.cvt ss st sd dt dw) x).map .int := rfl
theorem fn1_evalVal_lo (M : Mem 𝕜) (p : PackTy) (x : ℤ) :
    Fn1.evalVal M (.lo p) (.int x) = (Fn1.eval (.lo p) x).map .int := rfl
theorem fn1_evalVal_hi (M : Mem 𝕜) (p : PackTy) (x : ℤ) :
    Fn1.evalVal M (.hi p) (.int x) = (Fn1.eval (.hi p) x).map .int := rfl
theorem fn1_evalVal_pnot (M : Mem 𝕜) (x : ℤ) :
    Fn1.evalVal M .pnot (.int x) = (Fn1.eval .pnot x).map .int := rfl
theorem fn1_evalVal_initCell (M : Mem 𝕜) (w : Width) (a : ℤ) :
    (Fn1.initCell w).evalVal M (.int a) = if 0 ≤ a then M.load a.toNat w else none := rfl

theorem fn3_evalVal_bfe (t : ITy) (x y z : ℤ) :
    Fn3.evalVal (𝕜 := 𝕜) (.bfe t) (.int x) (.int y) (.int z) = (Fn3.eval (.bfe t) x y z).map .int := rfl
theorem fn3_evalVal_madLo (t : ITy) (x y z : ℤ) :
    Fn3.evalVal (𝕜 := 𝕜) (.madLo t) (.int x) (.int y) (.int z) = (Fn3.eval (.madLo t) x y z).map .int := rfl
theorem fn3_evalVal_madWide (t : ITy) (x y z : ℤ) :
    Fn3.evalVal (𝕜 := 𝕜) (.madWide t) (.int x) (.int y) (.int z) = (Fn3.eval (.madWide t) x y z).map .int := rfl
theorem fn3_evalVal_prmt (x y z : ℤ) :
    Fn3.evalVal (𝕜 := 𝕜) .prmt (.int x) (.int y) (.int z) = (Fn3.eval .prmt x y z).map .int := rfl

omit [IsStrictOrderedRing 𝕜] in
theorem evalVal_of_evalInt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M t = some z) : t.evalVal env M = some (.int z) := by
  unfold evalInt at h
  cases hv : t.evalVal env M with
  | none => simp [hv] at h
  | some u => cases u <;> simp [hv] at h; subst h; rfl

omit [IsStrictOrderedRing 𝕜] in
theorem evalInt_const (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (z : ℤ) :
    evalInt env M (.const z) = some z := rfl

omit [IsStrictOrderedRing 𝕜] in
theorem evalInt_ctaidX (L : Launch 𝕜) (M : Mem 𝕜) (cid : Dim3) (t : Nat) :
    evalInt (threadEnv L cid t) M (.var (.sreg .ctaidX)) = some cid.x := rfl

omit [IsStrictOrderedRing 𝕜] in
theorem evalInt_ctaidY (L : Launch 𝕜) (M : Mem 𝕜) (cid : Dim3) (t : Nat) :
    evalInt (threadEnv L cid t) M (.var (.sreg .ctaidY)) = some cid.y := rfl

omit [IsStrictOrderedRing 𝕜] in
theorem evalInt_tid (L : Launch 𝕜) (M : Mem 𝕜) (cid : Dim3) (t : Nat) :
    evalInt (threadEnv L cid t) M (.var .tid) = some t := rfl

omit [IsStrictOrderedRing 𝕜] in
theorem evalInt_param {L : Launch 𝕜} {M : Mem 𝕜} {cid : Dim3} {t : Nat} {off : Nat} {w : Width} {z : ℤ}
    (h : MemRead.load L.param off w = some (.int z)) :
    evalInt (threadEnv L cid t) M (.var (.param off w)) = some z := by
  simp [evalInt, SymTerm.evalVal, threadEnv, h]

theorem evalInt_add64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w64⟩) a b) = some ((x + y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := fun u => by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]

theorem evalInt_mulLo64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .mulLo ⟨bas, .w64⟩) a b) = some ((x * y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := fun u => by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [Int.mul_emod, hmod x, hmod y, ← Int.mul_emod]

theorem evalInt_shl64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 64) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨bas, .w64⟩) a (.const k)) = some ((x * 2 ^ k) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shl, Fn2.eval, Width.bits, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some]

theorem evalInt_cvt_s32_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) a) = some (toSigned .w32 (x % 2 ^ 32) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Int.emod_emod, Option.map_some]

theorem evalInt_cvt_u32_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (h0 : 0 ≤ x) (hlt : x < 2 ^ 32) :
    evalInt env M (.app1 (.cvt false .w32 false .w64 .w64) a) = some x := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  omega

theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    evalInt env M (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_mulWide, Fn2.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  have h0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hlt : x * y < 2 ^ 64 := by nlinarith
  exact Int.emod_eq_of_lt h0 hlt

theorem evalInt_madWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) (hc : evalInt env M c = some z) :
    evalInt env M (.app3 (.madWide ⟨.u, .w32⟩) a b c) = some ((x * y + z) % 2 ^ 64) := by
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madWide, Fn3.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.bits, Option.map_some]

theorem mul_emod_left (a b m : ℤ) : (a % m * b) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem mul_emod_right (a b m : ℤ) : (a * (b % m)) % m = (a * b) % m := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

theorem evalInt_shl32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shl ⟨bas, .w32⟩) a (.const k)) = some ((x * 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shl, Fn2.eval, Width.bits, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some]

theorem evalInt_and32_b {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x m : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hm0 : 0 ≤ m) (hml : m < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .and ⟨.b, .w32⟩) a (.const m)) = some ((x.toNat &&& m.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_eq_of_lt hm0 hml]
  have hlt : (x.toNat &&& m.toNat) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalInt_or64_b {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w64⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_eq_of_lt hy0 hyl]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalInt_div_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hd0 : 0 < d) (hdl : d < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w64⟩) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    ↓reduceIte, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 63 ≤ x) := by omega
  have hd' : ¬ (2 ^ 63 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 63 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 64 := lt_of_le_of_lt (Int.ediv_le_self d hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

theorem evalInt_rem_s64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hd0 : 0 < d) (hdl : d < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .rem ⟨.s, .w64⟩) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits,
    ↓reduceIte, reduceCtorEq, true_and, Nat.reduceSub]
  have hx' : ¬ (2 ^ 63 ≤ x) := by omega
  have hd' : ¬ (2 ^ 63 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -2 ^ 63 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 64 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) (by omega)
  exact Int.emod_eq_of_lt hr0 hrl

theorem evalInt_setp_eq_b32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp .eq ⟨.b, .w32⟩) a b) = some (if x = y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, reduceCtorEq, ↓reduceIte,
    Cmp.eval, decide_eq_true_eq, Option.map_some]

theorem evalInt_setp_lt_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp .lt ⟨.s, .w32⟩) a b) =
      some (if toSigned .w32 x < toSigned .w32 y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ↓reduceIte,
    Cmp.eval, decide_eq_true_eq, Option.map_some]

theorem evalInt_add32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .add ⟨bas, .w32⟩) a b) = some ((x + y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  have hmod : ∀ u : ℤ, toSigned .w32 u % 2 ^ 32 = u % 2 ^ 32 := fun u => by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [Int.add_emod, hmod x, hmod y, ← Int.add_emod]

theorem evalInt_sub32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) = some ((x - y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  have hmod : ∀ u : ℤ, toSigned .w32 u % 2 ^ 32 = u % 2 ^ 32 := fun u => by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [Int.sub_emod, hmod x, hmod y, ← Int.sub_emod]

theorem evalInt_sub64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) = some ((x - y) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  have hmod : ∀ u : ℤ, toSigned .w64 u % 2 ^ 64 = u % 2 ^ 64 := fun u => by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [Int.sub_emod, hmod x, hmod y, ← Int.sub_emod]

theorem evalInt_mulLo32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) = some ((x * y) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some]
  have hmod : ∀ u : ℤ, toSigned .w32 u % 2 ^ 32 = u % 2 ^ 32 := fun u => by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [Int.mul_emod, hmod x, hmod y, ← Int.mul_emod]

theorem evalInt_shr32_u {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 32) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨.u, .w32⟩) a (.const k)) = some ((x / 2 ^ k) % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some]

theorem evalInt_shr64_u {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ 64) (ha : evalInt env M a = some x) :
    evalInt env M (.app2 (.shr ⟨.u, .w64⟩) a (.const k)) = some ((x / 2 ^ k) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some]

theorem evalInt_div_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hd0 : 0 < d) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w32⟩) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, show d ≠ 0 by omega, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self d hx0) hxl
  exact Int.emod_eq_of_lt hq0 hql

theorem evalInt_rem_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hd0 : 0 < d) (hdl : d ≤ 2 ^ 32) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w32⟩) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, show d ≠ 0 by omega, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 32 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) hdl
  exact Int.emod_eq_of_lt hr0 hrl

theorem evalInt_div_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hd0 : 0 < d) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w64⟩) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, show d ≠ 0 by omega, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 64 := lt_of_le_of_lt (Int.ediv_le_self d hx0) hxl
  exact Int.emod_eq_of_lt hq0 hql

theorem evalInt_rem_u64 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hd0 : 0 < d) (hdl : d ≤ 2 ^ 64) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w64⟩) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, show d ≠ 0 by omega, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 64 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) hdl
  exact Int.emod_eq_of_lt hr0 hrl

theorem evalInt_or32_b {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .or ⟨.b, .w32⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_eq_of_lt hy0 hyl]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 32 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalInt_min_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .min ⟨.u, .w32⟩) a b) = some (min x y % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Option.map_some]

theorem evalInt_max_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.ibin .max ⟨.u, .w32⟩) a b) = some (max x y % 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Option.map_some]

theorem evalInt_cvt_s32_s64_of_lt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) :
    evalInt env M (.app1 (.cvt true .w32 false .w64 .w64) a) = some x := by
  rw [evalInt_cvt_s32_s64 ha, Int.emod_eq_of_lt hx0 (by omega), toSigned_eq_self hx0 (by simp [Width.bits]; omega)]
  exact congrArg some (Int.emod_eq_of_lt hx0 (by omega))

theorem evalInt_setp_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {w : Width} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.s, w⟩) a b) =
      some (if c.eval (toSigned w x) (toSigned w y) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, ↓reduceIte, Option.map_some]

theorem evalInt_setp_u {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : Cmp} {w : Width} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.setp c ⟨.u, w⟩) a b) =
      some (if c.eval x y then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, reduceCtorEq, ↓reduceIte, Option.map_some]

theorem evalInt_pnot {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    evalInt env M (.app1 .pnot a) = some (1 - x) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_pnot, Fn1.eval, Option.map_some]

theorem evalInt_and64_u {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .and ⟨.u, .w64⟩) a b) = some ((x.toNat &&& y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_eq_of_lt hy0 hyl]
  have hlt : (x.toNat &&& y.toNat) < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalInt_or64_u {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .or ⟨.u, .w64⟩) a b) = some ((x.toNat ||| y.toNat : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    bitsOf, Width.bits, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_eq_of_lt hy0 hyl]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 64 := Nat.or_lt_two_pow (by omega) (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evalInt_pbin_or {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.pbin .or) a b) = some (if (x == 1) || (y == 1) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_pbin, Fn2.eval, Option.map_some]

theorem evalInt_pbin_and {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.pbin .and) a b) = some (if (x == 1) && (y == 1) then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_pbin, Fn2.eval, Option.map_some]

omit [IsStrictOrderedRing 𝕜] in
theorem holdsIn_const_one (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) :
    HoldsIn env M (.const 1) := rfl

omit [IsStrictOrderedRing 𝕜] in
theorem holdsIn_iff_evalInt {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : SymTerm} {z : ℤ}
    (h : evalInt env M c = some z) : HoldsIn env M c ↔ z = 1 := by
  unfold HoldsIn
  rw [evalVal_of_evalInt h]
  simp

theorem holdsIn_pbin_and_iff {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    HoldsIn env M (.app2 (.pbin .and) a b) ↔ x = 1 ∧ y = 1 := by
  rw [holdsIn_iff_evalInt (evalInt_pbin_and ha hb)]
  split_ifs with hab
  · simp only [Bool.and_eq_true, beq_iff_eq] at hab
    exact ⟨fun _ => hab, fun _ => rfl⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hab
    exact ⟨fun h => by omega, fun h => absurd h hab⟩

set_option maxHeartbeats 800000 in
theorem fn1_evalVal_lo_pair (M : Mem 𝕜) (p : PackTy) (a b : Val 𝕜) :
    Fn1.evalVal M (.lo p) (.pair a b) = some a := by
  cases p <;>
    simp [PackTy.whole, PackTy.part, Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
      Scratch.r, Thread.eval, Thread.set, Thread.setOpt, Thread.next, RegFile.get, RegFile.set, Val.half, withSome,
      PtxSem.Semantics.upd]

set_option maxHeartbeats 800000 in
theorem fn1_evalVal_hi_pair (M : Mem 𝕜) (p : PackTy) (a b : Val 𝕜) :
    Fn1.evalVal M (.hi p) (.pair a b) = some b := by
  cases p <;>
    simp [PackTy.whole, PackTy.part, Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
      Scratch.r, Thread.eval, Thread.set, Thread.setOpt, Thread.next, RegFile.get, RegFile.set, Val.half, withSome,
      PtxSem.Semantics.upd]

theorem fp_scalar_int_zero (t : FTy) (ht : t.packed = false) :
    FP.scalar (𝕜 := 𝕜) t (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
  cases t <;> simp only [FTy.packed, Bool.true_eq_false] at ht <;>
    simp [FP.scalar, FTy.packed, FP.ofVal, FP.ofBits, FloatBits.decode, FP.negInf, FP.posInf, FTy.fmt,
      Spec.Numerics.FloatFormat.fp32, Spec.Numerics.FloatFormat.fp16, Spec.Numerics.FloatFormat.bf16,
      Spec.Numerics.FloatFormat.fp64]

theorem fp_scalar_num_eq {t : FTy} {F : Spec.Numerics.FloatFormat} (hp : t.packed = false)
    (hf : t.fmt = F) (x : ExtReal 𝕜) :
    FP.scalar t (.num F x) = some x := by
  subst hf; simp [FP.scalar, hp, FP.ofVal]

theorem fp_bin_add_coe (x y : 𝕜) :
    FP.bin .add ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) = some (((x + y : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_bin_sub_coe (x y : 𝕜) :
    FP.bin .sub ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) = some (((x - y : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_bin_mul_coe (x y : 𝕜) :
    FP.bin .mul ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) = some (((x * y : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_bin_div_coe (x y : 𝕜) :
    FP.bin .div ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) =
      if y = 0 then none else some (((x / y : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_bin_min_coe (x y : 𝕜) :
    FP.bin .min ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) = some (((min x y : 𝕜) : ExtReal 𝕜)) := by
  simp [FP.bin]
theorem fp_bin_max_coe (x y : 𝕜) :
    FP.bin .max ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) = some (((max x y : 𝕜) : ExtReal 𝕜)) := by
  simp [FP.bin]
theorem fp_fma_coe (x y z : 𝕜) :
    FP.fma ((x : 𝕜) : ExtReal 𝕜) ((y : 𝕜) : ExtReal 𝕜) ((z : 𝕜) : ExtReal 𝕜) =
      some (((x * y + z : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_un_neg_coe (x : 𝕜) :
    FP.un .neg ((x : 𝕜) : ExtReal 𝕜) = some (((-x : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_un_abs_coe (x : 𝕜) :
    FP.un .abs ((x : 𝕜) : ExtReal 𝕜) = some (((|x| : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_un_ex2_coe (x : 𝕜) :
    FP.un .ex2 ((x : 𝕜) : ExtReal 𝕜) = some (((Spec.exp (x * Spec.log 2) : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_un_exp_coe (x : 𝕜) :
    FP.un .exp ((x : 𝕜) : ExtReal 𝕜) = some (((Spec.exp x : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_un_rcp_coe (x : 𝕜) :
    FP.un .rcp ((x : 𝕜) : ExtReal 𝕜) = if x = 0 then none else some (((x⁻¹ : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_un_sqrt_coe (x : 𝕜) :
    FP.un .sqrt ((x : 𝕜) : ExtReal 𝕜) = if 0 ≤ x then some (((Spec.sqrt x : 𝕜) : ExtReal 𝕜)) else none := rfl
theorem fp_un_rsqrt_coe (x : 𝕜) :
    FP.un .rsqrt ((x : 𝕜) : ExtReal 𝕜) = if 0 < x then some ((((Spec.sqrt x)⁻¹ : 𝕜) : ExtReal 𝕜)) else none := rfl
theorem fp_un_tanh_coe (x : 𝕜) :
    FP.un .tanh ((x : 𝕜) : ExtReal 𝕜) = some (((Spec.tanh x : 𝕜) : ExtReal 𝕜)) := rfl
theorem fp_un_log_coe (x : 𝕜) :
    FP.un .log ((x : 𝕜) : ExtReal 𝕜) =
      if 0 < x then some (((Spec.log x : 𝕜) : ExtReal 𝕜)) else if x = 0 then some ⊥ else none := rfl
theorem fp_un_lg2_coe (x : 𝕜) :
    FP.un .lg2 ((x : 𝕜) : ExtReal 𝕜) =
      if 0 < x then some (((Spec.log x / Spec.log 2 : 𝕜) : ExtReal 𝕜)) else if x = 0 then some ⊥ else none := rfl

/-- A logistic's denominator is never zero (`Real.exp_pos`): the zero test of a division by `1 + exp x`
(`fp_bin_div_coe`, `fp_un_rcp_coe`) is `False`, also under a binder (`∃ v, … = some v`) that `split_ifs` does
not enter (swiglu backward: `dsilu`'s sigmoids). -/
theorem one_add_exp_eq_zero_iff (x : ℝ) : 1 + Real.exp x = 0 ↔ False :=
  iff_false_intro (ne_of_gt (add_pos one_pos (Real.exp_pos x)))

/-- `one_add_exp_eq_zero_iff` with the sum the other way round. -/
theorem exp_add_one_eq_zero_iff (x : ℝ) : Real.exp x + 1 = 0 ↔ False :=
  iff_false_intro (ne_of_gt (add_pos (Real.exp_pos x) one_pos))

/-- `Fin.append` (`Tensor.cat`) at any index of `Fin (m + n)` (`Fin.append_left`, `Fin.append_right`): the left
part's element below `m` (at `Fin.castLT`, which `Fin.castAdd_castLT` takes back to the index), else the right
part's at the index less `m`, without the casts of the `Fin.addCases` it unfolds to (swiglu fused gate-up
backward: `dy = cat(dgate, dup)`). -/
theorem fin_append_apply {α : Sort*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α) (i : Fin (m + n)) :
    Fin.append u v i = if h : (i : ℕ) < m then u (i.castLT h) else v ⟨i - m, by omega⟩ := by
  induction i using Fin.addCases with
  | left j => simp
  | right j => simp

theorem srcValue_some_real_poly (x : 𝕜) :
    Spec.Lowering.srcValue (𝕜 := 𝕜) (some (x : Spec.Tensor 𝕜 [])) = some (.real ((x : 𝕜) : ExtReal 𝕜)) := by
  simp [Spec.Lowering.srcValue, Spec.HasSpecEntryType.specEntryType, Spec.SpecEntryType.type, Spec.SpecEntryType.lower]
  rfl

/-- Single-read obligation for `KernelSummary.ReadsLandAt`. -/
def ReadOfWriteLands (S : MemSpec 𝕜) (E : KernelSummary) (w : WriteSummary) (r : ValueRead) : Prop :=
  ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : S.Sizes) (s : S.State sz) (i : S.In sz),
    E.LaunchFits S.block L → S.Specialized L → (LoweredSpec.of (S.spec sz) S.params S.binding L).pre s i M₀ →
    ∀ (cid : Dim3) (t : Nat), InGrid L E.ntid cid t →
      HoldsIn (threadEnv L cid t) M₀ w.guard → HoldsIn (threadEnv L cid t) M₀ r.cond →
      ∀ layout, (S.spec sz).Layout = some layout → ∃ view, layout.inputs[r.elem.view]? = some view ∧
        ∃ f_layout, view.f_layout = some f_layout ∧
        ∃ idx, r.elem.indicesAt (threadEnv L cid t) M₀ = some idx ∧
        ∃ start, evalInt (threadEnv L cid t) M₀ r.addr = some start ∧ (r.span = 1 ∨ r.span = 2) ∧
          ∀ k < r.span, view.shape.InShape (bumpLast idx k) ∧ ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
            ∃ p target w_t, eval S.binding S.params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ r.span * w_t.bytes = r.width.bytes ∧ start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (r.span = 1 ∨ (p - k * w_t.bytes) % r.width.bytes = 0 ∧ (∃ f, target = .float f) ∧
                ∃ x : ExtReal 𝕜, (⌞(view.tensor (s, i))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x))

theorem readsLandAt_of_reads {S : MemSpec 𝕜} {E : KernelSummary} {w : WriteSummary}
    (h : ∀ r ∈ w.reads, ReadOfWriteLands S E w r) : E.ReadsLandAt S w :=
  fun L M₀ sz s i hL hS hpre r hr => h r hr L M₀ sz s i hL hS hpre

omit [IsStrictOrderedRing 𝕜] in
/-- Polymorphic lazy `selp` evaluation when the condition evaluates to `1`. -/
theorem evalVal_selp_true {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c a b : SymTerm}
    (hc : c.evalVal env M₀ = some (.int 1)) :
    (SymTerm.app3 .selp c a b).evalVal env M₀ = a.evalVal env M₀ := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, hc, Option.bind_some, ↓reduceIte]

omit [IsStrictOrderedRing 𝕜] in
/-- Polymorphic lazy `selp` evaluation when the condition evaluates to `0`. -/
theorem evalVal_selp_false {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c a b : SymTerm}
    (hc : c.evalVal env M₀ = some (.int 0)) :
    (SymTerm.app3 .selp c a b).evalVal env M₀ = b.evalVal env M₀ := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, hc, Option.bind_some,
    Val.int.injEq, zero_ne_one, ↓reduceIte]

/-- Kernel-reducible structural equality on `SymTerm` (avoids `withPtrEqDecEq`). -/
def symTermStructEq : SymTerm → SymTerm → Bool
  | .const a, .const b => a == b
  | .var a, .var b => a == b
  | .unknown, .unknown => true
  | .app1 f a, .app1 g b => f == g && symTermStructEq a b
  | .app2 f a₁ a₂, .app2 g b₁ b₂ => f == g && symTermStructEq a₁ b₁ && symTermStructEq a₂ b₂
  | .app3 f a₁ a₂ a₃, .app3 g b₁ b₂ b₃ =>
    f == g && symTermStructEq a₁ b₁ && symTermStructEq a₂ b₂ && symTermStructEq a₃ b₃
  | _, _ => false

theorem symTermStructEq_iff : ∀ (a b : SymTerm), symTermStructEq a b = true ↔ a = b
  | .const x, .const y => by simp [symTermStructEq]
  | .var x, .var y => by simp [symTermStructEq]
  | .unknown, .unknown => by simp [symTermStructEq]
  | .app1 f a, .app1 g b => by simp [symTermStructEq, symTermStructEq_iff a b]
  | .app2 f a₁ a₂, .app2 g b₁ b₂ => by
    simp [symTermStructEq, symTermStructEq_iff a₁ b₁, symTermStructEq_iff a₂ b₂, and_assoc]
  | .app3 f a₁ a₂ a₃, .app3 g b₁ b₂ b₃ => by
    simp [symTermStructEq, symTermStructEq_iff a₁ b₁, symTermStructEq_iff a₂ b₂,
      symTermStructEq_iff a₃ b₃, and_assoc]
  | .const _, .var _ | .const _, .unknown | .const _, .app1 _ _ | .const _, .app2 _ _ _ | .const _, .app3 _ _ _ _
  | .var _, .const _ | .var _, .unknown | .var _, .app1 _ _ | .var _, .app2 _ _ _ | .var _, .app3 _ _ _ _
  | .unknown, .const _ | .unknown, .var _ | .unknown, .app1 _ _ | .unknown, .app2 _ _ _ | .unknown, .app3 _ _ _ _
  | .app1 _ _, .const _ | .app1 _ _, .var _ | .app1 _ _, .unknown | .app1 _ _, .app2 _ _ _ | .app1 _ _, .app3 _ _ _ _
  | .app2 _ _ _, .const _ | .app2 _ _ _, .var _ | .app2 _ _ _, .unknown | .app2 _ _ _, .app1 _ _ | .app2 _ _ _, .app3 _ _ _ _
  | .app3 _ _ _ _, .const _ | .app3 _ _ _ _, .var _ | .app3 _ _ _ _, .unknown | .app3 _ _ _ _, .app1 _ _ | .app3 _ _ _ _, .app2 _ _ _ => by
    simp [symTermStructEq]

def listEqBy {α : Type*} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEqBy eq xs ys
  | _, _ => false

theorem eq_of_listEqBy {α : Type*} {eq : α → α → Bool}
    (heq : ∀ a b, eq a b = true → a = b) :
    ∀ {xs ys : List α}, listEqBy eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [listEqBy, Bool.and_eq_true] at h
    rw [heq x y h.1, eq_of_listEqBy heq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [listEqBy] at h

/-- Kernel-reducible structural equality on `Summary.ValueRead`. -/
def valueReadCoreEq (r₁ r₂ : ValueRead) : Bool :=
  r₁.elem.view == r₂.elem.view &&
  listEqBy symTermStructEq r₁.elem.indices r₂.elem.indices &&
  r₁.span == r₂.span &&
  r₁.width == r₂.width &&
  symTermStructEq r₁.cond r₂.cond &&
  symTermStructEq r₁.addr r₂.addr

theorem valueReadCoreEq_fields {r₁ r₂ : ValueRead} (h : valueReadCoreEq r₁ r₂ = true) :
    r₁.elem.view = r₂.elem.view ∧ r₁.elem.indices = r₂.elem.indices ∧
    r₁.span = r₂.span ∧ r₁.width = r₂.width ∧ r₁.cond = r₂.cond ∧ r₁.addr = r₂.addr := by
  simp only [valueReadCoreEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hv, hi⟩, hsp⟩, hw⟩, hc⟩, ha⟩ := h
  exact ⟨hv, eq_of_listEqBy (fun a b hab => (symTermStructEq_iff a b).mp hab) hi,
    hsp, hw, (symTermStructEq_iff _ _).mp hc, (symTermStructEq_iff _ _).mp ha⟩

theorem eq_of_valueReadCoreEq {r₁ r₂ : ValueRead} (h : valueReadCoreEq r₁ r₂ = true) : r₁ = r₂ := by
  obtain ⟨hv, hi, hsp, hw, hc, ha⟩ := valueReadCoreEq_fields h
  cases r₁ with | mk a₁ c₁ w₁ s₁ e₁ =>
  cases r₂ with | mk a₂ c₂ w₂ s₂ e₂ =>
  cases e₁; cases e₂
  dsimp only at hv hi hsp hw hc ha
  subst hv; subst hi; subst hsp; subst hw; subst hc; subst ha; rfl

omit [IsStrictOrderedRing 𝕜] in
theorem readOfWriteLands_of_coreEq {S : MemSpec 𝕜} {E : KernelSummary} {w : WriteSummary}
    {r₁ r₂ : ValueRead} (heq : valueReadCoreEq r₁ r₂ = true)
    (h₂ : ReadOfWriteLands S E w r₂) : ReadOfWriteLands S E w r₁ := by
  obtain ⟨hv, hi, hsp, hw, hc, ha⟩ := valueReadCoreEq_fields heq
  intro L M₀ sz s i hL hS hpre cid t hgrid hwg hrc layout hlay
  have hrc' : HoldsIn (threadEnv L cid t) M₀ r₂.cond := hc ▸ hrc
  have h := h₂ L M₀ sz s i hL hS hpre cid t hgrid hwg hrc' layout hlay
  simpa only [ReadOfWriteLands, ViewElem.indicesAt, hv, hi, hsp, hw, ha] using h

omit [IsStrictOrderedRing 𝕜] in
theorem readOfWriteLands_of_stripValues {S : MemSpec 𝕜} {E : KernelSummary} {w : WriteSummary}
    {r : ValueRead} (h : ReadOfWriteLands S E.stripValues w.stripValues r) :
    ReadOfWriteLands S E w r :=
  fun L M₀ sz s i hL hS hpre => h L M₀ sz s i (launchFits_stripValues hL) hS hpre

omit [IsStrictOrderedRing 𝕜] in
theorem readOfWriteLands_of_stripToReadOnly {S : MemSpec 𝕜} {E : KernelSummary} {w w' : WriteSummary}
    {r r' : ValueRead} (hw : w' ∈ E.writes) (hr : r' ∈ w'.reads)
    (h : ReadOfWriteLands S (E.stripToReadOnly r') w.stripValues r) :
    ReadOfWriteLands S E w r :=
  fun L M₀ sz s i hL hS hpre => h L M₀ sz s i (launchFits_stripToReadOnly hw hr hL) hS hpre

/-- Flatten an arbitrary F32 sum-of-squares reduction tree built from non-saturating
`add.f32`, `ffma.f32(a, a, c)`, and `mul.f32(a, a)` into its ordered list of squared operands `a`. -/
def extractF32SqLeaves : SymTerm → Option (List SymTerm)
  | .app2 (.fbin .add m .f32) a b =>
    if !m.sat then
      match extractF32SqLeaves a, extractF32SqLeaves b with
      | some la, some lb => some (la ++ lb)
      | _, _ => none
    else none
  | .app3 (.ffma m .f32) a b c =>
    if !m.sat && symTermStructEq a b then
      match extractF32SqLeaves c with
      | some lc => some (a :: lc)
      | none => none
    else none
  | .app2 (.fbin .mul m .f32) a b =>
    if !m.sat && symTermStructEq a b then some [a] else none
  | _ => none

theorem evalVal_of_extractF32SqLeaves {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (g : SymTerm → 𝕜) :
    ∀ {t : SymTerm} {leaves : List SymTerm},
      extractF32SqLeaves t = some leaves →
      (∀ a ∈ leaves, a.evalVal env M₀ = some (.num .fp32 (g a : ExtReal 𝕜))) →
      t.evalVal env M₀ = some (.num .fp32 (((leaves.map fun a => g a * g a).sum : 𝕜) : ExtReal 𝕜)) := by
  have hsc : ∀ x : ExtReal 𝕜, FP.scalar .f32 (.num .fp32 x) = some x :=
    fun x => fp_scalar_num_eq rfl rfl x
  intro t
  induction t with
  | app2 f a b iha ihb =>
    intro leaves hex hleaf
    cases f with
    | fbin op m ty =>
      cases op with
      | add =>
        cases ty with
        | f32 =>
          unfold extractF32SqLeaves at hex
          by_cases hsat : m.sat = false
          · simp only [hsat, Bool.not_false, ↓reduceIte] at hex
            cases ha : extractF32SqLeaves a with
            | none => simp [ha] at hex
            | some la =>
              cases hb : extractF32SqLeaves b with
              | none => simp [ha, hb] at hex
              | some lb =>
                simp only [ha, hb, Option.some.injEq] at hex
                subst hex
                have eva := iha ha (fun x hx => hleaf x (List.mem_append_left _ hx))
                have evb := ihb hb (fun x hx => hleaf x (List.mem_append_right _ hx))
                simp only [SymTerm.evalVal, Option.bind_eq_bind, eva, evb, Option.bind_some]
                rw [Fn2.evalVal_fbin_nosat env M₀ .add m hsat .f32 rfl]
                simp only [hsc, Option.bind_some, fp_bin_add_coe, Option.map_some, FTy.fmt,
                  List.map_append, List.sum_append]
          · simp [hsat] at hex
        | _ => simp [extractF32SqLeaves] at hex
      | mul =>
        cases ty with
        | f32 =>
          unfold extractF32SqLeaves at hex
          by_cases hcond : (!m.sat && symTermStructEq a b) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at hex
            subst hex
            simp only [Bool.and_eq_true, Bool.not_eq_true', symTermStructEq_iff] at hcond
            obtain ⟨hsat, rfl⟩ := hcond
            have eva := hleaf a List.mem_cons_self
            simp only [SymTerm.evalVal, Option.bind_eq_bind, eva, Option.bind_some]
            rw [Fn2.evalVal_fbin_nosat env M₀ .mul m hsat .f32 rfl]
            simp only [hsc, Option.bind_some, fp_bin_mul_coe, Option.map_some, FTy.fmt,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          · simp [hcond] at hex
        | _ => simp [extractF32SqLeaves] at hex
      | _ => simp [extractF32SqLeaves] at hex
    | _ => simp [extractF32SqLeaves] at hex
  | app3 f a b c _ _ ihc =>
    intro leaves hex hleaf
    cases f with
    | ffma m ty =>
      cases ty with
      | f32 =>
        unfold extractF32SqLeaves at hex
        by_cases hcond : (!m.sat && symTermStructEq a b) = true
        · simp only [hcond, ↓reduceIte] at hex
          simp only [Bool.and_eq_true, Bool.not_eq_true', symTermStructEq_iff] at hcond
          obtain ⟨hsat, rfl⟩ := hcond
          cases hc : extractF32SqLeaves c with
          | none => simp [hc] at hex
          | some lc =>
            simp only [hc, Option.some.injEq] at hex
            subst hex
            have eva := hleaf a List.mem_cons_self
            have evc := ihc hc (fun x hx => hleaf x (List.mem_cons_of_mem _ hx))
            simp only [SymTerm.evalVal, Option.bind_eq_bind, eva, evc, Option.bind_some]
            rw [Fn3.evalVal_ffma m hsat .f32 rfl]
            simp only [hsc, Option.bind_some, fp_fma_coe, Option.map_some, FTy.fmt,
              List.map_cons, List.sum_cons]
        · simp [hcond] at hex
      | _ => simp [extractF32SqLeaves] at hex
    | _ => simp [extractF32SqLeaves] at hex
  | _ => intro _ hex _; simp [extractF32SqLeaves] at hex

end EvalLemmas

/-! ## 2. Pure Zero-SMT Meta Helpers & Tactics -/

section MetaHelpers
open Lean Elab Tactic Meta

def nameHypsS (pred : Expr → MetaM Bool) (base : String) : TacticM (Array Ident) := withMainContext do
  let mut names : Array Ident := #[]
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← pred (← instantiateMVars d.type) then
      let n := Name.mkSimple s!"{base}_{names.size}"
      g ← g.rename d.fvarId n
      names := names.push (mkIdent n)
  replaceMainGoal [g]
  return names

def isIntFactS (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  let arith (α : Expr) := α.isConstOf ``Int || α.isConstOf ``Nat
  return match ty.getAppFn.constName?, ty.getAppArgs with
    | some ``Eq, #[α, _, _] | some ``LE.le, #[α, _, _, _] | some ``LT.lt, #[α, _, _, _]
    | some ``Dvd.dvd, #[α, _, _, _] => arith α
    | some ``Not, #[p] => match p.getAppFn.constName?, p.getAppArgs with
      | some ``Eq, #[α, _, _] => arith α
      | _, _ => false
    | _, _ => false

partial def isIntPropS (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  if ← isIntFactS ty then return true
  match ty.getAppFn.constName?, ty.getAppArgs with
  | some ``And, #[a, b] | some ``Or, #[a, b] | some ``Iff, #[a, b] => return (← isIntPropS a) && (← isIntPropS b)
  | some ``Not, #[a] => isIntPropS a
  | _, _ =>
    if ty.isArrow then return (← isIntPropS ty.bindingDomain!) && (← isIntPropS ty.bindingBody!)
    else return false

partial def instantiateAtIndicesS (fins : Array Expr) (h : Expr) (ty : Expr) : TacticM Unit := do
  match ty with
  | .forallE _ dom _ _ =>
    if dom.isAppOfArity ``Fin 1 then
      for f in fins do
        if ← withNewMCtxDepth (isDefEq (← inferType f) dom) then
          instantiateAtIndicesS fins (mkApp h f) (← instantiateForall ty #[f])
      return
    assertIt h
  | _ => assertIt h
where
  assertIt (h : Expr) : TacticM Unit := do
    let g ← getMainGoal
    let (_, g) ← (← g.assert `index_fact (← inferType h) h).intro1P
    replaceMainGoal [g]

partial def finTermsInS (e : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut todo := [e]
  while true do
    let x :: rest := todo | break
    todo := rest
    if !x.hasLooseBVars && x.isApp && !x.isAppOfArity ``Fin 1 then
      if let some ty ← (try some <$> inferType x catch _ => pure none) then
        if ty.isAppOfArity ``Fin 1 && !out.contains x then out := out.push x
    match x with
    | .app f a => todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .mdata _ b | .proj _ _ b => todo := b :: todo
    | _ => pure ()
  return out

elab "summary_int_index_facts" : tactic => withMainContext do
  let lctx ← getLCtx
  let locals := lctx.foldl (init := #[]) fun acc d =>
    if !d.isImplementationDetail && d.type.isAppOfArity ``Fin 1 then acc.push d.toExpr else acc
  let named ← finTermsInS (← instantiateMVars (← getMainTarget))
  let fins := named.foldl (init := locals) fun acc f => if acc.contains f then acc else acc.push f
  if fins.isEmpty then return
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isForall && ty.bindingDomain!.isAppOfArity ``Fin 1 do continue
    let ok ← forallTelescope ty fun xs body => do
      let idx ← xs.filterM fun x => return (← inferType x).isAppOfArity ``Fin 1
      if idx.isEmpty then return false
      isIntPropS body
    unless ok do continue
    instantiateAtIndicesS fins d.toExpr ty

elab "summary_reduce_list_getElem" : tactic => withMainContext do
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let rec nthCons (xs : Expr) (k : Nat) : MetaM (Option Expr) := do
    let xs ← whnf xs
    let_expr List.cons _ hd tl := xs | return none
    match k with
    | 0 => return some hd
    | k' + 1 => nthCons tl k'
  let target' ← Meta.transform target (pre := fun e => do
    if e.isAppOfArity ``GetElem.getElem 8 then
      let coll ← whnf (e.getArg! 0)
      if coll.isAppOf ``List then
        let idx ← whnf (e.getArg! 6)
        if let some k := idx.rawNatLit? then
          if let some elem ← nthCons (e.getArg! 5) k then
            return .done elem
    else if e.isAppOfArity ``GetElem?.getElem? 7 then
      let coll ← whnf (e.getArg! 0)
      if coll.isAppOf ``List then
        let idx ← whnf (e.getArg! 6)
        if let some k := idx.rawNatLit? then
          if let some elem ← nthCons (e.getArg! 5) k then
            return .done (← mkAppM ``Option.some #[elem])
    return .continue)
  if target' != target then
    replaceMainGoal [← g.replaceTargetDefEq target']
  else
    throwError "summary_reduce_list_getElem: no reducible list indexing found"

partial def casesIndicesS (fuel : Nat := 64) : TacticM Unit := withMainContext do
  if fuel = 0 then return
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some s := (← instantiateMVars d.type).consumeMData.app1? ``Spec.Shape.Index | continue
    let s ← whnf s
    unless s.isAppOf ``Spec.Shape.dim || s.isAppOf ``Spec.Shape.scalar do continue
    let gs ← try (← getMainGoal).cases d.fvarId catch _ => continue
    replaceMainGoal (gs.map (·.mvarId)).toList
    return ← casesIndicesS (fuel - 1)

elab "summary_cases_indices" : tactic => casesIndicesS

partial def introUntilPreS : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let .forallE _ d _ _ ← whnfR (← instantiateMVars (← g.getType))
    | throwError "summary_intro_until_pre: no lowered `pre` among the goal's binders"
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  unless (← instantiateMVars d).getAppFn.isConstOf ``LoweredSpec.pre do introUntilPreS

elab "summary_intro_until_pre" : tactic => introUntilPreS

private partial def extractParamListS (e : Expr) : MetaM (Option (Array Expr)) := do
  let ew ← whnf e
  match_expr ew with
  | List.nil _ => return some #[]
  | List.cons _ hd tl =>
    let some rest ← extractParamListS tl | return none
    return some (#[hd] ++ rest)
  | _ => return none

elab "summary_resolve_launch_fits" : tactic => withMainContext do
  let mut targets : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``KernelSummary.LaunchFits then
      targets := targets.push d.fvarId
  let hLF := mkIdent `hL_launchFits
  let hLP := mkIdent `hL_params
  let hLp := mkIdent `hL_p
  let hLpInt := mkIdent `hL_pint
  let hLpOr := mkIdent `hL_por
  for fid in targets do
    let g ← getMainGoal
    let g ← g.rename fid `hL_launchFits
    replaceMainGoal [g]
    evalTactic (← `(tactic| dsimp only [KernelSummary.LaunchFits] at $hLF:ident))
    evalTactic (← `(tactic| obtain ⟨_, _, _, _, _, $hLP:ident⟩ := $hLF:ident))
    let elems? ← withMainContext do
      let some dParams := (← getLCtx).findFromUserName? `hL_params | return none
      let tyP ← instantiateMVars dParams.type
      let .forallE _ _ (.forallE _ memTy _ _) _ := tyP | return none
      let memArgs := memTy.getAppArgs
      if memArgs.size < 4 then return none
      extractParamListS memArgs[3]!
    let some elems := elems? | continue
    for elem in elems do
      let elemStx ← withMainContext (Term.exprToSyntax elem)
      evalTactic (← `(tactic| have $hLp:ident := $hLP:ident $elemStx (by decide)))
      let saved ← saveState
      try
        Term.withoutErrToSorry <| evalTactic (← `(tactic|
          have $hLpInt:ident := KernelSummary.LaunchFits.param_int_of_true $hLp:ident (by decide)))
        evalTactic (← `(tactic| clear $hLp:ident))
        evalTactic (← `(tactic| obtain ⟨_, _, _⟩ := $hLpInt:ident))
      catch _ =>
        saved.restore
        evalTactic (← `(tactic| have $hLpOr:ident := KernelSummary.LaunchFits.param_drop_isInt $hLp:ident))
        evalTactic (← `(tactic| clear $hLp:ident))
    evalTactic (← `(tactic| clear $hLP:ident))

elab "summary_prune_param_disj" : tactic => withMainContext do
  let mut orHyps : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (lhs, _) := ty.app2? ``Or | continue
    if (lhs.find? (·.isAppOf ``Summary.ParamFits)).isSome then
      orHyps := orHyps.push d.fvarId
  let hLpInt := mkIdent `hL_pint
  for fid in orHyps do
    withMainContext do
      let lctx ← getLCtx
      let some d := lctx.find? fid | return
      let ty ← instantiateMVars d.type
      let some (lhs, _) := ty.app2? ``Or | return
      let some pf := lhs.find? (·.isAppOf ``Summary.ParamFits) | return
      let pfArgs := pf.getAppArgs
      if pfArgs.size < 3 then return
      let offE := pfArgs[pfArgs.size - 2]!
      let wE := pfArgs[pfArgs.size - 1]!
      for h in lctx do
        if h.isImplementationDetail || h.fvarId == fid then continue
        let hty ← instantiateMVars h.type
        let some (_, hl, hr) := hty.eq? | continue
        if hl.isAppOf ``MemRead.load && (hl.find? (·.isAppOf ``Launch.param)).isSome then
          let hArgs := hl.getAppArgs
          if hArgs.size >= 2 && (← isDefEq hArgs[hArgs.size - 2]! offE) && (← isDefEq hArgs[hArgs.size - 1]! wE) then
            if hr.isAppOfArity ``Option.some 2 && (hr.getArg! 1).isAppOf ``Val.num then
              let g ← getMainGoal
              replaceMainGoal [← g.tryClear fid]
              return
        if hl.isAppOf ``MemRead.intAt? && (hl.find? (·.isAppOf ``Launch.param)).isSome then
          let hArgs := hl.getAppArgs
          if hArgs.size >= 2 && (← isDefEq hArgs[hArgs.size - 2]! offE) && (← isDefEq hArgs[hArgs.size - 1]! wE) then
            if hr.isAppOf ``Option.some then
              let hStx ← Term.exprToSyntax d.toExpr
              let intStx ← Term.exprToSyntax h.toExpr
              let saved ← saveState
              try
                Term.withoutErrToSorry <| evalTactic (← `(tactic|
                  have $hLpInt:ident := Or.resolve_right $hStx (Summary.not_num_of_intAt? $intStx)))
                evalTactic (← `(tactic| obtain ⟨_, _, _⟩ := $hLpInt:ident))
                let g ← getMainGoal
                replaceMainGoal [← g.tryClear fid]
                return
              catch _ => saved.restore

elab "summary_lowered_simp_launch" " [" defs:Lean.Parser.Tactic.simpArg,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => do
  let fits ← nameHypsS (fun ty => pure (ty.isAppOf ``Summary.ParamFits)) "fits"
  let intReads ← fits.mapM fun h => `(Lean.Parser.Tactic.simpArg| Summary.intAt?_param $h)
  let loadReads ← fits.mapM fun h => `(Lean.Parser.Tactic.simpArg| Summary.load_param_of_fits $h)
  let args : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
      ``Lean.Parser.Tactic.simpLemma] "," := .ofElems ((defs.getElems ++ intReads ++ loadReads).map (⟨·.raw⟩))
  evalTactic (← `(tactic| lowered_simp [$args,*] $[$loc]?))

elab "summary_settle_hyps" : tactic => do
  let mark := mkIdent `summary_vc_settled
  evalTactic (← `(tactic| have $mark : True := trivial))

def caseLocationS : TacticM (TSyntax ``Lean.Parser.Tactic.location) := withMainContext do
  let lctx ← getLCtx
  let some mark := lctx.findFromUserName? `summary_vc_settled | `(Lean.Parser.Tactic.location| at *)
  let mut g ← getMainGoal
  let mut names : Array Term := #[]
  for d in lctx do
    if d.isImplementationDetail || d.index ≤ mark.index then continue
    unless ← isProp d.type do continue
    let n := Name.mkSimple s!"case_hyp_{names.size}"
    g ← g.rename d.fvarId n
    names := names.push (mkIdent n)
  replaceMainGoal [g]
  `(Lean.Parser.Tactic.location| at $names* ⊢)

elab "summary_lowered_simp_case" " [" defs:Lean.Parser.Tactic.simpArg,* "]" : tactic => do
  let loc ← caseLocationS
  let args : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
      ``Lean.Parser.Tactic.simpLemma] "," := .ofElems (defs.getElems.map (⟨·.raw⟩))
  evalTactic (← `(tactic| summary_lowered_simp_launch [$args,*] $loc))

partial def conditionAtomOfS (c : Expr) : Expr :=
  match c with
  | .forallE _ a b _ => if b.hasLooseBVars then c else conditionAtomOfS a
  | _ => match c.getAppFn.constName?, c.getAppArgs with
    | some ``Not, #[a] => conditionAtomOfS a
    | some ``And, #[a, _] | some ``Or, #[a, _] | some ``Iff, #[a, _] => conditionAtomOfS a
    | _, _ => c

def openConditionS : TacticM (Option Expr) := withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let found := t.find? fun x =>
    (x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5) && !(x.getArg! 1).hasLooseBVars
  if let some x := found then return some (conditionAtomOfS (x.getArg! 1))
  let branch := t.find? fun x => Id.run do
    let some (a, _) := x.app2? ``Or | return false
    let some (c, _) := a.app2? ``And | return false
    let c := conditionAtomOfS c
    return !c.hasLooseBVars && (c.find? (·.isAppOf ``Summary.paramInt)).isSome
  return branch.map fun x => conditionAtomOfS ((x.getArg! 0).getArg! 0)

partial def splitOpenConditionsS (depth : Nat) : TacticM Unit := do
  if depth = 0 then return
  let some c ← openConditionS | return
  let cS ← withMainContext (Term.exprToSyntax c)
  evalTactic (← `(tactic| by_cases hopen : $cS <;> (try (exfalso; omega)) <;>
    simp only [hopen, ↓reduceIte, ↓reduceDIte, true_implies, false_implies, not_true_eq_false,
      not_false_eq_true, true_and, false_and, and_true, and_false, true_or, false_or, or_true, or_false]))
  let gs ← getGoals
  let mut out := #[]
  for g in gs do
    setGoals [g]
    splitOpenConditionsS (depth - 1)
    out := out ++ (← getGoals)
  setGoals out.toList

elab "summary_split_open_conditions" : tactic => splitOpenConditionsS 6

elab "summary_has_structure" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? fun x => x.isAppOf ``Exists || x.isAppOf ``Spec.Shape.InShape).isSome do
    throwError "summary_has_structure: none"

elab "summary_intro_bounds" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let some (α, _) := t.app2? ``Exists | throwError "summary_intro_bounds: no existential"
  unless ← isProp α do throwError "summary_intro_bounds: not over a proof"
  evalTactic (← `(tactic| (refine ⟨?bound, ?_⟩; case bound => first | omega | (constructor <;> omega))))

elab "summary_case_flags" : tactic => withMainContext do
  let mut hs : Array Ident := #[]
  let mut g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let core := (ty.not?).getD ty
    let some (_, a, b) := core.eq? | continue
    unless (a.find? (·.isAppOf ``Summary.paramInt)).isSome do continue
    unless b.nat?.isSome || b.int?.isSome || b.isAppOfArity ``OfNat.ofNat 3 do continue
    let n := Name.mkSimple s!"flag_{hs.size}"
    g ← g.rename d.fvarId n
    hs := hs.push (mkIdent n)
  replaceMainGoal [g]
  if hs.isEmpty then return
  let lemmas ← hs.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:ident)
  evalTactic (← `(tactic| simp only [$lemmas,*, true_and, false_and, and_true, and_false, true_or, false_or,
    or_true, or_false, not_true_eq_false, not_false_eq_true, exists_eq_left, exists_eq_left', exists_and_left,
    exists_and_right]))

elab "summary_pre_flags" : tactic => withMainContext do
  let mut flags : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let core := (ty.not?).getD ty
    let some (_, a, b) := core.eq? | continue
    unless (a.find? (·.isAppOf ``Summary.paramInt)).isSome do continue
    unless b.nat?.isSome || b.int?.isSome || b.isAppOfArity ``OfNat.ofNat 3 do continue
    flags := flags.push d.fvarId
  for f in flags do
    let g ← getMainGoal
    let flagName := Name.mkSimple "pre_flag"
    let g ← g.rename f flagName
    replaceMainGoal [g]
    let others ← withMainContext do
      let mut hs : Array Ident := #[]
      let mut g ← getMainGoal
      for d in ← getLCtx do
        if d.isImplementationDetail || d.fvarId == f then continue
        unless ← isProp d.type do continue
        unless (d.type.find? (·.isAppOf ``Summary.paramInt)).isSome do continue
        let n := Name.mkSimple s!"flagged_{hs.size}"
        g ← g.rename d.fvarId n
        hs := hs.push (mkIdent n)
      replaceMainGoal [g]
      return hs
    if others.isEmpty then continue
    let flag := mkIdent flagName
    let loc ← `(Lean.Parser.Tactic.location| at $(others.map (⟨·.raw⟩))*)
    try evalTactic (← `(tactic| simp (config := { maxSteps := 4000000 }) only [$flag:ident] $loc)) catch _ => pure ()
    try
      let g ← getMainGoal
      let some d := (← g.withContext getLCtx).findFromUserName? flagName | pure ()
      replaceMainGoal [← g.rename d.fvarId (Name.mkSimple s!"pre_flag_{f.name}")]
    catch _ => pure ()

mutual
partial def natBitBoundS (e : Expr) : Option Nat :=
  match e.nat? with
  | some n => (List.range 65).find? fun k => n < 2 ^ k
  | none =>
    if e.isAppOfArity ``HAnd.hAnd 6 then
      match natBitBoundS (e.getArg! 4), natBitBoundS (e.getArg! 5) with
      | some x, some y => some (min x y)
      | some x, none | none, some x => some x
      | none, none => none
    else if e.isAppOfArity ``Int.toNat 1 then intBitBoundS (e.getArg! 0)
    else none
partial def intBitBoundS (e : Expr) : Option Nat :=
  if e.isAppOfArity ``Nat.cast 3 then natBitBoundS (e.getArg! 2)
  else if e.isAppOfArity ``HMod.hMod 6 then intBitBoundS (e.getArg! 4)
  else match e.int? with
    | some n => if n < 0 then none else (List.range 65).find? fun k => n < 2 ^ k
    | none => none
end

partial def orsInS (e : Expr) (acc : Array (Expr × Expr)) : Array (Expr × Expr) :=
  let acc := if e.isAppOfArity ``HOr.hOr 6 && !e.hasLooseBVars && (e.getArg! 0).isConstOf ``Nat then
    acc.push (e.getArg! 4, e.getArg! 5) else acc
  match e with
  | .app f a => orsInS a (orsInS f acc)
  | .lam _ t b _ | .forallE _ t b _ => orsInS b (orsInS t acc)
  | .letE _ t v b _ => orsInS b (orsInS v (orsInS t acc))
  | .mdata _ b | .proj _ _ b => orsInS b acc
  | _ => acc

elab "summary_or_disjoint" : tactic => withMainContext do
  let found := orsInS (← instantiateMVars (← getMainTarget)) #[]
  for (a, b) in found do
    let some k := natBitBoundS b | continue
    let aS ← Term.exprToSyntax a
    let bS ← Term.exprToSyntax b
    let kS := Syntax.mkNumLit (toString k)
    try
      Term.withoutErrToSorry <| evalTactic (← `(tactic|
        rw [or_eq_add_of_dvd (a := $aS) (b := $bS) $kS (by omega) (by omega)]))
    catch _ => pure ()

def finLocalsS : TacticM (Array LocalDecl) := withMainContext do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let ty ← whnfR (← instantiateMVars d.type)
    return if ty.isAppOfArity ``Fin 1 then acc.push d else acc

partial def identifyIndicesS : TacticM Unit := withMainContext do
  let fins ← finLocalsS
  for i in [0:fins.size] do
    for j in [i + 1:fins.size] do
      let (a, b) := (fins[i]!, fins[j]!)
      unless ← isDefEq a.type b.type do continue
      let saved ← saveState
      try
        let aS ← Term.exprToSyntax a.toExpr
        let bS ← Term.exprToSyntax b.toExpr
        Term.withoutErrToSorry <|
          evalTactic (← `(tactic| (have hsame : $aS = $bS := Fin.ext (by omega); subst hsame)))
        if (← finLocalsS).size < fins.size then return ← identifyIndicesS
        saved.restore
        return
      catch _ => saved.restore

/-- A proof of `ty` by `tac`, run on a goal of its own; `none`, the state restored and nothing logged, when `tac`
fails or leaves goals (a `have … := by tac` under `try` can still log its error). -/
def proveSideS (ty : Expr) (tac : TSyntax `tactic) : TacticM (Option Expr) := do
  let saved ← saveState
  try
    let m ← mkFreshExprMVar ty .syntheticOpaque
    let gs ← evalTacticAt tac m.mvarId!
    if gs.isEmpty then return some (← instantiateMVars m)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- The closed `Fin` offset terms of `e` (`Fin.castAdd`, `Fin.addNat`, …): how a spec's `split` indexes its parts,
and `cat` its parts' elements (`Fin.castLT`, `Fin.mk`: `fin_append_apply`). -/
partial def finOffsetTermsS (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let heads := #[``Fin.castAdd, ``Fin.addNat, ``Fin.natAdd, ``Fin.castLE, ``Fin.cast, ``Fin.castSucc, ``Fin.castLT,
    ``Fin.mk]
  let acc := if e.getAppFn.isConst && heads.contains e.getAppFn.constName! && !e.hasLooseBVars &&
      !acc.contains e then acc.push e else acc
  match e with
  | .app f a => finOffsetTermsS a (finOffsetTermsS f acc)
  | .lam _ t b _ | .forallE _ t b _ => finOffsetTermsS b (finOffsetTermsS t acc)
  | .letE _ t v b _ => finOffsetTermsS b (finOffsetTermsS v (finOffsetTermsS t acc))
  | .mdata _ b | .proj _ _ b => finOffsetTermsS b acc
  | _ => acc

/-- Substitute each `Fin` local equal in value to one of the goal's offset index terms (`Fin.ext`, `omega`) by that
term, as `identifyIndicesS` does for two locals. -/
partial def identifyOffsetIndicesS : TacticM Unit := withMainContext do
  let fins ← finLocalsS
  let terms := finOffsetTermsS (← instantiateMVars (← getMainTarget))
  for x in fins do
    for e in terms do
      if e.containsFVar x.fvarId then continue
      unless ← isDefEq x.type (← inferType e) do continue
      let some p ← proveSideS (← mkEq x.toExpr e) (← `(tactic| (
          apply Fin.ext
          set_option linter.unusedSimpArgs false in
          simp only [Fin.val_castAdd, Fin.val_addNat, Fin.val_natAdd, Fin.val_castLE, Fin.val_cast,
            Fin.val_castSucc, Fin.val_castLT, Fin.val_mk]
          omega))) | continue
      let saved ← saveState
      try
        let g ← (← getMainGoal).assert (← mkFreshUserName `hsame) (← mkEq x.toExpr e) p
        let (h, g) ← g.intro1P
        replaceMainGoal [← subst g h]
        return ← identifyOffsetIndicesS
      catch _ => saved.restore

elab "summary_identify_indices" : tactic => do
  identifyIndicesS
  identifyOffsetIndicesS

elab "summary_int_facts_norm" : tactic => do
  let facts : Array Term := (← nameHypsS isIntPropS "int_fact").map (⟨·.raw⟩)
  let loc ← `(Lean.Parser.Tactic.location| at $facts* ⊢)
  evalTactic (← `(tactic| try simp (disch := omega) only [Int.emod_eq_of_lt, Nat.mod_eq_of_lt,
    Int.tmod_eq_emod_of_nonneg, Int.tdiv_eq_ediv_of_nonneg, max_eq_left, max_eq_right, min_eq_left,
    min_eq_right] $loc))

elab "summary_dvd_witnesses" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let_expr Dvd.dvd _ _ k _ := ← instantiateMVars d.type | continue
    unless k.nat?.isSome || k.int?.isSome do continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| (obtain ⟨_, hq⟩ := $h; try rw [hq])))

elab "summary_toSigned_dvd_witnesses" : tactic => withMainContext do
  let mut hypsLit : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let_expr Dvd.dvd _ _ k _ := ty | continue
    if k.nat?.isSome || k.int?.isSome then
      hypsLit := hypsLit.push d.toExpr
  for h in hypsLit do
    if (← getGoals).isEmpty then return
    let hStx ← Term.exprToSyntax h
    evalTactic (← `(tactic| (
      try (obtain ⟨_, hq⟩ := dvd_toSigned_of_dvd (w := .w32) (by decide) $hStx; rw [hq])
      try (obtain ⟨_, hq⟩ := dvd_toSigned_of_dvd (w := .w64) (by decide) $hStx; rw [hq])
      try (obtain ⟨_, hq⟩ := dvd_toSigned_of_dvd (w := .w16) (by decide) $hStx; rw [hq])
      try (obtain ⟨_, hq⟩ := $hStx; rw [hq]))))

elab "summary_signed_norm" : tactic => do
  let hs ← nameHypsS (fun ty => do
    return (ty.find? (·.isConstOf ``Spec.Lowering.signedBits)).isSome && (← isIntPropS ty)) "signed"
  if hs.isEmpty then return
  let loc ← `(Lean.Parser.Tactic.location| at $(hs.map (⟨·.raw⟩))*)
  evalTactic (← `(tactic| simp (config := { maxSteps := 4000000 }) (disch := omega) only
    [signedBits_w32_eq_natCast, natCast_eq_signedBits_w32, signedBits_w64_eq_natCast,
      signedBits_w32_pos, dvd_signedBits_w32, dvd_signedBits_w64] $loc))

elab "summary_int_shrink_case" : tactic => do
  let loc ← caseLocationS
  evalTactic (← `(tactic| simp (config := { maxSteps := 4000000 }) (disch := omega) only
    [toSigned_w8_of_lt, toSigned_w16_of_lt, toSigned_w32_of_lt, toSigned_w64_of_lt,
     signedBits_w32_of_lt, signedBits_w64_of_lt, reduceAndMaskS, max_eq_left, max_eq_right] $loc))

elab "summary_close_pos_eq_zero" : tactic => withMainContext do
  let zeroR ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (α, lhs, rhs) := ty.eq? then
      if α.isConstOf ``Real then
        let checkSide (e zeroSide : Expr) (symm : Bool) : TacticM Bool := do
          try
            if !(← isDefEq zeroSide zeroR) then return false
            let hposTy ← mkAppM ``LT.lt #[zeroR, e]
            let mvar ← mkFreshExprMVar hposTy
            let ([], _) ← runTactic mvar.mvarId! (← `(tactic| positivity)) | return false
            let hne ← mkAppM ``ne_of_gt #[← instantiateMVars mvar]
            let heq ← if symm then mkEqSymm ldecl.toExpr else pure ldecl.toExpr
            let hfalse := mkApp hne heq
            let g ← getMainGoal
            g.assign (← mkAppOptM ``False.elim #[← g.getType, hfalse])
            return true
          catch _ => return false
        if (← checkSide lhs rhs false) || (← checkSide rhs lhs true) then
          return
  throwError "summary_close_pos_eq_zero: no positive-real zero equality hypothesis found"

elab "summary_read_values" : tactic => withMainContext do
  let mut cellFns : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isArrow && ty.bindingDomain!.isConstOf ``Nat then
      let cod := ty.bindingBody!
      if cod.isAppOf ``Option || (cod.isArrow && cod.bindingDomain!.isConstOf ``Nat &&
          cod.bindingBody!.isAppOf ``Option) then
        cellFns := cellFns.push d.fvarId
  let isCell (e : Expr) : Bool := e.isApp && e.getAppFn.isFVar && cellFns.contains e.getAppFn.fvarId!
  let facts : Array Term := (← nameHypsS (fun ty => return (ty.find? fun e =>
      ((e.isAppOf ``getElem? || e.isAppOf ``GetElem?.getElem?) &&
        (e.getArg? 5 |>.map (·.isAppOf ``List.cons) |>.getD false)) || isCell e).isSome)
    "read_value").map (⟨·.raw⟩)
  if facts.isEmpty then throwError "summary_read_values: no run of reads"
  let split (facts : Array Term) : TacticM Unit := do
    let loc ← `(Lean.Parser.Tactic.location| at $facts*)
    evalTactic (← `(tactic| (
      try simp only [forall_le_one_iff, forall_le_three_iff, Summary.forall_lt_one_iff,
        Summary.forall_lt_two_iff, Summary.forall_lt_three_iff, Summary.forall_lt_four_iff,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, Option.some.injEq, forall_eq', forall_eq,
        List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append,
        List.cons_append, Spec.Lowering.bind_decode_float_real, Spec.Lowering.bind_decode_float_int, false_and,
        exists_false, or_false] $loc
      try casesm* _ ∧ _, ∃ _, _
      try subst_vars)))
  split facts
  let facts' : Array Term ← withMainContext do
    return (← nameHypsS (fun ty => return (ty.find? isCell).isSome) "read_value").map (⟨·.raw⟩)
  unless facts'.isEmpty do split facts'
  let cellEqs : Array Term ← withMainContext do
    let ids ← nameHypsS (fun ty => return match ty.eq? with
      | some (_, l, _) => isCell l
      | none => false) "cell_value"
    return ids.map (⟨·.raw⟩)
  unless cellEqs.isEmpty do
    let lemmas ← cellEqs.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:term)
    evalTactic (← `(tactic| simp only [$lemmas,*]))

elab "summary_rewrite_cell_values" : tactic => withMainContext do
  let mut cell1Fns : Array FVarId := #[]
  let mut cell2Fns : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isArrow && ty.bindingDomain!.isConstOf ``Nat then
      let cod := ty.bindingBody!
      if cod.isAppOf ``Option then
        cell1Fns := cell1Fns.push d.fvarId
      else if cod.isArrow && cod.bindingDomain!.isConstOf ``Nat &&
          cod.bindingBody!.isAppOf ``Option then
        cell2Fns := cell2Fns.push d.fvarId
  if cell1Fns.isEmpty && cell2Fns.isEmpty then return
  let mut thms1 : SimpTheorems := {}
  let mut thms2 : SimpTheorems := {}
  let mut c1 := 0
  let mut c2 := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, lhs, _) := ty.eq? then
      if lhs.isApp && lhs.getAppFn.isFVar then
        let fnId := lhs.getAppFn.fvarId!
        if cell1Fns.contains fnId then
          thms1 ← thms1.add (.fvar d.fvarId) #[] d.toExpr
          c1 := c1 + 1
        else if cell2Fns.contains fnId then
          thms2 ← thms2.add (.fvar d.fvarId) #[] d.toExpr
          c2 := c2 + 1
  let congr ← getSimpCongrTheorems
  if c1 > 0 then
    let ctx1 ← Simp.mkContext (config := { maxSteps := 4000000 }) (simpTheorems := #[thms1])
      (congrTheorems := congr)
    match (← simpTarget (← getMainGoal) ctx1).1 with
    | none => replaceMainGoal []; return
    | some g' => replaceMainGoal [g']
  if c2 > 0 then
    let ctx2 ← Simp.mkContext (config := { maxSteps := 4000000 }) (simpTheorems := #[thms2])
      (congrTheorems := congr)
    match (← simpTarget (← getMainGoal) ctx2).1 with
    | none => replaceMainGoal []; return
    | some g' => replaceMainGoal [g']

elab "summary_rewrite_loads" : tactic => do
  let hs ← nameHypsS (fun ty => pure <| match ty.eq? with
    | some (_, l, _) => l.isAppOf ``MemRead.load
    | none => false) "load"
  if hs.isEmpty then return
  let lemmas ← hs.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:ident)
  evalTactic (← `(tactic| simp (disch := omega) only [$lemmas,*, ite_of_cond, Option.bind_some]))

elab "summary_split_option_inputs" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut targets : Array Expr := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let findOpt (e : Expr) : Option Expr :=
      let rec go (e : Expr) : Option Expr :=
        match e with
        | .app (.app (.const ``Option.isSome _) _) opt => some opt
        | .app f a => go f <|> go a
        | _ => none
      go e
    if let some opt := findOpt ty then
      if !targets.any (· == opt) then
        targets := targets.push opt
  if targets.isEmpty then return
  for opt in targets do
    let goals ← getGoals
    let mut nextGoals : List MVarId := []
    for g in goals do
      let gs ← g.withContext do
        try
          let hname ← mkFreshUserName `hopt
          let optStx ← Term.exprToSyntax opt
          let (rem, _) ← runTactic g (← `(tactic| (
            rcases $(mkIdent hname):ident : $optStx with _ | _ <;> first
              | (simp [$(mkIdent hname):ident] at *; done)
              | (try casesm* _ ∧ _
                 try subst_vars
                 try simp only [$(mkIdent hname):ident, Option.entries, Spec.HasEntries.entriesOf,
                   Option.map_some, id_eq] at *
                 try simp only [srcValue_some_real, srcValue_some_real_poly, same_bind_decode_float_iff] at *))))
          pure rem
        catch _ => pure [g]
      nextGoals := nextGoals ++ gs
    setGoals nextGoals

end MetaHelpers

/-! ## 3. Top-Level Zero-SMT Tactics (`summary_vc`, `summary_structural_vc`, `summary_final_values`) -/

syntax "summary_post_eval" "[" Lean.Parser.Tactic.simpArg,* "]" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| summary_post_eval [$extra,*] $[$loc]?) => `(tactic| simp (config := { decide := true, maxSteps := 4000000 }) [
      Summary.ViewElem.indicesAt, Summary.WriteSummary.writerAt,
      SymTerm.holdsIn, Summary.HoldsIn, SymTerm.evalIntS, Summary.evalInt, SymTerm.evalVal,
      Summary.threadEnv, Summary.launchEnv, Launch.sreg, Summary.atIndices,
      Fn1.isData, Fn2.isData, Fn3.isData, Fn1.eval, ↓fn2_eval_add, ↓fn2_eval_sub, ↓fn2_eval_mulLo,
      Fn2.eval, Fn3.eval, IBin.eval, Cmp.eval, bitsOf, ITy.read,
      fn1_evalVal_initCell, fn2_evalVal_ibin, fn2_evalVal_shl, fn2_evalVal_shr,
      fn2_evalVal_mulWide, fn2_evalVal_setp, fn2_evalVal_pbin, fn2_evalVal_pack, fn2_evalVal_addx2,
      fn1_evalVal_iun, fn1_evalVal_popc, fn1_evalVal_cvt, fn1_evalVal_lo, fn1_evalVal_hi, fn1_evalVal_pnot,
      fn3_evalVal_bfe, fn3_evalVal_madLo, fn3_evalVal_madWide, fn3_evalVal_prmt,
      Width.dbl, Width.bits, Width.bytes, List.length_eq_one_iff, List.length_eq_two, List.lookup,
      var_beq_eq_decide, Var.sreg.injEq, Val.int.injEq, exists_prop,
      Spec.Shape.Index.toInts, Summary.bumpLast, Summary.runPos,
      Val.elemOf, Summary.valElementOf_one, Summary.valElementOf_pair, Summary.valOfElements,
      Summary.widthOfBytes,
      Summary.forall_lt_one_iff, Summary.forall_lt_two_iff, Summary.forall_lt_three_iff, Summary.forall_lt_four_iff, forall_lt_eight_iff,
      forall_le_zero_iff, forall_le_one_iff, forall_le_three_iff, forall_le_seven_iff,
      Option.bind_id_eq_join, Option.join_some,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.bind_some, Option.bind_eq_bind,
      Summary.replaceReads, Summary.readPlace, List.findIdx?_cons, List.findIdx?_nil,
      Summary.readEnv,
      List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, $extra,*] $[$loc]?)

open Lean Elab Tactic in
elab "summary_post_eval_case" : tactic => do
  let loc ← caseLocationS
  let fits ← nameHypsS (fun ty => pure (ty.isAppOf ``Summary.ParamFits)) "pe_fits"
  let fitReads ← fits.mapM fun h => `(Lean.Parser.Tactic.simpArg| Summary.load_param_of_fits $h)
  let numParams ← nameHypsS (fun ty => do
    let some (_, lhs, rhs) := ty.eq? | return false
    unless lhs.isAppOf ``MemRead.load && (lhs.find? (·.isAppOf ``Launch.param)).isSome do return false
    return rhs.isAppOfArity ``Option.some 2 && (rhs.getArg! 1).isAppOf ``Val.num) "pe_fparam"
  let numArgs ← numParams.mapM fun h => `(Lean.Parser.Tactic.simpArg| $h:ident)
  let extra : Syntax.TSepArray [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
      ``Lean.Parser.Tactic.simpLemma] "," := .ofElems ((fitReads ++ numArgs).map (⟨·.raw⟩))
  evalTactic (← `(tactic| summary_post_eval [$extra,*] $loc))

macro "summary_int_norm" : tactic => `(tactic| (
  try simp only [emod_mul_emod, mul_emod_emod, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod,
    signedBits_eq_toSigned, reduceAndMaskS, Nat.reduceSub, Nat.reducePow, Int.reducePow] at *
  summary_int_facts_norm))

syntax "summary_vc_prep" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| summary_vc_prep [$defs,*]) => `(tactic| (
    try summary_reduce_list_getElem
    dsimp only [KernelSummary.WritesLand, KernelSummary.ReadsLand, KernelSummary.OutputPlaces,
      KernelSummary.ElementsWritten, KernelSummary.OneWriter, KernelSummary.FinalValues,
      KernelSummary.WritesLandAt, KernelSummary.ReadsLandAt, KernelSummary.FinalValuesAt,
      KernelSummary.WriteLands, KernelSummary.WriteReadsLand, KernelSummary.OneWriterWith,
      KernelSummary.WriteValues, KernelSummary.OneWriterElems, KernelSummary.OneWriterPadding,
      KernelSummary.RunsOverPadding, KernelSummary.FinalValuesOverAt, KernelSummary.WriteValuesOver,
      ReadOfWriteLands, WriteSummary.reads,
      List.getElem_cons_zero, List.getElem_cons_succ, MemSpec.HasViewForms, Summary.ViewForms,
      MemSpec.of, MemSpec.Specialized, DivisibleAt,
      Tolerance.MetByEqual, Tolerance.elementMetByEqual, Option.all, TypeRanges,
      Spec.TensorLayout.InTypeRange, Spec.TensorLayout.hasBuffer, Spec.TensorLayout.withBuffer,
      $defs,*]
    try summary_intro_until_pre
    try summary_resolve_launch_fits
    try dsimp only [KernelSummary.LaunchFits] at *
    try simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at *
    try casesm* _ ∧ _
    try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.forall_mem_cons,
      IsEmpty.forall_iff, implies_true, and_true, Summary.forall_lt_one_iff, Summary.forall_lt_two_iff, Summary.forall_lt_three_iff,
      Summary.forall_lt_four_iff, forall_lt_eight_iff, forall_le_zero_iff, forall_le_one_iff,
      forall_le_three_iff, forall_le_seven_iff]
    try summary_lowered_simp_launch [$defs,*] at *
    try casesm* _ ∧ _
    try summary_prune_param_disj
    try summary_pre_flags
    try summary_lowered_simp_launch [$defs,*] at *
    try casesm* _ ∧ _
    try summary_signed_norm
    try casesm* _ ∧ _
    try subst_vars
    all_goals (try summary_settle_hyps)
    iterate 2 (all_goals (try and_intros); all_goals (try intros))
    all_goals (
      try simp only [Summary.InGrid] at *
      try casesm* _ ∧ _
      iterate 2 (
        try summary_lowered_simp_case [$defs,*]
        try casesm* _ ∧ _
        try subst_vars)
      iterate 3 (
        try summary_post_eval_case
        try casesm* ∃ _, _, _ ∧ _
        try subst_vars)
      try summary_int_shrink_case
      try summary_or_disjoint
      try (summary_split_open_conditions <;> iterate 2 (
        try summary_post_eval_case
        try summary_int_shrink_case
        try casesm* ∃ _, _, _ ∧ _
        try subst_vars))
      try summary_lowered_simp_case [$defs,*]
      try summary_case_flags
      try and_intros)
    all_goals (
      try intros
      try summary_cases_indices
      try simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_imp, and_true, dim3_eq_iff] at *
      try and_intros)
    all_goals (
      try summary_lowered_simp_case [$defs,*]
      try summary_int_shrink_case
      try summary_case_flags
      try simp only [and_assoc, exists_eq_left', exists_eq_left, exists_and_left, exists_and_right]
      try summary_int_index_facts
      try (repeat summary_intro_bounds)
      try and_intros)
    all_goals (try (
      summary_has_structure
      try summary_lowered_simp_case [$defs,*]
      try summary_int_shrink_case
      try summary_case_flags
      try simp only [and_assoc, exists_eq_left', exists_eq_left, exists_and_left, exists_and_right]
      try summary_int_index_facts
      try (repeat summary_intro_bounds)
      try and_intros))
    all_goals (try (
      summary_has_structure
      intros
      try simp only [SrcType.float.injEq, exists_eq_left', exists_eq_left, Option.some.injEq,
        Spec.Lowering.regWidth_bf16, Spec.Lowering.regWidth_fp16, Spec.Lowering.regWidth_fp32,
        Spec.Lowering.regWidth_e4m3fn, Spec.Lowering.regWidth_e5m2]
      try subst_vars
      try summary_lowered_simp_case [$defs,*]
      try summary_int_shrink_case
      try simp only [and_assoc, exists_eq_left', exists_eq_left, exists_and_left, exists_and_right, Width.bytes]
      try and_intros))
    all_goals (try (
      summary_reduce_list_getElem
      simp only [Option.some.injEq, exists_eq_left', exists_eq_left, exists_and_left, exists_and_right]
      try summary_lowered_simp_case [$defs,*]
      try summary_int_shrink_case
      try summary_case_flags
      try and_intros
      all_goals (
        try intros
        try summary_cases_indices
        try simp only [Spec.Shape.Index.toInts, List.cons.injEq, and_imp, and_true, dim3_eq_iff] at *
        try summary_lowered_simp_case [$defs,*]
        try summary_int_shrink_case
        try simp only [and_assoc, exists_eq_left', exists_eq_left, exists_and_left, exists_and_right]
        try summary_int_index_facts
        try (repeat summary_intro_bounds)
        try and_intros
        all_goals (try (
          summary_has_structure
          try intros
          try simp only [SrcType.float.injEq, exists_eq_left', exists_eq_left, Option.some.injEq,
            Spec.Lowering.regWidth_bf16, Spec.Lowering.regWidth_fp16, Spec.Lowering.regWidth_fp32,
            Spec.Lowering.regWidth_e4m3fn, Spec.Lowering.regWidth_e5m2]
          try subst_vars
          try summary_lowered_simp_case [$defs,*]
          try summary_int_shrink_case
          try simp only [and_assoc, exists_eq_left', exists_eq_left, exists_and_left, exists_and_right, Width.bytes]
          try and_intros)))))))

/-- Zero-SMT closer for `HasViewForms`, `OutputPlaces`, and `OneWriter` branches. -/
syntax "summary_vc" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| summary_vc [$defs,*]) => `(tactic| (
    summary_vc_prep [$defs,*]
    all_goals first
      | omega
      | (summary_int_norm
         all_goals (try and_intros)
         all_goals first | omega | grind | (summary_dvd_witnesses; ring_nf; omega) | grind (splits := 40))))

/-- Zero-SMT closer for `WritesLandAt`, `ReadsLandAt`, and `ElementsWritten`. -/
syntax "summary_structural_vc" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| summary_structural_vc [$defs,*]) => `(tactic| (
    try (
      summary_reduce_list_getElem
      apply readsLandAt_of_reads
      dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      repeat' constructor)
    all_goals (
      summary_vc_prep [$defs,*]
      all_goals (
        try simp (config := { decide := true, maxSteps := 4000000 }) only [
          fn2_evalVal_zbin, fn2_evalVal_zcmp, ZBin.evalInt, ZTy.holds,
          Option.bind_some, Option.map_some, ↓reduceIte, Bool.and_self,
          Spec.Lowering.srcValue_real, SrcValue.real.injEq, exists_eq, exists_eq'] at *
        try summary_post_eval_case
        try casesm* ∃ _, _, _ ∧ _
        try subst_vars
        try summary_int_norm
        try subst_const_hyps
        try simp only [Nat.cast_zero, zero_mul, mul_zero, Int.zero_emod, Int.toNat_zero, Nat.zero_or,
          zero_add, add_zero, Int.ofNat_eq_natCast, Int.toNat_natCast, int_natCast_mul_toNat] at *
        try simp (disch := ((try simp only [Width.bits, Nat.reduceSub, Int.reducePow]); omega)) only [
          toSigned_eq_self, Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg] at *
        try summary_int_norm
        first
        | done
        | omega
        | grind
        | (summary_toSigned_dvd_witnesses
           try ring_nf
           try simp only [emod_mul_emod, mul_emod_emod, Int.emod_add_emod, Int.add_emod_emod]
           try omega
           try grind
           done)
        | (summary_split_option_inputs
           all_goals (
             try simp only [srcValue_some_real_poly, Spec.Lowering.srcValue_real, Option.some.injEq,
               SrcValue.real.injEq, exists_eq, exists_eq']
             try omega
             done))))))

macro "summary_eval_val_step" : tactic => `(tactic| (
  try simp (config := { maxSteps := 4000000 }) (disch := decide) only [
    Fn2.evalVal_fbin_nosat, Fn2.evalVal_fbin_packed, Fn1.evalVal_fun1, Fn1.evalVal_fun1_packed,
    Fn3.evalVal_ffma, Fn3.evalVal_ffma_packed, Fn1.evalVal_cvtData_flt_nosat,
    Fn2.evalVal_cvtPack, fn1_evalVal_hi_pair, fn1_evalVal_lo_pair,
    ↓fp_scalar_int_zero, fpScalarIntLit, fp_scalar_num_eq, FP.ofVal_num_self,
    FTy.fmt, FTy.width,
    fp_bin_add_coe, fp_bin_sub_coe, fp_bin_mul_coe, fp_bin_div_coe, fp_bin_min_coe, fp_bin_max_coe,
    fp_fma_coe, fp_un_neg_coe, fp_un_abs_coe, fp_un_ex2_coe, fp_un_exp_coe, fp_un_rcp_coe,
    fp_un_sqrt_coe, fp_un_rsqrt_coe, fp_un_tanh_coe, fp_un_log_coe, fp_un_lg2_coe,
    Spec.Transcendental.exp, Spec.Transcendental.tanh, Spec.Transcendental.log, Spec.Transcendental.sqrt,
    one_add_exp_eq_zero_iff, exp_add_one_eq_zero_iff,
    Option.bind_some, Option.map_some, Bool.false_eq_true, ↓reduceIte]
  try simp only [Option.map_some, Option.some.injEq, exists_eq_left']
  try simp only [Val.elemOf, Summary.valElementOf_pair]
  try split_ifs
  all_goals first | (exfalso; omega) | summary_close_pos_eq_zero | skip))

syntax "summary_value_vc" ("[" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| summary_value_vc) => `(tactic| summary_value_vc [])
  | `(tactic| summary_value_vc [$defs,*]) => `(tactic| (
    try casesm* _ ∧ _
    try subst_vars
    try simp only [srcValue_some_real, same_bind_decode_float_iff] at *
    try summary_read_values
    try summary_rewrite_cell_values
    try summary_rewrite_loads
    try dsimp only [Summary.valOfElements]
    try dsimp only
    summary_eval_val_step
    all_goals summary_eval_val_step
    all_goals (
      try refine ⟨_, rfl, Or.inl ?_⟩
      try simp only [Option.map_some, Option.some.injEq, exists_eq_left', exists_eq_right', SrcType.decode, ↓reduceIte,
        eq_self, ite_true, Option.bind_some, SrcValue.toReal?, Spec.Lowering.withBot_coe_eq_some, SrcValue.Same,
        SrcValue.real.injEq, WithBot.coe_inj, WithTop.coe_inj, reduceCtorEq, false_and, exists_false, or_false,
        Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, Pi.inv_apply,
        Pi.one_apply, Pi.ofNat_apply, Spec.withScalarLeft, Spec.withScalarRight, Spec.Tensor.expand,
        Spec.Transcendental.exp, Spec.Transcendental.tanh, Spec.Transcendental.log, Spec.Transcendental.sqrt,
        $defs,*]
      try simp only [Summary.bumpLast, List.cons.injEq, and_true] at *
      try casesm* _ ∧ _
      try summary_int_norm
      try subst_const_hyps
      try simp only [Nat.cast_zero, zero_mul, mul_zero, Int.zero_emod, Int.toNat_zero, Nat.zero_or,
        Option.getD_none, Option.getD_some, List.getLast?_cons, List.getLast?_nil, zero_add, add_zero,
        Int.ofNat_eq_natCast, Int.toNat_natCast, int_natCast_mul_toNat] at *
      try summary_int_norm
      -- (a `Tensor.cat`'s element: the part its index falls in, the other part's case closed by `omega`)
      try (simp only [fin_append_apply]
           split_ifs
           all_goals (try (exfalso; omega))
           all_goals (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply,
             Pi.inv_apply, Pi.pow_apply, Pi.one_apply, Pi.ofNat_apply, Fin.castAdd_castLT]))
      try summary_identify_indices
      try simp only [add_zero, zero_add, neg_mul, mul_neg, one_div,
        ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.coe_one, ← WithTop.coe_one,
        ← WithBot.coe_mul, ← WithTop.coe_mul, ← WithBot.coe_add, ← WithTop.coe_add,
        ← WithBot.coe_max, ← WithTop.coe_max, ← WithBot.coe_min, ← WithTop.coe_min,
        ← WithBot.coe_pow, ← WithTop.coe_pow, ← WithBot.coe_ofNat, ← WithTop.coe_ofNat,
        WithBot.coe_inj, WithTop.coe_inj,
        -- (the spec's subtraction and negation in `WithTop 𝕜` are its `LinearOrderedAddCommGroup`'s: `1 - sigmoid z`)
        ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      try (first
        | rfl
        | (try field_simp; ring)
        | recon_close_real))))

/-- Zero-SMT `FinalValuesAt` discharger at `𝕜 = ℝ` for `KernelSummary`. -/
syntax "summary_final_values" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| summary_final_values [$defs,*]) => `(tactic| (
    apply KernelSummary.finalValuesAt_of_over _ _ (by decide)
    summary_vc_prep [$defs,*]
    all_goals first
      | omega
      | (try casesm* _ ∧ _
         try subst_vars
         try summary_split_option_inputs
         all_goals summary_value_vc [$defs,*])))

end PtxSem.Symbolic.Reconstruct.SummaryTactic
