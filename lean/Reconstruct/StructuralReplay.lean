import Reconstruct.StructuralCert

/-!
# General Structural Certificate DAG-Replay Core (`Reconstruct.StructuralReplay`)

Kernel-independent, zero-`Check`, zero-SMT `ProofCore` evaluation and modular-ring replay lemmas
for `Reconstruct.StructuralCert.StructuralSummary`.

Provides:
1. **Modular Ring Homomorphism (`EvalMod w env M t v`)**:
   `evalInt env M t = some (v % 2 ^ w)`. Every `w`-bit PTX ring instruction (`add`, `sub`, `mulLo`,
   `madLo`, `neg`, `shl`, `cvt`, `mulWide`, `madWide`, `selp`) composes unconditionally with zero
   intermediate range obligations, collapsing arbitrarily deep 32-bit/64-bit address DAGs in
   O(|DAG|) linear time directly to `evalInt env M addr = some (poly % 2 ^ 64)`.
2. **Complete Uniform `evalInt` / `HoldsIn` Replay Rules**:
   Exact integer & predicate evaluation rules for all PTX integer, shift, bit-mask, comparison,
   `zbin`/`zcmp`, `selp`, `initCell`, and `cutValue` operations (and `FastDivmod` quotient theorem).
3. **Uniform `evalIntRV` / `EvalModRV` Replay Rules**:
   Mirroring (1)–(2) for `RunVal` summaries (`initShared`, `fsetp`, `tripsOf`, `specElem`, `carried`).
4. **Compact Structural Goal Combinators**:
   `indicesAt` list builders, `HoldsIn` conjunction/negation/disjunction destructors, and
   `WriteEventLands` / `ReadEventLands` / `OneWriter` discharge helpers.

Lives strictly inside `ProofCore` (zero `Check.*`, zero SMT, zero `sorryAx`, zero `native_decide`).
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.StructuralReplay

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert

/-! ## 1. Pure Integer, Signed-Conversion, Bit-Mask, and FastDivmod Arithmetic -/

theorem toSigned_emod_eq_self {w : Width} {x : ℤ}
    (hlo : -(2 ^ (w.bits - 1) : ℤ) ≤ x) (hhi : x < 2 ^ (w.bits - 1)) :
    toSigned w (x % 2 ^ w.bits) = x := by
  unfold toSigned
  have hpow : (2 : ℤ) ^ w.bits = 2 * 2 ^ (w.bits - 1) := by
    cases w <;> decide
  by_cases hx : 0 ≤ x
  · have hmod : x % 2 ^ w.bits = x := Int.emod_eq_of_lt hx (by omega)
    rw [hmod]
    split_ifs <;> omega
  · have hmod : x % 2 ^ w.bits = x + 2 ^ w.bits := by
      have h1 : (x + 2 ^ w.bits) % 2 ^ w.bits = x + 2 ^ w.bits :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod_right] at h1
      exact h1
    rw [hmod]
    split_ifs <;> omega

theorem toSigned_w32_emod_eq_self {x : ℤ}
    (hlo : -(2 ^ 31 : ℤ) ≤ x) (hhi : x < 2 ^ 31) :
    toSigned .w32 (x % 2 ^ 32) = x :=
  toSigned_emod_eq_self (w := .w32) hlo hhi

theorem toSigned_w64_emod_eq_self {x : ℤ}
    (hlo : -(2 ^ 63 : ℤ) ≤ x) (hhi : x < 2 ^ 63) :
    toSigned .w64 (x % 2 ^ 64) = x :=
  toSigned_emod_eq_self (w := .w64) hlo hhi

theorem toSigned_emod_bits (w : Width) (z : ℤ) :
    toSigned w (z % 2 ^ w.bits) % 2 ^ w.bits = z % 2 ^ w.bits := by
  rw [toSigned_emod, Int.emod_emod]

theorem itype_read_emod (t : ITy) (z : ℤ) :
    t.read z % 2 ^ t.width.bits = z % 2 ^ t.width.bits := by
  unfold ITy.read
  split_ifs
  · exact toSigned_emod t.width z
  · rfl

theorem itype_read_nonneg {t : ITy} {z : ℤ}
    (hlo : -(2 ^ (t.width.bits - 1) : ℤ) ≤ z) (hhi : z < 2 ^ (t.width.bits - 1)) :
    t.read (z % 2 ^ t.width.bits) = if t.basic = .s then z else z % 2 ^ t.width.bits := by
  unfold ITy.read
  split_ifs
  · exact toSigned_emod_eq_self hlo hhi
  · rfl

theorem itype_read_of_range {t : ITy} {z : ℤ}
    (h0 : 0 ≤ z) (hlt : z < 2 ^ (t.width.bits - 1)) :
    t.read z = z := by
  unfold ITy.read
  split_ifs
  · exact toSigned_eq_self h0 hlt
  · rfl

theorem int_natCast_and_pow2_sub_one (x : ℤ) (k : Nat) :
    ((x.toNat &&& (2 ^ k - 1) : ℕ) : ℤ) = (x.toNat : ℤ) % 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  push_cast
  rfl

theorem int_and_lowMask_eq_emod {x : ℤ} {w k : Nat}
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ w) (hk : k ≤ w) :
    ((x.toNat &&& ((2 ^ k - 1 : ℤ).toNat) : ℕ) : ℤ) = x % 2 ^ k := by
  have hp : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h1 : (2 ^ k - 1 : ℤ).toNat = 2 ^ k - 1 := by
    rw [show (2 ^ k - 1 : ℤ) = ((2 ^ k - 1 : ℕ) : ℤ) by rw [Nat.cast_sub hp]; push_cast; rfl]
    exact Int.toNat_natCast _
  rw [h1, int_natCast_and_pow2_sub_one]
  have hxt : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
  rw [hxt]

theorem int_and_highMask_eq {x : ℤ} {w k : Nat}
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ w) (hk : k ≤ w) :
    ((x.toNat &&& ((2 ^ w - 2 ^ k : ℤ).toNat) : ℕ) : ℤ) = (x / 2 ^ k) * 2 ^ k := by
  have hp : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hk
  have h1 : (2 ^ w - 2 ^ k : ℤ).toNat = 2 ^ w - 2 ^ k := by
    rw [show (2 ^ w - 2 ^ k : ℤ) = ((2 ^ w - 2 ^ k : ℕ) : ℤ) by rw [Nat.cast_sub hp]; push_cast; rfl]
    exact Int.toNat_natCast _
  rw [h1, nat_and_two_pow_sub_two_pow x.toNat w k hk]
  have hxt : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
  have hxnat_lt : x.toNat < 2 ^ w := by
    have : ((x.toNat : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by push_cast; rw [hxt]; exact hxl
    exact Nat.cast_lt.mp this
  have hlt : x.toNat / 2 ^ k < 2 ^ (w - k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
    exact hxnat_lt
  rw [Nat.mod_eq_of_lt hlt]
  push_cast
  rw [hxt]

/-- General FastDivmod theorem (unsigned 32-bit magic multiply-high + shift = Euclidean division):
for `d > 0`, `m = ceil(2^(32 + s) / d)` with `0 ≤ m < 2^32`, `0 ≤ n < 2^31`,
`((n * m) / 2^32) / 2^s = n / d` whenever `2^(32 + s) ≤ d * m` and `d * m < 2^(32 + s) + 2^(s + 1)`. -/
theorem fastDivmod_umulhi_shr_eq_div {n d m : ℤ} {s : Nat}
    (hn0 : 0 ≤ n) (hn : n < 2 ^ 31)
    (hd : 0 < d)
    (hlo : 2 ^ (32 + s) ≤ d * m)
    (hhi : d * m < 2 ^ (32 + s) + 2 ^ (s + 1)) :
    ((n * m) / 2 ^ 32) / 2 ^ s = n / d := by
  have hpow : (2 : ℤ) ^ 32 * (2 : ℤ) ^ s = (2 : ℤ) ^ (32 + s) := by rw [← pow_add]
  have hpow1 : (2 : ℤ) ^ (s + 1) = 2 * (2 : ℤ) ^ s := by rw [pow_succ, mul_comm]
  rw [Int.ediv_ediv_of_nonneg (by positivity), hpow]
  set q := n / d
  set r := n % d
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by omega)
  have hrlt : r < d := Int.emod_lt_of_pos n hd
  have hqr : n = d * q + r := by
    have := Int.emod_add_mul_ediv n d; linarith
  have hq0 : 0 ≤ q := Int.ediv_nonneg hn0 (by omega)
  have hge : q * 2 ^ (32 + s) ≤ n * m := by
    have h1 : d * q * m ≤ n * m := by
      have hm0 : 0 ≤ m := by
        by_contra hm
        have : d * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        have : (0 : ℤ) < 2 ^ (32 + s) := by positivity
        omega
      nlinarith
    have h2 : q * 2 ^ (32 + s) ≤ q * (d * m) := mul_le_mul_of_nonneg_left hlo hq0
    nlinarith
  have hlt : n * m < (q + 1) * 2 ^ (32 + s) := by
    have hdm_sub : d * m - 2 ^ (32 + s) < 2 ^ (s + 1) := by omega
    have hmul : n * (d * m - 2 ^ (32 + s)) < 2 ^ 31 * 2 ^ (s + 1) := by
      have hdm0 : 0 ≤ d * m - 2 ^ (32 + s) := by omega
      have h2s : (0 : ℤ) < 2 ^ (s + 1) := by positivity
      calc n * (d * m - 2 ^ (32 + s))
          ≤ n * (2 ^ (s + 1) - 1) := mul_le_mul_of_nonneg_left (by omega) hn0
        _ < 2 ^ 31 * 2 ^ (s + 1) := by nlinarith
    have h32s : (2 : ℤ) ^ 31 * (2 : ℤ) ^ (s + 1) = (2 : ℤ) ^ (32 + s) := by
      rw [← pow_add]; congr 1; omega
    have hdn : n * (d * m) < (n + 1) * 2 ^ (32 + s) := by nlinarith
    have hdq : n + 1 ≤ d * (q + 1) := by nlinarith
    have h2pos : (0 : ℤ) < 2 ^ (32 + s) := by positivity
    have hstep : d * (n * m) < d * ((q + 1) * 2 ^ (32 + s)) := by
      have hleft : d * (n * m) = n * (d * m) := by ring
      rw [hleft]
      have hright : (n + 1) * 2 ^ (32 + s) ≤ d * (q + 1) * 2 ^ (32 + s) :=
        mul_le_mul_of_nonneg_right hdq (by omega)
      nlinarith
    exact lt_of_mul_lt_mul_left hstep (by omega)
  have hpos : (0 : ℤ) < 2 ^ (32 + s) := by positivity
  have hlo_q : q ≤ (n * m) / 2 ^ (32 + s) := (Int.le_ediv_iff_mul_le hpos).mpr hge
  have hhi_q : (n * m) / 2 ^ (32 + s) < q + 1 := (Int.ediv_lt_iff_lt_mul hpos).mpr hlt
  omega

/-! ## 2. Modular Ring Homomorphism (`EvalMod`) and Complete `evalInt` Replay Rules -/

section EvalReplay
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `EvalMod w env M t v`: `t` evaluates under `(env, M)` to `v % 2^w`.
For `w = 64`, `EvalMod 64 env M addr p` is definitionally `evalInt env M addr = some (p % 2^64)`. -/
abbrev EvalMod (w : Nat) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : SymTerm) (v : ℤ) : Prop :=
  evalInt env M t = some (v % 2 ^ w)

theorem EvalMod.of_evalInt {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M t = some z) (h0 : 0 ≤ z) (hlt : z < 2 ^ w) :
    EvalMod w env M t z := by
  unfold EvalMod
  rw [Int.emod_eq_of_lt h0 hlt]
  exact h

theorem EvalMod.to_evalInt {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {v : ℤ}
    (h : EvalMod w env M t v) (h0 : 0 ≤ v) (hlt : v < 2 ^ w) :
    evalInt env M t = some v := by
  unfold EvalMod at h
  rwa [Int.emod_eq_of_lt h0 hlt] at h

theorem EvalMod.congr {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {v₁ v₂ : ℤ}
    (h : EvalMod w env M t v₁) (heq : v₁ % 2 ^ w = v₂ % 2 ^ w) :
    EvalMod w env M t v₂ := by
  unfold EvalMod at *
  rwa [← heq]

theorem EvalMod.congr_eq {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {v₁ v₂ : ℤ}
    (h : EvalMod w env M t v₁) (heq : v₁ = v₂) :
    EvalMod w env M t v₂ :=
  heq ▸ h

theorem EvalMod.const (w : Nat) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) {z : ℤ}
    (h0 : 0 ≤ z) (hlt : z < 2 ^ w) :
    EvalMod w env M (.const z) z :=
  EvalMod.of_evalInt (evalInt_const env M z) h0 hlt

theorem EvalMod.const_neg (w : Nat) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) {z : ℤ}
    (h0 : 0 ≤ z) (hlt : z < 2 ^ w) :
    EvalMod w env M (.const z) (z - 2 ^ w) := by
  unfold EvalMod
  rw [Int.sub_emod_right, Int.emod_eq_of_lt h0 hlt]
  rfl

/-- `EvalCong w env M t v`: `t` evaluates to *some* integer congruent to `v` modulo `2^w`
(without requiring `0 ≤ z < 2^w`, so negative constants like `-4` and arbitrary `evalInt` results
enter `ℤ/2^wℤ` ring homomorphisms in O(1) with zero range obligations). -/
def EvalCong (w : Nat) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : SymTerm) (v : ℤ) : Prop :=
  ∃ z, evalInt env M t = some z ∧ z % 2 ^ w = v % 2 ^ w

theorem EvalCong.of_evalInt {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M t = some z) : EvalCong w env M t z :=
  ⟨z, h, rfl⟩

theorem EvalCong.of_evalMod {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {v : ℤ}
    (h : EvalMod w env M t v) : EvalCong w env M t v :=
  ⟨v % 2 ^ w, h, Int.emod_emod v (2 ^ w)⟩

theorem EvalCong.of_evalInt_signed {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M t = some z) : EvalCong w env M t (z - 2 ^ w) :=
  ⟨z, h, by rw [Int.sub_emod_right]⟩

theorem EvalMod.of_evalInt_signed {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : evalInt env M t = some z) (h0 : 0 ≤ z) (hlt : z < 2 ^ w) :
    EvalMod w env M t (z - 2 ^ w) := by
  unfold EvalMod
  rw [Int.sub_emod_right, Int.emod_eq_of_lt h0 hlt]
  exact h

theorem EvalCong.add {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalCong t.width.bits env M a x) (hb : EvalCong t.width.bits env M b y) :
    EvalMod t.width.bits env M (.app2 (.ibin .add t) a b) (x + y) := by
  obtain ⟨za, hza, hma⟩ := ha
  obtain ⟨zb, hzb, hmb⟩ := hb
  unfold EvalMod
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, evalVal_of_evalInt hzb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, hma, hmb, ← Int.add_emod]

theorem EvalCong.sub {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalCong t.width.bits env M a x) (hb : EvalCong t.width.bits env M b y) :
    EvalMod t.width.bits env M (.app2 (.ibin .sub t) a b) (x - y) := by
  obtain ⟨za, hza, hma⟩ := ha
  obtain ⟨zb, hzb, hmb⟩ := hb
  unfold EvalMod
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, evalVal_of_evalInt hzb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, hma, hmb, ← Int.sub_emod]

theorem EvalCong.mulLo {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalCong t.width.bits env M a x) (hb : EvalCong t.width.bits env M b y) :
    EvalMod t.width.bits env M (.app2 (.ibin .mulLo t) a b) (x * y) := by
  obtain ⟨za, hza, hma⟩ := ha
  obtain ⟨zb, hzb, hmb⟩ := hb
  unfold EvalMod
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, evalVal_of_evalInt hzb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_mulLo, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, hma, hmb, ← Int.mul_emod]

theorem EvalCong.madLo {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a b c : SymTerm} {x y z : ℤ}
    (ha : EvalCong t.width.bits env M a x) (hb : EvalCong t.width.bits env M b y)
    (hc : EvalCong t.width.bits env M c z) :
    EvalMod t.width.bits env M (.app3 (.madLo t) a b c) (x * y + z) := by
  obtain ⟨za, hza, hma⟩ := ha
  obtain ⟨zb, hzb, hmb⟩ := hb
  obtain ⟨zc, hzc, hmc⟩ := hc
  unfold EvalMod
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, evalVal_of_evalInt hzb, evalVal_of_evalInt hzc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, Int.mul_emod, hma, hmb, hmc, ← Int.mul_emod, ← Int.add_emod]

theorem EvalCong.shl_const {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ t.width.bits) (ha : EvalCong t.width.bits env M a x) :
    EvalMod t.width.bits env M (.app2 (.shl t) a (.const k)) (x * 2 ^ k) := by
  obtain ⟨za, hza, hma⟩ := ha
  unfold EvalMod
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shl, Fn2.eval, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, hma, ← Int.mul_emod]

theorem EvalCong.neg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a : SymTerm} {x : ℤ}
    (ha : EvalCong t.width.bits env M a x) :
    EvalMod t.width.bits env M (.app1 (.iun .neg t) a) (-x) := by
  obtain ⟨za, hza, hma⟩ := ha
  unfold EvalMod
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, Option.bind_some,
    fn1_evalVal_iun, Fn1.eval, Option.map_some, Option.some.injEq]
  rw [show -za = 0 - za by ring, Int.sub_emod, hma, ← Int.sub_emod, zero_sub]

theorem EvalCong.cvt_same {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ss ds : Bool} {w : Width} {a : SymTerm} {x : ℤ}
    (ha : EvalCong w.bits env M a x) :
    EvalMod w.bits env M (.app1 (.cvt ss w ds w w) a) x := by
  obtain ⟨za, hza, hma⟩ := ha
  unfold EvalMod
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [hma]
  cases ss
  · simp
  · simp [toSigned_emod_bits]

theorem EvalCong.cvt_narrow {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ss ds : Bool} {sw dw : Width} {a : SymTerm} {x : ℤ}
    (hle : dw.bits ≤ sw.bits) (ha : EvalCong sw.bits env M a x) :
    EvalMod dw.bits env M (.app1 (.cvt ss sw ds dw dw) a) x := by
  obtain ⟨za, hza, hma⟩ := ha
  unfold EvalMod
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt hza, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  rw [hma]
  have hdvd : (2 : ℤ) ^ dw.bits ∣ 2 ^ sw.bits := pow_dvd_pow 2 hle
  cases ss
  · simp [Int.emod_emod_of_dvd _ hdvd]
  · simp only [↓reduceIte, Int.emod_emod]
    rw [← Int.emod_emod_of_dvd (toSigned sw (x % 2 ^ sw.bits)) hdvd, toSigned_emod_bits,
      Int.emod_emod_of_dvd x hdvd]

theorem EvalMod.add {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod t.width.bits env M a x) (hb : EvalMod t.width.bits env M b y) :
    EvalMod t.width.bits env M (.app2 (.ibin .add t) a b) (x + y) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_add, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]

theorem EvalMod.sub {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod t.width.bits env M a x) (hb : EvalMod t.width.bits env M b y) :
    EvalMod t.width.bits env M (.app2 (.ibin .sub t) a b) (x - y) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_sub, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]

theorem EvalMod.mulLo {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod t.width.bits env M a x) (hb : EvalMod t.width.bits env M b y) :
    EvalMod t.width.bits env M (.app2 (.ibin .mulLo t) a b) (x * y) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, fn2_eval_mulLo, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]

theorem EvalMod.madLo {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a b c : SymTerm} {x y z : ℤ}
    (ha : EvalMod t.width.bits env M a x) (hb : EvalMod t.width.bits env M b y)
    (hc : EvalMod t.width.bits env M c z) :
    EvalMod t.width.bits env M (.app3 (.madLo t) a b c) (x * y + z) := by
  unfold EvalMod at *
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madLo, Fn3.eval, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, Int.mul_emod, Int.emod_emod, Int.emod_emod, Int.emod_emod,
    ← Int.mul_emod, ← Int.add_emod]

theorem EvalMod.shl_const {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ t.width.bits) (ha : EvalMod t.width.bits env M a x) :
    EvalMod t.width.bits env M (.app2 (.shl t) a (.const k)) (x * 2 ^ k) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shl, Fn2.eval, Int.toNat_natCast, Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  exact mul_emod_left x (2 ^ k) (2 ^ t.width.bits)

theorem EvalMod.neg {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {t : ITy} {a : SymTerm} {x : ℤ}
    (ha : EvalMod t.width.bits env M a x) :
    EvalMod t.width.bits env M (.app1 (.iun .neg t) a) (-x) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_iun, Fn1.eval, Option.map_some, Option.some.injEq]
  rw [show -(x % 2 ^ t.width.bits) = 0 - x % 2 ^ t.width.bits by ring,
    Int.sub_emod, Int.emod_emod, ← Int.sub_emod, zero_sub]

theorem EvalMod.cvt_same {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ss ds : Bool} {w : Width} {a : SymTerm} {x : ℤ}
    (ha : EvalMod w.bits env M a x) :
    EvalMod w.bits env M (.app1 (.cvt ss w ds w w) a) x := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Option.map_some, Option.some.injEq]
  cases ss
  · simp
  · simp [toSigned_emod_bits]

theorem EvalMod.cvt_widen_u {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ds : Bool} {sw dw : Width} {a : SymTerm} {x : ℤ}
    (hle : sw.bits ≤ dw.bits) (ha : evalInt env M a = some x)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ sw.bits) :
    EvalMod dw.bits env M (.app1 (.cvt false sw ds dw dw) a) x := by
  unfold EvalMod
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Bool.false_eq_true, ne_eq, not_true_eq_false, and_false,
    ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.emod_eq_of_lt hx0 hxl, Int.emod_emod]

theorem EvalMod.cvt_widen_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ds : Bool} {sw dw : Width} {a : SymTerm} {x : ℤ}
    (ha : EvalMod sw.bits env M a x)
    (hlo : -(2 ^ (sw.bits - 1) : ℤ) ≤ x) (hhi : x < 2 ^ (sw.bits - 1)) :
    EvalMod dw.bits env M (.app1 (.cvt true sw ds dw dw) a) x := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, ne_eq, not_true_eq_false, and_false,
    ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.emod_emod, Int.emod_emod, toSigned_emod_eq_self hlo hhi]

theorem EvalMod.cvt_narrow {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ss ds : Bool} {sw dw : Width} {a : SymTerm} {x : ℤ}
    (hle : dw.bits ≤ sw.bits) (ha : EvalMod sw.bits env M a x) :
    EvalMod dw.bits env M (.app1 (.cvt ss sw ds dw dw) a) x := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, ne_eq, not_true_eq_false, and_false,
    ↓reduceIte, Option.map_some, Option.some.injEq]
  have hdvd : (2 : ℤ) ^ dw.bits ∣ 2 ^ sw.bits := pow_dvd_pow 2 hle
  rw [Int.emod_emod, Int.emod_emod]
  cases ss
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Int.emod_emod_of_dvd x hdvd
  · simp only [↓reduceIte]
    have hts : toSigned sw (x % 2 ^ sw.bits) % 2 ^ dw.bits = (x % 2 ^ sw.bits) % 2 ^ dw.bits := by
      unfold toSigned
      split_ifs
      · rw [Int.sub_emod, Int.emod_eq_zero_of_dvd hdvd, sub_zero, Int.emod_emod]
      · rfl
    rw [hts, Int.emod_emod_of_dvd x hdvd]

theorem EvalMod.mulWide_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b y)
    (hxlo : -(2 ^ 31 : ℤ) ≤ x) (hxhi : x < 2 ^ 31)
    (hylo : -(2 ^ 31 : ℤ) ≤ y) (hyhi : y < 2 ^ 31) :
    EvalMod 64 env M (.app2 (.mulWide ⟨.s, .w32⟩) a b) (x * y) := by
  unfold EvalMod at *
  rw [evalInt_mulWide_s32 ha hb, toSigned_w32_emod_eq_self hxlo hxhi, toSigned_w32_emod_eq_self hylo hyhi]

theorem EvalMod.mulWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    EvalMod 64 env M (.app2 (.mulWide ⟨.u, .w32⟩) a b) (x * y) := by
  have ha' := ha.to_evalInt hx0 hxl
  have hb' := hb.to_evalInt hy0 hyl
  exact EvalMod.of_evalInt (evalInt_mulWide_u32 ha' hb' hx0 hxl hy0 hyl) (by nlinarith) (by nlinarith)

theorem EvalMod.madWide_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b y) (hc : EvalMod 64 env M c z)
    (hxlo : -(2 ^ 31 : ℤ) ≤ x) (hxhi : x < 2 ^ 31)
    (hylo : -(2 ^ 31 : ℤ) ≤ y) (hyhi : y < 2 ^ 31) :
    EvalMod 64 env M (.app3 (.madWide ⟨.s, .w32⟩) a b c) (x * y + z) := by
  unfold EvalMod at *
  dsimp only [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, evalVal_of_evalInt hc,
    Option.bind_some, fn3_evalVal_madWide, Fn3.eval, reduceCtorEq, ↓reduceIte,
    ITy.read, Width.bits, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_emod_eq_self hxlo hxhi, toSigned_w32_emod_eq_self hylo hyhi,
    Int.add_emod, Int.emod_emod, ← Int.add_emod]

theorem EvalMod.madWide_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b c : SymTerm} {x y z : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b y) (hc : EvalMod 64 env M c z)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    EvalMod 64 env M (.app3 (.madWide ⟨.u, .w32⟩) a b c) (x * y + z) := by
  have ha' := EvalMod.to_evalInt ha hx0 hxl
  have hb' := EvalMod.to_evalInt hb hy0 hyl
  unfold EvalMod at hc ⊢
  rw [evalInt_madWide_u32 ha' hb' hc, Int.add_emod, Int.emod_emod, ← Int.add_emod]

theorem EvalMod.selp {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c a b : SymTerm} {vc va vb : ℤ}
    (hc : evalInt env M c = some vc) (ha : EvalMod w env M a va) (hb : EvalMod w env M b vb) :
    EvalMod w env M (.app3 .selp c a b) (if vc = 1 then va else vb) := by
  unfold EvalMod at *
  rw [evalInt_selp hc ha hb]
  split_ifs <;> rfl

theorem EvalMod.selp_true {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c a b : SymTerm} {va : ℤ}
    (hc : evalInt env M c = some 1) (ha : EvalMod w env M a va) :
    EvalMod w env M (.app3 .selp c a b) va := by
  unfold EvalMod at *
  rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hc)]
  exact ha

theorem EvalMod.selp_false {w : Nat} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c a b : SymTerm} {vb : ℤ}
    (hc : evalInt env M c = some 0) (hb : EvalMod w env M b vb) :
    EvalMod w env M (.app3 .selp c a b) vb := by
  unfold EvalMod at *
  rw [evalInt, evalVal_selp_false (evalVal_of_evalInt hc)]
  exact hb

/-! ### Exact Integer & Predicate Replay Rules (`evalInt`) -/

theorem evalInt_selp_true {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {va : ℤ}
    (hc : evalInt env M c = some 1) (ha : evalInt env M a = some va) :
    evalInt env M (.app3 .selp c a b) = some va := by
  rw [evalInt, evalVal_selp_true (evalVal_of_evalInt hc)]
  exact ha

theorem evalInt_selp_false {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c a b : SymTerm} {vb : ℤ}
    (hc : evalInt env M c = some 0) (hb : evalInt env M b = some vb) :
    evalInt env M (.app3 .selp c a b) = some vb := by
  rw [evalInt, evalVal_selp_false (evalVal_of_evalInt hc)]
  exact hb

theorem evalInt_pnot_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {P : Prop} [Decidable P]
    (ha : evalInt env M a = some (if P then 1 else 0)) :
    evalInt env M (.app1 .pnot a) = some (if ¬ P then 1 else 0) := by
  rw [evalInt_pnot ha]
  split_ifs <;> simp_all

theorem evalInt_pbin_and_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M a = some (if P then 1 else 0))
    (hb : evalInt env M b = some (if Q then 1 else 0)) :
    evalInt env M (.app2 (.pbin .and) a b) = some (if P ∧ Q then 1 else 0) := by
  rw [evalInt_pbin_and ha hb]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem evalInt_pbin_or_ite {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    {P Q : Prop} [Decidable P] [Decidable Q]
    (ha : evalInt env M a = some (if P then 1 else 0))
    (hb : evalInt env M b = some (if Q then 1 else 0)) :
    evalInt env M (.app2 (.pbin .or) a b) = some (if P ∨ Q then 1 else 0) := by
  rw [evalInt_pbin_or ha hb]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem toSigned_eq_iff {w : Width} {x y : ℤ}
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ w.bits) (hy0 : 0 ≤ y) (hyl : y < 2 ^ w.bits) :
    toSigned w x = toSigned w y ↔ x = y := by
  unfold toSigned
  cases w <;> simp only [Width.bits, Nat.reduceSub, Int.reducePow] at * <;> split_ifs <;> omega

theorem evalInt_setp_eq_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {w : Width}
    {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod w.bits env M a x) (hb : EvalMod w.bits env M b y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ w.bits) (hy0 : 0 ≤ y) (hyl : y < 2 ^ w.bits) :
    evalInt env M (.app2 (.setp .eq ⟨bas, w⟩) a b) = some (if x = y then 1 else 0) := by
  unfold EvalMod at ha hb
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, Cmp.eval, Option.map_some, Option.some.injEq]
  have hx := Int.emod_eq_of_lt hx0 hxl
  have hy := Int.emod_eq_of_lt hy0 hyl
  have hts := toSigned_eq_iff hx0 hxl hy0 hyl
  cases bas <;> simp only [ITy.read, reduceCtorEq, ↓reduceIte, decide_eq_true_eq, hx, hy, hts]

theorem evalInt_setp_ne_mod {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {bas : Basic} {w : Width}
    {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod w.bits env M a x) (hb : EvalMod w.bits env M b y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ w.bits) (hy0 : 0 ≤ y) (hyl : y < 2 ^ w.bits) :
    evalInt env M (.app2 (.setp .ne ⟨bas, w⟩) a b) = some (if x ≠ y then 1 else 0) := by
  unfold EvalMod at ha hb
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_setp, Fn2.eval, Cmp.eval, Option.map_some, Option.some.injEq]
  have hx := Int.emod_eq_of_lt hx0 hxl
  have hy := Int.emod_eq_of_lt hy0 hyl
  have hts := toSigned_eq_iff hx0 hxl hy0 hyl
  cases bas <;> simp only [ITy.read, reduceCtorEq, ↓reduceIte, decide_eq_true_eq, ne_eq, hx, hy, hts]

theorem evalInt_pbin_and_one {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (ha : evalInt env M a = some 1) (hb : evalInt env M b = some 1) :
    evalInt env M (.app2 (.pbin .and) a b) = some 1 := by
  rw [evalInt_pbin_and ha hb]; rfl

theorem evalInt_setp_s_range {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {c : Cmp} {w : Width} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod w.bits env M a x) (hb : EvalMod w.bits env M b y)
    (hxlo : -(2 ^ (w.bits - 1) : ℤ) ≤ x) (hxhi : x < 2 ^ (w.bits - 1))
    (hylo : -(2 ^ (w.bits - 1) : ℤ) ≤ y) (hyhi : y < 2 ^ (w.bits - 1)) :
    evalInt env M (.app2 (.setp c ⟨.s, w⟩) a b) = some (if c.eval x y then 1 else 0) := by
  rw [evalInt_setp_s ha hb, toSigned_emod_eq_self hxlo hxhi, toSigned_emod_eq_self hylo hyhi]

theorem evalInt_shr_s {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {w : Width} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ w.bits) (ha : EvalMod w.bits env M a x)
    (hlo : -(2 ^ (w.bits - 1) : ℤ) ≤ x) (hhi : x < 2 ^ (w.bits - 1)) :
    EvalMod w.bits env M (.app2 (.shr ⟨.s, w⟩) a (.const k)) (x / 2 ^ k) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, ↓reduceIte, Int.toNat_natCast, Nat.min_eq_left hk,
    Option.map_some, Option.some.injEq]
  rw [toSigned_emod_eq_self hlo hhi]

theorem evalInt_shr_u_exact {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {w : Width} {a : SymTerm} {x : ℤ}
    {k : Nat} (hk : k ≤ w.bits) (ha : evalInt env M a = some x)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ w.bits) :
    evalInt env M (.app2 (.shr ⟨.u, w⟩) a (.const k)) = some (x / 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Int.toNat_natCast,
    Nat.min_eq_left hk, Option.map_some, Option.some.injEq]
  have h0 : 0 ≤ x / 2 ^ k := Int.ediv_nonneg hx0 (by positivity)
  have hlt : x / 2 ^ k < 2 ^ w.bits := lt_of_le_of_lt (Int.ediv_le_self (2 ^ k) hx0) hxl
  exact Int.emod_eq_of_lt h0 hlt

theorem evalInt_shr_u_var {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {w : Width} {a b : SymTerm}
    {x k : ℤ} (ha : evalInt env M a = some x) (hb : evalInt env M b = some k)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ w.bits) (hk0 : 0 ≤ k) (hkl : k ≤ w.bits) :
    evalInt env M (.app2 (.shr ⟨.u, w⟩) a b) = some (x / 2 ^ k.toNat) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_shr, Fn2.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq]
  have hmin : min k.toNat w.bits = k.toNat := Nat.min_eq_left (by omega)
  rw [hmin]
  have h0 : 0 ≤ x / 2 ^ k.toNat := Int.ediv_nonneg hx0 (by positivity)
  have hlt : x / 2 ^ k.toNat < 2 ^ w.bits := lt_of_le_of_lt (Int.ediv_le_self (2 ^ k.toNat) hx0) hxl
  exact Int.emod_eq_of_lt h0 hlt

theorem evalInt_and_lowMask {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {w : Width} {a : SymTerm} {x : ℤ} {k : Nat}
    (hk : k ≤ w.bits) (ha : EvalMod w.bits env M a x) :
    evalInt env M (.app2 (.ibin .and ⟨bas, w⟩) a (.const (2 ^ k - 1))) = some (x % 2 ^ k) := by
  unfold EvalMod at ha
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, bitsOf, Option.map_some, Option.some.injEq]
  rw [itype_read_emod, Int.emod_emod, itype_read_emod]
  have hm0 : (0 : ℤ) ≤ 2 ^ k - 1 := by
    have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    omega
  have hml : (2 ^ k - 1 : ℤ) < 2 ^ w.bits := by
    have : (2 : ℤ) ^ k ≤ 2 ^ w.bits := pow_le_pow_right₀ (by norm_num) hk
    omega
  rw [Int.emod_eq_of_lt hm0 hml]
  have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
  have hxm0 : 0 ≤ x % 2 ^ w.bits := Int.emod_nonneg x (by omega)
  have hxml : x % 2 ^ w.bits < 2 ^ w.bits := Int.emod_lt_of_pos x hpos
  rw [int_and_lowMask_eq_emod hxm0 hxml hk]
  have hdvd : (2 : ℤ) ^ k ∣ 2 ^ w.bits := pow_dvd_pow 2 hk
  rw [Int.emod_emod_of_dvd x hdvd]
  have h2k : (0 : ℤ) < 2 ^ k := by positivity
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by omega))
    (lt_of_lt_of_le (Int.emod_lt_of_pos x h2k) (pow_le_pow_right₀ (by norm_num) hk))

private theorem nat_and_shiftedMask (n s k : Nat) :
    (n * 2 ^ s) &&& ((2 ^ k - 1) * 2 ^ s) = (n % 2 ^ k) * 2 ^ s := by
  have h1 : n * 2 ^ s = n <<< s := by rw [Nat.shiftLeft_eq]
  have h2 : (2 ^ k - 1) * 2 ^ s = (2 ^ k - 1) <<< s := by rw [Nat.shiftLeft_eq]
  have h3 : (n % 2 ^ k) * 2 ^ s = (n % 2 ^ k) <<< s := by rw [Nat.shiftLeft_eq]
  rw [h1, h2, h3]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
  by_cases hi : s ≤ i
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_mod_two_pow]
    have hmask : (2 ^ k - 1).testBit (i - s) = decide (i - s < k) := by
      have := Nat.testBit_two_pow_sub_one k (i - s)
      simpa using this
    rw [hmask, Bool.and_comm]
  · simp [hi]

theorem evalInt_and_shiftedMask {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {w : Width} {a : SymTerm} {x : ℤ} {s k : Nat}
    (hsk : s + k ≤ w.bits) (ha : EvalMod w.bits env M a (x * 2 ^ s)) :
    evalInt env M (.app2 (.ibin .and ⟨bas, w⟩) a (.const ((2 ^ k - 1) * 2 ^ s))) =
      some ((x % 2 ^ k) * 2 ^ s) := by
  unfold EvalMod at ha
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, bitsOf, Option.map_some, Option.some.injEq]
  rw [itype_read_emod, Int.emod_emod, itype_read_emod]
  have h2s : (0 : ℤ) < 2 ^ s := by positivity
  have h2k : (0 : ℤ) < 2 ^ k := by positivity
  have h2sk : (2 : ℤ) ^ s * 2 ^ k ≤ 2 ^ w.bits := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hsk
  have hm0 : (0 : ℤ) ≤ (2 ^ k - 1) * 2 ^ s := by nlinarith
  have hml : ((2 ^ k - 1) * 2 ^ s : ℤ) < 2 ^ w.bits := by nlinarith
  rw [Int.emod_eq_of_lt hm0 hml]
  have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
  have hxm0 : 0 ≤ (x * 2 ^ s) % 2 ^ w.bits := Int.emod_nonneg _ (by omega)
  have hws : 2 ^ w.bits = (2 : ℤ) ^ (w.bits - s) * 2 ^ s := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hxdiv : (x * 2 ^ s) % 2 ^ w.bits = (x % 2 ^ (w.bits - s)) * 2 ^ s := by
    rw [hws, mul_comm x ((2 : ℤ) ^ s), mul_comm ((2 : ℤ) ^ (w.bits - s)) ((2 : ℤ) ^ s),
      Int.mul_emod_mul_of_pos x ((2 : ℤ) ^ (w.bits - s)) h2s, mul_comm]
  have hr0 : 0 ≤ x % 2 ^ (w.bits - s) := Int.emod_nonneg x (by positivity)
  have hr_nat : ((x % 2 ^ (w.bits - s)) * 2 ^ s).toNat = (x % 2 ^ (w.bits - s)).toNat * 2 ^ s := by
    have hpow : ((2 ^ s : Nat) : ℤ) = (2 : ℤ) ^ s := by push_cast; rfl
    rw [← hpow, Int.toNat_mul hr0 (by positivity), Int.toNat_natCast]
  have hm_nat : (((2 ^ k - 1 : ℤ) * 2 ^ s)).toNat = (2 ^ k - 1) * 2 ^ s := by
    have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    zify [Nat.one_le_pow k 2 (by omega)]
    omega
  rw [hxdiv, hr_nat, hm_nat, nat_and_shiftedMask]
  have hkdvd : (2 : ℤ) ^ k ∣ 2 ^ (w.bits - s) := pow_dvd_pow 2 (by omega)
  have hmod_nat : ((x % 2 ^ (w.bits - s)).toNat % 2 ^ k : Nat) = (x % 2 ^ k).toNat := by
    have h1 : (((x % 2 ^ (w.bits - s)).toNat % 2 ^ k : Nat) : ℤ) = (x % 2 ^ (w.bits - s)) % 2 ^ k := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hr0]; push_cast; rfl
    rw [Int.emod_emod_of_dvd x hkdvd] at h1
    have h2 : ((x % 2 ^ k).toNat : ℤ) = x % 2 ^ k := Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
    omega
  rw [hmod_nat]
  have hres_cast : (((x % 2 ^ k).toNat * 2 ^ s : Nat) : ℤ) = (x % 2 ^ k) * 2 ^ s := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))]
  rw [hres_cast]
  have hres0 : 0 ≤ (x % 2 ^ k) * 2 ^ s := mul_nonneg (Int.emod_nonneg x (by omega)) (by positivity)
  have hresl : (x % 2 ^ k) * 2 ^ s < 2 ^ w.bits := by
    have : x % 2 ^ k ≤ 2 ^ k - 1 := by
      have := Int.emod_lt_of_pos x h2k; omega
    nlinarith
  exact Int.emod_eq_of_lt hres0 hresl

theorem evalInt_and_highMask {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {w : Width} {a : SymTerm} {x : ℤ} {k : Nat}
    (hk : k ≤ w.bits) (ha : evalInt env M a = some x)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ w.bits) :
    evalInt env M (.app2 (.ibin .and ⟨bas, w⟩) a (.const (2 ^ w.bits - 2 ^ k))) =
      some ((x / 2 ^ k) * 2 ^ k) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, bitsOf, Option.map_some, Option.some.injEq]
  rw [itype_read_emod, itype_read_emod, Int.emod_eq_of_lt hx0 hxl]
  have hm0 : (0 : ℤ) ≤ 2 ^ w.bits - 2 ^ k := by
    have : (2 : ℤ) ^ k ≤ 2 ^ w.bits := pow_le_pow_right₀ (by norm_num) hk
    omega
  have hml : (2 ^ w.bits - 2 ^ k : ℤ) < 2 ^ w.bits := by
    have : (0 : ℤ) < 2 ^ k := by positivity
    omega
  rw [Int.emod_eq_of_lt hm0 hml, int_and_highMask_eq hx0 hxl hk]
  have h2k : (0 : ℤ) < 2 ^ k := by positivity
  have hq0 : 0 ≤ x / 2 ^ k := Int.ediv_nonneg hx0 (by omega)
  have hle : x / 2 ^ k * 2 ^ k ≤ x := by
    have := Int.emod_add_mul_ediv x (2 ^ k)
    have hr : 0 ≤ x % (2 ^ k : ℤ) := Int.emod_nonneg x (ne_of_gt h2k)
    nlinarith
  exact Int.emod_eq_of_lt (by nlinarith) (by omega)

theorem evalInt_mulHi_u32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hy0 : 0 ≤ y) (hyl : y < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .mulHi ⟨.u, .w32⟩) a b) = some ((x * y) / 2 ^ 32) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte,
    Width.bits, Option.map_some, Option.some.injEq]
  have h0 : 0 ≤ x * y / 2 ^ 32 := Int.ediv_nonneg (by nlinarith) (by positivity)
  have hlt : x * y / 2 ^ 32 < 2 ^ 32 := (Int.ediv_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
  exact Int.emod_eq_of_lt h0 hlt

theorem evalInt_mulHi_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b y)
    (hxlo : -(2 ^ 31 : ℤ) ≤ x) (hxhi : x < 2 ^ 31)
    (hylo : -(2 ^ 31 : ℤ) ≤ y) (hyhi : y < 2 ^ 31) :
    EvalMod 32 env M (.app2 (.ibin .mulHi ⟨.s, .w32⟩) a b) ((x * y) / 2 ^ 32) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    Width.bits, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_emod_eq_self hxlo hxhi, toSigned_w32_emod_eq_self hylo hyhi]

theorem evalInt_div_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31)
    (hd0 : 0 < d) (hdl : d < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w32⟩) a (.const d)) = some (x / d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte,
    Nat.reduceSub, true_and]
  have hx' : ¬ ((2 : ℤ) ^ 31 ≤ x) := by omega
  have hd' : ¬ ((2 : ℤ) ^ 31 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -(2 : ℤ) ^ 31 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self d hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

theorem evalInt_rem_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x d : ℤ}
    (ha : evalInt env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31)
    (hd0 : 0 < d) (hdl : d < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .rem ⟨.s, .w32⟩) a (.const d)) = some (x % d) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, SymTerm.evalVal, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte,
    reduceCtorEq, Nat.reduceSub, true_and]
  have hx' : ¬ ((2 : ℤ) ^ 31 ≤ x) := by omega
  have hd' : ¬ ((2 : ℤ) ^ 31 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -(2 : ℤ) ^ 31 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 32 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) (by omega)
  exact Int.emod_eq_of_lt hr0 hrl

theorem evalInt_div_s32_gen {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x d : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) (hd0 : 0 < d) (hdl : d < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w32⟩) a b) = some (x / d) := by
  have ha' : evalInt env M a = some x := ha.to_evalInt hx0 (by omega)
  have hb' : evalInt env M b = some d := hb.to_evalInt (by omega) (by omega)
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha', evalVal_of_evalInt hb', Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte,
    Nat.reduceSub, true_and]
  have hx' : ¬ ((2 : ℤ) ^ 31 ≤ x) := by omega
  have hd' : ¬ ((2 : ℤ) ^ 31 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -(2 : ℤ) ^ 31 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self d hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

theorem evalInt_rem_s32_gen {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x d : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 31) (hd0 : 0 < d) (hdl : d < 2 ^ 31) :
    evalInt env M (.app2 (.ibin .rem ⟨.s, .w32⟩) a b) = some (x % d) := by
  have ha' : evalInt env M a = some x := ha.to_evalInt hx0 (by omega)
  have hb' : evalInt env M b = some d := hb.to_evalInt (by omega) (by omega)
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha', evalVal_of_evalInt hb', Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte,
    reduceCtorEq, Nat.reduceSub, true_and]
  have hx' : ¬ ((2 : ℤ) ^ 31 ≤ x) := by omega
  have hd' : ¬ ((2 : ℤ) ^ 31 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -(2 : ℤ) ^ 31 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 32 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) (by omega)
  exact Int.emod_eq_of_lt hr0 hrl

theorem evalInt_div_u32_gen {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x d : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hd0 : 0 < d) (hdl : d < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w32⟩) a b) = some (x / d) := by
  have ha' : evalInt env M a = some x := ha.to_evalInt hx0 hxl
  have hb' : evalInt env M b = some d := hb.to_evalInt (by omega) hdl
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha', evalVal_of_evalInt hb', Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, reduceCtorEq, false_and, or_false]
  have hne : ¬ (d = 0) := by omega
  simp only [hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 32 := lt_of_le_of_lt (Int.ediv_le_self d hx0) hxl
  exact Int.emod_eq_of_lt hq0 hql

theorem evalInt_rem_u32_gen {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x d : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hd0 : 0 < d) (hdl : d < 2 ^ 32) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w32⟩) a b) = some (x % d) := by
  have ha' : evalInt env M a = some x := ha.to_evalInt hx0 hxl
  have hb' : evalInt env M b = some d := hb.to_evalInt (by omega) hdl
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha', evalVal_of_evalInt hb', Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, reduceCtorEq, false_and, or_false]
  have hne : ¬ (d = 0) := by omega
  simp only [hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 32 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) (by omega)
  exact Int.emod_eq_of_lt hr0 hrl

theorem evalInt_div_s64_gen {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x d : ℤ}
    (ha : EvalMod 64 env M a x) (hb : EvalMod 64 env M b d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hd0 : 0 < d) (hdl : d < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .div ⟨.s, .w64⟩) a b) = some (x / d) := by
  have ha' : evalInt env M a = some x := ha.to_evalInt hx0 (by omega)
  have hb' : evalInt env M b = some d := hb.to_evalInt (by omega) (by omega)
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha', evalVal_of_evalInt hb', Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte,
    Nat.reduceSub, true_and]
  have hx' : ¬ ((2 : ℤ) ^ 63 ≤ x) := by omega
  have hd' : ¬ ((2 : ℤ) ^ 63 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -(2 : ℤ) ^ 63 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 64 := lt_of_le_of_lt (Int.ediv_le_self d hx0) (by omega)
  exact Int.emod_eq_of_lt hq0 hql

theorem evalInt_rem_s64_gen {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x d : ℤ}
    (ha : EvalMod 64 env M a x) (hb : EvalMod 64 env M b d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 63) (hd0 : 0 < d) (hdl : d < 2 ^ 63) :
    evalInt env M (.app2 (.ibin .rem ⟨.s, .w64⟩) a b) = some (x % d) := by
  have ha' : evalInt env M a = some x := ha.to_evalInt hx0 (by omega)
  have hb' : evalInt env M b = some d := hb.to_evalInt (by omega) (by omega)
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha', evalVal_of_evalInt hb', Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, toSigned, Width.bits, ↓reduceIte,
    reduceCtorEq, Nat.reduceSub, true_and]
  have hx' : ¬ ((2 : ℤ) ^ 63 ≤ x) := by omega
  have hd' : ¬ ((2 : ℤ) ^ 63 ≤ d) := by omega
  have hne : ¬ (d = 0 ∨ x = -(2 : ℤ) ^ 63 ∧ d = -1) := by omega
  simp only [hx', hd', hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 64 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) (by omega)
  exact Int.emod_eq_of_lt hr0 hrl

theorem evalInt_div_u64_gen {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x d : ℤ}
    (ha : EvalMod 64 env M a x) (hb : EvalMod 64 env M b d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hd0 : 0 < d) (hdl : d < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .div ⟨.u, .w64⟩) a b) = some (x / d) := by
  have ha' : evalInt env M a = some x := ha.to_evalInt hx0 hxl
  have hb' : evalInt env M b = some d := hb.to_evalInt (by omega) hdl
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha', evalVal_of_evalInt hb', Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, reduceCtorEq, false_and, or_false]
  have hne : ¬ (d = 0) := by omega
  simp only [hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg hx0]
  have hq0 : 0 ≤ x / d := Int.ediv_nonneg hx0 (by omega)
  have hql : x / d < 2 ^ 64 := lt_of_le_of_lt (Int.ediv_le_self d hx0) hxl
  exact Int.emod_eq_of_lt hq0 hql

theorem evalInt_rem_u64_gen {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x d : ℤ}
    (ha : EvalMod 64 env M a x) (hb : EvalMod 64 env M b d)
    (hx0 : 0 ≤ x) (hxl : x < 2 ^ 64) (hd0 : 0 < d) (hdl : d < 2 ^ 64) :
    evalInt env M (.app2 (.ibin .rem ⟨.u, .w64⟩) a b) = some (x % d) := by
  have ha' : evalInt env M a = some x := ha.to_evalInt hx0 hxl
  have hb' : evalInt env M b = some d := hb.to_evalInt (by omega) hdl
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha', evalVal_of_evalInt hb', Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, Width.bits, ↓reduceIte, reduceCtorEq, false_and, or_false]
  have hne : ¬ (d = 0) := by omega
  simp only [hne, ↓reduceIte, Option.map_some, Option.some.injEq]
  rw [Int.tmod_eq_emod_of_nonneg hx0]
  have hr0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
  have hrl : x % d < 2 ^ 64 := lt_of_lt_of_le (Int.emod_lt_of_pos x hd0) (by omega)
  exact Int.emod_eq_of_lt hr0 hrl

theorem evalInt_min_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b y)
    (hxlo : -(2 ^ 31 : ℤ) ≤ x) (hxhi : x < 2 ^ 31)
    (hylo : -(2 ^ 31 : ℤ) ≤ y) (hyhi : y < 2 ^ 31) :
    EvalMod 32 env M (.app2 (.ibin .min ⟨.s, .w32⟩) a b) (min x y) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    Width.bits, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_emod_eq_self hxlo hxhi, toSigned_w32_emod_eq_self hylo hyhi]

theorem evalInt_max_s32 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : EvalMod 32 env M a x) (hb : EvalMod 32 env M b y)
    (hxlo : -(2 ^ 31 : ℤ) ≤ x) (hxhi : x < 2 ^ 31)
    (hylo : -(2 ^ 31 : ℤ) ≤ y) (hyhi : y < 2 ^ 31) :
    EvalMod 32 env M (.app2 (.ibin .max ⟨.s, .w32⟩) a b) (max x y) := by
  unfold EvalMod at *
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
    Width.bits, Option.map_some, Option.some.injEq]
  rw [toSigned_w32_emod_eq_self hxlo hxhi, toSigned_w32_emod_eq_self hylo hyhi]

theorem evalInt_initCell {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {w : Width} {a : SymTerm} {addr z : ℤ}
    (ha : evalInt env M a = some addr) (h0 : 0 ≤ addr)
    (hl : M.load addr.toNat w = some (.int z)) :
    evalInt env M (.app1 (.initCell w) a) = some z := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, fn1_evalVal_initCell, h0, hl]

theorem evalInt_zbin_add {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .add .int) a b) = some (x + y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

theorem evalInt_zbin_sub {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .sub .int) a b) = some (x - y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

theorem evalInt_zbin_mul {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .mul .int) a b) = some (x * y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

theorem evalInt_zbin_min {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .min .int) a b) = some (min x y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

theorem evalInt_zbin_max {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : evalInt env M a = some x) (hb : evalInt env M b = some y) :
    evalInt env M (.app2 (.zbin .max .int) a b) = some (max x y) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb,
    fn2_evalVal_zbin, ZBin.evalInt, ZTy.holds]

/-! ### `HoldsIn` Boolean & Guard Combinators -/

theorem holdsIn_ite_iff {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {c : SymTerm} {P : Prop} [Decidable P]
    (h : evalInt env M c = some (if P then 1 else 0)) :
    HoldsIn env M c ↔ P := by
  rw [holdsIn_iff_evalInt h]
  by_cases hp : P <;> simp [hp]

theorem holdsIn_pnot_iff {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : evalInt env M a = some x) :
    HoldsIn env M (.app1 .pnot a) ↔ x = 0 := by
  rw [holdsIn_iff_evalInt (evalInt_pnot ha)]
  omega

theorem one_sub_ite_one_zero_eq_one (P : Prop) [Decidable P] :
    (1 - if P then (1 : ℤ) else 0) = 1 ↔ ¬ P := by
  split_ifs <;> simp_all

theorem ite_one_zero_eq_one (P : Prop) [Decidable P] :
    (if P then (1 : ℤ) else 0) = 1 ↔ P := by
  split_ifs <;> simp_all

set_option maxHeartbeats 800000 in
theorem holdsIn_pbin_and_elim {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M (.app2 (.pbin .and) a b)) :
    HoldsIn env M a ∧ HoldsIn env M b := by
  unfold HoldsIn at *
  simp only [SymTerm.evalVal, Option.bind_eq_bind] at h
  cases ha : a.evalVal env M with
  | none => simp [ha] at h
  | some va =>
    cases hb : b.evalVal env M with
    | none => simp [ha, hb] at h
    | some vb =>
      simp only [ha, hb, Option.bind_some] at h
      cases va with
      | int x =>
        cases vb with
        | int y =>
          simp only [fn2_evalVal_pbin, Fn2.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h
          split_ifs at h with hxy
          · simp only [Bool.and_eq_true, beq_iff_eq] at hxy
            exact ⟨by rw [hxy.1], by rw [hxy.2]⟩
          · omega
        | num _ _ | pair _ _ =>
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
            Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd] at h
      | num _ _ | pair _ _ =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
          Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd] at h

/-! ### `ViewElem.indicesAt` Builders (Arity 1..5) -/

theorem indicesAt_1 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat} {a : SymTerm} {xa : ℤ}
    (ha : evalInt env M a = some xa) :
    ViewElem.indicesAt { view := v, indices := [a] } env M = some [xa] := by
  simp [ViewElem.indicesAt, ha]

theorem indicesAt_2 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat} {a b : SymTerm} {xa xb : ℤ}
    (ha : evalInt env M a = some xa) (hb : evalInt env M b = some xb) :
    ViewElem.indicesAt { view := v, indices := [a, b] } env M = some [xa, xb] := by
  simp [ViewElem.indicesAt, ha, hb]

theorem indicesAt_3 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat} {a b c : SymTerm}
    {xa xb xc : ℤ}
    (ha : evalInt env M a = some xa) (hb : evalInt env M b = some xb) (hc : evalInt env M c = some xc) :
    ViewElem.indicesAt { view := v, indices := [a, b, c] } env M = some [xa, xb, xc] := by
  simp [ViewElem.indicesAt, ha, hb, hc]

theorem indicesAt_4 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat} {a b c d : SymTerm}
    {xa xb xc xd : ℤ}
    (ha : evalInt env M a = some xa) (hb : evalInt env M b = some xb)
    (hc : evalInt env M c = some xc) (hd : evalInt env M d = some xd) :
    ViewElem.indicesAt { view := v, indices := [a, b, c, d] } env M = some [xa, xb, xc, xd] := by
  simp [ViewElem.indicesAt, ha, hb, hc, hd]

theorem indicesAt_5 {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat} {a b c d e : SymTerm}
    {xa xb xc xd xe : ℤ}
    (ha : evalInt env M a = some xa) (hb : evalInt env M b = some xb)
    (hc : evalInt env M c = some xc) (hd : evalInt env M d = some xd)
    (he : evalInt env M e = some xe) :
    ViewElem.indicesAt { view := v, indices := [a, b, c, d, e] } env M = some [xa, xb, xc, xd, xe] := by
  simp [ViewElem.indicesAt, ha, hb, hc, hd, he]

/-! ## 3. Modular Ring Homomorphism for `RunVal` (`EvalModRV`) -/

/-- `EvalModRV w rv env M t v`: `t` evaluates under `(rv, env, M)` to `v % 2^w`. -/
abbrev EvalModRV (w : Nat) (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (t : SymTerm) (v : ℤ) : Prop :=
  evalIntRV rv env M t = some (v % 2 ^ w)

theorem EvalModRV.of_evalIntRV {w : Nat} {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : SymTerm} {z : ℤ} (h : evalIntRV rv env M t = some z) (h0 : 0 ≤ z) (hlt : z < 2 ^ w) :
    EvalModRV w rv env M t z := by
  unfold EvalModRV
  rwa [Int.emod_eq_of_lt h0 hlt]

theorem EvalModRV.to_evalIntRV {w : Nat} {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : SymTerm} {v : ℤ} (h : EvalModRV w rv env M t v) (h0 : 0 ≤ v) (hlt : v < 2 ^ w) :
    evalIntRV rv env M t = some v := by
  unfold EvalModRV at h
  rwa [Int.emod_eq_of_lt h0 hlt] at h

theorem EvalModRV.congr {w : Nat} {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : SymTerm} {v₁ v₂ : ℤ} (h : EvalModRV w rv env M t v₁) (heq : v₁ % 2 ^ w = v₂ % 2 ^ w) :
    EvalModRV w rv env M t v₂ := by
  unfold EvalModRV at *
  rwa [← heq]

theorem EvalModRV.congr_eq {w : Nat} {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : SymTerm} {v₁ v₂ : ℤ} (h : EvalModRV w rv env M t v₁) (heq : v₁ = v₂) :
    EvalModRV w rv env M t v₂ :=
  heq ▸ h

theorem EvalModRV.add {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalModRV t.width.bits rv env M a x) (hb : EvalModRV t.width.bits rv env M b y) :
    EvalModRV t.width.bits rv env M (.app2 (.ibin .add t) a b) (x + y) := by
  unfold EvalModRV at *
  simp only [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
    ↓reduceIte, fn2_eval_add, Option.map_some, Option.some.injEq]
  rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]

theorem EvalModRV.sub {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalModRV t.width.bits rv env M a x) (hb : EvalModRV t.width.bits rv env M b y) :
    EvalModRV t.width.bits rv env M (.app2 (.ibin .sub t) a b) (x - y) := by
  unfold EvalModRV at *
  simp only [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
    ↓reduceIte, fn2_eval_sub, Option.map_some, Option.some.injEq]
  rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ← Int.sub_emod]

theorem EvalModRV.mulLo {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : ITy} {a b : SymTerm} {x y : ℤ}
    (ha : EvalModRV t.width.bits rv env M a x) (hb : EvalModRV t.width.bits rv env M b y) :
    EvalModRV t.width.bits rv env M (.app2 (.ibin .mulLo t) a b) (x * y) := by
  unfold EvalModRV at *
  simp only [evalIntRV, evalRunVal, Option.bind_eq_bind, evalRunVal_of_evalIntRV ha,
    evalRunVal_of_evalIntRV hb, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true,
    ↓reduceIte, fn2_eval_mulLo, Option.map_some, Option.some.injEq]
  rw [Int.mul_emod, Int.emod_emod, Int.emod_emod, ← Int.mul_emod]

theorem EvalModRV.shl_const {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {t : ITy} {a : SymTerm} {x : ℤ} {k : Nat} (hk : k ≤ t.width.bits)
    (ha : EvalModRV t.width.bits rv env M a x) :
    EvalModRV t.width.bits rv env M (.app2 (.shl t) a (.const k)) (x * 2 ^ k) := by
  unfold EvalModRV at *
  rw [evalIntRV_shl ha (evalIntRV_const rv env M k)]
  simp only [Int.toNat_natCast, Nat.min_eq_left hk, Option.some.injEq]
  exact mul_emod_left x (2 ^ k) (2 ^ t.width.bits)

theorem EvalModRV.cvt_widen_s {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ds : Bool} {sw dw : Width} {a : SymTerm} {x : ℤ}
    (ha : EvalModRV sw.bits rv env M a x)
    (hlo : -(2 ^ (sw.bits - 1) : ℤ) ≤ x) (hhi : x < 2 ^ (sw.bits - 1)) :
    EvalModRV dw.bits rv env M (.app1 (.cvt true sw ds dw dw) a) x := by
  unfold EvalModRV at *
  rw [evalIntRV_cvt ha]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Int.emod_emod,
    toSigned_emod_eq_self hlo hhi]

theorem EvalModRV.cvt_widen_u {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {ds : Bool} {sw dw : Width} {a : SymTerm} {x : ℤ}
    (ha : evalIntRV rv env M a = some x) (hx0 : 0 ≤ x) (hxl : x < 2 ^ sw.bits) :
    EvalModRV dw.bits rv env M (.app1 (.cvt false sw ds dw dw) a) x := by
  unfold EvalModRV
  rw [evalIntRV_cvt ha]
  simp only [Bool.false_eq_true, bne_self_eq_false, Bool.and_false, ↓reduceIte,
    Int.emod_eq_of_lt hx0 hxl, Int.emod_emod]

theorem EvalModRV.mulWide_s32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y : ℤ}
    (ha : EvalModRV 32 rv env M a x) (hb : EvalModRV 32 rv env M b y)
    (hxlo : -(2 ^ 31 : ℤ) ≤ x) (hxhi : x < 2 ^ 31)
    (hylo : -(2 ^ 31 : ℤ) ≤ y) (hyhi : y < 2 ^ 31) :
    EvalModRV 64 rv env M (.app2 (.mulWide ⟨.s, .w32⟩) a b) (x * y) := by
  unfold EvalModRV at *
  rw [evalIntRV_mulWide (by decide) ha hb]
  simp only [ITy.read, ↓reduceIte, Width.dbl, Width.bits, Option.some.injEq]
  rw [toSigned_w32_emod_eq_self hxlo hxhi, toSigned_w32_emod_eq_self hylo hyhi]

/-! ### `ViewElem.indicesAtRV` Builders (Arity 1..5) -/

theorem indicesAtRV_1 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a : SymTerm} {xa : ℤ} (ha : evalIntRV rv env M a = some xa) :
    ViewElem.indicesAtRV { view := v, indices := [a] } rv env M = some [xa] := by
  simp [ViewElem.indicesAtRV, ha]

theorem indicesAtRV_2 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b : SymTerm} {xa xb : ℤ}
    (ha : evalIntRV rv env M a = some xa) (hb : evalIntRV rv env M b = some xb) :
    ViewElem.indicesAtRV { view := v, indices := [a, b] } rv env M = some [xa, xb] := by
  simp [ViewElem.indicesAtRV, ha, hb]

theorem indicesAtRV_3 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c : SymTerm} {xa xb xc : ℤ}
    (ha : evalIntRV rv env M a = some xa) (hb : evalIntRV rv env M b = some xb)
    (hc : evalIntRV rv env M c = some xc) :
    ViewElem.indicesAtRV { view := v, indices := [a, b, c] } rv env M = some [xa, xb, xc] := by
  simp [ViewElem.indicesAtRV, ha, hb, hc]

theorem indicesAtRV_4 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c d : SymTerm} {xa xb xc xd : ℤ}
    (ha : evalIntRV rv env M a = some xa) (hb : evalIntRV rv env M b = some xb)
    (hc : evalIntRV rv env M c = some xc) (hd : evalIntRV rv env M d = some xd) :
    ViewElem.indicesAtRV { view := v, indices := [a, b, c, d] } rv env M = some [xa, xb, xc, xd] := by
  simp [ViewElem.indicesAtRV, ha, hb, hc, hd]

theorem indicesAtRV_5 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜} {v : Nat}
    {a b c d e : SymTerm} {xa xb xc xd xe : ℤ}
    (ha : evalIntRV rv env M a = some xa) (hb : evalIntRV rv env M b = some xb)
    (hc : evalIntRV rv env M c = some xc) (hd : evalIntRV rv env M d = some xd)
    (he : evalIntRV rv env M e = some xe) :
    ViewElem.indicesAtRV { view := v, indices := [a, b, c, d, e] } rv env M = some [xa, xb, xc, xd, xe] := by
  simp [ViewElem.indicesAtRV, ha, hb, hc, hd, he]

/-! ### General `RunVal` Monotonicity & Guard Elimination Lemmas -/

/-- Whether a `SymTerm` contains a `RunVal`-only leaf operator (`specElem`, `initShared`, `tripsOf`).
Unlike `hasRunExt`, this allows short-circuiting `.pbin .and` / `.pbin .or` because `evalRunVal`
strictly agrees with `SymTerm.evalVal (withRunVal rv env)` whenever the latter is defined. -/
def hasRunLeaf : SymTerm → Bool
  | .app1 (.specElem _ _) _ => true
  | .app1 (.initShared _) _ => true
  | .app1 (.cover _) _ => true
  | .app1 _ a => hasRunLeaf a
  | .app2 (.tripsOf _) _ _ => true
  | .app2 _ a b => hasRunLeaf a || hasRunLeaf b
  | .app3 (.reduce _ _) _ _ _ => true
  | .app3 _ a b c => hasRunLeaf a || hasRunLeaf b || hasRunLeaf c
  | _ => false

private theorem evalVal_pbin_or_int1 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {vb v : Val 𝕜} (h : Fn2.evalVal env M₀ (.pbin .or) (.int 1) vb = some v) :
    v = .int 1 := by
  cases vb with
  | int y =>
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      beq_self_eq_true, Bool.true_or, Option.map_some, Option.some.injEq] at h
    exact h.symm
  | num _ _ | pair _ _ =>
    simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
      Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd] at h
    exact h.symm

private theorem evalVal_pbin_and_int0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {vb v : Val 𝕜} (h : Fn2.evalVal env M₀ (.pbin .and) (.int 0) vb = some v) :
    v = .int 0 := by
  cases vb with
  | int y =>
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      show ((0 : ℤ) == 1) = false from rfl, Bool.false_and, Option.map_some, Option.some.injEq] at h
    exact h.symm
  | num _ _ | pair _ _ =>
    simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
      Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd] at h
    exact h.symm

theorem evalRunVal_of_evalVal_noRunLeaf (rv : RunVal 𝕜) (M₀ : Mem 𝕜) :
    ∀ (x : SymTerm) (env : Var → Option (Val 𝕜)) (v : Val 𝕜),
      hasRunLeaf x = false → x.evalVal (withRunVal rv env) M₀ = some v →
      evalRunVal rv env M₀ x = some v
  | .const _, _, _, _, he => he
  | .unknown, _, _, _, he => he
  | .var _, _, _, _, he => he
  | .app1 f a, env, v, hno, he => by
    cases f with
    | specElem _ _ | initShared _ | cover _ => simp [hasRunLeaf] at hno
    | _ =>
      simp only [hasRunLeaf] at hno
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, hva, hres⟩ := he
      simp only [evalRunVal, Option.bind_eq_bind,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ a env va hno hva, Option.bind_some]
      exact hres
  | .app2 f a b, env, v, hno, he => by
    cases f with
    | tripsOf _ => simp [hasRunLeaf] at hno
    | pbin op =>
      simp only [hasRunLeaf, Bool.or_eq_false_iff] at hno
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, hva, vb, hvb, hres⟩ := he
      have ha' := evalRunVal_of_evalVal_noRunLeaf rv M₀ a env va hno.1 hva
      have hb' := evalRunVal_of_evalVal_noRunLeaf rv M₀ b env vb hno.2 hvb
      cases op with
      | or =>
        simp only [evalRunVal, ha']
        cases va with
        | int x =>
          by_cases hx1 : x = 1
          · subst hx1
            have hv1 := evalVal_pbin_or_int1 hres
            subst hv1; rfl
          · simp [hx1, hb', hres]
        | num _ _ | pair _ _ => simp [hb', hres]
      | and =>
        simp only [evalRunVal, ha']
        cases va with
        | int x =>
          by_cases hx0 : x = 0
          · subst hx0
            have hv0 := evalVal_pbin_and_int0 hres
            subst hv0; rfl
          · simp [hx0, hb', hres]
        | num _ _ | pair _ _ => simp [hb', hres]
      | xor =>
        simp only [evalRunVal, Option.bind_eq_bind, ha', hb', Option.bind_some]
        exact hres
    | _ =>
      simp only [hasRunLeaf, Bool.or_eq_false_iff] at hno
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, hva, vb, hvb, hres⟩ := he
      simp only [evalRunVal, Option.bind_eq_bind,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ a env va hno.1 hva,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ b env vb hno.2 hvb, Option.bind_some]
      exact hres
  | .app3 f a b c, env, v, hno, he => by
    cases f with
    | selp =>
      simp only [hasRunLeaf, Bool.or_eq_false_iff] at hno
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨vc, hvc, hres⟩ := he
      simp only [evalRunVal, Option.bind_eq_bind,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ a env vc hno.1.1 hvc, Option.bind_some]
      split_ifs at hres ⊢
      · exact evalRunVal_of_evalVal_noRunLeaf rv M₀ b env v hno.1.2 hres
      · exact evalRunVal_of_evalVal_noRunLeaf rv M₀ c env v hno.2 hres
    | wgElemOf g s w =>
      simp only [hasRunLeaf, Bool.or_eq_false_iff] at hno
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, hva, vb, hvb, vc, hvc, hres⟩ := he
      simp only [evalRunVal, Option.bind_eq_bind,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ a env va hno.1.1 hva,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ b env vb hno.1.2 hvb,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ c env vc hno.2 hvc, Option.bind_some]
      exact hres
    | familyReadOf g s fn =>
      simp only [hasRunLeaf, Bool.or_eq_false_iff] at hno
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, hva, vb, hvb, hres⟩ := he
      simp only [evalRunVal, Option.bind_eq_bind,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ a env va hno.1.1 hva,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ b env vb hno.1.2 hvb, Option.bind_some]
      exact hres
    | reduce _ _ => simp [hasRunLeaf] at hno
    | _ =>
      simp only [hasRunLeaf, Bool.or_eq_false_iff] at hno
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨va, hva, vb, hvb, vc, hvc, hres⟩ := he
      simp only [evalRunVal, Option.bind_eq_bind,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ a env va hno.1.1 hva,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ b env vb hno.1.2 hvb,
        evalRunVal_of_evalVal_noRunLeaf rv M₀ c env vc hno.2 hvc, Option.bind_some]
      exact hres

theorem evalIntRV_of_evalInt_noRunLeaf {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {z : ℤ} (hno : hasRunLeaf x = false)
    (he : evalInt (withRunVal rv env) M₀ x = some z) :
    evalIntRV rv env M₀ x = some z := by
  simp [evalIntRV, evalRunVal_of_evalVal_noRunLeaf rv M₀ x env (.int z) hno (evalVal_of_evalInt he)]

theorem EvalModRV.of_evalMod_noRunLeaf {w : Nat} {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} {v : ℤ} (hno : hasRunLeaf x = false)
    (he : EvalMod w (withRunVal rv env) M₀ x v) :
    EvalModRV w rv env M₀ x v :=
  evalIntRV_of_evalInt_noRunLeaf hno he

theorem holdsInRV_iff_of_evalInt_noRunLeaf {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {c : SymTerm} {z : ℤ} (hno : hasRunLeaf c = false)
    (he : evalInt (withRunVal rv env) M₀ c = some z) :
    HoldsInRV rv env M₀ c ↔ z = 1 :=
  holdsInRV_iff_evalIntRV (evalIntRV_of_evalInt_noRunLeaf hno he)

theorem evalInt_withRunVal_cutValue {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {s : Nat} {w : Width} {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt (withRunVal rv env) M₀ a = some va)
    (hb : evalInt (withRunVal rv env) M₀ b = some vb) :
    evalInt (withRunVal rv env) M₀ (.app2 (.cutValue s w) a b) = some (rv.cuts s va vb) := by
  rw [evalInt, SymTerm.evalVal]
  simp [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Fn2.evalVal, withRunVal]

/-! ## 3. General `bumpLast`, `output_places`, Lowered `pre`, and 4D TMA Helpers -/

theorem bumpLast_zero : ∀ l : List ℤ, bumpLast l 0 = l
  | [] => rfl
  | [a] => by simp [bumpLast]
  | a :: b :: rest => by
    simp only [bumpLast]
    exact congrArg (a :: ·) (bumpLast_zero (b :: rest))

theorem bumpLast_append (p : List ℤ) (d : ℤ) (k : Nat) :
    bumpLast (p ++ [d]) k = p ++ [d + (k : ℤ)] := by
  induction p with
  | nil => simp [bumpLast]
  | cons a rest ih =>
    cases rest with
    | nil => simp [bumpLast]
    | cons b rs =>
      simp only [List.cons_append, bumpLast]
      exact congrArg (a :: ·) ih

theorem aligned4_overlap_eq {a₁ a₂ base : ℤ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂)
    (hm1 : a₁ % 4 = base % 4) (hm2 : a₂ % 4 = base % 4)
    (hmeet : a₁.toNat = a₂.toNat ∨ (a₁.toNat < a₂.toNat + 4 ∧ a₂.toNat < a₁.toNat + 4)) :
    a₂.toNat = a₁.toNat := by
  omega

theorem eval_eq_of_no_cellsRead (binding : Binding) (params : List Param) (L : Launch 𝕜)
    (M₁ : CellFnMem 𝕜) (M₀ : Mem 𝕜) (e : Layout.Expr)
    (h : cellsRead binding params L M₀ e = []) :
    eval binding params L M₁ e = eval binding params L M₀ e := by
  apply eval_eq_of_cellsRead binding params L M₁ M₀
  intro c hc
  rw [h] at hc
  cases hc

theorem cellsRead_ite_of_nil (binding : Binding) (params : List Param) (L : Launch 𝕜)
    {μ : Type} [MemRead μ 𝕜] (M₀ : μ) (c a b : Layout.Expr)
    (hc : cellsRead binding params L M₀ c = [])
    (ha : cellsRead binding params L M₀ a = [])
    (hb : cellsRead binding params L M₀ b = []) :
    cellsRead binding params L M₀ (.ite c a b) = [] := by
  simp only [cellsRead, hc, ha, hb, List.nil_append, ite_self]
  split
  · rfl
  · rfl
  · split <;> rfl

theorem cellsRead_and_of_nil (binding : Binding) (params : List Param) (L : Launch 𝕜)
    {μ : Type} [MemRead μ 𝕜] (M₀ : μ) (a b : Layout.Expr)
    (ha : cellsRead binding params L M₀ a = [])
    (hb : cellsRead binding params L M₀ b = []) :
    cellsRead binding params L M₀ (.and a b) = [] := by
  simp only [cellsRead, ha, hb, List.nil_append, ite_self]
  split <;> rfl

theorem cellsRead_or_of_nil (binding : Binding) (params : List Param) (L : Launch 𝕜)
    {μ : Type} [MemRead μ 𝕜] (M₀ : μ) (a b : Layout.Expr)
    (ha : cellsRead binding params L M₀ a = [])
    (hb : cellsRead binding params L M₀ b = []) :
    cellsRead binding params L M₀ (.or a b) = [] := by
  simp only [cellsRead, ha, hb, List.nil_append, ite_self]
  split <;> rfl

theorem expr_get_lit0 (s : String) :
    (Layout.Expr.get (Layout.Expr.var s) (Layout.Expr.lit 0)).toString = s ++ "[0]" := by
  simp [Layout.Expr.toString, String.append_assoc]; rfl

theorem expr_get_lit1 (s : String) :
    (Layout.Expr.get (Layout.Expr.var s) (Layout.Expr.lit 1)).toString = s ++ "[1]" := by
  simp [Layout.Expr.toString, String.append_assoc]; rfl

theorem expr_get_lit2 (s : String) :
    (Layout.Expr.get (Layout.Expr.var s) (Layout.Expr.lit 2)).toString = s ++ "[2]" := by
  simp [Layout.Expr.toString, String.append_assoc]; rfl

theorem expr_get_lit3 (s : String) :
    (Layout.Expr.get (Layout.Expr.var s) (Layout.Expr.lit 3)).toString = s ++ "[3]" := by
  simp [Layout.Expr.toString, String.append_assoc]; rfl

theorem signedBits_eq_of_nonneg {w : Width} {raw v : ℤ}
    (h0 : 0 ≤ raw) (hlt : raw < 2 ^ w.bits) (hv0 : 0 ≤ v)
    (heq : signedBits w raw = v) : v < 2 ^ (w.bits - 1) ∧ raw = v := by
  unfold signedBits at heq
  have hp : (2 : ℤ) ^ w.bits = 2 * 2 ^ (w.bits - 1) := by cases w <;> decide
  split_ifs at heq <;> omega

theorem opt_map_signed_eq_int {o : Option ℤ} {v : ℤ}
    (h : Option.map (fun x => (SrcValue.int (𝕜 := 𝕜) (signedBits .w32 x))) o = some (.int v) ∨
      ∃ r : ExtReal 𝕜,
        Option.map (fun x => (SrcValue.int (𝕜 := 𝕜) (signedBits .w32 x))) o = some (.real r) ∧
        r = ((v : 𝕜) : ExtReal 𝕜)) :
    ∃ raw, o = some raw ∧ signedBits .w32 raw = v := by
  cases o with
  | none => simp at h
  | some raw =>
    simp only [Option.map_some, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and,
      exists_false, or_false] at h
    exact ⟨raw, rfl, h⟩

/-- O(|AST|) non-zero predicate for lowered `Spec.Lowering.eval` preconditions (avoids exponential
`simp` expansion of nested `.and` / `.ite` expressions). -/
def LoweredEvalNz (binding : Binding) (params : List Param) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (e : Layout.Expr) : Prop :=
  ∃ v, eval binding params L M₀ e = some v ∧ ∃ z, v.toInt = some z ∧ z ≠ 0

theorem loweredEvalNz_and {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr} (h : LoweredEvalNz binding params L M₀ (a.and b)) :
    LoweredEvalNz binding params L M₀ a ∧ LoweredEvalNz binding params L M₀ b := by
  obtain ⟨v, hv, z, hzv, hnz⟩ := h
  simp only [Spec.Lowering.eval, Option.bind_eq_bind, Option.pure_def] at hv
  cases ha : eval binding params L M₀ a with
  | none => simp [ha] at hv
  | some va =>
    simp only [ha, Option.bind_some] at hv
    cases hva : va.toInt with
    | none => simp [hva] at hv
    | some za =>
      simp only [hva, Option.bind_some] at hv
      split_ifs at hv with hza
      · injection hv with hv; subst hv; simp [SrcValue.toInt] at hzv; omega
      · cases hb : eval binding params L M₀ b with
        | none => simp [hb] at hv
        | some vb =>
          simp only [hb, Option.bind_some] at hv
          cases hvb : vb.toInt with
          | none => simp [hvb] at hv
          | some zb =>
            simp only [hvb, Option.bind_some, Option.some.injEq] at hv
            subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
            split_ifs at hzv with hzb
            · exact ⟨⟨va, ha, za, hva, hza⟩, ⟨vb, hb, zb, hvb, hzb⟩⟩
            · omega

theorem loweredHolds_ite_nz {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {c a b : Layout.Expr} {v : ℤ} {rv : ExtReal 𝕜}
    (hc : LoweredEvalNz binding params L M₀ c)
    (h : eval binding params L M₀ (c.ite a b) = some (.int v) ∨
      ∃ r : ExtReal 𝕜, eval binding params L M₀ (c.ite a b) = some (.real r) ∧ r = rv) :
    eval binding params L M₀ a = some (.int v) ∨
      ∃ r : ExtReal 𝕜, eval binding params L M₀ a = some (.real r) ∧ r = rv := by
  obtain ⟨vc, hvc, zc, hzc, hznz⟩ := hc
  rcases h with h | ⟨r, hr, hreq⟩
  · left
    rw [Spec.Lowering.eval, hvc] at h
    cases vc with
    | str _ => simp [SrcValue.toInt] at hzc
    | _ => simp only [hzc, Option.bind_eq_bind, Option.bind_some, hznz, ne_eq, not_false_eq_true, ite_true] at h; exact h
  · right
    rw [Spec.Lowering.eval, hvc] at hr
    cases vc with
    | str _ => simp [SrcValue.toInt] at hzc
    | _ => simp only [hzc, Option.bind_eq_bind, Option.bind_some, hznz, ne_eq, not_false_eq_true, ite_true] at hr; exact ⟨r, hr, hreq⟩

theorem loweredHolds_ite_zero {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {c a b : Layout.Expr} {v : ℤ} {rv : ExtReal 𝕜}
    (hc : eval binding params L M₀ c = some (.int 0))
    (h : eval binding params L M₀ (c.ite a b) = some (.int v) ∨
      ∃ r : ExtReal 𝕜, eval binding params L M₀ (c.ite a b) = some (.real r) ∧ r = rv) :
    eval binding params L M₀ b = some (.int v) ∨
      ∃ r : ExtReal 𝕜, eval binding params L M₀ b = some (.real r) ∧ r = rv := by
  rcases h with h | ⟨r, hr, hreq⟩
  · left; rw [Spec.Lowering.eval, hc] at h; simp [SrcValue.toInt] at h; exact h
  · right; rw [Spec.Lowering.eval, hc] at hr; simp [SrcValue.toInt] at hr; exact ⟨r, hr, hreq⟩

theorem loweredHolds_and_nz {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr} {rv : ExtReal 𝕜}
    (h : eval binding params L M₀ (a.and b) = some (.int 1) ∨
      ∃ r : ExtReal 𝕜, eval binding params L M₀ (a.and b) = some (.real r) ∧ r = rv) :
    LoweredEvalNz binding params L M₀ a ∧ LoweredEvalNz binding params L M₀ b := by
  rcases h with h | ⟨r, hr, _⟩
  · exact loweredEvalNz_and ⟨.int 1, h, 1, rfl, one_ne_zero⟩
  · exfalso
    simp only [Spec.Lowering.eval, Option.bind_eq_bind, Option.pure_def] at hr
    cases ha : eval binding params L M₀ a with
    | none => simp [ha] at hr
    | some va =>
      simp only [ha, Option.bind_some] at hr
      cases hva : va.toInt with
      | none => simp [hva] at hr
      | some za =>
        simp only [hva, Option.bind_some] at hr
        split_ifs at hr with hza
        · simp at hr
        · cases hb : eval binding params L M₀ b with
          | none => simp [hb] at hr
          | some vb =>
            simp only [hb, Option.bind_some] at hr
            cases hvb : vb.toInt with
            | none => simp [hvb] at hr
            | some zb => simp [hvb] at hr

theorem loweredEvalNz_eq {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr} (h : LoweredEvalNz binding params L M₀ (a.eq b)) :
    ∃ va vb z, eval binding params L M₀ a = some va ∧ eval binding params L M₀ b = some vb ∧
      va.toInt = some z ∧ vb.toInt = some z := by
  obtain ⟨v, hv, z, hzv, hnz⟩ := h
  simp only [Spec.Lowering.eval, Spec.Lowering.intOp, Option.bind_eq_bind, Option.pure_def] at hv
  cases ha : eval binding params L M₀ a with
  | none => simp [ha] at hv
  | some va =>
    cases hb : eval binding params L M₀ b with
    | none => simp [ha, hb] at hv
    | some vb =>
      simp only [ha, hb, Option.bind_some] at hv
      cases hva : va.toInt with
      | none => simp [hva] at hv
      | some ia =>
        cases hvb : vb.toInt with
        | none => simp [hva, hvb] at hv
        | some ib =>
          simp only [hva, hvb, Option.bind_some, Option.some.injEq] at hv
          subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
          split_ifs at hzv with heq
          · exact ⟨va, vb, ia, rfl, rfl, hva, by rw [hvb, heq]⟩
          · omega

theorem loweredEvalNz_lt_int {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr} {ia ib : ℤ}
    (h : LoweredEvalNz binding params L M₀ (a.lt b))
    (ha : eval binding params L M₀ a = some (.int ia))
    (hb : eval binding params L M₀ b = some (.int ib)) :
    ia < ib := by
  obtain ⟨v, hv, z, hzv, hnz⟩ := h
  simp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Lowering.SrcValue.toInt,
    ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hv
  subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
  split_ifs at hzv with hlt
  · exact hlt
  · omega

theorem loweredEvalNz_le_int {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr} {ia ib : ℤ}
    (h : LoweredEvalNz binding params L M₀ (a.le b))
    (ha : eval binding params L M₀ a = some (.int ia))
    (hb : eval binding params L M₀ b = some (.int ib)) :
    ia ≤ ib := by
  obtain ⟨v, hv, z, hzv, hnz⟩ := h
  simp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Lowering.SrcValue.toInt,
    ha, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hv
  subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
  split_ifs at hzv with hle
  · exact hle
  · omega

/-- General 4D TMA descriptor facts parameterized by element width (`w16` for bf16/fp16, `w8` for e4m3). -/
structure TMap4FactsW (L : Launch 𝕜) (elemW : Width) (off d0 d1 d2 d3 : Nat)
    (m : TensorMap) (s0 s1 s2 : Nat) : Prop where
  htmap : L.tmaps off = some m
  helem : m.elem = elemW
  hdims : m.dims = [d0, d1, d2, d3]
  hbase : m.base < 2 ^ 64
  hstr  : m.strides = [s0, s1, s2]
  hs0m  : s0 % 16 = 0
  hs0   : s0 < 2 ^ 40
  hs1m  : s1 % 16 = 0
  hs1   : s1 < 2 ^ 40
  hs2m  : s2 % 16 = 0
  hs2   : s2 < 2 ^ 40

theorem extract_tmap4W_of_box4 {L : Launch 𝕜} (hT : TmaMapsFit L)
    {elemW : Width} {off d0 d1 d2 d3 : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m) (helem : m.elem = elemW) (hbox : m.box.length = 4)
    (hd0 : m.dims[0]? = some d0) (hd1 : m.dims[1]? = some d1)
    (hd2 : m.dims[2]? = some d2) (hd3 : m.dims[3]? = some d3) :
    ∃ s0 s1 s2, TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2 := by
  have hmw := hT off m hm
  have hwf := hmw.1
  have hdlen : m.dims.length = 4 := by
    unfold TensorMap.wellFormed at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    omega
  have hdims : m.dims = [d0, d1, d2, d3] := by
    cases hd : m.dims with
    | nil => simp [hd] at hdlen
    | cons a0 r1 =>
      cases r1 with
      | nil => simp [hd] at hdlen
      | cons a1 r2 =>
        cases r2 with
        | nil => simp [hd] at hdlen
        | cons a2 r3 =>
          cases r3 with
          | nil => simp [hd] at hdlen
          | cons a3 r4 =>
            cases r4 with
            | nil =>
              simp only [hd, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hd0 hd1 hd2 hd3
              rw [hd0, hd1, hd2, hd3]
            | cons _ _ => simp [hd] at hdlen
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
  rw [hdims] at hslen
  cases hs : m.strides with
  | nil => simp [hs] at hslen
  | cons s0 r1 =>
    cases r1 with
    | nil => simp [hs] at hslen
    | cons s1 r2 =>
      cases r2 with
      | nil => simp [hs] at hslen
      | cons s2 r3 =>
        cases r3 with
        | nil =>
          have f0 := hsf s0 (by simp [hs])
          have f1 := hsf s1 (by simp [hs])
          have f2 := hsf s2 (by simp [hs])
          exact ⟨s0, s1, s2, ⟨hm, helem, hdims, hmw.2.1, hs, f0.1, f0.2, f1.1, f1.2, f2.1, f2.2⟩⟩
        | cons _ _ => simp [hs] at hslen

theorem TMap4FactsW.eval_base {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 : Nat}
    {m : TensorMap} {s0 s1 s2 : Nat} (tm : TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapBase off) = launchEnv L (.tmapBase off)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapBase off)) = some (m.base : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap]

theorem TMap4FactsW.eval_dim0 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 : Nat}
    {m : TensorMap} {s0 s1 s2 : Nat} (tm : TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 0) = launchEnv L (.tmapDim off 0)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 0)) = some (d0 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap4FactsW.eval_dim1 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 : Nat}
    {m : TensorMap} {s0 s1 s2 : Nat} (tm : TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 1) = launchEnv L (.tmapDim off 1)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 1)) = some (d1 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap4FactsW.eval_dim2 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 : Nat}
    {m : TensorMap} {s0 s1 s2 : Nat} (tm : TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 2) = launchEnv L (.tmapDim off 2)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 2)) = some (d2 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap4FactsW.eval_dim3 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 : Nat}
    {m : TensorMap} {s0 s1 s2 : Nat} (tm : TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapDim off 3) = launchEnv L (.tmapDim off 3)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapDim off 3)) = some (d3 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hdims]

theorem TMap4FactsW.eval_stride1 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 : Nat}
    {m : TensorMap} {s0 s1 s2 : Nat} (tm : TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapStride off 1) = launchEnv L (.tmapStride off 1)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapStride off 1)) = some (s0 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hstr]

theorem TMap4FactsW.eval_stride2 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 : Nat}
    {m : TensorMap} {s0 s1 s2 : Nat} (tm : TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapStride off 2) = launchEnv L (.tmapStride off 2)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapStride off 2)) = some (s1 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hstr]

theorem TMap4FactsW.eval_stride3 {L : Launch 𝕜} {elemW : Width} {off d0 d1 d2 d3 : Nat}
    {m : TensorMap} {s0 s1 s2 : Nat} (tm : TMap4FactsW L elemW off d0 d1 d2 d3 m s0 s1 s2)
    {env : Var → Option (Val 𝕜)} (henv : env (.tmapStride off 3) = launchEnv L (.tmapStride off 3)) (M₀ : Mem 𝕜) :
    evalInt env M₀ (.var (.tmapStride off 3)) = some (s2 : ℤ) := by
  simp [evalInt, SymTerm.evalVal, henv, launchEnv, threadEnv, tm.htmap, tm.hstr]

theorem mod64_tma4_addr (bytes base c0 c1 c2 c3 s0 s1 s2 : ℤ)
    (_hb : 0 < bytes) (hs0 : s0 % bytes = 0) (hs1 : s1 % bytes = 0) (hs2 : s2 % bytes = 0) :
    (base + c0 * bytes + c1 * (s0 / bytes * bytes) + c2 * (s1 / bytes * bytes) + c3 * (s2 / bytes * bytes)) % 2 ^ 64 =
      (base + (c3 * (s2 / bytes) + c1 * (s0 / bytes) + c2 * (s1 / bytes) + c0) * bytes) % 2 ^ 64 := by
  congr 1
  have h0 : s0 / bytes * bytes = s0 := by
    have := Int.emod_add_mul_ediv s0 bytes; rw [hs0, zero_add, mul_comm] at this; exact this
  have h1 : s1 / bytes * bytes = s1 := by
    have := Int.emod_add_mul_ediv s1 bytes; rw [hs1, zero_add, mul_comm] at this; exact this
  have h2 : s2 / bytes * bytes = s2 := by
    have := Int.emod_add_mul_ediv s2 bytes; rw [hs2, zero_add, mul_comm] at this; exact this
  linarith

theorem mod64_signed64_stride (bytes base s1 s2 a b c : ℤ) :
    (base + (a * signedBits .w64 s1 + b * signedBits .w64 s2 + c) * bytes) % 2 ^ 64 =
      (base + (a * s1 + b * s2 + c) * bytes) % 2 ^ 64 := by
  have hs1 : signedBits .w64 s1 % 2 ^ 64 = s1 % 2 ^ 64 := by
    simp only [signedBits, Width.bits]; split_ifs <;> omega
  have hs2 : signedBits .w64 s2 % 2 ^ 64 = s2 % 2 ^ 64 := by
    simp only [signedBits, Width.bits]; split_ifs <;> omega
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, signedBits .w64 s1 = s1 + k1 * 2 ^ 64 :=
    ⟨(signedBits .w64 s1 - s1) / 2 ^ 64, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℤ, signedBits .w64 s2 = s2 + k2 * 2 ^ 64 :=
    ⟨(signedBits .w64 s2 - s2) / 2 ^ 64, by omega⟩
  rw [hk1, hk2]
  have hmul : base + (a * (s1 + k1 * 2 ^ 64) + b * (s2 + k2 * 2 ^ 64) + c) * bytes =
      (base + (a * s1 + b * s2 + c) * bytes) + (a * k1 + b * k2) * bytes * 2 ^ 64 := by ring
  rw [hmul, Int.add_mul_emod_self_right]

theorem int_land_mask_eq {x : ℤ} {k : Nat} (hx0 : 0 ≤ x) (hxl : x < 2 ^ k) :
    ((x.toNat &&& (2 ^ k - 1) : ℕ) : ℤ) = x := by
  rw [int_natCast_and_pow2_sub_one, Int.toNat_of_nonneg hx0, Int.emod_eq_of_lt hx0 hxl]

theorem int_lor_add_pow2 {a b : ℤ} {k : Nat} (ha0 : 0 ≤ a) (ha : a < 2 ^ k) (hb0 : 0 ≤ b) :
    ((a.toNat ||| (b * 2 ^ k).toNat : ℕ) : ℤ) = b * 2 ^ k + a := by
  lift a to ℕ using ha0
  lift b to ℕ using hb0
  have haN : a < 2 ^ k := by exact_mod_cast ha
  have hbm : ((b : ℤ) * 2 ^ k).toNat = b * 2 ^ k := by
    rw [show (b : ℤ) * 2 ^ k = ((b * 2 ^ k : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  rw [Int.toNat_natCast, hbm]
  have h2 : a ||| (b * 2 ^ k) = b * 2 ^ k + a := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, show (b * 2 ^ k).testBit i = (b <<< k).testBit i by rw [Nat.shiftLeft_eq],
      Nat.testBit_shiftLeft, Nat.mul_comm b (2 ^ k)]
    by_cases hi : i < k
    · have h1 : (2 ^ k * b + a).testBit i = a.testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (2 ^ k * b + a) / 2 ^ i = 2 ^ (k - i) * b + a / 2 ^ i := by
          have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
          rw [hk, Nat.mul_assoc, Nat.mul_add_div (Nat.two_pow_pos i)]
        have heven : 2 ∣ 2 ^ (k - i) := by
          cases hki : k - i with | zero => omega | succ m => simp [Nat.pow_succ]
        rw [hdiv]
        obtain ⟨q, hq⟩ := heven
        rw [hq, Nat.mul_assoc]; simp [Nat.add_mod]
      simp [hi, h1]
    · have hki : k ≤ i := Nat.le_of_not_lt hi
      have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hki
      have htb : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le haN hpow)
      have h1 : (2 ^ k * b + a).testBit i = b.testBit (i - k) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hi' : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hki]
        rw [hi', ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt haN, Nat.add_zero]
      simp [hki, htb, h1]
  rw [h2]; push_cast; ring

theorem loweredEvalNz_eq_left_int {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr} {z : ℤ}
    (h : LoweredEvalNz binding params L M₀ (a.eq b))
    (hb : eval binding params L M₀ b = some (.int z)) :
    ∃ va, eval binding params L M₀ a = some va ∧ va.toInt = some z := by
  obtain ⟨va, vb, z', hva, hvb, hza, hzb⟩ := loweredEvalNz_eq h
  rw [hb] at hvb; rcases Option.some.inj hvb with rfl
  simp only [SrcValue.toInt, Option.some.injEq] at hzb
  exact ⟨va, hva, hzb ▸ hza⟩

theorem loweredEvalNz_eq_trans_int {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b c : Layout.Expr} {z : ℤ}
    (hab : LoweredEvalNz binding params L M₀ (a.eq b))
    (hbc : LoweredEvalNz binding params L M₀ (b.eq c))
    (hc : eval binding params L M₀ c = some (.int z)) :
    ∃ va, eval binding params L M₀ a = some va ∧ va.toInt = some z := by
  obtain ⟨va, vb, z1, hva, hvb, hza, hzb1⟩ := loweredEvalNz_eq hab
  obtain ⟨vb', hvb', hzb2⟩ := loweredEvalNz_eq_left_int hbc hc
  rw [hvb] at hvb'; rcases Option.some.inj hvb' with rfl
  rw [hzb1] at hzb2; rcases Option.some.inj hzb2 with rfl
  exact ⟨va, hva, hza⟩

theorem tmap_dim_of_eq {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {m : TensorMap} {k d : Nat} {a rhs : Layout.Expr}
    (h : LoweredEvalNz binding params L M₀ (a.eq rhs))
    (ha : eval binding params L M₀ a = (m.dims[k]?).map (fun x : ℕ => SrcValue.int (x : ℤ)))
    (hr : eval binding params L M₀ rhs = some (.int (d : ℤ))) :
    m.dims[k]? = some d := by
  obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int h hr
  rw [ha] at hva
  cases hd : m.dims[k]? with
  | none => simp [hd] at hva
  | some v =>
    simp only [hd, Option.map_some, Option.some.injEq] at hva
    subst hva; simp only [SrcValue.toInt, Option.some.injEq] at hza
    congr 1; omega

theorem tmap_dim_of_eq2 {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {m : TensorMap} {k d : Nat} {a b c : Layout.Expr}
    (hab : LoweredEvalNz binding params L M₀ (a.eq b))
    (hbc : LoweredEvalNz binding params L M₀ (b.eq c))
    (ha : eval binding params L M₀ a = (m.dims[k]?).map (fun x : ℕ => SrcValue.int (x : ℤ)))
    (hc : eval binding params L M₀ c = some (.int (d : ℤ))) :
    m.dims[k]? = some d := by
  obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_trans_int hab hbc hc
  rw [ha] at hva
  cases hd : m.dims[k]? with
  | none => simp [hd] at hva
  | some v =>
    simp only [hd, Option.map_some, Option.some.injEq] at hva
    subst hva; simp only [SrcValue.toInt, Option.some.injEq] at hza
    congr 1; omega

theorem intAt_signed_of_eq {L : Launch 𝕜} {off : Nat} {w : Width} {z : ℤ} {va : SrcValue 𝕜}
    (h : (MemRead.intAt? L.param off w).map (fun r => SrcValue.int (signedBits w r)) = some va)
    (hza : va.toInt = some z) :
    ∃ r, MemRead.intAt? L.param off w = some r ∧ signedBits w r = z := by
  cases hr : MemRead.intAt? L.param off w with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    subst h; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact ⟨r, rfl, hza⟩

theorem boxOneWriterElems_of_span_one {S : MemSpec 𝕜} {E : StructuralSummary}
    {w₁ w₂ : WriteEventSummary}
    (hsp1 : w₁.span = 1) (hsp2 : w₂.span = 1)
    (hby : w₂.elem.view = w₁.elem.view → w₂.bytes = w₁.bytes) :
    E.BoxOneWriterElems S w₁ w₂ := by
  intro L M₀ sz s i cuts hL hT hM hSp hp hcuts layout hlay o ho hview
    cid cid' t t' iter₁ iter₂ box₁ box₂ hg hg' hit₁ hit₂ hb₁ hb₂ hg₁ hg₂
    idx₁ hi₁ hsh₁ idx₂ hi₂ hsh₂ k₁ hk₁ k₂ hk₂ he
  rw [hsp1] at hk₁; rw [hsp2] at hk₂
  have hk10 : k₁ = 0 := by omega
  have hk20 : k₂ = 0 := by omega
  subst hk10; subst hk20
  simp only [bumpLast_zero] at he
  exact ⟨he.symm, by rw [hsp1, hsp2], hby hview⟩

theorem boxOneWriterPadding_contra_noBuffer {S : MemSpec 𝕜} {E : StructuralSummary}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : S.Sizes} {s : S.State sz} {i : S.In sz} {cuts : CutVal}
    {layout} (hlay : (S.spec sz).Layout = some layout)
    {w : WriteEventSummary} (hw : E.BoxWriteEventLands S L M₀ sz s i cuts w)
    {o : TensorLayout (Outcome (S.State sz) (S.In sz) (S.Out sz))}
    (ho : layout.outputs[w.elem.view]? = some o)
    (hnoBuf : o.hasBuffer S.binding S.params L = false)
    {cid : Dim3} {t iter box : Nat} {idx : List ℤ}
    (hg : InGrid L E.ntid cid t)
    (hit : LoopSummary.InIteration w.loop (cutThreadEnv cuts L cid t) M₀ iter)
    (hb : InBox w.boxElems box)
    (hgd : HoldsIn (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ w.guard)
    (hidx : w.elem.indicesAt (cutIterBoxEnv cuts L cid t w.loop iter w.boxElems box) M₀ = some idx)
    (hpad : ∀ k < w.span, ¬ o.shape.InShape (bumpLast idx k)) : False := by
  obtain ⟨_, hl⟩ := hw cid t hg
  obtain ⟨o', ho', _, _, idx', hidx', _, _, hsp, _, hcase⟩ := hl iter hit box hb hgd layout hlay
  rw [ho, Option.some.injEq] at ho'; subst ho'
  rw [hidx, Option.some.injEq] at hidx'; subst hidx'
  rcases hcase with hsh | ⟨hbuf, _⟩
  · exact hpad 0 hsp (hsh 0 hsp).1
  · rw [hnoBuf] at hbuf; exact Bool.noConfusion hbuf

end EvalReplay
end PtxSem.Symbolic.Reconstruct.StructuralReplay
