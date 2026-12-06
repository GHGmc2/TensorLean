import Reconstruct.DlfDrf.LoopDrf

/-!
# General 2D Constant-Trip Inner-Loop Proof-Tracked DRF Replay Kernel (`Reconstruct.DlfDrf.PipeDrf2D`)

Release-clean (`ProofCore`-only) general replay kernel for `DrfSummary.TrackedSharedDRF`
on Hopper SM90 persistent pipelined kernels with:
1. **Modular stage-index address evaluation (`ModVal.modP P r bound`)**: evaluates arbitrary pure
   PTX arithmetic over `iter 0` and `iter 1` with modular congruence `(z % P = r, 0 ≤ z < bound)`
   (e.g. `((iter 0 * 4) % 6 + (iter 1 * 4) % 6) % 6` for 6-stage SM90 circular buffers) to exact
   integers via vectorized SWAR/GMP-SIMD `SymDag`.
2. **2D sync anchors (`Anchor2D`) inside constant-trip `.loop 1`** (reusing `Aff3.aX` for the
   bounded nonnegative inner super-iteration `0 ≤ x ≤ xMax`) and dynamic affine `wgIssue`/`wgWait`
   anchors (`wgObjId w r`).
3. **Warpgroup-wide WGMMA completion (`EvAtOrAfterDone` branch 3, PTX ISA §9.7.14.6)**: a chain
   starting at `wgIssue w r` (on consumer thread `t₁`) → `wgWait w r` (on any warpgroup thread
   `tMid`, e.g. elect thread) ≤_prog `mbarArrive empty_mbar` → `mbarWaitParity` (on producer `t₂`)
   discharges async WGMMA reads faithfully through `SyncModel.Before`.
4. **2D outer/inner linear sync domains**: discharges `(j₁ < j₂)` and `(j₁ > j₂)` with a single
   worst-case-over-`(x₁, x₂)` chain, and `(j₂ = j₁ + d)` via either an inner 1D split or a compact
   inner matrix over `(x₁, x₂)`.

Zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`, zero per-kernel provers.
-/

namespace PtxSem.Symbolic.Reconstruct.DlfDrf.PipeDrf2D

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.SimdVec

section ModAddrEval
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Modular-aware abstract integer value: either an exact integer `exact z`, or a bounded
nonnegative integer `0 ≤ z < bound` with `z % P = r` (`0 < P`, `r < P`). -/
inductive ModVal where
  | exact (z : ℤ)
  | modP (P r bound : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

def ModVal.Holds : ModVal → ℤ → Prop
  | .exact c, z => z = c
  | .modP P r bound, z => 0 ≤ z ∧ z < (bound : ℤ) ∧ 0 < P ∧ r < P ∧ z % (P : ℤ) = (r : ℤ)

/-- Optional modular binding `(P, r, bound)` for a loop variable `iter d`:
- `P = 0`: exact constant `iter d = r`
- `P > 0`: `0 ≤ iter d < bound` and `iter d % P = r` (`r < P`). -/
abbrev IterModBind := Option (Nat × Nat × Nat)

def IterModBind.Holds (b : IterModBind) (k : Nat) : Prop :=
  match b with
  | none => True
  | some (P, r, bound) =>
    if P = 0 then k = r
    else k < bound ∧ r < P ∧ k % P = r

@[inline] def evalIterModBind : IterModBind → Option ModVal
  | none => none
  | some (P, r, bound) =>
    if P == 0 then some (.exact (r : ℤ))
    else if r < P then some (.modP P r bound)
    else none

private theorem evalIterModBind_sound {b : IterModBind} {mv : ModVal} {k : Nat}
    (he : evalIterModBind b = some mv) (hh : b.Holds k) : mv.Holds (k : ℤ) := by
  cases b with
  | none => cases he
  | some t =>
    rcases t with ⟨P, r, bound⟩
    unfold evalIterModBind at he; unfold IterModBind.Holds at hh
    by_cases hP : P = 0
    · subst hP; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at he; subst he
      simp only [↓reduceIte] at hh; subst hh; rfl
    · have hPb : (P == 0) = false := beq_false_of_ne hP
      simp only [hPb, Bool.false_eq_true, ↓reduceIte] at he
      simp only [hP, ↓reduceIte] at hh
      split_ifs at he with hr
      injection he with hmv; subst hmv
      refine ⟨Int.natCast_nonneg k, Int.ofNat_lt.mpr hh.1, Nat.pos_of_ne_zero hP, hh.2.1, ?_⟩
      exact_mod_cast hh.2.2

/-- Smallest power of 2 strictly greater than `c` (`1` for `c = 0`, `2 ^ (Nat.log2 c + 1)` otherwise). -/
def maskPow2 (c : Nat) : Nat :=
  if c == 0 then 1 else 2 ^ (Nat.log2 c + 1)

/-- Modular binary operation on `(ModVal, ModVal)` (general arithmetic rules for `mulLo`/`mul`,
`add` including 32-bit wraparound mod `gcd(P, 2^32)`, `rem`/`emod`, and general bitmask `and`). -/
def evalModFn2 (f : Fn2) (va vb : ModVal) : Option ModVal :=
  match va, vb with
  | .exact x, .exact y => (SymDag.fastFn2Eval f x y).map .exact
  | .modP P r bound, .exact (.ofNat c) =>
    match f with
    | .ibin .mulLo { basic := .u, width := .w32 } =>
      if 0 < c && bound * c ≤ 4294967296 then some (.modP (P * c) (r * c) (bound * c)) else none
    | .ibin .mulLo { basic := .s, width := .w32 } =>
      if 0 < c && bound * c < 2147483648 then some (.modP (P * c) (r * c) (bound * c)) else none
    | .zbin .mul .int =>
      if 0 < c then some (.modP (P * c) (r * c) (bound * c)) else none
    | .ibin .add { basic := .u, width := .w32 } =>
      if bound + c ≤ 4294967296 then some (.modP P ((r + c) % P) (bound + c))
      else if bound ≤ 4294967296 && c < 4294967296 && 1 < Nat.gcd P 4294967296 then
        some (.modP (Nat.gcd P 4294967296) ((r + c) % Nat.gcd P 4294967296) 4294967296)
      else none
    | .ibin .add { basic := .s, width := .w32 } =>
      if bound + c < 2147483648 then some (.modP P ((r + c) % P) (bound + c))
      else if bound ≤ 4294967296 && c < 4294967296 && 1 < Nat.gcd P 4294967296 then
        some (.modP (Nat.gcd P 4294967296) ((r + c) % Nat.gcd P 4294967296) 4294967296)
      else none
    | .zbin .add .int =>
      some (.modP P ((r + c) % P) (bound + c))
    | .ibin .rem { basic := .u, width := .w32 } =>
      if 0 < c && P % c == 0 && bound ≤ 4294967296 && c < 4294967296 then
        some (.exact ((r % c : Nat) : ℤ))
      else none
    | .zbin .emod .int =>
      if 0 < c && P % c == 0 then some (.exact ((r % c : Nat) : ℤ)) else none
    | .ibin .and { width := .w32, .. } =>
      let m := maskPow2 c
      if c < 4294967296 && P % m == 0 && bound ≤ 4294967296 then
        some (.exact (((r &&& c : Nat) : ℤ)))
      else none
    | _ => none
  | .exact (.ofNat c), .modP P r bound =>
    match f with
    | .ibin .mulLo { basic := .u, width := .w32 } =>
      if 0 < c && bound * c ≤ 4294967296 then some (.modP (P * c) (r * c) (bound * c)) else none
    | .ibin .mulLo { basic := .s, width := .w32 } =>
      if 0 < c && bound * c < 2147483648 then some (.modP (P * c) (r * c) (bound * c)) else none
    | .zbin .mul .int =>
      if 0 < c then some (.modP (P * c) (r * c) (bound * c)) else none
    | .ibin .add { basic := .u, width := .w32 } =>
      if bound + c ≤ 4294967296 then some (.modP P ((r + c) % P) (bound + c))
      else if bound ≤ 4294967296 && c < 4294967296 && 1 < Nat.gcd P 4294967296 then
        some (.modP (Nat.gcd P 4294967296) ((r + c) % Nat.gcd P 4294967296) 4294967296)
      else none
    | .ibin .add { basic := .s, width := .w32 } =>
      if bound + c < 2147483648 then some (.modP P ((r + c) % P) (bound + c))
      else if bound ≤ 4294967296 && c < 4294967296 && 1 < Nat.gcd P 4294967296 then
        some (.modP (Nat.gcd P 4294967296) ((r + c) % Nat.gcd P 4294967296) 4294967296)
      else none
    | .zbin .add .int =>
      some (.modP P ((r + c) % P) (bound + c))
    | .ibin .and { width := .w32, .. } =>
      let m := maskPow2 c
      if c < 4294967296 && P % m == 0 && bound ≤ 4294967296 then
        some (.exact (((r &&& c : Nat) : ℤ)))
      else none
    | _ => none
  | _, _ => none

private theorem modP_mul_sound {P r bound c : Nat} {x : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < (bound : ℤ)) (hP : 0 < P) (hr : r < P)
    (hmod : x % (P : ℤ) = (r : ℤ)) (hc : 0 < c) :
    0 ≤ x * (c : ℤ) ∧ x * (c : ℤ) < ((bound * c : Nat) : ℤ) ∧
    0 < P * c ∧ r * c < P * c ∧ (x * (c : ℤ)) % ((P * c : Nat) : ℤ) = ((r * c : Nat) : ℤ) := by
  refine ⟨by positivity, ?_, Nat.mul_pos hP hc, Nat.mul_lt_mul_of_pos_right hr hc, ?_⟩
  · push_cast; exact mul_lt_mul_of_pos_right hxb (by omega)
  · have hdiv := Int.mul_ediv_add_emod x (P : ℤ)
    rw [hmod] at hdiv
    have hmul : x * (c : ℤ) = ((P * c : Nat) : ℤ) * (x / (P : ℤ)) + ((r * c : Nat) : ℤ) := by
      push_cast; nlinarith
    rw [hmul, Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by push_cast; exact mul_lt_mul_of_pos_right (by omega) (by omega))

private theorem modP_add_sound {P r bound c : Nat} {x : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < (bound : ℤ)) (hP : 0 < P) (hr : r < P)
    (hmod : x % (P : ℤ) = (r : ℤ)) :
    0 ≤ x + (c : ℤ) ∧ x + (c : ℤ) < ((bound + c : Nat) : ℤ) ∧
    0 < P ∧ (r + c) % P < P ∧ (x + (c : ℤ)) % (P : ℤ) = (((r + c) % P : Nat) : ℤ) := by
  refine ⟨by omega, by push_cast; omega, hP, Nat.mod_lt _ hP, ?_⟩
  rw [Int.add_emod, hmod, Int.add_emod_emod, ← Int.natCast_add, Int.natCast_emod]

private theorem modP_rem_sound {P r c : Nat} {x : ℤ}
    (hmod : x % (P : ℤ) = (r : ℤ)) (hdvd : P % c = 0) :
    x % (c : ℤ) = ((r % c : Nat) : ℤ) := by
  have hd : (c : ℤ) ∣ (P : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hdvd)
  rw [← Int.emod_emod_of_dvd x hd, hmod, Int.natCast_emod]

private theorem u32_read_eq (z : ℤ) :
    ITy.read { basic := .u, width := .w32 } z = z := by
  simp [ITy.read]

private theorem s32_read_of_nonneg_range {z : ℤ} (h0 : 0 ≤ z) (hhi : z < 2147483648) :
    ITy.read { basic := .s, width := .w32 } z = z := by
  simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]
  split_ifs <;> omega

private theorem fn2_ibin_rem_u32 {x c : ℤ} (hx0 : 0 ≤ x) (hxhi : x < 4294967296)
    (hc0 : 0 < c) (hchi : c < 4294967296) :
    Fn2.eval (.ibin .rem { basic := .u, width := .w32 }) x c = some (x % c) := by
  have hne : c ≠ 0 := by omega
  have hr0 : 0 ≤ x % c := Int.emod_nonneg x hne
  have hrhi : x % c < c := Int.emod_lt_of_pos x hc0
  have htmod : x.tmod c = x % c := Int.tmod_eq_emod_of_nonneg hx0
  simp only [Fn2.eval, IBin.eval, u32_read_eq, Width.bits, hne, false_or, reduceCtorEq, false_and,
    ↓reduceIte, htmod, Option.map_some]
  congr 1
  exact Int.emod_eq_of_lt hr0 (by norm_num; omega)

private theorem w32_read_emod (bas : Basic) (u : ℤ) :
    ITy.read { basic := bas, width := .w32 } u % 4294967296 = u % 4294967296 := by
  cases bas with
  | u | b | f => simp [ITy.read]
  | s =>
    have hread : ITy.read { basic := .s, width := .w32 } u = toSigned .w32 u := rfl
    rw [hread]; unfold toSigned Width.bits; dsimp only
    split_ifs
    · have hsub : u - (2 : ℤ) ^ 32 = u + (-1) * 4294967296 := by ring
      rw [hsub, Int.add_mul_emod_self_right]
    · rfl

private theorem modP_add_w32_wrap_eval {bas : Basic} {P r bound c : Nat} {x : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < (bound : ℤ)) (hbd : bound ≤ 4294967296) (hc : c < 4294967296)
    (hmod : x % (P : ℤ) = (r : ℤ)) (hg : 1 < Nat.gcd P 4294967296) :
    ∃ z, Fn2.eval (.ibin .add { basic := bas, width := .w32 }) x (c : ℤ) = some z ∧
      (ModVal.modP (Nat.gcd P 4294967296) ((r + c) % Nat.gcd P 4294967296) 4294967296).Holds z := by
  set g := Nat.gcd P 4294967296
  have hgPos : 0 < g := by omega
  have hgP : (g : ℤ) ∣ (P : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left P 4294967296)
  have hg32 : (g : ℤ) ∣ (4294967296 : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right P 4294967296)
  set rx := ITy.read { basic := bas, width := .w32 } x
  set rc := ITy.read { basic := bas, width := .w32 } (c : ℤ)
  set z := (rx + rc) % 4294967296
  refine ⟨z, ?_, ?_⟩
  · simp only [Fn2.eval, IBin.eval, Option.map_some, Width.bits, z, rx, rc]; norm_num
  · refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), hgPos, Nat.mod_lt _ hgPos, ?_⟩
    have hz1 : z % (g : ℤ) = (rx + rc) % (g : ℤ) := Int.emod_emod_of_dvd (rx + rc) hg32
    have hrx : rx % (g : ℤ) = x % (g : ℤ) := by
      rw [← Int.emod_emod_of_dvd rx hg32, w32_read_emod, Int.emod_emod_of_dvd x hg32]
    have hrc : rc % (g : ℤ) = (c : ℤ) % (g : ℤ) := by
      rw [← Int.emod_emod_of_dvd rc hg32, w32_read_emod, Int.emod_emod_of_dvd (c : ℤ) hg32]
    have hxg : x % (g : ℤ) = (r : ℤ) % (g : ℤ) := by
      rw [← Int.emod_emod_of_dvd x hgP, hmod]
    rw [hz1, Int.add_emod, hrx, hrc, hxg, ← Int.add_emod, ← Int.natCast_add, Int.natCast_emod]

private theorem fn2_ibin_and_mask_w32 {bas : Basic} {P r bound c : Nat} {x : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < (bound : ℤ)) (hbd : bound ≤ 4294967296) (hc : c < 4294967296)
    (hmod : x % (P : ℤ) = (r : ℤ)) (hm : P % maskPow2 c = 0) :
    Fn2.eval (.ibin .and { basic := bas, width := .w32 }) x (c : ℤ) = some (((r &&& c : Nat) : ℤ)) := by
  have hxhi : x < 4294967296 := by omega
  have hbitsOf : ∀ z : ℤ, 0 ≤ z → z < 4294967296 →
      bitsOf .w32 (ITy.read { basic := bas, width := .w32 } z) = z.toNat := by
    intro z hz0 hzhi
    have h1 : bitsOf .w32 (ITy.read { basic := bas, width := .w32 } z) =
        (ITy.read { basic := bas, width := .w32 } z % 4294967296).toNat := by
      unfold bitsOf Width.bits; norm_num
    rw [h1, w32_read_emod, Int.emod_eq_of_lt hz0 hzhi]
  have hbitsX : bitsOf .w32 (ITy.read { basic := bas, width := .w32 } x) = x.toNat :=
    hbitsOf x hx0 hxhi
  have hbitsC : bitsOf .w32 (ITy.read { basic := bas, width := .w32 } (c : ℤ)) = c := by
    simpa using hbitsOf (c : ℤ) (Int.natCast_nonneg c) (by omega)
  have hmodM : x.toNat % maskPow2 c = r % maskPow2 c := by
    have hZ := modP_rem_sound hmod hm
    have hxn : ((x.toNat % maskPow2 c : Nat) : ℤ) = ((r % maskPow2 c : Nat) : ℤ) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hx0]; exact hZ
    exact Int.ofNat.inj hxn
  have hand : (x.toNat &&& c : Nat) = r &&& c := by
    by_cases hc0 : c = 0
    · subst hc0; simp
    · set k := Nat.log2 c + 1
      have hmp : maskPow2 c = 2 ^ k := by simp [maskPow2, hc0, k]
      rw [hmp] at hmodM
      have hcLt : c < 2 ^ k := (Nat.log2_lt hc0).mp (Nat.lt_succ_self (Nat.log2 c))
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and]
      by_cases hi : i < k
      · have htx : Nat.testBit x.toNat i = Nat.testBit (x.toNat % 2 ^ k) i := by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        have htr : Nat.testBit r i = Nat.testBit (r % 2 ^ k) i := by
          rw [Nat.testBit_mod_two_pow]; simp [hi]
        rw [htx, htr, hmodM]
      · have hcPow : c < 2 ^ i := lt_of_lt_of_le hcLt (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow hcPow]; simp
  simp only [Fn2.eval, IBin.eval, hbitsX, hbitsC, hand, Option.map_some, Width.bits]
  have hrcLt : r &&& c < 4294967296 := lt_of_le_of_lt Nat.and_le_right hc
  congr 1; exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)

private theorem modP_add_u32_eval {P r bound c : Nat} {x : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < (bound : ℤ)) (hP : 0 < P) (hr : r < P)
    (hmod : x % (P : ℤ) = (r : ℤ)) (hbd : bound + c ≤ 4294967296) :
    ∃ z, Fn2.eval (.ibin .add { basic := .u, width := .w32 }) x (c : ℤ) = some z ∧
      (ModVal.modP P ((r + c) % P) (bound + c)).Holds z := by
  have hres := modP_add_sound hx0 hxb hP hr hmod (c := c)
  have hsHi : x + (c : ℤ) < 4294967296 := by omega
  refine ⟨x + (c : ℤ), ?_, hres⟩
  simp only [Fn2.eval, IBin.eval, u32_read_eq, Option.map_some, Width.bits]
  congr 1; exact Int.emod_eq_of_lt (by omega) (by norm_num; exact hsHi)

private theorem modP_add_s32_eval {P r bound c : Nat} {x : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < (bound : ℤ)) (hP : 0 < P) (hr : r < P)
    (hmod : x % (P : ℤ) = (r : ℤ)) (hbd : bound + c < 2147483648) :
    ∃ z, Fn2.eval (.ibin .add { basic := .s, width := .w32 }) x (c : ℤ) = some z ∧
      (ModVal.modP P ((r + c) % P) (bound + c)).Holds z := by
  have hres := modP_add_sound hx0 hxb hP hr hmod (c := c)
  have hcHi : (c : ℤ) < 2147483648 := by omega
  have hxHi : x < 2147483648 := by omega
  have hsHi : x + (c : ℤ) < 2147483648 := by omega
  refine ⟨x + (c : ℤ), ?_, hres⟩
  simp only [Fn2.eval, IBin.eval, s32_read_of_nonneg_range hx0 hxHi,
    s32_read_of_nonneg_range (by omega : 0 ≤ (c : ℤ)) hcHi, Option.map_some, Width.bits]
  congr 1; exact Int.emod_eq_of_lt (by omega) (by norm_num; omega)

private theorem modP_mul_u32_eval {P r bound c : Nat} {x : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < (bound : ℤ)) (hP : 0 < P) (hr : r < P)
    (hmod : x % (P : ℤ) = (r : ℤ)) (hc : 0 < c) (hbd : bound * c ≤ 4294967296) :
    ∃ z, Fn2.eval (.ibin .mulLo { basic := .u, width := .w32 }) x (c : ℤ) = some z ∧
      (ModVal.modP (P * c) (r * c) (bound * c)).Holds z := by
  have hres := modP_mul_sound hx0 hxb hP hr hmod hc
  have hmHi : x * (c : ℤ) < 4294967296 := lt_of_lt_of_le hres.2.1 (by exact_mod_cast hbd)
  have hm0 : 0 ≤ x * (c : ℤ) := hres.1
  refine ⟨x * (c : ℤ), ?_, hres⟩
  simp only [Fn2.eval, IBin.eval, u32_read_eq, Option.map_some, Width.bits]
  congr 1; exact Int.emod_eq_of_lt hm0 (by norm_num; exact hmHi)

private theorem modP_mul_s32_eval {P r bound c : Nat} {x : ℤ}
    (hx0 : 0 ≤ x) (hxb : x < (bound : ℤ)) (hP : 0 < P) (hr : r < P)
    (hmod : x % (P : ℤ) = (r : ℤ)) (hc : 0 < c) (hbd : bound * c < 2147483648) :
    ∃ z, Fn2.eval (.ibin .mulLo { basic := .s, width := .w32 }) x (c : ℤ) = some z ∧
      (ModVal.modP (P * c) (r * c) (bound * c)).Holds z := by
  have hres := modP_mul_sound hx0 hxb hP hr hmod hc
  have h1 : 1 ≤ bound := by omega
  have hcLe : c ≤ bound * c := Nat.le_mul_of_pos_left c h1
  have hbLe : bound ≤ bound * c := Nat.le_mul_of_pos_right bound hc
  have hcHi : (c : ℤ) < 2147483648 := by omega
  have hxHi : x < 2147483648 := by omega
  have hmHi : x * (c : ℤ) < 2147483648 := lt_of_lt_of_le hres.2.1 (by exact_mod_cast Nat.le_of_lt hbd)
  have hm0 : 0 ≤ x * (c : ℤ) := hres.1
  refine ⟨x * (c : ℤ), ?_, hres⟩
  simp only [Fn2.eval, IBin.eval, s32_read_of_nonneg_range hx0 hxHi,
    s32_read_of_nonneg_range (by omega : 0 ≤ (c : ℤ)) hcHi, Option.map_some, Width.bits]
  congr 1; exact Int.emod_eq_of_lt hm0 (by norm_num; omega)

private theorem fn2_ibin_comm (op : IBin) (ty : ITy) (a b : ℤ)
    (hcomm : op = .add ∨ op = .mulLo ∨ op = .and) :
    Fn2.eval (.ibin op ty) a b = Fn2.eval (.ibin op ty) b a := by
  rcases hcomm with rfl | rfl | rfl
  · simp only [Fn2.eval, IBin.eval, Int.add_comm]
  · simp only [Fn2.eval, IBin.eval, Int.mul_comm]
  · simp only [Fn2.eval, IBin.eval, Nat.and_comm]

private theorem fn2_evalVal_of_eval {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : Fn2} {x y z : ℤ} (hf : isPureIntFn2 f = true) (h : f.eval x y = some z) :
    f.evalVal env M₀ (.int x) (.int y) = some (.int z) := by
  have hfp : f.evalVal env M₀ (.int x) (.int y) = (f.eval x y).map .int := by
    cases f <;> simp [isPureIntFn2, Fn2.evalVal, Fn2.eval, Fn2.isData] at hf ⊢
  rw [hfp, h]; rfl

theorem evalModFn2_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : Fn2} {va vb vr : ModVal} {x y : ℤ}
    (hf : isPureIntFn2 f = true)
    (he : evalModFn2 f va vb = some vr)
    (ha : va.Holds x) (hb : vb.Holds y) :
    ∃ z, f.evalVal env M₀ (.int x) (.int y) = some (.int z) ∧ vr.Holds z := by
  unfold evalModFn2 at he
  cases va with
  | exact cx =>
    cases vb with
    | exact cy =>
      simp only [ModVal.Holds] at ha hb; subst ha; subst hb
      dsimp only at he
      cases hfe : SymDag.fastFn2Eval f x y with
      | none => rw [hfe] at he; cases he
      | some z =>
        rw [hfe] at he; injection he with hvr; subst hvr
        exact ⟨z, fn2_evalVal_of_eval hf ((SymDag.fastFn2Eval_eq f x y).symm.trans hfe), rfl⟩
    | modP P r bound =>
      simp only [ModVal.Holds] at ha hb; subst ha
      obtain ⟨hy0, hyb, hP, hr, hmod⟩ := hb
      cases x with
      | negSucc _ => simp at he
      | ofNat c =>
        dsimp only at he
        cases f with
        | ibin op ty =>
          rcases ty with ⟨bas, wd⟩
          cases op <;> cases bas <;> cases wd <;> simp only at he <;> (try cases he)
          all_goals
            try dsimp only at he
            split_ifs at he with hcond hcond2
            all_goals (injection he with hvr; subst hvr)
          · obtain ⟨z, hz, hmh⟩ := modP_add_s32_eval hy0 hyb hP hr hmod hcond
            exact ⟨z, fn2_evalVal_of_eval hf ((fn2_ibin_comm .add _ _ _ (Or.inl rfl)).trans hz), hmh⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
            obtain ⟨z, hz, hmh⟩ := modP_add_w32_wrap_eval hy0 hyb hcond2.1.1 hcond2.1.2 hmod hcond2.2
            exact ⟨z, fn2_evalVal_of_eval hf ((fn2_ibin_comm .add _ _ _ (Or.inl rfl)).trans hz), hmh⟩
          · obtain ⟨z, hz, hmh⟩ := modP_add_u32_eval hy0 hyb hP hr hmod hcond
            exact ⟨z, fn2_evalVal_of_eval hf ((fn2_ibin_comm .add _ _ _ (Or.inl rfl)).trans hz), hmh⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
            obtain ⟨z, hz, hmh⟩ := modP_add_w32_wrap_eval hy0 hyb hcond2.1.1 hcond2.1.2 hmod hcond2.2
            exact ⟨z, fn2_evalVal_of_eval hf ((fn2_ibin_comm .add _ _ _ (Or.inl rfl)).trans hz), hmh⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨z, hz, hmh⟩ := modP_mul_s32_eval hy0 hyb hP hr hmod hcond.1 hcond.2
            exact ⟨z, fn2_evalVal_of_eval hf ((fn2_ibin_comm .mulLo _ _ _ (Or.inr (Or.inl rfl))).trans hz), hmh⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨z, hz, hmh⟩ := modP_mul_u32_eval hy0 hyb hP hr hmod hcond.1 hcond.2
            exact ⟨z, fn2_evalVal_of_eval hf ((fn2_ibin_comm .mulLo _ _ _ (Or.inr (Or.inl rfl))).trans hz), hmh⟩
          all_goals
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            obtain ⟨⟨hcLt, hm⟩, hbd⟩ := hcond
            exact ⟨(((r &&& c : Nat) : ℤ)),
              fn2_evalVal_of_eval hf ((fn2_ibin_comm .and _ _ _ (Or.inr (Or.inr rfl))).trans
                (fn2_ibin_and_mask_w32 hy0 hyb hbd hcLt hmod hm)), rfl⟩
        | zbin op zty =>
          cases zty with
          | nat => cases op <;> simp at he
          | int =>
            cases op with
            | add =>
              dsimp only at he; injection he with hvr; subst hvr
              have hres := modP_add_sound hy0 hyb hP hr hmod (c := c)
              exact ⟨y + (c : ℤ), by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds, Int.add_comm], hres⟩
            | mul =>
              dsimp only at he; split_ifs at he with hcond
              injection he with hvr; subst hvr
              have hres := modP_mul_sound hy0 hyb hP hr hmod hcond
              exact ⟨y * (c : ℤ), by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds, Int.mul_comm], hres⟩
            | _ => simp at he
        | _ => simp at he
  | modP P r bound =>
    cases vb with
    | modP _ _ _ => simp at he
    | exact cy =>
      simp only [ModVal.Holds] at ha hb; subst hb
      obtain ⟨hx0, hxb, hP, hr, hmod⟩ := ha
      cases y with
      | negSucc _ => simp at he
      | ofNat c =>
        dsimp only at he
        cases f with
        | ibin op ty =>
          rcases ty with ⟨bas, wd⟩
          cases op <;> cases bas <;> cases wd <;> simp only at he <;> (try cases he)
          all_goals
            try dsimp only at he
            split_ifs at he with hcond hcond2
            all_goals (injection he with hvr; subst hvr)
          · obtain ⟨z, hz, hmh⟩ := modP_add_s32_eval hx0 hxb hP hr hmod hcond
            exact ⟨z, fn2_evalVal_of_eval hf hz, hmh⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
            obtain ⟨z, hz, hmh⟩ := modP_add_w32_wrap_eval hx0 hxb hcond2.1.1 hcond2.1.2 hmod hcond2.2
            exact ⟨z, fn2_evalVal_of_eval hf hz, hmh⟩
          · obtain ⟨z, hz, hmh⟩ := modP_add_u32_eval hx0 hxb hP hr hmod hcond
            exact ⟨z, fn2_evalVal_of_eval hf hz, hmh⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
            obtain ⟨z, hz, hmh⟩ := modP_add_w32_wrap_eval hx0 hxb hcond2.1.1 hcond2.1.2 hmod hcond2.2
            exact ⟨z, fn2_evalVal_of_eval hf hz, hmh⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨z, hz, hmh⟩ := modP_mul_s32_eval hx0 hxb hP hr hmod hcond.1 hcond.2
            exact ⟨z, fn2_evalVal_of_eval hf hz, hmh⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨z, hz, hmh⟩ := modP_mul_u32_eval hx0 hxb hP hr hmod hcond.1 hcond.2
            exact ⟨z, fn2_evalVal_of_eval hf hz, hmh⟩
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            obtain ⟨⟨⟨hc, hdvd⟩, hbd⟩, hchi⟩ := hcond
            have hrm := modP_rem_sound hmod hdvd
            have hv := fn2_ibin_rem_u32 hx0 (by omega : x < 4294967296) (by omega : (0 : ℤ) < (c : ℤ)) (by omega)
            rw [hrm] at hv
            exact ⟨((r % c : Nat) : ℤ), fn2_evalVal_of_eval hf hv, rfl⟩
          all_goals
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
            obtain ⟨⟨hcLt, hm⟩, hbd⟩ := hcond
            exact ⟨(((r &&& c : Nat) : ℤ)),
              fn2_evalVal_of_eval hf (fn2_ibin_and_mask_w32 hx0 hxb hbd hcLt hmod hm), rfl⟩
        | zbin op zty =>
          cases zty with
          | nat => cases op <;> simp at he
          | int =>
            cases op with
            | add =>
              dsimp only at he; injection he with hvr; subst hvr
              have hres := modP_add_sound hx0 hxb hP hr hmod (c := c)
              exact ⟨x + (c : ℤ), by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds], hres⟩
            | mul =>
              dsimp only at he; split_ifs at he with hcond
              injection he with hvr; subst hvr
              have hres := modP_mul_sound hx0 hxb hP hr hmod hcond
              exact ⟨x * (c : ℤ), by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds], hres⟩
            | emod =>
              dsimp only at he; split_ifs at he with hcond
              injection he with hvr; subst hvr
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              have hrm := modP_rem_sound hmod hcond.2
              exact ⟨((r % c : Nat) : ℤ), by simp [Fn2.evalVal, ZBin.evalInt, ZTy.holds, hrm], rfl⟩
            | _ => simp at he
        | _ => simp at he

/-- Modular-aware recursive address evaluator (supporting `iter 0` and `iter 1` modular bindings). -/
def evalAddrMod (constAtoms : List (SymTerm × ℤ)) (tmapVals : List (Nat × ℤ))
    (tid part : Nat) (mod0? mod1? : IterModBind) : Nat → SymTerm → Option ModVal
  | 0, _ => none
  | fuel + 1, t =>
    match constAtoms.find? (fun p => symTermEq p.1 t) with
    | some (_, c) => some (.exact c)
    | none =>
      match t with
      | .const c => some (.exact c)
      | .var .tid => some (.exact (tid : ℤ))
      | .var .accessPart => some (.exact (part : ℤ))
      | .var (.iter 0) => evalIterModBind mod0?
      | .var (.iter 1) => evalIterModBind mod1?
      | .var (.tmapBytes mo) => (tmapVals.lookup mo).map .exact
      | .var _ | .unknown => none
      | .app1 f a =>
        if isPureIntFn1 f then
          match evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a with
          | some (.exact x) => (SymDag.fastFn1EvalIn (fun _ => none) f x).map .exact
          | _ => none
        else none
      | .app2 f a b =>
        if isPureIntFn2 f then
          match evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a,
                evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel b with
          | some va, some vb => evalModFn2 f va vb
          | _, _ => none
        else none
      | .app3 .selp c a b =>
        match evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel c with
        | some (.exact 1) => evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a
        | some (.exact _) => evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel b
        | _ => none
      | .app3 f a b c =>
        if isPureIntFn3 f then
          match evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a,
                evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel b,
                evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel c with
          | some (.exact x), some (.exact y), some (.exact z) =>
            (SymDag.fastFn3Eval f x y z).map .exact
          | _, _, _ => none
        else none

theorem evalAddrMod_sound {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {constAtoms : List (SymTerm × ℤ)} {tmapVals : List (Nat × ℤ)}
    {tid part : Nat} {mod0? mod1? : IterModBind}
    (hatoms : ConstAtomsSound env M₀ constAtoms)
    (htid : env .tid = some (.int (tid : ℤ)))
    (hpart : env .accessPart = some (.int (part : ℤ)))
    (hiter0 : mod0?.isSome → ∃ k : Nat, env (.iter 0) = some (.int (k : ℤ)) ∧ mod0?.Holds k)
    (hiter1 : mod1?.isSome → ∃ k : Nat, env (.iter 1) = some (.int (k : ℤ)) ∧ mod1?.Holds k)
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2)) :
    ∀ (fuel : Nat) (e : SymTerm) (mv : ModVal),
      evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel e = some mv →
      ∃ z, evalInt env M₀ e = some z ∧ mv.Holds z
  | 0, _, _, h => by cases h
  | fuel + 1, e, mv, h => by
    unfold evalAddrMod at h
    cases hf : constAtoms.find? (fun p => symTermEq p.1 e) with
    | some p =>
      rw [hf] at h; injection h with hmv; subst hmv
      have hmem := List.mem_of_find?_eq_some hf
      have hpred : symTermEq p.1 e = true := by
        have := List.find?_some hf
        exact this
      have heq := (symTermEq_iff p.1 e).mp hpred
      exact ⟨p.2, by rw [← heq]; exact hatoms p hmem, rfl⟩
    | none =>
      rw [hf] at h
      cases e with
      | const c => injection h with hmv; subst hmv; exact ⟨c, rfl, rfl⟩
      | unknown => cases h
      | var v =>
        cases v with
        | tid => injection h with hmv; subst hmv; exact ⟨(tid : ℤ), by simp [evalInt, SymTerm.evalVal, htid], rfl⟩
        | accessPart => injection h with hmv; subst hmv; exact ⟨(part : ℤ), by simp [evalInt, SymTerm.evalVal, hpart], rfl⟩
        | tmapBytes mo =>
          dsimp only at h
          cases hl : tmapVals.lookup mo with
          | none => rw [hl] at h; cases h
          | some c =>
            rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
            have hmem : (mo, c) ∈ tmapVals := by
              induction tmapVals with
              | nil => cases hl
              | cons q qs ih =>
                simp only [List.lookup] at hl
                cases hq : (mo == q.1) with
                | true =>
                  rw [hq] at hl; injection hl with hc; subst hc
                  have := beq_iff_eq.mp hq; subst this; exact List.mem_cons_self
                | false =>
                  rw [hq] at hl
                  exact List.mem_cons_of_mem _ (ih (fun p hp => htmaps p (List.mem_cons_of_mem _ hp)) hl)
            exact ⟨c, by simp [evalInt, SymTerm.evalVal, htmaps (mo, c) hmem], rfl⟩
        | iter d =>
          cases d with
          | zero =>
            cases hm0 : mod0? with
            | none => rw [hm0] at h; cases h
            | some p0 =>
              rcases p0 with ⟨P, r, bound⟩
              rw [hm0] at h hiter0
              obtain ⟨k, hk, hH⟩ := hiter0 rfl
              dsimp only [evalIterModBind, IterModBind.Holds] at h hH
              by_cases hP0 : P = 0
              · subst hP0
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h hH
                subst h; subst hH
                exact ⟨(k : ℤ), by simp [evalInt, SymTerm.evalVal, hk], rfl⟩
              · have hPb : (P == 0) = false := beq_eq_false_iff_ne.mpr hP0
                simp only [hPb, hP0, Bool.false_eq_true, ↓reduceIte] at h hH
                split_ifs at h with hrP
                injection h with hmv; subst hmv
                refine ⟨(k : ℤ), by simp [evalInt, SymTerm.evalVal, hk],
                  by omega, by omega, by omega, hH.2.1, ?_⟩
                rw [← Int.natCast_emod, hH.2.2]
          | succ d' =>
            cases d' with
            | zero =>
              cases hm1 : mod1? with
              | none => rw [hm1] at h; cases h
              | some p1 =>
                rcases p1 with ⟨P, r, bound⟩
                rw [hm1] at h hiter1
                obtain ⟨k, hk, hH⟩ := hiter1 rfl
                dsimp only [evalIterModBind, IterModBind.Holds] at h hH
                by_cases hP0 : P = 0
                · subst hP0
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h hH
                  subst h; subst hH
                  exact ⟨(k : ℤ), by simp [evalInt, SymTerm.evalVal, hk], rfl⟩
                · have hPb : (P == 0) = false := beq_eq_false_iff_ne.mpr hP0
                  simp only [hPb, hP0, Bool.false_eq_true, ↓reduceIte] at h hH
                  split_ifs at h with hrP
                  injection h with hmv; subst hmv
                  refine ⟨(k : ℤ), by simp [evalInt, SymTerm.evalVal, hk],
                    by omega, by omega, by omega, hH.2.1, ?_⟩
                  rw [← Int.natCast_emod, hH.2.2]
            | succ _ => cases h
        | _ => cases h
      | app1 f a =>
        dsimp only at h
        split_ifs at h with hp
        cases ha : evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a with
        | none => rw [ha] at h; cases h
        | some va =>
          rw [ha] at h
          cases va with
          | modP _ _ _ => cases h
          | exact x =>
            dsimp only at h
            cases hfe : SymDag.fastFn1EvalIn (fun _ => none) f x with
            | none => rw [hfe] at h; cases h
            | some z =>
              rw [hfe] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              obtain ⟨za, hza, hzaEq⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel a (.exact x) ha
              simp only [ModVal.Holds] at hzaEq; subst hzaEq
              have hfe1 : Fn1.evalIn (fun _ => none) f za = some z :=
                (SymDag.fastFn1EvalIn_eq (fun _ => none) f za).symm.trans hfe
              have hfe' : f.eval za = some z := by
                cases f <;> simp [isPureIntFn1, Fn1.evalIn] at hp hfe1 ⊢ <;> exact hfe1
              have hvalA : a.evalVal env M₀ = some (.int za) := by
                unfold evalInt at hza; cases h1 : a.evalVal env M₀ with
                | none => rw [h1] at hza; cases hza
                | some v => cases v <;> simp [h1] at hza; subst hza; rfl
              have hfp : f.evalVal M₀ (.int za) = (f.eval za).map .int := by
                cases f <;> simp [isPureIntFn1, Fn1.evalVal, Fn1.isData] at hp ⊢
              exact ⟨z, by simp [evalInt, SymTerm.evalVal, hvalA, hfp, hfe'], rfl⟩
      | app2 f a b =>
        dsimp only at h
        split_ifs at h with hp
        cases ha : evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a with
        | none => rw [ha] at h; cases h
        | some va =>
          cases hb : evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel b with
          | none => rw [ha, hb] at h; cases h
          | some vb =>
            rw [ha, hb] at h; dsimp only at h
            obtain ⟨za, hza, hma⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel a va ha
            obtain ⟨zb, hzb, hmb⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel b vb hb
            obtain ⟨z, hfeVal, hmz⟩ := evalModFn2_sound (env := env) (M₀ := M₀) hp h hma hmb
            have hvalA : a.evalVal env M₀ = some (.int za) := by
              unfold evalInt at hza; cases h1 : a.evalVal env M₀ with
              | none => rw [h1] at hza; cases hza
              | some v => cases v <;> simp [h1] at hza; subst hza; rfl
            have hvalB : b.evalVal env M₀ = some (.int zb) := by
              unfold evalInt at hzb; cases h1 : b.evalVal env M₀ with
              | none => rw [h1] at hzb; cases hzb
              | some v => cases v <;> simp [h1] at hzb; subst hzb; rfl
            exact ⟨z, by simp [evalInt, SymTerm.evalVal, hvalA, hvalB, hfeVal], hmz⟩
      | app3 f a b c =>
        by_cases hselp : f = .selp
        · subst hselp
          dsimp only at h
          cases ha : evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a with
          | none => rw [ha] at h; cases h
          | some va =>
            rw [ha] at h
            cases va with
            | modP _ _ _ => cases h
            | exact vc =>
              obtain ⟨za, hza, hzaEq⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel a (.exact vc) ha
              simp only [ModVal.Holds] at hzaEq; subst hzaEq
              have hvalA : a.evalVal env M₀ = some (.int za) := by
                unfold evalInt at hza; cases h1 : a.evalVal env M₀ with
                | none => rw [h1] at hza; cases hza
                | some v => cases v <;> simp [h1] at hza; subst hza; rfl
              by_cases h1 : za = 1
              · subst h1
                obtain ⟨zb, hzb, hmb⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel b mv h
                have hvalB : b.evalVal env M₀ = some (.int zb) := by
                  unfold evalInt at hzb; cases h1 : b.evalVal env M₀ with
                  | none => rw [h1] at hzb; cases hzb
                  | some v => cases v <;> simp [h1] at hzb; subst hzb; rfl
                exact ⟨zb, by simp [evalInt, SymTerm.evalVal, hvalA, hvalB], hmb⟩
              · have hc : evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel c = some mv := by
                  cases za with
                  | ofNat n =>
                    cases n with
                    | zero => exact h
                    | succ m =>
                      cases m with
                      | zero => exact absurd rfl h1
                      | succ _ => exact h
                  | negSucc _ => exact h
                obtain ⟨zc, hzc, hmc⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel c mv hc
                have hvalC : c.evalVal env M₀ = some (.int zc) := by
                  unfold evalInt at hzc; cases h1 : c.evalVal env M₀ with
                  | none => rw [h1] at hzc; cases hzc
                  | some v => cases v <;> simp [h1] at hzc; subst hzc; rfl
                exact ⟨zc, by simp [evalInt, SymTerm.evalVal, hvalA, h1, hvalC], hmc⟩
        · have h' : (if isPureIntFn3 f then
              match evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a,
                    evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel b,
                    evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel c with
              | some (.exact x), some (.exact y), some (.exact z) =>
                (SymDag.fastFn3Eval f x y z).map .exact
              | _, _, _ => none
            else none) = some mv := by
            cases f <;> simp_all
          split_ifs at h' with hp
          cases ha : evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel a with
          | none => rw [ha] at h'; simp at h'
          | some va =>
            cases hb : evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel b with
            | none => rw [ha, hb] at h'; simp at h'
            | some vb =>
              cases hc : evalAddrMod constAtoms tmapVals tid part mod0? mod1? fuel c with
              | none => rw [ha, hb, hc] at h'; simp at h'
              | some vc =>
                rw [ha, hb, hc] at h'
                cases va with | modP _ _ _ => simp at h' | exact x =>
                cases vb with | modP _ _ _ => simp at h' | exact y =>
                cases vc with | modP _ _ _ => simp at h' | exact w =>
                dsimp only at h'
                cases hfe : SymDag.fastFn3Eval f x y w with
                | none => rw [hfe] at h'; simp at h'
                | some z =>
                  rw [hfe] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
                  obtain ⟨za, hza, hzaEq⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel a (.exact x) ha
                  obtain ⟨zb, hzb, hzbEq⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel b (.exact y) hb
                  obtain ⟨zc, hzc, hzcEq⟩ := evalAddrMod_sound hatoms htid hpart hiter0 hiter1 htmaps fuel c (.exact w) hc
                  simp only [ModVal.Holds] at hzaEq hzbEq hzcEq; subst hzaEq; subst hzbEq; subst hzcEq
                  have hvalA : a.evalVal env M₀ = some (.int za) := by
                    unfold evalInt at hza; cases h1 : a.evalVal env M₀ with
                    | none => rw [h1] at hza; cases hza
                    | some v => cases v <;> simp [h1] at hza; subst hza; rfl
                  have hvalB : b.evalVal env M₀ = some (.int zb) := by
                    unfold evalInt at hzb; cases h1 : b.evalVal env M₀ with
                    | none => rw [h1] at hzb; cases hzb
                    | some v => cases v <;> simp [h1] at hzb; subst hzb; rfl
                  have hvalC : c.evalVal env M₀ = some (.int zc) := by
                    unfold evalInt at hzc; cases h1 : c.evalVal env M₀ with
                    | none => rw [h1] at hzc; cases hzc
                    | some v => cases v <;> simp [h1] at hzc; subst hzc; rfl
                  have hfe' := (SymDag.fastFn3Eval_eq f za zb zc).symm.trans hfe
                  have hfp : Fn3.evalVal (𝕜 := 𝕜) f (.int za) (.int zb) (.int zc) = (Fn3.eval f za zb zc).map .int := by
                    cases f <;> simp [isPureIntFn3, Fn3.evalVal, Fn3.isData] at hp ⊢
                  refine ⟨z, ?_, rfl⟩
                  cases f <;> simp [isPureIntFn3] at hp
                  all_goals simp [evalInt, SymTerm.evalVal, hvalA, hvalB, hvalC, hfp, hfe']

end ModAddrEval

/-! ## 2. Vectorized Modular `SymDag` Guard & Address Profile Evaluator -/

section ModDagEval
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Per-node abstract value across all threads `0 ≤ tid < ntid`:
- `none`: unevaluated / dynamic (`iter` or `accessPart` not yet bound)
- `scalar mv`: thread-uniform `ModVal` (either exact integer or modular congruence)
- `vec zs`: exact integer per thread `tid` (`zs.length = ntid`). -/
inductive ModVecVal where
  | none
  | scalar (mv : ModVal)
  | simd32 (v : Nat)
  | simdHi (hi lo : Nat)
  | vec (zs : List ℤ)
  deriving BEq, DecidableEq, Repr, Inhabited

def ModVecVal.Holds (env : Nat → Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (ntid : Nat)
    (t : SymTerm) : ModVecVal → Prop
  | .none => True
  | .scalar mv => ∀ tid < ntid, ∃ z, evalInt (env tid) M₀ t = some z ∧ mv.Holds z
  | .simd32 v => Simd32Clean ntid v ∧ ∀ tid < ntid, evalInt (env tid) M₀ t = some (simdLane v tid : ℤ)
  | .simdHi hi lo => Simd32Clean ntid lo ∧ hi < 2 ^ 32 ∧
      ∀ tid < ntid, evalInt (env tid) M₀ t = some ((hi * 2 ^ 32 + simdLane lo tid : Nat) : ℤ)
  | .vec zs => zs.length = ntid ∧ ∀ tid < ntid, ∀ z, zs[tid]? = some z → evalInt (env tid) M₀ t = some z

/-- 12-bit binary trie mapping DAG node indices `< 4096` to `ModVecVal`. -/
inductive MVTree where
  | empty
  | node (v : ModVecVal) (l r : MVTree)
  deriving Inhabited

def mvGet : Nat → MVTree → Nat → ModVecVal
  | _, .empty, _ => .none
  | 0, .node v _ _, _ => v
  | d + 1, .node _ l r, k =>
    if k % 2 == 0 then mvGet d l (k / 2) else mvGet d r (k / 2)

def mvSet : Nat → MVTree → Nat → ModVecVal → MVTree
  | 0, .empty, _, v => .node v .empty .empty
  | 0, .node _ l r, _, v => .node v l r
  | d + 1, .empty, k, v =>
    if k % 2 == 0 then .node .none (mvSet d .empty (k / 2) v) .empty
    else .node .none .empty (mvSet d .empty (k / 2) v)
  | d + 1, .node u l r, k, v =>
    if k % 2 == 0 then .node u (mvSet d l (k / 2) v) r
    else .node u l (mvSet d r (k / 2) v)

private theorem mvGet_empty (d k : Nat) : mvGet d .empty k = .none := by
  cases d <;> rfl

private theorem mvGet_mvSet : ∀ (d : Nat) (tr : MVTree) (k : Nat) (v : ModVecVal) (a : Nat),
    k < 2 ^ d → a < 2 ^ d →
    mvGet d (mvSet d tr k v) a = if a == k then v else mvGet d tr a
  | 0, tr, k, v, a, hk, ha => by
    have hk0 : k = 0 := by omega
    have ha0 : a = 0 := by omega
    subst hk0; subst ha0
    cases tr <;> rfl
  | d + 1, tr, k, v, a, hk, ha => by
    have hk' : k / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      omega
    have ha' : a / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      omega
    have hkeOr := Nat.mod_two_eq_zero_or_one k
    have haeOr := Nat.mod_two_eq_zero_or_one a
    cases tr with
    | empty =>
      rcases hkeOr with hk0 | hk1 <;> rcases haeOr with ha0 | ha1
      · simp only [mvSet, mvGet, hk0, ha0, beq_self_eq_true, ↓reduceIte,
          mvGet_mvSet d .empty (k / 2) v (a / 2) hk' ha', mvGet_empty]
        by_cases heq : a = k
        · subst heq; simp
        · have hne : a / 2 ≠ k / 2 := by omega
          simp [heq, hne]
      · have h10 : (1 == 0) = false := rfl
        simp only [mvSet, mvGet, hk0, ha1, beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte, mvGet_empty]
        have hne : a ≠ k := by omega
        simp [hne]
      · have h10 : (1 == 0) = false := rfl
        simp only [mvSet, mvGet, hk1, ha0, beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte, mvGet_empty]
        have hne : a ≠ k := by omega
        simp [hne]
      · have h10 : (1 == 0) = false := rfl
        simp only [mvSet, mvGet, hk1, ha1, h10, Bool.false_eq_true, ↓reduceIte,
          mvGet_mvSet d .empty (k / 2) v (a / 2) hk' ha', mvGet_empty]
        by_cases heq : a = k
        · subst heq; simp
        · have hne : a / 2 ≠ k / 2 := by omega
          simp [heq, hne]
    | node u l r =>
      rcases hkeOr with hk0 | hk1 <;> rcases haeOr with ha0 | ha1
      · simp only [mvSet, mvGet, hk0, ha0, beq_self_eq_true, ↓reduceIte,
          mvGet_mvSet d l (k / 2) v (a / 2) hk' ha']
        by_cases heq : a = k
        · subst heq; simp
        · have hne : a / 2 ≠ k / 2 := by omega
          simp [heq, hne]
      · have h10 : (1 == 0) = false := rfl
        simp only [mvSet, mvGet, hk0, ha1, beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
        have hne : a ≠ k := by omega
        simp [hne]
      · have h10 : (1 == 0) = false := rfl
        simp only [mvSet, mvGet, hk1, ha0, beq_self_eq_true, h10, Bool.false_eq_true, ↓reduceIte]
        have hne : a ≠ k := by omega
        simp [hne]
      · have h10 : (1 == 0) = false := rfl
        simp only [mvSet, mvGet, hk1, ha1, h10, Bool.false_eq_true, ↓reduceIte,
          mvGet_mvSet d r (k / 2) v (a / 2) hk' ha']
        by_cases heq : a = k
        · subst heq; simp
        · have hne : a / 2 ≠ k / 2 := by omega
          simp [heq, hne]

private def zipWithM {α β γ : Type} (f : α → β → Option γ) : List α → List β → Option (List γ)
  | [], [] => some []
  | a :: as, b :: bs =>
    match f a b, zipWithM f as bs with
    | some c, some cs => some (c :: cs)
    | _, _ => none
  | _, _ => none

private theorem zipWithM_len_get {α β γ : Type} {f : α → β → Option γ} :
    ∀ {xs : List α} {ys : List β} {zs : List γ},
      zipWithM f xs ys = some zs →
      zs.length = xs.length ∧ xs.length = ys.length ∧
      ∀ i < zs.length, ∀ z, zs[i]? = some z →
        ∃ x y, xs[i]? = some x ∧ ys[i]? = some y ∧ f x y = some z
  | [], [], zs, h => by
    unfold zipWithM at h; injection h with hzs; subst hzs
    exact ⟨rfl, rfl, fun i hi => by simp at hi⟩
  | _ :: _, [], _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | x :: xs, y :: ys, zs, h => by
    unfold zipWithM at h
    cases hf : f x y with
    | none => rw [hf] at h; cases h
    | some c =>
      cases hr : zipWithM f xs ys with
      | none => rw [hf, hr] at h; cases h
      | some cs =>
        rw [hf, hr] at h; injection h with hzs; subst hzs
        obtain ⟨hl1, hl2, hg⟩ := zipWithM_len_get hr
        refine ⟨by simp [hl1], by simp [hl2], fun i hi z hz => ?_⟩
        cases i with
        | zero => simp at hz; subst hz; exact ⟨x, y, rfl, rfl, hf⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hz ⊢
          exact hg j (by simp at hi; omega) z hz

private def mapMOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as =>
    match f a, mapMOpt f as with
    | some b, some bs => some (b :: bs)
    | _, _ => none

private theorem mapMOpt_len_get {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β},
      mapMOpt f xs = some ys →
      ys.length = xs.length ∧
      ∀ i < ys.length, ∀ y, ys[i]? = some y →
        ∃ x, xs[i]? = some x ∧ f x = some y
  | [], ys, h => by
    unfold mapMOpt at h; injection h with hys; subst hys
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | x :: xs, ys, h => by
    unfold mapMOpt at h
    cases hf : f x with
    | none => rw [hf] at h; cases h
    | some b =>
      cases hr : mapMOpt f xs with
      | none => rw [hf, hr] at h; cases h
      | some bs =>
        rw [hf, hr] at h; injection h with hys; subst hys
        obtain ⟨hl, hg⟩ := mapMOpt_len_get hr
        refine ⟨by simp [hl], fun i hi y hy => ?_⟩
        cases i with
        | zero => simp at hy; subst hy; exact ⟨x, rfl, hf⟩
        | succ j =>
          simp only [List.getElem?_cons_succ] at hy ⊢
          exact hg j (by simp at hi; omega) y hy

private def selpVecList : List ℤ → List ℤ → List ℤ → Option (List ℤ)
  | [], [], [] => some []
  | c :: cs, a :: as, b :: bs =>
    (selpVecList cs as bs).map fun rest => (if c == 1 then a else b) :: rest
  | _, _, _ => none

private theorem selpVecList_len_get :
    ∀ {cs as bs rs : List ℤ},
      selpVecList cs as bs = some rs →
      rs.length = cs.length ∧ cs.length = as.length ∧ as.length = bs.length ∧
      ∀ i < rs.length, ∀ r, rs[i]? = some r →
        ∃ c a b, cs[i]? = some c ∧ as[i]? = some a ∧ bs[i]? = some b ∧
          r = (if c = 1 then a else b)
  | [], [], [], rs, h => by
    unfold selpVecList at h; injection h with hrs; subst hrs
    exact ⟨rfl, rfl, rfl, fun i hi => by simp at hi⟩
  | c :: cs, a :: as, b :: bs, rs, h => by
    unfold selpVecList at h
    cases hr : selpVecList cs as bs with
    | none => rw [hr] at h; cases h
    | some rest =>
      rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨h1, h2, h3, hg⟩ := selpVecList_len_get hr
      refine ⟨by simp [h1], by simp [h2], by simp [h3], fun i hi r hget => ?_⟩
      cases i with
      | zero =>
        simp at hget; subst hget
        refine ⟨c, a, b, rfl, rfl, rfl, ?_⟩
        by_cases hc : c = 1 <;> simp [hc]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hget ⊢
        exact hg j (by simp at hi; omega) r hget
  | [], _ :: _, _, _, h => by cases h
  | [], [], _ :: _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h

private def asVecOpt (ntid : Nat) : ModVecVal → Option (List ℤ)
  | .vec zs => some zs
  | .simd32 v => some (unpackSimdGo v ntid [])
  | .scalar (.exact z) => some (List.replicate ntid z)
  | _ => none

private def asSimdOpt (sc : SimdConsts) : ModVecVal → Option Nat
  | .simd32 v => some v
  | .scalar (.exact (.ofNat xn)) => if Nat.ble xn 4294967295 then some (Nat.mul sc.ones xn) else none
  | _ => none

private theorem asSimdOpt_holds {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {ntid : Nat}
    {t : SymTerm} {v : ModVecVal} {sv : Nat}
    (hv : v.Holds env M₀ ntid t) (ha : asSimdOpt (mkSimdConsts ntid) v = some sv) :
    (ModVecVal.simd32 sv).Holds env M₀ ntid t := by
  cases v with
  | none | vec _ | simdHi _ _ => cases ha
  | simd32 w =>
    unfold asSimdOpt at ha; injection ha with h; subst h; exact hv
  | scalar mv =>
    cases mv with
    | modP _ _ _ => cases ha
    | exact c =>
      cases c with
      | negSucc _ => cases ha
      | ofNat xn =>
        unfold asSimdOpt at ha; dsimp only at ha
        split_ifs at ha with hle
        injection ha with h; subst h
        have hxn : xn < 2 ^ 32 := by have := Nat.le_of_ble_eq_true hle; omega
        refine ⟨bcast32_clean ntid hxn, fun tid htid => ?_⟩
        rw [bcast32_lane hxn htid]
        obtain ⟨z', hz', heq⟩ := hv tid htid
        simp only [ModVal.Holds] at heq; subst heq; exact hz'

private theorem asVecOpt_holds {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {ntid : Nat}
    {t : SymTerm} {v : ModVecVal} {zs : List ℤ}
    (hv : v.Holds env M₀ ntid t) (ha : asVecOpt ntid v = some zs) :
    (ModVecVal.vec zs).Holds env M₀ ntid t := by
  cases v with
  | none | simdHi _ _ => cases ha
  | simd32 w =>
    unfold asVecOpt at ha; injection ha with h; subst h
    obtain ⟨hlen, hget⟩ := unpackSimdGo_sound w ntid []
    refine ⟨by simpa using hlen, fun tid htid z hz => ?_⟩
    rw [hget tid htid] at hz; injection hz with hzeq; subst hzeq
    exact hv.2 tid htid
  | vec ws =>
    unfold asVecOpt at ha; injection ha with h; subst h; exact hv
  | scalar mv =>
    cases mv with
    | modP _ _ _ => cases ha
    | exact c =>
      unfold asVecOpt at ha; injection ha with h; subst h
      refine ⟨by simp, fun tid htid z hz => ?_⟩
      rw [List.getElem?_replicate] at hz
      simp only [htid, ↓reduceIte, Option.some.injEq] at hz; subst hz
      obtain ⟨z', hz', heq⟩ := hv tid htid
      simp only [ModVal.Holds] at heq; subst heq; exact hz'

/-- Evaluate one `SymDagNode` at index `idx` into `ModVecVal` using already-evaluated children in `tr`,
preferring O(1) GMP-SIMD `.simd32`/`.simdHi` operations whenever possible. -/
def evalModVecNode (sc : SimdConsts) (tmapVals : List (Nat × ℤ)) (overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (part? : Option Nat) (tr : MVTree)
    (idx : Nat) (nd : SymDagNode) : ModVecVal :=
  match overrides.lookup idx with
  | some z => .scalar (.exact z)
  | none =>
    match nd with
    | .const z => .scalar (.exact z)
    | .unknown => .none
    | .var .tid => .simd32 sc.tidSimd
    | .var .accessPart =>
      match part? with
      | some p => .scalar (.exact (p : ℤ))
      | none => .none
    | .var (.iter 0) =>
      match evalIterModBind mod0? with
      | some mv => .scalar mv
      | none => .none
    | .var (.iter 1) =>
      match evalIterModBind mod1? with
      | some mv => .scalar mv
      | none => .none
    | .var (.tmapBytes mo) =>
      match tmapVals.lookup mo with
      | some z => .scalar (.exact z)
      | none => .none
    | .var _ => .none
    | .app1 f a =>
      if isPureIntFn1 f then
        match mvGet 12 tr a with
        | .scalar (.exact x) =>
          match SymDag.fastFn1EvalIn (fun _ => none) f x with
          | some z => .scalar (.exact z)
          | none => .none
        | .simd32 av =>
          match simdFn1 sc f av with
          | some rv => .simd32 rv
          | none =>
            match mapMOpt (SymDag.fastFn1EvalIn (fun _ => none) f) (unpackSimdGo av sc.ntid []) with
            | some zs => .vec zs
            | none => .none
        | .simdHi _ lo =>
          match f with
          | .lo .b64 => .simd32 lo
          | _ => .none
        | .vec xs =>
          match mapMOpt (SymDag.fastFn1EvalIn (fun _ => none) f) xs with
          | some zs => .vec zs
          | none => .none
        | _ => .none
      else .none
    | .app2 f a b =>
      if isPureIntFn2 f then
        match mvGet 12 tr a, mvGet 12 tr b with
        | .scalar va, .scalar vb =>
          match evalModFn2 f va vb with
          | some r => .scalar r
          | none => .none
        | .simd32 av, .simd32 bv =>
          match simdFn2VV sc f av bv with
          | some rv => .simd32 rv
          | none =>
            match zipWithM (fun x y => SymDag.fastFn2Eval f x y) (unpackSimdGo av sc.ntid []) (unpackSimdGo bv sc.ntid []) with
            | some zs => .vec zs
            | none => .none
        | .simd32 av, .scalar (.exact y) =>
          match simdFn2VS sc f av y with
          | some rv => .simd32 rv
          | none =>
            match f, y with
            | .ibin .or { width := .w64, .. }, .ofNat yn =>
              if Nat.ble yn 18446744073709551615 then
                .simdHi (Nat.shiftRight yn 32) (Nat.lor av (Nat.mul sc.ones (Nat.land yn 4294967295)))
              else
                match mapMOpt (fun x => SymDag.fastFn2Eval f x (.ofNat yn)) (unpackSimdGo av sc.ntid []) with
                | some zs => .vec zs
                | none => .none
            | _, _ =>
              match mapMOpt (fun x => SymDag.fastFn2Eval f x y) (unpackSimdGo av sc.ntid []) with
              | some zs => .vec zs
              | none => .none
        | .scalar (.exact x), .simd32 bv =>
          match simdFn2SV sc f x bv with
          | some rv => .simd32 rv
          | none =>
            match f, x with
            | .ibin .or { width := .w64, .. }, .ofNat xn =>
              if Nat.ble xn 18446744073709551615 then
                .simdHi (Nat.shiftRight xn 32) (Nat.lor bv (Nat.mul sc.ones (Nat.land xn 4294967295)))
              else
                match mapMOpt (fun y => SymDag.fastFn2Eval f (.ofNat xn) y) (unpackSimdGo bv sc.ntid []) with
                | some zs => .vec zs
                | none => .none
            | _, _ =>
              match mapMOpt (fun y => SymDag.fastFn2Eval f x y) (unpackSimdGo bv sc.ntid []) with
              | some zs => .vec zs
              | none => .none
        | .simd32 av, .vec ys =>
          match zipWithM (fun x y => SymDag.fastFn2Eval f x y) (unpackSimdGo av sc.ntid []) ys with
          | some zs => .vec zs
          | none => .none
        | .vec xs, .simd32 bv =>
          match zipWithM (fun x y => SymDag.fastFn2Eval f x y) xs (unpackSimdGo bv sc.ntid []) with
          | some zs => .vec zs
          | none => .none
        | .scalar (.exact x), .vec ys =>
          match mapMOpt (fun y => SymDag.fastFn2Eval f x y) ys with
          | some zs => .vec zs
          | none => .none
        | .vec xs, .scalar (.exact y) =>
          match mapMOpt (fun x => SymDag.fastFn2Eval f x y) xs with
          | some zs => .vec zs
          | none => .none
        | .vec xs, .vec ys =>
          match zipWithM (fun x y => SymDag.fastFn2Eval f x y) xs ys with
          | some zs => .vec zs
          | none => .none
        | _, _ => .none
      else .none
    | .app3 f a b c =>
      match f with
      | .selp =>
        let va := mvGet 12 tr b
        let vb := mvGet 12 tr c
        match mvGet 12 tr a with
        | .scalar (.exact 1) => va
        | .scalar (.exact _) => vb
        | .simd32 cv =>
          if simdIsBool sc cv then
            match asSimdOpt sc va, asSimdOpt sc vb with
            | some av, some bv => .simd32 (simdSelp sc cv av bv)
            | _, _ =>
              match asVecOpt sc.ntid va, asVecOpt sc.ntid vb with
              | some as, some bs =>
                match selpVecList (unpackSimdGo cv sc.ntid []) as bs with
                | some rs => .vec rs
                | none => .none
              | _, _ => .none
          else
            match asVecOpt sc.ntid va, asVecOpt sc.ntid vb with
            | some as, some bs =>
              match selpVecList (unpackSimdGo cv sc.ntid []) as bs with
              | some rs => .vec rs
              | none => .none
            | _, _ => .none
        | .vec cs =>
          match asVecOpt sc.ntid va, asVecOpt sc.ntid vb with
          | some as, some bs =>
            match selpVecList cs as bs with
            | some rs => .vec rs
            | none => .none
          | _, _ => .none
        | _ => .none
      | _ =>
        if isPureIntFn3 f then
          match mvGet 12 tr a, mvGet 12 tr b, mvGet 12 tr c with
          | .scalar (.exact x), .scalar (.exact y), .scalar (.exact z) =>
            match SymDag.fastFn3Eval f x y z with
            | some r => .scalar (.exact r)
            | none => .none
          | _, _, _ => .none
        else .none

private def MVTreeSound (env : Nat → Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (ntid : Nat)
    (dag : SymDag) (tr : MVTree) : Prop :=
  ∀ i < dag.size, (mvGet 12 tr i).Holds env M₀ ntid (dag.termAt i)

private theorem evalInt_some_to_evalVal {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : SymTerm} {z : ℤ} (h : evalInt env M₀ t = some z) :
    t.evalVal env M₀ = some (.int z) := by
  unfold evalInt at h
  cases hv : t.evalVal env M₀ with
  | none => rw [hv] at h; cases h
  | some v => cases v <;> simp [hv] at h; subst h; rfl

private theorem termAt_eq_of_wf {dag : SymDag} (hwf : dag.wf = true) {i : Nat} (hi : i < dag.size) :
    match dag[i]? with
    | some (.const z) => dag.termAt i = .const z
    | some (.var v) => dag.termAt i = .var v
    | some .unknown => dag.termAt i = .unknown
    | some (.app1 f a) => a < i ∧ dag.termAt i = .app1 f (dag.termAt a)
    | some (.app2 f a b) => a < i ∧ b < i ∧ dag.termAt i = .app2 f (dag.termAt a) (dag.termAt b)
    | some (.app3 f a b c) => a < i ∧ b < i ∧ c < i ∧ dag.termAt i = .app3 f (dag.termAt a) (dag.termAt b) (dag.termAt c)
    | none => False := by
  have hwfI : match dag[i]? with
      | some (.const _) | some (.var _) | some .unknown => True
      | some (.app1 _ a) => a < i
      | some (.app2 _ a b) => a < i ∧ b < i
      | some (.app3 _ a b c) => a < i ∧ b < i ∧ c < i
      | none => False := by
    have hgo : ∀ (ns : List SymDagNode) (base j : Nat),
        SymDag.wfGo ns base = true → j < ns.length →
        match ns[j]? with
        | some (.const _) | some (.var _) | some .unknown => True
        | some (.app1 _ a) => a < base + j
        | some (.app2 _ a b) => a < base + j ∧ b < base + j
        | some (.app3 _ a b c) => a < base + j ∧ b < base + j ∧ c < base + j
        | none => False := by
      intro ns
      induction ns with
      | nil => intro _ _ _ hj; simp at hj
      | cons nd rest ih =>
        intro base j hw hj
        cases j with
        | zero =>
          unfold SymDag.wfGo at hw
          simp only [List.getElem?_cons_zero]
          cases nd with
          | const _ | var _ | unknown => trivial
          | app1 _ a =>
            dsimp only at hw ⊢; cases hb : Nat.ble (a + 1) base
            · rw [hb] at hw; simp at hw
            · have := Nat.le_of_ble_eq_true hb; omega
          | app2 _ a b =>
            dsimp only at hw ⊢; cases ha : Nat.ble (a + 1) base <;> cases hb : Nat.ble (b + 1) base
            · rw [ha] at hw; simp at hw
            · rw [ha] at hw; simp at hw
            · rw [ha, hb] at hw; simp at hw
            · have := Nat.le_of_ble_eq_true ha; have := Nat.le_of_ble_eq_true hb; exact ⟨by omega, by omega⟩
          | app3 _ a b c =>
            dsimp only at hw ⊢
            cases ha : Nat.ble (a + 1) base <;> cases hb : Nat.ble (b + 1) base <;> cases hc : Nat.ble (c + 1) base
            all_goals try (simp [ha, hb, hc] at hw)
            have := Nat.le_of_ble_eq_true ha; have := Nat.le_of_ble_eq_true hb; have := Nat.le_of_ble_eq_true hc
            exact ⟨by omega, by omega, by omega⟩
        | succ j' =>
          have hrest : SymDag.wfGo rest (base + 1) = true := by
            unfold SymDag.wfGo at hw
            cases nd <;> simp_all
          have hres := ih (base + 1) j' hrest (by simp at hj; omega)
          have hadd : base + 1 + j' = base + (j' + 1) := by omega
          simpa [hadd] using hres
    have h0 := hgo dag.toList 0 i hwf (by simpa using hi)
    simpa [Array.getElem?_toList] using h0
  let stepT : Array SymTerm → SymDagNode → SymTerm := fun acc node =>
    match node with
    | .const z => .const z
    | .var v => .var v
    | .unknown => .unknown
    | .app1 f a => .app1 f (acc[a]?.getD .unknown)
    | .app2 f a b => .app2 f (acc[a]?.getD .unknown) (acc[b]?.getD .unknown)
    | .app3 f a b c => .app3 f (acc[a]?.getD .unknown) (acc[b]?.getD .unknown) (acc[c]?.getD .unknown)
  have hbt : dag.buildTerms = dag.toList.foldl (fun acc nd => acc.push (stepT acc nd)) #[] := by
    unfold SymDag.buildTerms
    rw [← Array.foldl_toList]
    rfl
  have hpushLen : ∀ (xs : List SymDagNode) (init : Array SymTerm),
      (xs.foldl (fun acc nd => acc.push (stepT acc nd)) init).size = init.size + xs.length := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x rs ih => intro init; simp only [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega
  have hpushPref : ∀ (xs : List SymDagNode) (init : Array SymTerm) (j : Nat),
      j < init.size →
      (xs.foldl (fun acc nd => acc.push (stepT acc nd)) init)[j]? = init[j]? := by
    intro xs; induction xs with
    | nil => intro _ _ _; rfl
    | cons x rs ih =>
      intro init j hj
      simp only [List.foldl_cons]
      rw [ih (init.push (stepT init x)) j (by simp [Array.size_push]; omega)]
      rw [Array.getElem?_push]; simp [Nat.ne_of_lt hj]
  have hsplit : dag.toList = dag.toList.take i ++ [dag[i]] ++ dag.toList.drop (i + 1) := by
    have hiL : i < dag.toList.length := by simpa using hi
    have hdrop : dag.toList.drop i = dag.toList[i] :: dag.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons hiL
    have htd : dag.toList = dag.toList.take i ++ dag.toList.drop i := (List.take_append_drop i dag.toList).symm
    have hgi : dag.toList[i] = dag[i] := rfl
    conv_lhs => rw [htd, hdrop, hgi]
    simp [List.append_assoc]
  set pref := (dag.toList.take i).foldl (fun acc nd => acc.push (stepT acc nd)) #[]
  have hprefLen : pref.size = i := by
    have htl : (dag.toList.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt hi)]
    simp only [pref, hpushLen, Array.size_empty, Nat.zero_add, htl]
  have hbtSplit : dag.buildTerms =
      (dag.toList.drop (i + 1)).foldl (fun acc nd => acc.push (stepT acc nd)) (pref.push (stepT pref dag[i])) := by
    rw [hbt]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have htermAtLt : ∀ k < i, dag.termAt k = pref[k]?.getD .unknown := by
    intro k hk
    unfold SymDag.termAt
    rw [hbtSplit, hpushPref _ _ k (by simp [Array.size_push, hprefLen]; omega)]
    rw [Array.getElem?_push]; simp [hprefLen, Nat.ne_of_lt hk]
  have htermAtI : dag.termAt i = stepT pref dag[i] := by
    unfold SymDag.termAt
    rw [hbtSplit, hpushPref _ _ i (by simp [Array.size_push, hprefLen])]
    rw [Array.getElem?_push]; simp [hprefLen]
  rw [Array.getElem?_eq_getElem hi] at hwfI ⊢
  cases hnd : dag[i] with
  | const z => rw [htermAtI, hnd]
  | var v => rw [htermAtI, hnd]
  | unknown => rw [htermAtI, hnd]
  | app1 f a =>
    rw [hnd] at hwfI
    refine ⟨hwfI, ?_⟩
    rw [htermAtI, hnd]; dsimp only [stepT]; rw [htermAtLt a hwfI]
  | app2 f a b =>
    rw [hnd] at hwfI
    refine ⟨hwfI.1, hwfI.2, ?_⟩
    rw [htermAtI, hnd]; dsimp only [stepT]; rw [htermAtLt a hwfI.1, htermAtLt b hwfI.2]
  | app3 f a b c =>
    rw [hnd] at hwfI
    refine ⟨hwfI.1, hwfI.2.1, hwfI.2.2, ?_⟩
    rw [htermAtI, hnd]; dsimp only [stepT]
    rw [htermAtLt a hwfI.1, htermAtLt b hwfI.2.1, htermAtLt c hwfI.2.2]

private theorem evalModVecNode_sound {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {tmapVals overrides : List (Nat × ℤ)} {ntid : Nat}
    {mod0? mod1? : IterModBind} {part? : Option Nat} {tr : MVTree} {idx : Nat} {nd : SymDagNode}
    (hwf : dag.wf = true)
    (hidx : idx < dag.size)
    (hnd : dag[idx]? = some nd)
    (hnt : ntid < 2 ^ 32)
    (htid : ∀ t < ntid, env t .tid = some (.int (t : ℤ)))
    (hpart : ∀ p, part? = some p → ∀ t < ntid, env t .accessPart = some (.int (p : ℤ)))
    (hiter0 : mod0?.isSome → ∃ k : Nat, (∀ t < ntid, env t (.iter 0) = some (.int (k : ℤ))) ∧ mod0?.Holds k)
    (hiter1 : mod1?.isSome → ∃ k : Nat, (∀ t < ntid, env t (.iter 1) = some (.int (k : ℤ))) ∧ mod1?.Holds k)
    (htmaps : ∀ p ∈ tmapVals, ∀ t < ntid, env t (.tmapBytes p.1) = some (.int p.2))
    (hov : ∀ k z, overrides.lookup k = some z → ∀ t < ntid, evalInt (env t) M₀ (dag.termAt k) = some z)
    (htr : MVTreeSound env M₀ ntid dag tr) :
    (evalModVecNode (mkSimdConsts ntid) tmapVals overrides mod0? mod1? part? tr idx nd).Holds env M₀ ntid (dag.termAt idx) := by
  have eval1Step : ∀ {f : Fn1} {a : SymTerm} {t : Nat} {x y : ℤ},
      isPureIntFn1 f = true → evalInt (env t) M₀ a = some x → f.eval x = some y →
      evalInt (env t) M₀ (.app1 f a) = some y := by
    intro f a t x y hp hxa hfe
    have hfp : f.evalVal M₀ (.int x) = (f.eval x).map .int := by
      cases f <;> simp [isPureIntFn1, Fn1.evalVal, Fn1.isData] at hp ⊢
    simp [evalInt, SymTerm.evalVal, evalInt_some_to_evalVal hxa, hfp, hfe]
  have eval2Step : ∀ {f : Fn2} {a b : SymTerm} {t : Nat} {x y z : ℤ},
      isPureIntFn2 f = true → evalInt (env t) M₀ a = some x → evalInt (env t) M₀ b = some y → f.eval x y = some z →
      evalInt (env t) M₀ (.app2 f a b) = some z := by
    intro f a b t x y z hp hxa hyb hfe
    have hfVal := fn2_evalVal_of_eval (env := env t) (M₀ := M₀) hp hfe
    simp [evalInt, SymTerm.evalVal, evalInt_some_to_evalVal hxa, evalInt_some_to_evalVal hyb, hfVal]
  have unpackHolds : ∀ {a : SymTerm} {av : Nat},
      (ModVecVal.simd32 av).Holds env M₀ ntid a →
      (ModVecVal.vec (unpackSimdGo av ntid [])).Holds env M₀ ntid a := by
    intro a av hv
    obtain ⟨hlen, hget⟩ := unpackSimdGo_sound av ntid []
    refine ⟨by simpa using hlen, fun t ht z hz => ?_⟩
    rw [hget t ht] at hz; injection hz with hzeq; subst hzeq; exact hv.2 t ht
  unfold evalModVecNode
  cases hlk : overrides.lookup idx with
  | some z =>
    intro t ht; exact ⟨z, hov idx z hlk t ht, rfl⟩
  | none =>
    have hta := termAt_eq_of_wf hwf hidx
    rw [hnd] at hta
    cases nd with
    | const z =>
      rw [hta]; intro t _; exact ⟨z, rfl, rfl⟩
    | unknown => trivial
    | var v =>
      rw [hta]
      cases v with
      | tid =>
        refine ⟨tidSimd_clean hnt, fun t ht => ?_⟩
        rw [tidSimd_lane hnt ht]
        simp [evalInt, SymTerm.evalVal, htid t ht]
      | accessPart =>
        cases hp : part? with
        | none => trivial
        | some p =>
          intro t ht; exact ⟨(p : ℤ), by simp [evalInt, SymTerm.evalVal, hpart p hp t ht], rfl⟩
      | iter d =>
        cases d with
        | zero =>
          cases he : evalIterModBind mod0? with
          | none => trivial
          | some mv =>
            have his : mod0?.isSome = true := by cases mod0? <;> simp [evalIterModBind] at he ⊢
            obtain ⟨k, hkEv, hkH⟩ := hiter0 his
            intro t ht
            exact ⟨(k : ℤ), by simp [evalInt, SymTerm.evalVal, hkEv t ht], evalIterModBind_sound he hkH⟩
        | succ d1 =>
          cases d1 with
          | zero =>
            cases he : evalIterModBind mod1? with
            | none => trivial
            | some mv =>
              have his : mod1?.isSome = true := by cases mod1? <;> simp [evalIterModBind] at he ⊢
              obtain ⟨k, hkEv, hkH⟩ := hiter1 his
              intro t ht
              exact ⟨(k : ℤ), by simp [evalInt, SymTerm.evalVal, hkEv t ht], evalIterModBind_sound he hkH⟩
          | succ _ => trivial
      | tmapBytes mo =>
        dsimp only
        cases hm : tmapVals.lookup mo with
        | none => trivial
        | some z =>
          have hmem : (mo, z) ∈ tmapVals := by
            clear * - hm
            induction tmapVals with
            | nil => cases hm
            | cons hd tl ih =>
              unfold List.lookup at hm
              cases heq : (mo == hd.1)
              · rw [heq] at hm; exact List.mem_cons_of_mem _ (ih hm)
              · rw [heq] at hm; injection hm with hz
                have hk : mo = hd.1 := beq_iff_eq.mp heq
                rcases hd with ⟨k0, v0⟩; dsimp only at hk hz; subst hk; subst hz
                exact List.mem_cons_self
          intro t ht
          exact ⟨z, by simp [evalInt, SymTerm.evalVal, htmaps (mo, z) hmem t ht], rfl⟩
      | _ => trivial
    | app1 f a =>
      obtain ⟨haLt, htaEq⟩ := hta
      rw [htaEq]; dsimp only
      split_ifs with hp
      · have hva := htr a (Nat.lt_trans haLt hidx)
        have fast1Eq : ∀ {x y : ℤ}, SymDag.fastFn1EvalIn (fun _ => none) f x = some y → f.eval x = some y := by
          intro x y hfe
          have hfe1 := (SymDag.fastFn1EvalIn_eq (fun _ => none) f x).symm.trans hfe
          cases f <;> simp [isPureIntFn1, Fn1.evalIn] at hp hfe1 ⊢ <;> exact hfe1
        cases hget : mvGet 12 tr a with
        | none => simp only [ModVecVal.Holds]
        | scalar mv =>
          cases mv with
          | modP _ _ _ => simp only [ModVecVal.Holds]
          | exact x =>
            rw [hget] at hva
            cases hfe : SymDag.fastFn1EvalIn (fun _ => none) f x with
            | none => simp only [hfe, ModVecVal.Holds]
            | some z =>
              simp only [hfe, ModVecVal.Holds]
              intro t ht
              obtain ⟨za, hza, hzaEq⟩ := hva t ht
              simp only [ModVal.Holds] at hzaEq; subst hzaEq
              exact ⟨z, eval1Step hp hza (fast1Eq hfe), rfl⟩
        | simd32 av =>
          rw [hget] at hva
          cases hsf : simdFn1 (mkSimdConsts ntid) f av with
          | some rv =>
            simp only [hsf, ModVecVal.Holds]
            obtain ⟨hC, hL⟩ := simdFn1_sound hva.1 hsf
            exact ⟨hC, fun t ht => eval1Step hp (hva.2 t ht) (hL t ht)⟩
          | none =>
            simp only [hsf]; dsimp only [mkSimdConsts]
            have huv := unpackHolds hva
            cases hm : mapMOpt (SymDag.fastFn1EvalIn (fun _ => none) f) (unpackSimdGo av ntid []) with
            | none => simp only [hm, ModVecVal.Holds]
            | some zs =>
              simp only [hm, ModVecVal.Holds]
              obtain ⟨hlen, hmg⟩ := mapMOpt_len_get hm
              have hxsLen := huv.1
              refine ⟨by omega, fun t ht z hz => ?_⟩
              obtain ⟨x, hxGet, hfe⟩ := hmg t (by omega) z hz
              exact eval1Step hp (huv.2 t ht x hxGet) (fast1Eq hfe)
        | simdHi hi lo =>
          rw [hget] at hva
          cases f with
          | lo p =>
            cases p with
            | b64 =>
              simp only [ModVecVal.Holds]
              exact ⟨hva.1, fun t ht => eval1Step hp (hva.2.2 t ht) (simdLo64Hi_sound hva.1 t ht)⟩
            | _ => simp only [ModVecVal.Holds]
          | _ => simp only [ModVecVal.Holds]
        | vec xs =>
          rw [hget] at hva
          cases hm : mapMOpt (SymDag.fastFn1EvalIn (fun _ => none) f) xs with
          | none => simp only [hm, ModVecVal.Holds]
          | some zs =>
            simp only [hm, ModVecVal.Holds]
            obtain ⟨hlen, hmg⟩ := mapMOpt_len_get hm
            have hxsLen := hva.1
            refine ⟨by omega, fun t ht z hz => ?_⟩
            obtain ⟨x, hxGet, hfe⟩ := hmg t (by omega) z hz
            exact eval1Step hp (hva.2 t ht x hxGet) (fast1Eq hfe)
      · trivial
    | app2 f a b =>
      obtain ⟨haLt, hbLt, htaEq⟩ := hta
      rw [htaEq]; dsimp only
      split_ifs with hp
      · have hva := htr a (Nat.lt_trans haLt hidx)
        have hvb := htr b (Nat.lt_trans hbLt hidx)
        have mapLeft : ∀ {xs : List ℤ} {y : ℤ},
            (ModVecVal.vec xs).Holds env M₀ ntid (dag.termAt a) →
            (∀ t < ntid, evalInt (env t) M₀ (dag.termAt b) = some y) →
            (match mapMOpt (fun x => SymDag.fastFn2Eval f x y) xs with
             | some zs => ModVecVal.vec zs | none => .none).Holds env M₀ ntid (.app2 f (dag.termAt a) (dag.termAt b)) := by
          intro xs y hvx hby
          cases hm : mapMOpt (fun x => SymDag.fastFn2Eval f x y) xs with
          | none => simp only [ModVecVal.Holds]
          | some zs =>
            simp only [ModVecVal.Holds]
            obtain ⟨hlen, hmg⟩ := mapMOpt_len_get hm
            have hxsLen := hvx.1
            refine ⟨by omega, fun t ht z hz => ?_⟩
            obtain ⟨x, hxGet, hfe⟩ := hmg t (by omega) z hz
            exact eval2Step hp (hvx.2 t ht x hxGet) (hby t ht) ((SymDag.fastFn2Eval_eq f x y).symm.trans hfe)
        have mapRight : ∀ {x : ℤ} {ys : List ℤ},
            (∀ t < ntid, evalInt (env t) M₀ (dag.termAt a) = some x) →
            (ModVecVal.vec ys).Holds env M₀ ntid (dag.termAt b) →
            (match mapMOpt (fun y => SymDag.fastFn2Eval f x y) ys with
             | some zs => ModVecVal.vec zs | none => .none).Holds env M₀ ntid (.app2 f (dag.termAt a) (dag.termAt b)) := by
          intro x ys hax hvy
          cases hm : mapMOpt (fun y => SymDag.fastFn2Eval f x y) ys with
          | none => simp only [ModVecVal.Holds]
          | some zs =>
            simp only [ModVecVal.Holds]
            obtain ⟨hlen, hmg⟩ := mapMOpt_len_get hm
            have hysLen := hvy.1
            refine ⟨by omega, fun t ht z hz => ?_⟩
            obtain ⟨y, hyGet, hfe⟩ := hmg t (by omega) z hz
            exact eval2Step hp (hax t ht) (hvy.2 t ht y hyGet) ((SymDag.fastFn2Eval_eq f x y).symm.trans hfe)
        have zipBoth : ∀ {xs ys : List ℤ},
            (ModVecVal.vec xs).Holds env M₀ ntid (dag.termAt a) →
            (ModVecVal.vec ys).Holds env M₀ ntid (dag.termAt b) →
            (match zipWithM (fun x y => SymDag.fastFn2Eval f x y) xs ys with
             | some zs => ModVecVal.vec zs | none => .none).Holds env M₀ ntid (.app2 f (dag.termAt a) (dag.termAt b)) := by
          intro xs ys hvx hvy
          cases hm : zipWithM (fun x y => SymDag.fastFn2Eval f x y) xs ys with
          | none => simp only [ModVecVal.Holds]
          | some zs =>
            simp only [ModVecVal.Holds]
            obtain ⟨hl1, hl2, hmg⟩ := zipWithM_len_get hm
            have hxsLen := hvx.1
            refine ⟨by omega, fun t ht z hz => ?_⟩
            obtain ⟨x, y, hxGet, hyGet, hfe⟩ := hmg t (by omega) z hz
            exact eval2Step hp (hvx.2 t ht x hxGet) (hvy.2 t ht y hyGet) ((SymDag.fastFn2Eval_eq f x y).symm.trans hfe)
        cases hga : mvGet 12 tr a with
        | none | simdHi _ _ => simp only [ModVecVal.Holds]
        | scalar va =>
          rw [hga] at hva
          cases hgb : mvGet 12 tr b with
          | none | simdHi _ _ => simp only [ModVecVal.Holds]
          | scalar vb =>
            rw [hgb] at hvb
            cases hfe : evalModFn2 f va vb with
            | none => simp only [hfe, ModVecVal.Holds]
            | some r =>
              simp only [hfe, ModVecVal.Holds]
              intro t ht
              obtain ⟨za, hza, hma⟩ := hva t ht
              obtain ⟨zb, hzb, hmb⟩ := hvb t ht
              obtain ⟨z, hfVal, hmr⟩ := evalModFn2_sound (env := env t) (M₀ := M₀) hp hfe hma hmb
              exact ⟨z, by simp [evalInt, SymTerm.evalVal, evalInt_some_to_evalVal hza, evalInt_some_to_evalVal hzb, hfVal], hmr⟩
          | simd32 bv =>
            rw [hgb] at hvb
            cases va with
            | modP _ _ _ => simp only [ModVecVal.Holds]
            | exact x =>
              have hax : ∀ t < ntid, evalInt (env t) M₀ (dag.termAt a) = some x := fun t ht => by
                obtain ⟨za, hza, hEq⟩ := hva t ht; simp only [ModVal.Holds] at hEq; subst hEq; exact hza
              cases hsf : simdFn2SV (mkSimdConsts ntid) f x bv with
              | some rv =>
                simp only [hsf, ModVecVal.Holds]
                obtain ⟨hC, hL⟩ := simdFn2SV_sound hvb.1 hsf
                exact ⟨hC, fun t ht => eval2Step hp (hax t ht) (hvb.2 t ht) (hL t ht)⟩
              | none =>
                simp only [hsf]
                cases f with
                | ibin op ty =>
                  cases op with
                  | or =>
                    rcases ty with ⟨bas, tw⟩
                    cases tw with
                    | w64 =>
                      cases x with
                      | ofNat xn =>
                        dsimp only
                        by_cases hle : Nat.ble xn 18446744073709551615 = true
                        · rw [if_pos hle]
                          have hxn : xn < 2 ^ 64 := by have := Nat.le_of_ble_eq_true hle; omega
                          obtain ⟨hhi, hC, hL⟩ := simdOr64SV_sound (bas := bas) hvb.1 hxn
                          exact ⟨hC, hhi, fun t ht => eval2Step hp (hax t ht) (hvb.2 t ht) (hL t ht)⟩
                        · rw [if_neg hle]
                          exact mapRight hax (unpackHolds hvb)
                      | negSucc _ => exact mapRight hax (unpackHolds hvb)
                    | _ => exact mapRight hax (unpackHolds hvb)
                  | _ => exact mapRight hax (unpackHolds hvb)
                | _ => exact mapRight hax (unpackHolds hvb)
          | vec ys =>
            rw [hgb] at hvb
            cases va with
            | modP _ _ _ => simp only [ModVecVal.Holds]
            | exact x =>
              exact mapRight (fun t ht => by obtain ⟨za, hza, hEq⟩ := hva t ht; simp only [ModVal.Holds] at hEq; subst hEq; exact hza) hvb
        | simd32 av =>
          rw [hga] at hva
          cases hgb : mvGet 12 tr b with
          | none | simdHi _ _ => simp only [ModVecVal.Holds]
          | simd32 bv =>
            rw [hgb] at hvb
            cases hsf : simdFn2VV (mkSimdConsts ntid) f av bv with
            | some rv =>
              simp only [hsf, ModVecVal.Holds]
              obtain ⟨hC, hL⟩ := simdFn2VV_sound hva.1 hvb.1 hsf
              exact ⟨hC, fun t ht => eval2Step hp (hva.2 t ht) (hvb.2 t ht) (hL t ht)⟩
            | none =>
              simp only [hsf]; dsimp only [mkSimdConsts]
              exact zipBoth (unpackHolds hva) (unpackHolds hvb)
          | scalar vb =>
            rw [hgb] at hvb
            cases vb with
            | modP _ _ _ => simp only [ModVecVal.Holds]
            | exact y =>
              have hby : ∀ t < ntid, evalInt (env t) M₀ (dag.termAt b) = some y := fun t ht => by
                obtain ⟨zb, hzb, hEq⟩ := hvb t ht; simp only [ModVal.Holds] at hEq; subst hEq; exact hzb
              cases hsf : simdFn2VS (mkSimdConsts ntid) f av y with
              | some rv =>
                simp only [hsf, ModVecVal.Holds]
                obtain ⟨hC, hL⟩ := simdFn2VS_sound hva.1 hsf
                exact ⟨hC, fun t ht => eval2Step hp (hva.2 t ht) (hby t ht) (hL t ht)⟩
              | none =>
                simp only [hsf]
                cases f with
                | ibin op ty =>
                  cases op with
                  | or =>
                    rcases ty with ⟨bas, tw⟩
                    cases tw with
                    | w64 =>
                      cases y with
                      | ofNat yn =>
                        dsimp only
                        by_cases hle : Nat.ble yn 18446744073709551615 = true
                        · rw [if_pos hle]
                          have hyn : yn < 2 ^ 64 := by have := Nat.le_of_ble_eq_true hle; omega
                          obtain ⟨hhi, hC, hL⟩ := simdOr64VS_sound (bas := bas) hva.1 hyn
                          exact ⟨hC, hhi, fun t ht => eval2Step hp (hva.2 t ht) (hby t ht) (hL t ht)⟩
                        · rw [if_neg hle]
                          exact mapLeft (unpackHolds hva) hby
                      | negSucc _ => exact mapLeft (unpackHolds hva) hby
                    | _ => exact mapLeft (unpackHolds hva) hby
                  | _ => exact mapLeft (unpackHolds hva) hby
                | _ => exact mapLeft (unpackHolds hva) hby
          | vec ys =>
            rw [hgb] at hvb; dsimp only [mkSimdConsts]
            exact zipBoth (unpackHolds hva) hvb
        | vec xs =>
          rw [hga] at hva
          cases hgb : mvGet 12 tr b with
          | none | simdHi _ _ => simp only [ModVecVal.Holds]
          | scalar vb =>
            rw [hgb] at hvb
            cases vb with
            | modP _ _ _ => simp only [ModVecVal.Holds]
            | exact y =>
              exact mapLeft hva (fun t ht => by obtain ⟨zb, hzb, hEq⟩ := hvb t ht; simp only [ModVal.Holds] at hEq; subst hEq; exact hzb)
          | simd32 bv =>
            rw [hgb] at hvb; dsimp only [mkSimdConsts]
            exact zipBoth hva (unpackHolds hvb)
          | vec ys =>
            rw [hgb] at hvb; exact zipBoth hva hvb
      · trivial
    | app3 f a b c =>
      obtain ⟨haLt, hbLt, hcLt, htaEq⟩ := hta
      rw [htaEq]
      have hva := htr a (Nat.lt_trans haLt hidx)
      have hvb := htr b (Nat.lt_trans hbLt hidx)
      have hvc := htr c (Nat.lt_trans hcLt hidx)
      have selpFallback : ∀ {cs : List ℤ},
          (ModVecVal.vec cs).Holds env M₀ ntid (dag.termAt a) →
          (match asVecOpt ntid (mvGet 12 tr b), asVecOpt ntid (mvGet 12 tr c) with
           | some as, some bs => match selpVecList cs as bs with | some rs => ModVecVal.vec rs | none => .none
           | _, _ => .none).Holds env M₀ ntid (.app3 .selp (dag.termAt a) (dag.termAt b) (dag.termAt c)) := by
        intro cs hcs
        cases hvb' : asVecOpt ntid (mvGet 12 tr b) with
        | none => dsimp only; simp only [ModVecVal.Holds]
        | some as =>
          cases hvc' : asVecOpt ntid (mvGet 12 tr c) with
          | none => dsimp only; simp only [ModVecVal.Holds]
          | some bs =>
            have has := asVecOpt_holds hvb hvb'
            have hbs := asVecOpt_holds hvc hvc'
            dsimp only
            cases hs : selpVecList cs as bs with
            | none => simp only [ModVecVal.Holds]
            | some rs =>
              simp only [ModVecVal.Holds]
              obtain ⟨hl1, hl2, hl3, hsg⟩ := selpVecList_len_get hs
              have hcsLen := hcs.1
              refine ⟨by omega, fun t ht r hr => ?_⟩
              obtain ⟨cv, av, bv, hcG, haG, hbG, hrEq⟩ := hsg t (by omega) r hr
              have hzc := hcs.2 t ht cv hcG
              have hza := has.2 t ht av haG
              have hzb := hbs.2 t ht bv hbG
              subst hrEq
              by_cases h1 : cv = 1
              · subst h1; simp [evalInt, SymTerm.evalVal, evalInt_some_to_evalVal hzc, evalInt_some_to_evalVal hza]
              · simp [evalInt, SymTerm.evalVal, evalInt_some_to_evalVal hzc, h1, evalInt_some_to_evalVal hzb]
      have selpConst : ∀ {cv : ℤ} {v : ModVecVal},
          (∀ t < ntid, evalInt (env t) M₀ (dag.termAt a) = some cv) →
          v.Holds env M₀ ntid (if cv = 1 then dag.termAt b else dag.termAt c) →
          v.Holds env M₀ ntid (.app3 .selp (dag.termAt a) (dag.termAt b) (dag.termAt c)) := by
        intro cv v hca hv
        have step : ∀ {t : Nat} {z : ℤ}, t < ntid →
            evalInt (env t) M₀ (if cv = 1 then dag.termAt b else dag.termAt c) = some z →
            evalInt (env t) M₀ (.app3 .selp (dag.termAt a) (dag.termAt b) (dag.termAt c)) = some z := by
          intro t z ht hz
          by_cases h1 : cv = 1
          · rw [if_pos h1] at hz; subst h1
            simp [evalInt, SymTerm.evalVal, evalInt_some_to_evalVal (hca t ht), evalInt_some_to_evalVal hz]
          · rw [if_neg h1] at hz
            simp [evalInt, SymTerm.evalVal, evalInt_some_to_evalVal (hca t ht), h1, evalInt_some_to_evalVal hz]
        cases v with
        | none => trivial
        | scalar mv =>
          intro t ht; obtain ⟨z, hz, hm⟩ := hv t ht; exact ⟨z, step ht hz, hm⟩
        | simd32 w =>
          exact ⟨hv.1, fun t ht => step ht (hv.2 t ht)⟩
        | simdHi hi lo =>
          exact ⟨hv.1, hv.2.1, fun t ht => step ht (hv.2.2 t ht)⟩
        | vec ws =>
          exact ⟨hv.1, fun t ht z hz => step ht (hv.2 t ht z hz)⟩
      by_cases hselp : f = .selp
      · subst hselp; dsimp only
        cases hga : mvGet 12 tr a with
        | none | simdHi _ _ => simp only [ModVecVal.Holds]
        | scalar mv =>
          rw [hga] at hva
          cases mv with
          | modP _ _ _ => simp only [ModVecVal.Holds]
          | exact cv =>
            have hca : ∀ t < ntid, evalInt (env t) M₀ (dag.termAt a) = some cv := fun t ht => by
              obtain ⟨zc, hzc, hEq⟩ := hva t ht; simp only [ModVal.Holds] at hEq; subst hEq; exact hzc
            by_cases h1 : cv = 1
            · subst h1; exact selpConst hca (by simpa using hvb)
            · have hmatch : (match ModVecVal.scalar (ModVal.exact cv) with
                  | .scalar (.exact 1) => mvGet 12 tr b
                  | .scalar (.exact _) => mvGet 12 tr c
                  | .simd32 cv' =>
                    if simdIsBool (mkSimdConsts ntid) cv' then
                      match asSimdOpt (mkSimdConsts ntid) (mvGet 12 tr b), asSimdOpt (mkSimdConsts ntid) (mvGet 12 tr c) with
                      | some av, some bv => .simd32 (simdSelp (mkSimdConsts ntid) cv' av bv)
                      | _, _ =>
                        match asVecOpt (mkSimdConsts ntid).ntid (mvGet 12 tr b), asVecOpt (mkSimdConsts ntid).ntid (mvGet 12 tr c) with
                        | some as, some bs => match selpVecList (unpackSimdGo cv' (mkSimdConsts ntid).ntid []) as bs with | some rs => .vec rs | none => .none
                        | _, _ => .none
                    else
                      match asVecOpt (mkSimdConsts ntid).ntid (mvGet 12 tr b), asVecOpt (mkSimdConsts ntid).ntid (mvGet 12 tr c) with
                      | some as, some bs => match selpVecList (unpackSimdGo cv' (mkSimdConsts ntid).ntid []) as bs with | some rs => .vec rs | none => .none
                      | _, _ => .none
                  | .vec cs =>
                    match asVecOpt (mkSimdConsts ntid).ntid (mvGet 12 tr b), asVecOpt (mkSimdConsts ntid).ntid (mvGet 12 tr c) with
                    | some as, some bs => match selpVecList cs as bs with | some rs => .vec rs | none => .none
                    | _, _ => .none
                  | _ => .none) = mvGet 12 tr c := by
                cases cv with
                | ofNat n =>
                  cases n with
                  | zero => rfl
                  | succ m => cases m with | zero => exact absurd rfl h1 | succ _ => rfl
                | negSucc _ => rfl
              rw [hmatch]; exact selpConst hca (by simpa [h1] using hvc)
        | simd32 cv =>
          rw [hga] at hva; dsimp only
          by_cases hbool : simdIsBool (mkSimdConsts ntid) cv = true
          · rw [if_pos hbool]
            have hbc := simdIsBool_sound hva.1 hbool
            cases hsb : asSimdOpt (mkSimdConsts ntid) (mvGet 12 tr b) with
            | none => dsimp only [mkSimdConsts]; exact selpFallback (unpackHolds hva)
            | some av =>
              cases hsc : asSimdOpt (mkSimdConsts ntid) (mvGet 12 tr c) with
              | none => dsimp only [mkSimdConsts]; exact selpFallback (unpackHolds hva)
              | some bv =>
                have hav := asSimdOpt_holds hvb hsb
                have hbv := asSimdOpt_holds hvc hsc
                refine ⟨simdSelp_clean hbc hav.1 hbv.1, fun t ht => ?_⟩
                rw [simdSelp_lane hbc hav.1 hbv.1 ht]
                have hzc := hva.2 t ht; have hza := hav.2 t ht; have hzb := hbv.2 t ht
                by_cases h1 : simdLane cv t = 1
                · simp [h1, evalInt, SymTerm.evalVal, evalInt_some_to_evalVal hzc, evalInt_some_to_evalVal hza]
                · have hne1 : (simdLane cv t : ℤ) ≠ 1 := by omega
                  simp [h1, hne1, evalInt, SymTerm.evalVal, evalInt_some_to_evalVal hzc, evalInt_some_to_evalVal hzb]
          · rw [if_neg hbool]; dsimp only [mkSimdConsts]; exact selpFallback (unpackHolds hva)
        | vec cs =>
          rw [hga] at hva; dsimp only [mkSimdConsts]; exact selpFallback hva
      · have hmatch3 : (match f with
            | .selp =>
              let va := mvGet 12 tr b; let vb := mvGet 12 tr c
              match mvGet 12 tr a with
              | .scalar (.exact 1) => va
              | .scalar (.exact _) => vb
              | .simd32 cv =>
                if simdIsBool (mkSimdConsts ntid) cv then
                  match asSimdOpt (mkSimdConsts ntid) va, asSimdOpt (mkSimdConsts ntid) vb with
                  | some av, some bv => .simd32 (simdSelp (mkSimdConsts ntid) cv av bv)
                  | _, _ =>
                    match asVecOpt (mkSimdConsts ntid).ntid va, asVecOpt (mkSimdConsts ntid).ntid vb with
                    | some as, some bs => match selpVecList (unpackSimdGo cv (mkSimdConsts ntid).ntid []) as bs with | some rs => .vec rs | none => .none
                    | _, _ => .none
                else
                  match asVecOpt (mkSimdConsts ntid).ntid va, asVecOpt (mkSimdConsts ntid).ntid vb with
                  | some as, some bs => match selpVecList (unpackSimdGo cv (mkSimdConsts ntid).ntid []) as bs with | some rs => .vec rs | none => .none
                  | _, _ => .none
              | .vec cs =>
                match asVecOpt (mkSimdConsts ntid).ntid va, asVecOpt (mkSimdConsts ntid).ntid vb with
                | some as, some bs => match selpVecList cs as bs with | some rs => .vec rs | none => .none
                | _, _ => .none
              | _ => .none
            | _ =>
              if isPureIntFn3 f then
                match mvGet 12 tr a, mvGet 12 tr b, mvGet 12 tr c with
                | .scalar (.exact x), .scalar (.exact y), .scalar (.exact z) =>
                  match SymDag.fastFn3Eval f x y z with
                  | some r => .scalar (.exact r)
                  | none => .none
                | _, _, _ => .none
              else .none) =
          (if isPureIntFn3 f then
            match mvGet 12 tr a, mvGet 12 tr b, mvGet 12 tr c with
            | .scalar (.exact x), .scalar (.exact y), .scalar (.exact z) =>
              match SymDag.fastFn3Eval f x y z with
              | some r => .scalar (.exact r)
              | none => .none
            | _, _, _ => .none
          else .none) := by
          cases f <;> first | exact absurd rfl hselp | rfl
        dsimp only; rw [hmatch3]
        split_ifs with hp
        · cases hga : mvGet 12 tr a with
          | none | vec _ | simd32 _ | simdHi _ _ => simp only [ModVecVal.Holds]
          | scalar mva =>
            cases mva with | modP _ _ _ => simp only [ModVecVal.Holds] | exact x =>
            cases hgb : mvGet 12 tr b with
            | none | vec _ | simd32 _ | simdHi _ _ => simp only [ModVecVal.Holds]
            | scalar mvb =>
              cases mvb with | modP _ _ _ => simp only [ModVecVal.Holds] | exact y =>
              cases hgc : mvGet 12 tr c with
              | none | vec _ | simd32 _ | simdHi _ _ => simp only [ModVecVal.Holds]
              | scalar mvc =>
                cases mvc with | modP _ _ _ => simp only [ModVecVal.Holds] | exact w =>
                cases hfe : SymDag.fastFn3Eval f x y w with
                | none => simp only [hfe, ModVecVal.Holds]
                | some z =>
                  simp only [hfe, ModVecVal.Holds]
                  rw [hga] at hva; rw [hgb] at hvb; rw [hgc] at hvc
                  intro t ht
                  obtain ⟨za, hza, hzaEq⟩ := hva t ht; simp only [ModVal.Holds] at hzaEq; subst hzaEq
                  obtain ⟨zb, hzb, hzbEq⟩ := hvb t ht; simp only [ModVal.Holds] at hzbEq; subst hzbEq
                  obtain ⟨zc, hzc, hzcEq⟩ := hvc t ht; simp only [ModVal.Holds] at hzcEq; subst hzcEq
                  have hfe' := (SymDag.fastFn3Eval_eq f za zb zc).symm.trans hfe
                  have hfp : Fn3.evalVal (𝕜 := 𝕜) f (.int za) (.int zb) (.int zc) = (Fn3.eval f za zb zc).map .int := by
                    cases f <;> simp [isPureIntFn3, Fn3.evalVal, Fn3.isData] at hp ⊢
                  refine ⟨z, ?_, rfl⟩
                  cases f <;> simp [isPureIntFn3] at hp
                  all_goals simp [evalInt, SymTerm.evalVal, evalInt_some_to_evalVal hza, evalInt_some_to_evalVal hzb,
                    evalInt_some_to_evalVal hzc, hfp, hfe']
        · trivial

private def forceZListAccK {α : Type} : List ℤ → List ℤ → (List ℤ → α) → α
  | [], acc, k => k acc.reverse
  | .ofNat n :: xs, acc, k => forceNatK n fun n' => forceZListAccK xs (.ofNat n' :: acc) k
  | .negSucc n :: xs, acc, k => forceNatK n fun n' => forceZListAccK xs (.negSucc n' :: acc) k

private theorem forceZListAccK_eq {α : Type} : ∀ (xs acc : List ℤ) (k : List ℤ → α),
    forceZListAccK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forceZListAccK]
  | .ofNat n :: xs, acc, k => by
    unfold forceZListAccK; rw [forceNatK_eq, forceZListAccK_eq]; simp [List.reverse_cons, List.append_assoc]
  | .negSucc n :: xs, acc, k => by
    unfold forceZListAccK; rw [forceNatK_eq, forceZListAccK_eq]; simp [List.reverse_cons, List.append_assoc]

private def forceMVK {α : Type} (v : ModVecVal) (k : ModVecVal → α) : α :=
  match v with
  | .none => k .none
  | .scalar (.exact (.ofNat n)) => forceNatK n fun n' => k (.scalar (.exact (.ofNat n')))
  | .scalar (.exact (.negSucc n)) => forceNatK n fun n' => k (.scalar (.exact (.negSucc n')))
  | .scalar (.modP p r b) => forceNatK p fun p' => forceNatK r fun r' => forceNatK b fun b' => k (.scalar (.modP p' r' b'))
  | .simd32 m => forceNatK m fun m' => k (.simd32 m')
  | .simdHi hi lo => forceNatK hi fun hi' => forceNatK lo fun lo' => k (.simdHi hi' lo')
  | .vec zs => forceZListAccK zs [] fun zs' => k (.vec zs')

private theorem forceMVK_eq {α : Type} (v : ModVecVal) (k : ModVecVal → α) : forceMVK v k = k v := by
  cases v with
  | none => rfl
  | scalar mv =>
    cases mv with
    | exact z => cases z <;> simp [forceMVK, forceNatK_eq]
    | modP p r b => simp [forceMVK, forceNatK_eq]
  | simd32 m => simp [forceMVK, forceNatK_eq]
  | simdHi hi lo => simp [forceMVK, forceNatK_eq]
  | vec zs => simp [forceMVK, forceZListAccK_eq]

private def mvSetK {α : Type} : Nat → MVTree → Nat → ModVecVal → (MVTree → α) → α
  | 0, .empty, _, v, k => k (.node v .empty .empty)
  | 0, .node _ l r, _, v, k => k (.node v l r)
  | d + 1, .empty, idx, v, k =>
    if idx % 2 == 0 then
      mvSetK d .empty (idx / 2) v fun l' => k (.node .none l' .empty)
    else
      mvSetK d .empty (idx / 2) v fun r' => k (.node .none .empty r')
  | d + 1, .node u l r, idx, v, k =>
    if idx % 2 == 0 then
      mvSetK d l (idx / 2) v fun l' => k (.node u l' r)
    else
      mvSetK d r (idx / 2) v fun r' => k (.node u l r')

private theorem mvSetK_eq {α : Type} : ∀ (d : Nat) (tr : MVTree) (idx : Nat) (v : ModVecVal) (k : MVTree → α),
    mvSetK d tr idx v k = k (mvSet d tr idx v)
  | 0, .empty, _, _, _ => rfl
  | 0, .node _ _ _, _, _, _ => rfl
  | d + 1, .empty, idx, v, k => by
    unfold mvSetK mvSet; split_ifs <;> exact mvSetK_eq d .empty (idx / 2) v _
  | d + 1, .node u l r, idx, v, k => by
    unfold mvSetK mvSet; split_ifs <;> [exact mvSetK_eq d l (idx / 2) v _; exact mvSetK_eq d r (idx / 2) v _]

/-- Single-pass DAG evaluator collecting any unevaluated (`.none`) nodes into `dynNodes` for fast replay. -/
def evalModDagNodes (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (part? : Option Nat) :
    List (Nat × SymDagNode) → MVTree → List (Nat × SymDagNode) → MVTree × List (Nat × SymDagNode)
  | [], tr, dynRev => (tr, dynRev.reverse)
  | (idx, nd) :: rest, tr, dynRev =>
    let v := evalModVecNode sc tmapVals overrides mod0? mod1? part? tr idx nd
    match v with
    | .none => evalModDagNodes sc tmapVals overrides mod0? mod1? part? rest tr ((idx, nd) :: dynRev)
    | _ => evalModDagNodes sc tmapVals overrides mod0? mod1? part? rest (mvSet 12 tr idx v) dynRev

/-- CPS strict-forcing DAG evaluator (prevents Lean kernel call-by-name thunk explosion on shared DAG nodes). -/
def evalModDagNodesK {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (part? : Option Nat) :
    List (Nat × SymDagNode) → MVTree → List (Nat × SymDagNode) →
    (MVTree → List (Nat × SymDagNode) → α) → α
  | [], tr, dynRev, k => k tr dynRev.reverse
  | (idx, nd) :: rest, tr, dynRev, k =>
    forceMVK (evalModVecNode sc tmapVals overrides mod0? mod1? part? tr idx nd) fun v =>
      match v with
      | .none => evalModDagNodesK sc tmapVals overrides mod0? mod1? part? rest tr ((idx, nd) :: dynRev) k
      | _ =>
        mvSetK 12 tr idx v fun tr' =>
          evalModDagNodesK sc tmapVals overrides mod0? mod1? part? rest tr' dynRev k

private theorem evalModDagNodesK_eq {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (part? : Option Nat) :
    ∀ (ns : List (Nat × SymDagNode)) (tr : MVTree) (dynRev : List (Nat × SymDagNode))
      (k : MVTree → List (Nat × SymDagNode) → α),
      evalModDagNodesK sc tmapVals overrides mod0? mod1? part? ns tr dynRev k =
        let res := evalModDagNodes sc tmapVals overrides mod0? mod1? part? ns tr dynRev
        k res.1 res.2
  | [], _, _, _ => rfl
  | (idx, nd) :: rest, tr, dynRev, k => by
    unfold evalModDagNodesK evalModDagNodes
    rw [forceMVK_eq]
    cases evalModVecNode sc tmapVals overrides mod0? mod1? part? tr idx nd with
    | none => exact evalModDagNodesK_eq sc tmapVals overrides mod0? mod1? part? rest tr ((idx, nd) :: dynRev) k
    | scalar _ | simd32 _ | simdHi _ _ | vec _ =>
      dsimp only; rw [mvSetK_eq]
      exact evalModDagNodesK_eq sc tmapVals overrides mod0? mod1? part? rest _ dynRev k

private theorem evalModDagNodes_sound {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {tmapVals overrides : List (Nat × ℤ)} {ntid : Nat}
    {mod0? mod1? : IterModBind} {part? : Option Nat}
    (hwf : dag.wf = true) (hsz : dag.size ≤ 4096) (hnt : ntid < 2 ^ 32)
    (htid : ∀ t < ntid, env t .tid = some (.int (t : ℤ)))
    (hpart : ∀ p, part? = some p → ∀ t < ntid, env t .accessPart = some (.int (p : ℤ)))
    (hiter0 : mod0?.isSome → ∃ k : Nat, (∀ t < ntid, env t (.iter 0) = some (.int (k : ℤ))) ∧ mod0?.Holds k)
    (hiter1 : mod1?.isSome → ∃ k : Nat, (∀ t < ntid, env t (.iter 1) = some (.int (k : ℤ))) ∧ mod1?.Holds k)
    (htmaps : ∀ p ∈ tmapVals, ∀ t < ntid, env t (.tmapBytes p.1) = some (.int p.2))
    (hov : ∀ k z, overrides.lookup k = some z → ∀ t < ntid, evalInt (env t) M₀ (dag.termAt k) = some z) :
    ∀ (nodes : List (Nat × SymDagNode)) (tr : MVTree) (dynRev : List (Nat × SymDagNode)),
      (∀ p ∈ nodes, p.1 < dag.size ∧ dag[p.1]? = some p.2) →
      (∀ p ∈ dynRev, p.1 < dag.size ∧ dag[p.1]? = some p.2) →
      MVTreeSound env M₀ ntid dag tr →
      let res := evalModDagNodes (mkSimdConsts ntid) tmapVals overrides mod0? mod1? part? nodes tr dynRev
      MVTreeSound env M₀ ntid dag res.1 ∧
      (∀ p ∈ res.2, p.1 < dag.size ∧ dag[p.1]? = some p.2)
  | [], tr, dynRev, _, hdyn, htr =>
    ⟨htr, fun p hp => hdyn p (List.mem_reverse.mp hp)⟩
  | (idx, nd) :: rest, tr, dynRev, hnodes, hdyn, htr => by
    unfold evalModDagNodes
    have hcur := hnodes (idx, nd) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < dag.size ∧ dag[p.1]? = some p.2 :=
      fun p hp => hnodes p (List.mem_cons_of_mem _ hp)
    have hv := evalModVecNode_sound hwf hcur.1 hcur.2 hnt htid hpart hiter0 hiter1 htmaps hov htr
    cases hveq : evalModVecNode (mkSimdConsts ntid) tmapVals overrides mod0? mod1? part? tr idx nd with
    | none =>
      exact evalModDagNodes_sound hwf hsz hnt htid hpart hiter0 hiter1 htmaps hov rest tr ((idx, nd) :: dynRev) hrest
        (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp' ; exact hcur ; exact hdyn p hp') htr
    | scalar mv =>
      rw [hveq] at hv
      have htr' : MVTreeSound env M₀ ntid dag (mvSet 12 tr idx (.scalar mv)) := by
        intro i hi; rw [mvGet_mvSet 12 tr idx (.scalar mv) i (by omega) (by omega)]
        split_ifs with heq; · have : i = idx := beq_iff_eq.mp heq; subst this; exact hv
        · exact htr i hi
      exact evalModDagNodes_sound hwf hsz hnt htid hpart hiter0 hiter1 htmaps hov rest _ dynRev hrest hdyn htr'
    | simd32 sv =>
      rw [hveq] at hv
      have htr' : MVTreeSound env M₀ ntid dag (mvSet 12 tr idx (.simd32 sv)) := by
        intro i hi; rw [mvGet_mvSet 12 tr idx (.simd32 sv) i (by omega) (by omega)]
        split_ifs with heq; · have : i = idx := beq_iff_eq.mp heq; subst this; exact hv
        · exact htr i hi
      exact evalModDagNodes_sound hwf hsz hnt htid hpart hiter0 hiter1 htmaps hov rest _ dynRev hrest hdyn htr'
    | simdHi hi lo =>
      rw [hveq] at hv
      have htr' : MVTreeSound env M₀ ntid dag (mvSet 12 tr idx (.simdHi hi lo)) := by
        intro i hi'; rw [mvGet_mvSet 12 tr idx (.simdHi hi lo) i (by omega) (by omega)]
        split_ifs with heq; · have : i = idx := beq_iff_eq.mp heq; subst this; exact hv
        · exact htr i hi'
      exact evalModDagNodes_sound hwf hsz hnt htid hpart hiter0 hiter1 htmaps hov rest _ dynRev hrest hdyn htr'
    | vec zs =>
      rw [hveq] at hv
      have htr' : MVTreeSound env M₀ ntid dag (mvSet 12 tr idx (.vec zs)) := by
        intro i hi; rw [mvGet_mvSet 12 tr idx (.vec zs) i (by omega) (by omega)]
        split_ifs with heq; · have : i = idx := beq_iff_eq.mp heq; subst this; exact hv
        · exact htr i hi
      exact evalModDagNodes_sound hwf hsz hnt htid hpart hiter0 hiter1 htmaps hov rest _ dynRev hrest hdyn htr'

/-- Modular address profile specification inside a case. -/
structure ModAddrSpec where
  root       : Nat
  tids       : List Nat
  parts      : Nat
  modKeyIdx? : Option Nat := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Verified modular address profile entry built from `SymDag`. -/
structure ModAddrEntry where
  addr  : SymTerm
  tids  : List Nat
  parts : Nat
  mod0? : IterModBind
  mod1? : IterModBind
  prof  : AddrProfile
  deriving BEq, Repr, Inhabited

private def activeTidsOfVecZ : List ℤ → Nat → List Nat
  | [], _ => []
  | z :: rest, t => if z == 1 then t :: activeTidsOfVecZ rest (t + 1) else activeTidsOfVecZ rest (t + 1)

private theorem mem_activeTidsOfVecZ {zs : List ℤ} {t : Nat} :
    ∀ {base : Nat}, zs[t]? = some 1 → base + t ∈ activeTidsOfVecZ zs base := by
  induction zs generalizing t with
  | nil => intro _ h; simp at h
  | cons z rest ih =>
    intro base h
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp [activeTidsOfVecZ]
    | succ t' =>
      simp only [List.getElem?_cons_succ] at h
      have hmem := ih (base := base + 1) h
      have hadd : base + (t' + 1) = base + 1 + t' := by omega
      rw [hadd]
      unfold activeTidsOfVecZ
      split_ifs
      · exact List.mem_cons_of_mem _ hmem
      · exact hmem

private def extractByTidFallback (zs : List ℤ) : List Nat → Option (List (Nat × ℤ))
  | [] => some []
  | t :: rest =>
    match zs[t]?, extractByTidFallback zs rest with
    | some z, some rs => some ((t, z) :: rs)
    | _, _ => none

private theorem extractByTidFallback_sound {zs : List ℤ} :
    ∀ {tids : List Nat} {tbl : List (Nat × ℤ)},
      extractByTidFallback zs tids = some tbl →
      ∀ t ∈ tids, ∃ z, zs[t]? = some z ∧ (t, z) ∈ tbl
  | [], _, _, _, ht => by cases ht
  | t0 :: rest, tbl, h, t, ht => by
    unfold extractByTidFallback at h
    cases hz : zs[t0]? with
    | none => rw [hz] at h; cases h
    | some z0 =>
      cases hr : extractByTidFallback zs rest with
      | none => rw [hz, hr] at h; cases h
      | some rs =>
        rw [hz, hr] at h; injection h with htbl; subst htbl
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact ⟨z0, hz, List.mem_cons_self⟩
        · obtain ⟨z, hzt, hm⟩ := extractByTidFallback_sound hr t hmem
          exact ⟨z, hzt, List.mem_cons_of_mem _ hm⟩

private def extractByTidSorted (base : Nat) : List ℤ → List Nat → Option (List (Nat × ℤ))
  | _, [] => some []
  | [], _ :: _ => none
  | z :: zrest, t :: trest =>
    if t == base then
      (extractByTidSorted (base + 1) zrest trest).map ((t, z) :: ·)
    else if base < t then
      extractByTidSorted (base + 1) zrest (t :: trest)
    else none

private theorem extractByTidSorted_sound :
    ∀ (zs : List ℤ) (base : Nat) {tids : List Nat} {tbl : List (Nat × ℤ)},
      extractByTidSorted base zs tids = some tbl →
      ∀ t ∈ tids, base ≤ t ∧ ∃ z, zs[t - base]? = some z ∧ (t, z) ∈ tbl
  | _, _, [], _, _, _, ht => by cases ht
  | [], _, _ :: _, _, h, _, _ => by cases h
  | z0 :: zrest, base, t0 :: trest, tbl, h, t, ht => by
    unfold extractByTidSorted at h
    split_ifs at h with heq hlt
    · have ht0 : t0 = base := beq_iff_eq.mp heq
      cases hr : extractByTidSorted (base + 1) zrest trest with
      | none => rw [hr] at h; cases h
      | some rs =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp ht with rfl | hmem
        · subst ht0; exact ⟨Nat.le_refl _, z0, by simp, List.mem_cons_self⟩
        · obtain ⟨hle, z, hget, hin⟩ := extractByTidSorted_sound zrest (base + 1) hr t hmem
          have hsub : t - base = (t - (base + 1)) + 1 := by omega
          exact ⟨by omega, z, by rw [hsub, List.getElem?_cons_succ]; exact hget, List.mem_cons_of_mem _ hin⟩
    · obtain ⟨hle, z, hget, hin⟩ := extractByTidSorted_sound zrest (base + 1) h t ht
      have hsub : t - base = (t - (base + 1)) + 1 := by omega
      exact ⟨by omega, z, by rw [hsub, List.getElem?_cons_succ]; exact hget, hin⟩

private def extractByTid (zs : List ℤ) (tids : List Nat) : Option (List (Nat × ℤ)) :=
  match extractByTidSorted 0 zs tids with
  | some tbl => some tbl
  | none => extractByTidFallback zs tids

private theorem extractByTid_sound {zs : List ℤ} {tids : List Nat} {tbl : List (Nat × ℤ)}
    (h : extractByTid zs tids = some tbl) :
    ∀ t ∈ tids, ∃ z, zs[t]? = some z ∧ (t, z) ∈ tbl := by
  unfold extractByTid at h
  cases hs : extractByTidSorted 0 zs tids with
  | some tbl' =>
    rw [hs] at h; injection h with heq; subst heq
    intro t ht
    obtain ⟨_, z, hget, hin⟩ := extractByTidSorted_sound zs 0 hs t ht
    exact ⟨z, by simpa using hget, hin⟩
  | none =>
    rw [hs] at h
    exact extractByTidFallback_sound h

private def extractSimdParts? (root : Nat) : List MVTree → Option (List Nat)
  | [] => some []
  | tr :: rest =>
    match mvGet 12 tr root, extractSimdParts? root rest with
    | .simd32 v, some vs => some (v :: vs)
    | _, _ => none

private theorem extractSimdParts?_sound {root : Nat} :
    ∀ {trs : List MVTree} {vs : List Nat},
      extractSimdParts? root trs = some vs →
      ∀ (k : Nat) (tr : MVTree), trs[k]? = some tr →
        ∃ v, vs[k]? = some v ∧ mvGet 12 tr root = .simd32 v
  | [], _, _, _, _, hk => by simp at hk
  | tr0 :: rest, vs, h, k, tr, hk => by
    unfold extractSimdParts? at h
    cases hmv : mvGet 12 tr0 root with
    | simd32 v0 =>
      cases hr : extractSimdParts? root rest with
      | none => rw [hmv, hr] at h; cases h
      | some vs' =>
        rw [hmv, hr] at h; injection h with hvs; subst hvs
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk ⊢; subst hk
          exact ⟨v0, rfl, hmv⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk ⊢
          exact extractSimdParts?_sound hr k' tr hk
    | _ => rw [hmv] at h; cases h

private def extractByTidPart (root : Nat) (tids : List Nat) :
    Nat → List MVTree → Option (List (Nat × Nat × ℤ))
  | _, [] => some []
  | p, tr :: rest =>
    let cur? : Option (List (Nat × Nat × ℤ)) :=
      match mvGet 12 tr root with
      | .scalar (.exact z) => some (tids.map fun t => (t, p, z))
      | .simd32 v => some (extractTidPartSimd p v tids)
      | .vec zs => (extractByTid zs tids).map fun tbl => tbl.map fun (t, z) => (t, p, z)
      | _ => none
    match cur?, extractByTidPart root tids (p + 1) rest with
    | some c, some r => some (c ++ r)
    | _, _ => none

private theorem extractByTidPart_sound {root : Nat} {tids : List Nat} :
    ∀ {p0 : Nat} {trs : List MVTree} {tbl : List (Nat × Nat × ℤ)},
      extractByTidPart root tids p0 trs = some tbl →
      ∀ k (tr : MVTree), trs[k]? = some tr → ∀ t ∈ tids,
        (match mvGet 12 tr root with
         | .scalar (.exact z) => (t, p0 + k, z) ∈ tbl
         | .simd32 v => (t, p0 + k, (simdLane v t : ℤ)) ∈ tbl
         | .vec zs => ∃ z, zs[t]? = some z ∧ (t, p0 + k, z) ∈ tbl
         | _ => False)
  | _, [], _, _, _, _, hk, _, _ => by simp at hk
  | p0, tr0 :: rest, tbl, h, k, tr, hk, t, ht => by
    unfold extractByTidPart at h
    cases hcur : (match mvGet 12 tr0 root with
        | .scalar (.exact z) => some (tids.map fun t => (t, p0, z))
        | .simd32 v => some (extractTidPartSimd p0 v tids)
        | .vec zs => (extractByTid zs tids).map fun (sub : List (Nat × ℤ)) => sub.map fun (t, z) => (t, p0, z)
        | _ => none) with
    | none => rw [hcur] at h; cases h
    | some c =>
      cases hrest : extractByTidPart root tids (p0 + 1) rest with
      | none => rw [hcur, hrest] at h; cases h
      | some r =>
        rw [hcur, hrest] at h; injection h with htbl; subst htbl
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
          cases hmv : mvGet 12 tr0 root with
          | none | simdHi _ _ => rw [hmv] at hcur; cases hcur
          | scalar mv =>
            cases mv with
            | modP _ _ _ => rw [hmv] at hcur; cases hcur
            | exact z =>
              rw [hmv] at hcur; injection hcur with hc; subst hc
              exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
          | simd32 v =>
            rw [hmv] at hcur; injection hcur with hc; subst hc
            exact List.mem_append_left _ (extractTidPartSimd_mem p0 v ht)
          | vec zs =>
            rw [hmv] at hcur; dsimp only at hcur
            cases he : extractByTid zs tids with
            | none => rw [he] at hcur; cases hcur
            | some sub =>
              rw [he] at hcur; simp only [Option.map_some, Option.some.injEq] at hcur; subst hcur
              obtain ⟨z, hzt, hm⟩ := extractByTid_sound he t ht
              exact ⟨z, hzt, List.mem_append_left _ (List.mem_map.mpr ⟨(t, z), hm, rfl⟩)⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          have hsub := extractByTidPart_sound hrest k' tr hk t ht
          have hadd : p0 + (k' + 1) = p0 + 1 + k' := by omega
          rw [hadd]
          cases hmv : mvGet 12 tr root with
          | none | simdHi _ _ => rw [hmv] at hsub; exact hsub
          | scalar mv =>
            cases mv with
            | modP _ _ _ => rw [hmv] at hsub; exact hsub
            | exact z => rw [hmv] at hsub; exact List.mem_append_right _ hsub
          | simd32 v => rw [hmv] at hsub; exact List.mem_append_right _ hsub
          | vec zs =>
            rw [hmv] at hsub
            obtain ⟨z, hzt, hm⟩ := hsub
            exact ⟨z, hzt, List.mem_append_right _ hm⟩

private def evalPartsList (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (dynNodes : List (Nat × SymDagNode))
    (keyTr : MVTree) : Nat → Nat → List MVTree
  | _, 0 => []
  | p, rem + 1 =>
    (evalModDagNodes sc tmapVals overrides mod0? mod1? (some p) dynNodes keyTr []).1 ::
      evalPartsList sc tmapVals overrides mod0? mod1? dynNodes keyTr (p + 1) rem

private theorem evalPartsList_len_get (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (dynNodes : List (Nat × SymDagNode)) (keyTr : MVTree) :
    ∀ (p0 n k : Nat), k < n →
      (evalPartsList sc tmapVals overrides mod0? mod1? dynNodes keyTr p0 n)[k]? =
        some (evalModDagNodes sc tmapVals overrides mod0? mod1? (some (p0 + k)) dynNodes keyTr []).1
  | _, 0, _, hk => by omega
  | p0, n + 1, 0, _ => by simp [evalPartsList]
  | p0, n + 1, k + 1, hk => by
    simp only [evalPartsList, List.getElem?_cons_succ]
    have h := evalPartsList_len_get sc tmapVals overrides mod0? mod1? dynNodes keyTr (p0 + 1) n k (by omega)
    have hadd : p0 + (k + 1) = p0 + 1 + k := by omega
    rw [hadd]; exact h

private theorem evalPartsList_len (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (dynNodes : List (Nat × SymDagNode)) (keyTr : MVTree) :
    ∀ (p0 n : Nat), (evalPartsList sc tmapVals overrides mod0? mod1? dynNodes keyTr p0 n).length = n
  | _, 0 => rfl
  | p0, n + 1 => by simp [evalPartsList, evalPartsList_len sc tmapVals overrides mod0? mod1? dynNodes keyTr (p0 + 1) n]

private def evalPartsListK {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (dynNodes : List (Nat × SymDagNode))
    (keyTr : MVTree) : Nat → Nat → (List MVTree → α) → α
  | _, 0, k => k []
  | p, rem + 1, k =>
    evalModDagNodesK sc tmapVals overrides mod0? mod1? (some p) dynNodes keyTr [] fun tr _ =>
      evalPartsListK sc tmapVals overrides mod0? mod1? dynNodes keyTr (p + 1) rem fun rest =>
        k (tr :: rest)

private theorem evalPartsListK_eq {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (mod0? mod1? : IterModBind) (dynNodes : List (Nat × SymDagNode)) (keyTr : MVTree) :
    ∀ (p0 n : Nat) (k : List MVTree → α),
      evalPartsListK sc tmapVals overrides mod0? mod1? dynNodes keyTr p0 n k =
        k (evalPartsList sc tmapVals overrides mod0? mod1? dynNodes keyTr p0 n)
  | _, 0, _ => rfl
  | p0, n + 1, k => by
    unfold evalPartsListK evalPartsList
    rw [evalModDagNodesK_eq, evalPartsListK_eq]

private def mapMArrayOpt {α β : Type} (f : α → Option β) (arr : Array α) : Option (Array β) :=
  (mapMOpt f arr.toList).map List.toArray

private theorem mapMArrayOpt_get {α β : Type} {f : α → Option β} {arr : Array α} {out : Array β}
    (hm : mapMArrayOpt f arr = some out) (i : Nat) (b : β) (hb : out[i]? = some b) :
    ∃ a, arr[i]? = some a ∧ f a = some b := by
  unfold mapMArrayOpt at hm
  cases hl : mapMOpt f arr.toList with
  | none => rw [hl] at hm; cases hm
  | some bs =>
    rw [hl] at hm; simp only [Option.map_some, Option.some.injEq] at hm; subst hm
    obtain ⟨hlen, hget⟩ := mapMOpt_len_get hl
    have hi : i < bs.length := by
      cases hlt : decide (i < bs.length)
      · rw [List.getElem?_toArray, List.getElem?_eq_none (by simp at hlt; omega)] at hb; cases hb
      · exact decide_eq_true_eq.mp hlt
    rw [List.getElem?_toArray] at hb
    obtain ⟨a, ha, hfa⟩ := hget i hi b hb
    exact ⟨a, by simpa [Array.getElem?_toList] using ha, hfa⟩

private def buildModProfile (keyTr : MVTree) (partTrs : List MVTree) (sp : ModAddrSpec) : Option AddrProfile :=
  if sp.parts == 0 then none
  else
    match mvGet 12 keyTr sp.root with
    | .scalar (.exact z) => some (.constAddr z)
    | .simd32 av => some (.simdParts [av] sp.tids true)
    | .vec zs => (extractByTid zs sp.tids).map .byTid
    | _ =>
      if sp.parts ≤ partTrs.length then
        let sub := partTrs.take sp.parts
        match extractSimdParts? sp.root sub with
        | some vs => some (.simdParts vs sp.tids false)
        | none => (extractByTidPart sp.root sp.tids 0 sub).map .byTidPart
      else none

private def maxPartsNeeded (addrSpecs : Array ModAddrSpec) (forModKey : Bool) (ktr : MVTree) : Nat :=
  addrSpecs.toList.foldl (fun acc sp =>
    if sp.modKeyIdx?.isSome == forModKey then
      match mvGet 12 ktr sp.root with | .scalar (.exact _) | .simd32 _ | .vec _ => acc | _ => max acc sp.parts
    else acc) 0

private def evalKeyStatesK {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (dynNodes : List (Nat × SymDagNode)) (baseTr : MVTree) (addrSpecs : Array ModAddrSpec) :
    List (IterModBind × IterModBind) → List (MVTree × List MVTree) → (List (MVTree × List MVTree) → α) → α
  | [], acc, k => k acc.reverse
  | (m0, m1) :: rest, acc, k =>
    evalModDagNodesK sc tmapVals overrides m0 m1 none dynNodes baseTr [] fun ktr remDyn =>
    evalPartsListK sc tmapVals overrides m0 m1 remDyn ktr 0 (maxPartsNeeded addrSpecs true ktr) fun kPartTrs =>
      evalKeyStatesK sc tmapVals overrides dynNodes baseTr addrSpecs rest ((ktr, kPartTrs) :: acc) k

private theorem evalKeyStatesK_eq {α : Type} (sc : SimdConsts) (tmapVals overrides : List (Nat × ℤ))
    (dynNodes : List (Nat × SymDagNode)) (baseTr : MVTree) (addrSpecs : Array ModAddrSpec) :
    ∀ (ks : List (IterModBind × IterModBind)) (acc : List (MVTree × List MVTree))
      (k : List (MVTree × List MVTree) → α),
      evalKeyStatesK sc tmapVals overrides dynNodes baseTr addrSpecs ks acc k =
        k (acc.reverse ++ ks.map fun (m0, m1) =>
          let kp := evalModDagNodes sc tmapVals overrides m0 m1 none dynNodes baseTr []
          (kp.1, evalPartsList sc tmapVals overrides m0 m1 kp.2 kp.1 0 (maxPartsNeeded addrSpecs true kp.1)))
  | [], acc, k => by simp [evalKeyStatesK]
  | (m0, m1) :: rest, acc, k => by
    unfold evalKeyStatesK
    rw [evalModDagNodesK_eq, evalPartsListK_eq, evalKeyStatesK_eq]
    simp [List.reverse_cons, List.append_assoc]

/-- Build all per-case `GuardEntry` and `ModAddrEntry` tables from a single shared `SymDag`. -/
def buildCaseModGuardsAndAddrs (dag : SymDag) (constAtoms : List (SymTerm × ℤ))
    (overrides : List (Nat × ℤ)) (tmapVals : List (Nat × ℤ)) (ntid : Nat)
    (guardSpecs : Array GuardSpec)
    (modKeys : Array (IterModBind × IterModBind))
    (addrSpecs : Array ModAddrSpec) :
    Option (Array GuardEntry × Array ModAddrEntry) :=
  if !(dag.wf && decide (dag.size ≤ 4096) && decide (ntid < 2 ^ 32)) then none
  else
    SymDag.forceTermMapK dag.buildTermMap fun tm =>
    mkSimdConstsK ntid fun sc =>
    let ovOk := overrides.all fun (nid, z) =>
      decide (nid < dag.size) &&
      constAtoms.any fun p => p.2 == z && symTermEq p.1 (SymDag.termMapGet dag.size tm nid)
    if !ovOk then none
    else
      let indexed := SymDag.zipIdxDag dag.toList 0
      evalModDagNodesK sc tmapVals overrides none none none indexed .empty [] fun baseTr dynNodes =>
      let guards? : Option (Array GuardEntry) :=
        mapMArrayOpt (fun gs =>
          if gs.root < dag.size then
            match mvGet 12 baseTr gs.root with
            | .scalar (.exact c) =>
              let expected := if c == 1 then List.range ntid else []
              if gs.activeTids == expected then
                some { guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids }
              else none
            | .simd32 gv =>
              if activeTidsOfSimdGo gv ntid [] == gs.activeTids then
                some { guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids }
              else none
            | .vec zs =>
              if activeTidsOfVecZ zs 0 == gs.activeTids then
                some { guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids }
              else none
            | _ => none
          else none) guardSpecs
      match guards? with
      | none => none
      | some guardTbl =>
        let baseMaxP := maxPartsNeeded addrSpecs false baseTr
        evalPartsListK sc tmapVals overrides none none dynNodes baseTr 0 baseMaxP fun basePartTrs =>
        evalKeyStatesK sc tmapVals overrides dynNodes baseTr addrSpecs modKeys.toList [] fun ksList =>
        (mapMArrayOpt (fun sp =>
          if sp.root < dag.size then
            match sp.modKeyIdx? with
            | none =>
              (buildModProfile baseTr basePartTrs sp).map fun prof =>
                { addr := SymDag.termMapGet dag.size tm sp.root
                  tids := sp.tids, parts := sp.parts, mod0? := none, mod1? := none, prof }
            | some ki =>
              match modKeys[ki]?, ksList[ki]? with
              | some (m0, m1), some (ktr, kPartTrs) =>
                (buildModProfile ktr kPartTrs sp).map fun prof =>
                  { addr := SymDag.termMapGet dag.size tm sp.root
                    tids := sp.tids, parts := sp.parts, mod0? := m0, mod1? := m1, prof }
              | _, _ => none
          else none) addrSpecs).map fun addrs => (guardTbl, addrs)

private theorem zipIdxDag_mem {ns : List SymDagNode} :
    ∀ {base : Nat} {p : Nat × SymDagNode},
      p ∈ SymDag.zipIdxDag ns base →
      base ≤ p.1 ∧ p.1 < base + ns.length ∧ ns[p.1 - base]? = some p.2 := by
  induction ns with
  | nil => intro _ _ hp; cases hp
  | cons nd rest ih =>
    intro base p hp
    unfold SymDag.zipIdxDag at hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · refine ⟨Nat.le_refl _, by simp, by simp⟩
    · obtain ⟨h1, h2, h3⟩ := ih hmem
      have hsucc : Nat.add base 1 = base + 1 := rfl
      rw [hsucc] at h1 h2 h3
      refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
      have hsub : p.1 - base = (p.1 - (base + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]; exact h3

/-- Master soundness of `buildCaseModGuardsAndAddrs`: every guard active-thread set and every
modular address profile holds across all threads, parts, and matching `(iter 0, iter 1)` bindings. -/
theorem buildCaseModGuardsAndAddrs_sound
    {env : Nat → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {dag : SymDag} {constAtoms : List (SymTerm × ℤ)}
    {overrides tmapVals : List (Nat × ℤ)} {ntid : Nat}
    {guardSpecs : Array GuardSpec} {modKeys : Array (IterModBind × IterModBind)}
    {addrSpecs : Array ModAddrSpec}
    {guardTbl : Array GuardEntry} {addrTbl : Array ModAddrEntry}
    (hbuild : buildCaseModGuardsAndAddrs dag constAtoms overrides tmapVals ntid guardSpecs modKeys addrSpecs =
      some (guardTbl, addrTbl))
    (hatoms : ∀ t < ntid, ConstAtomsSound (env t) M₀ constAtoms)
    (hatomsIter : ∀ t < ntid, ∀ (p : Nat) (iters : List (Nat × Nat)),
      ConstAtomsSound (fun v => match v with | .accessPart => some (.int (p : ℤ)) | _ => iterListEnv (env t) iters v) M₀ constAtoms)
    (htid : ∀ t < ntid, env t .tid = some (.int (t : ℤ)))
    (htmaps : ∀ p ∈ tmapVals, ∀ t < ntid, env t (.tmapBytes p.1) = some (.int p.2)) :
    (∀ (gi : Nat) (ge : GuardEntry), guardTbl[gi]? = some ge →
      ∀ t < ntid, evalInt (env t) M₀ ge.guard = some 1 → t ∈ ge.activeTids) ∧
    (∀ (ai : Nat) (ae : ModAddrEntry), addrTbl[ai]? = some ae →
      ∀ (t p : Nat) (iters : List (Nat × Nat)) (z : ℤ),
        t < ntid → t ∈ ae.tids → p < ae.parts →
        (ae.mod0?.isSome = true → ∃ k0, iters.lookup 0 = some k0 ∧ ae.mod0?.Holds k0) →
        (ae.mod1?.isSome = true → ∃ k1, iters.lookup 1 = some k1 ∧ ae.mod1?.Holds k1) →
        evalInt (fun v => match v with | .accessPart => some (.int (p : ℤ)) | _ => iterListEnv (env t) iters v) M₀ ae.addr = some z →
        ae.prof.Contains t p z) := by
  unfold buildCaseModGuardsAndAddrs at hbuild
  by_cases hpre : (dag.wf && decide (dag.size ≤ 4096) && decide (ntid < 2 ^ 32)) = false
  · rw [hpre] at hbuild; cases hbuild
  have hpreT : (dag.wf && decide (dag.size ≤ 4096) && decide (ntid < 2 ^ 32)) = true := by
    cases h : (dag.wf && decide (dag.size ≤ 4096) && decide (ntid < 2 ^ 32))
    · exact absurd h hpre
    · rfl
  rw [hpreT] at hbuild; dsimp only at hbuild
  rw [SymDag.forceTermMapK_eq, mkSimdConstsK_eq] at hbuild
  obtain ⟨hwfSz, hntLt⟩ := Bool.and_eq_true_iff.mp hpreT
  obtain ⟨hwf, hszB⟩ := Bool.and_eq_true_iff.mp hwfSz
  have hsz : dag.size ≤ 4096 := decide_eq_true_eq.mp hszB
  have hnt : ntid < 2 ^ 32 := decide_eq_true_eq.mp hntLt
  set tm := dag.buildTermMap
  set sc := mkSimdConsts ntid
  by_cases hovB : (overrides.all fun (nid, z) =>
      decide (nid < dag.size) &&
      constAtoms.any fun p => p.2 == z && symTermEq p.1 (SymDag.termMapGet dag.size tm nid)) = false
  · rw [hovB] at hbuild; simp at hbuild
  have hovT : (overrides.all fun (nid, z) =>
      decide (nid < dag.size) &&
      constAtoms.any fun p => p.2 == z && symTermEq p.1 (SymDag.termMapGet dag.size tm nid)) = true := by
    cases h : overrides.all _
    · exact absurd h hovB
    · rfl
  rw [hovT] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
  rw [evalModDagNodesK_eq] at hbuild; dsimp only at hbuild
  have hovSound : ∀ (env' : Nat → Var → Option (Val 𝕜)),
      (∀ t < ntid, ConstAtomsSound (env' t) M₀ constAtoms) →
      ∀ k z, overrides.lookup k = some z → ∀ t < ntid, evalInt (env' t) M₀ (dag.termAt k) = some z := by
    intro env' hat' k z hlk t ht
    have hmem : (k, z) ∈ overrides := by
      clear * - hlk
      induction overrides with
      | nil => cases hlk
      | cons hd tl ih =>
        unfold List.lookup at hlk
        cases heq : (k == hd.1)
        · rw [heq] at hlk; exact List.mem_cons_of_mem _ (ih hlk)
        · rw [heq] at hlk; injection hlk with hz
          have hk : k = hd.1 := beq_iff_eq.mp heq
          rcases hd with ⟨k0, v0⟩; dsimp only at hk hz; subst hk; subst hz; exact List.mem_cons_self
    have hall := List.all_eq_true.mp hovT (k, z) hmem
    obtain ⟨_, hany⟩ := Bool.and_eq_true_iff.mp hall
    obtain ⟨p, hpMem, hpOk⟩ := List.any_eq_true.mp hany
    obtain ⟨hpVal, hpEq⟩ := Bool.and_eq_true_iff.mp hpOk
    have hvEq : p.2 = z := beq_iff_eq.mp hpVal
    have htEq : p.1 = dag.termAt k := by
      have h1 := (symTermEq_iff p.1 (SymDag.termMapGet dag.size tm k)).mp hpEq
      rwa [SymDag.termMapGet_eq_termAt] at h1
    rw [← htEq, ← hvEq]; exact hat' t ht p hpMem
  set indexed := SymDag.zipIdxDag dag.toList 0
  have hidxNodes : ∀ p ∈ indexed, p.1 < dag.size ∧ dag[p.1]? = some p.2 := by
    intro p hp
    obtain ⟨_, hlt, hget⟩ := zipIdxDag_mem hp
    refine ⟨by simpa using hlt, ?_⟩
    simpa [Array.getElem?_toList] using hget
  set basePair := evalModDagNodes sc tmapVals overrides none none none indexed .empty []
  have hbaseSound : ∀ (env' : Nat → Var → Option (Val 𝕜)),
      (∀ t < ntid, ConstAtomsSound (env' t) M₀ constAtoms) →
      (∀ t < ntid, env' t .tid = some (.int (t : ℤ))) →
      (∀ p ∈ tmapVals, ∀ t < ntid, env' t (.tmapBytes p.1) = some (.int p.2)) →
      MVTreeSound env' M₀ ntid dag basePair.1 ∧
      (∀ p ∈ basePair.2, p.1 < dag.size ∧ dag[p.1]? = some p.2) := by
    intro env' hat' htid' htmaps'
    exact evalModDagNodes_sound hwf hsz hnt htid' (fun _ h => by cases h) (fun h => by cases h)
      (fun h => by cases h) htmaps' (hovSound env' hat') indexed .empty [] hidxNodes
      (fun _ hp => by cases hp) (fun i _ => by rw [mvGet_empty]; trivial)
  cases hgQ : mapMArrayOpt (fun gs : GuardSpec =>
      if gs.root < dag.size then
        match mvGet 12 basePair.1 gs.root with
        | .scalar (.exact c) =>
          let expected := if c == 1 then List.range ntid else []
          if gs.activeTids == expected then
            some ({ guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids } : GuardEntry)
          else none
        | .simd32 gv =>
          if activeTidsOfSimdGo gv ntid [] == gs.activeTids then
            some ({ guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids } : GuardEntry)
          else none
        | .vec zs =>
          if activeTidsOfVecZ zs 0 == gs.activeTids then
            some ({ guard := SymDag.termMapGet dag.size tm gs.root, activeTids := gs.activeTids } : GuardEntry)
          else none
        | _ => none
      else none) guardSpecs with
  | none => rw [hgQ] at hbuild; cases hbuild
  | some gTbl =>
    rw [hgQ] at hbuild
    dsimp only at hbuild
    rw [evalPartsListK_eq, evalKeyStatesK_eq] at hbuild
    simp only [List.reverse_nil, List.nil_append] at hbuild
    obtain ⟨aTbl, haQ, hpEq⟩ := Option.map_eq_some_iff.mp hbuild
    cases hpEq
    exact by
      constructor
      · -- Guard soundness
        have hbase0 := (hbaseSound env hatoms htid htmaps).1
        intro gi ge hge t ht hgd
        obtain ⟨gs, hgs, hgeSpec⟩ := mapMArrayOpt_get hgQ gi ge hge
        split_ifs at hgeSpec with hrt
        have hnode := hbase0 gs.root hrt
        cases hmv : mvGet 12 basePair.1 gs.root with
        | none | simdHi _ _ => rw [hmv] at hgeSpec; cases hgeSpec
        | scalar mv =>
          cases mv with
          | modP _ _ _ => rw [hmv] at hgeSpec; cases hgeSpec
          | exact c =>
            rw [hmv] at hgeSpec hnode; dsimp only at hgeSpec
            obtain ⟨z, hz, hzEq⟩ := hnode t ht
            simp only [ModVal.Holds] at hzEq; subst hzEq
            have hgd' : evalInt (env t) M₀ (dag.termAt gs.root) = some 1 := by
              by_cases hact : (gs.activeTids == if z == 1 then List.range ntid else []) = true
              · rw [if_pos hact] at hgeSpec
                injection hgeSpec with hgeEq; subst hgeEq
                dsimp only at hgd; rwa [SymDag.termMapGet_eq_termAt] at hgd
              · rw [if_neg hact] at hgeSpec; cases hgeSpec
            rw [hgd'] at hz; injection hz with hc1; subst hc1
            simp only [beq_self_eq_true, ↓reduceIte] at hgeSpec
            by_cases hact : (gs.activeTids == List.range ntid) = true
            · rw [if_pos hact] at hgeSpec
              injection hgeSpec with hgeEq; subst hgeEq
              have hEq : gs.activeTids = List.range ntid := beq_iff_eq.mp hact
              dsimp only; rw [hEq]; exact List.mem_range.mpr ht
            · rw [if_neg hact] at hgeSpec; cases hgeSpec
        | simd32 gv =>
          rw [hmv] at hgeSpec hnode; dsimp only at hgeSpec
          split_ifs at hgeSpec with hactEq
          injection hgeSpec with hgeEq; subst hgeEq
          dsimp only at hgd ⊢
          rw [SymDag.termMapGet_eq_termAt] at hgd
          have hA : activeTidsOfSimdGo gv ntid [] = gs.activeTids := beq_iff_eq.mp hactEq
          have hzt := hnode.2 t ht
          rw [hgd] at hzt; injection hzt with hz1
          have hlane1 : simdLane gv t = 1 := by omega
          rw [← hA]
          exact activeTidsOfSimdGo_mem gv ntid [] t (Or.inr ⟨ht, hlane1⟩)
        | vec zs =>
          rw [hmv] at hgeSpec hnode; dsimp only at hgeSpec
          split_ifs at hgeSpec with hactEq
          injection hgeSpec with hgeEq; subst hgeEq
          dsimp only at hgd ⊢
          rw [SymDag.termMapGet_eq_termAt] at hgd
          have hA : activeTidsOfVecZ zs 0 = gs.activeTids := beq_iff_eq.mp hactEq
          have htLen : t < zs.length := by have := hnode.1; omega
          obtain ⟨z, hzG⟩ : ∃ z, zs[t]? = some z := ⟨zs[t], List.getElem?_eq_getElem htLen⟩
          have hzt := hnode.2 t ht z hzG
          rw [hgd] at hzt; injection hzt with hz1; subst hz1
          rw [← hA]
          simpa using mem_activeTidsOfVecZ (base := 0) hzG
      · -- Address profile soundness
        intro ai ae hae t p iters z ht htMem hpLt hmod0 hmod1 haddrEv
        obtain ⟨sp, hsp, haeSpec⟩ := mapMArrayOpt_get haQ ai ae hae
        split_ifs at haeSpec with hrt
        set envP : Nat → Var → Option (Val 𝕜) := fun u v =>
          match v with | .accessPart => some (.int (p : ℤ)) | _ => iterListEnv (env u) iters v
        have hatP : ∀ u < ntid, ConstAtomsSound (envP u) M₀ constAtoms :=
          fun u hu => hatomsIter u hu p iters
        have hprofSound : ∀ (m0 m1 : IterModBind) (remDyn : List (Nat × SymDagNode)) (ktr : MVTree) (maxP : Nat) (prof : AddrProfile),
            buildModProfile ktr (evalPartsList sc tmapVals overrides m0 m1 remDyn ktr 0 maxP) sp = some prof →
            t ∈ sp.tids → p < sp.parts →
            (∀ p' ∈ remDyn, p'.1 < dag.size ∧ dag[p'.1]? = some p'.2) →
            (m0.isSome = true → ∃ k0, iters.lookup 0 = some k0 ∧ m0.Holds k0) →
            (m1.isSome = true → ∃ k1, iters.lookup 1 = some k1 ∧ m1.Holds k1) →
            MVTreeSound envP M₀ ntid dag ktr →
            evalInt (envP t) M₀ (dag.termAt sp.root) = some z →
            prof.Contains t p z := by
          intro m0 m1 remDyn ktr maxP prof hbp htMem' hpLt' hrem hm0 hm1 hktr hev
          have hpartsBranch :
              (if sp.parts ≤ (evalPartsList sc tmapVals overrides m0 m1 remDyn ktr 0 maxP).length then
                let sub := (evalPartsList sc tmapVals overrides m0 m1 remDyn ktr 0 maxP).take sp.parts
                match extractSimdParts? sp.root sub with
                | some vs => some (AddrProfile.simdParts vs sp.tids false)
                | none => (extractByTidPart sp.root sp.tids 0 sub).map .byTidPart
              else none) = some prof →
              prof.Contains t p z := by
            intro hbr
            by_cases hleP : sp.parts ≤ (evalPartsList sc tmapVals overrides m0 m1 remDyn ktr 0 maxP).length
            · rw [if_pos hleP] at hbr; dsimp only at hbr
              have hlenM := evalPartsList_len sc tmapVals overrides m0 m1 remDyn ktr 0 maxP
              have hpLtM : p < maxP := by omega
              have htrP : ((evalPartsList sc tmapVals overrides m0 m1 remDyn ktr 0 maxP).take sp.parts)[p]? =
                  some (evalModDagNodes sc tmapVals overrides m0 m1 (some p) remDyn ktr []).1 := by
                rw [List.getElem?_take_of_lt hpLt']
                simpa using evalPartsList_len_get sc tmapVals overrides m0 m1 remDyn ktr 0 maxP p hpLtM
              have hpartTr := (evalModDagNodes_sound (env := envP) (M₀ := M₀) (tmapVals := tmapVals) (part? := some p) hwf hsz hnt
                (fun u hu => by simp [envP, iterListEnv, htid u hu])
                (fun pv hpv u _ => by injection hpv with hpvEq; subst hpvEq; rfl)
                (fun his => by
                  obtain ⟨k0, hk0, hH0⟩ := hm0 his
                  exact ⟨k0, fun u _ => by simp [envP, iterListEnv, hk0], hH0⟩)
                (fun his => by
                  obtain ⟨k1, hk1, hH1⟩ := hm1 his
                  exact ⟨k1, fun u _ => by simp [envP, iterListEnv, hk1], hH1⟩)
                (fun pm hpm u hu => by simp [envP, iterListEnv, htmaps pm hpm u hu])
                (hovSound envP hatP) remDyn ktr [] hrem (fun _ h => by cases h) hktr).1
              have hnode := hpartTr sp.root hrt
              cases hspS : extractSimdParts? sp.root ((evalPartsList sc tmapVals overrides m0 m1 remDyn ktr 0 maxP).take sp.parts) with
              | some vs =>
                rw [hspS] at hbr; injection hbr with hpEq; subst hpEq
                obtain ⟨v, hvG, hmvV⟩ := extractSimdParts?_sound hspS p _ htrP
                rw [hmvV] at hnode
                have hzt := hnode.2 t ht
                rw [hev] at hzt; injection hzt with hzEq
                exact ⟨v, by simpa using hvG, htMem', hzEq⟩
              | none =>
                rw [hspS] at hbr
                cases he : extractByTidPart sp.root sp.tids 0 ((evalPartsList sc tmapVals overrides m0 m1 remDyn ktr 0 maxP).take sp.parts) with
                | none => rw [he] at hbr; cases hbr
                | some tbl =>
                  rw [he] at hbr; simp only [Option.map_some, Option.some.injEq] at hbr; subst hbr
                  have hps := extractByTidPart_sound he p _ htrP t htMem'
                  simp only [Nat.zero_add] at hps hnode
                  cases hmvP : mvGet 12 (evalModDagNodes sc tmapVals overrides m0 m1 (some p) remDyn ktr []).1 sp.root with
                  | none | simdHi _ _ => rw [hmvP] at hps; exact False.elim hps
                  | scalar mvp =>
                    cases mvp with
                    | modP _ _ _ => rw [hmvP] at hps; exact False.elim hps
                    | exact c =>
                      rw [hmvP] at hps hnode
                      obtain ⟨z', hz', hzEq⟩ := hnode t ht
                      simp only [ModVal.Holds] at hzEq; subst hzEq
                      rw [hev] at hz'; injection hz' with hzC; subst hzC
                      exact hps
                  | simd32 v =>
                    rw [hmvP] at hps hnode
                    have hz' := hnode.2 t ht
                    rw [hev] at hz'; injection hz' with hzEq; subst hzEq
                    exact hps
                  | vec zs =>
                    rw [hmvP] at hps hnode
                    obtain ⟨z', hzG, hmem⟩ := hps
                    have hz' := hnode.2 t ht z' hzG
                    rw [hev] at hz'; injection hz' with hzEq; subst hzEq
                    exact hmem
            · rw [if_neg hleP] at hbr; cases hbr
          unfold buildModProfile at hbp
          by_cases hp0 : (sp.parts == 0) = true
          · rw [if_pos hp0] at hbp; cases hbp
          rw [if_neg hp0] at hbp
          cases hmv : mvGet 12 ktr sp.root with
          | scalar mv =>
            cases mv with
            | exact c =>
              rw [hmv] at hbp; dsimp only at hbp; injection hbp with hpEq; subst hpEq
              have hk := hktr sp.root hrt
              rw [hmv] at hk
              obtain ⟨z', hz', hzEq⟩ := hk t ht
              simp only [ModVal.Holds] at hzEq; subst hzEq
              rw [hev] at hz'; injection hz'
            | modP _ _ _ =>
              rw [hmv] at hbp; exact hpartsBranch hbp
          | simd32 av =>
            rw [hmv] at hbp; dsimp only at hbp; injection hbp with hpEq; subst hpEq
            have hk := hktr sp.root hrt
            rw [hmv] at hk
            have hz' := hk.2 t ht
            rw [hev] at hz'; injection hz' with hzEq
            exact ⟨av, rfl, htMem', hzEq⟩
          | vec zs =>
            rw [hmv] at hbp; dsimp only at hbp
            cases he : extractByTid zs sp.tids with
            | none => rw [he] at hbp; cases hbp
            | some tbl =>
              rw [he] at hbp; simp only [Option.map_some, Option.some.injEq] at hbp; subst hbp
              have hk := hktr sp.root hrt
              rw [hmv] at hk
              obtain ⟨z', hzG, hmem⟩ := extractByTid_sound he t htMem'
              have hz' := hk.2 t ht z' hzG
              rw [hev] at hz'; injection hz' with hzEq; subst hzEq
              exact hmem
          | simdHi _ _ =>
            rw [hmv] at hbp; exact hpartsBranch hbp
          | none =>
            rw [hmv] at hbp; exact hpartsBranch hbp
        have hbaseP := hbaseSound envP hatP
          (fun u hu => by simp [envP, iterListEnv, htid u hu])
          (fun pm hpm u hu => by simp [envP, iterListEnv, htmaps pm hpm u hu])
        cases hmk : sp.modKeyIdx? with
        | none =>
          rw [hmk] at haeSpec; dsimp only at haeSpec
          set baseMaxP := maxPartsNeeded addrSpecs false basePair.1
          cases hbp : buildModProfile basePair.1 (evalPartsList sc tmapVals overrides none none basePair.2 basePair.1 0 baseMaxP) sp with
          | none => rw [hbp] at haeSpec; cases haeSpec
          | some prof =>
            rw [hbp] at haeSpec; simp only [Option.map_some, Option.some.injEq] at haeSpec; subst haeSpec
            dsimp only at htMem hpLt haddrEv ⊢
            rw [SymDag.termMapGet_eq_termAt] at haddrEv
            exact hprofSound none none basePair.2 basePair.1 baseMaxP prof hbp htMem hpLt hbaseP.2
              (fun h => by simp at h) (fun h => by simp at h) hbaseP.1 haddrEv
        | some ki =>
          rw [hmk] at haeSpec; dsimp only at haeSpec
          cases hkm : modKeys[ki]? with
          | none => rw [hkm] at haeSpec; cases haeSpec
          | some km =>
            rcases km with ⟨m0, m1⟩
            rw [hkm] at haeSpec
            set kp := evalModDagNodes sc tmapVals overrides m0 m1 none basePair.2 basePair.1 []
            set kMaxP := maxPartsNeeded addrSpecs true kp.1
            have hks : (modKeys.toList.map fun (m0, m1) =>
                let kp' := evalModDagNodes sc tmapVals overrides m0 m1 none basePair.2 basePair.1 []
                (kp'.1, evalPartsList sc tmapVals overrides m0 m1 kp'.2 kp'.1 0 (maxPartsNeeded addrSpecs true kp'.1)))[ki]? =
                some (kp.1, evalPartsList sc tmapVals overrides m0 m1 kp.2 kp.1 0 kMaxP) := by
              rw [List.getElem?_map, Array.getElem?_toList, hkm]; rfl
            rw [hks] at haeSpec; dsimp only at haeSpec
            cases hbp : buildModProfile kp.1 (evalPartsList sc tmapVals overrides m0 m1 kp.2 kp.1 0 kMaxP) sp with
            | none => rw [hbp] at haeSpec; cases haeSpec
            | some prof =>
              rw [hbp] at haeSpec; simp only [Option.map_some, Option.some.injEq] at haeSpec; subst haeSpec
              dsimp only at htMem hpLt hmod0 hmod1 haddrEv ⊢
              rw [SymDag.termMapGet_eq_termAt] at haddrEv
              have hkeyS := evalModDagNodes_sound (env := envP) (M₀ := M₀) (tmapVals := tmapVals) (part? := none) hwf hsz hnt
                (fun u hu => by simp [envP, iterListEnv, htid u hu])
                (fun _ h => by cases h)
                (fun his => by
                  obtain ⟨k0, hk0, hH0⟩ := hmod0 his
                  exact ⟨k0, fun u _ => by simp [envP, iterListEnv, hk0], hH0⟩)
                (fun his => by
                  obtain ⟨k1, hk1, hH1⟩ := hmod1 his
                  exact ⟨k1, fun u _ => by simp [envP, iterListEnv, hk1], hH1⟩)
                (fun pm hpm u hu => by simp [envP, iterListEnv, htmaps pm hpm u hu])
                (hovSound envP hatP) basePair.2 basePair.1 [] hbaseP.2
                (fun _ h => by cases h) hbaseP.1
              exact hprofSound m0 m1 kp.2 kp.1 kMaxP prof hbp htMem hpLt hkeyS.2 hmod0 hmod1 hkeyS.1 haddrEv

end ModDagEval

/-! ## 3. 2D Sync Anchors, `groupCtaPos2D`, and Warpgroup-Wide WGMMA Extraction -/

section SyncAnchors2D
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- 2D loop metadata for one synchronization group: at most one outer `.loop 0` and one constant-trip
inner `.loop 1` inside the outer loop body (covering SM90 persistent GEMM producer/consumer warpgroups). -/
structure GroupLoopMeta2D where
  hasOuter     : Bool := false
  outerPlace   : Nat := 0
  outerTripsQ  : ℤ := 0
  outerTripsC  : ℤ := 0
  outerUnrollP : Nat := 1
  hasInner     : Bool := false
  innerItemIdx : Nat := 0
  innerPlace   : Nat := 0
  innerK       : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A 2D synchronization anchor inside a group (`sec ∈ {0, 1, 2}`, optionally inside `.loop 1`
with `iter 0 = outerUnrollP * j + outerPhase` and `iter 1 = innerP * x + innerPhase`).
Supports `mbarArrive`/`mbarWaitParity`/`barSyncAt`/`tmaLoadAt`/`wgIssue`/`wgWait`. -/
structure Anchor2D where
  grpIdx     : Nat
  sec        : Nat
  itemIdx    : Nat
  innerIdx?  : Option Nat := none
  actSub     : Nat := 0
  outerPhase : Nat := 0
  innerP     : Nat := 1
  innerPhase : Nat := 0
  innerXMax  : Nat := 0
  isWait     : Bool
  isCopy     : Bool := false
  wgId?      : Option Nat := none
  objId      : Nat := 0
  numAff     : Aff3
  path       : List Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Check whether a `SymVal` does not depend on `Aff3.aX`. -/
def isXFreeSymVal : SymVal → Bool
  | .aff e | .u32 e | .par e | .mod4 e => e.aX == 0
  | .parOff o e => o.aX == 0 && e.aX == 0
  | .slot _ _ => true
  | .anyInt => true

private theorem atomsSound_change_x {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x₀ x : ℤ} {q j t : Nat} {atoms : List (SymTerm × SymVal)}
    (hxf : atoms.all (fun p => isXFreeSymVal p.2) = true)
    (hs : AtomsSound env M₀ x₀ q j t atoms) :
    AtomsSound env M₀ x q j t atoms := by
  intro p hp
  obtain ⟨z, hz, hm⟩ := hs p hp
  have hpX : isXFreeSymVal p.2 = true := List.all_eq_true.mp hxf p hp
  refine ⟨z, hz, ?_⟩
  cases hv : p.2 with
  | anyInt => trivial
  | slot _ _ => rw [hv] at hm; exact hm
  | aff e =>
    rw [hv] at hpX hm; have h0 : e.aX = 0 := beq_iff_eq.mp hpX
    simpa [SymVal.Matches, Aff3.eval, h0] using hm
  | u32 e =>
    rw [hv] at hpX hm; have h0 : e.aX = 0 := beq_iff_eq.mp hpX
    simpa [SymVal.Matches, Aff3.eval, h0] using hm
  | par e =>
    rw [hv] at hpX hm; have h0 : e.aX = 0 := beq_iff_eq.mp hpX
    simpa [SymVal.Matches, Aff3.eval, h0] using hm
  | parOff o e =>
    rw [hv] at hpX hm
    simp only [isXFreeSymVal, Bool.and_eq_true, beq_iff_eq] at hpX
    simpa [SymVal.Matches, Aff3.eval, hpX.1, hpX.2] using hm
  | mod4 e =>
    rw [hv] at hpX hm; have h0 : e.aX = 0 := beq_iff_eq.mp hpX
    simpa [SymVal.Matches, Aff3.eval, h0] using hm

private theorem asConst?_matches_2d {v : SymVal} {c : ℤ} {x : ℤ} {q j t : Nat} {z : ℤ}
    (hc : v.asConst? = some c) (hm : v.Matches x q j t z) : z = c := by
  cases v with
  | aff e =>
    unfold SymVal.asConst? at hc; dsimp only at hc
    by_cases h0 : (e.aX == 0 && e.aQ == 0 && e.aJ == 0) = true
    · rw [if_pos h0] at hc; injection hc with hEq; subst hEq
      simp only [Bool.and_eq_true, beq_iff_eq] at h0
      simp only [SymVal.Matches, Aff3.eval, h0.1.1, h0.1.2, h0.2, zero_mul, zero_add] at hm
      exact hm
    · rw [if_neg h0] at hc; cases hc
  | _ => simp [SymVal.asConst?] at hc

private theorem atomsSound_lift_ctaUniform_2d {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {x : ℤ} {q : Nat} {atoms : List (SymTerm × SymVal)}
    (huni : atoms.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (h0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ x q 0 0 atoms)
    (t j : Nat) (iters : List (Nat × Nat)) :
    AtomsSound (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ x q j t atoms := by
  intro p hp
  have hpu := List.all_eq_true.mp huni p hp
  simp only [Bool.and_eq_true] at hpu
  obtain ⟨z, hz0, hm0⟩ := h0 p hp
  have henvEq : ∀ v, isCtaUniformAtom (.var v) = true →
      iterListEnv (cutThreadEnv cuts L cid t) iters v = cutThreadEnv cuts L cid 0 v := by
    intro v hv
    cases v with
    | tid | iter _ | srcIter _ | bound _ => simp [isCtaUniformAtom] at hv
    | sreg s =>
      simp only [isCtaUniformAtom] at hv
      cases s <;> (try (simp [isCtaUniformSReg] at hv; done)) <;> rfl
    | _ => rfl
  have hevVal : ∀ (e : SymTerm), isCtaUniformAtom e = true →
      e.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ = e.evalVal (cutThreadEnv cuts L cid 0) M₀ := by
    intro e; induction e with
    | const _ | unknown => intro _; rfl
    | var v => intro hv; simp only [SymTerm.evalVal, henvEq v hv]
    | app1 f a ih => intro ha; simp only [isCtaUniformAtom] at ha; simp only [SymTerm.evalVal, ih ha]
    | app2 f a b iha ihb =>
      intro h; simp only [isCtaUniformAtom, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1.2, ihb h.2]
      cases a.evalVal (cutThreadEnv cuts L cid 0) M₀ with
      | none => rfl
      | some u =>
        cases b.evalVal (cutThreadEnv cuts L cid 0) M₀ with
        | none => rfl
        | some v => cases f <;> (try (simp [isCtaUniformFn2] at h; done)) <;> cases u <;> cases v <;> rfl
    | app3 f c a b ihc iha ihb =>
      intro h; simp only [isCtaUniformAtom, Bool.and_eq_true] at h
      cases f <;> (try (simp [isCtaUniformFn3] at h; done)) <;> simp [SymTerm.evalVal, ihc h.1.1.2, iha h.1.2, ihb h.2]
  have hev : evalInt (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ p.1 = some z := by
    unfold evalInt at hz0 ⊢; rw [hevVal p.1 hpu.1]; exact hz0
  refine ⟨z, hev, ?_⟩
  cases hv : p.2 with
  | anyInt => trivial
  | slot _ _ => rw [hv] at hpu; simp [isCtaUniformSymVal] at hpu
  | aff e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0
  | u32 e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0
  | par e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0
  | parOff o e =>
    rw [hv] at hpu hm0
    simp only [isCtaUniformSymVal, Bool.and_eq_true, beq_iff_eq] at hpu
    simpa [SymVal.Matches, Aff3.eval, hpu.2.1, hpu.2.2] using hm0
  | mod4 e =>
    rw [hv] at hpu hm0; have haJ : e.aJ = 0 := beq_iff_eq.mp hpu.2
    simpa [SymVal.Matches, Aff3.eval, haJ] using hm0

/-- Split a group's items into `(pre, outerLoop?, post)`, allowing nested inner `.loop 1` inside `body`. -/
def splitGroupItems2D : List SyncItemSummary →
    Option (List SyncItemSummary × Option (Nat × SymTerm × SymTerm × List SyncItemSummary) × List SyncItemSummary)
  | [] => some ([], none, [])
  | .loop 0 _ placeL gd tr _ body :: rest =>
    if rest.all (fun | .op .. => true | _ => false) then
      some ([], some (placeL, gd, tr, body), rest)
    else none
  | .loop _ .. :: _ => none
  | it@(.op ..) :: rest =>
    match splitGroupItems2D rest with
    | none => none
    | some (pre, lp?, post) => some (it :: pre, lp?, post)

/-- Check `GroupLoopMeta2D` against `g.items` under `atomsTop`. -/
def checkGroupLoopMeta2D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat)
    (g : SyncGroupSummary) (gm : GroupLoopMeta2D) : Bool :=
  match splitGroupItems2D g.items with
  | none => false
  | some (_, none, _) => !gm.hasOuter && !gm.hasInner
  | some (_, some (placeL, gd, tr, body), _) =>
    match evalSymVal D tmapVals none atomsTop fuel gd with
    | some vg =>
      match vg.asConst? with
      | some 0 => !gm.hasOuter && !gm.hasInner
      | some 1 =>
        gm.hasOuter && gm.outerPlace == placeL && gm.outerUnrollP ≥ 1 &&
        (match evalSymVal D tmapVals none atomsTop fuel tr with
         | some (.aff eTr) =>
           eTr.aX == 0 && eTr.aJ == 0 && eTr.aQ == gm.outerTripsQ && eTr.aC == gm.outerTripsC
         | _ => false) &&
        (if !gm.hasInner then true
         else
           match body[gm.innerItemIdx]? with
           | some (.loop 1 _ placeIn gdIn trIn _ _) =>
             gm.innerPlace == placeIn && gm.innerK > 0 &&
             (match evalSymVal D tmapVals none atomsTop fuel gdIn with
              | some vgi => vgi.asConst? == some 1
              | none => false) &&
             (match evalSymVal D tmapVals none atomsTop fuel trIn with
              | some vti => vti.asConst? == some (gm.innerK : ℤ)
              | none => false)
           | _ => false)
      | _ => false
    | none => false

/-- Check one `SyncItemSummary.op` against `a : Anchor2D` (including `wgIssue`/`wgWait` and `warpSyncNum`). -/
def checkSingleSyncOp2D (D : AffDom) (tmapVals : List (Nat × ℤ)) (iterBind? : Option Aff3)
    (atoms : List (SymTerm × SymVal)) (fuel : Nat) (pathPfx : List Nat)
    (it : SyncItemSummary) (a : Anchor2D) (warpMode : Option (Option Nat) := none) : Bool :=
  match it with
  | .op _ place guard op numTerm =>
    a.path == pathPfx ++ [place] &&
    (if a.innerIdx?.isNone then a.numAff.aX == 0 else true) &&
    (match evalSymVal D tmapVals iterBind? atoms fuel guard with
     | some vg => vg.asConst? == some 1
     | none => false) &&
    (match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
     | some (.aff eN) =>
       eN == a.numAff &&
       if !a.isCopy then
         match a.wgId? with
         | some w =>
           a.actSub == 0 && eN.inBounds D 0 2147483647 &&
           match op with
           | .wgIssue w' => !a.isWait && w == w'
           | .wgWait w' _ => a.isWait && w == w'
           | _ => false
         | none =>
           match op with
           | .barArrive id _ => !a.isWait && a.actSub == 0 && a.objId == barObjId id
           | .mbarArrive b _ _ rel => rel && !a.isWait && a.actSub == 0 && a.objId == mbarObjId b
           | .mbarWaitParity b _ => a.isWait && a.actSub == 0 && a.objId == mbarObjId b
           | .barSyncAt id _ | .barSyncNum id _ =>
             a.objId == barObjId id && ((!a.isWait && a.actSub == 0) || (a.isWait && a.actSub == 1))
           | .warpSyncNum objIdx _ =>
             match warpMode with
             | some (some w) =>
               a.objId == warpObjId w objIdx && ((!a.isWait && a.actSub == 0) || (a.isWait && a.actSub == 1))
             | _ => false
           | .mbarArriveDyn mTerm _ _ rel =>
             rel && !a.isWait && a.actSub == 0 &&
             match evalSymVal D tmapVals iterBind? atoms fuel mTerm with
             | some vm => match vm.asConst? with
               | some b => decide (0 ≤ b) && a.objId == mbarObjId b.toNat
               | none => false
             | none => false
           | .mbarWaitParityDyn mTerm _ =>
             a.isWait && a.actSub == 0 &&
             match evalSymVal D tmapVals iterBind? atoms fuel mTerm with
             | some vm => match vm.asConst? with
               | some b => decide (0 ≤ b) && a.objId == mbarObjId b.toNat
               | none => false
             | none => false
           | _ => false
       else
         !a.isWait && a.actSub == 1 && a.wgId?.isNone &&
         match op with
         | .tmaLoad b _ | .tmaLoadAt b _ _ => a.objId == mbarObjId b
         | .tmaLoadDyn mTerm _ _ =>
           match evalSymVal D tmapVals iterBind? atoms fuel mTerm with
           | some vm => match vm.asConst? with
             | some b => decide (0 ≤ b) && a.objId == mbarObjId b.toNat
             | none => false
           | none => false
         | _ => false
     | _ => false)
  | .loop .. => false

/-- Helper: check one outer-loop anchor at a specific domain `Dlp` and outer-iter binding `ib`. -/
def checkAnchorLoopAt (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gm : GroupLoopMeta2D) (placeL : Nat) (body : List SyncItemSummary)
    (Dlp : AffDom) (ib : Option Aff3) (a : Anchor2D)
    (warpMode : Option (Option Nat) := none) : Bool :=
  match extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
  | none => false
  | some atomsLp =>
    match a.innerIdx? with
    | none =>
      a.numAff.aX == 0 &&
      match body[a.itemIdx]? with
      | some it => checkSingleSyncOp2D Dlp tmapVals ib atomsLp fuel [placeL] it a warpMode
      | none => false
    | some inIdx =>
      gm.hasInner && a.itemIdx == gm.innerItemIdx && a.innerP ≥ 1 &&
      decide (a.innerP * a.innerXMax + a.innerPhase < gm.innerK) &&
      atomsLp.all (fun p => isXFreeSymVal p.2) &&
      match body[gm.innerItemIdx]? with
      | some (.loop 1 _ placeIn _ _ _ innerBody) =>
        match innerBody[inIdx]? with
        | some itIn =>
          let Din : AffDom := { Dlp with xMax := (a.innerXMax : ℤ), sumMax := Dlp.sumMax + (a.innerXMax : ℤ) }
          let atomsIn := (.var (.iter 1), .aff ⟨if a.innerXMax == 0 then 0 else (a.innerP : ℤ), 0, 0, (a.innerPhase : ℤ)⟩) :: atomsLp
          checkSingleSyncOp2D Din tmapVals ib atomsIn fuel [placeL, placeIn] itIn a warpMode
        | none => false
      | _ => false

/-- Check `a : Anchor2D` against `S.groups[a.grpIdx]` and `gMetas[a.grpIdx]`. -/
def checkAnchor2D (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gMetas : List GroupLoopMeta2D) (a : Anchor2D) : Bool :=
  match S.groups[a.grpIdx]?, gMetas[a.grpIdx]? with
  | some g, some gm =>
    let warpMode := groupWarpMode S.explicitWarpSync g.threads
    match splitGroupItems2D g.items with
    | none => false
    | some (pre, lp?, post) =>
      match a.sec with
      | 0 =>
        a.innerIdx?.isNone && a.numAff.aJ == 0 && a.numAff.aX == 0 &&
        match pre[a.itemIdx]? with
        | some it => checkSingleSyncOp2D D tmapVals none atomsTop fuel [] it a warpMode
        | none => false
      | 1 =>
        match lp? with
        | some (placeL, _, _, body) =>
          gm.hasOuter && gm.outerUnrollP ≥ 1 &&
          let tQ : Nat := (gm.outerTripsQ.toNat + gm.outerUnrollP - 1) / gm.outerUnrollP
          let tC : ℤ := max 1 ((gm.outerTripsC + (gm.outerUnrollP : ℤ) - 1) / (gm.outerUnrollP : ℤ))
          let Dlp := D.withLoop tQ tC
          let ib := some (⟨0, 0, (gm.outerUnrollP : ℤ), (a.outerPhase : ℤ)⟩ : Aff3)
          checkAnchorLoopAt tmapVals atomsTop sharedLoop fuel gm placeL body Dlp ib a warpMode ||
          (let a0 : Anchor2D := { a with numAff := ⟨a.numAff.aX, a.numAff.aQ, 0, a.numAff.aC⟩ }
           let a1 : Anchor2D := { a with numAff := ⟨a.numAff.aX, a.numAff.aQ, a.numAff.aJ, a.numAff.aC + a.numAff.aJ⟩ }
           let D0 := D.withLoop 0 1
           let ib0 := some (⟨0, 0, 0, (a.outerPhase : ℤ)⟩ : Aff3)
           let ib1 := some (⟨0, 0, (gm.outerUnrollP : ℤ), ((gm.outerUnrollP + a.outerPhase : Nat) : ℤ)⟩ : Aff3)
           checkAnchorLoopAt tmapVals atomsTop sharedLoop fuel gm placeL body D0 ib0 a0 warpMode &&
           (decide (gm.outerTripsQ = 0 ∧ (gm.outerUnrollP : ℤ) + (a.outerPhase : ℤ) ≥ gm.outerTripsC) ||
            checkAnchorLoopAt tmapVals atomsTop sharedLoop fuel gm placeL body Dlp ib1 a1 warpMode))
        | none => false
      | 2 =>
        a.innerIdx?.isNone && a.numAff.aJ == 0 && a.numAff.aX == 0 &&
        match post[a.itemIdx]? with
        | some it => checkSingleSyncOp2D D tmapVals none atomsTop fuel [] it a warpMode
        | none => false
      | _ => false
  | _, _ => false

/-! ### Helper lemmas for `evalItemsTaggedOpt` and 2D `groupCtaPos2D` -/

private def flatItemOffsetOpt (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary) (idx : Nat) : Nat :=
  (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters (items.take idx)).1.length

private theorem evalItemsTaggedOpt_append_2d (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (xs ys : List SyncItemSummary) :
    DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters (xs ++ ys) =
      let r1 := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters xs
      let r2 := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters ys
      (r1.1 ++ r2.1, r1.2 ++ r2.2) := by
  induction xs with
  | nil => simp [DlfSummary.evalItemsTaggedOpt]
  | cons x rest ih =>
    cases x <;> simp only [List.cons_append, DlfSummary.evalItemsTaggedOpt, ih, List.append_assoc]

private theorem list_split_at_2d {α : Type} :
    ∀ (xs : List α) (i : Nat) (x : α), xs[i]? = some x →
      xs = xs.take i ++ [x] ++ xs.drop (i + 1)
  | [], _, _, h => by simp at h
  | y :: rest, 0, x, h => by simp at h; subst h; simp
  | y :: rest, i + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := list_split_at_2d rest i x h
    simpa [List.take_succ_cons, List.drop_succ_cons] using congrArg (y :: ·) ih

private theorem list_take_split_at_2d {α : Type} :
    ∀ (xs : List α) (i j : Nat) (x : α), i < j → xs[i]? = some x →
      xs.take j = xs.take i ++ [x] ++ (xs.drop (i + 1)).take (j - (i + 1))
  | [], _, _, _, _, h => by simp at h
  | y :: rest, 0, j, x, hij, h => by
    cases j with
    | zero => omega
    | succ j' => simp at h; subst h; simp
  | y :: rest, i + 1, j, x, hij, h => by
    cases j with
    | zero => omega
    | succ j' =>
      simp only [List.getElem?_cons_succ] at h
      have ih := list_take_split_at_2d rest i j' x (by omega) h
      have hsub : j' + 1 - (i + 1 + 1) = j' - (i + 1) := by omega
      simp only [List.take_succ_cons, List.drop_succ_cons, hsub, ih, List.cons_append, List.append_assoc]

private theorem flatItemOffset_mono_2d (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    {i j : Nat} {it : SyncItemSummary} (hij : i < j) (hget : items[i]? = some it) :
    flatItemOffsetOpt warpTid? t env M₀ pathPfx iters items i +
      (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [it]).1.length ≤
    flatItemOffsetOpt warpTid? t env M₀ pathPfx iters items j := by
  have hsplit := list_take_split_at_2d items i j it hij hget
  unfold flatItemOffsetOpt
  rw [hsplit, evalItemsTaggedOpt_append_2d, evalItemsTaggedOpt_append_2d]
  simp only [List.length_append]; omega

private theorem getElem?_append_mid_2d {α : Type} (A B C : List α) (sub : Nat) {e : α}
    (h : B[sub]? = some e) : ((A ++ B) ++ C)[A.length + sub]? = some e := by
  have hlt : sub < B.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right _ _)]
  simpa [Nat.add_sub_cancel_left] using h

private theorem getElem?_of_item_in_list_2d (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    {idx sub : Nat} {it : SyncItemSummary} {e : SyncActTag × SyncAct × ℤ × Bool}
    (hget : items[idx]? = some it)
    (hsub : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [it]).1[sub]? = some e) :
    (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters items).1[
      flatItemOffsetOpt warpTid? t env M₀ pathPfx iters items idx + sub]? = some e := by
  have hsplit := list_split_at_2d items idx it hget
  unfold flatItemOffsetOpt
  have hitems := congrArg (fun xs => (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters xs).1) hsplit
  rw [evalItemsTaggedOpt_append_2d, evalItemsTaggedOpt_append_2d] at hitems
  rw [hitems]
  exact getElem?_append_mid_2d _ _ _ sub hsub

private theorem copy_mem_of_item_in_list_2d (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    {idx : Nat} {it : SyncItemSummary} {cp : List (SyncActTag × SyncAct × ℤ)}
    (hget : items[idx]? = some it)
    (hcp : cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [it]).2) :
    cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters items).2 := by
  have hsplit := list_split_at_2d items idx it hget
  rw [hsplit, evalItemsTaggedOpt_append_2d, evalItemsTaggedOpt_append_2d]
  exact List.mem_append_left _ (List.mem_append_right _ hcp)

private theorem foldl_tagged_range_split_2d (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pathPfx : List Nat) (depth : Nat) (outerIters : List (Nat × Nat))
    (body : List SyncItemSummary) (n k : Nat) (hk : k < n) :
    let step := fun (aAcc, cAcc) (i : Nat) =>
      let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, i) :: outerIters) body
      (aAcc ++ bA, cAcc ++ bC)
    let full := (List.range n).foldl (init := ([], [])) step
    let pref := (List.range k).foldl (init := ([], [])) step
    let cur := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, k) :: outerIters) body
    let suff := ((List.range (n - (k + 1))).map (fun d => k + 1 + d)).foldl (init := ([], [])) step
    full.1 = pref.1 ++ cur.1 ++ suff.1 ∧ full.2 = pref.2 ++ cur.2 ++ suff.2 := by
  have hfold_init : ∀ (ks : List Nat) (a0 : List (SyncActTag × SyncAct × ℤ × Bool))
      (c0 : List (List (SyncActTag × SyncAct × ℤ))),
      let step := fun (aAcc, cAcc) (i : Nat) =>
        let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, i) :: outerIters) body
        (aAcc ++ bA, cAcc ++ bC)
      ks.foldl (init := (a0, c0)) step =
        let r := ks.foldl (init := ([], [])) step
        (a0 ++ r.1, c0 ++ r.2) := by
    intro ks; induction ks with
    | nil => intro _ _; simp
    | cons x xs ih =>
      intro a0 c0
      simp only [List.foldl_cons, List.nil_append]
      rw [ih (a0 ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, x) :: outerIters) body).1)
             (c0 ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, x) :: outerIters) body).2),
          ih (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, x) :: outerIters) body).1
             (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx ((depth, x) :: outerIters) body).2]
      simp [List.append_assoc]
  have hrange : List.range n = List.range k ++ [k] ++ (List.range (n - (k + 1))).map (fun d => k + 1 + d) := by
    have h1 : n = (k + 1) + (n - (k + 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ]
  dsimp only
  rw [hrange, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hfold_init]
  exact ⟨rfl, rfl⟩

/-- Canonical 2D CTA event position inside a group's `(pre, outerLoop(innerLoop), post)` structure:
strictly monotone with respect to `(sec, k0, itemIdx, inner?, actSub)`. -/
def groupCtaPos2D (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pre : List SyncItemSummary) (lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary))
    (post : List SyncItemSummary)
    (sec k0 itemIdx : Nat) (inner? : Option (Nat × Nat)) (actSub : Nat) : Nat :=
  let preLen := (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1.length
  match sec with
  | 0 => flatItemOffsetOpt warpTid? t env M₀ [] [] pre itemIdx + actSub
  | 1 =>
    match lp? with
    | none => preLen
    | some (placeL, _, _, body) =>
      let outerPrefLen := ((List.range k0).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
        let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
        (aAcc ++ bA, cAcc ++ bC)).1.length
      let itemOff := flatItemOffsetOpt warpTid? t env M₀ [placeL] [(0, k0)] body itemIdx
      match inner? with
      | none => preLen + outerPrefLen + itemOff + actSub
      | some (k1, inIdx) =>
        match body[itemIdx]? with
        | some (.loop 1 _ placeIn _ _ _ innerBody) =>
          let innerPrefLen := ((List.range k1).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
            let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, i), (0, k0)] innerBody
            (aAcc ++ bA, cAcc ++ bC)).1.length
          preLen + outerPrefLen + itemOff + innerPrefLen +
            flatItemOffsetOpt warpTid? t env M₀ [placeL, placeIn] [(1, k1), (0, k0)] innerBody inIdx + actSub
        | _ => preLen + outerPrefLen + itemOff + actSub
  | _ =>
    let lpLen := match lp? with
      | none => 0
      | some (placeL, gd, tr, body) =>
        (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gd tr (.const 1) body]).1.length
    preLen + lpLen + flatItemOffsetOpt warpTid? t env M₀ [] [] post itemIdx + actSub

/-- Helper predicate certifying that a 2D slot `(sec, k0, idx, inner?, sub)` lies strictly inside
the emitted CTA event range of its enclosing item/loop. -/
def ValidCtaSlot2D (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (pre : List SyncItemSummary) (lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary))
    (post : List SyncItemSummary)
    (sec k0 idx : Nat) (inner? : Option (Nat × Nat)) (sub : Nat) : Prop :=
  match sec with
  | 0 => inner? = none ∧ ∃ it, pre[idx]? = some it ∧ sub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [it]).1.length
  | 1 => ∃ placeL gd tr body it, lp? = some (placeL, gd, tr, body) ∧
      evalInt env M₀ gd = some 1 ∧ k0 < ((evalInt env M₀ tr).getD 0).toNat ∧
      body[idx]? = some it ∧
      match inner? with
      | none => sub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, k0)] [it]).1.length
      | some (k1, inIdx) =>
        ∃ siteIn placeIn gdIn trIn thIn innerBody itIn,
          it = .loop 1 siteIn placeIn gdIn trIn thIn innerBody ∧
          evalInt (iterListEnv env [(0, k0)]) M₀ gdIn = some 1 ∧
          k1 < ((evalInt (iterListEnv env [(0, k0)]) M₀ trIn).getD 0).toNat ∧
          innerBody[inIdx]? = some itIn ∧
          sub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, k1), (0, k0)] [itIn]).1.length
  | _ => inner? = none ∧ ∃ it, post[idx]? = some it ∧ sub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [it]).1.length

/-- Full 2D lexicographic monotonicity of `groupCtaPos2D` (including cross-depth comparisons
between outer-body items and inner-loop items!). -/
theorem groupCtaPos2D_le_of_slot {warpTid? : Option Nat} {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pre post : List SyncItemSummary} {lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary)}
    {sec₁ k0₁ idx₁ sub₁ sec₂ k0₂ idx₂ sub₂ : Nat} {in₁? in₂? : Option (Nat × Nat)}
    (hsec₁ : sec₁ ≤ 2) (hsec₂ : sec₂ ≤ 2)
    (hlex : sec₁ < sec₂ ∨ (sec₁ = sec₂ ∧
      ((sec₁ = 1 ∧ k0₁ < k0₂) ∨
       ((sec₁ ≠ 1 ∨ k0₁ = k0₂) ∧
         (idx₁ < idx₂ ∨
          (idx₁ = idx₂ ∧
            match in₁?, in₂? with
            | none, none => sub₁ ≤ sub₂
            | some (k1₁, i₁), some (k1₂, i₂) =>
              k1₁ < k1₂ ∨ (k1₁ = k1₂ ∧ (i₁ < i₂ ∨ (i₁ = i₂ ∧ sub₁ ≤ sub₂)))
            | _, _ => False))))))
    (h1 : ValidCtaSlot2D warpTid? t env M₀ pre lp? post sec₁ k0₁ idx₁ in₁? sub₁) :
    groupCtaPos2D warpTid? t env M₀ pre lp? post sec₁ k0₁ idx₁ in₁? sub₁ ≤
    groupCtaPos2D warpTid? t env M₀ pre lp? post sec₂ k0₂ idx₂ in₂? sub₂ := by
  have hflatLt : ∀ (pfx : List Nat) (its : List (Nat × Nat)) (xs : List SyncItemSummary) (i s : Nat) (it : SyncItemSummary),
      xs[i]? = some it → s < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pfx its [it]).1.length →
      flatItemOffsetOpt warpTid? t env M₀ pfx its xs i + s < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pfx its xs).1.length := by
    intro pfx its xs i s it hget hs
    have hsp := list_split_at_2d xs i it hget
    conv_rhs => rw [hsp, evalItemsTaggedOpt_append_2d, evalItemsTaggedOpt_append_2d]
    unfold flatItemOffsetOpt; simp only [List.length_append]; omega
  have hinnerOffLt : ∀ (placeL : Nat) (k0 : Nat) (siteIn placeIn : Nat) (gdIn trIn thIn : SymTerm)
      (innerBody : List SyncItemSummary) (k1 inIdx sub : Nat) (itIn : SyncItemSummary),
      evalInt (iterListEnv env [(0, k0)]) M₀ gdIn = some 1 →
      k1 < ((evalInt (iterListEnv env [(0, k0)]) M₀ trIn).getD 0).toNat →
      innerBody[inIdx]? = some itIn →
      sub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, k1), (0, k0)] [itIn]).1.length →
      ((List.range k1).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
        let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, i), (0, k0)] innerBody
        (aAcc ++ bA, cAcc ++ bC)).1.length +
      flatItemOffsetOpt warpTid? t env M₀ [placeL, placeIn] [(1, k1), (0, k0)] innerBody inIdx + sub <
      (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, k0)] [.loop 1 siteIn placeIn gdIn trIn thIn innerBody]).1.length := by
    intro placeL k0 siteIn placeIn gdIn trIn thIn innerBody k1 inIdx sub itIn hgdIn hk1 hgetIn hsubIn
    have hsp := foldl_tagged_range_split_2d warpTid? t env M₀ [placeL, placeIn] 1 [(0, k0)] innerBody
      ((evalInt (iterListEnv env [(0, k0)]) M₀ trIn).getD 0).toNat k1 hk1
    have hfl := hflatLt [placeL, placeIn] [(1, k1), (0, k0)] innerBody inIdx sub itIn hgetIn hsubIn
    have hlp : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, k0)] [.loop 1 siteIn placeIn gdIn trIn thIn innerBody]).1.length =
        ((List.range ((evalInt (iterListEnv env [(0, k0)]) M₀ trIn).getD 0).toNat).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
          let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, i), (0, k0)] innerBody
          (aAcc ++ bA, cAcc ++ bC)).1.length := by
      simp [DlfSummary.evalItemsTaggedOpt, hgdIn]
    rw [hlp, hsp.1]; simp only [List.length_append]; omega
  -- Extract upper bound of item offset inside `outerBody` when `sec₁ = 1`
  have houterBodyOffLt : ∀ (placeL : Nat) (gd tr : SymTerm) (body : List SyncItemSummary),
      lp? = some (placeL, gd, tr, body) → sec₁ = 1 →
      ∃ itemOffSub : Nat,
        groupCtaPos2D warpTid? t env M₀ pre lp? post 1 k0₁ idx₁ in₁? sub₁ =
          (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1.length +
          ((List.range k0₁).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
            let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
            (aAcc ++ bA, cAcc ++ bC)).1.length +
          flatItemOffsetOpt warpTid? t env M₀ [placeL] [(0, k0₁)] body idx₁ + itemOffSub ∧
        ∃ it, body[idx₁]? = some it ∧
          itemOffSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, k0₁)] [it]).1.length := by
    intro placeL gd tr body hlp hsec
    subst hsec
    obtain ⟨placeL', gd', tr', body', it, hlp', _, _, hget, hin⟩ := h1
    rw [hlp] at hlp'; injection hlp' with hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
    cases in₁? with
    | none =>
      refine ⟨sub₁, ?_, it, hget, hin⟩
      simp [groupCtaPos2D, hlp]
    | some p =>
      rcases p with ⟨k1, inIdx⟩
      obtain ⟨siteIn, placeIn, gdIn, trIn, thIn, innerBody, itIn, rfl, hgdIn, hk1, hgetIn, hsubIn⟩ := hin
      refine ⟨((List.range k1).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
          let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, i), (0, k0₁)] innerBody
          (aAcc ++ bA, cAcc ++ bC)).1.length +
        flatItemOffsetOpt warpTid? t env M₀ [placeL, placeIn] [(1, k1), (0, k0₁)] innerBody inIdx + sub₁, ?_,
        .loop 1 siteIn placeIn gdIn trIn thIn innerBody, hget,
        hinnerOffLt placeL k0₁ siteIn placeIn gdIn trIn thIn innerBody k1 inIdx sub₁ itIn hgdIn hk1 hgetIn hsubIn⟩
      simp only [groupCtaPos2D, hlp, hget]; omega
  rcases hlex with hsecLt | ⟨rfl, hrest⟩
  · -- `sec₁ < sec₂`
    cases sec₁ with
    | zero =>
      obtain ⟨rfl, it, hget, hsub⟩ := h1
      have hltPre := hflatLt [] [] pre idx₁ sub₁ it hget hsub
      cases sec₂ with
      | zero => omega
      | succ s2 =>
        cases s2 with
        | zero =>
          simp only [groupCtaPos2D]
          cases lp? with
          | none => dsimp only; omega
          | some lp =>
            rcases lp with ⟨placeL, _, _, body⟩
            cases in₂? with
            | none => dsimp only; omega
            | some p2 =>
              rcases p2 with ⟨k1₂, i₂⟩
              dsimp only; split <;> omega
        | succ _ => simp only [groupCtaPos2D]; omega
    | succ s1 =>
      cases s1 with
      | zero =>
        have hs2 : sec₂ = 2 := by omega
        subst hs2
        obtain ⟨placeL, gd, tr, body, it, hlp, hgd, hk0, hget, _⟩ := h1
        obtain ⟨itemOffSub, hposEq, it', hget', hsubLt⟩ := houterBodyOffLt placeL gd tr body hlp rfl
        have hfl := hflatLt [placeL] [(0, k0₁)] body idx₁ itemOffSub it' hget' hsubLt
        have hsp := foldl_tagged_range_split_2d warpTid? t env M₀ [placeL] 0 [] body
          ((evalInt env M₀ tr).getD 0).toNat k0₁ hk0
        have hlpLen : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gd tr (.const 1) body]).1.length =
            ((List.range ((evalInt env M₀ tr).getD 0).toNat).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
              let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
              (aAcc ++ bA, cAcc ++ bC)).1.length := by
          have hnil : iterListEnv env [] = env := by funext v; cases v <;> rfl
          simp [DlfSummary.evalItemsTaggedOpt, hnil, hgd]
        rw [hposEq]; simp only [groupCtaPos2D, hlp]
        rw [hlpLen, hsp.1]; simp only [List.length_append]; omega
      | succ _ => omega
  · -- `sec₁ = sec₂`
    rcases hrest with ⟨rfl, hk0Lt⟩ | ⟨hkEqOr, hidxOrd⟩
    · -- `sec = 1`, `k0₁ < k0₂`
      obtain ⟨placeL, gd, tr, body, _, hlp, _, _, _, _⟩ := h1
      obtain ⟨itemOffSub, hposEq, it', hget', hsubLt⟩ := houterBodyOffLt placeL gd tr body hlp rfl
      have hfl := hflatLt [placeL] [(0, k0₁)] body idx₁ itemOffSub it' hget' hsubLt
      have hsp := foldl_tagged_range_split_2d warpTid? t env M₀ [placeL] 0 [] body k0₂ k0₁ hk0Lt
      rw [hposEq]
      have hge2 : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1.length +
          ((List.range k0₂).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
            let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
            (aAcc ++ bA, cAcc ++ bC)).1.length ≤
          groupCtaPos2D warpTid? t env M₀ pre lp? post 1 k0₂ idx₂ in₂? sub₂ := by
        simp only [groupCtaPos2D, hlp]; cases in₂? with
        | none => dsimp only; omega
        | some p2 =>
          rcases p2 with ⟨k1₂, i₂⟩
          dsimp only; split <;> omega
      rw [hsp.1] at hge2; dsimp only at hge2 ⊢; simp only [List.length_append] at hge2; omega
    · -- same `sec`, and if `sec = 1` then `k0₁ = k0₂`
      exact by
        rcases hidxOrd with hidxLt | ⟨rfl, hinOrd⟩
        · cases sec₁ with
          | zero =>
            obtain ⟨rfl, it, hget, hsub⟩ := h1
            have hm := flatItemOffset_mono_2d warpTid? t env M₀ [] [] pre hidxLt hget
            simp only [groupCtaPos2D]; omega
          | succ s1 =>
            cases s1 with
            | zero =>
              have hkEq : k0₁ = k0₂ := by rcases hkEqOr with hne | heq; exact absurd rfl hne; exact heq
              subst hkEq
              obtain ⟨placeL, gd, tr, body, _, hlp, _, _, _, _⟩ := h1
              obtain ⟨itemOffSub, hposEq, it', hget', hsubLt⟩ := houterBodyOffLt placeL gd tr body hlp rfl
              have hm := flatItemOffset_mono_2d warpTid? t env M₀ [placeL] [(0, k0₁)] body hidxLt hget'
              rw [hposEq]
              have hge2 : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1.length +
                  ((List.range k0₁).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                    let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
                    (aAcc ++ bA, cAcc ++ bC)).1.length +
                  flatItemOffsetOpt warpTid? t env M₀ [placeL] [(0, k0₁)] body idx₂ ≤
                  groupCtaPos2D warpTid? t env M₀ pre lp? post 1 k0₁ idx₂ in₂? sub₂ := by
                simp only [groupCtaPos2D, hlp]; cases in₂? with
                | none => dsimp only; omega
                | some p2 =>
                  rcases p2 with ⟨k1₂, i₂⟩
                  dsimp only; split <;> omega
              change _ ≤ groupCtaPos2D warpTid? t env M₀ pre lp? post 1 k0₁ idx₂ in₂? sub₂
              omega
            | succ _ =>
              obtain ⟨rfl, it, hget, hsub⟩ := h1
              have hm := flatItemOffset_mono_2d warpTid? t env M₀ [] [] post hidxLt hget
              simp only [groupCtaPos2D]; omega
        · -- `sec₁ = sec₂`, `idx₁ = idx₂`, and if `sec = 1` then `k0₁ = k0₂`
          cases in₁? with
          | none =>
            cases in₂? with
            | some _ => exact False.elim hinOrd
            | none =>
              have hsubLe : sub₁ ≤ sub₂ := hinOrd
              cases sec₁ with
              | zero => simp only [groupCtaPos2D]; omega
              | succ s1 =>
                cases s1 with
                | zero =>
                  have hkEq : k0₁ = k0₂ := by rcases hkEqOr with hne | heq; exact absurd rfl hne; exact heq
                  subst hkEq
                  simp only [groupCtaPos2D]; cases lp? <;> dsimp only <;> omega
                | succ _ => simp only [groupCtaPos2D]; omega
          | some p1 =>
            cases in₂? with
            | none => exact False.elim hinOrd
            | some p2 =>
              rcases p1 with ⟨k1₁, i₁⟩; rcases p2 with ⟨k1₂, i₂⟩
              cases sec₁ with
              | zero => exact False.elim (by cases h1.1)
              | succ s1 =>
                cases s1 with
                | succ _ => exact False.elim (by cases h1.1)
                | zero =>
                  have hkEq : k0₁ = k0₂ := by rcases hkEqOr with hne | heq; exact absurd rfl hne; exact heq
                  subst hkEq
                  obtain ⟨placeL, gd, tr, body, it, hlp, _, _, hget, hin1⟩ := h1
                  obtain ⟨siteIn, placeIn, gdIn, trIn, thIn, innerBody, itIn, rfl, _, _, hgetIn, hsubIn⟩ := hin1
                  simp only [groupCtaPos2D, hlp, hget]
                  rcases hinOrd with hk1Lt | ⟨rfl, hiOrd⟩
                  · have hfl := hflatLt [placeL, placeIn] [(1, k1₁), (0, k0₁)] innerBody i₁ sub₁ itIn hgetIn hsubIn
                    have hsp := foldl_tagged_range_split_2d warpTid? t env M₀ [placeL, placeIn] 1 [(0, k0₁)] innerBody k1₂ k1₁ hk1Lt
                    rw [hsp.1]; simp only [List.length_append]; omega
                  · rcases hiOrd with hiLt | ⟨rfl, hsubLe⟩
                    · have hm := flatItemOffset_mono_2d warpTid? t env M₀ [placeL, placeIn] [(1, k1₁), (0, k0₁)] innerBody hiLt hgetIn
                      omega
                    · omega

private theorem splitGroupItems2D_sound :
    ∀ (items pre post : List SyncItemSummary)
      (lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary)),
      splitGroupItems2D items = some (pre, lp?, post) →
      (match lp? with
       | none => items = pre ++ post
       | some (placeL, gd, tr, body) =>
         ∃ siteL thL, items = pre ++ [.loop 0 siteL placeL gd tr thL body] ++ post) := by
  intro items
  induction items with
  | nil =>
    intro pre post lp? h
    unfold splitGroupItems2D at h; injection h with hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩; rfl
  | cons it rest ih =>
    intro pre post lp? h
    unfold splitGroupItems2D at h
    cases it with
    | op site place gd op num =>
      dsimp only at h
      cases hs : splitGroupItems2D rest with
      | none => rw [hs] at h; cases h
      | some triple =>
        rcases triple with ⟨pre', lp', post'⟩
        rw [hs] at h; injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        have ihr := ih pre' post lp? hs
        cases lp? with
        | none => simpa using congrArg (SyncItemSummary.op site place gd op num :: ·) ihr
        | some lp =>
          rcases lp with ⟨placeL, gdL, trL, bodyL⟩
          obtain ⟨siteL, thL, heq⟩ := ihr
          exact ⟨siteL, thL, by simpa using congrArg (SyncItemSummary.op site place gd op num :: ·) heq⟩
    | loop depth site place gd tr th body =>
      cases depth with
      | succ _ => simp at h
      | zero =>
        simp only [splitGroupItems2D] at h
        split_ifs at h with hall
        injection h with hEq; rcases hEq with ⟨rfl, rfl, rfl⟩
        exact ⟨site, th, by simp⟩

private theorem evalItemsTaggedOpt_all_false_2d (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) :
    ∀ (d : Nat) (pathPfx : List Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary),
      itemsNoBarSyncLdDepth d items = true →
      (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters items).1.all (fun p => !p.2.2.2) = true
  | 0, _, _, _, h => by simp [itemsNoBarSyncLdDepth] at h
  | d + 1, pathPfx, iters, [], _ => by simp [DlfSummary.evalItemsTaggedOpt]
  | d + 1, pathPfx, iters, it :: rest, h => by
    unfold itemsNoBarSyncLdDepth at h
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases it with
    | op site place gd op num =>
      obtain ⟨hop, hrest⟩ := h
      have hcur : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op num]).1.all (fun p => !p.2.2.2) = true := by
        simp only [DlfSummary.evalItemsTaggedOpt]
        split
        · rfl
        · cases op <;> try (simp at hop ⊢; done)
          cases warpTid? <;> simp
      have hrec := evalItemsTaggedOpt_all_false_2d warpTid? t env M₀ (d + 1) pathPfx iters rest hrest
      have hsp := evalItemsTaggedOpt_append_2d warpTid? t env M₀ pathPfx iters [.op site place gd op num] rest
      have heq : [.op site place gd op num] ++ rest = .op site place gd op num :: rest := rfl
      rw [← heq, hsp]; simp [hcur, hrec]
    | loop depth site place gd tr th body =>
      obtain ⟨hbody, hrest⟩ := h
      have hrec := evalItemsTaggedOpt_all_false_2d warpTid? t env M₀ (d + 1) pathPfx iters rest hrest
      have hfold : ∀ (ks : List Nat) (acc : List (SyncActTag × SyncAct × ℤ × Bool) × List (List (SyncActTag × SyncAct × ℤ))),
          acc.1.all (fun p => !p.2.2.2) = true →
          (ks.foldl (init := acc) fun (aAcc, cAcc) k =>
            let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ (pathPfx ++ [place]) ((depth, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)).1.all (fun p => !p.2.2.2) = true := by
        intro ks; induction ks with
        | nil => intro acc ha; exact ha
        | cons k ks' ihk =>
          intro acc ha
          apply ihk
          simp only [List.all_append, Bool.and_eq_true]
          exact ⟨ha, evalItemsTaggedOpt_all_false_2d warpTid? t env M₀ d (pathPfx ++ [place]) ((depth, k) :: iters) body hbody⟩
      have hcur : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.loop depth site place gd tr th body]).1.all (fun p => !p.2.2.2) = true := by
        simp only [DlfSummary.evalItemsTaggedOpt]
        split
        · rfl
        · simpa using hfold _ ([], []) rfl
      have hsp := evalItemsTaggedOpt_append_2d warpTid? t env M₀ pathPfx iters [.loop depth site place gd tr th body] rest
      have heq : [.loop depth site place gd tr th body] ++ rest = .loop depth site place gd tr th body :: rest := rfl
      rw [← heq, hsp]; simp [hcur, hrec]

private theorem numberRawActsTagged_of_all_false_2d :
    ∀ (raw : List (SyncActTag × SyncAct × ℤ × Bool)),
      raw.all (fun p => !p.2.2.2) = true →
      (DlfSummary.numberRawActsTagged raw).1 = raw.map (fun p => (p.1, p.2.1, p.2.2.1)) := by
  intro raw hall
  have hgo : ∀ (xs : List (SyncActTag × SyncAct × ℤ × Bool)) (acc : List (SyncActTag × SyncAct × ℤ))
      (cnts : List (Nat × Nat)),
      xs.all (fun p => !p.2.2.2) = true →
      (xs.foldl (init := (acc, cnts)) fun (acc, cnts) (tag, act, fixedNum, isSym) =>
        if !isSym then
          (acc ++ [(tag, act, fixedNum)], cnts)
        else
          match act with
          | .contrib o a =>
            let r := (cnts.lookup o).getD 0
            let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
            (acc ++ [(tag, .contrib o a, (r : ℤ)), (tag, .waitRound o, (r : ℤ))], cnts')
          | _ => (acc, cnts)).1 =
      acc ++ xs.map (fun p => (p.1, p.2.1, p.2.2.1)) := by
    intro xs; induction xs with
    | nil => intro acc _ _; simp
    | cons x rest ih =>
      intro acc cnts ha
      rcases x with ⟨tag, act, n, isSym⟩
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at ha
      obtain ⟨hF, hrest⟩ := ha
      subst hF
      simp only [List.foldl_cons, Bool.not_false, ↓reduceIte]
      rw [ih _ _ hrest]; simp [List.append_assoc]
  unfold DlfSummary.numberRawActsTagged
  have h0 := hgo raw [] [] hall
  rw [List.nil_append] at h0
  exact h0

private theorem checkSingleSyncOp2D_sound
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3}
    {atoms : List (SymTerm × SymVal)} {fuel : Nat}
    {pathPfx : List Nat} {it : SyncItemSummary} {a : Anchor2D}
    {warpMode : Option (Option Nat)} {warpTid? : Option Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : ℤ} {q j t : Nat} {iters : List (Nat × Nat)}
    (hchk : checkSingleSyncOp2D D tmapVals iterBind? atoms fuel pathPfx it a warpMode = true)
    (hwarp : ∀ w, warpMode = some (some w) → warpTid? = some t ∧ t / 32 = w)
    (hD : D.Holds x q j)
    (htid : (iterListEnv env iters) .tid = some (.int (t : ℤ)))
    (hiter : ∀ eI, iterBind? = some eI → (iterListEnv env iters) (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, (iterListEnv env iters) (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound (iterListEnv env iters) M₀ x q j t atoms) :
    let tag : SyncActTag := { issuerTid := t, path := a.path, iters, isCopy := a.isCopy,
                              releasing := !(a.wgId?.isSome && !a.isWait) }
    if a.isCopy = false then
      match a.wgId? with
      | some w =>
        0 ≤ a.numAff.eval x q j ∧
        (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [it]).1[a.actSub]? =
          some (tag, (if a.isWait then .waitParity (wgObjId w (a.numAff.eval x q j).toNat) 0
                      else .contrib (wgObjId w (a.numAff.eval x q j).toNat) 1), 0, false)
      | none =>
        ∃ act,
          (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [it]).1[a.actSub]? =
            some (tag, act, a.numAff.eval x q j, false) ∧
          (if a.isWait then
             (∃ p, act = .waitParity a.objId p) ∨
             ((a.objId % 5 = 1 ∨ a.objId % 5 = 4) ∧ act = .waitRound a.objId)
           else ∃ amt, act = .contrib a.objId amt)
    else
      a.isWait = false ∧ a.wgId? = none ∧
      ∃ cp amt,
        cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [it]).2 ∧
        cp[1]? = some (tag, .contrib a.objId amt, a.numAff.eval x q j) := by
  unfold checkSingleSyncOp2D at hchk
  cases it with
  | loop _ _ _ _ _ _ _ => simp at hchk
  | op site place guard op numTerm =>
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hpathB, _⟩, hgdB⟩, hopB⟩ := hchk
    have hpathEq : a.path = pathPfx ++ [place] := beq_iff_eq.mp hpathB
    cases hvg : evalSymVal D tmapVals iterBind? atoms fuel guard with
    | none => rw [hvg] at hgdB; cases hgdB
    | some vg =>
      rw [hvg] at hgdB; dsimp only at hgdB
      cases hcg : vg.asConst? with
      | none => rw [hcg] at hgdB; cases hgdB
      | some cg =>
        rw [hcg] at hgdB
        have hcg1 : cg = 1 := beq_iff_eq.mp hgdB; subst hcg1
        obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel guard vg hvg
        have hzg1 : zg = 1 := asConst?_matches_2d hcg hgM; subst hzg1
        cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
        | none => rw [hvn] at hopB; cases hopB
        | some vn =>
          cases vn with
          | aff eN =>
            rw [hvn] at hopB; dsimp only at hopB
            obtain ⟨heNEqB, hopB2⟩ := Bool.and_eq_true_iff.mp hopB
            have heNEq : eN = a.numAff := beq_iff_eq.mp heNEqB; subst heNEq
            obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff a.numAff) hvn
            have hzn : zn = a.numAff.eval x q j := hnM; subst hzn
            cases hic : a.isCopy with
            | false =>
              rw [hic] at hopB2; simp only [Bool.not_false, ↓reduceIte] at hopB2 ⊢
              cases hwg : a.wgId? with
              | some w =>
                rw [hwg] at hopB2; simp only [Bool.and_eq_true] at hopB2
                obtain ⟨⟨hsubB, hbdB⟩, hopW⟩ := hopB2
                have hsub0 : a.actSub = 0 := beq_iff_eq.mp hsubB
                have hbd := Aff3.inBounds_sound hbdB hD
                refine ⟨hbd.1, ?_⟩
                cases op with
                | wgIssue w' =>
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hopW
                  obtain ⟨hwF, rfl⟩ := hopW
                  simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0, hwF]
                | wgWait w' _ =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hopW
                  obtain ⟨hwT, rfl⟩ := hopW
                  simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0, hwT]
                | _ => simp at hopW
              | none =>
                rw [hwg] at hopB2; dsimp only at hopB2
                cases op with
                | barArrive id _ =>
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                  obtain ⟨⟨hwF, hsub0⟩, hoEq⟩ := hopB2
                  exact ⟨.contrib (barObjId id) 1, by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0], by simp [hwF, hoEq]⟩
                | mbarArrive b c _ rel =>
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                  obtain ⟨⟨⟨hrel, hwF⟩, hsub0⟩, hoEq⟩ := hopB2
                  exact ⟨.contrib (mbarObjId b) (max 1 ((evalInt (iterListEnv env iters) M₀ c).getD 1).toNat),
                    by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hrel, hgEv, hnEv, hpathEq, hic, hsub0], by simp [hwF, hoEq]⟩
                | mbarWaitParity b par =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hopB2
                  obtain ⟨⟨hwT, hsub0⟩, hoEq⟩ := hopB2
                  exact ⟨.waitParity (mbarObjId b) ((((evalInt (iterListEnv env iters) M₀ par).getD 0) % 2).toNat),
                    by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0], by simp [hwT, hoEq]⟩
                | barSyncAt id _ =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                  obtain ⟨hoEq, ⟨hwF, hsub0⟩ | ⟨hwT, hsub1⟩⟩ := hopB2
                  · exact ⟨.contrib (barObjId id) 1, by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0], by simp [hwF, hoEq]⟩
                  · exact ⟨.waitRound (barObjId id), by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub1],
                      by simp only [hwT, ↓reduceIte]; exact Or.inr ⟨Or.inl (by rw [hoEq]; unfold barObjId; omega), by simp [hoEq]⟩⟩
                | barSyncNum id _ =>
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                  obtain ⟨hoEq, ⟨hwF, hsub0⟩ | ⟨hwT, hsub1⟩⟩ := hopB2
                  · exact ⟨.contrib (barObjId id) 1, by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub0], by simp [hwF, hoEq]⟩
                  · exact ⟨.waitRound (barObjId id), by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hpathEq, hic, hsub1],
                      by simp only [hwT, ↓reduceIte]; exact Or.inr ⟨Or.inl (by rw [hoEq]; unfold barObjId; omega), by simp [hoEq]⟩⟩
                | warpSyncNum objIdx _ =>
                  cases hwm : warpMode with
                  | none => rw [hwm] at hopB2; cases hopB2
                  | some mw =>
                    cases mw with
                    | none => rw [hwm] at hopB2; cases hopB2
                    | some w =>
                      rw [hwm] at hopB2
                      obtain ⟨hwt, hdiv⟩ := hwarp w hwm
                      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                      obtain ⟨hoEq, ⟨hwF, hsub0⟩ | ⟨hwT, hsub1⟩⟩ := hopB2
                      · exact ⟨.contrib (warpObjId w objIdx) 1, by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hwt, hdiv, hgEv, hnEv, hpathEq, hic, hsub0], by simp [hwF, hoEq]⟩
                      · exact ⟨.waitRound (warpObjId w objIdx), by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hwt, hdiv, hgEv, hnEv, hpathEq, hic, hsub1],
                          by simp only [hwT, ↓reduceIte]; exact Or.inr ⟨Or.inr (by rw [hoEq]; unfold warpObjId; omega), by simp [hoEq]⟩⟩
                | mbarArriveDyn mTerm c _ rel =>
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hopB2
                  obtain ⟨⟨⟨hrel, hwF⟩, hsub0⟩, hmB⟩ := hopB2
                  cases hvm : evalSymVal D tmapVals iterBind? atoms fuel mTerm with
                  | none => rw [hvm] at hmB; cases hmB
                  | some vm =>
                    rw [hvm] at hmB; dsimp only at hmB
                    cases hcm : vm.asConst? with
                    | none => rw [hcm] at hmB; cases hmB
                    | some b =>
                      rw [hcm] at hmB; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmB
                      obtain ⟨zm, hmEv, hmM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel mTerm vm hvm
                      have hzm : zm = b := asConst?_matches_2d hcm hmM; subst hzm
                      exact ⟨.contrib (mbarObjId zm.toNat) (max 1 ((evalInt (iterListEnv env iters) M₀ c).getD 1).toNat),
                        by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hrel, hgEv, hnEv, hmEv, hpathEq, hic, hsub0], by simp [hwF, hmB.2]⟩
                | mbarWaitParityDyn mTerm par =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hopB2
                  obtain ⟨⟨hwT, hsub0⟩, hmB⟩ := hopB2
                  cases hvm : evalSymVal D tmapVals iterBind? atoms fuel mTerm with
                  | none => rw [hvm] at hmB; cases hmB
                  | some vm =>
                    rw [hvm] at hmB; dsimp only at hmB
                    cases hcm : vm.asConst? with
                    | none => rw [hcm] at hmB; cases hmB
                    | some b =>
                      rw [hcm] at hmB; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmB
                      obtain ⟨zm, hmEv, hmM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel mTerm vm hvm
                      have hzm : zm = b := asConst?_matches_2d hcm hmM; subst hzm
                      exact ⟨.waitParity (mbarObjId zm.toNat) ((((evalInt (iterListEnv env iters) M₀ par).getD 0) % 2).toNat),
                        by simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgEv, hnEv, hmEv, hpathEq, hic, hsub0], by simp [hwT, hmB.2]⟩
                | _ => simp at hopB2
            | true =>
              rw [hic] at hopB2; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hopB2 ⊢
              obtain ⟨⟨⟨hwF, hsub1⟩, hwgNone⟩, hopC⟩ := hopB2
              have hwgN : a.wgId? = none := Option.isNone_iff_eq_none.mp hwgNone
              have hwF' : a.isWait = false := by cases h : a.isWait <;> simp_all
              refine ⟨hwF', hwgN, ?_⟩
              cases op with
              | tmaLoad b bytesTerm =>
                have hoEq : a.objId = mbarObjId b := beq_iff_eq.mp hopC
                let bytes := max 1 ((evalInt (iterListEnv env iters) M₀ bytesTerm).getD 1).toNat
                let ctag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true }
                exact ⟨[(ctag, .waitParity (copyObjId site) 0, 0), (ctag, .contrib (mbarObjId b) bytes, a.numAff.eval x q j)], bytes,
                  by simp [DlfSummary.evalItemsTaggedOpt, hgEv, hnEv, ctag, bytes], by simp [ctag, hpathEq, hic, hoEq, hwgN]⟩
              | tmaLoadAt b slotTerm bytesTerm =>
                have hoEq : a.objId = mbarObjId b := beq_iff_eq.mp hopC
                let sl := ((evalInt (iterListEnv env iters) M₀ slotTerm).getD 0).toNat
                let bytes := max 1 ((evalInt (iterListEnv env iters) M₀ bytesTerm).getD 1).toNat
                let ctag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true }
                exact ⟨[(ctag, .waitParity (copyObjId (2 * sl)) 0, 0), (ctag, .contrib (mbarObjId b) bytes, a.numAff.eval x q j)], bytes,
                  by simp [DlfSummary.evalItemsTaggedOpt, hgEv, hnEv, ctag, sl, bytes], by simp [ctag, hpathEq, hic, hoEq, hwgN]⟩
              | tmaLoadDyn mTerm slotTerm bytesTerm =>
                dsimp only at hopC
                cases hvm : evalSymVal D tmapVals iterBind? atoms fuel mTerm with
                | none => rw [hvm] at hopC; cases hopC
                | some vm =>
                  rw [hvm] at hopC; dsimp only at hopC
                  cases hcm : vm.asConst? with
                  | none => rw [hcm] at hopC; cases hopC
                  | some b =>
                    rw [hcm] at hopC; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hopC
                    obtain ⟨zm, hmEv, hmM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel mTerm vm hvm
                    have hzm : zm = b := asConst?_matches_2d hcm hmM; subst hzm
                    let sl := ((evalInt (iterListEnv env iters) M₀ slotTerm).getD 0).toNat
                    let bytes := max 1 ((evalInt (iterListEnv env iters) M₀ bytesTerm).getD 1).toNat
                    let ctag : SyncActTag := { issuerTid := t, path := pathPfx ++ [place], iters, isCopy := true }
                    exact ⟨[(ctag, .waitParity (copyObjId (2 * sl)) 0, 0), (ctag, .contrib (mbarObjId zm.toNat) bytes, a.numAff.eval x q j)], bytes,
                      by simp [DlfSummary.evalItemsTaggedOpt, hgEv, hnEv, hmEv, ctag, sl, bytes], by simp [ctag, hpathEq, hic, hopC.2, hwgN]⟩
              | _ => simp at hopC
          | _ => rw [hvn] at hopB; cases hopB

private theorem evalItemsTaggedOpt_splitGroup2D (warpTid? : Option Nat) (t : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (items pre post : List SyncItemSummary)
    (lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary))
    (hsp : splitGroupItems2D items = some (pre, lp?, post)) :
    let body_act := match lp? with
      | none => ([], [])
      | some (placeL, gd, tr, body) => DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gd tr (.const 1) body]
    (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] items).1 =
      (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1 ++ body_act.1 ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] post).1 ∧
    (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] items).2 =
      (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).2 ++ body_act.2 ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] post).2 := by
  have hspS := splitGroupItems2D_sound items pre post lp? hsp
  clear hsp
  cases lp? with
  | none =>
    rw [hspS, evalItemsTaggedOpt_append_2d]; simp
  | some lp =>
    rcases lp with ⟨placeL, gdL, trL, bodyL⟩
    obtain ⟨siteL, thL, heq⟩ := hspS
    rw [heq, evalItemsTaggedOpt_append_2d, evalItemsTaggedOpt_append_2d]
    have hlpEq : DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 siteL placeL gdL trL thL bodyL] =
        DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gdL trL (.const 1) bodyL] := by
      simp [DlfSummary.evalItemsTaggedOpt]
    rw [hlpEq]; exact ⟨rfl, rfl⟩

/-- Extract a concrete `SyncEv` (with `groupCtaPos2D` when `isCopy = false`, and exact `wgObjId w r`
when `wgId? = some w`) from a checked `Anchor2D`! -/
theorem exists_syncEv_of_anchor2D
    {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} {a : Anchor2D}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q j x t : Nat} {g : SyncGroupSummary} {gm : GroupLoopMeta2D}
    (hnoSym : checkNoSymGroups S = true)
    (hdisj : checkGroupsDisjoint S = true)
    (hD0 : D.Holds 0 q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 atomsTop)
    (hgGet : S.groups[a.grpIdx]? = some g)
    (hgmGet : gMetas[a.grpIdx]? = some gm)
    (hgmChk : checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm = true)
    (haChk : checkAnchor2D S D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (htMem : t ∈ g.threads)
    (hjBound : a.sec = 1 → (gm.outerUnrollP * j + a.outerPhase : ℤ) < gm.outerTripsQ * (q : ℤ) + gm.outerTripsC)
    (hxBound : a.innerIdx?.isSome = true → x ≤ a.innerXMax) :
    let k0 := gm.outerUnrollP * j + a.outerPhase
    let k1 := a.innerP * x + a.innerPhase
    let iters : List (Nat × Nat) :=
      if a.sec = 1 then
        match a.innerIdx? with
        | none => [(0, k0)]
        | some _ => [(1, k1), (0, k0)]
      else []
    let tag : SyncActTag := { issuerTid := t, path := a.path, iters, isCopy := a.isCopy,
                              releasing := !(a.wgId?.isSome && !a.isWait) }
    let xEval : ℤ := if a.innerIdx?.isSome then (x : ℤ) else 0
    ∃ (e : SyncEv (S.numSyncThreads L cid M₀ cuts)),
      S.eventTag? L cid M₀ cuts e = some tag ∧
      (match a.wgId? with
       | none =>
         (S.syncPlan L cid M₀ cuts).num e = a.numAff.eval xEval q j ∧
         (if a.isWait then
            a.isCopy = false ∧
            ((∃ p, (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitParity a.objId p)) ∨
             ((a.objId % 5 = 1 ∨ a.objId % 5 = 4) ∧ (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitRound a.objId)))
          else (S.syncModel L cid M₀ cuts).contribObj? e = some a.objId)
       | some w =>
         (S.syncPlan L cid M₀ cuts).num e = 0 ∧
         0 ≤ a.numAff.eval xEval q j ∧
         (S.syncModel L cid M₀ cuts).act e.1 e.2 =
           some (if a.isWait then .waitParity (wgObjId w (a.numAff.eval xEval q j).toNat) 0
                 else .contrib (wgObjId w (a.numAff.eval xEval q j).toNat) 1)) ∧
      (a.isCopy = false → e.1.1 = t ∧
        ∃ pre lp? post, splitGroupItems2D g.items = some (pre, lp?, post) ∧
          e.2 = groupCtaPos2D (if S.explicitWarpSync then some t else none) t (cutThreadEnv cuts L cid t) M₀ pre lp? post a.sec k0 a.itemIdx (a.innerIdx?.map fun ii => (k1, ii)) a.actSub ∧
          ValidCtaSlot2D (if S.explicitWarpSync then some t else none) t (cutThreadEnv cuts L cid t) M₀ pre lp? post a.sec k0 a.itemIdx (a.innerIdx?.map fun ii => (k1, ii)) a.actSub) := by
  unfold checkNoSymGroups at hnoSym
  obtain ⟨hdynExtB, hallNoSym⟩ := Bool.and_eq_true_iff.mp hnoSym
  obtain ⟨hdynB, hextB⟩ := Bool.and_eq_true_iff.mp hdynExtB
  have hdyn : S.dynamicCopyWg = false := by cases h : S.dynamicCopyWg <;> simp_all
  have hext : S.usesExtEval = false := by cases h : S.usesExtEval <;> simp_all
  have hgNoSym : itemsNoBarSyncLd g.items = true := List.all_eq_true.mp hallNoSym g (List.mem_of_getElem? hgGet)
  obtain ⟨htLt, hfind⟩ := groups_find_of_disjoint hdisj hgGet htMem
  set env := cutThreadEnv cuts L cid t
  set warpTid? : Option Nat := if S.explicitWarpSync then some t else none
  set warpMode := groupWarpMode S.explicitWarpSync g.threads
  have hwarp : ∀ w, warpMode = some (some w) → warpTid? = some t ∧ t / 32 = w := by
    intro w hwm
    cases hew : S.explicitWarpSync with
    | false => simp [warpMode, groupWarpMode, hew] at hwm
    | true =>
      refine ⟨by simp [warpTid?, hew], ?_⟩
      simp only [warpMode, groupWarpMode, hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwm
      cases hhd : g.threads with
      | nil => rw [hhd] at htMem; cases htMem
      | cons t0 rest =>
        rw [hhd] at hwm htMem; simp only [List.head?_cons] at hwm
        by_cases hall : (t0 :: rest).all (· / 32 == t0 / 32) = true
        · rw [if_pos hall] at hwm; injection hwm with h1; injection h1 with h2; subst h2
          exact beq_iff_eq.mp (List.all_eq_true.mp hall t htMem)
        · rw [if_neg hall] at hwm; cases hwm
  have htid : env .tid = some (.int (t : ℤ)) := rfl
  have htmapsT : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2) := fun p hp => htmaps p hp
  have hatomsTopT : ∀ (jj : Nat) (its : List (Nat × Nat)),
      AtomsSound (iterListEnv env its) M₀ 0 q jj t atomsTop := fun jj its =>
    atomsSound_lift_ctaUniform_2d huniTop hatomsTop0 t jj its
  -- Helper: CTA thread entry in `allEvaluatedThreadsTagged`
  have hctaTh : (S.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? =
      some ((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1))) := by
    unfold DlfSummary.allEvaluatedThreadsTagged
    simp only [hdyn, hext, Bool.false_eq_true, ↓reduceIte, List.getElem?_toArray]
    set perTid := (List.range S.ntid).map fun u =>
      match S.groups.find? (fun g' => g'.threads.contains u) with
      | none => (([], []), [])
      | some g' =>
        let (raw, copies) :=
          if S.explicitWarpSync then
            DlfSummary.evalItemsTaggedOpt (some u) u (cutThreadEnv cuts L cid u) M₀ [] [] g'.items
          else
            DlfSummary.evalItemsTagged u (cutThreadEnv cuts L cid u) M₀ [] [] g'.items
        (DlfSummary.numberRawActsTagged raw, copies)
    have hlen : (perTid.map (·.1.1)).length = S.ntid := by simp [perTid]
    change (perTid.map (·.1.1) ++ perTid.flatMap (·.2))[t]? = _
    rw [List.getElem?_append_left (by rw [hlen]; exact htLt)]
    simp only [perTid, List.getElem?_map, List.getElem?_range htLt, Option.map_some, hfind]
    congr 1
    by_cases hew : S.explicitWarpSync = true
    · simp only [hew, ↓reduceIte, warpTid?]
      exact numberRawActsTagged_of_all_false_2d _ (evalItemsTaggedOpt_all_false_2d (some t) t _ M₀ 8 [] [] g.items hgNoSym)
    · have hewF : S.explicitWarpSync = false := Bool.eq_false_iff.mpr hew
      simp only [hewF, Bool.false_eq_true, ↓reduceIte, warpTid?, DlfSummary.evalItemsTaggedOpt_none]
      exact numberRawActsTagged_of_all_false_2d _ (by
        rw [← DlfSummary.evalItemsTaggedOpt_none]
        exact evalItemsTaggedOpt_all_false_2d none t _ M₀ 8 [] [] g.items hgNoSym)
  have hcopyMem : ∀ cp, cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).2 →
      ∃ tidCopy : Nat, (S.allEvaluatedThreadsTagged L cid M₀ cuts)[tidCopy]? = some cp := by
    intro cp hcp
    unfold DlfSummary.allEvaluatedThreadsTagged
    simp only [hdyn, hext, Bool.false_eq_true, ↓reduceIte]
    set perTid := (List.range S.ntid).map fun u =>
      match S.groups.find? (fun g' => g'.threads.contains u) with
      | none => (([], []), [])
      | some g' =>
        let (raw, copies) :=
          if S.explicitWarpSync then
            DlfSummary.evalItemsTaggedOpt (some u) u (cutThreadEnv cuts L cid u) M₀ [] [] g'.items
          else
            DlfSummary.evalItemsTagged u (cutThreadEnv cuts L cid u) M₀ [] [] g'.items
        (DlfSummary.numberRawActsTagged raw, copies)
    have hmemPer : cp ∈ perTid.flatMap (·.2) := by
      refine List.mem_flatMap.mpr ⟨((DlfSummary.numberRawActsTagged (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1),
          (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).2), ?_, hcp⟩
      refine List.mem_map.mpr ⟨t, List.mem_range.mpr htLt, ?_⟩
      simp only [hfind, env, warpTid?]
      by_cases hew : S.explicitWarpSync = true
      · simp [hew]
      · have hewF : S.explicitWarpSync = false := Bool.eq_false_iff.mpr hew
        simp [hewF, DlfSummary.evalItemsTaggedOpt_none]
    have hmemAll : cp ∈ perTid.map (·.1.1) ++ perTid.flatMap (·.2) := List.mem_append_right _ hmemPer
    obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem hmemAll
    refine ⟨idx, ?_⟩
    change (perTid.map (·.1.1) ++ perTid.flatMap (·.2)).toArray[idx]? = some cp
    rw [List.getElem?_toArray, List.getElem?_eq_getElem hlt, heq]
  -- Helper: package a CTA `SyncEv` from `(evalItemsTaggedOpt g.items).1[pos]? = some (tag, act, n, false)`
  have mkCtaEv : ∀ {pos : Nat} {tag : SyncActTag} {act : SyncAct} {n : ℤ},
      (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1[pos]? = some (tag, act, n, false) →
      ∃ e : SyncEv (S.numSyncThreads L cid M₀ cuts),
        e.1.1 = t ∧ e.2 = pos ∧
        S.eventTag? L cid M₀ cuts e = some tag ∧
        (S.syncModel L cid M₀ cuts).act e.1 e.2 = some act ∧
        (S.syncPlan L cid M₀ cuts).num e = n := by
    intro pos tag act n hpos
    have hstrip := S.allEvaluatedThreadsTagged_strip L cid M₀ cuts
    have htTagged : t < (S.allEvaluatedThreadsTagged L cid M₀ cuts).size :=
      (Array.getElem?_eq_some_iff.mp hctaTh).1
    have htNum : t < S.numSyncThreads L cid M₀ cuts := by
      unfold DlfSummary.numSyncThreads
      rw [← hstrip, Array.size_map]; exact htTagged
    have hallT : (S.allEvaluatedThreads L cid M₀ cuts)[t]? =
        some (((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1))).map (·.2)) := by
      rw [← hstrip, Array.getElem?_map, hctaTh]; rfl
    have hallE : (S.allEvaluatedThreads L cid M₀ cuts)[t]'htNum =
        ((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1))).map (·.2) := by
      have h1 := Array.getElem?_eq_getElem htNum (xs := S.allEvaluatedThreads L cid M₀ cuts)
      rw [hallT] at h1; exact (Option.some.inj h1).symm
    refine ⟨(⟨t, htNum⟩, pos), rfl, rfl, ?_, ?_, ?_⟩
    · unfold DlfSummary.eventTag?
      simp only [hctaTh, Option.bind_some, List.getElem?_map, hpos, Option.map_some]
    · unfold DlfSummary.syncModel SyncModel.act
      simp only [hallE, List.getElem?_map, hpos, Option.map_some]
    · unfold DlfSummary.syncPlan
      simp only [hallE, List.getElem?_map, hpos, Option.map_some, Option.getD_some]
  -- Helper: package a Copy `SyncEv` from `cp ∈ (evalItemsTaggedOpt g.items).2` and `cp[1]? = some (tag, act, n)`
  have mkCopyEv : ∀ {cp : List (SyncActTag × SyncAct × ℤ)} {tag : SyncActTag} {act : SyncAct} {n : ℤ},
      cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).2 →
      cp[1]? = some (tag, act, n) →
      ∃ e : SyncEv (S.numSyncThreads L cid M₀ cuts),
        S.eventTag? L cid M₀ cuts e = some tag ∧
        (S.syncModel L cid M₀ cuts).act e.1 e.2 = some act ∧
        (S.syncPlan L cid M₀ cuts).num e = n := by
    intro cp tag act n hcp h1
    obtain ⟨tc, htc⟩ := hcopyMem cp hcp
    have hstrip := S.allEvaluatedThreadsTagged_strip L cid M₀ cuts
    have htcTagged : tc < (S.allEvaluatedThreadsTagged L cid M₀ cuts).size :=
      (Array.getElem?_eq_some_iff.mp htc).1
    have htcNum : tc < S.numSyncThreads L cid M₀ cuts := by
      unfold DlfSummary.numSyncThreads
      rw [← hstrip, Array.size_map]; exact htcTagged
    have hallTc : (S.allEvaluatedThreads L cid M₀ cuts)[tc]? = some (cp.map (·.2)) := by
      rw [← hstrip, Array.getElem?_map, htc]; rfl
    have hallEc : (S.allEvaluatedThreads L cid M₀ cuts)[tc]'htcNum = cp.map (·.2) := by
      have h2 := Array.getElem?_eq_getElem htcNum (xs := S.allEvaluatedThreads L cid M₀ cuts)
      rw [hallTc] at h2; exact (Option.some.inj h2).symm
    refine ⟨(⟨tc, htcNum⟩, 1), ?_, ?_, ?_⟩
    · unfold DlfSummary.eventTag?; simp only [htc, Option.bind_some, h1, Option.map_some]
    · unfold DlfSummary.syncModel SyncModel.act
      simp only [hallEc, List.getElem?_map, h1, Option.map_some]
    · unfold DlfSummary.syncPlan
      simp only [hallEc, List.getElem?_map, h1, Option.map_some, Option.getD_some]
  -- Helper: turn `M.act e.1 e.2 = some act` into wait act / contribObj?
  have objOfAct : ∀ {e : SyncEv (S.numSyncThreads L cid M₀ cuts)} {act : SyncAct},
      a.isCopy = false →
      (S.syncModel L cid M₀ cuts).act e.1 e.2 = some act →
      (if a.isWait then
         (∃ p, act = .waitParity a.objId p) ∨
         ((a.objId % 5 = 1 ∨ a.objId % 5 = 4) ∧ act = .waitRound a.objId)
       else ∃ amt, act = .contrib a.objId amt) →
      (if a.isWait then
         a.isCopy = false ∧
         ((∃ p, (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitParity a.objId p)) ∨
          ((a.objId % 5 = 1 ∨ a.objId % 5 = 4) ∧ (S.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitRound a.objId)))
       else (S.syncModel L cid M₀ cuts).contribObj? e = some a.objId) := by
    intro e act hic hact hkind
    cases hw : a.isWait <;> simp only [hw, ↓reduceIte] at hkind ⊢
    · obtain ⟨amt, rfl⟩ := hkind
      simp [SyncModel.contribObj?, SyncModel.actAt, hact]
    · refine ⟨hic, ?_⟩
      rcases hkind with ⟨p, rfl⟩ | ⟨hmod, rfl⟩
      · exact Or.inl ⟨p, hact⟩
      · exact Or.inr ⟨hmod, hact⟩
  unfold checkAnchor2D at haChk
  rw [hgGet, hgmGet] at haChk; dsimp only at haChk
  unfold checkGroupLoopMeta2D at hgmChk
  cases hsp : splitGroupItems2D g.items with
  | none => rw [hsp] at haChk; cases haChk
  | some triple =>
    rcases triple with ⟨pre, lp?, post⟩
    rw [hsp] at haChk hgmChk; dsimp only at haChk hgmChk
    have hspI := evalItemsTaggedOpt_splitGroup2D warpTid? t env M₀ g.items pre post lp? hsp
    cases hsec : a.sec with
    | zero =>
      rw [hsec] at haChk
      simp only [Bool.and_eq_true] at haChk
      obtain ⟨⟨⟨hinN, haJ0⟩, haX0⟩, hpreChk⟩ := haChk
      have hinEq : a.innerIdx? = none := Option.isNone_iff_eq_none.mp hinN
      cases hget : pre[a.itemIdx]? with
      | none => rw [hget] at hpreChk; cases hpreChk
      | some it =>
        rw [hget] at hpreChk
        have hnil : iterListEnv env [] = env := by funext v; cases v <;> rfl
        have hss := checkSingleSyncOp2D_sound (env := env) (M₀ := M₀) (x := 0) (q := q) (j := 0) (t := t) (iters := [])
          hpreChk hwarp hD0 (by rw [hnil]; exact htid) (fun _ h => by cases h)
          (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 [])
        have haEval : a.numAff.eval 0 q j = a.numAff.eval 0 q 0 := by
          have : a.numAff.aJ = 0 := beq_iff_eq.mp haJ0
          simp [Aff3.eval, this]
        cases hic : a.isCopy with
        | false =>
          rw [hic] at hss; simp only [↓reduceIte] at hss
          cases hwg : a.wgId? with
          | some w =>
            rw [hwg] at hss
            obtain ⟨hnn, hsub⟩ := hss
            have hltIt : a.actSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [it]).1.length :=
              (List.getElem?_eq_some_iff.mp hsub).1
            have hpreG := getElem?_of_item_in_list_2d warpTid? t env M₀ [] [] pre hget hsub
            have hgG : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1[
                flatItemOffsetOpt warpTid? t env M₀ [] [] pre a.itemIdx + a.actSub]? =
                some ({ issuerTid := t, path := a.path, iters := [], isCopy := false, releasing := a.isWait },
                  (if a.isWait then .waitParity (wgObjId w (a.numAff.eval 0 q 0).toNat) 0
                   else .contrib (wgObjId w (a.numAff.eval 0 q 0).toNat) 1),
                  0, false) := by
              rw [hspI.1, List.getElem?_append_left (by
                have := (List.getElem?_eq_some_iff.mp hpreG).1; simp only [List.length_append]; omega),
                List.getElem?_append_left (List.getElem?_eq_some_iff.mp hpreG).1]
              simpa [hwg] using hpreG
            obtain ⟨e, he1, he2, htag, hact, hnum⟩ := mkCtaEv hgG
            refine ⟨e, ?_, ?_, ?_⟩
            · simpa [hsec, hic, hwg] using htag
            · simp only [hwg, hinEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, haEval]
              exact ⟨hnum, hnn, hact⟩
            · intro _; refine ⟨he1, pre, lp?, post, rfl, ?_, ?_⟩
              · simpa [hsec, groupCtaPos2D] using he2
              · simpa [hsec, ValidCtaSlot2D, hinEq] using ⟨it, hget, hltIt⟩
          | none =>
            rw [hwg] at hss
            obtain ⟨act, hsub, hkind⟩ := hss
            have hltIt : a.actSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [it]).1.length :=
              (List.getElem?_eq_some_iff.mp hsub).1
            have hpreG := getElem?_of_item_in_list_2d warpTid? t env M₀ [] [] pre hget hsub
            have hgG : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1[
                flatItemOffsetOpt warpTid? t env M₀ [] [] pre a.itemIdx + a.actSub]? =
                some ({ issuerTid := t, path := a.path, iters := [], isCopy := false }, act, a.numAff.eval 0 q 0, false) := by
              rw [hspI.1, List.getElem?_append_left (by
                have := (List.getElem?_eq_some_iff.mp hpreG).1; simp only [List.length_append]; omega),
                List.getElem?_append_left (List.getElem?_eq_some_iff.mp hpreG).1]
              simpa [hwg] using hpreG
            obtain ⟨e, he1, he2, htag, hact, hnum⟩ := mkCtaEv hgG
            refine ⟨e, ?_, ?_, ?_⟩
            · simpa [hsec, hic, hwg] using htag
            · simp only [hwg, hinEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, haEval]
              exact ⟨hnum, by simpa [hic] using objOfAct hic hact hkind⟩
            · intro _; refine ⟨he1, pre, lp?, post, rfl, ?_, ?_⟩
              · simpa [hsec, groupCtaPos2D] using he2
              · simpa [hsec, ValidCtaSlot2D, hinEq] using ⟨it, hget, hltIt⟩
        | true =>
          rw [hic] at hss; simp only [Bool.true_eq_false, ↓reduceIte] at hss
          obtain ⟨hwF, hwgN, cp, amt, hcpIt, hcp1⟩ := hss
          have hcpPre := copy_mem_of_item_in_list_2d warpTid? t env M₀ [] [] pre hget hcpIt
          have hcpG : cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).2 := by
            rw [hspI.2]; exact List.mem_append_left _ (List.mem_append_left _ hcpPre)
          obtain ⟨e, htag, hact, hnum⟩ := mkCopyEv hcpG hcp1
          refine ⟨e, ?_, ?_, fun h => by cases h⟩
          · simpa [hsec, hic] using htag
          · simp only [hwgN, hinEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, haEval]
            exact ⟨hnum, by simp [hwF, SyncModel.contribObj?, SyncModel.actAt, hact]⟩
    | succ s1 =>
      cases s1 with
      | zero =>
        -- `a.sec = 1` (outer loop, either direct body item or inside `.loop 1`)
        rw [hsec] at haChk
        cases hlp : lp? with
        | none => rw [hlp] at haChk; cases haChk
        | some lp =>
          rcases lp with ⟨placeL, gdL, trL, body⟩
          rw [hlp] at haChk hgmChk; dsimp only at haChk hgmChk
          -- Extract outer loop guard=1 and trips = outerTripsQ * q + outerTripsC from `hgmChk`
          have hnil : iterListEnv env [] = env := by funext v; cases v <;> rfl
          have houterMeta : evalInt env M₀ gdL = some 1 ∧
              evalInt env M₀ trL = some (gm.outerTripsQ * (q : ℤ) + gm.outerTripsC) := by
            cases hvg : evalSymVal D tmapVals none atomsTop fuel gdL with
            | none => rw [hvg] at hgmChk; cases hgmChk
            | some vg =>
              rw [hvg] at hgmChk; dsimp only at hgmChk
              cases hcg : vg.asConst? with
              | none => rw [hcg] at hgmChk; cases hgmChk
              | some cg =>
                rw [hcg] at hgmChk
                by_cases hcg1 : cg = 1
                · subst hcg1
                  simp only [Bool.and_eq_true] at hgmChk
                  obtain ⟨⟨⟨⟨hhasO, hplB⟩, huP⟩, htrChk⟩, _⟩ := hgmChk
                  obtain ⟨zg, hzgEv, hzgM⟩ := evalSymVal_sound hD0 (by rw [hnil]; exact htid) (fun _ h => by cases h)
                    (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 []) fuel gdL vg hvg
                  have hzg1 : zg = 1 := asConst?_matches_2d hcg hzgM; subst hzg1
                  rw [hnil] at hzgEv
                  cases hvt : evalSymVal D tmapVals none atomsTop fuel trL with
                  | none => rw [hvt] at htrChk; cases htrChk
                  | some vt =>
                    cases vt with
                    | aff eTr =>
                      rw [hvt] at htrChk; simp only [Bool.and_eq_true, beq_iff_eq] at htrChk
                      obtain ⟨⟨⟨heX, heJ⟩, heQ⟩, heC⟩ := htrChk
                      obtain ⟨zt, hztEv, hztM⟩ := evalSymVal_sound hD0 (by rw [hnil]; exact htid) (fun _ h => by cases h)
                        (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 []) fuel trL (.aff eTr) hvt
                      rw [hnil] at hztEv
                      have hztEq : zt = gm.outerTripsQ * (q : ℤ) + gm.outerTripsC := by
                        simp only [SymVal.Matches, Aff3.eval, heX, heJ, heQ, heC, zero_mul, zero_add] at hztM
                        omega
                      exact ⟨hzgEv, by rw [hztEq] at hztEv; exact hztEv⟩
                    | _ => rw [hvt] at htrChk; cases htrChk
                · have hnoO : gm.hasOuter = false := by
                    cases cg with
                    | ofNat n =>
                      cases n with
                      | zero =>
                        change (!gm.hasOuter && !gm.hasInner) = true at hgmChk
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgmChk; exact hgmChk.1
                      | succ m =>
                        cases m with
                        | zero => exact absurd rfl hcg1
                        | succ _ => cases hgmChk
                    | negSucc _ => cases hgmChk
                  have hhasOT : gm.hasOuter = true := by
                    simp only [Bool.and_eq_true] at haChk; exact haChk.1.1
                  rw [hnoO] at hhasOT; cases hhasOT
          obtain ⟨hgdLOk, htrLOk⟩ := houterMeta
          simp only [Bool.and_eq_true] at haChk
          obtain ⟨⟨hhasO, huP⟩, haBody⟩ := haChk
          have huPGe : gm.outerUnrollP ≥ 1 := decide_eq_true_eq.mp huP
          have hk0LtZ : ((gm.outerUnrollP * j + a.outerPhase : Nat) : ℤ) < gm.outerTripsQ * (q : ℤ) + gm.outerTripsC := by
            have := hjBound hsec; push_cast at this ⊢; exact this
          have hk0LtTr : gm.outerUnrollP * j + a.outerPhase < ((evalInt env M₀ trL).getD 0).toNat := by
            rw [htrLOk, Option.getD_some]
            have hnn : 0 ≤ gm.outerTripsQ * (q : ℤ) + gm.outerTripsC := by omega
            have htn : ((gm.outerTripsQ * (q : ℤ) + gm.outerTripsC).toNat : ℤ) = gm.outerTripsQ * (q : ℤ) + gm.outerTripsC :=
              Int.toNat_of_nonneg hnn
            omega
          set tQ : Nat := (gm.outerTripsQ.toNat + gm.outerUnrollP - 1) / gm.outerUnrollP
          set tC : ℤ := max 1 ((gm.outerTripsC + (gm.outerUnrollP : ℤ) - 1) / (gm.outerUnrollP : ℤ))
          set Dlp : AffDom := D.withLoop tQ tC
          have hDlpBound : ∀ j' : Nat, j' ≤ j → Dlp.Holds 0 q j' := fun j' hj' => by
            refine ⟨hD0.1, hD0.2.1, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1, ?_⟩
            dsimp only [Dlp, AffDom.withLoop]
            have hpPos : (0 : ℤ) < (gm.outerUnrollP : ℤ) := by omega
            have hqPos : (1 : ℤ) ≤ (q : ℤ) := by have := hD0.2.2.1; omega
            have hQt : gm.outerTripsQ.toNat ≤ gm.outerUnrollP * tQ := by
              have hdm := Nat.div_add_mod (gm.outerTripsQ.toNat + gm.outerUnrollP - 1) gm.outerUnrollP
              have hml := Nat.mod_lt (gm.outerTripsQ.toNat + gm.outerUnrollP - 1) (by omega : 0 < gm.outerUnrollP)
              dsimp only [tQ]; omega
            have hQle : gm.outerTripsQ * (q : ℤ) ≤ (gm.outerUnrollP : ℤ) * ((tQ : ℤ) * (q : ℤ)) := by
              have h1 : gm.outerTripsQ ≤ (gm.outerUnrollP : ℤ) * (tQ : ℤ) := by
                have := Int.self_le_toNat gm.outerTripsQ
                have hQtZ : (gm.outerTripsQ.toNat : ℤ) ≤ (gm.outerUnrollP : ℤ) * (tQ : ℤ) := by exact_mod_cast hQt
                omega
              nlinarith
            have hCle : gm.outerTripsC ≤ (gm.outerUnrollP : ℤ) * tC := by
              have hdm := Int.mul_ediv_add_emod (gm.outerTripsC + (gm.outerUnrollP : ℤ) - 1) (gm.outerUnrollP : ℤ)
              have hml := Int.emod_lt_of_pos (gm.outerTripsC + (gm.outerUnrollP : ℤ) - 1) hpPos
              have hcm : (gm.outerTripsC + (gm.outerUnrollP : ℤ) - 1) / (gm.outerUnrollP : ℤ) ≤ tC := le_max_right _ _
              nlinarith
            have hj'Le : (gm.outerUnrollP : ℤ) * (j' : ℤ) ≤ (gm.outerUnrollP : ℤ) * (j : ℤ) := by nlinarith
            have hlt : (gm.outerUnrollP : ℤ) * (j' : ℤ) < (gm.outerUnrollP : ℤ) * ((tQ : ℤ) * (q : ℤ) + tC) := by
              push_cast at hk0LtZ; nlinarith
            nlinarith
          have ⟨DlpX, ibX, jEval, aNum, haLoop, hDlpX, hiter0X, hnumEq⟩ :
              ∃ (DlpX : AffDom) (ibX : Option Aff3) (jEval : Nat) (aNum : Aff3),
                checkAnchorLoopAt tmapVals atomsTop sharedLoop fuel gm placeL body DlpX ibX { a with numAff := aNum } warpMode = true ∧
                DlpX.Holds 0 q jEval ∧
                (∀ (its : List (Nat × Nat)) (x' : ℤ), its.lookup 0 = some (gm.outerUnrollP * j + a.outerPhase) →
                  ∀ eI, ibX = some eI → (iterListEnv env its) (.iter 0) = some (.int (eI.eval x' q jEval))) ∧
                (∀ x' : ℤ, aNum.eval x' q jEval = a.numAff.eval x' q j) := by
            rcases Bool.or_eq_true_iff.mp haBody with hdirect | hsplit
            · exact ⟨Dlp, some ⟨0, 0, (gm.outerUnrollP : ℤ), (a.outerPhase : ℤ)⟩, j, a.numAff,
                by simpa using hdirect, hDlpBound j (Nat.le_refl j),
                fun its x' hlk0 eI heI => by
                  injection heI with hEq; subst hEq
                  simp only [iterListEnv, hlk0, Option.map_some, Aff3.eval]
                  congr 2; push_cast; ring,
                fun _ => rfl⟩
            · obtain ⟨hc0, hc1⟩ := Bool.and_eq_true_iff.mp hsplit
              cases j with
              | zero =>
                refine ⟨D.withLoop 0 1, some ⟨0, 0, 0, (a.outerPhase : ℤ)⟩, 0,
                  ⟨a.numAff.aX, a.numAff.aQ, 0, a.numAff.aC⟩, hc0, ?_, ?_, ?_⟩
                · refine ⟨hD0.1, hD0.2.1, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1, ?_⟩
                  dsimp only [AffDom.withLoop]; omega
                · intro its x' hlk0 eI heI
                  injection heI with hEq; subst hEq
                  simp only [iterListEnv, hlk0, Option.map_some, Aff3.eval]
                  congr 2; push_cast; ring
                · intro x'; simp [Aff3.eval]
              | succ j' =>
                rcases Bool.or_eq_true_iff.mp hc1 with hvac | hchk1
                · have ⟨hQ0, hgeC⟩ := decide_eq_true_eq.mp hvac
                  exfalso; rw [hQ0, zero_mul, zero_add] at hk0LtZ
                  push_cast at hk0LtZ
                  have : (gm.outerUnrollP : ℤ) * ((j' : ℤ) + 1) ≥ (gm.outerUnrollP : ℤ) := by nlinarith
                  omega
                · refine ⟨Dlp, some ⟨0, 0, (gm.outerUnrollP : ℤ), ((gm.outerUnrollP + a.outerPhase : Nat) : ℤ)⟩, j',
                    ⟨a.numAff.aX, a.numAff.aQ, a.numAff.aJ, a.numAff.aC + a.numAff.aJ⟩, hchk1,
                    hDlpBound j' (Nat.le_succ j'), ?_, ?_⟩
                  · intro its x' hlk0 eI heI
                    injection heI with hEq; subst hEq
                    simp only [iterListEnv, hlk0, Option.map_some, Aff3.eval]
                    congr 2; push_cast; ring
                  · intro x'; simp only [Aff3.eval]; push_cast; ring
          unfold checkAnchorLoopAt at haLoop
          cases hext : extendAtoms DlpX tmapVals ibX fuel atomsTop sharedLoop with
          | none => rw [hext] at haLoop; cases haLoop
          | some atomsLp =>
            rw [hext] at haLoop; dsimp only at haLoop
            have hatomsLp : ∀ (its : List (Nat × Nat)), its.lookup 0 = some (gm.outerUnrollP * j + a.outerPhase) →
                AtomsSound (iterListEnv env its) M₀ 0 q jEval t atomsLp := fun its hlk0 =>
              extendAtoms_sound hDlpX (by simp [iterListEnv, htid]) (hiter0X its 0 hlk0)
                (fun p hp => by simp [iterListEnv, htmapsT p hp]) sharedLoop atomsTop atomsLp (hatomsTopT jEval its) hext
            have hlpSplit := foldl_tagged_range_split_2d warpTid? t env M₀ [placeL] 0 [] body
              ((evalInt env M₀ trL).getD 0).toNat (gm.outerUnrollP * j + a.outerPhase) hk0LtTr
            have hlpEval : DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gdL trL (.const 1) body] =
                (List.range ((evalInt env M₀ trL).getD 0).toNat).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                  let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
                  (aAcc ++ bA, cAcc ++ bC) := by
              simp [DlfSummary.evalItemsTaggedOpt, hnil, hgdLOk]
            cases hin : a.innerIdx? with
            | none =>
              rw [hin] at haLoop; dsimp only at haLoop
              obtain ⟨haX0, hbodyChk⟩ := Bool.and_eq_true_iff.mp haLoop
              cases hget : body[a.itemIdx]? with
              | none => rw [hget] at hbodyChk; cases hbodyChk
              | some it =>
                rw [hget] at hbodyChk
                have hss := checkSingleSyncOp2D_sound (env := env) (M₀ := M₀) (x := 0) (q := q) (j := jEval) (t := t)
                  (iters := [(0, gm.outerUnrollP * j + a.outerPhase)])
                  hbodyChk hwarp hDlpX (by simp [iterListEnv, htid]) (hiter0X _ 0 (by simp))
                  (fun p hp => by simp [iterListEnv, htmapsT p hp]) (hatomsLp _ (by simp))
                dsimp only at hss; rw [hnumEq 0] at hss
                cases hic : a.isCopy with
                | false =>
                  rw [hic] at hss; simp only [↓reduceIte] at hss
                  have liftCta : ∀ {rel : Bool} {act : SyncAct} {n : ℤ},
                      (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] [it]).1[a.actSub]? =
                        some ({ issuerTid := t, path := a.path, iters := [(0, gm.outerUnrollP * j + a.outerPhase)], isCopy := false, releasing := rel }, act, n, false) →
                      ∃ e, e.1.1 = t ∧
                        e.2 = groupCtaPos2D warpTid? t env M₀ pre lp? post 1 (gm.outerUnrollP * j + a.outerPhase) a.itemIdx none a.actSub ∧
                        S.eventTag? L cid M₀ cuts e = some { issuerTid := t, path := a.path, iters := [(0, gm.outerUnrollP * j + a.outerPhase)], isCopy := false, releasing := rel } ∧
                        (S.syncModel L cid M₀ cuts).act e.1 e.2 = some act ∧
                        (S.syncPlan L cid M₀ cuts).num e = n ∧
                        a.actSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] [it]).1.length := by
                    intro rel act n hsub
                    have hltIt : a.actSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] [it]).1.length :=
                      (List.getElem?_eq_some_iff.mp hsub).1
                    have hbodyG := getElem?_of_item_in_list_2d warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] body hget hsub
                    have hlpG : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gdL trL (.const 1) body]).1[
                        ((List.range (gm.outerUnrollP * j + a.outerPhase)).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                          let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
                          (aAcc ++ bA, cAcc ++ bC)).1.length +
                        (flatItemOffsetOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] body a.itemIdx + a.actSub)]? =
                        some ({ issuerTid := t, path := a.path, iters := [(0, gm.outerUnrollP * j + a.outerPhase)], isCopy := false, releasing := rel }, act, n, false) := by
                      rw [hlpEval, hlpSplit.1]; exact getElem?_append_mid_2d _ _ _ _ hbodyG
                    have hgG : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1[
                        groupCtaPos2D warpTid? t env M₀ pre lp? post 1 (gm.outerUnrollP * j + a.outerPhase) a.itemIdx none a.actSub]? =
                        some ({ issuerTid := t, path := a.path, iters := [(0, gm.outerUnrollP * j + a.outerPhase)], isCopy := false, releasing := rel }, act, n, false) := by
                      have hpos : groupCtaPos2D warpTid? t env M₀ pre lp? post 1 (gm.outerUnrollP * j + a.outerPhase) a.itemIdx none a.actSub =
                          (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1.length +
                          (((List.range (gm.outerUnrollP * j + a.outerPhase)).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                            let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
                            (aAcc ++ bA, cAcc ++ bC)).1.length +
                           (flatItemOffsetOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] body a.itemIdx + a.actSub)) := by
                        simp only [groupCtaPos2D, hlp]; omega
                      rw [hpos, hspI.1, hlp]; exact getElem?_append_mid_2d _ _ _ _ hlpG
                    obtain ⟨e, he1, he2, htag, hact, hnum⟩ := mkCtaEv hgG
                    exact ⟨e, he1, he2, htag, hact, hnum, hltIt⟩
                  cases hwg : a.wgId? with
                  | some w =>
                    rw [hwg] at hss; obtain ⟨hnn, hsub⟩ := hss
                    obtain ⟨e, he1, he2, htag, hact, hnum, hltIt⟩ := liftCta hsub
                    refine ⟨e, ?_, ?_, ?_⟩
                    · simpa [hsec, hin, hic] using htag
                    · simp only [hwg, hin, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨hnum, hnn, hact⟩
                    · intro _; refine ⟨he1, pre, lp?, post, by rw [hlp], ?_, ?_⟩
                      · simpa [hsec, hin] using he2
                      · exact ⟨placeL, gdL, trL, body, it, hlp, hgdLOk, hk0LtTr, hget, by simpa [hin] using hltIt⟩
                  | none =>
                    rw [hwg] at hss; obtain ⟨act, hsub, hkind⟩ := hss
                    obtain ⟨e, he1, he2, htag, hact, hnum, hltIt⟩ := liftCta hsub
                    refine ⟨e, ?_, ?_, ?_⟩
                    · simpa [hsec, hin, hic] using htag
                    · simp only [hwg, hin, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨hnum, by simpa [hic] using objOfAct hic hact hkind⟩
                    · intro _; refine ⟨he1, pre, lp?, post, by rw [hlp], ?_, ?_⟩
                      · simpa [hsec, hin] using he2
                      · exact ⟨placeL, gdL, trL, body, it, hlp, hgdLOk, hk0LtTr, hget, by simpa [hin] using hltIt⟩
                | true =>
                  rw [hic] at hss; simp only [Bool.true_eq_false, ↓reduceIte] at hss
                  obtain ⟨hwF, hwgN, cp, amt, hcpIt, hcp1⟩ := hss
                  have hcpBody := copy_mem_of_item_in_list_2d warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] body hget hcpIt
                  have hcpLp : cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gdL trL (.const 1) body]).2 := by
                    rw [hlpEval, hlpSplit.2]; exact List.mem_append_left _ (List.mem_append_right _ hcpBody)
                  have hcpG : cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).2 := by
                    rw [hspI.2, hlp]; exact List.mem_append_left _ (List.mem_append_right _ hcpLp)
                  obtain ⟨e, htag, hact, hnum⟩ := mkCopyEv hcpG hcp1
                  refine ⟨e, ?_, ?_, fun h => by cases h⟩
                  · simpa [hsec, hin, hic] using htag
                  · simp only [hwgN, hin, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨hnum, by simp [hwF, SyncModel.contribObj?, SyncModel.actAt, hact]⟩
            | some inIdx =>
              rw [hin] at haLoop; dsimp only at haLoop
              simp only [Bool.and_eq_true] at haLoop
              obtain ⟨⟨⟨⟨⟨hhasIn, hidxEqB⟩, hinPGeB⟩, hk1MaxB⟩, hxfLp⟩, hinBodyChk⟩ := haLoop
              have hidxEq : a.itemIdx = gm.innerItemIdx := beq_iff_eq.mp hidxEqB
              have hk1MaxLt : a.innerP * a.innerXMax + a.innerPhase < gm.innerK := decide_eq_true_eq.mp hk1MaxB
              have hxLe : x ≤ a.innerXMax := hxBound (by simp [hin])
              have hk1LtK : a.innerP * x + a.innerPhase < gm.innerK := by
                have := Nat.mul_le_mul_left a.innerP hxLe; omega
              -- Extract inner loop from `body[gm.innerItemIdx]?` and `hgmChk`
              cases hgetInLp : body[gm.innerItemIdx]? with
              | none => rw [hgetInLp] at hinBodyChk; cases hinBodyChk
              | some itLp =>
                cases itLp with
                | op _ _ _ _ _ => rw [hgetInLp] at hinBodyChk; cases hinBodyChk
                | loop dIn siteIn placeIn gdIn trIn thIn innerBody =>
                  cases hdIn : dIn with
                  | zero => rw [hgetInLp, hdIn] at hinBodyChk; cases hinBodyChk
                  | succ dIn' =>
                    cases dIn' with
                    | succ _ => rw [hgetInLp, hdIn] at hinBodyChk; cases hinBodyChk
                    | zero =>
                      have hdIn1 : dIn = 1 := hdIn
                      simp only [hgetInLp, hdIn1] at hinBodyChk
                      cases hgetIn : innerBody[inIdx]? with
                      | none => rw [hgetIn] at hinBodyChk; cases hinBodyChk
                      | some itIn =>
                        rw [hgetIn] at hinBodyChk
                        -- Extract `gdIn = 1` and `trIn = gm.innerK` from `hgmChk`
                        have hinnerMeta : evalInt (iterListEnv env [(0, gm.outerUnrollP * j + a.outerPhase)]) M₀ gdIn = some 1 ∧
                            evalInt (iterListEnv env [(0, gm.outerUnrollP * j + a.outerPhase)]) M₀ trIn = some (gm.innerK : ℤ) := by
                          cases hvg : evalSymVal D tmapVals none atomsTop fuel gdL with
                          | none => rw [hvg] at hgmChk; cases hgmChk
                          | some vg =>
                            rw [hvg] at hgmChk; dsimp only at hgmChk
                            cases hcg : vg.asConst? with
                            | none => rw [hcg] at hgmChk; cases hgmChk
                            | some cg =>
                              rw [hcg] at hgmChk
                              have hcg1 : cg = 1 := by
                                cases cg with
                                | ofNat n =>
                                  cases n with
                                  | zero =>
                                    change (!gm.hasOuter && !gm.hasInner) = true at hgmChk
                                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgmChk
                                    rw [hhasIn] at hgmChk; simp at hgmChk
                                  | succ m =>
                                    cases m with
                                    | zero => rfl
                                    | succ _ => cases hgmChk
                                | negSucc _ => cases hgmChk
                              subst hcg1
                              have hInChk := (Bool.and_eq_true_iff.mp hgmChk).2
                              simp only [hhasIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgetInLp, hdIn1, Bool.and_eq_true] at hInChk
                              obtain ⟨⟨⟨_, _⟩, hgdInB⟩, htrInB⟩ := hInChk
                              constructor
                              · cases hvgi : evalSymVal D tmapVals none atomsTop fuel gdIn with
                                | none => rw [hvgi] at hgdInB; cases hgdInB
                                | some vgi =>
                                  rw [hvgi] at hgdInB; dsimp only at hgdInB
                                  cases hcgi : vgi.asConst? with
                                  | none => rw [hcgi] at hgdInB; cases hgdInB
                                  | some cgi =>
                                    rw [hcgi] at hgdInB
                                    have h1 : cgi = 1 := by simpa using hgdInB
                                    subst h1
                                    obtain ⟨zgi, hzgiEv, hzgiM⟩ := evalSymVal_sound hD0
                                      (by simp [iterListEnv, htid]) (fun _ h => by cases h)
                                      (fun p hp => by simp [iterListEnv, htmapsT p hp])
                                      (hatomsTopT 0 [(0, gm.outerUnrollP * j + a.outerPhase)]) fuel gdIn vgi hvgi
                                    have hz1 := asConst?_matches_2d hcgi hzgiM; subst hz1; exact hzgiEv
                              · cases hvti : evalSymVal D tmapVals none atomsTop fuel trIn with
                                | none => rw [hvti] at htrInB; cases htrInB
                                | some vti =>
                                  rw [hvti] at htrInB; dsimp only at htrInB
                                  cases hcti : vti.asConst? with
                                  | none => rw [hcti] at htrInB; cases htrInB
                                  | some cti =>
                                    rw [hcti] at htrInB
                                    have hkEq : cti = (gm.innerK : ℤ) := by simpa using htrInB
                                    subst hkEq
                                    obtain ⟨zti, hztiEv, hztiM⟩ := evalSymVal_sound hD0
                                      (by simp [iterListEnv, htid]) (fun _ h => by cases h)
                                      (fun p hp => by simp [iterListEnv, htmapsT p hp])
                                      (hatomsTopT 0 [(0, gm.outerUnrollP * j + a.outerPhase)]) fuel trIn vti hvti
                                    have hzk := asConst?_matches_2d hcti hztiM; subst hzk; exact hztiEv
                        obtain ⟨hgdInOk, htrInOk⟩ := hinnerMeta
                        have hk1LtTrIn : a.innerP * x + a.innerPhase <
                            ((evalInt (iterListEnv env [(0, gm.outerUnrollP * j + a.outerPhase)]) M₀ trIn).getD 0).toNat := by
                          rw [htrInOk, Option.getD_some]; simpa using hk1LtK
                        set Din : AffDom := { DlpX with xMax := (a.innerXMax : ℤ), sumMax := DlpX.sumMax + (a.innerXMax : ℤ) }
                        have hDin : Din.Holds (x : ℤ) q jEval := by
                          refine ⟨Int.natCast_nonneg x, Int.ofNat_le.mpr hxLe,
                            hDlpX.2.2.1, hDlpX.2.2.2.1, ?_, ?_, hDlpX.2.2.2.2.2.2⟩
                          · have := hDlpX.2.2.2.2.1; dsimp only [Din]; omega
                          · have := hDlpX.2.2.2.2.2.1; dsimp only [Din]; omega
                        set itsIn : List (Nat × Nat) := [(1, a.innerP * x + a.innerPhase), (0, gm.outerUnrollP * j + a.outerPhase)]
                        have hiter0In : ∀ eI, ibX = some eI →
                            (iterListEnv env itsIn) (.iter 0) = some (.int (eI.eval (x : ℤ) q jEval)) :=
                          hiter0X itsIn (x : ℤ) rfl
                        have hatomsIn : AtomsSound (iterListEnv env itsIn) M₀ (x : ℤ) q jEval t
                            ((.var (.iter 1), .aff ⟨if a.innerXMax == 0 then 0 else (a.innerP : ℤ), 0, 0, (a.innerPhase : ℤ)⟩) :: atomsLp) := by
                          intro p hp
                          rcases List.mem_cons.mp hp with rfl | hmem
                          · refine ⟨((a.innerP * x + a.innerPhase : Nat) : ℤ), ?_, ?_⟩
                            · simp [itsIn, evalInt, SymTerm.evalVal, iterListEnv]
                            · simp only [SymVal.Matches, Aff3.eval]
                              split_ifs with hxm0
                              · have hx0 : x = 0 := by have := beq_iff_eq.mp hxm0; omega
                                subst hx0; simp
                              · omega
                          · exact atomsSound_change_x hxfLp (hatomsLp itsIn rfl) p hmem
                        have hss := checkSingleSyncOp2D_sound (env := env) (M₀ := M₀) (x := (x : ℤ)) (q := q) (j := jEval) (t := t)
                          (iters := itsIn) hinBodyChk hwarp hDin (by simp [itsIn, iterListEnv, htid]) hiter0In
                          (fun p hp => by simp [itsIn, iterListEnv, htmapsT p hp]) hatomsIn
                        dsimp only at hss; rw [hnumEq (x : ℤ)] at hss
                        have hinLpSplit := foldl_tagged_range_split_2d warpTid? t env M₀ [placeL, placeIn] 1
                          [(0, gm.outerUnrollP * j + a.outerPhase)] innerBody
                          ((evalInt (iterListEnv env [(0, gm.outerUnrollP * j + a.outerPhase)]) M₀ trIn).getD 0).toNat
                          (a.innerP * x + a.innerPhase) hk1LtTrIn
                        have hinLpEval : DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)]
                            [.loop 1 siteIn placeIn gdIn trIn thIn innerBody] =
                            (List.range ((evalInt (iterListEnv env [(0, gm.outerUnrollP * j + a.outerPhase)]) M₀ trIn).getD 0).toNat).foldl
                              (init := ([], [])) fun (aAcc, cAcc) i =>
                                let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn]
                                  [(1, i), (0, gm.outerUnrollP * j + a.outerPhase)] innerBody
                                (aAcc ++ bA, cAcc ++ bC) := by
                          simp [DlfSummary.evalItemsTaggedOpt, hgdInOk]
                        cases hic : a.isCopy with
                        | false =>
                          rw [hic] at hss; simp only [↓reduceIte] at hss
                          have liftCtaIn : ∀ {rel : Bool} {act : SyncAct} {n : ℤ},
                              (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] itsIn [itIn]).1[a.actSub]? =
                                some ({ issuerTid := t, path := a.path, iters := itsIn, isCopy := false, releasing := rel }, act, n, false) →
                              ∃ e, e.1.1 = t ∧
                                e.2 = groupCtaPos2D warpTid? t env M₀ pre lp? post 1 (gm.outerUnrollP * j + a.outerPhase)
                                  a.itemIdx (some (a.innerP * x + a.innerPhase, inIdx)) a.actSub ∧
                                S.eventTag? L cid M₀ cuts e = some { issuerTid := t, path := a.path, iters := itsIn, isCopy := false, releasing := rel } ∧
                                (S.syncModel L cid M₀ cuts).act e.1 e.2 = some act ∧
                                (S.syncPlan L cid M₀ cuts).num e = n ∧
                                a.actSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] itsIn [itIn]).1.length := by
                            intro rel act n hsub
                            have hltIn : a.actSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] itsIn [itIn]).1.length :=
                              (List.getElem?_eq_some_iff.mp hsub).1
                            have hinB := getElem?_of_item_in_list_2d warpTid? t env M₀ [placeL, placeIn] itsIn innerBody hgetIn hsub
                            have hinLpG : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)]
                                [.loop 1 siteIn placeIn gdIn trIn thIn innerBody]).1[
                                ((List.range (a.innerP * x + a.innerPhase)).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                                  let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn]
                                    [(1, i), (0, gm.outerUnrollP * j + a.outerPhase)] innerBody
                                  (aAcc ++ bA, cAcc ++ bC)).1.length +
                                (flatItemOffsetOpt warpTid? t env M₀ [placeL, placeIn] itsIn innerBody inIdx + a.actSub)]? =
                                some ({ issuerTid := t, path := a.path, iters := itsIn, isCopy := false, releasing := rel }, act, n, false) := by
                              rw [hinLpEval, hinLpSplit.1]; exact getElem?_append_mid_2d _ _ _ _ hinB
                            have hbodyG := getElem?_of_item_in_list_2d warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)]
                              body (hdIn1 ▸ hidxEq ▸ hgetInLp) hinLpG
                            have hlpG : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gdL trL (.const 1) body]).1[
                                ((List.range (gm.outerUnrollP * j + a.outerPhase)).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                                  let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
                                  (aAcc ++ bA, cAcc ++ bC)).1.length +
                                (flatItemOffsetOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] body a.itemIdx +
                                 (((List.range (a.innerP * x + a.innerPhase)).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                                   let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn]
                                     [(1, i), (0, gm.outerUnrollP * j + a.outerPhase)] innerBody
                                   (aAcc ++ bA, cAcc ++ bC)).1.length +
                                  (flatItemOffsetOpt warpTid? t env M₀ [placeL, placeIn] itsIn innerBody inIdx + a.actSub)))]? =
                                some ({ issuerTid := t, path := a.path, iters := itsIn, isCopy := false, releasing := rel }, act, n, false) := by
                              rw [hlpEval, hlpSplit.1]; exact getElem?_append_mid_2d _ _ _ _ hbodyG
                            have hgG : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1[
                                groupCtaPos2D warpTid? t env M₀ pre lp? post 1 (gm.outerUnrollP * j + a.outerPhase)
                                  a.itemIdx (some (a.innerP * x + a.innerPhase, inIdx)) a.actSub]? =
                                some ({ issuerTid := t, path := a.path, iters := itsIn, isCopy := false, releasing := rel }, act, n, false) := by
                              have hpos : groupCtaPos2D warpTid? t env M₀ pre lp? post 1 (gm.outerUnrollP * j + a.outerPhase)
                                  a.itemIdx (some (a.innerP * x + a.innerPhase, inIdx)) a.actSub =
                                  (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1.length +
                                  (((List.range (gm.outerUnrollP * j + a.outerPhase)).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                                    let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, i)] body
                                    (aAcc ++ bA, cAcc ++ bC)).1.length +
                                   (flatItemOffsetOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)] body a.itemIdx +
                                    (((List.range (a.innerP * x + a.innerPhase)).foldl (init := ([], [])) fun (aAcc, cAcc) i =>
                                      let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn]
                                        [(1, i), (0, gm.outerUnrollP * j + a.outerPhase)] innerBody
                                      (aAcc ++ bA, cAcc ++ bC)).1.length +
                                     (flatItemOffsetOpt warpTid? t env M₀ [placeL, placeIn] itsIn innerBody inIdx + a.actSub)))) := by
                                simp only [groupCtaPos2D, hlp, hidxEq, hgetInLp, hdIn, itsIn]; omega
                              rw [hpos, hspI.1, hlp]; exact getElem?_append_mid_2d _ _ _ _ hlpG
                            obtain ⟨e, he1, he2, htag, hact, hnum⟩ := mkCtaEv hgG
                            exact ⟨e, he1, he2, htag, hact, hnum, hltIn⟩
                          cases hwg : a.wgId? with
                          | some w =>
                            rw [hwg] at hss; obtain ⟨hnn, hsub⟩ := hss
                            obtain ⟨e, he1, he2, htag, hact, hnum, hltIn⟩ := liftCtaIn hsub
                            refine ⟨e, ?_, ?_, ?_⟩
                            · simpa [hsec, hin, hic, itsIn] using htag
                            · simp only [hwg, hin, Option.isSome_some, ↓reduceIte]
                              exact ⟨hnum, hnn, hact⟩
                            · intro _; refine ⟨he1, pre, lp?, post, by rw [hlp], ?_, ?_⟩
                              · simpa [hsec, hin] using he2
                              · refine ⟨placeL, gdL, trL, body, _, hlp, hgdLOk, hk0LtTr, hidxEq ▸ hgetInLp, ?_⟩
                                simp only [hin, Option.map_some]
                                exact ⟨siteIn, placeIn, gdIn, trIn, thIn, innerBody, itIn, hdIn ▸ rfl, hgdInOk, hk1LtTrIn, hgetIn, hltIn⟩
                          | none =>
                            rw [hwg] at hss; obtain ⟨act, hsub, hkind⟩ := hss
                            obtain ⟨e, he1, he2, htag, hact, hnum, hltIn⟩ := liftCtaIn hsub
                            refine ⟨e, ?_, ?_, ?_⟩
                            · simpa [hsec, hin, hic, itsIn] using htag
                            · simp only [hwg, hin, Option.isSome_some, ↓reduceIte]
                              exact ⟨hnum, by simpa [hic] using objOfAct hic hact hkind⟩
                            · intro _; refine ⟨he1, pre, lp?, post, by rw [hlp], ?_, ?_⟩
                              · simpa [hsec, hin] using he2
                              · refine ⟨placeL, gdL, trL, body, _, hlp, hgdLOk, hk0LtTr, hidxEq ▸ hgetInLp, ?_⟩
                                simp only [hin, Option.map_some]
                                exact ⟨siteIn, placeIn, gdIn, trIn, thIn, innerBody, itIn, hdIn ▸ rfl, hgdInOk, hk1LtTrIn, hgetIn, hltIn⟩
                        | true =>
                          rw [hic] at hss; simp only [Bool.true_eq_false, ↓reduceIte] at hss
                          obtain ⟨hwF, hwgN, cp, amt, hcpIt, hcp1⟩ := hss
                          have hcpInB := copy_mem_of_item_in_list_2d warpTid? t env M₀ [placeL, placeIn] itsIn innerBody hgetIn hcpIt
                          have hcpInLp : cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)]
                              [.loop 1 siteIn placeIn gdIn trIn thIn innerBody]).2 := by
                            rw [hinLpEval, hinLpSplit.2]; exact List.mem_append_left _ (List.mem_append_right _ hcpInB)
                          have hcpBody := copy_mem_of_item_in_list_2d warpTid? t env M₀ [placeL] [(0, gm.outerUnrollP * j + a.outerPhase)]
                            body (hdIn1 ▸ hidxEq ▸ hgetInLp) hcpInLp
                          have hcpLp : cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gdL trL (.const 1) body]).2 := by
                            rw [hlpEval, hlpSplit.2]; exact List.mem_append_left _ (List.mem_append_right _ hcpBody)
                          have hcpG : cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).2 := by
                            rw [hspI.2, hlp]; exact List.mem_append_left _ (List.mem_append_right _ hcpLp)
                          obtain ⟨e, htag, hact, hnum⟩ := mkCopyEv hcpG hcp1
                          refine ⟨e, ?_, ?_, fun h => by cases h⟩
                          · simpa [hsec, hin, hic, itsIn] using htag
                          · simp only [hwgN, hin, Option.isSome_some, ↓reduceIte]
                            exact ⟨hnum, by simp [hwF, SyncModel.contribObj?, SyncModel.actAt, hact]⟩
      | succ s2 =>
        cases s2 with
        | succ _ => rw [hsec] at haChk; cases haChk
        | zero =>
          -- `a.sec = 2` (post)
          rw [hsec] at haChk
          simp only [Bool.and_eq_true] at haChk
          obtain ⟨⟨⟨hinN, haJ0⟩, haX0⟩, hpostChk⟩ := haChk
          have hinEq : a.innerIdx? = none := Option.isNone_iff_eq_none.mp hinN
          cases hget : post[a.itemIdx]? with
          | none => rw [hget] at hpostChk; cases hpostChk
          | some it =>
            rw [hget] at hpostChk
            have hnil : iterListEnv env [] = env := by funext v; cases v <;> rfl
            have hss := checkSingleSyncOp2D_sound (env := env) (M₀ := M₀) (x := 0) (q := q) (j := 0) (t := t) (iters := [])
              hpostChk hwarp hD0 (by rw [hnil]; exact htid) (fun _ h => by cases h)
              (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 [])
            have haEval : a.numAff.eval 0 q j = a.numAff.eval 0 q 0 := by
              have : a.numAff.aJ = 0 := beq_iff_eq.mp haJ0; simp [Aff3.eval, this]
            cases hic : a.isCopy with
            | false =>
              rw [hic] at hss; simp only [↓reduceIte] at hss
              have liftPost : ∀ {rel : Bool} {act : SyncAct} {n : ℤ},
                  (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [it]).1[a.actSub]? =
                    some ({ issuerTid := t, path := a.path, iters := [], isCopy := false, releasing := rel }, act, n, false) →
                  ∃ e, e.1.1 = t ∧
                    e.2 = groupCtaPos2D warpTid? t env M₀ pre lp? post 2 (gm.outerUnrollP * j + a.outerPhase) a.itemIdx none a.actSub ∧
                    S.eventTag? L cid M₀ cuts e = some { issuerTid := t, path := a.path, iters := [], isCopy := false, releasing := rel } ∧
                    (S.syncModel L cid M₀ cuts).act e.1 e.2 = some act ∧
                    (S.syncPlan L cid M₀ cuts).num e = n ∧
                    a.actSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [it]).1.length := by
                intro rel act n hsub
                have hltIt : a.actSub < (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [it]).1.length :=
                  (List.getElem?_eq_some_iff.mp hsub).1
                have hpostG := getElem?_of_item_in_list_2d warpTid? t env M₀ [] [] post hget hsub
                have hgG : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1[
                    groupCtaPos2D warpTid? t env M₀ pre lp? post 2 (gm.outerUnrollP * j + a.outerPhase) a.itemIdx none a.actSub]? =
                    some ({ issuerTid := t, path := a.path, iters := [], isCopy := false, releasing := rel }, act, n, false) := by
                  have hpos : ∀ lpX, groupCtaPos2D warpTid? t env M₀ pre lpX post 2 (gm.outerUnrollP * j + a.outerPhase) a.itemIdx none a.actSub =
                      ((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1 ++
                        (match lpX with
                         | none => ([], [])
                         | some (placeL, gd, tr, body) =>
                           DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 0 placeL gd tr (.const 1) body]).1).length +
                      (flatItemOffsetOpt warpTid? t env M₀ [] [] post a.itemIdx + a.actSub) := fun lpX => by
                    cases lpX <;> simp [groupCtaPos2D, List.length_append] <;> omega
                  rw [hpos lp?, hspI.1, List.getElem?_append_right (Nat.le_add_right _ _)]
                  simpa [Nat.add_sub_cancel_left] using hpostG
                obtain ⟨e, he1, he2, htag, hact, hnum⟩ := mkCtaEv hgG
                exact ⟨e, he1, he2, htag, hact, hnum, hltIt⟩
              cases hwg : a.wgId? with
              | some w =>
                rw [hwg] at hss; obtain ⟨hnn, hsub⟩ := hss
                obtain ⟨e, he1, he2, htag, hact, hnum, hltIt⟩ := liftPost hsub
                refine ⟨e, ?_, ?_, ?_⟩
                · simpa [hsec, hic] using htag
                · simp only [hinEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, haEval]
                  exact ⟨hnum, hnn, hact⟩
                · intro _; refine ⟨he1, pre, lp?, post, rfl, ?_, ?_⟩
                  · simpa [hsec, hinEq] using he2
                  · simpa [hsec, ValidCtaSlot2D, hinEq] using ⟨it, hget, hltIt⟩
              | none =>
                rw [hwg] at hss; obtain ⟨act, hsub, hkind⟩ := hss
                obtain ⟨e, he1, he2, htag, hact, hnum, hltIt⟩ := liftPost hsub
                refine ⟨e, ?_, ?_, ?_⟩
                · simpa [hsec, hic] using htag
                · simp only [hinEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, haEval]
                  exact ⟨hnum, by simpa [hic] using objOfAct hic hact hkind⟩
                · intro _; refine ⟨he1, pre, lp?, post, rfl, ?_, ?_⟩
                  · simpa [hsec, hinEq] using he2
                  · simpa [hsec, ValidCtaSlot2D, hinEq] using ⟨it, hget, hltIt⟩
            | true =>
              rw [hic] at hss; simp only [Bool.true_eq_false, ↓reduceIte] at hss
              obtain ⟨hwF, hwgN, cp, amt, hcpIt, hcp1⟩ := hss
              have hcpPost := copy_mem_of_item_in_list_2d warpTid? t env M₀ [] [] post hget hcpIt
              have hcpG : cp ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).2 := by
                rw [hspI.2]; exact List.mem_append_right _ hcpPost
              obtain ⟨e, htag, hact, hnum⟩ := mkCopyEv hcpG hcp1
              refine ⟨e, ?_, ?_, fun h => by cases h⟩
              · simpa [hsec, hic] using htag
              · simp only [hwgN, hinEq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, haEval]
                exact ⟨hnum, by simp [hwF, SyncModel.contribObj?, SyncModel.actAt, hact]⟩

/-! ### Decidable 2D `RoundPrev` Verifier for `barSyncAt`/`barSyncNum`/`warpSyncNum` (`PipeDrf2D`) -/

private def isWaitRoundOp2D (warpMode : Option (Option Nat)) (objId : Nat) : SyncOpSym → Bool
  | .barSyncAt id _ | .barSyncNum id _ => barObjId id == objId
  | .warpSyncNum idx _ =>
    match warpMode with
    | some (some w) => warpObjId w idx == objId
    | _ => false
  | _ => false

private def RawRoundPrev2D (o : Nat) (xs : List (SyncActTag × SyncAct × ℤ × Bool)) : Prop :=
  ∀ (i : Nat) (p : SyncActTag × SyncAct × ℤ × Bool), xs[i]? = some p → p.2.1 = .waitRound o →
    p.2.2.1 ≤ 0 ∨ ∃ i' < i, ∃ (p' : SyncActTag × SyncAct × ℤ × Bool),
      xs[i']? = some p' ∧ p'.2.1 = .waitRound o ∧ p.2.2.1 ≤ p'.2.2.1 + 1

private def RawCoveredUpTo2D (o : Nat) (xs : List (SyncActTag × SyncAct × ℤ × Bool)) (z : ℤ) : Prop :=
  z ≤ 0 ∨ ∃ i < xs.length, ∃ (p : SyncActTag × SyncAct × ℤ × Bool),
    xs[i]? = some p ∧ p.2.1 = .waitRound o ∧ z ≤ p.2.2.1 + 1

private theorem rawCoveredUpTo2D_append_left {o : Nat} {xs ys : List (SyncActTag × SyncAct × ℤ × Bool)} {z : ℤ}
    (h : RawCoveredUpTo2D o xs z) : RawCoveredUpTo2D o (xs ++ ys) z := by
  rcases h with hle | ⟨i, hilt, p, hget, hact, hz⟩
  · exact Or.inl hle
  · right; refine ⟨i, by simp; omega, p, ?_, hact, hz⟩
    rw [List.getElem?_append_left hilt]; exact hget

private theorem rawRoundPrev2D_append_noWait {o : Nat} {xs ys : List (SyncActTag × SyncAct × ℤ × Bool)}
    (hxs : RawRoundPrev2D o xs)
    (hno : ∀ (j : Nat) (p : SyncActTag × SyncAct × ℤ × Bool), ys[j]? = some p → p.2.1 ≠ .waitRound o) :
    RawRoundPrev2D o (xs ++ ys) := by
  intro i p hget hact
  by_cases hilt : i < xs.length
  · rw [List.getElem?_append_left hilt] at hget
    rcases hxs i p hget hact with h0 | ⟨i', hi', p', hget', hact', hle⟩
    · exact Or.inl h0
    · right; exact ⟨i', hi', p', by rw [List.getElem?_append_left (by omega)]; exact hget', hact', hle⟩
  · rw [List.getElem?_append_right (by omega)] at hget
    exact absurd hact (hno (i - xs.length) p hget)

private theorem rawRoundPrev2D_append_sync {o : Nat} {xs : List (SyncActTag × SyncAct × ℤ × Bool)}
    {tag : SyncActTag} {a : Nat} {n z : ℤ}
    (hxs : RawRoundPrev2D o xs) (hcov : RawCoveredUpTo2D o xs z) (hn : n ≤ z) :
    RawRoundPrev2D o (xs ++ [(tag, .contrib o a, n, false), (tag, .waitRound o, n, false)]) ∧
    RawCoveredUpTo2D o (xs ++ [(tag, .contrib o a, n, false), (tag, .waitRound o, n, false)]) (n + 1) := by
  constructor
  · intro i p hget hact
    by_cases hilt : i < xs.length
    · rw [List.getElem?_append_left hilt] at hget
      rcases hxs i p hget hact with h0 | ⟨i', hi', p', hget', hact', hle⟩
      · exact Or.inl h0
      · right; exact ⟨i', hi', p', by rw [List.getElem?_append_left (by omega)]; exact hget', hact', hle⟩
    · rw [List.getElem?_append_right (by omega)] at hget
      have hd : i - xs.length = 0 ∨ i - xs.length = 1 := by
        have hlt := (List.getElem?_eq_some_iff.mp hget).1; simp at hlt; omega
      rcases hd with h0 | h1
      · rw [h0] at hget; simp at hget; subst hget; simp at hact
      · rw [h1] at hget; simp at hget; subst hget
        rcases hcov with hz0 | ⟨i', hi', p', hget', hact', hle⟩
        · left; dsimp only; omega
        · right; refine ⟨i', by omega, p', ?_, hact', by dsimp only; omega⟩
          rw [List.getElem?_append_left hi']; exact hget'
  · right
    refine ⟨xs.length + 1, by simp, (tag, .waitRound o, n, false), ?_, rfl, le_refl _⟩
    rw [List.getElem?_append_right (by omega)]
    have hsub : xs.length + 1 - xs.length = 1 := by omega
    rw [hsub]; rfl

private theorem rawRoundPrev2D_append_sync_le0 {o : Nat} {xs : List (SyncActTag × SyncAct × ℤ × Bool)}
    {tag : SyncActTag} {a : Nat} {n : ℤ}
    (hxs : RawRoundPrev2D o xs) (hn : n ≤ 0) :
    RawRoundPrev2D o (xs ++ [(tag, .contrib o a, n, false), (tag, .waitRound o, n, false)]) := by
  intro i p hget hact
  by_cases hilt : i < xs.length
  · rw [List.getElem?_append_left hilt] at hget
    rcases hxs i p hget hact with h0 | ⟨i', hi', p', hget', hact', hle⟩
    · exact Or.inl h0
    · right; exact ⟨i', hi', p', by rw [List.getElem?_append_left (by omega)]; exact hget', hact', hle⟩
  · rw [List.getElem?_append_right (by omega)] at hget
    have hd : i - xs.length = 0 ∨ i - xs.length = 1 := by
      have hlt := (List.getElem?_eq_some_iff.mp hget).1; simp at hlt; omega
    rcases hd with h0 | h1
    · rw [h0] at hget; simp at hget; subst hget; simp at hact
    · rw [h1] at hget; simp at hget; subst hget; exact Or.inl hn

private theorem evalItemOpt_noWaitRound2D_of_false
    {warpTid? : Option Nat} {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pathPfx : List Nat} {iters : List (Nat × Nat)}
    {site place : Nat} {gd : SymTerm} {op : SyncOpSym} {numTerm : SymTerm}
    {warpMode : Option (Option Nat)} {d objId : Nat}
    (hmod : objId % 5 = 1 ∨ objId % 5 = 4)
    (hwm4 : objId % 5 = 4 → ∃ w, warpMode = some (some w))
    (hwarp : ∀ w, warpMode = some (some w) → warpTid? = some t ∧ t / 32 = w)
    (hns : itemsNoBarSyncLdDepth (d + 1) [.op site place gd op numTerm] = true)
    (hnb : isWaitRoundOp2D warpMode objId op = false) :
    ∀ (j : Nat) (p : SyncActTag × SyncAct × ℤ × Bool),
      (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1[j]? = some p →
      p.2.1 ≠ .waitRound objId := by
  intro j p hget
  have hp : p ∈ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1 :=
    List.mem_of_getElem? hget
  unfold DlfSummary.evalItemsTaggedOpt at hp
  dsimp only at hp
  split at hp
  · simp [DlfSummary.evalItemsTaggedOpt] at hp
  · cases op with
    | barSync _ _ => simp [itemsNoBarSyncLdDepth] at hns
    | barSyncAt id _ =>
      have hne : barObjId id ≠ objId := by simp [isWaitRoundOp2D] at hnb; exact hnb
      simp only [DlfSummary.evalItemsTaggedOpt, List.append_nil, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp
      · intro heq; injection heq with ho; exact hne ho
    | barSyncNum id _ =>
      have hne : barObjId id ≠ objId := by simp [isWaitRoundOp2D] at hnb; exact hnb
      simp only [DlfSummary.evalItemsTaggedOpt, List.append_nil, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp
      · intro heq; injection heq with ho; exact hne ho
    | warpSyncNum idx _ =>
      cases hwt : warpTid? with
      | none =>
        rw [hwt] at hp
        simp [DlfSummary.evalItemsTaggedOpt] at hp
      | some wt =>
        rw [hwt] at hp
        simp only [DlfSummary.evalItemsTaggedOpt, List.append_nil, List.map_cons, List.map_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp
        · intro heq; injection heq with ho
          rcases hmod with hm1 | hm4
          · have : warpObjId (wt / 32) idx % 5 = 4 := by unfold warpObjId; omega
            omega
          · obtain ⟨w, hwm⟩ := hwm4 hm4
            obtain ⟨hwtEq, hdiv⟩ := hwarp w hwm
            rw [hwt] at hwtEq; injection hwtEq with hwtT; subst hwtT
            rw [hdiv] at ho
            have hne : warpObjId w idx ≠ objId := by simp [isWaitRoundOp2D, hwm] at hnb; exact hnb
            exact hne ho
    | _ =>
      simp only [DlfSummary.evalItemsTaggedOpt, List.append_nil, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      all_goals (subst hp; simp)

private def checkFlatItemsRoundPrev2D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (iterBind? : Option Aff3) (atoms : List (SymTerm × SymVal)) (fuel : Nat)
    (warpMode : Option (Option Nat)) (objId : Nat) (xAllow : Bool) :
    Aff3 → List SyncItemSummary → Option Aff3
  | cur, [] => some cur
  | cur, it :: rest =>
    match it with
    | .loop .. => none
    | .op _ _ gd op numTerm =>
      if !isWaitRoundOp2D warpMode objId op then
        checkFlatItemsRoundPrev2D D tmapVals iterBind? atoms fuel warpMode objId xAllow cur rest
      else
        let chkLe0 :=
          match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
          | some (.aff e) =>
            if e.aX == 0 && e.aQ == 0 && e.aJ == 0 && decide (e.aC ≤ 0) then
              checkFlatItemsRoundPrev2D D tmapVals iterBind? atoms fuel warpMode objId xAllow cur rest
            else none
          | _ => none
        match evalSymVal D tmapVals iterBind? atoms fuel gd with
        | some vg =>
          match vg.asConst? with
          | some 0 => checkFlatItemsRoundPrev2D D tmapVals iterBind? atoms fuel warpMode objId xAllow cur rest
          | some 1 =>
            match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
            | some (.aff e) =>
              if e.aX == cur.aX && (if !xAllow then e.aX == 0 else true) &&
                 e.aQ == cur.aQ && e.aJ == cur.aJ && decide (e.aC ≤ cur.aC) then
                checkFlatItemsRoundPrev2D D tmapVals iterBind? atoms fuel warpMode objId xAllow ⟨e.aX, e.aQ, e.aJ, e.aC + 1⟩ rest
              else none
            | _ => none
          | _ => chkLe0
        | none => chkLe0

private theorem checkFlatItemsRoundPrev2D_sound
    {D : AffDom} {tmapVals : List (Nat × ℤ)} {iterBind? : Option Aff3}
    {atoms : List (SymTerm × SymVal)} {fuel d objId : Nat}
    {warpMode : Option (Option Nat)} {xAllow : Bool}
    {warpTid? : Option Nat} {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {pathPfx : List Nat}
    {x : ℤ} {q j : Nat} {iters : List (Nat × Nat)}
    (hmod : objId % 5 = 1 ∨ objId % 5 = 4)
    (hwm4 : objId % 5 = 4 → ∃ w, warpMode = some (some w))
    (hwarp : ∀ w, warpMode = some (some w) → warpTid? = some t ∧ t / 32 = w)
    (hD : D.Holds x q j)
    (htid : (iterListEnv env iters) .tid = some (.int (t : ℤ)))
    (hiter : ∀ eI, iterBind? = some eI → (iterListEnv env iters) (.iter 0) = some (.int (eI.eval x q j)))
    (htmaps : ∀ p ∈ tmapVals, (iterListEnv env iters) (.tmapBytes p.1) = some (.int p.2))
    (hatoms : AtomsSound (iterListEnv env iters) M₀ x q j t atoms) :
    ∀ (items : List SyncItemSummary) (acc : List (SyncActTag × SyncAct × ℤ × Bool)) (cur curEnd : Aff3),
      itemsNoBarSyncLdDepth (d + 1) items = true →
      (xAllow = false → cur.aX = 0) →
      RawRoundPrev2D objId acc →
      RawCoveredUpTo2D objId acc (cur.eval x q j) →
      checkFlatItemsRoundPrev2D D tmapVals iterBind? atoms fuel warpMode objId xAllow cur items = some curEnd →
      (xAllow = false → curEnd.aX = 0) ∧
      RawRoundPrev2D objId (acc ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters items).1) ∧
      RawCoveredUpTo2D objId (acc ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters items).1) (curEnd.eval x q j) := by
  intro items
  induction items with
  | nil =>
    intro acc cur curEnd _ hcurX hrp hcov hchk
    unfold checkFlatItemsRoundPrev2D at hchk
    injection hchk with hEq; subst hEq
    simpa [DlfSummary.evalItemsTaggedOpt] using ⟨hcurX, hrp, hcov⟩
  | cons it rest ih =>
    intro acc cur curEnd hns hcurX hrp hcov hchk
    have hconsEq : it :: rest = [it] ++ rest := rfl
    rw [hconsEq, evalItemsTaggedOpt_append_2d, ← List.append_assoc]
    have hns1 : itemsNoBarSyncLdDepth (d + 1) [it] = true ∧ itemsNoBarSyncLdDepth (d + 1) rest = true := by
      simp only [itemsNoBarSyncLdDepth, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hns ⊢
      exact hns
    unfold checkFlatItemsRoundPrev2D at hchk
    cases it with
    | loop _ _ _ _ _ _ _ => cases hchk
    | op site place gd op numTerm =>
      dsimp only at hchk
      by_cases hnb : isWaitRoundOp2D warpMode objId op = false
      · rw [hnb] at hchk; simp only [Bool.not_false, ↓reduceIte] at hchk
        have hrp1 := rawRoundPrev2D_append_noWait hrp
          (evalItemOpt_noWaitRound2D_of_false (warpTid? := warpTid?) (t := t) (env := env) (M₀ := M₀)
            (pathPfx := pathPfx) (iters := iters) hmod hwm4 hwarp hns1.1 hnb)
        have hcov1 := rawCoveredUpTo2D_append_left
          (ys := (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1) hcov
        exact ih _ cur curEnd hns1.2 hcurX hrp1 hcov1 hchk
      · have hbt : isWaitRoundOp2D warpMode objId op = true := Bool.eq_true_of_not_eq_false hnb
        rw [hbt] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        have hsyncEq : ∀ (z : ℤ), evalInt (iterListEnv env iters) M₀ gd = some 1 →
            evalInt (iterListEnv env iters) M₀ numTerm = some z →
            ∃ tag : SyncActTag,
              (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1 =
                [(tag, .contrib objId 1, z, false), (tag, .waitRound objId, z, false)] := by
          intro z hgd1 hnEv
          cases op with
          | barSyncAt id _ =>
            have hoEq : barObjId id = objId := beq_iff_eq.mp (by simpa [isWaitRoundOp2D] using hbt)
            rw [← hoEq]
            refine ⟨{ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := true }, ?_⟩
            simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgd1, hnEv]
          | barSyncNum id _ =>
            have hoEq : barObjId id = objId := beq_iff_eq.mp (by simpa [isWaitRoundOp2D] using hbt)
            rw [← hoEq]
            refine ⟨{ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := true }, ?_⟩
            simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hgd1, hnEv]
          | warpSyncNum idx _ =>
            cases hwm : warpMode with
            | none => simp [isWaitRoundOp2D, hwm] at hbt
            | some mw =>
              cases mw with
              | none => simp [isWaitRoundOp2D, hwm] at hbt
              | some w =>
                have hoEq : warpObjId w idx = objId := beq_iff_eq.mp (by simpa [isWaitRoundOp2D, hwm] using hbt)
                obtain ⟨hwt, hdiv⟩ := hwarp w hwm
                rw [← hoEq]
                refine ⟨{ issuerTid := t, path := pathPfx ++ [place], iters, isCopy := false, releasing := true }, ?_⟩
                simp [DlfSummary.evalItemsTaggedOpt, SyncOpSym.ctaReleasing, hwt, hdiv, hgd1, hnEv]
          | _ => simp [isWaitRoundOp2D] at hbt
        have hle0Case : (match evalSymVal D tmapVals iterBind? atoms fuel numTerm with
            | some (.aff e) =>
              if e.aX == 0 && e.aQ == 0 && e.aJ == 0 && decide (e.aC ≤ 0) then
                checkFlatItemsRoundPrev2D D tmapVals iterBind? atoms fuel warpMode objId xAllow cur rest
              else none
            | _ => none) = some curEnd →
            (xAllow = false → curEnd.aX = 0) ∧
            RawRoundPrev2D objId (acc ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1 ++
              (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters rest).1) ∧
            RawCoveredUpTo2D objId (acc ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1 ++
              (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters rest).1) (curEnd.eval x q j) := by
          intro hc0
          cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
          | none => rw [hvn] at hc0; cases hc0
          | some vn =>
            cases vn with
            | aff e =>
              rw [hvn] at hc0; dsimp only at hc0
              by_cases hcond : (e.aX == 0 && e.aQ == 0 && e.aJ == 0 && decide (e.aC ≤ 0)) = true
              · rw [if_pos hcond] at hc0
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                obtain ⟨⟨⟨heX, heQ⟩, heJ⟩, heC⟩ := hcond
                obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff e) hvn
                have hznLe : zn ≤ 0 := by
                  have : zn = e.eval x q j := hnM
                  simp only [Aff3.eval, heX, heQ, heJ, zero_mul, zero_add] at this; omega
                have hrp1 : RawRoundPrev2D objId (acc ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1) := by
                  by_cases hgd1 : evalInt (iterListEnv env iters) M₀ gd = some 1
                  · obtain ⟨tag, heq⟩ := hsyncEq zn hgd1 hnEv
                    rw [heq]; exact rawRoundPrev2D_append_sync_le0 hrp hznLe
                  · have hne : (evalInt (iterListEnv env iters) M₀ gd != some 1) = true := bne_iff_ne.mpr hgd1
                    have hemp : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1 = [] := by
                      simp [DlfSummary.evalItemsTaggedOpt, hne]
                    rw [hemp, List.append_nil]; exact hrp
                exact ih _ cur curEnd hns1.2 hcurX hrp1 (rawCoveredUpTo2D_append_left hcov) hc0
              · rw [if_neg hcond] at hc0; cases hc0
            | _ => rw [hvn] at hc0; cases hc0
        cases hvg : evalSymVal D tmapVals iterBind? atoms fuel gd with
        | none => rw [hvg] at hchk; exact hle0Case hchk
        | some vg =>
          rw [hvg] at hchk; dsimp only at hchk
          cases hcg : vg.asConst? with
          | none => rw [hcg] at hchk; exact hle0Case hchk
          | some cg =>
            rw [hcg] at hchk
            cases cg with
            | negSucc _ => exact hle0Case hchk
            | ofNat n =>
              cases n with
              | zero =>
                obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel gd vg hvg
                have hzg0 : zg = 0 := asConst?_matches_2d hcg hgM; subst hzg0
                have hemp : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ pathPfx iters [.op site place gd op numTerm]).1 = [] := by
                  simp [DlfSummary.evalItemsTaggedOpt, hgEv]
                rw [hemp, List.append_nil]
                exact ih acc cur curEnd hns1.2 hcurX hrp hcov hchk
              | succ m =>
                cases m with
                | zero =>
                  obtain ⟨zg, hgEv, hgM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel gd vg hvg
                  have hzg1 : zg = 1 := asConst?_matches_2d hcg hgM; subst hzg1
                  cases hvn : evalSymVal D tmapVals iterBind? atoms fuel numTerm with
                  | none => rw [hvn] at hchk; cases hchk
                  | some vn =>
                    cases vn with
                    | aff e =>
                      rw [hvn] at hchk; dsimp only at hchk
                      by_cases hcond : (e.aX == cur.aX && (if !xAllow then e.aX == 0 else true) &&
                          e.aQ == cur.aQ && e.aJ == cur.aJ && decide (e.aC ≤ cur.aC)) = true
                      · rw [if_pos hcond] at hchk
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        obtain ⟨⟨⟨⟨heX, heX0⟩, heQ⟩, heJ⟩, heC⟩ := hcond
                        obtain ⟨zn, hnEv, hnM⟩ := evalSymVal_sound hD htid hiter htmaps hatoms fuel numTerm (.aff e) hvn
                        have hzn : zn = e.eval x q j := hnM
                        have hle : zn ≤ cur.eval x q j := by
                          rw [hzn]; unfold Aff3.eval; rw [heX, heQ, heJ]; omega
                        obtain ⟨tag, hEq1⟩ := hsyncEq zn hgEv hnEv
                        rw [hEq1]
                        obtain ⟨hrp1, hcov1⟩ := rawRoundPrev2D_append_sync hrp hcov hle
                        have hcov1' : RawCoveredUpTo2D objId
                            (acc ++ [(tag, .contrib objId 1, zn, false), (tag, .waitRound objId, zn, false)])
                            ((⟨e.aX, e.aQ, e.aJ, e.aC + 1⟩ : Aff3).eval x q j) := by
                          have hzn1 : (⟨e.aX, e.aQ, e.aJ, e.aC + 1⟩ : Aff3).eval x q j = zn + 1 := by
                            rw [hzn]; unfold Aff3.eval; ring
                          rw [hzn1]; exact hcov1
                        have hnextX : xAllow = false → e.aX = 0 := fun hf => by
                          rw [hf] at heX0; exact beq_iff_eq.mp (by simpa using heX0)
                        exact ih _ ⟨e.aX, e.aQ, e.aJ, e.aC + 1⟩ curEnd hns1.2 hnextX hrp1 hcov1' hchk
                      · rw [if_neg hcond] at hchk; cases hchk
                    | _ => rw [hvn] at hchk; cases hchk
                | succ _ => exact hle0Case hchk

private def countActiveFlatOps2D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (iterBind? : Option Aff3) (atoms : List (SymTerm × SymVal)) (fuel : Nat)
    (warpMode : Option (Option Nat)) (objId : Nat) : List SyncItemSummary → Nat
  | [] => 0
  | it :: rest =>
    let here := match it with
      | .op _ _ gd op _ =>
        if isWaitRoundOp2D warpMode objId op then
          match evalSymVal D tmapVals iterBind? atoms fuel gd with
          | some vg => if vg.asConst? == some 0 then 0 else 1
          | none => 1
        else 0
      | .loop .. => 0
    here + countActiveFlatOps2D D tmapVals iterBind? atoms fuel warpMode objId rest

private def countActiveOuterOps2D (Dlp : AffDom) (tmapVals : List (Nat × ℤ))
    (ib : Option Aff3) (atomsLp : List (SymTerm × SymVal)) (fuel : Nat)
    (gm : GroupLoopMeta2D) (warpMode : Option (Option Nat)) (objId : Nat) : List SyncItemSummary → Nat
  | [] => 0
  | it :: rest =>
    let here := match it with
      | .op _ _ gd op _ =>
        if isWaitRoundOp2D warpMode objId op then
          match evalSymVal Dlp tmapVals ib atomsLp fuel gd with
          | some vg => if vg.asConst? == some 0 then 0 else 1
          | none => 1
        else 0
      | .loop 1 _ _ _ _ _ innerBody =>
        if gm.hasInner && gm.innerK > 0 then
          (List.range gm.innerK).foldl (init := 0) fun acc k1 =>
            let atomsIn := (.var (.iter 1), .aff (Aff3.const (k1 : ℤ))) :: atomsLp
            acc + countActiveFlatOps2D Dlp tmapVals ib atomsIn fuel warpMode objId innerBody
        else 0
      | .loop .. => 0
    here + countActiveOuterOps2D Dlp tmapVals ib atomsLp fuel gm warpMode objId rest

private def checkInnerUnrolledRoundPrev2D (Dlp : AffDom) (tmapVals : List (Nat × ℤ))
    (ib : Option Aff3) (atomsLp : List (SymTerm × SymVal)) (fuel : Nat)
    (warpMode : Option (Option Nat)) (objId : Nat) (innerBody : List SyncItemSummary) :
    Nat → Aff3 → Option Aff3
  | 0, cur => some cur
  | k + 1, cur =>
    match checkInnerUnrolledRoundPrev2D Dlp tmapVals ib atomsLp fuel warpMode objId innerBody k cur with
    | none => none
    | some curK =>
      let atomsK := (.var (.iter 1), .aff (Aff3.const (k : ℤ))) :: atomsLp
      checkFlatItemsRoundPrev2D Dlp tmapVals ib atomsK fuel warpMode objId false curK innerBody

private def checkOuterBodyRoundPrev2D (Dlp : AffDom) (tmapVals : List (Nat × ℤ))
    (ib : Option Aff3) (atomsLp : List (SymTerm × SymVal)) (fuel : Nat)
    (gm : GroupLoopMeta2D) (warpMode : Option (Option Nat)) (objId : Nat) :
    Nat → Aff3 → List SyncItemSummary → Option Aff3
  | _, cur, [] => some cur
  | idx, cur, it :: rest =>
    match it with
    | .op _ _ _ _ _ =>
      match checkFlatItemsRoundPrev2D Dlp tmapVals ib atomsLp fuel warpMode objId false cur [it] with
      | none => none
      | some cur' => checkOuterBodyRoundPrev2D Dlp tmapVals ib atomsLp fuel gm warpMode objId (idx + 1) cur' rest
    | .loop 1 _ _ _ _ _ innerBody =>
      if gm.hasInner && idx == gm.innerItemIdx && cur.aX == 0 && gm.innerK > 0 then
        match checkInnerUnrolledRoundPrev2D Dlp tmapVals ib atomsLp fuel warpMode objId innerBody gm.innerK cur with
        | none => none
        | some curAfter =>
          checkOuterBodyRoundPrev2D Dlp tmapVals ib atomsLp fuel gm warpMode objId (idx + 1) curAfter rest
      else none
    | .loop .. => none

private theorem checkOuterBodyRoundPrev2D_sound
    {D Dlp : AffDom} {tmapVals : List (Nat × ℤ)} {ib : Option Aff3}
    {atomsTop atomsLp : List (SymTerm × SymVal)} {fuel d objId : Nat}
    {gm : GroupLoopMeta2D} {warpMode : Option (Option Nat)}
    {warpTid? : Option Nat} {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {placeL : Nat} {q j : Nat} {bodyFull : List SyncItemSummary}
    (hmod : objId % 5 = 1 ∨ objId % 5 = 4)
    (hwm4 : objId % 5 = 4 → ∃ w, warpMode = some (some w))
    (hwarp : ∀ w, warpMode = some (some w) → warpTid? = some t ∧ t / 32 = w)
    (hDlp : Dlp.Holds 0 q j)
    (htid : env .tid = some (.int (t : ℤ)))
    (hiter : ∀ (its : List (Nat × Nat)) (x' : ℤ), its.lookup 0 = some j →
      ∀ eI, ib = some eI → (iterListEnv env its) (.iter 0) = some (.int (eI.eval x' q j)))
    (htmaps : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2))
    (hatomsLp : ∀ (its : List (Nat × Nat)), its.lookup 0 = some j →
      AtomsSound (iterListEnv env its) M₀ 0 q j t atomsLp)
    (hinnerMeta : gm.hasInner = true →
      ∀ siteIn placeIn gdIn trIn thIn innerBody,
        bodyFull[gm.innerItemIdx]? = some (.loop 1 siteIn placeIn gdIn trIn thIn innerBody) →
        evalInt (iterListEnv env [(0, j)]) M₀ gdIn = some 1 ∧
        evalInt (iterListEnv env [(0, j)]) M₀ trIn = some (gm.innerK : ℤ)) :
    ∀ (idx : Nat) (items : List SyncItemSummary) (acc : List (SyncActTag × SyncAct × ℤ × Bool)) (cur curEnd : Aff3),
      (∀ k, items[k]? = bodyFull[idx + k]?) →
      itemsNoBarSyncLdDepth (d + 2) items = true →
      cur.aX = 0 →
      RawRoundPrev2D objId acc →
      RawCoveredUpTo2D objId acc (cur.eval 0 q j) →
      checkOuterBodyRoundPrev2D Dlp tmapVals ib atomsLp fuel gm warpMode objId idx cur items = some curEnd →
      curEnd.aX = 0 ∧
      RawRoundPrev2D objId (acc ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, j)] items).1) ∧
      RawCoveredUpTo2D objId (acc ++ (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, j)] items).1) (curEnd.eval 0 q j) := by
  intro idx items
  induction items generalizing idx with
  | nil =>
    intro acc cur curEnd _ _ hcurX hrp hcov hchk
    unfold checkOuterBodyRoundPrev2D at hchk
    injection hchk with hEq; subst hEq
    simpa [DlfSummary.evalItemsTaggedOpt] using ⟨hcurX, hrp, hcov⟩
  | cons it rest ih =>
    intro acc cur curEnd hslice hns hcurX hrp hcov hchk
    have hconsEq : it :: rest = [it] ++ rest := rfl
    rw [hconsEq, evalItemsTaggedOpt_append_2d, ← List.append_assoc]
    have hsliceRest : ∀ k, rest[k]? = bodyFull[(idx + 1) + k]? := fun k => by
      have := hslice (k + 1); simp only [List.getElem?_cons_succ] at this
      rwa [show idx + (k + 1) = (idx + 1) + k by omega] at this
    have hnsSplit : itemsNoBarSyncLdDepth (d + 2) [it] = true ∧ itemsNoBarSyncLdDepth (d + 2) rest = true := by
      simp only [itemsNoBarSyncLdDepth, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hns ⊢
      exact hns
    unfold checkOuterBodyRoundPrev2D at hchk
    cases it with
    | op site place gd op numTerm =>
      dsimp only at hchk
      cases h1 : checkFlatItemsRoundPrev2D Dlp tmapVals ib atomsLp fuel warpMode objId false cur [.op site place gd op numTerm] with
      | none => rw [h1] at hchk; cases hchk
      | some cur' =>
        rw [h1] at hchk; dsimp only at hchk
        have hstep := checkFlatItemsRoundPrev2D_sound (d := d + 1) (pathPfx := [placeL]) (iters := [(0, j)])
          hmod hwm4 hwarp hDlp (by simp [iterListEnv, htid]) (hiter [(0, j)] 0 rfl)
          (fun p hp => by simp [iterListEnv, htmaps p hp]) (hatomsLp [(0, j)] rfl)
          [.op site place gd op numTerm] acc cur cur' hnsSplit.1 (fun _ => hcurX) hrp hcov h1
        exact ih (idx + 1) _ cur' curEnd hsliceRest hnsSplit.2 (hstep.1 rfl) hstep.2.1 hstep.2.2 hchk
    | loop depth siteIn placeIn gdIn trIn thIn innerBody =>
      cases depth with
      | zero => simp at hchk
      | succ d' =>
        cases d' with
        | succ _ => simp at hchk
        | zero =>
          simp only [Nat.zero_add] at hchk
          cases hpre : (gm.hasInner && idx == gm.innerItemIdx && cur.aX == 0 && gm.innerK > 0) with
          | false => simp [hpre] at hchk
          | true =>
            simp only [hpre, ↓reduceIte] at hchk
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
            obtain ⟨⟨⟨hhasIn, hidxEq⟩, _⟩, _⟩ := hpre
            have hbodyAt : bodyFull[gm.innerItemIdx]? = some (.loop 1 siteIn placeIn gdIn trIn thIn innerBody) := by
              have h0 := hslice 0; simp only [List.getElem?_cons_zero, Nat.add_zero] at h0
              rw [← hidxEq, ← h0]
            obtain ⟨hgdInOk, htrInOk⟩ := hinnerMeta hhasIn siteIn placeIn gdIn trIn thIn innerBody hbodyAt
            have hinNs : itemsNoBarSyncLdDepth (d + 1) innerBody = true := by
              simpa [itemsNoBarSyncLdDepth] using hnsSplit.1
            cases hinChk : checkInnerUnrolledRoundPrev2D Dlp tmapVals ib atomsLp fuel warpMode objId innerBody gm.innerK cur with
            | none => rw [hinChk] at hchk; cases hchk
            | some curAfter =>
              rw [hinChk] at hchk; dsimp only at hchk
              have hinLoopEv : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, j)]
                  [.loop 1 siteIn placeIn gdIn trIn thIn innerBody]).1 =
                  ((List.range gm.innerK).foldl (init := ([], [])) fun (aAcc, cAcc) k1 =>
                    let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, k1), (0, j)] innerBody
                    (aAcc ++ bA, cAcc ++ bC)).1 := by
                simp [DlfSummary.evalItemsTaggedOpt, hgdInOk, htrInOk]
              have hinInd : ∀ (n : Nat) (curN : Aff3),
                  checkInnerUnrolledRoundPrev2D Dlp tmapVals ib atomsLp fuel warpMode objId innerBody n cur = some curN →
                  curN.aX = 0 ∧
                  RawRoundPrev2D objId (acc ++ ((List.range n).foldl (init := ([], [])) fun (aAcc, cAcc) k1 =>
                    let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, k1), (0, j)] innerBody
                    (aAcc ++ bA, cAcc ++ bC)).1) ∧
                  RawCoveredUpTo2D objId (acc ++ ((List.range n).foldl (init := ([], [])) fun (aAcc, cAcc) k1 =>
                    let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL, placeIn] [(1, k1), (0, j)] innerBody
                    (aAcc ++ bA, cAcc ++ bC)).1) (curN.eval 0 q j) := by
                intro n
                induction n with
                | zero =>
                  intro curN h0
                  unfold checkInnerUnrolledRoundPrev2D at h0
                  injection h0 with hEq; subst hEq
                  simpa using ⟨hcurX, hrp, hcov⟩
                | succ n' ihn =>
                  intro curN hsn
                  unfold checkInnerUnrolledRoundPrev2D at hsn
                  cases hprev : checkInnerUnrolledRoundPrev2D Dlp tmapVals ib atomsLp fuel warpMode objId innerBody n' cur with
                  | none => rw [hprev] at hsn; cases hsn
                  | some curK =>
                    rw [hprev] at hsn; dsimp only at hsn
                    obtain ⟨hcurKX, hrp', hcov'⟩ := ihn curK hprev
                    set itsIn : List (Nat × Nat) := [(1, n'), (0, j)]
                    set atomsK := (.var (.iter 1), .aff (Aff3.const (n' : ℤ))) :: atomsLp
                    have hatomsKS : AtomsSound (iterListEnv env itsIn) M₀ 0 q j t atomsK := by
                      intro p hp
                      rcases List.mem_cons.mp hp with rfl | hmem
                      · exact ⟨(n' : ℤ), by simp [itsIn, evalInt, SymTerm.evalVal, iterListEnv], by simp [SymVal.Matches, Aff3.eval, Aff3.const]⟩
                      · exact hatomsLp itsIn rfl p hmem
                    have hstepIn := checkFlatItemsRoundPrev2D_sound (d := d) (pathPfx := [placeL, placeIn]) (iters := itsIn)
                      hmod hwm4 hwarp hDlp (by simp [itsIn, iterListEnv, htid]) (hiter itsIn 0 rfl)
                      (fun p hp => by simp [itsIn, iterListEnv, htmaps p hp]) hatomsKS
                      innerBody _ curK curN hinNs (fun _ => hcurKX) hrp' hcov' hsn
                    dsimp only
                    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                    dsimp only
                    rw [← List.append_assoc]
                    exact ⟨hstepIn.1 rfl, hstepIn.2.1, hstepIn.2.2⟩
              obtain ⟨hcurAfterX, hrpIn, hcovIn⟩ := hinInd gm.innerK curAfter hinChk
              rw [hinLoopEv]
              exact ih (idx + 1) _ curAfter curEnd hsliceRest hnsSplit.2 hcurAfterX hrpIn hcovIn hchk

private def isWarpNone : Option (Option Nat) → Bool
  | some (some _) => false
  | _ => true

private def checkGroupRoundPrev2D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (g : SyncGroupSummary) (gm : GroupLoopMeta2D) (warpMode : Option (Option Nat)) (objId : Nat) : Bool :=
  if objId % 5 == 4 && isWarpNone warpMode then false
  else
    match splitGroupItems2D g.items with
    | none => false
    | some (pre, lp?, post) =>
      match checkFlatItemsRoundPrev2D D tmapVals none atomsTop fuel warpMode objId false (Aff3.const 0) pre with
      | none => false
      | some curPre =>
        if curPre.aX != 0 || curPre.aJ != 0 then false
        else
          let curAfter? : Option Aff3 :=
            match lp? with
            | none => some curPre
            | some (_, _, _, body) =>
              if !gm.hasOuter then some curPre
              else if decide (0 ≤ gm.outerTripsQ) then
                let Dlp := D.withLoop gm.outerTripsQ.toNat gm.outerTripsC
                let ib := some (⟨0, 0, 1, 0⟩ : Aff3)
                match extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
                | none => none
                | some atomsLp =>
                  let mOut := countActiveOuterOps2D Dlp tmapVals ib atomsLp fuel gm warpMode objId body
                  let cur0 : Aff3 := ⟨0, curPre.aQ, (mOut : ℤ), curPre.aC⟩
                  match checkOuterBodyRoundPrev2D Dlp tmapVals ib atomsLp fuel gm warpMode objId 0 cur0 body with
                  | none => none
                  | some curEnd =>
                    if curEnd == ⟨0, curPre.aQ, (mOut : ℤ), curPre.aC + (mOut : ℤ)⟩ then
                      if decide (0 ≤ gm.outerTripsQ + gm.outerTripsC) then
                        some ⟨0, curPre.aQ + (mOut : ℤ) * gm.outerTripsQ, 0, curPre.aC + (mOut : ℤ) * gm.outerTripsC⟩
                      else some curPre
                    else none
              else none
          match curAfter? with
          | none => false
          | some curAfter =>
            (checkFlatItemsRoundPrev2D D tmapVals none atomsTop fuel warpMode objId false curAfter post).isSome

private theorem checkGroupRoundPrev2D_sound
    {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {g : SyncGroupSummary} {gm : GroupLoopMeta2D} {gi objId : Nat}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q t : Nat}
    (hnoSym : checkNoSymGroups S = true)
    (hdisj : checkGroupsDisjoint S = true)
    (hD0 : D.Holds 0 q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 atomsTop)
    (hgGet : S.groups[gi]? = some g)
    (hgmChk : checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm = true)
    (hmod : objId % 5 = 1 ∨ objId % 5 = 4)
    (hchk : checkGroupRoundPrev2D D tmapVals atomsTop sharedLoop fuel g gm (groupWarpMode S.explicitWarpSync g.threads) objId = true)
    (htMem : t ∈ g.threads)
    (htNum : t < S.numSyncThreads L cid M₀ cuts) :
    (S.syncModel L cid M₀ cuts).RoundPrev (S.syncPlan L cid M₀ cuts) objId ⟨t, htNum⟩ := by
  unfold checkNoSymGroups at hnoSym
  obtain ⟨hdynExtB, hallNoSym⟩ := Bool.and_eq_true_iff.mp hnoSym
  obtain ⟨hdynB, hextB⟩ := Bool.and_eq_true_iff.mp hdynExtB
  have hdyn : S.dynamicCopyWg = false := by cases h : S.dynamicCopyWg <;> simp_all
  have hext : S.usesExtEval = false := by cases h : S.usesExtEval <;> simp_all
  have hgNoSym : itemsNoBarSyncLd g.items = true := List.all_eq_true.mp hallNoSym g (List.mem_of_getElem? hgGet)
  obtain ⟨htLt, hfind⟩ := groups_find_of_disjoint hdisj hgGet htMem
  set env := cutThreadEnv cuts L cid t
  set warpTid? : Option Nat := if S.explicitWarpSync then some t else none
  set warpMode := groupWarpMode S.explicitWarpSync g.threads
  have hwarp : ∀ w, warpMode = some (some w) → warpTid? = some t ∧ t / 32 = w := by
    intro w hwm
    cases hew : S.explicitWarpSync with
    | false => simp [warpMode, groupWarpMode, hew] at hwm
    | true =>
      refine ⟨by simp [warpTid?, hew], ?_⟩
      simp only [warpMode, groupWarpMode, hew, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwm
      cases hhd : g.threads with
      | nil => rw [hhd] at htMem; cases htMem
      | cons t0 rest =>
        rw [hhd] at hwm htMem; simp only [List.head?_cons] at hwm
        by_cases hall : (t0 :: rest).all (· / 32 == t0 / 32) = true
        · rw [if_pos hall] at hwm; injection hwm with h1; injection h1 with h2; subst h2
          exact beq_iff_eq.mp (List.all_eq_true.mp hall t htMem)
        · rw [if_neg hall] at hwm; cases hwm
  have htid : env .tid = some (.int (t : ℤ)) := rfl
  have htmapsT : ∀ p ∈ tmapVals, env (.tmapBytes p.1) = some (.int p.2) := fun p hp => htmaps p hp
  have hatomsTopT : ∀ (jj : Nat) (its : List (Nat × Nat)),
      AtomsSound (iterListEnv env its) M₀ 0 q jj t atomsTop := fun jj its =>
    atomsSound_lift_ctaUniform_2d huniTop hatomsTop0 t jj its
  have hctaTh : (S.allEvaluatedThreadsTagged L cid M₀ cuts)[t]? =
      some ((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1))) := by
    unfold DlfSummary.allEvaluatedThreadsTagged
    simp only [hdyn, hext, Bool.false_eq_true, ↓reduceIte, List.getElem?_toArray]
    set perTid := (List.range S.ntid).map fun u =>
      match S.groups.find? (fun g' => g'.threads.contains u) with
      | none => (([], []), [])
      | some g' =>
        let (raw, copies) :=
          if S.explicitWarpSync then
            DlfSummary.evalItemsTaggedOpt (some u) u (cutThreadEnv cuts L cid u) M₀ [] [] g'.items
          else
            DlfSummary.evalItemsTagged u (cutThreadEnv cuts L cid u) M₀ [] [] g'.items
        (DlfSummary.numberRawActsTagged raw, copies)
    have hlen : (perTid.map (·.1.1)).length = S.ntid := by simp [perTid]
    change (perTid.map (·.1.1) ++ perTid.flatMap (·.2))[t]? = _
    rw [List.getElem?_append_left (by rw [hlen]; exact htLt)]
    simp only [perTid, List.getElem?_map, List.getElem?_range htLt, Option.map_some, hfind]
    congr 1
    by_cases hew : S.explicitWarpSync = true
    · simp only [hew, ↓reduceIte, warpTid?]
      exact numberRawActsTagged_of_all_false_2d _ (evalItemsTaggedOpt_all_false_2d (some t) t _ M₀ 8 [] [] g.items hgNoSym)
    · have hewF : S.explicitWarpSync = false := Bool.eq_false_iff.mpr hew
      simp only [hewF, Bool.false_eq_true, ↓reduceIte, warpTid?, DlfSummary.evalItemsTaggedOpt_none]
      exact numberRawActsTagged_of_all_false_2d _ (by
        rw [← DlfSummary.evalItemsTaggedOpt_none]
        exact evalItemsTaggedOpt_all_false_2d none t _ M₀ 8 [] [] g.items hgNoSym)
  have hrawRP : RawRoundPrev2D objId (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1 := by
    change checkGroupRoundPrev2D D tmapVals atomsTop sharedLoop fuel g gm warpMode objId = true at hchk
    unfold checkGroupRoundPrev2D at hchk
    by_cases hbadW : (objId % 5 == 4 && isWarpNone warpMode) = true
    · rw [if_pos hbadW] at hchk; cases hchk
    · rw [if_neg hbadW] at hchk
      have hwm4 : objId % 5 = 4 → ∃ w, warpMode = some (some w) := by
        intro hm4
        cases hwm : warpMode with
        | none => exfalso; apply hbadW; simp [hm4, hwm, isWarpNone]
        | some mw =>
          cases mw with
          | none => exfalso; apply hbadW; simp [hm4, hwm, isWarpNone]
          | some w => exact ⟨w, rfl⟩
      unfold checkGroupLoopMeta2D at hgmChk
      cases hsp : splitGroupItems2D g.items with
      | none => rw [hsp] at hchk; cases hchk
      | some triple =>
        rcases triple with ⟨pre, lp?, post⟩
        rw [hsp] at hchk hgmChk; dsimp only at hchk hgmChk
        have hspS := splitGroupItems2D_sound g.items pre post lp? hsp
        have hnsSplit : itemsNoBarSyncLdDepth 8 pre = true ∧ itemsNoBarSyncLdDepth 8 post = true ∧
            ∀ pL gd tr body, lp? = some (pL, gd, tr, body) → itemsNoBarSyncLdDepth 7 body = true := by
          cases hlpC : lp? with
          | none =>
            rw [hlpC] at hspS; rw [hspS] at hgNoSym
            simp only [itemsNoBarSyncLd, itemsNoBarSyncLdDepth, List.all_append, Bool.and_eq_true] at hgNoSym
            exact ⟨hgNoSym.1, hgNoSym.2, fun _ _ _ _ h => by cases h⟩
          | some lp =>
            rcases lp with ⟨pL, gd, tr, body⟩
            rw [hlpC] at hspS
            obtain ⟨sL, thL, heq⟩ := hspS
            rw [heq] at hgNoSym
            simp only [itemsNoBarSyncLd, itemsNoBarSyncLdDepth, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hgNoSym
            refine ⟨hgNoSym.1.1, hgNoSym.2, fun _ _ _ _ h => ?_⟩
            injection h with h'; rcases h' with ⟨_, _, _, rfl⟩; exact hgNoSym.1.2
        have hnil : iterListEnv env [] = env := by funext v; cases v <;> rfl
        cases hpreChk : checkFlatItemsRoundPrev2D D tmapVals none atomsTop fuel warpMode objId false (Aff3.const 0) pre with
        | none => rw [hpreChk] at hchk; cases hchk
        | some curPre =>
          rw [hpreChk] at hchk; dsimp only at hchk
          by_cases hbad : (curPre.aX != 0 || curPre.aJ != 0) = true
          · rw [if_pos hbad] at hchk; cases hchk
          · rw [if_neg hbad] at hchk
            have hpreX : curPre.aX = 0 := by cases h : curPre.aX == 0; exfalso; apply hbad; simp [bne, h]; exact beq_iff_eq.mp h
            have hpreJ : curPre.aJ = 0 := by cases h : curPre.aJ == 0; exfalso; apply hbad; simp [bne, h]; exact beq_iff_eq.mp h
            have hpreS := checkFlatItemsRoundPrev2D_sound (d := 7) (pathPfx := []) (iters := [])
              hmod hwm4 hwarp hD0 (by rw [hnil]; exact htid) (by simp)
              (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 []) pre [] (Aff3.const 0) curPre
              hnsSplit.1 (fun _ => rfl) (fun _ _ h => by cases h) (Or.inl (by simp [Aff3.eval, Aff3.const])) hpreChk
            simp only [List.nil_append] at hpreS
            have hAfterLp : ∃ lpList curAfter,
                g.items = pre ++ lpList ++ post ∧
                curAfter.aX = 0 ∧
                RawRoundPrev2D objId ((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1 ++
                  (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] lpList).1) ∧
                RawCoveredUpTo2D objId ((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1 ++
                  (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] lpList).1) (curAfter.eval 0 q 0) ∧
                (checkFlatItemsRoundPrev2D D tmapVals none atomsTop fuel warpMode objId false curAfter post).isSome = true := by
              cases hlpC : lp? with
              | none =>
                rw [hlpC] at hchk hspS; dsimp only at hchk
                refine ⟨[], curPre, by simp [hspS], hpreX, by simpa [DlfSummary.evalItemsTaggedOpt] using hpreS.2.1,
                  by simpa [DlfSummary.evalItemsTaggedOpt] using hpreS.2.2, hchk⟩
              | some lp =>
                rcases lp with ⟨placeL, gdL, trL, body⟩
                rw [hlpC] at hchk hgmChk hspS; dsimp only at hchk hgmChk
                obtain ⟨sL, thL, hitemsEq⟩ := hspS
                have hbodyNs := hnsSplit.2.2 placeL gdL trL body hlpC
                by_cases hhl : (!gm.hasOuter) = true
                · rw [if_pos hhl] at hchk; dsimp only at hchk
                  have hhlF : gm.hasOuter = false := by cases h : gm.hasOuter <;> simp_all
                  cases hvg : evalSymVal D tmapVals none atomsTop fuel gdL with
                  | none => rw [hvg] at hgmChk; cases hgmChk
                  | some vg =>
                    rw [hvg] at hgmChk; dsimp only at hgmChk
                    cases hcg : vg.asConst? with
                    | none => rw [hcg] at hgmChk; cases hgmChk
                    | some cg =>
                      rw [hcg] at hgmChk
                      have hcg0 : cg = 0 := by
                        cases cg with
                        | negSucc _ => cases hgmChk
                        | ofNat n =>
                          cases n with
                          | zero => rfl
                          | succ m =>
                            cases m with
                            | zero => simp [hhlF] at hgmChk
                            | succ _ => cases hgmChk
                      subst hcg0
                      obtain ⟨zg, hgdEv, hgdM⟩ := evalSymVal_sound hD0 (by rw [hnil]; exact htid) (by simp)
                        (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 []) fuel gdL vg hvg
                      have hzg0 : zg = 0 := asConst?_matches_2d hcg hgdM; subst hzg0
                      rw [hnil] at hgdEv
                      have hlpNil : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 sL placeL gdL trL thL body]).1 = [] := by
                        simp [DlfSummary.evalItemsTaggedOpt, hnil, hgdEv]
                      refine ⟨[.loop 0 sL placeL gdL trL thL body], curPre, hitemsEq, hpreX,
                        by rw [hlpNil, List.append_nil]; exact hpreS.2.1,
                        by rw [hlpNil, List.append_nil]; exact hpreS.2.2, hchk⟩
                · rw [if_neg hhl] at hchk
                  have hhlT : gm.hasOuter = true := by cases h : gm.hasOuter <;> simp_all
                  cases hvg : evalSymVal D tmapVals none atomsTop fuel gdL with
                  | none => rw [hvg] at hgmChk; cases hgmChk
                  | some vg =>
                    rw [hvg] at hgmChk; dsimp only at hgmChk
                    cases hcg : vg.asConst? with
                    | none => rw [hcg] at hgmChk; cases hgmChk
                    | some cg =>
                      rw [hcg] at hgmChk
                      have hcg1 : cg = 1 := by
                        cases cg with
                        | negSucc _ => cases hgmChk
                        | ofNat n =>
                          cases n with
                          | zero => simp [hhlT] at hgmChk
                          | succ m =>
                            cases m with
                            | zero => rfl
                            | succ _ => cases hgmChk
                      subst hcg1
                      simp only [Bool.and_eq_true] at hgmChk
                      obtain ⟨⟨⟨⟨_, _⟩, _⟩, htrChk⟩, hInMetaChk⟩ := hgmChk
                      obtain ⟨zg, hgdEv, hgdM⟩ := evalSymVal_sound hD0 (by rw [hnil]; exact htid) (by simp)
                        (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 []) fuel gdL vg hvg
                      have hzg1 : zg = 1 := asConst?_matches_2d hcg hgdM; subst hzg1
                      rw [hnil] at hgdEv
                      cases hvt : evalSymVal D tmapVals none atomsTop fuel trL with
                      | none => rw [hvt] at htrChk; cases htrChk
                      | some vt =>
                        cases vt with
                        | aff eTr =>
                          rw [hvt] at htrChk; simp only [Bool.and_eq_true, beq_iff_eq] at htrChk
                          obtain ⟨⟨⟨heX, heJ⟩, heQ⟩, heC⟩ := htrChk
                          obtain ⟨ztr, htrEv, htrM⟩ := evalSymVal_sound hD0 (by rw [hnil]; exact htid) (by simp)
                            (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 []) fuel trL (.aff eTr) hvt
                          rw [hnil] at htrEv
                          have hztrEq : ztr = gm.outerTripsQ * (q : ℤ) + gm.outerTripsC := by
                            have h1 : ztr = eTr.eval 0 q 0 := htrM
                            simp only [Aff3.eval, heX, heJ, heQ, heC, zero_mul, zero_add] at h1; omega
                          set nTrips := ((evalInt env M₀ trL).getD 0).toNat
                          have hlpEv : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] [.loop 0 sL placeL gdL trL thL body]).1 =
                              ((List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                                let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, k)] body
                                (aAcc ++ bA, cAcc ++ bC)).1 := by
                            simp [DlfSummary.evalItemsTaggedOpt, hnil, hgdEv, nTrips]
                          by_cases hqnn : decide (0 ≤ gm.outerTripsQ) = true
                          · rw [if_pos hqnn] at hchk
                            have hqGe0 : 0 ≤ gm.outerTripsQ := decide_eq_true_eq.mp hqnn
                            set Dlp := D.withLoop gm.outerTripsQ.toNat gm.outerTripsC
                            set ib := some (⟨0, 0, 1, 0⟩ : Aff3)
                            cases hext : extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
                            | none => rw [hext] at hchk; cases hchk
                            | some atomsLp =>
                              rw [hext] at hchk; dsimp only at hchk
                              set mOut := countActiveOuterOps2D Dlp tmapVals ib atomsLp fuel gm warpMode objId body
                              set cur0 : Aff3 := ⟨0, curPre.aQ, (mOut : ℤ), curPre.aC⟩
                              cases hbdChk : checkOuterBodyRoundPrev2D Dlp tmapVals ib atomsLp fuel gm warpMode objId 0 cur0 body with
                              | none => rw [hbdChk] at hchk; cases hchk
                              | some curEnd =>
                                rw [hbdChk] at hchk; dsimp only at hchk
                                by_cases hendEq : (curEnd == ⟨0, curPre.aQ, (mOut : ℤ), curPre.aC + (mOut : ℤ)⟩) = true
                                · rw [if_pos hendEq] at hchk
                                  have hcurEndEq : curEnd = ⟨0, curPre.aQ, (mOut : ℤ), curPre.aC + (mOut : ℤ)⟩ := beq_iff_eq.mp hendEq
                                  have hinnerMeta : ∀ k : Nat, gm.hasInner = true →
                                      ∀ siteIn placeIn gdIn trIn thIn innerBody,
                                        body[gm.innerItemIdx]? = some (.loop 1 siteIn placeIn gdIn trIn thIn innerBody) →
                                        evalInt (iterListEnv env [(0, k)]) M₀ gdIn = some 1 ∧
                                        evalInt (iterListEnv env [(0, k)]) M₀ trIn = some (gm.innerK : ℤ) := by
                                    intro k hhasIn siteIn placeIn gdIn trIn thIn innerBody hgetInLp
                                    have hInC := hInMetaChk
                                    simp only [hhasIn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgetInLp, Bool.and_eq_true] at hInC
                                    obtain ⟨⟨⟨_, _⟩, hgdInB⟩, htrInB⟩ := hInC
                                    constructor
                                    · cases hvgi : evalSymVal D tmapVals none atomsTop fuel gdIn with
                                      | none => rw [hvgi] at hgdInB; cases hgdInB
                                      | some vgi =>
                                        rw [hvgi] at hgdInB; dsimp only at hgdInB
                                        cases hcgi : vgi.asConst? with
                                        | none => rw [hcgi] at hgdInB; cases hgdInB
                                        | some cgi =>
                                          rw [hcgi] at hgdInB
                                          have h1 : cgi = 1 := by simpa using hgdInB
                                          subst h1
                                          obtain ⟨zgi, hzgiEv, hzgiM⟩ := evalSymVal_sound hD0
                                            (by simp [iterListEnv, htid]) (fun _ h => by cases h)
                                            (fun p hp => by simp [iterListEnv, htmapsT p hp])
                                            (hatomsTopT 0 [(0, k)]) fuel gdIn vgi hvgi
                                          have hz1 := asConst?_matches_2d hcgi hzgiM; subst hz1; exact hzgiEv
                                    · cases hvti : evalSymVal D tmapVals none atomsTop fuel trIn with
                                      | none => rw [hvti] at htrInB; cases htrInB
                                      | some vti =>
                                        rw [hvti] at htrInB; dsimp only at htrInB
                                        cases hcti : vti.asConst? with
                                        | none => rw [hcti] at htrInB; cases htrInB
                                        | some cti =>
                                          rw [hcti] at htrInB
                                          have hkEq : cti = (gm.innerK : ℤ) := by simpa using htrInB
                                          subst hkEq
                                          obtain ⟨zti, hztiEv, hztiM⟩ := evalSymVal_sound hD0
                                            (by simp [iterListEnv, htid]) (fun _ h => by cases h)
                                            (fun p hp => by simp [iterListEnv, htmapsT p hp])
                                            (hatomsTopT 0 [(0, k)]) fuel trIn vti hvti
                                          have hzk := asConst?_matches_2d hcti hztiM; subst hzk; exact hztiEv
                                  have hloopInd : ∀ (n : Nat), n ≤ nTrips →
                                      let accN := (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] pre).1 ++
                                        ((List.range n).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
                                          let (bA, bC) := DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [placeL] [(0, k)] body
                                          (aAcc ++ bA, cAcc ++ bC)).1
                                      RawRoundPrev2D objId accN ∧
                                      RawCoveredUpTo2D objId accN (curPre.eval 0 q 0 + (mOut : ℤ) * (n : ℤ)) := by
                                    intro n
                                    induction n with
                                    | zero => intro _; simpa using ⟨hpreS.2.1, hpreS.2.2⟩
                                    | succ n' ihn =>
                                      intro hleN
                                      obtain ⟨hrp', hcov'⟩ := ihn (by omega)
                                      have hn'Lt : (n' : ℤ) < (gm.outerTripsQ.toNat : ℤ) * (q : ℤ) + gm.outerTripsC := by
                                        have hlt : n' < nTrips := by omega
                                        dsimp only [nTrips] at hlt; rw [htrEv, Option.getD_some, hztrEq] at hlt
                                        have hqTo : (gm.outerTripsQ.toNat : ℤ) = gm.outerTripsQ := Int.toNat_of_nonneg hqGe0
                                        rw [hqTo]; omega
                                      have hDlp : Dlp.Holds 0 q n' :=
                                        ⟨hD0.1, hD0.2.1, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1, hn'Lt⟩
                                      have hiterN' : ∀ (its : List (Nat × Nat)) (x' : ℤ), its.lookup 0 = some n' →
                                          ∀ eI, ib = some eI → (iterListEnv env its) (.iter 0) = some (.int (eI.eval x' q n')) := by
                                        intro its x' hlk eI heI; injection heI with heI'; subst heI'
                                        simp [iterListEnv, hlk, Aff3.eval]
                                      have hatomsLpN' : ∀ (its : List (Nat × Nat)), its.lookup 0 = some n' →
                                          AtomsSound (iterListEnv env its) M₀ 0 q n' t atomsLp := fun its hlk =>
                                        extendAtoms_sound hDlp (by simp [iterListEnv, htid]) (hiterN' its 0 hlk)
                                          (fun p hp => by simp [iterListEnv, htmapsT p hp]) sharedLoop atomsTop atomsLp (hatomsTopT n' its) hext
                                      have hcur0Eq : cur0.eval 0 q n' = curPre.eval 0 q 0 + (mOut : ℤ) * (n' : ℤ) := by
                                        simp only [cur0, Aff3.eval, hpreX, hpreJ]; ring
                                      have hstep := checkOuterBodyRoundPrev2D_sound (D := D) (d := 5) (placeL := placeL)
                                        (atomsTop := atomsTop) (bodyFull := body)
                                        hmod hwm4 hwarp hDlp htid hiterN' htmapsT hatomsLpN' (hinnerMeta n')
                                        0 body _ cur0 curEnd (fun k => by simp) hbodyNs rfl hrp' (hcur0Eq ▸ hcov') hbdChk
                                      have hendVal : curEnd.eval 0 q n' = curPre.eval 0 q 0 + (mOut : ℤ) * ((n' + 1 : Nat) : ℤ) := by
                                        rw [hcurEndEq]; simp only [Aff3.eval, hpreX, hpreJ]; push_cast; ring
                                      dsimp only
                                      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                                      dsimp only
                                      rw [← List.append_assoc]
                                      exact ⟨hstep.2.1, hendVal ▸ hstep.2.2⟩
                                  obtain ⟨hrpLp, hcovLp⟩ := hloopInd nTrips (le_refl nTrips)
                                  by_cases hsumNN : decide (0 ≤ gm.outerTripsQ + gm.outerTripsC) = true
                                  · rw [if_pos hsumNN] at hchk; dsimp only at hchk
                                    have hsumGe0 : 0 ≤ gm.outerTripsQ + gm.outerTripsC := decide_eq_true_eq.mp hsumNN
                                    have hq1 : 1 ≤ q := hD0.2.2.1
                                    have htrNN : 0 ≤ gm.outerTripsQ * (q : ℤ) + gm.outerTripsC := by nlinarith
                                    have hnTripsZ : (nTrips : ℤ) = gm.outerTripsQ * (q : ℤ) + gm.outerTripsC := by
                                      dsimp only [nTrips]; rw [htrEv, Option.getD_some, hztrEq]
                                      exact Int.toNat_of_nonneg htrNN
                                    have hcovAfter : (⟨0, curPre.aQ + (mOut : ℤ) * gm.outerTripsQ, 0, curPre.aC + (mOut : ℤ) * gm.outerTripsC⟩ : Aff3).eval 0 q 0 =
                                        curPre.eval 0 q 0 + (mOut : ℤ) * (nTrips : ℤ) := by
                                      rw [hnTripsZ]; simp only [Aff3.eval, hpreX, hpreJ]; ring
                                    refine ⟨[.loop 0 sL placeL gdL trL thL body], _, hitemsEq, rfl,
                                      by rw [hlpEv]; exact hrpLp, by rw [hlpEv, hcovAfter]; exact hcovLp, hchk⟩
                                  · rw [if_neg hsumNN] at hchk; dsimp only at hchk
                                    refine ⟨[.loop 0 sL placeL gdL trL thL body], curPre, hitemsEq, hpreX,
                                      by rw [hlpEv]; exact hrpLp, rawCoveredUpTo2D_append_left hpreS.2.2, hchk⟩
                                · rw [if_neg hendEq] at hchk; cases hchk
                          · rw [if_neg hqnn] at hchk; cases hchk
                        | _ => rw [hvt] at htrChk; cases htrChk
            obtain ⟨lpList, curAfter, hitemsEq, hcaX, hrpMid, hcovMid, hpostSome⟩ := hAfterLp
            cases hpostChk : checkFlatItemsRoundPrev2D D tmapVals none atomsTop fuel warpMode objId false curAfter post with
            | none => rw [hpostChk] at hpostSome; simp at hpostSome
            | some curFinal =>
              have hpostS := checkFlatItemsRoundPrev2D_sound (d := 7) (pathPfx := []) (iters := [])
                hmod hwm4 hwarp hD0 (by rw [hnil]; exact htid) (by simp)
                (fun p hp => by rw [hnil]; exact htmapsT p hp) (hatomsTopT 0 []) post _ curAfter curFinal
                hnsSplit.2.1 (fun _ => hcaX) hrpMid hcovMid hpostChk
              rw [hitemsEq, evalItemsTaggedOpt_append_2d, evalItemsTaggedOpt_append_2d]
              exact hpostS.2.1
  -- Bridge `RawRoundPrev2D` on `(evalItemsTaggedOpt g.items).1` to `SyncModel.RoundPrev`
  intro i hact
  have hstrip := S.allEvaluatedThreadsTagged_strip L cid M₀ cuts
  have hallT : (S.allEvaluatedThreads L cid M₀ cuts)[t]? =
      some (((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1))).map (·.2)) := by
    rw [← hstrip, Array.getElem?_map, hctaTh]; rfl
  have hallE : (S.allEvaluatedThreads L cid M₀ cuts)[t]'htNum =
      ((DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1.map (fun p => (p.1, p.2.1, p.2.2.1))).map (·.2) := by
    have h1 := Array.getElem?_eq_getElem htNum (xs := S.allEvaluatedThreads L cid M₀ cuts)
    rw [hallT] at h1; exact (Option.some.inj h1).symm
  simp only [DlfSummary.syncModel, SyncModel.act, hallE, List.getElem?_map] at hact
  cases hpGet : (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1[i]? with
  | none => rw [hpGet] at hact; cases hact
  | some p =>
    rw [hpGet] at hact
    simp only [Option.map_some, Option.some.injEq] at hact
    have hpAct : p.2.1 = .waitRound objId := hact
    have hnumAt : ∀ (k : Nat) (q_ : SyncActTag × SyncAct × ℤ × Bool),
        (DlfSummary.evalItemsTaggedOpt warpTid? t env M₀ [] [] g.items).1[k]? = some q_ →
        (S.syncPlan L cid M₀ cuts).num (⟨t, htNum⟩, k) = q_.2.2.1 := by
      intro k q_ hqk
      unfold DlfSummary.syncPlan
      simp [hallE, List.getElem?_map, hqk]
    rcases hrawRP i p hpGet hpAct with hle0 | ⟨i', hi', p', hp'Get, hp'Act, hstep⟩
    · left; rw [hnumAt i p hpGet]; exact hle0
    · right; refine ⟨i', hi', ?_, ?_⟩
      · unfold DlfSummary.syncModel SyncModel.act
        simp [hallE, List.getElem?_map, hp'Get, hp'Act]
      · rw [hnumAt i p hpGet, hnumAt i' p' hp'Get]; exact hstep

private def collectWaitRoundIds2D : List Anchor2D → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | a :: rest, acc =>
    if a.isWait && !a.isCopy && a.wgId?.isNone && (a.objId % 5 == 1 || a.objId % 5 == 4) then
      let key := (a.grpIdx, a.objId)
      if acc.contains key then collectWaitRoundIds2D rest acc
      else collectWaitRoundIds2D rest (key :: acc)
    else collectWaitRoundIds2D rest acc

private theorem collectWaitRoundIds2D_mem :
    ∀ (as : List Anchor2D) (acc : List (Nat × Nat)) (x : Nat × Nat),
      (x ∈ acc ∨ ∃ a ∈ as, a.isWait = true ∧ a.isCopy = false ∧ a.wgId? = none ∧
        (a.objId % 5 = 1 ∨ a.objId % 5 = 4) ∧ x = (a.grpIdx, a.objId)) →
      x ∈ collectWaitRoundIds2D as acc
  | [], _, _, h => by
    rcases h with ha | ⟨_, hm, _⟩
    · exact ha
    · cases hm
  | a :: rest, acc, x, h => by
    unfold collectWaitRoundIds2D
    by_cases hc : (a.isWait && !a.isCopy && a.wgId?.isNone && (a.objId % 5 == 1 || a.objId % 5 == 4)) = true
    · rw [if_pos hc]; dsimp only
      by_cases hct : acc.contains (a.grpIdx, a.objId) = true
      · rw [if_pos hct]
        apply collectWaitRoundIds2D_mem rest acc x
        rcases h with ha | ⟨a', hm, hw, hnc, hwg, hmod, hx⟩
        · exact Or.inl ha
        · rcases List.mem_cons.mp hm with rfl | htl
          · rw [hx]; exact Or.inl (List.contains_iff_mem.mp hct)
          · exact Or.inr ⟨a', htl, hw, hnc, hwg, hmod, hx⟩
      · rw [if_neg hct]
        apply collectWaitRoundIds2D_mem rest ((a.grpIdx, a.objId) :: acc) x
        rcases h with ha | ⟨a', hm, hw, hnc, hwg, hmod, hx⟩
        · exact Or.inl (List.mem_cons_of_mem _ ha)
        · rcases List.mem_cons.mp hm with rfl | htl
          · rw [hx]; exact Or.inl List.mem_cons_self
          · exact Or.inr ⟨a', htl, hw, hnc, hwg, hmod, hx⟩
    · rw [if_neg hc]
      apply collectWaitRoundIds2D_mem rest acc x
      rcases h with ha | ⟨a', hm, hw, hnc, hwg, hmod, hx⟩
      · exact Or.inl ha
      · rcases List.mem_cons.mp hm with rfl | htl
        · exfalso; apply hc
          rcases hmod with hm1 | hm4
          · simp [hw, hnc, hwg, hm1]
          · simp [hw, hnc, hwg, hm4]
        · exact Or.inr ⟨a', htl, hw, hnc, hwg, hmod, hx⟩

def checkWaitRoundAnchors2D (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gMetas : List GroupLoopMeta2D) (anchors : List Anchor2D) : Bool :=
  (collectWaitRoundIds2D anchors []).all fun (gi, objId) =>
    match S.groups[gi]?, gMetas[gi]? with
    | some g, some gm =>
      checkGroupRoundPrev2D D tmapVals atomsTop sharedLoop fuel g gm (groupWarpMode S.explicitWarpSync g.threads) objId
    | _, _ => false

/-- Decidable 2D `ProgramPosLe` / `ProgramPosLt` checker supporting paths of length 1, 2, 3
AND cross-depth comparisons (`[L0, pA]` vs `[L0, L1, pB]`), with `k0` compared over `jDom`
and `k1` compared over `xDom`. -/
def checkPathPosCmp2D (strict : Bool) (jDom xDom : LinDom3)
    (p₁ : List Nat) (k0₁? k1₁? : Option LinExpr3)
    (p₂ : List Nat) (k0₂? k1₂? : Option LinExpr3) : Bool :=
  match p₁, p₂ with
  | [], [] => !strict
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x₁ :: r₁, x₂ :: r₂ =>
    if x₁ < x₂ then true
    else if x₂ < x₁ then false
    else
      match r₁, r₂ with
      | [], [] => !strict
      | [], _ :: _ => true
      | _ :: _, [] => false
      | y₁ :: rr₁, y₂ :: rr₂ =>
        match k0₁?, k0₂? with
        | some e0₁, some e0₂ =>
          e0₁.ltOn e0₂ jDom ||
          (e0₁.leOn e0₂ jDom && e0₂.leOn e0₁ jDom &&
            if y₁ < y₂ then true
            else if y₂ < y₁ then false
            else
              match rr₁, rr₂ with
              | [], [] => !strict
              | [], _ :: _ => true
              | _ :: _, [] => false
              | [z₁], [z₂] =>
                match k1₁?, k1₂? with
                | some e1₁, some e1₂ =>
                  e1₁.ltOn e1₂ xDom ||
                  (e1₁.leOn e1₂ xDom && e1₂.leOn e1₁ xDom &&
                    (if strict then decide (z₁ < z₂) else decide (z₁ ≤ z₂)))
                | _, _ => false
              | _, _ => false)
        | _, _ => false

theorem checkPathPosCmp2D_sound {strict : Bool} {jDom xDom : LinDom3}
    {p₁ p₂ : List Nat} {k0₁? k1₁? k0₂? k1₂? : Option LinExpr3}
    {q : Nat} {j₁ j₂ x₁ x₂ : ℤ} {it₁ it₂ : List (Nat × Nat)}
    (hchk : checkPathPosCmp2D strict jDom xDom p₁ k0₁? k1₁? p₂ k0₂? k1₂? = true)
    (hjD : jDom.Holds q j₁ j₂) (hxD : xDom.Holds 1 x₁ x₂)
    (hk0₁ : ∀ e, k0₁? = some e → ((it₁.lookup 0).getD 0 : ℤ) = e.eval q j₁ j₂)
    (hk1₁ : ∀ e, k1₁? = some e → ((it₁.lookup 1).getD 0 : ℤ) = e.eval 1 x₁ x₂)
    (hk0₂ : ∀ e, k0₂? = some e → ((it₂.lookup 0).getD 0 : ℤ) = e.eval q j₁ j₂)
    (hk1₂ : ∀ e, k1₂? = some e → ((it₂.lookup 1).getD 0 : ℤ) = e.eval 1 x₁ x₂) :
    if strict then ProgramPosLt p₁ it₁ p₂ it₂ else ProgramPosLe p₁ it₁ p₂ it₂ := by
  unfold checkPathPosCmp2D at hchk
  cases p₁ with
  | nil =>
    cases p₂ with
    | nil => cases strict <;> simp_all [ProgramPosLe, programPosCmp]
    | cons _ _ => cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp]
  | cons a₁ r₁ =>
    cases p₂ with
    | nil => simp at hchk
    | cons a₂ r₂ =>
      by_cases hxlt : a₁ < a₂
      · cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp, hxlt]
      · by_cases hxgt : a₂ < a₁
        · simp [hxlt, hxgt] at hchk
        · have hxEq : a₁ = a₂ := by omega
          subst hxEq; simp only [lt_irrefl, ↓reduceIte] at hchk
          cases r₁ with
          | nil =>
            cases r₂ with
            | nil => cases strict <;> simp_all [ProgramPosLe, programPosCmp]
            | cons _ _ => cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp]
          | cons y₁ rr₁ =>
            cases r₂ with
            | nil => simp at hchk
            | cons y₂ rr₂ =>
              cases hk01 : k0₁? with
              | none => rw [hk01] at hchk; simp at hchk
              | some e0₁ =>
                cases hk02 : k0₂? with
                | none => rw [hk01, hk02] at hchk; simp at hchk
                | some e0₂ =>
                  rw [hk01, hk02] at hchk
                  have hv01 := hk0₁ e0₁ hk01
                  have hv02 := hk0₂ e0₂ hk02
                  rcases Bool.or_eq_true_iff.mp hchk with hlt0 | heq0
                  · have hltZ := LinExpr3.ltOn_sound hlt0 hjD
                    have hltN : (it₁.lookup 0).getD 0 < (it₂.lookup 0).getD 0 := by omega
                    cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp, hltN]
                  · obtain ⟨hle0, hyChk⟩ := Bool.and_eq_true_iff.mp heq0
                    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hle0
                    have hz1 := LinExpr3.leOn_sound h1 hjD
                    have hz2 := LinExpr3.leOn_sound h2 hjD
                    have hk0Eq : (it₁.lookup 0).getD 0 = (it₂.lookup 0).getD 0 := by omega
                    by_cases hylt : y₁ < y₂
                    · cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp, hk0Eq, hylt]
                    · by_cases hygt : y₂ < y₁
                      · simp [hylt, hygt] at hyChk
                      · have hyEq : y₁ = y₂ := by omega
                        subst hyEq; simp only [lt_irrefl, ↓reduceIte] at hyChk
                        cases rr₁ with
                        | nil =>
                          cases rr₂ with
                          | nil => cases strict <;> simp_all [ProgramPosLe, programPosCmp]
                          | cons _ _ => cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp, hk0Eq]
                        | cons z₁ rrr₁ =>
                          cases rr₂ with
                          | nil => simp at hyChk
                          | cons z₂ rrr₂ =>
                            cases rrr₁ with
                            | cons _ _ => simp at hyChk
                            | nil =>
                              cases rrr₂ with
                              | cons _ _ => simp at hyChk
                              | nil =>
                                cases hk11 : k1₁? with
                                | none => rw [hk11] at hyChk; simp at hyChk
                                | some e1₁ =>
                                  cases hk12 : k1₂? with
                                  | none => rw [hk11, hk12] at hyChk; simp at hyChk
                                  | some e1₂ =>
                                    rw [hk11, hk12] at hyChk
                                    have hv11 := hk1₁ e1₁ hk11
                                    have hv12 := hk1₂ e1₂ hk12
                                    rcases Bool.or_eq_true_iff.mp hyChk with hlt1 | heq1
                                    · have hltZ := LinExpr3.ltOn_sound hlt1 hxD
                                      have hltN : (it₁.lookup 1).getD 0 < (it₂.lookup 1).getD 0 := by omega
                                      cases strict <;> simp [ProgramPosLe, ProgramPosLt, programPosCmp, hk0Eq, hltN]
                                    · obtain ⟨hle1, hzB⟩ := Bool.and_eq_true_iff.mp heq1
                                      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp hle1
                                      have hz3 := LinExpr3.leOn_sound h3 hxD
                                      have hz4 := LinExpr3.leOn_sound h4 hxD
                                      have hk1Eq : (it₁.lookup 1).getD 0 = (it₂.lookup 1).getD 0 := by omega
                                      cases strict with
                                      | true =>
                                        have hzLt : z₁ < z₂ := decide_eq_true_eq.mp hzB
                                        simp [ProgramPosLt, programPosCmp, hk0Eq, hk1Eq, hzLt]
                                      | false =>
                                        have hzLe : z₁ ≤ z₂ := decide_eq_true_eq.mp hzB
                                        rcases Nat.eq_or_lt_of_le hzLe with rfl | hzLt
                                        · right; simp [programPosCmp, hk0Eq, hk1Eq]
                                        · left; simp [programPosCmp, hk0Eq, hk1Eq, hzLt]

/-! ## 4. Unified 2D Synchronization Chains (`SyncChains2D`) -/

/-- Reference to an inner super-iteration index `x` as a linear expression in `(x₁, x₂)`. -/
inductive XRef where
  | const (c : ℤ)
  | x1 (off : ℤ)
  | x2 (off : ℤ)
  | lin (e : LinExpr3)
  deriving BEq, DecidableEq, Repr, Inhabited

@[inline] def XRef.toLinExpr3 : XRef → LinExpr3
  | .const c => ⟨0, 0, 0, c⟩
  | .x1 off  => ⟨0, 1, 0, off⟩
  | .x2 off  => ⟨0, 0, 1, off⟩
  | .lin e   => { e with cQ := 0 }

@[inline] def XRef.eval (xr : XRef) (x₁ x₂ : ℤ) : ℤ :=
  xr.toLinExpr3.eval 1 x₁ x₂

/-- 5-variable affine form `cQ*q + cJ1*j₁ + cJ2*j₂ + cX1*x₁ + cX2*x₂ + c0`, soundly bounded by
splitting into Fourier-Motzkin lower bounds on `(jDom, xDom)`. -/
structure Aff5 where
  cQ  : ℤ := 0
  cJ1 : ℤ := 0
  cJ2 : ℤ := 0
  cX1 : ℤ := 0
  cX2 : ℤ := 0
  c0  : ℤ := 0
  deriving BEq, DecidableEq, Repr, Inhabited

@[inline] def Aff5.eval (e : Aff5) (q : Nat) (j₁ j₂ x₁ x₂ : ℤ) : ℤ :=
  e.cQ * (q : ℤ) + e.cJ1 * j₁ + e.cJ2 * j₂ + e.cX1 * x₁ + e.cX2 * x₂ + e.c0

@[inline] def Aff5.sub (a b : Aff5) : Aff5 :=
  ⟨a.cQ - b.cQ, a.cJ1 - b.cJ1, a.cJ2 - b.cJ2, a.cX1 - b.cX1, a.cX2 - b.cX2, a.c0 - b.c0⟩

@[inline] def Aff5.nonnegOn (e : Aff5) (jDom xDom : LinDom3) : Bool :=
  decide (0 ≤ (⟨e.cQ, e.cJ1, e.cJ2, e.c0⟩ : LinExpr3).lowerBound jDom +
              (⟨0, e.cX1, e.cX2, 0⟩ : LinExpr3).lowerBound xDom)

@[inline] def Aff5.leOn (a b : Aff5) (jDom xDom : LinDom3) : Bool :=
  (b.sub a).nonnegOn jDom xDom

theorem Aff5.nonnegOn_sound {e : Aff5} {jDom xDom : LinDom3}
    (h : e.nonnegOn jDom xDom = true)
    {q : Nat} {j₁ j₂ x₁ x₂ : ℤ} (hjD : jDom.Holds q j₁ j₂) (hxD : xDom.Holds 1 x₁ x₂) :
    0 ≤ e.eval q j₁ j₂ x₁ x₂ := by
  have h0 : 0 ≤ (⟨e.cQ, e.cJ1, e.cJ2, e.c0⟩ : LinExpr3).lowerBound jDom +
      (⟨0, e.cX1, e.cX2, 0⟩ : LinExpr3).lowerBound xDom := decide_eq_true_eq.mp h
  have h1 := LinExpr3.lowerBound_le (e := ⟨e.cQ, e.cJ1, e.cJ2, e.c0⟩) hjD
  have h2 := LinExpr3.lowerBound_le (e := ⟨0, e.cX1, e.cX2, 0⟩) hxD
  simp only [LinExpr3.eval, zero_mul, zero_add, add_zero] at h1 h2
  unfold Aff5.eval; omega

theorem Aff5.leOn_sound {a b : Aff5} {jDom xDom : LinDom3}
    (h : a.leOn b jDom xDom = true)
    {q : Nat} {j₁ j₂ x₁ x₂ : ℤ} (hjD : jDom.Holds q j₁ j₂) (hxD : xDom.Holds 1 x₁ x₂) :
    a.eval q j₁ j₂ x₁ x₂ ≤ b.eval q j₁ j₂ x₁ x₂ := by
  have hnn := Aff5.nonnegOn_sound h hjD hxD
  simp only [Aff5.eval, Aff5.sub] at hnn ⊢
  linarith

/-- Substitute `(jr, xr)` into an `Aff3` to obtain an `Aff5` in `(q, j₁, j₂, x₁, x₂)`. -/
def aff3At2D (e : Aff3) (hasIn : Bool) (jr : JRef) (xr : XRef) : Aff5 :=
  let ej := jr.toLinExpr3
  let ex := if hasIn then xr.toLinExpr3 else ⟨0, 0, 0, 0⟩
  { cQ  := e.aQ + e.aJ * ej.cQ
    cJ1 := e.aJ * ej.c1
    cJ2 := e.aJ * ej.c2
    cX1 := e.aX * ex.c1
    cX2 := e.aX * ex.c2
    c0  := e.aC + e.aJ * ej.c0 + e.aX * ex.c0 }

theorem aff3At2D_eval (e : Aff3) (hasIn : Bool) (jr : JRef) (xr : XRef)
    (q : Nat) (j₁ j₂ x₁ x₂ : ℤ) :
    (aff3At2D e hasIn jr xr).eval q j₁ j₂ x₁ x₂ =
      e.aX * (if hasIn then xr.eval x₁ x₂ else 0) + e.aQ * (q : ℤ) +
      e.aJ * jr.eval q j₁ j₂ + e.aC := by
  cases hasIn <;> simp only [aff3At2D, Aff5.eval, JRef.eval, XRef.eval, LinExpr3.eval,
    Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, add_zero] <;> cases xr <;>
    simp [XRef.toLinExpr3] <;> ring

/-- Check that anchor `a` at `(jr, xr)` is within both outer and inner loop bounds on `(jDom, xDom)`. -/
def checkAnchorInBounds2D (gMetas : List GroupLoopMeta2D) (jDom xDom : LinDom3)
    (a : Anchor2D) (jr : JRef) (xr : XRef) : Bool :=
  match gMetas[a.grpIdx]? with
  | none => false
  | some gm =>
    let outerOk :=
      if a.sec == 1 then
        let ej := jr.toLinExpr3
        ej.nonnegOn jDom &&
        ((ej.mulC (gm.outerUnrollP : ℤ)).add (.const (a.outerPhase : ℤ))).ltOn
          ⟨gm.outerTripsQ, 0, 0, gm.outerTripsC⟩ jDom
      else true
    let innerOk :=
      if a.innerIdx?.isSome then
        let ex := xr.toLinExpr3
        ex.nonnegOn xDom && ex.leOn (.const (a.innerXMax : ℤ)) xDom
      else true
    outerOk && innerOk

/-- Check that two CTA anchors on the same group satisfy `groupCtaPos2D(a₁) ≤ groupCtaPos2D(a₂)` on `(jDom, xDom)`. -/
def checkSlotLe2D (gMetas : List GroupLoopMeta2D) (jDom xDom : LinDom3)
    (a₁ : Anchor2D) (jr₁ : JRef) (xr₁ : XRef)
    (a₂ : Anchor2D) (jr₂ : JRef) (xr₂ : XRef) : Bool :=
  a₁.grpIdx == a₂.grpIdx && !a₁.isCopy && !a₂.isCopy &&
  decide (a₁.sec ≤ 2) && decide (a₂.sec ≤ 2) &&
  if a₁.sec < a₂.sec then true
  else if a₂.sec < a₁.sec then false
  else if a₁.sec == 1 then
    match gMetas[a₁.grpIdx]? with
    | none => false
    | some gm =>
      let k0₁ := (jr₁.toLinExpr3.mulC (gm.outerUnrollP : ℤ)).add (.const (a₁.outerPhase : ℤ))
      let k0₂ := (jr₂.toLinExpr3.mulC (gm.outerUnrollP : ℤ)).add (.const (a₂.outerPhase : ℤ))
      k0₁.ltOn k0₂ jDom ||
      (k0₁.leOn k0₂ jDom && k0₂.leOn k0₁ jDom &&
        (a₁.itemIdx < a₂.itemIdx ||
         (a₁.itemIdx == a₂.itemIdx &&
           match a₁.innerIdx?, a₂.innerIdx? with
           | none, none => decide (a₁.actSub ≤ a₂.actSub)
           | some i₁, some i₂ =>
             let k1₁ := (xr₁.toLinExpr3.mulC (a₁.innerP : ℤ)).add (.const (a₁.innerPhase : ℤ))
             let k1₂ := (xr₂.toLinExpr3.mulC (a₂.innerP : ℤ)).add (.const (a₂.innerPhase : ℤ))
             k1₁.ltOn k1₂ xDom ||
             (k1₁.leOn k1₂ xDom && k1₂.leOn k1₁ xDom &&
               (decide (i₁ < i₂) || (i₁ == i₂ && decide (a₁.actSub ≤ a₂.actSub))))
           | _, _ => false)))
  else
    a₁.innerIdx?.isNone && a₂.innerIdx?.isNone &&
    (decide (a₁.itemIdx < a₂.itemIdx) || (a₁.itemIdx == a₂.itemIdx && decide (a₁.actSub ≤ a₂.actSub)))

/-- One synchronization hop (`contrib` at `srcId` → `wait` at `dstId`, either regular mbarrier/barSync/TMA
or `wgIssue → wgWait` on the same `(w, r)`). -/
structure Hop2D where
  srcId   : Nat
  srcJRef : JRef
  srcXRef : XRef := .const 0
  dstId   : Nat
  dstJRef : JRef
  dstXRef : XRef := .const 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Warpgroup-wide WGMMA completion bridge (`EvAtOrAfterDone` branch 3):
`wgIssue w r` on `t₁` → `wgWait w r` on `electTid` ≤_prog first hop's source on `electTid`. -/
structure WgBridge2D where
  issId    : Nat
  issJRef  : JRef
  issXRef  : XRef := .const 0
  waitId   : Nat
  waitJRef : JRef
  waitXRef : XRef := .const 0
  electTid : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

abbrev ChunkTable2D (α : Type) := List (List (List α))

private def split8_2d {α : Type} : List α → List (List α)
  | [] => []
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    [a0, a1, a2, a3, a4, a5, a6, a7] :: split8_2d rest
  | xs => [xs]

private theorem getElem?_split8_2d {α : Type} :
    ∀ (xs : List α) (k : Nat), ((split8_2d xs)[k / 8]?).bind (·[k % 8]?) = xs[k]?
  | [], _ => rfl
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, k => by
    unfold split8_2d
    by_cases hk : k < 8
    · rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hq : k / 8 = (k - 8) / 8 + 1 := by omega
      have hr : k % 8 = (k - 8) % 8 := by omega
      rw [hq, hr]
      have hcat : a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =
          [a0, a1, a2, a3, a4, a5, a6, a7] ++ rest := rfl
      rw [hcat, List.getElem?_append_right (by simp; omega)]
      simpa using getElem?_split8_2d rest (k - 8)
  | [a0], k | [a0, a1], k | [a0, a1, a2], k | [a0, a1, a2, a3], k
  | [a0, a1, a2, a3, a4], k | [a0, a1, a2, a3, a4, a5], k | [a0, a1, a2, a3, a4, a5, a6], k => by
    unfold split8_2d
    by_cases hk : k < 8
    · rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl

def ChunkTable2D.ofList {α : Type} (xs : List α) : ChunkTable2D α :=
  split8_2d (split8_2d xs)

private def revList2DK {α β : Type} : List α → List α → (List α → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => revList2DK xs (x :: acc) k

private theorem revList2DK_eq {α β : Type} : ∀ (xs acc : List α) (k : List α → β),
    revList2DK xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revList2DK]
  | x :: xs, acc, k => by
    unfold revList2DK; rw [revList2DK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def split8Rev2DK {α β : Type} : List α → List (List α) → (List (List α) → β) → β
  | [], acc, k => revList2DK acc [] k
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, acc, k =>
    split8Rev2DK rest ([a0, a1, a2, a3, a4, a5, a6, a7] :: acc) k
  | xs, acc, k => revList2DK (xs :: acc) [] k

private theorem split8Rev2DK_eq {α β : Type} : ∀ (xs : List α) (acc : List (List α)) (k : List (List α) → β),
    split8Rev2DK xs acc k = k (acc.reverse ++ split8_2d xs)
  | [], acc, k => by simp [split8Rev2DK, split8_2d, revList2DK_eq]
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest, acc, k => by
    unfold split8Rev2DK split8_2d
    rw [split8Rev2DK_eq rest _ k]
    simp [List.reverse_cons, List.append_assoc]
  | [a0], acc, k | [a0, a1], acc, k | [a0, a1, a2], acc, k | [a0, a1, a2, a3], acc, k
  | [a0, a1, a2, a3, a4], acc, k | [a0, a1, a2, a3, a4, a5], acc, k | [a0, a1, a2, a3, a4, a5, a6], acc, k => by
    simp [split8Rev2DK, split8_2d, revList2DK_eq, List.reverse_cons, List.append_assoc]

def ChunkTable2D.ofListK {α β : Type} (xs : List α) (k : ChunkTable2D α → β) : β :=
  split8Rev2DK xs [] fun c1 => split8Rev2DK c1 [] k

private theorem ChunkTable2D.ofListK_eq {α β : Type} (xs : List α) (k : ChunkTable2D α → β) :
    ChunkTable2D.ofListK xs k = k (ChunkTable2D.ofList xs) := by
  unfold ChunkTable2D.ofListK ChunkTable2D.ofList
  rw [split8Rev2DK_eq, List.reverse_nil, List.nil_append, split8Rev2DK_eq, List.reverse_nil, List.nil_append]

private def forceNat2DK {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with | 0 => k 0 | n' + 1 => k (n' + 1)

private theorem forceNat2DK_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat2DK n k = k n := by
  cases n <;> rfl

private def forceInt2DK {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => forceNat2DK n fun n' => k (.ofNat n')
  | .negSucc n => forceNat2DK n fun n' => k (.negSucc n')

private theorem forceInt2DK_eq {α : Type} (z : ℤ) (k : ℤ → α) : forceInt2DK z k = k z := by
  cases z <;> simp [forceInt2DK, forceNat2DK_eq]

private def forceAff3_2DK {α : Type} (e : Aff3) (k : Aff3 → α) : α :=
  match e with
  | ⟨aX, aQ, aJ, aC⟩ =>
    forceInt2DK aX fun aX' =>
    forceInt2DK aQ fun aQ' =>
    forceInt2DK aJ fun aJ' =>
    forceInt2DK aC fun aC' =>
      k ⟨aX', aQ', aJ', aC'⟩

private theorem forceAff3_2DK_eq {α : Type} (e : Aff3) (k : Aff3 → α) : forceAff3_2DK e k = k e := by
  cases e; simp [forceAff3_2DK, forceInt2DK_eq]

private def forceSymVal2DK {α : Type} (v : SymVal) (k : SymVal → α) : α :=
  match v with
  | .aff e => forceAff3_2DK e fun e' => k (.aff e')
  | .u32 e => forceAff3_2DK e fun e' => k (.u32 e')
  | .par e => forceAff3_2DK e fun e' => k (.par e')
  | .parOff o e => forceAff3_2DK o fun o' => forceAff3_2DK e fun e' => k (.parOff o' e')
  | .mod4 e => forceAff3_2DK e fun e' => k (.mod4 e')
  | .slot b s => forceNat2DK b fun b' => forceNat2DK s fun s' => k (.slot b' s')
  | .anyInt => k .anyInt

private theorem forceSymVal2DK_eq {α : Type} (v : SymVal) (k : SymVal → α) : forceSymVal2DK v k = k v := by
  cases v <;> simp [forceSymVal2DK, forceAff3_2DK_eq, forceNat2DK_eq]

private def forceAtoms2DK {α : Type} :
    List (SymTerm × SymVal) → List (SymTerm × SymVal) → (List (SymTerm × SymVal) → α) → α
  | [], acc, k => revList2DK acc [] k
  | (t, v) :: ps, acc, k => forceSymVal2DK v fun v' => forceAtoms2DK ps ((t, v') :: acc) k

private theorem forceAtoms2DK_eq {α : Type} :
    ∀ (xs acc : List (SymTerm × SymVal)) (k : List (SymTerm × SymVal) → α),
      forceAtoms2DK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forceAtoms2DK, revList2DK_eq]
  | (t, v) :: ps, acc, k => by
    unfold forceAtoms2DK; rw [forceSymVal2DK_eq, forceAtoms2DK_eq]; simp [List.reverse_cons, List.append_assoc]

def ChunkTable2D.get {α : Type} (t : ChunkTable2D α) (i : Nat) : Option α :=
  ((t[i / 64]?).bind (·[(i / 8) % 8]?)).bind (·[i % 8]?)

private theorem ChunkTable2D.get_ofList {α : Type} (xs : List α) (i : Nat) :
    ChunkTable2D.get (ChunkTable2D.ofList xs) i = xs[i]? := by
  unfold ChunkTable2D.get ChunkTable2D.ofList
  have hdiv : i / 64 = (i / 8) / 8 := by omega
  rw [hdiv, getElem?_split8_2d (split8_2d xs) (i / 8), getElem?_split8_2d xs i]

/-- Multi-hop 2D synchronization chain with optional warpgroup-wide WGMMA bridge. -/
structure Chain2D where
  hops      : List Hop2D
  midTids   : List Nat := []
  wgBridge? : Option WgBridge2D := none
  deriving BEq, DecidableEq, Repr, Inhabited

def checkHop2D (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D) (jDom xDom : LinDom3)
    (h : Hop2D) : Bool :=
  match ChunkTable2D.get anchors h.srcId, ChunkTable2D.get anchors h.dstId with
  | some aS, some aD =>
    checkAnchorInBounds2D gMetas jDom xDom aS h.srcJRef h.srcXRef &&
    checkAnchorInBounds2D gMetas jDom xDom aD h.dstJRef h.dstXRef &&
    !aS.isWait && aD.isWait && !aD.isCopy && aS.wgId? == aD.wgId? &&
    match aS.wgId? with
    | none =>
      aS.objId == aD.objId &&
      (aff3At2D aS.numAff aS.innerIdx?.isSome h.srcJRef h.srcXRef).leOn
        (aff3At2D aD.numAff aD.innerIdx?.isSome h.dstJRef h.dstXRef) jDom xDom
    | some _ => false
  | _, _ => false

def checkHops2D (S : DlfSummary) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (jDom xDom : LinDom3) : List Hop2D → List Nat → Bool
  | [h], [] => checkHop2D gMetas anchors jDom xDom h
  | h₁ :: h₂ :: rest, tMid :: restT =>
    checkHop2D gMetas anchors jDom xDom h₁ &&
    (match ChunkTable2D.get anchors h₁.dstId, ChunkTable2D.get anchors h₂.srcId with
     | some aD₁, some aS₂ =>
       match S.groups[aD₁.grpIdx]? with
       | some gM =>
         gM.threads.contains tMid &&
         checkSlotLe2D gMetas jDom xDom aD₁ h₁.dstJRef h₁.dstXRef aS₂ h₂.srcJRef h₂.srcXRef
       | none => false
     | _, _ => false) &&
    checkHops2D S gMetas anchors jDom xDom (h₂ :: rest) restT
  | _, _ => false

def checkChain2D (S : DlfSummary) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (jDom xDom : LinDom3) (ch : Chain2D) : Bool :=
  checkHops2D S gMetas anchors jDom xDom ch.hops ch.midTids &&
  match ch.wgBridge? with
  | none => true
  | some wb =>
    match ch.hops.head? with
    | none => false
    | some hF =>
      match ChunkTable2D.get anchors hF.srcId, ChunkTable2D.get anchors wb.issId, ChunkTable2D.get anchors wb.waitId with
      | some aF, some aI, some aW =>
        match S.groups[aW.grpIdx]? with
        | none => false
        | some gW =>
          checkAnchorInBounds2D gMetas jDom xDom aI wb.issJRef wb.issXRef &&
          checkAnchorInBounds2D gMetas jDom xDom aW wb.waitJRef wb.waitXRef &&
          !aI.isCopy && !aI.isWait && !aW.isCopy && aW.isWait &&
          aI.wgId?.isSome && aI.wgId? == aW.wgId? &&
          (aff3At2D aI.numAff aI.innerIdx?.isSome wb.issJRef wb.issXRef).leOn
            (aff3At2D aW.numAff aW.innerIdx?.isSome wb.waitJRef wb.waitXRef) jDom xDom &&
          (aff3At2D aW.numAff aW.innerIdx?.isSome wb.waitJRef wb.waitXRef).leOn
            (aff3At2D aI.numAff aI.innerIdx?.isSome wb.issJRef wb.issXRef) jDom xDom &&
          gW.threads.contains wb.electTid &&
          checkSlotLe2D gMetas jDom xDom aW wb.waitJRef wb.waitXRef aF hF.srcJRef hF.srcXRef
      | _, _, _ => false

/-- Linear expressions `(k0?, k1?)` for an anchor `a` evaluated at `(jr, xr)`. -/
def anchorIterExprs2D (gMetas : List GroupLoopMeta2D) (a : Anchor2D) (jr : JRef) (xr : XRef) :
    Option LinExpr3 × Option LinExpr3 :=
  if a.sec == 1 then
    let p0 := (gMetas[a.grpIdx]?.map (·.outerUnrollP)).getD 1
    let e0 := (jr.toLinExpr3.mulC (p0 : ℤ)).add (.const (a.outerPhase : ℤ))
    let e1? :=
      if a.innerIdx?.isSome then
        some ((xr.toLinExpr3.mulC (a.innerP : ℤ)).add (.const (a.innerPhase : ℤ)))
      else none
    (some e0, e1?)
  else (none, none)

private theorem anchor_aJ_zero_of_ne1 {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} {a : Anchor2D}
    (haChk : checkAnchor2D S D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hne : a.sec ≠ 1) : a.numAff.aJ = 0 := by
  unfold checkAnchor2D at haChk
  cases hg : S.groups[a.grpIdx]? with
  | none => rw [hg] at haChk; simp at haChk
  | some g =>
    cases hgm : gMetas[a.grpIdx]? with
    | none => rw [hg, hgm] at haChk; simp at haChk
    | some gm =>
      rw [hg, hgm] at haChk; dsimp only at haChk
      cases hsp : splitGroupItems2D g.items with
      | none => rw [hsp] at haChk; simp at haChk
      | some trp =>
        rcases trp with ⟨pre, lp?, post⟩
        rw [hsp] at haChk; dsimp only at haChk
        cases hs : a.sec with
        | zero =>
          rw [hs] at haChk; simp only [Bool.and_eq_true, beq_iff_eq] at haChk
          exact haChk.1.1.2
        | succ s1 =>
          cases s1 with
          | zero => exact absurd hs hne
          | succ s2 =>
            cases s2 with
            | zero =>
              rw [hs] at haChk; simp only [Bool.and_eq_true, beq_iff_eq] at haChk
              exact haChk.1.1.2
            | succ _ => rw [hs] at haChk; simp at haChk

private theorem checkSlotLe2D_sound {gMetas : List GroupLoopMeta2D} {jDom xDom : LinDom3}
    {a₁ a₂ : Anchor2D} {jr₁ jr₂ : JRef} {xr₁ xr₂ : XRef}
    {q : Nat} {j₁ j₂ x₁ x₂ : ℤ} {warpTid? : Option Nat} {t : Nat} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {pre post : List SyncItemSummary} {lp? : Option (Nat × SymTerm × SymTerm × List SyncItemSummary)}
    {gm : GroupLoopMeta2D}
    (hslot : checkSlotLe2D gMetas jDom xDom a₁ jr₁ xr₁ a₂ jr₂ xr₂ = true)
    (hjD : jDom.Holds q j₁ j₂) (hxD : xDom.Holds 1 x₁ x₂)
    (hgm : gMetas[a₁.grpIdx]? = some gm)
    (hj1nn : a₁.sec = 1 → 0 ≤ jr₁.eval q j₁ j₂) (hj2nn : a₂.sec = 1 → 0 ≤ jr₂.eval q j₁ j₂)
    (hx1nn : a₁.innerIdx?.isSome = true → 0 ≤ xr₁.eval x₁ x₂)
    (hx2nn : a₂.innerIdx?.isSome = true → 0 ≤ xr₂.eval x₁ x₂)
    (hv1 : ValidCtaSlot2D warpTid? t env M₀ pre lp? post a₁.sec
      (gm.outerUnrollP * (jr₁.eval q j₁ j₂).toNat + a₁.outerPhase) a₁.itemIdx
      (a₁.innerIdx?.map fun ii => (a₁.innerP * (xr₁.eval x₁ x₂).toNat + a₁.innerPhase, ii)) a₁.actSub) :
    groupCtaPos2D warpTid? t env M₀ pre lp? post a₁.sec
      (gm.outerUnrollP * (jr₁.eval q j₁ j₂).toNat + a₁.outerPhase) a₁.itemIdx
      (a₁.innerIdx?.map fun ii => (a₁.innerP * (xr₁.eval x₁ x₂).toNat + a₁.innerPhase, ii)) a₁.actSub ≤
    groupCtaPos2D warpTid? t env M₀ pre lp? post a₂.sec
      (gm.outerUnrollP * (jr₂.eval q j₁ j₂).toNat + a₂.outerPhase) a₂.itemIdx
      (a₂.innerIdx?.map fun ii => (a₂.innerP * (xr₂.eval x₁ x₂).toNat + a₂.innerPhase, ii)) a₂.actSub := by
  unfold checkSlotLe2D at hslot
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hslot
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hsec1⟩, hsec2⟩, hcmp⟩ := hslot
  refine groupCtaPos2D_le_of_slot hsec1 hsec2 ?_ hv1
  clear hv1
  by_cases hsLt : a₁.sec < a₂.sec
  · exact Or.inl hsLt
  · simp only [hsLt, ↓reduceIte] at hcmp
    by_cases hsGt : a₂.sec < a₁.sec
    · simp [hsGt] at hcmp
    · simp only [hsGt, ↓reduceIte] at hcmp
      have hsEq : a₁.sec = a₂.sec := by omega
      right; refine ⟨hsEq, ?_⟩
      by_cases hs1 : a₁.sec = 1
      · simp only [hs1, ↓reduceIte, hgm] at hcmp
        have h1nn := hj1nn hs1
        have h2nn := hj2nn (hsEq ▸ hs1)
        have hto1 : ((jr₁.eval q j₁ j₂).toNat : ℤ) = jr₁.eval q j₁ j₂ := Int.toNat_of_nonneg h1nn
        have hto2 : ((jr₂.eval q j₁ j₂).toNat : ℤ) = jr₂.eval q j₁ j₂ := Int.toNat_of_nonneg h2nn
        have hk0Eval1 : ((gm.outerUnrollP * (jr₁.eval q j₁ j₂).toNat + a₁.outerPhase : Nat) : ℤ) =
            ((jr₁.toLinExpr3.mulC (gm.outerUnrollP : ℤ)).add (.const (a₁.outerPhase : ℤ))).eval q j₁ j₂ := by
          simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const, JRef.eval] at hto1 ⊢
          push_cast; rw [hto1]; ring
        have hk0Eval2 : ((gm.outerUnrollP * (jr₂.eval q j₁ j₂).toNat + a₂.outerPhase : Nat) : ℤ) =
            ((jr₂.toLinExpr3.mulC (gm.outerUnrollP : ℤ)).add (.const (a₂.outerPhase : ℤ))).eval q j₁ j₂ := by
          simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const, JRef.eval] at hto2 ⊢
          push_cast; rw [hto2]; ring
        rcases Bool.or_eq_true_iff.mp hcmp with hk0Lt | hk0EqRest
        · left; refine ⟨hs1, ?_⟩
          have := LinExpr3.ltOn_sound hk0Lt hjD; omega
        · simp only [Bool.and_eq_true] at hk0EqRest
          obtain ⟨⟨hle1, hle2⟩, hitem⟩ := hk0EqRest
          have hz1 := LinExpr3.leOn_sound hle1 hjD
          have hz2 := LinExpr3.leOn_sound hle2 hjD
          have hk0Eq : gm.outerUnrollP * (jr₁.eval q j₁ j₂).toNat + a₁.outerPhase =
              gm.outerUnrollP * (jr₂.eval q j₁ j₂).toNat + a₂.outerPhase := by omega
          right; refine ⟨Or.inr hk0Eq, ?_⟩
          rcases Bool.or_eq_true_iff.mp hitem with hidxLt | hidxEqRest
          · exact Or.inl (decide_eq_true_eq.mp hidxLt)
          · obtain ⟨hidxEqB, hinCmp⟩ := Bool.and_eq_true_iff.mp hidxEqRest
            right; refine ⟨beq_iff_eq.mp hidxEqB, ?_⟩
            cases hi1 : a₁.innerIdx? with
            | none =>
              cases hi2 : a₂.innerIdx? with
              | none =>
                rw [hi1, hi2] at hinCmp
                simp only [Option.map_none]
                exact decide_eq_true_eq.mp hinCmp
              | some _ => rw [hi1, hi2] at hinCmp; simp at hinCmp
            | some i₁ =>
              cases hi2 : a₂.innerIdx? with
              | none => rw [hi1, hi2] at hinCmp; simp at hinCmp
              | some i₂ =>
                rw [hi1, hi2] at hinCmp; simp only [Option.map_some]
                have hx1 := hx1nn (by simp [hi1])
                have hx2 := hx2nn (by simp [hi2])
                have htx1 : ((xr₁.eval x₁ x₂).toNat : ℤ) = xr₁.eval x₁ x₂ := Int.toNat_of_nonneg hx1
                have htx2 : ((xr₂.eval x₁ x₂).toNat : ℤ) = xr₂.eval x₁ x₂ := Int.toNat_of_nonneg hx2
                have hk1Eval1 : ((a₁.innerP * (xr₁.eval x₁ x₂).toNat + a₁.innerPhase : Nat) : ℤ) =
                    ((xr₁.toLinExpr3.mulC (a₁.innerP : ℤ)).add (.const (a₁.innerPhase : ℤ))).eval 1 x₁ x₂ := by
                  simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const, XRef.eval, Nat.cast_one] at htx1 ⊢
                  push_cast; rw [htx1]; ring
                have hk1Eval2 : ((a₂.innerP * (xr₂.eval x₁ x₂).toNat + a₂.innerPhase : Nat) : ℤ) =
                    ((xr₂.toLinExpr3.mulC (a₂.innerP : ℤ)).add (.const (a₂.innerPhase : ℤ))).eval 1 x₁ x₂ := by
                  simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const, XRef.eval, Nat.cast_one] at htx2 ⊢
                  push_cast; rw [htx2]; ring
                rcases Bool.or_eq_true_iff.mp hinCmp with hk1Lt | hk1EqRest
                · left; have := LinExpr3.ltOn_sound hk1Lt hxD; omega
                · simp only [Bool.and_eq_true] at hk1EqRest
                  obtain ⟨⟨hl1, hl2⟩, hsub⟩ := hk1EqRest
                  have hxLe1 := LinExpr3.leOn_sound hl1 hxD
                  have hxLe2 := LinExpr3.leOn_sound hl2 hxD
                  right; refine ⟨by omega, ?_⟩
                  rcases Bool.or_eq_true_iff.mp hsub with hiLt | hiEqSub
                  · exact Or.inl (decide_eq_true_eq.mp hiLt)
                  · obtain ⟨hiEqB, hsubLe⟩ := Bool.and_eq_true_iff.mp hiEqSub
                    exact Or.inr ⟨beq_iff_eq.mp hiEqB, decide_eq_true_eq.mp hsubLe⟩
      · simp only [hs1, ↓reduceIte, Bool.and_eq_true] at hcmp
        obtain ⟨⟨hi1N, hi2N⟩, hitem⟩ := hcmp
        have hi1 : a₁.innerIdx? = none := Option.isNone_iff_eq_none.mp hi1N
        have hi2 : a₂.innerIdx? = none := Option.isNone_iff_eq_none.mp hi2N
        right; refine ⟨Or.inl hs1, ?_⟩
        rcases Bool.or_eq_true_iff.mp hitem with hidxLt | hidxEqSub
        · exact Or.inl (decide_eq_true_eq.mp hidxLt)
        · obtain ⟨hidxEqB, hsubLe⟩ := Bool.and_eq_true_iff.mp hidxEqSub
          right; refine ⟨beq_iff_eq.mp hidxEqB, ?_⟩
          simp only [hi1, hi2, Option.map_none]
          exact decide_eq_true_eq.mp hsubLe

/-- Soundness of `checkChain2D`: produces a genuine `S.SyncBefore` proof (`SyncModel.BeforeWhen` witness
with `EvAtOrAfterDone` branch 1/2/3 or synchronous `ProgramPosLe`, `EvAtOrBeforeStart`, and proxy-fence
obligation for generic→async pairs)! -/
theorem syncBefore_of_chain2D
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {jDom xDom : LinDom3} {ch : Chain2D}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat} {j₁ j₂ x₁ x₂ : ℤ}
    {a₁ a₂ : SharedAccessSummary} {t₁ t₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {hFirst hLast : Hop2D} {aFirst aLast : Anchor2D} {g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true)
    (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds 0 q 0)
    (hjD : jDom.Holds q j₁ j₂) (hxD : xDom.Holds 1 x₁ x₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, ChunkTable2D.get anchors id = some a →
      checkAnchor2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hchChk : checkChain2D S.sync gMetas anchors jDom xDom ch = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hRP : ∀ (id : Nat) (a : Anchor2D), ChunkTable2D.get anchors id = some a →
      a.isWait = true → a.isCopy = false → a.wgId? = none →
      (a.objId % 5 = 1 ∨ a.objId % 5 = 4) →
      ∀ (g : SyncGroupSummary) (t : Nat), S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
        ∀ (ht : t < S.sync.numSyncThreads L cid M₀ cuts),
          (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, ht⟩)
    (hFirstEq : ch.hops.head? = some hFirst)
    (hLastEq : ch.hops.getLast? = some hLast)
    (haFirstEq : ChunkTable2D.get anchors hFirst.srcId = some aFirst)
    (haLastEq : ChunkTable2D.get anchors hLast.dstId = some aLast)
    (hg₂ : S.sync.groups[aLast.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hStart :
      let k0L := (gMetas[aLast.grpIdx]?.map (·.outerUnrollP)).getD 1 * (hLast.dstJRef.eval q j₁ j₂).toNat + aLast.outerPhase
      let k1L := aLast.innerP * (hLast.dstXRef.eval x₁ x₂).toNat + aLast.innerPhase
      let itL : List (Nat × Nat) :=
        if aLast.sec = 1 then
          match aLast.innerIdx? with | none => [(0, k0L)] | some _ => [(1, k1L), (0, k0L)]
        else []
      aLast.isCopy = false ∧ ProgramPosLt aLast.path itL a₂.syncPath iters₂)
    (hDone :
      match ch.wgBridge? with
      | none =>
        ∃ g₁, S.sync.groups[aFirst.grpIdx]? = some g₁ ∧ t₁ ∈ g₁.threads ∧
          let k0F := (gMetas[aFirst.grpIdx]?.map (·.outerUnrollP)).getD 1 * (hFirst.srcJRef.eval q j₁ j₂).toNat + aFirst.outerPhase
          let k1F := aFirst.innerP * (hFirst.srcXRef.eval x₁ x₂).toNat + aFirst.innerPhase
          let itF : List (Nat × Nat) :=
            if aFirst.sec = 1 then
              match aFirst.innerIdx? with | none => [(0, k0F)] | some _ => [(1, k1F), (0, k0F)]
            else []
          if a₁.engine then
            (aFirst.isCopy = true ∧
              (aFirst.path = a₁.syncPath ∨
               (a₁.donePath ≠ [] ∧ S.sync.hasCopyOpAt a₁.group a₁.syncPath = false ∧ aFirst.path = a₁.donePath)) ∧
              ∀ d, itF.lookup d = iters₁.lookup d) ∨
            (a₁.donePath ≠ [] ∧ S.sync.hasCopyOpAt a₁.group a₁.syncPath = false ∧ aFirst.isCopy = false ∧
              ProgramPosLe a₁.donePath (DlfSummary.shiftDoneIters a₁.doneDelta iters₁) aFirst.path itF)
          else
            (aFirst.isCopy = false ∧ ProgramPosLe a₁.syncPath iters₁ aFirst.path itF)
      | some wb =>
        a₁.engine = true ∧ S.sync.hasCopyOpAt a₁.group a₁.syncPath = false ∧
        ∃ aI g₁, ChunkTable2D.get anchors wb.issId = some aI ∧ S.sync.groups[aI.grpIdx]? = some g₁ ∧ t₁ ∈ g₁.threads ∧
          let k0I := (gMetas[aI.grpIdx]?.map (·.outerUnrollP)).getD 1 * (wb.issJRef.eval q j₁ j₂).toNat + aI.outerPhase
          let k1I := aI.innerP * (wb.issXRef.eval x₁ x₂).toNat + aI.innerPhase
          let itI : List (Nat × Nat) :=
            if aI.sec = 1 then
              match aI.innerIdx? with | none => [(0, k0I)] | some _ => [(1, k1I), (0, k0I)]
            else []
          ProgramPosLe a₁.syncPath iters₁ aI.path itI)
    (hProxy : a₁.async = false → a₂.async = true →
      match ch.wgBridge? with
      | none =>
        let k0F := (gMetas[aFirst.grpIdx]?.map (·.outerUnrollP)).getD 1 * (hFirst.srcJRef.eval q j₁ j₂).toNat + aFirst.outerPhase
        let k1F := aFirst.innerP * (hFirst.srcXRef.eval x₁ x₂).toNat + aFirst.innerPhase
        let itF : List (Nat × Nat) :=
          if aFirst.sec = 1 then
            match aFirst.innerIdx? with | none => [(0, k0F)] | some _ => [(1, k1F), (0, k0F)]
          else []
        aFirst.isCopy = false ∧
        ∃ f ∈ S.proxyFences, ∃ itFn : List (Nat × Nat),
          f.group = a₁.group ∧
          S.ActiveProxyFence L cid M₀ cuts f t₁ itFn ∧
          ProgramOrderLt a₁.syncPath a₁.syncOrder iters₁ f.syncPath f.syncOrder itFn ∧
          ProgramPosLe f.syncPath itFn aFirst.path itF
      | some _ => False) :
    S.SyncBefore L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  -- Helper: extract concrete `SyncEv` from `(a, jr, xr, t)` given `checkAnchorInBounds2D`
  have extractEv : ∀ (a : Anchor2D) (jr : JRef) (xr : XRef) (t : Nat) (g : SyncGroupSummary),
      checkAnchor2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true →
      checkAnchorInBounds2D gMetas jDom xDom a jr xr = true →
      S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
      ∃ gm, gMetas[a.grpIdx]? = some gm ∧
        let jN := (jr.eval q j₁ j₂).toNat
        let xN := (xr.eval x₁ x₂).toNat
        let k0 := gm.outerUnrollP * jN + a.outerPhase
        let k1 := a.innerP * xN + a.innerPhase
        let iters : List (Nat × Nat) :=
          if a.sec = 1 then match a.innerIdx? with | none => [(0, k0)] | some _ => [(1, k1), (0, k0)]
          else []
        let tag : SyncActTag := { issuerTid := t, path := a.path, iters, isCopy := a.isCopy, releasing := !(a.wgId?.isSome && !a.isWait) }
        let numVal := (aff3At2D a.numAff a.innerIdx?.isSome jr xr).eval q j₁ j₂ x₁ x₂
        ∃ (e : SyncEv (S.sync.numSyncThreads L cid M₀ cuts)),
          S.sync.eventTag? L cid M₀ cuts e = some tag ∧
          (match a.wgId? with
           | none =>
             (S.sync.syncPlan L cid M₀ cuts).num e = numVal ∧
             (if a.isWait then
                a.isCopy = false ∧
                ((∃ p, (S.sync.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitParity a.objId p)) ∨
                 ((a.objId % 5 = 1 ∨ a.objId % 5 = 4) ∧
                  (S.sync.syncModel L cid M₀ cuts).act e.1 e.2 = some (.waitRound a.objId)))
              else (S.sync.syncModel L cid M₀ cuts).contribObj? e = some a.objId)
           | some w =>
             (S.sync.syncPlan L cid M₀ cuts).num e = 0 ∧
             0 ≤ numVal ∧
             (S.sync.syncModel L cid M₀ cuts).act e.1 e.2 =
               some (if a.isWait then .waitParity (wgObjId w numVal.toNat) 0
                     else .contrib (wgObjId w numVal.toNat) 1)) ∧
          (a.sec = 1 → 0 ≤ jr.eval q j₁ j₂) ∧
          (a.innerIdx?.isSome = true → 0 ≤ xr.eval x₁ x₂) ∧
          (a.isCopy = false → e.1.1 = t ∧
            ∃ pre lp? post, splitGroupItems2D g.items = some (pre, lp?, post) ∧
              e.2 = groupCtaPos2D (if S.sync.explicitWarpSync then some t else none) t (cutThreadEnv cuts L cid t) M₀ pre lp? post a.sec k0 a.itemIdx
                (a.innerIdx?.map fun ii => (k1, ii)) a.actSub ∧
              ValidCtaSlot2D (if S.sync.explicitWarpSync then some t else none) t (cutThreadEnv cuts L cid t) M₀ pre lp? post a.sec k0 a.itemIdx
                (a.innerIdx?.map fun ii => (k1, ii)) a.actSub) := by
    intro a jr xr t g haC hib hgG htG
    unfold checkAnchorInBounds2D at hib
    cases hgm : gMetas[a.grpIdx]? with
    | none => rw [hgm] at hib; cases hib
    | some gm =>
      rw [hgm] at hib; dsimp only at hib
      obtain ⟨houtB, hinB⟩ := Bool.and_eq_true_iff.mp hib
      have hjnn : a.sec = 1 → 0 ≤ jr.eval q j₁ j₂ := by
        intro hs1; simp only [hs1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at houtB
        exact LinExpr3.nonnegOn_sound houtB.1 hjD
      have hjLt : a.sec = 1 → (gm.outerUnrollP * (jr.eval q j₁ j₂).toNat + a.outerPhase : ℤ) <
          gm.outerTripsQ * (q : ℤ) + gm.outerTripsC := by
        intro hs1; simp only [hs1, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at houtB
        have hlt := LinExpr3.ltOn_sound houtB.2 hjD
        have hto : ((jr.eval q j₁ j₂).toNat : ℤ) = jr.eval q j₁ j₂ := Int.toNat_of_nonneg (hjnn hs1)
        simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const] at hlt
        unfold JRef.eval at hto
        have : (gm.outerUnrollP : ℤ) * ((jr.eval q j₁ j₂).toNat : ℤ) + (a.outerPhase : ℤ) <
            gm.outerTripsQ * (q : ℤ) + gm.outerTripsC := by
          unfold JRef.eval; rw [hto]; simp only [LinExpr3.eval] at hto ⊢; linarith
        simpa [Nat.cast_add, Nat.cast_mul] using this
      have hxnn : a.innerIdx?.isSome = true → 0 ≤ xr.eval x₁ x₂ := by
        intro hi; simp only [hi, ↓reduceIte, Bool.and_eq_true] at hinB
        exact LinExpr3.nonnegOn_sound hinB.1 hxD
      have hxLe : a.innerIdx?.isSome = true → (xr.eval x₁ x₂).toNat ≤ a.innerXMax := by
        intro hi; simp only [hi, ↓reduceIte, Bool.and_eq_true] at hinB
        have hle := LinExpr3.leOn_sound hinB.2 hxD
        have hto : ((xr.eval x₁ x₂).toNat : ℤ) = xr.eval x₁ x₂ := Int.toNat_of_nonneg (hxnn hi)
        simp only [LinExpr3.eval, LinExpr3.const, zero_mul, zero_add, Nat.cast_one] at hle
        unfold XRef.eval at hto; simp only [LinExpr3.eval, Nat.cast_one] at hto
        have hleZ : ((xr.eval x₁ x₂).toNat : ℤ) ≤ (a.innerXMax : ℤ) := by
          unfold XRef.eval; simp only [LinExpr3.eval, Nat.cast_one]; linarith
        exact_mod_cast hleZ
      have hgmC := hgmAll a.grpIdx g gm hgG hgm
      obtain ⟨e, htag, hactNum, hcta⟩ := exists_syncEv_of_anchor2D hnoSym hdisj hD0 htmaps huniTop hatomsTop0
        hgG hgm hgmC haC htG hjLt hxLe
      have hnumEq : a.numAff.eval (if a.innerIdx?.isSome then ((xr.eval x₁ x₂).toNat : ℤ) else 0) q
          (jr.eval q j₁ j₂).toNat = (aff3At2D a.numAff a.innerIdx?.isSome jr xr).eval q j₁ j₂ x₁ x₂ := by
        rw [aff3At2D_eval]; unfold Aff3.eval
        have hX : a.numAff.aX * (if a.innerIdx?.isSome = true then ((xr.eval x₁ x₂).toNat : ℤ) else 0) =
            a.numAff.aX * (if a.innerIdx?.isSome = true then xr.eval x₁ x₂ else 0) := by
          cases hi : a.innerIdx?.isSome with
          | false => rfl
          | true => simp [Int.toNat_of_nonneg (hxnn hi)]
        have hJ : a.numAff.aJ * ((jr.eval q j₁ j₂).toNat : ℤ) = a.numAff.aJ * jr.eval q j₁ j₂ := by
          by_cases hs1 : a.sec = 1
          · rw [Int.toNat_of_nonneg (hjnn hs1)]
          · have haJ0 := anchor_aJ_zero_of_ne1 haC hs1; simp [haJ0]
        omega
      refine ⟨gm, rfl, e, htag, ?_, hjnn, hxnn, hcta⟩
      rw [← hnumEq]; exact hactNum
  -- Helper: single hop produces `M.BeforeWhen P (memPhaseAllow ...) eS eD`
  have hopBefore : ∀ {h : Hop2D} {aS aD : Anchor2D} {gS gD : SyncGroupSummary} {tS tD : Nat},
      checkHop2D gMetas anchors jDom xDom h = true →
      ChunkTable2D.get anchors h.srcId = some aS → ChunkTable2D.get anchors h.dstId = some aD →
      S.sync.groups[aS.grpIdx]? = some gS → tS ∈ gS.threads →
      S.sync.groups[aD.grpIdx]? = some gD → tD ∈ gD.threads →
      ∃ gmS gmD eS eD,
        gMetas[aS.grpIdx]? = some gmS ∧ gMetas[aD.grpIdx]? = some gmD ∧
        let jS := (h.srcJRef.eval q j₁ j₂).toNat; let xS := (h.srcXRef.eval x₁ x₂).toNat
        let jD := (h.dstJRef.eval q j₁ j₂).toNat; let xD := (h.dstXRef.eval x₁ x₂).toNat
        let k0S := gmS.outerUnrollP * jS + aS.outerPhase; let k1S := aS.innerP * xS + aS.innerPhase
        let k0D := gmD.outerUnrollP * jD + aD.outerPhase; let k1D := aD.innerP * xD + aD.innerPhase
        let itS : List (Nat × Nat) :=
          if aS.sec = 1 then match aS.innerIdx? with | none => [(0, k0S)] | some _ => [(1, k1S), (0, k0S)] else []
        let itD : List (Nat × Nat) :=
          if aD.sec = 1 then match aD.innerIdx? with | none => [(0, k0D)] | some _ => [(1, k1D), (0, k0D)] else []
        S.sync.eventTag? L cid M₀ cuts eS = some { issuerTid := tS, path := aS.path, iters := itS, isCopy := aS.isCopy } ∧
        S.sync.eventTag? L cid M₀ cuts eD = some { issuerTid := tD, path := aD.path, iters := itD, isCopy := aD.isCopy } ∧
        (aS.sec = 1 → 0 ≤ h.srcJRef.eval q j₁ j₂) ∧ (aS.innerIdx?.isSome = true → 0 ≤ h.srcXRef.eval x₁ x₂) ∧
        (aD.sec = 1 → 0 ≤ h.dstJRef.eval q j₁ j₂) ∧ (aD.innerIdx?.isSome = true → 0 ≤ h.dstXRef.eval x₁ x₂) ∧
        (aS.isCopy = false → eS.1.1 = tS ∧
          ∃ pre lp? post, splitGroupItems2D gS.items = some (pre, lp?, post) ∧
            eS.2 = groupCtaPos2D (if S.sync.explicitWarpSync then some tS else none) tS (cutThreadEnv cuts L cid tS) M₀ pre lp? post aS.sec k0S aS.itemIdx
              (aS.innerIdx?.map fun ii => (k1S, ii)) aS.actSub ∧
            ValidCtaSlot2D (if S.sync.explicitWarpSync then some tS else none) tS (cutThreadEnv cuts L cid tS) M₀ pre lp? post aS.sec k0S aS.itemIdx
              (aS.innerIdx?.map fun ii => (k1S, ii)) aS.actSub) ∧
        (aD.isCopy = false → eD.1.1 = tD ∧
          ∃ pre lp? post, splitGroupItems2D gD.items = some (pre, lp?, post) ∧
            eD.2 = groupCtaPos2D (if S.sync.explicitWarpSync then some tD else none) tD (cutThreadEnv cuts L cid tD) M₀ pre lp? post aD.sec k0D aD.itemIdx
              (aD.innerIdx?.map fun ii => (k1D, ii)) aD.actSub ∧
            ValidCtaSlot2D (if S.sync.explicitWarpSync then some tD else none) tD (cutThreadEnv cuts L cid tD) M₀ pre lp? post aD.sec k0D aD.itemIdx
              (aD.innerIdx?.map fun ii => (k1D, ii)) aD.actSub) ∧
        (∃ aE, (S.sync.syncModel L cid M₀ cuts).act eS.1 eS.2 = some aE) ∧
        (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) eS eD := by
    intro h aS aD gS gD tS tD hhop haS haD hgS htS hgD htD
    unfold checkHop2D at hhop
    rw [haS, haD] at hhop; dsimp only at hhop
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hhop
    obtain ⟨⟨⟨⟨⟨⟨hibS, hibD⟩, hSwF⟩, hDwT⟩, hDcF⟩, hwgEq⟩, hobjNum⟩ := hhop
    obtain ⟨gmS, hgmS, eS, htagS, hactS, hjSnn, hxSnn, hctaS⟩ :=
      extractEv aS h.srcJRef h.srcXRef tS gS (hancAll h.srcId aS haS) hibS hgS htS
    obtain ⟨gmD, hgmD, eD, htagD, hactD, hjDnn, hxDnn, hctaD⟩ :=
      extractEv aD h.dstJRef h.dstXRef tD gD (hancAll h.dstId aD haD) hibD hgD htD
    have htDLt : tD < S.sync.ntid := (groups_find_of_disjoint hdisj hgD htD).1
    have heD1 : eD.1.1 = tD := (hctaD hDcF).1
    cases hwgS : aS.wgId? with
    | some _ => rw [hwgS] at hobjNum; cases hobjNum
    | none =>
      have hwgD : aD.wgId? = none := by rw [← hwgEq, hwgS]
      rw [hwgS] at hobjNum hactS; rw [hwgD] at hactD
      simp only [hwgS, Option.isSome_none, Bool.false_and, Bool.not_false] at htagS
      simp only [hwgD, Option.isSome_none, Bool.false_and, Bool.not_false] at htagD
      have hallow : ∀ i', S.sync.memPhaseAllow L cid M₀ cuts eS (eD.1, i') := by
        intro i'
        refine ⟨fun _ => heD1.symm ▸ htDLt, fun tag' htag' => ?_⟩
        rw [htagS, Option.some.injEq] at htag'; subst htag'; rfl
      refine ⟨gmS, gmD, eS, eD, hgmS, hgmD, htagS, htagD, hjSnn, hxSnn, hjDnn, hxDnn, hctaS, hctaD, ?_⟩
      obtain ⟨hoEqB, hleB⟩ := Bool.and_eq_true_iff.mp hobjNum
      have hoEq : aS.objId = aD.objId := beq_iff_eq.mp hoEqB
      have hleZ := Aff5.leOn_sound hleB hjD hxD
      simp only [hSwF, Bool.false_eq_true, ↓reduceIte] at hactS
      simp only [hDwT, ↓reduceIte] at hactD
      have hactE : ∃ aE, (S.sync.syncModel L cid M₀ cuts).act eS.1 eS.2 = some aE := by
        have hco := hactS.2
        unfold SyncModel.contribObj? SyncModel.actAt at hco
        cases hact : (S.sync.syncModel L cid M₀ cuts).act eS.1 eS.2 with
        | none => rw [hact] at hco; simp at hco
        | some aE => exact ⟨aE, rfl⟩
      refine ⟨hactE, ?_⟩
      rcases hactD.2.2 with ⟨p, hwp⟩ | ⟨hm5, hwr⟩
      · exact SyncModel.BeforeWhen.of_contrib_le_waitParity hE hW (hoEq ▸ hactS.2) hwp
          (by rw [hactS.1, hactD.1]; exact hleZ) hallow
      · have hrpD : (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) aD.objId eD.1 := by
          have hfin : eD.1 = ⟨tD, heD1 ▸ eD.1.2⟩ := Fin.ext heD1
          rw [hfin]
          exact hRP h.dstId aD haD hDwT hDcF hwgD hm5 gD tD hgD htD (heD1 ▸ eD.1.2)
        exact SyncModel.BeforeWhen.of_contrib_le_waitRound hE hrpD (hoEq ▸ hactS.2) hwr
          (by rw [hactS.1, hactD.1]; exact hleZ) hallow
  -- Induction over `hops` / `midTids`
  have hopsChain : ∀ (hops : List Hop2D) (mids : List Nat) (hF hL : Hop2D) (aF aL : Anchor2D)
      (gF gL : SyncGroupSummary) (tF tL : Nat),
      checkHops2D S.sync gMetas anchors jDom xDom hops mids = true →
      hops.head? = some hF → hops.getLast? = some hL →
      ChunkTable2D.get anchors hF.srcId = some aF → ChunkTable2D.get anchors hL.dstId = some aL →
      S.sync.groups[aF.grpIdx]? = some gF → tF ∈ gF.threads →
      S.sync.groups[aL.grpIdx]? = some gL → tL ∈ gL.threads →
      ∃ gmF gmL eF eL,
        gMetas[aF.grpIdx]? = some gmF ∧ gMetas[aL.grpIdx]? = some gmL ∧
        let jF := (hF.srcJRef.eval q j₁ j₂).toNat; let xF := (hF.srcXRef.eval x₁ x₂).toNat
        let jL := (hL.dstJRef.eval q j₁ j₂).toNat; let xL := (hL.dstXRef.eval x₁ x₂).toNat
        let k0F := gmF.outerUnrollP * jF + aF.outerPhase; let k1F := aF.innerP * xF + aF.innerPhase
        let k0L := gmL.outerUnrollP * jL + aL.outerPhase; let k1L := aL.innerP * xL + aL.innerPhase
        let itF : List (Nat × Nat) :=
          if aF.sec = 1 then match aF.innerIdx? with | none => [(0, k0F)] | some _ => [(1, k1F), (0, k0F)] else []
        let itL : List (Nat × Nat) :=
          if aL.sec = 1 then match aL.innerIdx? with | none => [(0, k0L)] | some _ => [(1, k1L), (0, k0L)] else []
        S.sync.eventTag? L cid M₀ cuts eF = some { issuerTid := tF, path := aF.path, iters := itF, isCopy := aF.isCopy } ∧
        S.sync.eventTag? L cid M₀ cuts eL = some { issuerTid := tL, path := aL.path, iters := itL, isCopy := aL.isCopy } ∧
        (aF.sec = 1 → 0 ≤ hF.srcJRef.eval q j₁ j₂) ∧ (aF.innerIdx?.isSome = true → 0 ≤ hF.srcXRef.eval x₁ x₂) ∧
        (aF.isCopy = false → eF.1.1 = tF ∧
          ∃ pre lp? post, splitGroupItems2D gF.items = some (pre, lp?, post) ∧
            eF.2 = groupCtaPos2D (if S.sync.explicitWarpSync then some tF else none) tF (cutThreadEnv cuts L cid tF) M₀ pre lp? post aF.sec k0F aF.itemIdx
              (aF.innerIdx?.map fun ii => (k1F, ii)) aF.actSub ∧
            ValidCtaSlot2D (if S.sync.explicitWarpSync then some tF else none) tF (cutThreadEnv cuts L cid tF) M₀ pre lp? post aF.sec k0F aF.itemIdx
              (aF.innerIdx?.map fun ii => (k1F, ii)) aF.actSub) ∧
        (∃ aE, (S.sync.syncModel L cid M₀ cuts).act eF.1 eF.2 = some aE) ∧
        (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) eF eL := by
    intro hops
    induction hops with
    | nil => intro _ _ _ _ _ _ _ _ _ h; simp [checkHops2D] at h
    | cons h1 rest ih =>
      intro mids hF hL aF aL gF gL tF tL hchk hFeq hLeq haF haL hgF htF hgL htL
      cases rest with
      | nil =>
        cases mids with
        | cons _ _ => simp [checkHops2D] at hchk
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hFeq; subst hFeq
          simp only [List.getLast?_singleton, Option.some.injEq] at hLeq; subst hLeq
          obtain ⟨gmS, gmD, eS, eD, hgmS, hgmD, htS, htD, hjS, hxS, _, _, hctaS, _, hactS, hbef⟩ :=
            hopBefore hchk haF haL hgF htF hgL htL
          exact ⟨gmS, gmD, eS, eD, hgmS, hgmD, htS, htD, hjS, hxS, hctaS, hactS, hbef⟩
      | cons h2 rest' =>
        cases mids with
        | nil => simp [checkHops2D] at hchk
        | cons tMid restT =>
          simp only [List.head?_cons, Option.some.injEq] at hFeq; subst hFeq
          have hLeq2 : (h2 :: rest').getLast? = some hL := by
            simpa [List.getLast?_cons_cons] using hLeq
          unfold checkHops2D at hchk
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨⟨hhop1, hmid⟩, hrestChk⟩ := hchk
          cases haD1 : ChunkTable2D.get anchors h1.dstId with
          | none => rw [haD1] at hmid; simp at hmid
          | some aD1 =>
            cases haS2 : ChunkTable2D.get anchors h2.srcId with
            | none => rw [haD1, haS2] at hmid; simp at hmid
            | some aS2 =>
              rw [haD1, haS2] at hmid; dsimp only at hmid
              cases hgM : S.sync.groups[aD1.grpIdx]? with
              | none => rw [hgM] at hmid; simp at hmid
              | some gM =>
                rw [hgM] at hmid; obtain ⟨htMidB, hslot⟩ := Bool.and_eq_true_iff.mp hmid
                have htMid : tMid ∈ gM.threads := List.contains_iff_mem.mp htMidB
                have hgrpEq : aD1.grpIdx = aS2.grpIdx := by
                  unfold checkSlotLe2D at hslot
                  simp only [Bool.and_eq_true, beq_iff_eq] at hslot; exact hslot.1.1.1.1.1
                have haD1nc : aD1.isCopy = false := by
                  unfold checkSlotLe2D at hslot
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hslot; exact hslot.1.1.1.1.2
                have haS2nc : aS2.isCopy = false := by
                  unfold checkSlotLe2D at hslot
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hslot; exact hslot.1.1.1.2
                obtain ⟨gmF, gmM, e1S, e1D, hgmF, hgmM, ht1S, _, hj1S, hx1S, hj1D, hx1D, hcta1S, hcta1D, hact1S, hbef1⟩ :=
                  hopBefore hhop1 haF haD1 hgF htF hgM htMid
                obtain ⟨gmM2, gmL, e2S, e2L, hgmM2, hgmL, _, ht2L, hj2S, hx2S, hcta2S, hact2S, hbef2⟩ :=
                  ih restT h2 hL aS2 aL gM gL tMid tL hrestChk rfl hLeq2 haS2 haL (hgrpEq ▸ hgM) htMid hgL htL
                obtain ⟨he1D1, pre1, lp1?, post1, hsp1, he1D2, hv1D⟩ := hcta1D haD1nc
                obtain ⟨he2S1, pre2, lp2?, post2, hsp2, he2S2, _⟩ := hcta2S haS2nc
                have hspEq : (pre1, lp1?, post1) = (pre2, lp2?, post2) := Option.some.inj (hsp1.symm.trans hsp2)
                rcases hspEq with ⟨rfl, rfl, rfl⟩
                have hgmEq : gmM = gmM2 := Option.some.inj (hgmM.symm.trans (hgrpEq ▸ hgmM2))
                subst hgmEq
                have hposLe : e1D.2 ≤ e2S.2 := by
                  rw [he1D2, he2S2]
                  exact checkSlotLe2D_sound hslot hjD hxD hgmM hj1D hj2S hx1D hx2S hv1D
                have hthEq : e1D.1 = e2S.1 := Fin.ext (he1D1.trans he2S1.symm)
                have hmidBef : (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) e1S e2S := by
                  rcases Nat.eq_or_lt_of_le hposLe with heq | hlt
                  · have : e1D = e2S := Prod.ext hthEq heq
                    rwa [← this]
                  · obtain ⟨aE2, haE2⟩ := hact2S
                    have hltLen : e2S.2 < ((S.sync.syncModel L cid M₀ cuts).prog e2S.1).length := SyncModel.act_lt haE2
                    have hprog : (S.sync.syncModel L cid M₀ cuts).BeforeWhen (S.sync.syncPlan L cid M₀ cuts) (S.sync.memPhaseAllow L cid M₀ cuts) e1D e2S := by
                      have : e1D = (e2S.1, e1D.2) := Prod.ext hthEq rfl
                      rw [this]; exact SyncModel.BeforeWhen.of_prog hlt hltLen
                    exact SyncModel.BeforeWhen.trans hbef1 hprog
                exact ⟨gmF, gmL, e1S, e2L, hgmF, hgmL, ht1S, ht2L, hj1S, hx1S, hcta1S, hact1S,
                  SyncModel.BeforeWhen.trans hmidBef hbef2⟩
  -- Unpack `checkChain2D` and build `EvAtOrAfterDone` + `EvAtOrBeforeStart` + proxy fence
  unfold checkChain2D at hchChk
  obtain ⟨hhopsChk, hwgChk⟩ := Bool.and_eq_true_iff.mp hchChk
  cases hwb : ch.wgBridge? with
  | none =>
    rw [hwb] at hDone hProxy
    obtain ⟨g₁, hg₁, ht₁, hDoneBody⟩ := hDone
    obtain ⟨gmF, gmL, c, w, hgmF, hgmL, hcTag, hwTag, _, _, _, _, hbef⟩ :=
      hopsChain ch.hops ch.midTids hFirst hLast aFirst aLast g₁ g₂ t₁ t₂ hhopsChk hFirstEq hLastEq haFirstEq haLastEq hg₁ ht₁ hg₂ ht₂
    right; refine ⟨c, w, ?_, ?_, hbef, ?_⟩
    · cases he : a₁.engine
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hDoneBody
        exact Or.inl ⟨_, hcTag, rfl, by simpa [he, hgmF] using hDoneBody⟩
      · simp only [he, ↓reduceIte] at hDoneBody
        rcases hDoneBody with h | h
        · exact Or.inr (Or.inr ⟨he, Or.inl ⟨_, hcTag, rfl, by simpa [hgmF] using h⟩⟩)
        · exact Or.inl ⟨_, hcTag, rfl, by simp only [he, ↓reduceIte]; exact Or.inr ⟨h.1, h.2.1, by simpa [hgmF] using h.2.2⟩⟩
    · refine ⟨_, hwTag, rfl, ?_⟩
      simpa [hgmL] using hStart
    · intro ha1F ha2T
      obtain ⟨hncF, f, hfMem, itFn, hfg, hfact, hltF, hleF⟩ := hProxy ha1F ha2T
      refine ⟨_, hcTag, rfl, hncF, f, hfMem, itFn, hfg, hfact, hltF, ?_⟩
      simpa [hgmF] using hleF
  | some wb =>
    rw [hwb] at hDone hwgChk hProxy; dsimp only at hwgChk
    obtain ⟨heng1, hnoCp1, aI, g₁, haI, hg₁, ht₁, hposI⟩ := hDone
    rw [hFirstEq] at hwgChk; dsimp only at hwgChk
    rw [haFirstEq, haI] at hwgChk
    cases haW : ChunkTable2D.get anchors wb.waitId with
    | none => rw [haW] at hwgChk; simp at hwgChk
    | some aW =>
      rw [haW] at hwgChk; dsimp only at hwgChk
      cases hgW : S.sync.groups[aW.grpIdx]? with
      | none => rw [hgW] at hwgChk; simp at hwgChk
      | some gW =>
        rw [hgW] at hwgChk
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hwgChk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hibI, hibW⟩, hIcF⟩, hIwF⟩, hWcF⟩, hWwT⟩, hIwgS⟩, hwgEq⟩, hle1B⟩, hle2B⟩, hteB⟩, hslotWF⟩ := hwgChk
        have hte : wb.electTid ∈ gW.threads := List.contains_iff_mem.mp hteB
        have hgrpWF : aW.grpIdx = aFirst.grpIdx := by
          unfold checkSlotLe2D at hslotWF
          simp only [Bool.and_eq_true, beq_iff_eq] at hslotWF; exact hslotWF.1.1.1.1.1
        have haFnc : aFirst.isCopy = false := by
          unfold checkSlotLe2D at hslotWF
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hslotWF; exact hslotWF.1.1.1.2
        obtain ⟨gmI, hgmI, eIss, htagI, hactI, _, _, _⟩ :=
          extractEv aI wb.issJRef wb.issXRef t₁ g₁ (hancAll wb.issId aI haI) hibI hg₁ ht₁
        obtain ⟨gmW, hgmW, eWait, htagW, hactW, hjWnn, hxWnn, hctaW⟩ :=
          extractEv aW wb.waitJRef wb.waitXRef wb.electTid gW (hancAll wb.waitId aW haW) hibW hgW hte
        obtain ⟨gmF, gmL, c, w, hgmF, hgmL, hcTag, hwTag, hjFnn, hxFnn, hctaF, _, hbef⟩ :=
          hopsChain ch.hops ch.midTids hFirst hLast aFirst aLast gW g₂ wb.electTid t₂ hhopsChk
            hFirstEq hLastEq haFirstEq haLastEq (hgrpWF ▸ hgW) hte hg₂ ht₂
        cases hwgI : aI.wgId? with
        | none => rw [hwgI] at hIwgS; simp at hIwgS
        | some wg =>
          have hwgW : aW.wgId? = some wg := by rw [← hwgEq, hwgI]
          rw [hwgI] at hactI; rw [hwgW] at hactW
          simp only [hIwF, Bool.false_eq_true, ↓reduceIte] at hactI
          simp only [hWwT, ↓reduceIte] at hactW
          have hle1 := Aff5.leOn_sound hle1B hjD hxD
          have hle2 := Aff5.leOn_sound hle2B hjD hxD
          have hrEq : (aff3At2D aI.numAff aI.innerIdx?.isSome wb.issJRef wb.issXRef).eval q j₁ j₂ x₁ x₂ =
              (aff3At2D aW.numAff aW.innerIdx?.isSome wb.waitJRef wb.waitXRef).eval q j₁ j₂ x₁ x₂ := by omega
          let r := ((aff3At2D aI.numAff aI.innerIdx?.isSome wb.issJRef wb.issXRef).eval q j₁ j₂ x₁ x₂).toNat
          have hcIss : (S.sync.syncModel L cid M₀ cuts).contribObj? eIss = some (wgObjId wg r) := by
            simp [SyncModel.contribObj?, SyncModel.actAt, hactI.2.2, r]
          have hwWait : (S.sync.syncModel L cid M₀ cuts).waitObj? eWait = some (wgObjId wg r) := by
            simp [SyncModel.waitObj?, SyncModel.actAt, hactW.2.2, hrEq, r]
          have hbefWg : (S.sync.syncModel L cid M₀ cuts).Before (S.sync.syncPlan L cid M₀ cuts) eIss eWait :=
            SyncModel.Before.of_edge (.phase hcIss hwWait (by rw [hactI.1, hactW.1]))
          obtain ⟨heW1, preW, lpW?, postW, hspW, heW2, hvW⟩ := hctaW hWcF
          obtain ⟨hc1, preF, lpF?, postF, hspF, hc2, _⟩ := hctaF haFnc
          have hspEq : (preW, lpW?, postW) = (preF, lpF?, postF) := Option.some.inj (hspW.symm.trans hspF)
          rcases hspEq with ⟨rfl, rfl, rfl⟩
          have hgmEq : gmW = gmF := Option.some.inj (hgmW.symm.trans (hgrpWF ▸ hgmF))
          subst hgmEq
          have hposLe : eWait.2 ≤ c.2 := by
            rw [heW2, hc2]
            exact checkSlotLe2D_sound hslotWF hjD hxD hgmW hjWnn hjFnn hxWnn hxFnn hvW
          have hthEq : eWait.1 = c.1 := Fin.ext (heW1.trans hc1.symm)
          right; refine ⟨c, w, ?_, ?_, hbef, fun ha1F ha2T => False.elim (hProxy ha1F ha2T)⟩
          · exact Or.inr (Or.inr ⟨heng1, Or.inr ⟨hnoCp1, _, hcTag, haFnc, eIss, eWait, _, _, wg, r, r,
              htagI, rfl, hIcF, by simpa [hgmI] using hposI, hactI.2.2,
              htagW, hWcF, by simpa [hrEq, r] using hactW.2.2, le_refl r, hbefWg, hthEq, hposLe⟩⟩)
          · refine ⟨_, hwTag, rfl, ?_⟩
            simpa [hgmL] using hStart

end SyncAnchors2D

/-! ## 5. 2D Case-Split DRF Checker & DeepGEMM Persistent Master Theorems (`CaseDrf2D`) -/

section CaseDrf2D
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Check that a term mentions neither `.iter _` nor `.accessPart` (and uses only env-independent operators). -/
def guardNoIterPart : SymTerm → Bool
  | .const _ => true
  | .var (.iter _) | .var .accessPart => false
  | .var _ => true
  | .app1 _ a => guardNoIterPart a
  | .app2 f a b => isCtaUniformFn2 f && guardNoIterPart a && guardNoIterPart b
  | .app3 f c a b => isCtaUniformFn3 f && guardNoIterPart c && guardNoIterPart a && guardNoIterPart b
  | .unknown => true

private theorem evalVal_congr_of_guardNoIterPart
    {env₁ env₂ : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (henv : ∀ v, v ≠ .accessPart → (∀ d, v ≠ .iter d) → env₁ v = env₂ v) :
    ∀ {e : SymTerm}, guardNoIterPart e = true →
      SymTerm.evalVal env₁ M₀ e = SymTerm.evalVal env₂ M₀ e
  | .const _, _ => rfl
  | .var v, h => by
    cases v with
    | iter _ => simp [guardNoIterPart] at h
    | accessPart => simp [guardNoIterPart] at h
    | _ => exact henv _ (by intro hx; cases hx) (fun _ hx => by cases hx)
  | .app1 f a, h => by
    simp only [guardNoIterPart] at h
    simp only [SymTerm.evalVal]; rw [evalVal_congr_of_guardNoIterPart (M₀ := M₀) henv h]
  | .app2 f a b, h => by
    simp only [guardNoIterPart, Bool.and_eq_true] at h
    have ha := evalVal_congr_of_guardNoIterPart (M₀ := M₀) henv h.1.2
    have hb := evalVal_congr_of_guardNoIterPart (M₀ := M₀) henv h.2
    have hf := h.1.1
    have hneA : ∀ v, v ≠ .accessPart → (∀ d, v ≠ .iter d) → env₁ v = env₂ v := henv
    have hfn : ∀ u v, Fn2.evalVal env₁ M₀ f u v = Fn2.evalVal env₂ M₀ f u v := by
      intro u v
      cases f <;> (try (simp [isCtaUniformFn2] at hf; done)) <;>
        (try rfl) <;>
        (cases u <;> cases v <;> simp [Fn2.evalVal, henv])
    simp only [SymTerm.evalVal, ha, hb]
    cases SymTerm.evalVal env₂ M₀ a with
    | none => rfl
    | some u =>
      cases SymTerm.evalVal env₂ M₀ b with
      | none => rfl
      | some v => exact hfn u v
  | .app3 f c a b, h => by
    simp only [guardNoIterPart, Bool.and_eq_true] at h
    have hc := evalVal_congr_of_guardNoIterPart (M₀ := M₀) henv h.1.1.2
    have ha := evalVal_congr_of_guardNoIterPart (M₀ := M₀) henv h.1.2
    have hb := evalVal_congr_of_guardNoIterPart (M₀ := M₀) henv h.2
    have hf := h.1.1.1
    cases f <;> (try (simp [isCtaUniformFn3] at hf; done)) <;>
      simp only [SymTerm.evalVal, hc, ha, hb]
  | .unknown, _ => rfl

private theorem evalVal_accessValEnv_of_guardNoIterPart
    {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {t p : Nat} {iters : List (Nat × Nat)}
    {e : SymTerm} (h : guardNoIterPart e = true) :
    SymTerm.evalVal (accessValEnv cuts L cid t p iters) M₀ e =
    SymTerm.evalVal (cutThreadEnv cuts L cid t) M₀ e :=
  evalVal_congr_of_guardNoIterPart (fun v hp hi => by
    cases v with
    | accessPart => exact absurd rfl hp
    | iter d => exact absurd rfl (hi d)
    | _ => rfl) h

private theorem evalVal_iterListEnv_of_guardNoIterPart
    {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {t : Nat} {iters : List (Nat × Nat)}
    {e : SymTerm} (h : guardNoIterPart e = true) :
    SymTerm.evalVal (iterListEnv (cutThreadEnv cuts L cid t) iters) M₀ e =
    SymTerm.evalVal (cutThreadEnv cuts L cid t) M₀ e :=
  evalVal_congr_of_guardNoIterPart (fun v _ hi => by
    cases v with
    | iter d => exact absurd rfl (hi d)
    | _ => rfl) h

private theorem accessValEnv_eq_iterList
    {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3} {t p : Nat} {iters : List (Nat × Nat)} :
    (fun v => match v with
      | .accessPart => some (.int (p : ℤ))
      | _ => iterListEnv (cutThreadEnv cuts L cid t) iters v) =
    accessValEnv cuts L cid t p iters := by
  funext v; cases v with
  | iter d =>
    simp only [accessValEnv, iterListEnv]
    cases iters.lookup d <;> simp [cutThreadEnv, withCutVal, threadEnv]
  | _ => rfl

/-- Check that `g` is strictly `none` whenever `target` evaluates to `none` (top-level `PBin.and` tree). -/
def termNoneUnder (target : SymTerm) : SymTerm → Bool
  | .app2 (.pbin .and) a b =>
    symTermEq (.app2 (.pbin .and) a b) target || termNoneUnder target a || termNoneUnder target b
  | g => symTermEq g target

private theorem evalVal_none_of_termNoneUnder {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {target : SymTerm} (htN : SymTerm.evalVal env M₀ target = none) :
    ∀ {g : SymTerm}, termNoneUnder target g = true → SymTerm.evalVal env M₀ g = none := by
  intro g
  induction g with
  | app2 f a b iha ihb =>
    intro hg
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [termNoneUnder, Bool.or_eq_true] at hg
        rcases hg with (heq | ha) | hb
        · rw [(symTermEq_iff _ _).mp heq]; exact htN
        · simp [SymTerm.evalVal, iha ha]
        · simp [SymTerm.evalVal, ihb hb]
      | _ => simp only [termNoneUnder] at hg; rw [(symTermEq_iff _ _).mp hg]; exact htN
    | _ => simp only [termNoneUnder] at hg; rw [(symTermEq_iff _ _).mp hg]; exact htN
  | _ =>
    intro hg; simp only [termNoneUnder] at hg; rw [(symTermEq_iff _ _).mp hg]; exact htN

private theorem pbin_and_evalVal_eq_one {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {va vb : Val 𝕜}
    (h : Fn2.evalVal env M₀ (.pbin .and) va vb = some (.int 1)) :
    va = .int 1 ∧ vb = .int 1 := by
  cases va with
  | int xa =>
    cases vb with
    | int xb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq] at h
      split_ifs at h with h1
      · simp only [Bool.and_eq_true, beq_iff_eq] at h1
        exact ⟨congrArg Val.int h1.1, congrArg Val.int h1.2⟩
      · omega
    | num _ _ | pair _ _ =>
      simp only [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r,
        exec, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, upd] at h
      simp [BEq.beq] at h
  | num _ _ | pair _ _ =>
    simp only [Fn2.evalVal, Fn2.instr, Scratch.run, Scratch.thread, Scratch.regs, Scratch.r,
      exec, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, upd] at h
    simp [BEq.beq] at h

private theorem evalVal_one_of_termNoneUnder {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {target : SymTerm} :
    ∀ {g : SymTerm}, termNoneUnder target g = true →
      SymTerm.evalVal env M₀ g = some (.int 1) →
      SymTerm.evalVal env M₀ target = some (.int 1) := by
  intro g
  induction g with
  | app2 f a b iha ihb =>
    intro hg h1
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [termNoneUnder, Bool.or_eq_true] at hg
        rcases hg with (heq | ha) | hb
        · rw [(symTermEq_iff _ _).mp heq] at h1; exact h1
        · unfold SymTerm.evalVal at h1
          cases hva : a.evalVal env M₀ with
          | none => rw [hva] at h1; simp at h1
          | some va =>
            cases hvb : b.evalVal env M₀ with
            | none => rw [hva, hvb] at h1; simp at h1
            | some vb =>
              rw [hva, hvb] at h1
              exact iha ha (by rw [hva, (pbin_and_evalVal_eq_one h1).1])
        · unfold SymTerm.evalVal at h1
          cases hva : a.evalVal env M₀ with
          | none => rw [hva] at h1; simp at h1
          | some va =>
            cases hvb : b.evalVal env M₀ with
            | none => rw [hva, hvb] at h1; simp at h1
            | some vb =>
              rw [hva, hvb] at h1
              exact ihb hb (by rw [hvb, (pbin_and_evalVal_eq_one h1).2])
      | _ => simp only [termNoneUnder] at hg; rw [(symTermEq_iff _ _).mp hg] at h1; exact h1
    | _ => simp only [termNoneUnder] at hg; rw [(symTermEq_iff _ _).mp hg] at h1; exact h1
  | _ =>
    intro hg h1; simp only [termNoneUnder] at hg; rw [(symTermEq_iff _ _).mp hg] at h1; exact h1

/-- Check that all write shared accesses in `S` are inactive when `tAct` evaluates to `none`. -/
def checkInactiveNoneDrf2D (S : DrfSummary) (tAct : SymTerm) : Bool :=
  guardNoIterPart tAct && S.sharedAccesses.all fun a => !a.write || termNoneUnder tAct a.guard

theorem trackedSharedDRF_of_inactiveNone2D {S : DrfSummary} {tAct : SymTerm}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    (hchk : checkInactiveNoneDrf2D S tAct = true)
    (hnone : ∀ t, SymTerm.evalVal (cutThreadEnv cuts L cid t) M₀ tAct = none) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  intro i _ j _ _ a₁ a₂ ha₁ ha₂ hwr t₁ p₁ iters₁ t₂ p₂ iters₂ hact₁ hact₂ _
  obtain ⟨hni, hall⟩ := Bool.and_eq_true_iff.mp hchk
  rcases hwr with hw₁ | hw₂
  · have htn := List.all_eq_true.mp hall a₁ (List.mem_of_getElem? ha₁)
    simp only [hw₁, Bool.not_true, Bool.false_or] at htn
    have htN : SymTerm.evalVal (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ tAct = none := by
      rw [evalVal_accessValEnv_of_guardNoIterPart hni]; exact hnone t₁
    have hgd := hact₁.2.2.2
    unfold HoldsIn at hgd
    rw [evalVal_none_of_termNoneUnder htN htn] at hgd
    simp at hgd
  · have htn := List.all_eq_true.mp hall a₂ (List.mem_of_getElem? ha₂)
    simp only [hw₂, Bool.not_true, Bool.false_or] at htn
    have htN : SymTerm.evalVal (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ tAct = none := by
      rw [evalVal_accessValEnv_of_guardNoIterPart hni]; exact hnone t₂
    have hgd := hact₂.2.2.2
    unfold HoldsIn at hgd
    rw [evalVal_none_of_termNoneUnder htN htn] at hgd
    simp at hgd

/-- Per-access 2D metadata within a `PipeDrf2D` case. -/
structure AccessInfo2D where
  guardIdx      : Nat
  grpIdx        : Nat := 0
  hasOuter      : Bool := false
  outerMod      : Nat := 1
  outerTripsQ   : ℤ := 0
  outerTripsC   : ℤ := 0
  hasInner      : Bool := false
  innerK        : Nat := 0
  innerMod      : Nat := 1
  /-- Optional index in `addrTbl` certifying `a.iters[1].2 = innerK` for all active tids (for tid-dependent constant trip terms like `1d1d`'s `t60`). -/
  innerTrAddr?  : Option Nat := none
  /-- Flat array indexed by `r0 * innerMod + r1` (`r0 < outerMod`, `r1 < innerMod`). -/
  addrIdxs      : Array Nat := #[]
  bboxes        : Array (ℤ × ℤ) := #[]
  /-- True only for accesses that participate in a precomputed-mask `exactDisj` pair (avoids eager GMP bitmasks on all slots). -/
  needMask      : Bool := false
  deriving BEq, Repr, Inhabited

/-- Pointwise discharge rule on a single `(jDom, xDom)` slice. -/
inductive EqRule2D where
  | exactDisj (skipSameTid skipSameTP sameTidPo : Bool)
  | syncChain (dir : Bool) (ch : Chain2D)
  | singletonSelf
  deriving BEq, Repr, Inhabited

/-- Discharge rule for one outer super-iteration difference slice `j₂ = j₁ + d` (on `jDomEq`). -/
inductive OuterEqRule2D where
  | eq (r : EqRule2D)
  | innerSplit (dLo dHi : ℤ) (fwdCh bwdCh : Chain2D) (midRules : List (ℤ × EqRule2D))
  | innerMatrix (nx1 nx2 : Nat) (cells : List (Nat × Nat × EqRule2D))
  deriving BEq, Repr, Inhabited

/-- Pairwise discharge rule for one active, bbox-overlapping phase pair `(i, s1)` vs `(j, s2)`. -/
inductive PairRule2D where
  | exactDisj (skipSameTid skipSameTP sameTidPo : Bool)
  | syncOneDir (dir : Bool) (ch : Chain2D)
  | loopSplit2D (dLo dHi : ℤ) (fwdCh bwdCh : Chain2D) (midRules : List (ℤ × OuterEqRule2D))
  | loopSplit2DMat (dLo dHi : ℤ) (fwdRule bwdRule : OuterEqRule2D) (midRules : List (ℤ × OuterEqRule2D))
  | constOuterMatrix (nj1 nj2 : Nat) (cells : List (Nat × Nat × OuterEqRule2D))
  deriving BEq, Repr, Inhabited

/-- Pack `(s1, j, s2, ruleIdx)` into a single `Nat` (`s1 < 32`, `s2 < 32`, `j < 4096`). -/
@[inline] def packRuleCode2D (s1 j s2 ruleIdx : Nat) : Nat :=
  s1 + 32 * (s2 + 32 * (j + 4096 * ruleIdx))

/-- Complete per-case 2D DRF replay certificate. -/
structure CaseSpec2D where
  gMetas        : List GroupLoopMeta2D
  anchors       : Array Anchor2D
  caseDag       : SymDag
  caseOverrides : List (Nat × ℤ)
  modKeys       : Array (IterModBind × IterModBind)
  guardSpecs    : Array GuardSpec
  addrSpecs     : Array ModAddrSpec
  accessInfos   : Array AccessInfo2D
  rulePool      : Array PairRule2D
  rulesByI      : Array (List Nat)
  deriving Repr, Inhabited

@[inline] def outerSuperHi2D (info : AccessInfo2D) (r0 : Nat) : ℤ × ℤ :=
  if !info.hasOuter then (0, 0)
  else (info.outerTripsQ / (info.outerMod : ℤ), (info.outerTripsC - 1 - (r0 : ℤ)) / (info.outerMod : ℤ))

@[inline] def isOuterPhaseDead2D (qMax : ℤ) (info : AccessInfo2D) (r0 : Nat) : Bool :=
  if !info.hasOuter then false
  else
    let (hiQ, hiC) := outerSuperHi2D info r0
    let hiAtMax := if hiQ ≥ 0 then hiQ * qMax + hiC else hiQ + hiC
    decide (hiAtMax < 0)

@[inline] def innerSuperMax2D (info : AccessInfo2D) (r1 : Nat) : Option Nat :=
  if !info.hasInner then some 0
  else if r1 < info.innerK then some ((info.innerK - 1 - r1) / info.innerMod)
  else none

@[inline] def isSlotDead2D (qMax : ℤ) (info : AccessInfo2D) (r0 r1 : Nat) : Bool :=
  isOuterPhaseDead2D qMax info r0 || (innerSuperMax2D info r1).isNone

def baseOuterDom2D (qMax : ℤ) (info₁ : AccessInfo2D) (r0₁ : Nat)
    (info₂ : AccessInfo2D) (r0₂ : Nat) : LinDom3 :=
  let (h1Q, h1C) := outerSuperHi2D info₁ r0₁
  let (h2Q, h2C) := outerSuperHi2D info₂ r0₂
  { qMax := qMax, lo1Q := 0, lo1C := 0, hi1Q := h1Q, hi1C := h1C,
    lo2Q := 0, lo2V1 := 0, lo2C := 0, hi2Q := h2Q, hi2V1 := 0, hi2C := h2C }

def baseInnerDom2D (xMax₁ xMax₂ : Nat) : LinDom3 :=
  { qMax := 1, lo1Q := 0, lo1C := 0, hi1Q := 0, hi1C := (xMax₁ : ℤ),
    lo2Q := 0, lo2V1 := 0, lo2C := 0, hi2Q := 0, hi2V1 := 0, hi2C := (xMax₂ : ℤ) }

/-- Outer/inner linear expressions `(k0?, k1?)` for side `side` (`false` = side 1, `true` = side 2),
with optional `delta` shift on `k0` (for `donePath` / `shiftDoneIters`). -/
def sideIterExprs2D (side : Bool) (info : AccessInfo2D) (r0 r1 : Nat) (delta : Nat := 0) :
    Option LinExpr3 × Option LinExpr3 :=
  let e0? :=
    if info.hasOuter then
      let v : LinExpr3 := if side then ⟨0, 0, 1, 0⟩ else ⟨0, 1, 0, 0⟩
      some ((v.mulC (info.outerMod : ℤ)).add (.const ((r0 + delta : Nat) : ℤ)))
    else none
  let e1? :=
    if info.hasInner then
      let v : LinExpr3 := if side then ⟨0, 0, 1, 0⟩ else ⟨0, 1, 0, 0⟩
      some ((v.mulC (info.innerMod : ℤ)).add (.const (r1 : ℤ)))
    else none
  (e0?, e1?)

/-- Check that `ch` faithfully proves `SyncBefore` in direction `dir` (`true`: `a₁ ≺ a₂`, `false`: `a₂ ≺ a₁`)
for phase slots `(r0₁, r1₁)` and `(r0₂, r1₂)` over `(jDom, xDom)`. -/
def checkChainForPair2D (S : DlfSummary) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (jDom xDom : LinDom3) (dir : Bool)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat)
    (ch : Chain2D) : Bool :=
  let (aS, infoS, r0S, r1S, sideS, aD, infoD, r0D, r1D, sideD) :=
    if dir then (a₁, info₁, r0₁, r1₁, false, a₂, info₂, r0₂, r1₂, true)
    else        (a₂, info₂, r0₂, r1₂, true,  a₁, info₁, r0₁, r1₁, false)
  checkChain2D S gMetas anchors jDom xDom ch &&
  match ch.hops.head?, ch.hops.getLast? with
  | some hF, some hL =>
    match ChunkTable2D.get anchors hF.srcId, ChunkTable2D.get anchors hL.dstId with
    | some aF, some aL =>
      let (k0D?, k1D?) := sideIterExprs2D sideD infoD r0D r1D 0
      let (k0L?, k1L?) := anchorIterExprs2D gMetas aL hL.dstJRef hL.dstXRef
      let startOk :=
        aL.grpIdx == infoD.grpIdx && !aL.isCopy &&
        checkPathPosCmp2D true jDom xDom aL.path k0L? k1L? aD.syncPath k0D? k1D?
      let doneOk :=
        match ch.wgBridge? with
        | none =>
          aF.grpIdx == infoS.grpIdx &&
          let (k0F?, k1F?) := anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef
          if aS.engine then
            if aF.isCopy then
              let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
              (aF.path == aS.syncPath ||
               (!aS.donePath.isEmpty && !S.hasCopyOpAt infoS.grpIdx aS.syncPath && aF.path == aS.donePath)) &&
              (match infoS.hasOuter, aF.sec == 1 with
               | false, false => true
               | true, true =>
                 match k0F?, k0S? with
                 | some eF0, some eS0 => eF0.leOn eS0 jDom && eS0.leOn eF0 jDom
                 | _, _ => false
               | _, _ => false) &&
              (match infoS.hasInner, aF.sec == 1 && aF.innerIdx?.isSome with
               | false, false => true
               | true, true =>
                 match k1F?, k1S? with
                 | some eF1, some eS1 => eF1.leOn eS1 xDom && eS1.leOn eF1 xDom
                 | _, _ => false
               | _, _ => false)
            else
              let (k0Sd?, k1Sd?) := sideIterExprs2D sideS infoS r0S r1S aS.doneDelta
              !aS.donePath.isEmpty && !S.hasCopyOpInGroup infoS.grpIdx &&
              checkPathPosCmp2D false jDom xDom aS.donePath k0Sd? k1Sd? aF.path k0F? k1F?
          else
            let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
            !aF.isCopy &&
            checkPathPosCmp2D false jDom xDom aS.syncPath k0S? k1S? aF.path k0F? k1F?
        | some wb =>
          aS.engine && !S.hasCopyOpInGroup infoS.grpIdx &&
          match ChunkTable2D.get anchors wb.issId with
          | none => false
          | some aI =>
            let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
            let (k0I?, k1I?) := anchorIterExprs2D gMetas aI wb.issJRef wb.issXRef
            aI.grpIdx == infoS.grpIdx &&
            checkPathPosCmp2D false jDom xDom aS.syncPath k0S? k1S? aI.path k0I? k1I?
      startOk && doneOk
    | _, _ => false
  | _, _ => false

/-- Check an `EqRule2D` on a concrete `(jDom, xDom)` slice. -/
def checkEqRule2D (S : DlfSummary) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (jDom xDom : LinDom3) (sameIdx : Bool) (itersAlwaysEq : Bool) (itersAlwaysDiff : Bool)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat) (ge₁ : GuardEntry) (prof₁ : AddrProfile)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat) (ge₂ : GuardEntry) (prof₂ : AddrProfile)
    (rule : EqRule2D) : Bool :=
  match rule with
  | .exactDisj skipSameTid skipSameTP sameTidPo =>
    let sameTidOk :=
      if !skipSameTid then true
      else if sameTidPo then
        !a₁.engine && !a₂.engine && a₁.async == a₂.async && info₁.grpIdx == info₂.grpIdx &&
        (let (k0₁?, k1₁?) := sideIterExprs2D false info₁ r0₁ r1₁ 0
         let (k0₂?, k1₂?) := sideIterExprs2D true  info₂ r0₂ r1₂ 0
         checkPathPosCmp2D true jDom xDom a₁.syncPath k0₁? k1₁? a₂.syncPath k0₂? k1₂? ||
         checkPathPosCmp2D true jDom xDom a₂.syncPath k0₂? k1₂? a₁.syncPath k0₁? k1₁?)
      else
        sameIdx && itersAlwaysEq && a₁.parts == 1 && a₂.parts == 1
    let sameTpOk :=
      if !skipSameTP then true
      else sameIdx && itersAlwaysEq
    sameTidOk && sameTpOk &&
    checkProfilesDisjoint prof₁ prof₂ a₁.bytes a₂.bytes skipSameTid skipSameTP
  | .syncChain dir ch =>
    checkChainForPair2D S gMetas anchors jDom xDom dir a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ ch
  | .singletonSelf =>
    sameIdx && itersAlwaysEq && a₁.parts == 1 && a₂.parts == 1 &&
    ge₁.activeTids.length == 1 && ge₂.activeTids.length == 1 && ge₁.activeTids == ge₂.activeTids

/-- Check an `OuterEqRule2D` on `jDomEq` (`j₂ = j₁ + d`) over `x₁ ∈ [0, xMax₁], x₂ ∈ [0, xMax₂]`. -/
def checkOuterEqRule2D (S : DlfSummary) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (jDomEq : LinDom3) (sameIdx : Bool) (outerAlwaysEq : Bool) (outerAlwaysDiff : Bool)
    (xMax₁ xMax₂ : Nat)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat) (ge₁ : GuardEntry) (prof₁ : AddrProfile)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat) (ge₂ : GuardEntry) (prof₂ : AddrProfile)
    (rule : OuterEqRule2D) : Bool :=
  let xBox := baseInnerDom2D xMax₁ xMax₂
  match rule with
  | .eq er =>
    let bothNoIn := !info₁.hasInner && !info₂.hasInner
    let itEq := outerAlwaysEq && bothNoIn
    let itDiff := outerAlwaysDiff
    checkEqRule2D S gMetas anchors jDomEq xBox sameIdx itEq itDiff a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ er
  | .innerSplit dLo dHi fwdCh bwdCh midRules =>
    info₁.hasInner && info₂.hasInner && decide (dLo ≤ dHi) &&
    -- Backward slice: `x₂ ≤ x₁ + (dLo - 1)`
    (let xBwd : LinDom3 := { xBox with lo1C := max 0 (-(dLo - 1)), hi2V1 := 1, hi2C := dLo - 1 }
     decide ((xMax₂ : ℤ) < 0) ||
     decide (dLo - 1 < 0 - (xMax₁ : ℤ)) ||
     checkChainForPair2D S gMetas anchors jDomEq xBwd false a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ bwdCh) &&
    -- Forward slice: `x₂ ≥ x₁ + (dHi + 1)`
    (let xFwd : LinDom3 := { xBox with hi1C := min (xMax₁ : ℤ) ((xMax₂ : ℤ) - (dHi + 1)), lo2V1 := 1, lo2C := dHi + 1 }
     decide ((xMax₂ : ℤ) < dHi + 1) ||
     checkChainForPair2D S gMetas anchors jDomEq xFwd true a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ fwdCh) &&
    -- Mid slices `x₂ = x₁ + dx` for `dx ∈ [dLo, dHi]`
    (let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let dx : ℤ := dLo + (k : ℤ)
       let xLo1 := max 0 (-dx)
       let xHi1 := min (xMax₁ : ℤ) ((xMax₂ : ℤ) - dx)
       if xHi1 < xLo1 then true
       else
         let xEq : LinDom3 := { qMax := 1, lo1C := xLo1, hi1C := xHi1, lo2V1 := 1, lo2C := dx, hi2V1 := 1, hi2C := dx }
         let innerEq := decide (info₁.innerMod == info₂.innerMod &&
           (info₁.innerMod : ℤ) * dx + ((r1₂ : ℤ) - (r1₁ : ℤ)) == 0)
         let innerDiff := decide (info₁.innerMod == info₂.innerMod &&
           (info₁.innerMod : ℤ) * dx + ((r1₂ : ℤ) - (r1₁ : ℤ)) != 0)
         match midRules.lookup dx with
         | none => false
         | some er =>
           checkEqRule2D S gMetas anchors jDomEq xEq sameIdx (outerAlwaysEq && innerEq) (outerAlwaysDiff || innerDiff)
             a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ er)
  | .innerMatrix nx1 nx2 cells =>
    decide (xMax₁ < nx1) && decide (xMax₂ < nx2) &&
    (List.range nx1).all fun c1 =>
      (List.range nx2).all fun c2 =>
        if xMax₁ < c1 || xMax₂ < c2 then true
        else
          let xPt : LinDom3 := { qMax := 1, lo1C := (c1 : ℤ), hi1C := (c1 : ℤ), lo2C := (c2 : ℤ), hi2C := (c2 : ℤ) }
          let k1Eq := (!info₁.hasInner && !info₂.hasInner) ||
            (info₁.hasInner && info₂.hasInner && info₁.innerMod * c1 + r1₁ == info₂.innerMod * c2 + r1₂)
          let k1Diff := info₁.hasInner != info₂.hasInner ||
            (info₁.hasInner && info₂.hasInner && info₁.innerMod * c1 + r1₁ != info₂.innerMod * c2 + r1₂)
          match cells.find? (fun p => p.1 == c1 && p.2.1 == c2) with
          | none => false
          | some (_, _, er) =>
            checkEqRule2D S gMetas anchors jDomEq xPt sameIdx (outerAlwaysEq && k1Eq) (outerAlwaysDiff || k1Diff)
              a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ er

/-- Check a `PairRule2D` for one overlapping active phase pair `(i, r0₁, r1₁)` vs `(j, r0₂, r1₂)`. -/
def checkPairRule2D (S : DlfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (sameIdx : Bool) (xMax₁ xMax₂ : Nat)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat) (ge₁ : GuardEntry) (prof₁ : AddrProfile)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat) (ge₂ : GuardEntry) (prof₂ : AddrProfile)
    (rule : PairRule2D) : Bool :=
  let jBase := baseOuterDom2D qMax info₁ r0₁ info₂ r0₂
  let xBox := baseInnerDom2D xMax₁ xMax₂
  match rule with
  | .exactDisj skipSameTid skipSameTP sameTidPo =>
    let bothNoLoop := !info₁.hasOuter && !info₂.hasOuter && !info₁.hasInner && !info₂.hasInner
    checkEqRule2D S gMetas anchors jBase xBox sameIdx bothNoLoop false
      a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ (.exactDisj skipSameTid skipSameTP sameTidPo)
  | .syncOneDir dir ch =>
    checkChainForPair2D S gMetas anchors jBase xBox dir a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ ch
  | .loopSplit2D dLo dHi fwdCh bwdCh midRules =>
    info₁.hasOuter && info₂.hasOuter && decide (dLo ≤ dHi) &&
    -- Backward slice: `j₂ ≤ j₁ + (dLo - 1)`
    (let lo1CBwd := if jBase.lo2Q == jBase.lo1Q then max jBase.lo1C (jBase.lo2C - (dLo - 1)) else jBase.lo1C
     let jBwd : LinDom3 := { jBase with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 }
     checkChainForPair2D S gMetas anchors jBwd xBox false a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ bwdCh) &&
    -- Forward slice: `j₂ ≥ j₁ + (dHi + 1)`
    (let hi1CFwd := if jBase.hi2Q == jBase.hi1Q then min jBase.hi1C (jBase.hi2C - (dHi + 1)) else jBase.hi1C
     let jFwd : LinDom3 := { jBase with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 }
     checkChainForPair2D S gMetas anchors jFwd xBox true a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ fwdCh) &&
    -- Mid slices `j₂ = j₁ + d` for `d ∈ [dLo, dHi]`
    (let (h1Q, h1C) := outerSuperHi2D info₁ r0₁
     let (h2Q, h2C) := outerSuperHi2D info₂ r0₂
     let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let d : ℤ := dLo + (k : ℤ)
       let lo1C := max 0 (-d)
       let (eqHiQ, eqHiC) :=
         if h1Q == h2Q then (h1Q, min h1C (h2C - d))
         else (h1Q, h1C)
       let jEq : LinDom3 := { qMax := qMax, lo1Q := 0, lo1C := lo1C, hi1Q := eqHiQ, hi1C := eqHiC,
                              lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
       let outerEq := decide (info₁.outerMod == info₂.outerMod &&
         (info₁.outerMod : ℤ) * d + ((r0₂ : ℤ) - (r0₁ : ℤ)) == 0)
       let outerDiff := decide (info₁.outerMod == info₂.outerMod &&
         (info₁.outerMod : ℤ) * d + ((r0₂ : ℤ) - (r0₁ : ℤ)) != 0)
       match midRules.lookup d with
       | none => false
       | some orule =>
         checkOuterEqRule2D S gMetas anchors jEq sameIdx outerEq outerDiff xMax₁ xMax₂
           a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ orule)
  | .loopSplit2DMat dLo dHi fwdRule bwdRule midRules =>
    info₁.hasOuter && info₂.hasOuter && decide (dLo ≤ dHi) &&
    (let lo1CBwd := if jBase.lo2Q == jBase.lo1Q then max jBase.lo1C (jBase.lo2C - (dLo - 1)) else jBase.lo1C
     let jBwd : LinDom3 := { jBase with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 }
     checkOuterEqRule2D S gMetas anchors jBwd sameIdx false false xMax₁ xMax₂
       a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ bwdRule) &&
    (let hi1CFwd := if jBase.hi2Q == jBase.hi1Q then min jBase.hi1C (jBase.hi2C - (dHi + 1)) else jBase.hi1C
     let jFwd : LinDom3 := { jBase with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 }
     checkOuterEqRule2D S gMetas anchors jFwd sameIdx false false xMax₁ xMax₂
       a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ fwdRule) &&
    (let (h1Q, h1C) := outerSuperHi2D info₁ r0₁
     let (h2Q, h2C) := outerSuperHi2D info₂ r0₂
     let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let d : ℤ := dLo + (k : ℤ)
       let lo1C := max 0 (-d)
       let (eqHiQ, eqHiC) :=
         if h1Q == h2Q then (h1Q, min h1C (h2C - d))
         else (h1Q, h1C)
       let jEq : LinDom3 := { qMax := qMax, lo1Q := 0, lo1C := lo1C, hi1Q := eqHiQ, hi1C := eqHiC,
                              lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
       let outerEq := decide (info₁.outerMod == info₂.outerMod &&
         (info₁.outerMod : ℤ) * d + ((r0₂ : ℤ) - (r0₁ : ℤ)) == 0)
       let outerDiff := decide (info₁.outerMod == info₂.outerMod &&
         (info₁.outerMod : ℤ) * d + ((r0₂ : ℤ) - (r0₁ : ℤ)) != 0)
       match midRules.lookup d with
       | none => false
       | some orule =>
         checkOuterEqRule2D S gMetas anchors jEq sameIdx outerEq outerDiff xMax₁ xMax₂
           a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ orule)
  | .constOuterMatrix nj1 nj2 cells =>
    let (h1Q, h1C) := outerSuperHi2D info₁ r0₁
    let (h2Q, h2C) := outerSuperHi2D info₂ r0₂
    h1Q == 0 && h2Q == 0 && decide (h1C < (nj1 : ℤ)) && decide (h2C < (nj2 : ℤ)) &&
    (List.range nj1).all fun c1 =>
      (List.range nj2).all fun c2 =>
        if h1C < (c1 : ℤ) || h2C < (c2 : ℤ) then true
        else
          let jPt : LinDom3 := { qMax := qMax, lo1C := (c1 : ℤ), hi1C := (c1 : ℤ), lo2C := (c2 : ℤ), hi2C := (c2 : ℤ) }
          let k0Eq := (!info₁.hasOuter && !info₂.hasOuter) ||
            (info₁.hasOuter && info₂.hasOuter && info₁.outerMod * c1 + r0₁ == info₂.outerMod * c2 + r0₂)
          let k0Diff := info₁.hasOuter != info₂.hasOuter ||
            (info₁.hasOuter && info₂.hasOuter && info₁.outerMod * c1 + r0₁ != info₂.outerMod * c2 + r0₂)
          match cells.find? (fun p => p.1 == c1 && p.2.1 == c2) with
          | none => false
          | some (_, _, orule) =>
            checkOuterEqRule2D S gMetas anchors jPt sameIdx k0Eq k0Diff xMax₁ xMax₂
              a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ orule

/-- Check that `e` mentions neither `.accessPart` nor any inner loop iterator `.iter d` (`d ≥ 1`). -/
def isPartInnerFreeTerm : SymTerm → Bool
  | .const _ => true
  | .var .accessPart => false
  | .var (.iter d) => d == 0
  | .var _ => true
  | .app1 _ a => isPartInnerFreeTerm a
  | .app2 f a b => isPartFreeFn2 f && isPartInnerFreeTerm a && isPartInnerFreeTerm b
  | .app3 f c a b => isCtaUniformFn3 f && isPartInnerFreeTerm c && isPartInnerFreeTerm a && isPartInnerFreeTerm b
  | .unknown => true

private theorem evalVal_outerIter_eq_accessValEnv {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3}
    {M₀ : Mem 𝕜} {t p k0 k1 : Nat} :
    ∀ {e : SymTerm}, isPartInnerFreeTerm e = true →
      SymTerm.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, k0)]) M₀ e =
      SymTerm.evalVal (accessValEnv cuts L cid t p [(0, k0), (1, k1)]) M₀ e
  | .const _, _ => rfl
  | .var v, h => by
    cases v with
    | accessPart => simp [isPartInnerFreeTerm] at h
    | iter d =>
      have hd0 : d = 0 := beq_iff_eq.mp (by simpa [isPartInnerFreeTerm] using h)
      subst hd0; rfl
    | _ => rfl
  | .app1 f a, h => by
    simp only [isPartInnerFreeTerm] at h
    simp only [SymTerm.evalVal]
    rw [evalVal_outerIter_eq_accessValEnv (M₀ := M₀) (p := p) (k1 := k1) h]
  | .app2 f a b, h => by
    simp only [isPartInnerFreeTerm, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal]
    rw [evalVal_outerIter_eq_accessValEnv (M₀ := M₀) (p := p) (k1 := k1) h.1.2,
        evalVal_outerIter_eq_accessValEnv (M₀ := M₀) (p := p) (k1 := k1) h.2]
    cases a.evalVal (accessValEnv cuts L cid t p [(0, k0), (1, k1)]) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (accessValEnv cuts L cid t p [(0, k0), (1, k1)]) M₀ with
      | none => rfl
      | some vb =>
        have hf := h.1.1
        cases f <;> simp [isPartFreeFn2] at hf <;> rfl
  | .app3 f c a b, h => by
    simp only [isPartInnerFreeTerm, Bool.and_eq_true] at h
    have hf := h.1.1.1
    have hc := evalVal_outerIter_eq_accessValEnv (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (t := t) (p := p) (k0 := k0) (k1 := k1) h.1.1.2
    have ha := evalVal_outerIter_eq_accessValEnv (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (t := t) (p := p) (k0 := k0) (k1 := k1) h.1.2
    have hb := evalVal_outerIter_eq_accessValEnv (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (t := t) (p := p) (k0 := k0) (k1 := k1) h.2
    cases f <;> simp [isCtaUniformFn3] at hf <;> simp only [SymTerm.evalVal, hc, ha, hb]
  | .unknown, _ => rfl

private theorem evalVal_outerIter_eq_iterListEnv {cuts : CutVal} {L : Launch 𝕜} {cid : Dim3}
    {M₀ : Mem 𝕜} {t k0 k1 : Nat} :
    ∀ {e : SymTerm}, isPartInnerFreeTerm e = true →
      SymTerm.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, k0)]) M₀ e =
      SymTerm.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, k0), (1, k1)]) M₀ e
  | .const _, _ => rfl
  | .var v, h => by
    cases v with
    | accessPart => simp [isPartInnerFreeTerm] at h
    | iter d =>
      have hd0 : d = 0 := beq_iff_eq.mp (by simpa [isPartInnerFreeTerm] using h)
      subst hd0; rfl
    | _ => rfl
  | .app1 f a, h => by
    simp only [isPartInnerFreeTerm] at h
    simp only [SymTerm.evalVal]
    rw [evalVal_outerIter_eq_iterListEnv (M₀ := M₀) (k1 := k1) h]
  | .app2 f a b, h => by
    simp only [isPartInnerFreeTerm, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal]
    rw [evalVal_outerIter_eq_iterListEnv (M₀ := M₀) (k1 := k1) h.1.2,
        evalVal_outerIter_eq_iterListEnv (M₀ := M₀) (k1 := k1) h.2]
    cases a.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, k0), (1, k1)]) M₀ with
    | none => rfl
    | some va =>
      cases b.evalVal (iterListEnv (cutThreadEnv cuts L cid t) [(0, k0), (1, k1)]) M₀ with
      | none => rfl
      | some vb =>
        have hf := h.1.1
        cases f <;> simp [isPartFreeFn2] at hf <;> rfl
  | .app3 f c a b, h => by
    simp only [isPartInnerFreeTerm, Bool.and_eq_true] at h
    have hf := h.1.1.1
    have hc := evalVal_outerIter_eq_iterListEnv (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (t := t) (k0 := k0) (k1 := k1) h.1.1.2
    have ha := evalVal_outerIter_eq_iterListEnv (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (t := t) (k0 := k0) (k1 := k1) h.1.2
    have hb := evalVal_outerIter_eq_iterListEnv (cuts := cuts) (L := L) (cid := cid) (M₀ := M₀) (t := t) (k0 := k0) (k1 := k1) h.2
    cases f <;> simp [isCtaUniformFn3] at hf <;> simp only [SymTerm.evalVal, hc, ha, hb]
  | .unknown, _ => rfl

/-- Decidable cross-proxy (`generic → async`) proxy-fence check for a 2D sync chain `ch`
in direction `dir` (`true`: `a₁ → a₂`, `false`: `a₂ → a₁`). -/
def checkProxyFenceForChain2D (S : DrfSummary) (gMetas : List GroupLoopMeta2D)
    (anchors : ChunkTable2D Anchor2D) (jDom xDom : LinDom3) (dir : Bool)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat)
    (ch : Chain2D) : Bool :=
  let aSrc := if dir then a₁ else a₂
  let aDst := if dir then a₂ else a₁
  let infoSrc := if dir then info₁ else info₂
  let r0Src := if dir then r0₁ else r0₂
  let r1Src := if dir then r1₁ else r1₂
  let sideSrc := !dir
  if !(!aSrc.async && aDst.async) then true
  else
    match ch.wgBridge?, ch.hops.head? with
    | none, some hF =>
      match ChunkTable2D.get anchors hF.srcId with
      | some aF =>
        !aF.isCopy &&
        let (k0S?, k1S?) := sideIterExprs2D sideSrc infoSrc r0Src r1Src 0
        let (k0F?, k1F?) := anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef
        S.proxyFences.any fun f =>
          f.group == aSrc.group &&
          isGuardImplied f.guard aSrc.guard &&
          ((itersSymEq f.iters aSrc.iters &&
            isPartFreeTerm f.guard &&
            ((aSrc.syncPath == f.syncPath && decide (aSrc.syncOrder < f.syncOrder)) ||
             checkPathPosCmp2D true jDom xDom aSrc.syncPath k0S? k1S? f.syncPath k0S? k1S?) &&
            checkPathPosCmp2D false jDom xDom f.syncPath k0S? k1S? aF.path k0F? k1F?) ||
           (f.iters.isEmpty &&
            isPartIterFreeTerm f.guard &&
            checkPathPosCmp2D true jDom xDom aSrc.syncPath k0S? k1S? f.syncPath none none &&
            checkPathPosCmp2D false jDom xDom f.syncPath none none aF.path k0F? k1F?) ||
           (match aSrc.iters, f.iters with
            | [(0, tr0), (1, _)], [(0, tr0')] =>
              symTermEq tr0 tr0' &&
              isPartInnerFreeTerm tr0 &&
              isPartInnerFreeTerm f.guard &&
              checkPathPosCmp2D true jDom xDom aSrc.syncPath k0S? k1S? f.syncPath k0S? none &&
              checkPathPosCmp2D false jDom xDom f.syncPath k0S? none aF.path k0F? k1F?
            | _, _ => false))
      | none => false
    | _, _ => false

def checkEqRuleProxyFences2D (S : DrfSummary) (gMetas : List GroupLoopMeta2D)
    (anchors : ChunkTable2D Anchor2D) (jDom xDom : LinDom3)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat)
    (rule : EqRule2D) : Bool :=
  match rule with
  | .exactDisj .. | .singletonSelf => true
  | .syncChain dir ch =>
    checkProxyFenceForChain2D S gMetas anchors jDom xDom dir a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ ch

def checkOuterEqRuleProxyFences2D (S : DrfSummary) (gMetas : List GroupLoopMeta2D)
    (anchors : ChunkTable2D Anchor2D) (jDomEq : LinDom3) (xMax₁ xMax₂ : Nat)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat)
    (rule : OuterEqRule2D) : Bool :=
  let xBox := baseInnerDom2D xMax₁ xMax₂
  match rule with
  | .eq er =>
    checkEqRuleProxyFences2D S gMetas anchors jDomEq xBox a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ er
  | .innerSplit dLo dHi fwdCh bwdCh midRules =>
    (let xBwd : LinDom3 := { xBox with lo1C := max 0 (-(dLo - 1)), hi2V1 := 1, hi2C := dLo - 1 }
     decide ((xMax₂ : ℤ) < 0) ||
     decide (dLo - 1 < 0 - (xMax₁ : ℤ)) ||
     checkProxyFenceForChain2D S gMetas anchors jDomEq xBwd false a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ bwdCh) &&
    (let xFwd : LinDom3 := { xBox with hi1C := min (xMax₁ : ℤ) ((xMax₂ : ℤ) - (dHi + 1)), lo2V1 := 1, lo2C := dHi + 1 }
     decide ((xMax₂ : ℤ) < dHi + 1) ||
     checkProxyFenceForChain2D S gMetas anchors jDomEq xFwd true a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ fwdCh) &&
    (let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let dx : ℤ := dLo + (k : ℤ)
       let xLo1 := max 0 (-dx)
       let xHi1 := min (xMax₁ : ℤ) ((xMax₂ : ℤ) - dx)
       if xHi1 < xLo1 then true
       else
         let xEq : LinDom3 := { qMax := 1, lo1C := xLo1, hi1C := xHi1, lo2V1 := 1, lo2C := dx, hi2V1 := 1, hi2C := dx }
         match midRules.lookup dx with
         | none => false
         | some er =>
           checkEqRuleProxyFences2D S gMetas anchors jDomEq xEq a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ er)
  | .innerMatrix nx1 nx2 cells =>
    (List.range nx1).all fun c1 =>
      (List.range nx2).all fun c2 =>
        if xMax₁ < c1 || xMax₂ < c2 then true
        else
          let xPt : LinDom3 := { qMax := 1, lo1C := (c1 : ℤ), hi1C := (c1 : ℤ), lo2C := (c2 : ℤ), hi2C := (c2 : ℤ) }
          match cells.find? (fun p => p.1 == c1 && p.2.1 == c2) with
          | none => false
          | some (_, _, er) =>
            checkEqRuleProxyFences2D S gMetas anchors jDomEq xPt a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ er

def checkPairRuleProxyFences2DAux (S : DrfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D)
    (anchors : ChunkTable2D Anchor2D) (xMax₁ xMax₂ : Nat)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat)
    (rule : PairRule2D) : Bool :=
  let jBase := baseOuterDom2D qMax info₁ r0₁ info₂ r0₂
  let xBox := baseInnerDom2D xMax₁ xMax₂
  match rule with
  | .exactDisj .. => true
  | .syncOneDir dir ch =>
    checkProxyFenceForChain2D S gMetas anchors jBase xBox dir a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ ch
  | .loopSplit2D dLo dHi fwdCh bwdCh midRules =>
    (let lo1CBwd := if jBase.lo2Q == jBase.lo1Q then max jBase.lo1C (jBase.lo2C - (dLo - 1)) else jBase.lo1C
     let jBwd : LinDom3 := { jBase with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 }
     checkProxyFenceForChain2D S gMetas anchors jBwd xBox false a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ bwdCh) &&
    (let hi1CFwd := if jBase.hi2Q == jBase.hi1Q then min jBase.hi1C (jBase.hi2C - (dHi + 1)) else jBase.hi1C
     let jFwd : LinDom3 := { jBase with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 }
     checkProxyFenceForChain2D S gMetas anchors jFwd xBox true a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ fwdCh) &&
    (let (h1Q, h1C) := outerSuperHi2D info₁ r0₁
     let (h2Q, h2C) := outerSuperHi2D info₂ r0₂
     let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let d : ℤ := dLo + (k : ℤ)
       let lo1C := max 0 (-d)
       let (eqHiQ, eqHiC) :=
         if h1Q == h2Q then (h1Q, min h1C (h2C - d))
         else (h1Q, h1C)
       let jEq : LinDom3 := { qMax := qMax, lo1Q := 0, lo1C := lo1C, hi1Q := eqHiQ, hi1C := eqHiC,
                              lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
       match midRules.lookup d with
       | none => false
       | some orule =>
         checkOuterEqRuleProxyFences2D S gMetas anchors jEq xMax₁ xMax₂ a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ orule)
  | .loopSplit2DMat dLo dHi fwdRule bwdRule midRules =>
    (let lo1CBwd := if jBase.lo2Q == jBase.lo1Q then max jBase.lo1C (jBase.lo2C - (dLo - 1)) else jBase.lo1C
     let jBwd : LinDom3 := { jBase with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 }
     checkOuterEqRuleProxyFences2D S gMetas anchors jBwd xMax₁ xMax₂ a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ bwdRule) &&
    (let hi1CFwd := if jBase.hi2Q == jBase.hi1Q then min jBase.hi1C (jBase.hi2C - (dHi + 1)) else jBase.hi1C
     let jFwd : LinDom3 := { jBase with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 }
     checkOuterEqRuleProxyFences2D S gMetas anchors jFwd xMax₁ xMax₂ a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ fwdRule) &&
    (let (h1Q, h1C) := outerSuperHi2D info₁ r0₁
     let (h2Q, h2C) := outerSuperHi2D info₂ r0₂
     let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let d : ℤ := dLo + (k : ℤ)
       let lo1C := max 0 (-d)
       let (eqHiQ, eqHiC) :=
         if h1Q == h2Q then (h1Q, min h1C (h2C - d))
         else (h1Q, h1C)
       let jEq : LinDom3 := { qMax := qMax, lo1Q := 0, lo1C := lo1C, hi1Q := eqHiQ, hi1C := eqHiC,
                              lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
       match midRules.lookup d with
       | none => false
       | some orule =>
         checkOuterEqRuleProxyFences2D S gMetas anchors jEq xMax₁ xMax₂ a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ orule)
  | .constOuterMatrix nj1 nj2 cells =>
    let (_, h1C) := outerSuperHi2D info₁ r0₁
    let (_, h2C) := outerSuperHi2D info₂ r0₂
    (List.range nj1).all fun c1 =>
      (List.range nj2).all fun c2 =>
        if h1C < (c1 : ℤ) || h2C < (c2 : ℤ) then true
        else
          let jPt : LinDom3 := { qMax := qMax, lo1C := (c1 : ℤ), hi1C := (c1 : ℤ), lo2C := (c2 : ℤ), hi2C := (c2 : ℤ) }
          match cells.find? (fun p => p.1 == c1 && p.2.1 == c2) with
          | none => false
          | some (_, _, orule) =>
            checkOuterEqRuleProxyFences2D S gMetas anchors jPt xMax₁ xMax₂ a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ orule

/-- Fast short-circuiting cross-proxy proxy-fence check for any `PairRule2D` (O(1) for same-proxy pairs). -/
def checkPairRuleProxyFences2D (S : DrfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D)
    (anchors : ChunkTable2D Anchor2D) (xMax₁ xMax₂ : Nat)
    (a₁ : SharedAccessSummary) (info₁ : AccessInfo2D) (r0₁ r1₁ : Nat)
    (a₂ : SharedAccessSummary) (info₂ : AccessInfo2D) (r0₂ r1₂ : Nat)
    (rule : PairRule2D) : Bool :=
  if a₁.async == a₂.async then true
  else checkPairRuleProxyFences2DAux S qMax gMetas anchors xMax₁ xMax₂ a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule

private def sortedSubset2DAux : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => true
  | y :: ys, x :: xs =>
    if Nat.beq x y then sortedSubset2DAux ys xs
    else if Nat.ble y x then sortedSubset2DAux ys (x :: xs)
    else false

private theorem sortedSubset2DAux_sound :
    ∀ (ys xs : List Nat), sortedSubset2DAux ys xs = true → ∀ t ∈ xs, t ∈ ys
  | [], [], _, _, ht => by cases ht
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], _, _, ht => by cases ht
  | y :: ys, x :: xs, h, t, ht => by
    unfold sortedSubset2DAux at h
    split_ifs at h with heq hle
    · have hxy : x = y := Nat.beq_eq.mp heq
      subst hxy
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sortedSubset2DAux_sound ys xs h t ht')
    · exact List.mem_cons_of_mem _ (sortedSubset2DAux_sound ys (x :: xs) h t ht)

private def fastSubset2D (xs ys : List Nat) : Bool :=
  sortedSubset2DAux ys xs || xs.all (fun t => ys.contains t)

private theorem fastSubset2D_sound {xs ys : List Nat} (h : fastSubset2D xs ys = true) :
    ∀ t ∈ xs, t ∈ ys := by
  unfold fastSubset2D at h
  rcases Bool.or_eq_true_iff.mp h with hs | ha
  · exact sortedSubset2DAux_sound ys xs hs
  · intro t ht; exact List.contains_iff_mem.mp (List.all_eq_true.mp ha t ht)

/-- Per-slot optional dead-guard index lookup (`none` = live slot, `some gai` = dead via `addrTable[gai]`). -/
@[inline] def deadSlotAt2D (deadSlots : Array (Option Nat)) (slot : Nat) : Option Nat :=
  (deadSlots[slot]?).join

/-- Check that `ae`'s modular iteration bindings match phase slot `(r0, r1)` of `info` under `qMax`. -/
def checkSlotModBinds2D (qMax : ℤ) (info : AccessInfo2D) (r0 r1 : Nat) (ae : ModAddrEntry) : Bool :=
  let (h0Q, h0C) := outerSuperHi2D info r0
  let maxK0 : ℤ := (if info.outerTripsQ ≥ 0 then info.outerTripsQ * qMax + info.outerTripsC
                    else info.outerTripsQ + info.outerTripsC)
  (match ae.mod0? with
   | none => true
   | some (mP, rem, bnd) =>
     info.hasOuter &&
     if mP == 0 then h0Q == 0 && h0C == 0 && r0 == rem
     else decide (maxK0 ≤ (bnd : ℤ)) && decide (rem < mP) &&
       decide (info.outerMod % mP == 0) && decide (r0 % mP == rem)) &&
  (match ae.mod1? with
   | none => true
   | some (mP, rem, bnd) =>
     info.hasInner &&
     if mP == 0 then decide (innerSuperMax2D info r1 == some 0) && r1 == rem
     else decide (info.innerK ≤ bnd) && decide (rem < mP) &&
       decide (info.innerMod % mP == 0) && decide (r1 % mP == rem))

/-- Check all phase slots `(r0, r1)` of `info` (skipping dead-guard slots certified `constAddr 0`). -/
def checkAccessSlots2D (qMax : ℤ) (sc : SimdConsts) (adTr : ChunkTable2D ModAddrEntry)
    (ge : GuardEntry) (a : SharedAccessSummary) (info : AccessInfo2D)
    (deadSlots : Array (Option Nat) := #[]) : Bool :=
  let nSlots := info.outerMod * info.innerMod
  info.addrIdxs.size == nSlots && info.bboxes.size == nSlots &&
  (List.range info.outerMod).all fun r0 =>
    (List.range info.innerMod).all fun r1 =>
      if isSlotDead2D qMax info r0 r1 || ge.activeTids.isEmpty then true
      else
        let slot := r0 * info.innerMod + r1
        match deadSlotAt2D deadSlots slot with
        | some gai =>
          match ChunkTable2D.get adTr gai with
          | none => false
          | some gae =>
            termNoneUnder gae.addr a.guard &&
            fastSubset2D ge.activeTids gae.tids &&
            decide (a.parts ≤ gae.parts) &&
            checkSlotModBinds2D qMax info r0 r1 gae &&
            (gae.prof == .constAddr 0)
        | none =>
          match info.addrIdxs[slot]?, info.bboxes[slot]? with
          | some ai, some bb =>
            match ChunkTable2D.get adTr ai with
            | none => false
            | some ae =>
              symTermEq a.addr ae.addr &&
              fastSubset2D ge.activeTids ae.tids &&
              decide (a.parts ≤ ae.parts) &&
              checkSlotModBinds2D qMax info r0 r1 ae &&
              ae.prof.checkBboxFast sc a.bytes bb
          | _, _ => false

/-- Check one `AccessInfo2D` against `a : SharedAccessSummary`. -/
def checkAccessInfo2D (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat) (sc : SimdConsts)
    (gdTr : ChunkTable2D GuardEntry) (adTr : ChunkTable2D ModAddrEntry)
    (a : SharedAccessSummary) (info : AccessInfo2D)
    (deadSlots : Array (Option Nat) := #[]) : Bool :=
  a.group == info.grpIdx &&
  match ChunkTable2D.get gdTr info.guardIdx, S.groups[info.grpIdx]? with
  | some ge, some g =>
    guardNoIterPart ge.guard &&
    termNoneUnder ge.guard a.guard &&
    if ge.activeTids.isEmpty then true
    else
      fastSubset2D ge.activeTids g.threads &&
      decide (info.outerMod ≥ 1) && decide (info.innerMod ≥ 1) &&
      decide (info.outerMod * info.innerMod ≤ 64) &&
    -- Verify `a.iters` matches `(hasOuter, outerTripsQ, outerTripsC)` and `(hasInner, innerK)`
    (match info.hasOuter, info.hasInner, a.iters with
     | false, false, [] => true
     | true, false, [(0, tr0)] =>
       guardNoIterPart tr0 &&
       decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) &&
       match evalSymVal D tmapVals none atomsTop fuel tr0 with
       | some (.aff e0) => e0.aX == 0 && e0.aJ == 0 && e0.aQ == info.outerTripsQ && e0.aC == info.outerTripsC
       | _ => false
     | true, true, [(0, tr0), (1, tr1)] =>
       guardNoIterPart tr0 &&
       decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) && decide (info.innerK > 0) &&
       (match evalSymVal D tmapVals none atomsTop fuel tr0 with
        | some (.aff e0) => e0.aX == 0 && e0.aJ == 0 && e0.aQ == info.outerTripsQ && e0.aC == info.outerTripsC
        | _ => false) &&
       (match info.innerTrAddr? with
        | none =>
          decide (info.outerTripsQ ≥ 0) &&
          let Dlp := D.withLoop info.outerTripsQ.toNat (max 1 info.outerTripsC)
          match evalSymVal Dlp tmapVals (some ⟨0, 0, 1, 0⟩) atomsTop fuel tr1 with
          | some v1 => v1.asConst? == some (info.innerK : ℤ)
          | none => false
        | some trAi =>
          guardNoIterPart tr1 &&
          match ChunkTable2D.get adTr trAi with
          | none => false
          | some tae =>
            symTermEq tr1 tae.addr &&
            fastSubset2D ge.activeTids tae.tids &&
            decide (1 ≤ tae.parts) &&
            tae.mod0?.isNone && tae.mod1?.isNone &&
            tae.prof.checkBboxFast sc 1 ((info.innerK : ℤ), (info.innerK : ℤ) + 1))
     | _, _, _ => false) &&
    -- Verify every phase slot `(r0, r1)` has valid `ModAddrEntry` and `bbox` (or dead-guard cert)
    checkAccessSlots2D D.qMax sc adTr ge a info deadSlots
  | _, _ => false

private def checkOuterTrip2D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat) (tr0 : SymTerm) (oq oc : ℤ) : Bool :=
  guardNoIterPart tr0 &&
  match evalSymVal D tmapVals none atomsTop fuel tr0 with
  | some (.aff e0) => e0.aX == 0 && e0.aJ == 0 && e0.aQ == oq && e0.aC == oc
  | _ => false

private def checkOuterTripCached2D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat) (tr0 : SymTerm) (oq oc : ℤ)
    (trCache : List (SymTerm × ℤ × ℤ)) : Option (List (SymTerm × ℤ × ℤ)) :=
  match trCache.find? (fun c => symTermEq tr0 c.1) with
  | some (_, tq, tc) =>
    if tq == oq && tc == oc then some trCache else none
  | none =>
    if checkOuterTrip2D D tmapVals atomsTop fuel tr0 oq oc then
      some ((tr0, oq, oc) :: trCache)
    else none

private theorem checkOuterTripCached2D_sound {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {fuel : Nat} {tr0 : SymTerm} {oq oc : ℤ}
    {trCache trCache' : List (SymTerm × ℤ × ℤ)}
    (hinv : ∀ c ∈ trCache, checkOuterTrip2D D tmapVals atomsTop fuel c.1 c.2.1 c.2.2 = true)
    (h : checkOuterTripCached2D D tmapVals atomsTop fuel tr0 oq oc trCache = some trCache') :
    (∀ c ∈ trCache', checkOuterTrip2D D tmapVals atomsTop fuel c.1 c.2.1 c.2.2 = true) ∧
    checkOuterTrip2D D tmapVals atomsTop fuel tr0 oq oc = true := by
  unfold checkOuterTripCached2D at h
  cases hfd : trCache.find? (fun c => symTermEq tr0 c.1) with
  | some c =>
    rcases c with ⟨ct, tq, tc⟩
    rw [hfd] at h; dsimp only at h
    by_cases hqc : (tq == oq && tc == oc) = true
    · rw [if_pos hqc] at h; injection h with h'; subst h'
      have hmem := List.mem_of_find?_eq_some hfd
      have hteq : tr0 = ct := (symTermEq_iff _ _).mp (by simpa using List.find?_some hfd)
      simp only [Bool.and_eq_true, beq_iff_eq] at hqc
      have hot := hinv (ct, tq, tc) hmem
      rw [← hteq, hqc.1, hqc.2] at hot
      exact ⟨hinv, hot⟩
    · rw [if_neg hqc] at h; cases h
  | none =>
    rw [hfd] at h; dsimp only at h
    by_cases hot : checkOuterTrip2D D tmapVals atomsTop fuel tr0 oq oc = true
    · rw [if_pos hot] at h; injection h with h'; subst h'
      refine ⟨fun c hc => ?_, hot⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hot
      · exact hinv c hc'
    · rw [if_neg hot] at h; cases h

private def checkInnerTrAddr2D (sc : SimdConsts) (adTr : ChunkTable2D ModAddrEntry)
    (ge : GuardEntry) (tr1 : SymTerm) (trAi innerK : Nat) : Bool :=
  guardNoIterPart tr1 &&
  match ChunkTable2D.get adTr trAi with
  | none => false
  | some tae =>
    symTermEq tr1 tae.addr &&
    fastSubset2D ge.activeTids tae.tids &&
    decide (1 ≤ tae.parts) &&
    tae.mod0?.isNone && tae.mod1?.isNone &&
    tae.prof.checkBboxFast sc 1 ((innerK : ℤ), (innerK : ℤ) + 1)

private def checkInnerTrCached2D (sc : SimdConsts) (adTr : ChunkTable2D ModAddrEntry)
    (ge : GuardEntry) (guardIdx : Nat) (tr1 : SymTerm) (trAi innerK : Nat)
    (inCache : List (Nat × Nat × Nat × SymTerm)) : Option (List (Nat × Nat × Nat × SymTerm)) :=
  if inCache.any (fun c => c.1 == guardIdx && c.2.1 == trAi && c.2.2.1 == innerK && symTermEq tr1 c.2.2.2) then
    some inCache
  else if checkInnerTrAddr2D sc adTr ge tr1 trAi innerK then
    some ((guardIdx, trAi, innerK, tr1) :: inCache)
  else none

private theorem checkInnerTrCached2D_sound {sc : SimdConsts} {gdTr : ChunkTable2D GuardEntry}
    {adTr : ChunkTable2D ModAddrEntry} {ge : GuardEntry} {guardIdx trAi innerK : Nat} {tr1 : SymTerm}
    {inCache inCache' : List (Nat × Nat × Nat × SymTerm)}
    (hge : ChunkTable2D.get gdTr guardIdx = some ge)
    (hinv : ∀ c ∈ inCache, ∃ ge', ChunkTable2D.get gdTr c.1 = some ge' ∧ checkInnerTrAddr2D sc adTr ge' c.2.2.2 c.2.1 c.2.2.1 = true)
    (h : checkInnerTrCached2D sc adTr ge guardIdx tr1 trAi innerK inCache = some inCache') :
    (∀ c ∈ inCache', ∃ ge', ChunkTable2D.get gdTr c.1 = some ge' ∧ checkInnerTrAddr2D sc adTr ge' c.2.2.2 c.2.1 c.2.2.1 = true) ∧
    checkInnerTrAddr2D sc adTr ge tr1 trAi innerK = true := by
  unfold checkInnerTrCached2D at h
  by_cases hany : inCache.any (fun c => c.1 == guardIdx && c.2.1 == trAi && c.2.2.1 == innerK && symTermEq tr1 c.2.2.2) = true
  · rw [if_pos hany] at h; injection h with h'; subst h'
    obtain ⟨c, hcMem, hcEq⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hcEq
    obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, htr1Eq⟩ := hcEq
    obtain ⟨ge', hge', hinOk⟩ := hinv c hcMem
    rw [hc1, hge] at hge'; injection hge' with hgeEq; subst hgeEq
    have htr1Eq' : tr1 = c.2.2.2 := (symTermEq_iff _ _).mp htr1Eq
    rw [← htr1Eq', hc2, hc3] at hinOk
    exact ⟨hinv, hinOk⟩
  · rw [if_neg hany] at h
    by_cases hok : checkInnerTrAddr2D sc adTr ge tr1 trAi innerK = true
    · rw [if_pos hok] at h; injection h with h'; subst h'
      refine ⟨fun c hc => ?_, hok⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨ge, hge, hok⟩
      · exact hinv c hc'
    · rw [if_neg hok] at h; cases h

private def checkItersCached2D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat) (sc : SimdConsts)
    (adTr : ChunkTable2D ModAddrEntry) (ge : GuardEntry)
    (a : SharedAccessSummary) (info : AccessInfo2D)
    (trCache : List (SymTerm × ℤ × ℤ)) (inCache : List (Nat × Nat × Nat × SymTerm)) :
    Option (List (SymTerm × ℤ × ℤ) × List (Nat × Nat × Nat × SymTerm)) :=
  match info.hasOuter, info.hasInner, a.iters with
  | false, false, [] => some (trCache, inCache)
  | true, false, [(0, tr0)] =>
    if !decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) then none
    else (checkOuterTripCached2D D tmapVals atomsTop fuel tr0 info.outerTripsQ info.outerTripsC trCache).map (·, inCache)
  | true, true, [(0, tr0), (1, tr1)] =>
    if !(decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) && decide (info.innerK > 0)) then none
    else
      match checkOuterTripCached2D D tmapVals atomsTop fuel tr0 info.outerTripsQ info.outerTripsC trCache with
      | none => none
      | some trCache' =>
        match info.innerTrAddr? with
        | none =>
          if decide (info.outerTripsQ ≥ 0) &&
             (let Dlp := D.withLoop info.outerTripsQ.toNat (max 1 info.outerTripsC)
              match evalSymVal Dlp tmapVals (some ⟨0, 0, 1, 0⟩) atomsTop fuel tr1 with
              | some v1 => v1.asConst? == some (info.innerK : ℤ)
              | none => false) then some (trCache', inCache)
          else none
        | some trAi =>
          (checkInnerTrCached2D sc adTr ge info.guardIdx tr1 trAi info.innerK inCache).map (trCache', ·)
  | _, _, _ => none

private theorem checkItersCached2D_sound {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {fuel : Nat} {sc : SimdConsts}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry}
    {ge : GuardEntry} {a : SharedAccessSummary} {info : AccessInfo2D}
    {trCache trCache' : List (SymTerm × ℤ × ℤ)} {inCache inCache' : List (Nat × Nat × Nat × SymTerm)}
    (hge : ChunkTable2D.get gdTr info.guardIdx = some ge)
    (htrInv : ∀ c ∈ trCache, checkOuterTrip2D D tmapVals atomsTop fuel c.1 c.2.1 c.2.2 = true)
    (hinInv : ∀ c ∈ inCache, ∃ ge', ChunkTable2D.get gdTr c.1 = some ge' ∧ checkInnerTrAddr2D sc adTr ge' c.2.2.2 c.2.1 c.2.2.1 = true)
    (h : checkItersCached2D D tmapVals atomsTop fuel sc adTr ge a info trCache inCache = some (trCache', inCache')) :
    (∀ c ∈ trCache', checkOuterTrip2D D tmapVals atomsTop fuel c.1 c.2.1 c.2.2 = true) ∧
    (∀ c ∈ inCache', ∃ ge', ChunkTable2D.get gdTr c.1 = some ge' ∧ checkInnerTrAddr2D sc adTr ge' c.2.2.2 c.2.1 c.2.2.1 = true) ∧
    ((match info.hasOuter, info.hasInner, a.iters with
      | false, false, [] => true
      | true, false, [(0, tr0)] =>
        guardNoIterPart tr0 &&
        decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) &&
        match evalSymVal D tmapVals none atomsTop fuel tr0 with
        | some (.aff e0) => e0.aX == 0 && e0.aJ == 0 && e0.aQ == info.outerTripsQ && e0.aC == info.outerTripsC
        | _ => false
      | true, true, [(0, tr0), (1, tr1)] =>
        guardNoIterPart tr0 &&
        decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) && decide (info.innerK > 0) &&
        (match evalSymVal D tmapVals none atomsTop fuel tr0 with
         | some (.aff e0) => e0.aX == 0 && e0.aJ == 0 && e0.aQ == info.outerTripsQ && e0.aC == info.outerTripsC
         | _ => false) &&
        (match info.innerTrAddr? with
         | none =>
           decide (info.outerTripsQ ≥ 0) &&
           let Dlp := D.withLoop info.outerTripsQ.toNat (max 1 info.outerTripsC)
           match evalSymVal Dlp tmapVals (some ⟨0, 0, 1, 0⟩) atomsTop fuel tr1 with
           | some v1 => v1.asConst? == some (info.innerK : ℤ)
           | none => false
         | some trAi =>
           guardNoIterPart tr1 &&
           match ChunkTable2D.get adTr trAi with
           | none => false
           | some tae =>
             symTermEq tr1 tae.addr &&
             fastSubset2D ge.activeTids tae.tids &&
             decide (1 ≤ tae.parts) &&
             tae.mod0?.isNone && tae.mod1?.isNone &&
             tae.prof.checkBboxFast sc 1 ((info.innerK : ℤ), (info.innerK : ℤ) + 1))
      | _, _, _ => false) = true) := by
  unfold checkItersCached2D at h
  cases ho : info.hasOuter <;> cases hi : info.hasInner <;> cases hit : a.iters with
  | nil =>
    simp only [ho, hi, hit] at h ⊢
    first | contradiction | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨htrInv, hinInv, trivial⟩)
  | cons p0 rest =>
    cases rest with
    | nil =>
      rcases p0 with ⟨d0, tr0⟩
      cases d0 with
      | succ _ => simp only [ho, hi, hit] at h; cases h
      | zero =>
        simp only [ho, hi, hit] at h ⊢
        first | contradiction | (
          by_cases hdiv : decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) = true
          · simp only [hdiv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases htc : checkOuterTripCached2D D tmapVals atomsTop fuel tr0 info.outerTripsQ info.outerTripsC trCache with
            | none => rw [htc] at h; cases h
            | some tc1 =>
              rw [htc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨htrInv', hot⟩ := checkOuterTripCached2D_sound htrInv htc
              unfold checkOuterTrip2D at hot
              obtain ⟨hg0, hev0⟩ := Bool.and_eq_true_iff.mp hot
              refine ⟨htrInv', hinInv, ?_⟩
              simp only [hg0, hdiv, Bool.and_self, Bool.true_and]; exact hev0
          · have hdivF : decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) = false := Bool.eq_false_iff.mpr hdiv
            simp only [hdivF, Bool.not_false, ↓reduceIte] at h; cases h)
    | cons p1 rest2 =>
      cases rest2 with
      | cons _ _ => simp only [ho, hi, hit] at h; cases h
      | nil =>
        rcases p0 with ⟨d0, tr0⟩; rcases p1 with ⟨d1, tr1⟩
        cases d0 with
        | succ _ => simp only [ho, hi, hit] at h; cases h
        | zero =>
          cases d1 with
          | zero => simp only [ho, hi, hit] at h; cases h
          | succ d1' =>
            cases d1' with
            | succ _ => simp only [ho, hi, hit] at h; cases h
            | zero =>
              simp only [ho, hi, hit] at h ⊢
              first | contradiction | (
                by_cases hdk : (decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) && decide (info.innerK > 0)) = true
                · simp only [hdk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨hdiv, hkPos⟩ := Bool.and_eq_true_iff.mp hdk
                  cases htc : checkOuterTripCached2D D tmapVals atomsTop fuel tr0 info.outerTripsQ info.outerTripsC trCache with
                  | none => rw [htc] at h; cases h
                  | some tc1 =>
                    rw [htc] at h; dsimp only at h
                    obtain ⟨htrInv', hot⟩ := checkOuterTripCached2D_sound htrInv htc
                    unfold checkOuterTrip2D at hot
                    obtain ⟨hg0, hev0⟩ := Bool.and_eq_true_iff.mp hot
                    cases hta : info.innerTrAddr? with
                    | none =>
                      rw [hta] at h; dsimp only at h
                      split_ifs at h with hin0
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      refine ⟨htrInv', hinInv, ?_⟩
                      simp only [hg0, hdiv, hkPos, hev0, Bool.and_self, Bool.true_and]; exact hin0
                    | some trAi =>
                      rw [hta] at h; dsimp only at h
                      cases hic : checkInnerTrCached2D sc adTr ge info.guardIdx tr1 trAi info.innerK inCache with
                      | none => rw [hic] at h; cases h
                      | some ic1 =>
                        rw [hic] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        obtain ⟨hinInv', hinOk⟩ := checkInnerTrCached2D_sound hge hinInv hic
                        refine ⟨htrInv', hinInv', ?_⟩
                        simp only [hg0, hdiv, hkPos, hev0, Bool.and_self, Bool.true_and]
                        exact hinOk
                · have hdkF : (decide (info.outerTripsQ % (info.outerMod : ℤ) == 0) && decide (info.innerK > 0)) = false :=
                    Bool.eq_false_iff.mpr hdk
                  simp only [hdkF, Bool.not_false, ↓reduceIte] at h; cases h)

private def checkAccessInfosList2DCached (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat) (sc : SimdConsts)
    (gdTr : ChunkTable2D GuardEntry) (adTr : ChunkTable2D ModAddrEntry)
    (trCache : List (SymTerm × ℤ × ℤ)) (inCache : List (Nat × Nat × Nat × SymTerm)) :
    List SharedAccessSummary → List AccessInfo2D → List (Array (Option Nat)) → Bool
  | [], [], _ => true
  | a :: as, info :: infos, deadss =>
    let dSlots := deadss.headD #[]
    let dRest := deadss.tail
    a.group == info.grpIdx &&
    match ChunkTable2D.get gdTr info.guardIdx, S.groups[info.grpIdx]? with
    | some ge, some g =>
      guardNoIterPart ge.guard &&
      termNoneUnder ge.guard a.guard &&
      if ge.activeTids.isEmpty then
        checkAccessInfosList2DCached S D tmapVals atomsTop fuel sc gdTr adTr trCache inCache as infos dRest
      else
        fastSubset2D ge.activeTids g.threads &&
        decide (info.outerMod ≥ 1) && decide (info.innerMod ≥ 1) &&
        decide (info.outerMod * info.innerMod ≤ 64) &&
        match checkItersCached2D D tmapVals atomsTop fuel sc adTr ge a info trCache inCache with
        | none => false
        | some (trCache', inCache') =>
          checkAccessSlots2D D.qMax sc adTr ge a info dSlots &&
          checkAccessInfosList2DCached S D tmapVals atomsTop fuel sc gdTr adTr trCache' inCache' as infos dRest
    | _, _ => false
  | _, _, _ => false

private theorem list_headD_getElem?_zero {α : Type} (xs : List α) (d : α) :
    xs.headD d = (xs[0]?).getD d := by
  cases xs <;> rfl

private theorem list_tail_getElem? {α : Type} (xs : List α) (n : Nat) :
    xs.tail[n]? = xs[n + 1]? := by
  cases xs <;> simp

private theorem checkAccessInfosList2DCached_getElem {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {fuel : Nat} {sc : SimdConsts}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry} :
    ∀ (trCache : List (SymTerm × ℤ × ℤ)) (inCache : List (Nat × Nat × Nat × SymTerm))
      (as : List SharedAccessSummary) (infos : List AccessInfo2D) (deadss : List (Array (Option Nat)))
      (idx : Nat) (a : SharedAccessSummary),
      (∀ c ∈ trCache, checkOuterTrip2D D tmapVals atomsTop fuel c.1 c.2.1 c.2.2 = true) →
      (∀ c ∈ inCache, ∃ ge, ChunkTable2D.get gdTr c.1 = some ge ∧ checkInnerTrAddr2D sc adTr ge c.2.2.2 c.2.1 c.2.2.1 = true) →
      checkAccessInfosList2DCached S D tmapVals atomsTop fuel sc gdTr adTr trCache inCache as infos deadss = true →
      as[idx]? = some a →
      ∃ info, infos[idx]? = some info ∧
        checkAccessInfo2D S D tmapVals atomsTop fuel sc gdTr adTr a info ((deadss[idx]?).getD #[]) = true
  | _, _, [], _, _, _, _, _, _, _, ha => by simp at ha
  | _, _, _ :: _, [], _, _, _, _, _, hchk, _ => by simp [checkAccessInfosList2DCached] at hchk
  | trCache, inCache, a0 :: as, inf0 :: infos, deadss, idx, a, htrInv, hinInv, hchk, ha => by
    unfold checkAccessInfosList2DCached at hchk
    obtain ⟨hgrpEq, h0b⟩ := Bool.and_eq_true_iff.mp hchk
    cases hge : ChunkTable2D.get gdTr inf0.guardIdx with
    | none => rw [hge] at h0b; cases h0b
    | some ge =>
      cases hg : S.groups[inf0.grpIdx]? with
      | none => rw [hge, hg] at h0b; cases h0b
      | some g =>
        rw [hge, hg] at h0b; dsimp only at h0b
        obtain ⟨hgdPair, hbody⟩ := Bool.and_eq_true_iff.mp h0b
        obtain ⟨hgdNI, hgdImp⟩ := Bool.and_eq_true_iff.mp hgdPair
        by_cases hempty : ge.activeTids.isEmpty = true
        · rw [if_pos hempty] at hbody
          cases idx with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
            refine ⟨inf0, rfl, ?_⟩
            unfold checkAccessInfo2D
            rw [hgrpEq, hge, hg]; simp [hgdNI, hgdImp, hempty]
          | succ idx' =>
            simp only [List.getElem?_cons_succ] at ha
            simpa [list_tail_getElem?] using
              checkAccessInfosList2DCached_getElem trCache inCache as infos deadss.tail idx' a htrInv hinInv hbody ha
        · rw [if_neg hempty] at hbody
          obtain ⟨hpre, htrMatch⟩ := Bool.and_eq_true_iff.mp hbody
          cases htrE : checkItersCached2D D tmapVals atomsTop fuel sc adTr ge a0 inf0 trCache inCache with
          | none => rw [htrE] at htrMatch; cases htrMatch
          | some pC =>
            rcases pC with ⟨trC', inC'⟩
            rw [htrE] at htrMatch; dsimp only at htrMatch
            obtain ⟨hslots, hrest⟩ := Bool.and_eq_true_iff.mp htrMatch
            obtain ⟨htrInv', hinInv', hitOk⟩ := checkItersCached2D_sound hge htrInv hinInv htrE
            cases idx with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at ha; subst ha
              refine ⟨inf0, rfl, ?_⟩
              unfold checkAccessInfo2D
              rw [hgrpEq, hge, hg]; simp only [Bool.true_and, hgdNI, hgdImp, if_neg hempty]
              rw [hpre, hitOk, ← list_headD_getElem?_zero, hslots]; rfl
            | succ idx' =>
              simp only [List.getElem?_cons_succ] at ha
              simpa [list_tail_getElem?] using
                checkAccessInfosList2DCached_getElem trC' inC' as infos deadss.tail idx' a htrInv' hinInv' hrest ha

private def checkAccessInfosList2D (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (fuel : Nat) (sc : SimdConsts)
    (gdTr : ChunkTable2D GuardEntry) (adTr : ChunkTable2D ModAddrEntry)
    (as : List SharedAccessSummary) (infos : List AccessInfo2D)
    (deadss : List (Array (Option Nat)) := []) : Bool :=
  checkAccessInfosList2DCached S D tmapVals atomsTop fuel sc gdTr adTr [] [] as infos deadss

private theorem checkAccessInfosList2D_getElem {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {fuel : Nat} {sc : SimdConsts}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry}
    (as : List SharedAccessSummary) (infos : List AccessInfo2D) (idx : Nat) (a : SharedAccessSummary)
    {deadss : List (Array (Option Nat))}
    (hchk : checkAccessInfosList2D S D tmapVals atomsTop fuel sc gdTr adTr as infos deadss = true)
    (ha : as[idx]? = some a) :
    ∃ info, infos[idx]? = some info ∧
      checkAccessInfo2D S D tmapVals atomsTop fuel sc gdTr adTr a info ((deadss[idx]?).getD #[]) = true :=
  checkAccessInfosList2DCached_getElem [] [] as infos deadss idx a (fun _ h => by cases h) (fun _ h => by cases h) hchk ha

/-- Active non-dead 2D phase slot item for O(N log N) bounding-box sweep-line pair checking. -/
private structure PhaseItem2D where
  idx    : Nat
  r0     : Nat
  r1     : Nat
  slot   : Nat
  xMax   : Nat
  a      : SharedAccessSummary
  info   : AccessInfo2D
  ge     : GuardEntry
  prof   : AddrProfile
  bbLo   : ℤ
  bbHi   : ℤ
  bucket : List Nat
  mask?  : Option (Nat × Nat)

private inductive MaskTree2D where
  | leaf (m : Nat)
  | node (l r : MaskTree2D)

private def MaskTree2D.empty : Nat → MaskTree2D
  | 0 => .leaf 0
  | d + 1 => let e := MaskTree2D.empty d; .node e e

private def MaskTree2D.setBit : Nat → MaskTree2D → Nat → Nat → MaskTree2D
  | 0, .leaf m, _, bit => forceNatK (Nat.lor m bit) .leaf
  | d + 1, .node l r, idx, bit =>
    let half := Nat.shiftLeft 1 d
    if Nat.ble half idx then .node l (MaskTree2D.setBit d r (Nat.sub idx half) bit)
    else .node (MaskTree2D.setBit d l idx bit) r
  | _, m, _, _ => m

private def MaskTree2D.toNat : Nat → MaskTree2D → Nat
  | 0, .leaf m => m
  | d + 1, .node l r =>
    let nl := MaskTree2D.toNat d l
    let nr := MaskTree2D.toNat d r
    if Nat.beq nr 0 then nl
    else forceNatK (Nat.lor nl (Nat.shiftLeft nr (Nat.mul 512 (Nat.shiftLeft 1 d)))) id
  | _, _ => 0

private def MaskTree2D.shapeOk : Nat → MaskTree2D → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => MaskTree2D.shapeOk d l ∧ MaskTree2D.shapeOk d r
  | _, _ => False

private def MaskTree2D.getBit : Nat → MaskTree2D → Nat → Bool
  | 0, .leaf m, s => if s < 512 then m.testBit s else false
  | d + 1, .node l r, s =>
    let halfBits := 512 * (2 ^ d)
    if s < halfBits then MaskTree2D.getBit d l s
    else MaskTree2D.getBit d r (s - halfBits)
  | _, _, _ => false

private theorem MaskTree2D.shapeOk_empty : ∀ d, MaskTree2D.shapeOk d (MaskTree2D.empty d)
  | 0 => trivial
  | d + 1 => ⟨shapeOk_empty d, shapeOk_empty d⟩

private theorem MaskTree2D.shapeOk_setBit : ∀ d t idx bit,
    MaskTree2D.shapeOk d t → MaskTree2D.shapeOk d (MaskTree2D.setBit d t idx bit)
  | 0, .leaf _, _, _, _ => by simp [MaskTree2D.setBit, forceNatK_eq, MaskTree2D.shapeOk]
  | d + 1, .node l r, idx, bit, ⟨hl, hr⟩ => by
    simp only [MaskTree2D.setBit]
    split_ifs
    · exact ⟨hl, shapeOk_setBit d r _ bit hr⟩
    · exact ⟨shapeOk_setBit d l idx bit hl, hr⟩
  | 0, .node .., _, _, h => by cases h
  | _ + 1, .leaf _, _, _, h => by cases h

private theorem testBit_natLor2D (a b k : Nat) : (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) :=
  Nat.testBit_or a b k

private theorem shiftLeft_one_eq2D (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k; rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem MaskTree2D.getBit_setBit_mono : ∀ d t idx bit s,
    MaskTree2D.shapeOk d t → MaskTree2D.getBit d t s = true →
    MaskTree2D.getBit d (MaskTree2D.setBit d t idx bit) s = true
  | 0, .leaf m, _, bit, s, _, hs => by
    simp only [MaskTree2D.setBit, forceNatK_eq, MaskTree2D.getBit] at hs ⊢
    split_ifs at hs ⊢
    rw [testBit_natLor2D, hs, Bool.true_or]
  | d + 1, .node l r, idx, bit, s, ⟨hl, hr⟩, hs => by
    simp only [MaskTree2D.setBit]
    split_ifs
    · simp only [MaskTree2D.getBit] at hs ⊢
      split_ifs at hs ⊢
      · exact hs
      · exact getBit_setBit_mono d r _ bit _ hr hs
    · simp only [MaskTree2D.getBit] at hs ⊢
      split_ifs at hs ⊢
      · exact getBit_setBit_mono d l _ bit _ hl hs
      · exact hs
  | 0, .node .., _, _, _, h, _ => by cases h
  | _ + 1, .leaf _, _, _, _, h, _ => by cases h

private theorem MaskTree2D.getBit_setBit_self : ∀ d t s,
    MaskTree2D.shapeOk d t → s < 512 * 2 ^ d →
    MaskTree2D.getBit d (MaskTree2D.setBit d t (s / 512) (Nat.shiftLeft 1 (s % 512))) s = true
  | 0, .leaf m, s, _, hs => by
    have hlt : s < 512 := by simpa using hs
    simp only [MaskTree2D.setBit, forceNatK_eq, MaskTree2D.getBit, hlt, ↓reduceIte]
    rw [testBit_natLor2D, Nat.mod_eq_of_lt hlt, shiftLeft_one_eq2D, Nat.testBit_two_pow_self, Bool.or_true]
  | d + 1, .node l r, s, ⟨hl, hr⟩, hs => by
    have h2 : 512 * 2 ^ (d + 1) = 512 * 2 ^ d + 512 * 2 ^ d := by rw [Nat.pow_succ]; omega
    unfold MaskTree2D.setBit
    have hpow : Nat.shiftLeft 1 d = 2 ^ d := shiftLeft_one_eq2D d
    rw [hpow]
    by_cases hlt : s < 512 * 2 ^ d
    · have hble : Nat.ble (2 ^ d) (s / 512) = false := by
        cases hb : Nat.ble (2 ^ d) (s / 512) with
        | false => rfl
        | true => have := Nat.le_of_ble_eq_true hb; have : 2 ^ d * 512 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mp this; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte, MaskTree2D.getBit, hlt]
      exact getBit_setBit_self d l s hl hlt
    · have hge : 2 ^ d ≤ s / 512 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hble : Nat.ble (2 ^ d) (s / 512) = true := Nat.ble_eq.mpr hge
      simp only [hble, ↓reduceIte, MaskTree2D.getBit, hlt]
      have hsub1 : Nat.sub (s / 512) (2 ^ d) = (s - 512 * 2 ^ d) / 512 := by
        change s / 512 - 2 ^ d = (s - 512 * 2 ^ d) / 512
        have : s = (s - 512 * 2 ^ d) + 2 ^ d * 512 := by omega
        conv_lhs => rw [this, Nat.add_mul_div_right _ _ (by omega)]
        omega
      have hsub2 : s % 512 = (s - 512 * 2 ^ d) % 512 := by
        have : s = (s - 512 * 2 ^ d) + 2 ^ d * 512 := by omega
        conv_lhs => rw [this, Nat.add_mul_mod_self_right]
      rw [hsub1, hsub2]
      exact getBit_setBit_self d r (s - 512 * 2 ^ d) hr (by omega)
  | 0, .node .., _, h, _ => by cases h
  | _ + 1, .leaf _, _, h, _ => by cases h

private theorem MaskTree2D.testBit_toNat : ∀ d t s,
    MaskTree2D.shapeOk d t → MaskTree2D.getBit d t s = true → (MaskTree2D.toNat d t).testBit s = true
  | 0, .leaf m, s, _, hs => by
    simp only [MaskTree2D.getBit] at hs
    split_ifs at hs
    exact hs
  | d + 1, .node l r, s, ⟨hl, hr⟩, hs => by
    simp only [MaskTree2D.toNat]
    have hpow : Nat.mul 512 (Nat.shiftLeft 1 d) = 512 * 2 ^ d := by
      change 512 * (Nat.shiftLeft 1 d) = 512 * 2 ^ d; rw [shiftLeft_one_eq2D]
    simp only [MaskTree2D.getBit] at hs
    split_ifs at hs with hlt
    · split_ifs with h0
      · exact testBit_toNat d l s hl hs
      · simp only [forceNatK_eq, id_eq, hpow]
        rw [testBit_natLor2D, testBit_toNat d l s hl hs, Bool.true_or]
    · have hrTrue := testBit_toNat d r (s - 512 * 2 ^ d) hr hs
      split_ifs with h0
      · have hr0 : MaskTree2D.toNat d r = 0 := Nat.eq_of_beq_eq_true h0
        rw [hr0] at hrTrue; simp at hrTrue
      · simp only [forceNatK_eq, id_eq, hpow]
        rw [testBit_natLor2D]
        have hge : 512 * 2 ^ d ≤ s := by omega
        have hsh : (Nat.shiftLeft (MaskTree2D.toNat d r) (512 * 2 ^ d)).testBit s = true := by
          change ((MaskTree2D.toNat d r) <<< (512 * 2 ^ d)).testBit s = true
          rw [Nat.testBit_shiftLeft]; simp [hge, hrTrue]
        rw [hsh, Bool.or_true]
  | 0, .node .., _, h, _ => by cases h
  | _ + 1, .leaf _, _, h, _ => by cases h

private def mask512_2D : Nat := 2 ^ 512 - 1

private def splitChunk8_2D (hi : Nat) : List Nat → List Nat → List Nat × List Nat
  | [], acc => (acc.reverse, [])
  | t :: ts, acc =>
    if Nat.ble t hi then splitChunk8_2D hi ts (t :: acc)
    else (acc.reverse, t :: ts)

private theorem splitChunk8_2D_props (hi : Nat) :
    ∀ (ts acc : List Nat),
      (∀ x ∈ acc, x ≤ hi) →
      (∀ x ∈ (splitChunk8_2D hi ts acc).1, x ≤ hi) ∧
      ∀ x, (x ∈ ts ∨ x ∈ acc) → x ∈ (splitChunk8_2D hi ts acc).1 ∨ x ∈ (splitChunk8_2D hi ts acc).2
  | [], acc, hacc => by
    simp only [splitChunk8_2D]
    exact ⟨fun x hx => hacc x (List.mem_reverse.mp hx),
      fun x hx => Or.inl (List.mem_reverse.mpr (hx.elim (fun h => by cases h) id))⟩
  | t :: ts, acc, hacc => by
    unfold splitChunk8_2D
    by_cases hle : Nat.ble t hi = true
    · simp only [hle, ↓reduceIte]
      have hacc' : ∀ x ∈ t :: acc, x ≤ hi := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Nat.le_of_ble_eq_true hle
        · exact hacc x hx'
      obtain ⟨h1, h2⟩ := splitChunk8_2D_props hi ts (t :: acc) hacc'
      refine ⟨h1, fun x hx => h2 x ?_⟩
      rcases hx with hmem | hmem
      · rcases List.mem_cons.mp hmem with rfl | ht'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl ht'
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
    · simp only [hle, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun x hx => hacc x (List.mem_reverse.mp hx), fun x hx => ?_⟩
      rcases hx with hmem | hmem
      · exact Or.inr hmem
      · exact Or.inl (List.mem_reverse.mpr hmem)

private def simdLaneChunk8_2D (base bytes maxSlot : Nat) (w cur : Nat) (mt : MaskTree2D) : List Nat → Option MaskTree2D
  | [] => some mt
  | t :: ts =>
    if Nat.ble cur t then
      let w' := Nat.shiftRight w (Nat.mul 64 (Nat.sub t cur))
      forceNatK w' fun w'' =>
        let z := Nat.land w'' 4294967295
        forceNatK z fun z' =>
          if Nat.ble base z' && Nat.ble (Nat.add z' bytes) 4294967296 then
            let d := Nat.sub z' base
            forceNatK d fun d' =>
              if Nat.beq (Nat.mod d' bytes) 0 then
                let s := Nat.div d' bytes
                forceNatK s fun s' =>
                  if Nat.ble s' maxSlot then
                    let bkt := Nat.div s' 512
                    let off := Nat.mod s' 512
                    let bit := Nat.shiftLeft 1 off
                    forceNatK bkt fun bkt' => forceNatK bit fun bit' =>
                      simdLaneChunk8_2D base bytes maxSlot w'' t (MaskTree2D.setBit 5 mt bkt' bit') ts
                  else none
              else none
          else none
    else none

private theorem simdLane_mod512_2D (v0 baseT t : Nat) (hge : baseT ≤ t) (hle : t ≤ baseT + 7) :
    Nat.land (Nat.shiftRight (Nat.land (v0 >>> (64 * baseT)) mask512_2D) (64 * (t - baseT))) 4294967295 =
      simdLane v0 t := by
  apply Nat.eq_of_testBit_eq; intro k
  have hm512 : mask512_2D = 2 ^ 512 - 1 := rfl
  have h429 : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
  unfold simdLane
  change (((v0 >>> (64 * baseT)) &&& mask512_2D) >>> (64 * (t - baseT)) &&& 4294967295).testBit k =
    ((v0 >>> (64 * t)) % 2 ^ 32).testBit k
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases hk : k < 32
  · have hlt512 : 64 * (t - baseT) + k < 512 := by omega
    rw [h429, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true, Bool.true_and]
    rw [Nat.testBit_and, hm512, Nat.testBit_two_pow_sub_one, decide_eq_true hlt512, Bool.and_true]
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    have heq : 64 * baseT + (64 * (t - baseT) + k) = 64 * t + k := by omega
    rw [heq]
  · rw [h429, Nat.testBit_two_pow_sub_one, decide_eq_false hk, Bool.and_false, Bool.false_and]

private theorem simdLaneChunk8_2D_sound {base bytes maxSlot : Nat} (hmax : maxSlot < 16384) (v0 baseT : Nat) :
    ∀ (ts : List Nat) (cur : Nat) (mt mtOut : MaskTree2D),
      MaskTree2D.shapeOk 5 mt →
      baseT ≤ cur →
      (∀ t ∈ ts, t ≤ baseT + 7) →
      simdLaneChunk8_2D base bytes maxSlot ((Nat.land (v0 >>> (64 * baseT)) mask512_2D) >>> (64 * (cur - baseT))) cur mt ts = some mtOut →
      MaskTree2D.shapeOk 5 mtOut ∧
      (∀ s, MaskTree2D.getBit 5 mt s = true → MaskTree2D.getBit 5 mtOut s = true) ∧
      (∀ t ∈ ts,
        let z := simdLane v0 t
        base ≤ z ∧ z + bytes ≤ 4294967296 ∧ (z - base) % bytes = 0 ∧
        MaskTree2D.getBit 5 mtOut ((z - base) / bytes) = true)
  | [], _, mt, mtOut, hok, _, _, h => by
    unfold simdLaneChunk8_2D at h; injection h with h'; subst h'
    exact ⟨hok, fun _ hs => hs, fun _ hm => by cases hm⟩
  | t0 :: ts, cur, mt, mtOut, hok, hbc, hhi, h => by
    unfold simdLaneChunk8_2D at h
    by_cases hct : Nat.ble cur t0 = true
    · simp only [hct, ↓reduceIte, forceNatK_eq] at h
      have hct' : cur ≤ t0 := Nat.le_of_ble_eq_true hct
      have ht0hi : t0 ≤ baseT + 7 := hhi t0 List.mem_cons_self
      have hsh : Nat.shiftRight ((Nat.land (v0 >>> (64 * baseT)) mask512_2D) >>> (64 * (cur - baseT))) (Nat.mul 64 (Nat.sub t0 cur)) =
          (Nat.land (v0 >>> (64 * baseT)) mask512_2D) >>> (64 * (t0 - baseT)) := by
        change (((Nat.land (v0 >>> (64 * baseT)) mask512_2D) >>> (64 * (cur - baseT))) >>> (64 * (t0 - cur))) = _
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have hexp : 64 * (cur - baseT) + 64 * (t0 - cur) = 64 * (t0 - baseT) := by omega
        rw [hexp, ← Nat.shiftRight_eq_div_pow]
      rw [hsh] at h
      have hlane : Nat.land ((Nat.land (v0 >>> (64 * baseT)) mask512_2D) >>> (64 * (t0 - baseT))) 4294967295 = simdLane v0 t0 :=
        simdLane_mod512_2D v0 baseT t0 (by omega) ht0hi
      rw [hlane] at h
      set z0 := simdLane v0 t0
      by_cases hrng : (Nat.ble base z0 && Nat.ble (Nat.add z0 bytes) 4294967296) = true
      · simp only [hrng, ↓reduceIte] at h
        have ⟨hbase0, htop0⟩ := Bool.and_eq_true_iff.mp hrng
        have hbase0' : base ≤ z0 := Nat.le_of_ble_eq_true hbase0
        have htop0' : z0 + bytes ≤ 4294967296 := Nat.le_of_ble_eq_true htop0
        by_cases hmod : Nat.beq (Nat.mod (Nat.sub z0 base) bytes) 0 = true
        · simp only [hmod, ↓reduceIte] at h
          have hmod' : (z0 - base) % bytes = 0 := Nat.eq_of_beq_eq_true hmod
          set s0 := Nat.div (Nat.sub z0 base) bytes
          by_cases hms : Nat.ble s0 maxSlot = true
          · simp only [hms, ↓reduceIte] at h
            have hs0lt : s0 < 512 * 2 ^ 5 := by have := Nat.le_of_ble_eq_true hms; omega
            have hok1 : MaskTree2D.shapeOk 5 (MaskTree2D.setBit 5 mt (Nat.div s0 512) (Nat.shiftLeft 1 (Nat.mod s0 512))) :=
              MaskTree2D.shapeOk_setBit 5 mt _ _ hok
            have ih := simdLaneChunk8_2D_sound hmax v0 baseT ts t0 _ mtOut hok1 (by omega)
              (fun t ht => hhi t (List.mem_cons_of_mem _ ht)) h
            refine ⟨ih.1, fun s hs => ih.2.1 s (MaskTree2D.getBit_setBit_mono 5 mt _ _ s hok hs), fun t ht => ?_⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · refine ⟨hbase0', htop0', hmod', ih.2.1 s0 (MaskTree2D.getBit_setBit_self 5 mt s0 hok hs0lt)⟩
            · exact ih.2.2 t ht'
          · simp only [hms, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hrng, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h; cases h

private def simdLaneMaskFast2D (base bytes maxSlot : Nat) (v cur : Nat) (mt : MaskTree2D) : Nat → List Nat → Option MaskTree2D
  | _, [] => some mt
  | 0, _ => none
  | fuel + 1, t :: ts =>
    if Nat.ble cur t then
      let v' := Nat.shiftRight v (Nat.mul 64 (Nat.sub t cur))
      forceNatK v' fun v'' =>
        let (grp, rest) := splitChunk8_2D (Nat.add t 7) (t :: ts) []
        let win := Nat.land v'' mask512_2D
        forceNatK win fun win' =>
          match simdLaneChunk8_2D base bytes maxSlot win' t mt grp with
          | none => none
          | some mt' => simdLaneMaskFast2D base bytes maxSlot v'' t mt' fuel rest
    else none

private theorem simdLaneMaskFast2D_sound {base bytes maxSlot : Nat} (hmax : maxSlot < 16384) (v0 : Nat) :
    ∀ (fuel : Nat) (ts : List Nat) (cur : Nat) (mt mtOut : MaskTree2D),
      MaskTree2D.shapeOk 5 mt →
      simdLaneMaskFast2D base bytes maxSlot (v0 >>> (64 * cur)) cur mt fuel ts = some mtOut →
      MaskTree2D.shapeOk 5 mtOut ∧
      (∀ s, MaskTree2D.getBit 5 mt s = true → MaskTree2D.getBit 5 mtOut s = true) ∧
      (∀ t ∈ ts,
        let z := simdLane v0 t
        base ≤ z ∧ z + bytes ≤ 4294967296 ∧ (z - base) % bytes = 0 ∧
        MaskTree2D.getBit 5 mtOut ((z - base) / bytes) = true)
  | _, [], _, mt, mtOut, hok, h => by
    unfold simdLaneMaskFast2D at h; injection h with h'; subst h'
    exact ⟨hok, fun _ hs => hs, fun _ hm => by cases hm⟩
  | 0, _ :: _, _, _, _, _, h => by cases h
  | fuel + 1, t0 :: ts, cur, mt, mtOut, hok, h => by
    unfold simdLaneMaskFast2D at h
    by_cases hct : Nat.ble cur t0 = true
    · simp only [hct, ↓reduceIte, forceNatK_eq] at h
      have hct' : cur ≤ t0 := Nat.le_of_ble_eq_true hct
      have hsh : Nat.shiftRight (v0 >>> (64 * cur)) (Nat.mul 64 (Nat.sub t0 cur)) = v0 >>> (64 * t0) := by
        change ((v0 >>> (64 * cur)) >>> (64 * (t0 - cur))) = v0 >>> (64 * t0)
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have hexp : 64 * cur + 64 * (t0 - cur) = 64 * t0 := by omega
        rw [hexp, ← Nat.shiftRight_eq_div_pow]
      rw [hsh] at h
      obtain ⟨hgrpHi, hmem⟩ := splitChunk8_2D_props (Nat.add t0 7) (t0 :: ts) [] (fun _ hm => by cases hm)
      cases hsp : splitChunk8_2D (Nat.add t0 7) (t0 :: ts) [] with
      | mk grp rest =>
        rw [hsp] at h hgrpHi hmem
        dsimp only at h hgrpHi hmem
        have hwin : Nat.land (v0 >>> (64 * t0)) mask512_2D = (Nat.land (v0 >>> (64 * t0)) mask512_2D) >>> (64 * (t0 - t0)) := by
          simp
        cases hch : simdLaneChunk8_2D base bytes maxSlot (Nat.land (v0 >>> (64 * t0)) mask512_2D) t0 mt grp with
        | none => rw [hch] at h; cases h
        | some mt1 =>
          rw [hch] at h
          rw [hwin] at hch
          have sch := simdLaneChunk8_2D_sound hmax v0 t0 grp t0 mt mt1 hok (le_refl _) hgrpHi hch
          have ih := simdLaneMaskFast2D_sound hmax v0 fuel rest t0 mt1 mtOut sch.1 h
          refine ⟨ih.1, fun s hs => ih.2.1 s (sch.2.1 s hs), fun t ht => ?_⟩
          rcases hmem t (Or.inl ht) with hg | hr
          · obtain ⟨hb, ht1, hm, hbit⟩ := sch.2.2 t hg
            exact ⟨hb, ht1, hm, ih.2.1 _ hbit⟩
          · exact ih.2.2 t hr
    · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h; cases h

private def simdPartsMaskFast2DGo (base bytes maxSlot : Nat) (tids : List Nat) (mt : MaskTree2D) : List Nat → Option MaskTree2D
  | [] => some mt
  | v :: vs =>
    match simdLaneMaskFast2D base bytes maxSlot v 0 mt 1024 tids with
    | none => none
    | some mt' => simdPartsMaskFast2DGo base bytes maxSlot tids mt' vs

def simdPartsMaskFast2D (base bytes maxSlot : Nat) (tids : List Nat) (vs : List Nat) : Option Nat :=
  match simdPartsMaskFast2DGo base bytes maxSlot tids (MaskTree2D.empty 5) vs with
  | none => none
  | some mt => some (MaskTree2D.toNat 5 mt)

private theorem simdPartsMaskFast2DGo_sound {base bytes maxSlot : Nat} (hmax : maxSlot < 16384) {tids : List Nat} :
    ∀ (vs : List Nat) (mt mtOut : MaskTree2D),
      MaskTree2D.shapeOk 5 mt →
      simdPartsMaskFast2DGo base bytes maxSlot tids mt vs = some mtOut →
      MaskTree2D.shapeOk 5 mtOut ∧
      (∀ s, MaskTree2D.getBit 5 mt s = true → MaskTree2D.getBit 5 mtOut s = true) ∧
      (∀ (p : Nat) v, vs[p]? = some v → ∀ t ∈ tids,
        let z := simdLane v t
        base ≤ z ∧ z + bytes ≤ 4294967296 ∧ (z - base) % bytes = 0 ∧
        MaskTree2D.getBit 5 mtOut ((z - base) / bytes) = true)
  | [], mt, mtOut, hok, h => by
    unfold simdPartsMaskFast2DGo at h; injection h with h'; subst h'
    exact ⟨hok, fun _ hs => hs, fun _ _ hv => by cases hv⟩
  | v0 :: vs, mt, mtOut, hok, h => by
    unfold simdPartsMaskFast2DGo at h
    cases h0 : simdLaneMaskFast2D base bytes maxSlot v0 0 mt 1024 tids with
    | none => rw [h0] at h; cases h
    | some mt1 =>
      rw [h0] at h
      have h0' : simdLaneMaskFast2D base bytes maxSlot (v0 >>> (64 * 0)) 0 mt 1024 tids = some mt1 := by simpa using h0
      have s0 := simdLaneMaskFast2D_sound hmax v0 1024 tids 0 mt mt1 hok h0'
      have ih := simdPartsMaskFast2DGo_sound hmax vs mt1 mtOut s0.1 h
      refine ⟨ih.1, fun s hs => ih.2.1 s (s0.2.1 s hs), fun p v hv t ht => ?_⟩
      cases p with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
        obtain ⟨hb, ht1, hm, hbit⟩ := s0.2.2 t ht
        exact ⟨hb, ht1, hm, ih.2.1 _ hbit⟩
      | succ p' =>
        simp only [List.getElem?_cons_succ] at hv
        exact ih.2.2 p' v hv t ht

private theorem simdPartsMaskFast2D_sound {base bytes maxSlot : Nat} (hmax : maxSlot < 16384) {tids : List Nat}
    {vs : List Nat} {accOut : Nat}
    (h : simdPartsMaskFast2D base bytes maxSlot tids vs = some accOut) :
    ∀ (p : Nat) v, vs[p]? = some v → ∀ t ∈ tids,
      let z := simdLane v t
      base ≤ z ∧ z + bytes ≤ 4294967296 ∧ (z - base) % bytes = 0 ∧
      accOut.testBit ((z - base) / bytes) = true := by
  unfold simdPartsMaskFast2D at h
  cases hgo : simdPartsMaskFast2DGo base bytes maxSlot tids (MaskTree2D.empty 5) vs with
  | none => rw [hgo] at h; cases h
  | some mt =>
    rw [hgo] at h; injection h with h'; subst h'
    have s := simdPartsMaskFast2DGo_sound hmax vs (MaskTree2D.empty 5) mt (MaskTree2D.shapeOk_empty 5) hgo
    intro p v hv t ht
    obtain ⟨hb, ht1, hm, hbit⟩ := s.2.2 p v hv t ht
    exact ⟨hb, ht1, hm, MaskTree2D.testBit_toNat 5 mt _ s.1 hbit⟩

def checkProfilesDisjointFast2D (base : Nat) (prof₁ prof₂ : AddrProfile) (bytes₁ bytes₂ : Nat) : Bool :=
  if Nat.beq bytes₁ 0 || !Nat.beq bytes₁ bytes₂ then false
  else
    match prof₁, prof₂ with
    | .simdParts vs₁ tids₁ _, .simdParts vs₂ tids₂ _ =>
      match simdPartsMaskFast2D base bytes₁ 8192 tids₁ vs₁, simdPartsMaskFast2D base bytes₂ 8192 tids₂ vs₂ with
      | some m₁, some m₂ => Nat.beq (Nat.land m₁ m₂) 0
      | _, _ => false
    | _, _ => false

private theorem disjointMod_of_aligned_slots2D {base bytes z₁ z₂ : Nat}
    (hb : 0 < bytes)
    (hlo₁ : base ≤ z₁) (htop₁ : z₁ + bytes ≤ 4294967296) (hmod₁ : (z₁ - base) % bytes = 0)
    (hlo₂ : base ≤ z₂) (htop₂ : z₂ + bytes ≤ 4294967296) (hmod₂ : (z₂ - base) % bytes = 0)
    (hne : (z₁ - base) / bytes ≠ (z₂ - base) / bytes) :
    DisjointMod 4294967296 (z₁ : ℤ) bytes (z₂ : ℤ) bytes := by
  have heq₁ : z₁ = base + ((z₁ - base) / bytes) * bytes := by
    have hdm := Nat.div_add_mod (z₁ - base) bytes; rw [hmod₁, Nat.add_zero, Nat.mul_comm] at hdm; omega
  have heq₂ : z₂ = base + ((z₂ - base) / bytes) * bytes := by
    have hdm := Nat.div_add_mod (z₂ - base) bytes; rw [hmod₂, Nat.add_zero, Nat.mul_comm] at hdm; omega
  have hsep : (z₁ : ℤ) + (bytes : ℤ) ≤ (z₂ : ℤ) ∨ (z₂ : ℤ) + (bytes : ℤ) ≤ (z₁ : ℤ) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left
      have h1 : ((z₁ - base) / bytes + 1) * bytes ≤ ((z₂ - base) / bytes) * bytes := Nat.mul_le_mul_right bytes hlt
      have : z₁ + bytes ≤ z₂ := by rw [heq₁, heq₂]; nlinarith
      omega
    · right
      have h1 : ((z₂ - base) / bytes + 1) * bytes ≤ ((z₁ - base) / bytes) * bytes := Nat.mul_le_mul_right bytes hgt
      have : z₂ + bytes ≤ z₁ := by rw [heq₁, heq₂]; nlinarith
      omega
  exact disjointMod_of_spanRange (lo₁ := (z₁ : ℤ)) (hi₁ := (z₁ : ℤ) + (bytes : ℤ) - 1)
    (lo₂ := (z₂ : ℤ)) (hi₂ := (z₂ : ℤ) + (bytes : ℤ) - 1)
    (by omega) (by omega) ⟨le_refl _, le_refl _⟩ (by omega)
    (by omega) (by omega) ⟨le_refl _, le_refl _⟩ (by omega)
    (by omega)

private theorem disjointMod_of_checkProfilesDisjointFast2D {base : Nat} {prof₁ prof₂ : AddrProfile}
    {bytes₁ bytes₂ t₁ p₁ t₂ p₂ : Nat} {a₁ a₂ : ℤ}
    (hchk : checkProfilesDisjointFast2D base prof₁ prof₂ bytes₁ bytes₂ = true)
    (hc₁ : prof₁.Contains t₁ p₁ a₁) (hc₂ : prof₂.Contains t₂ p₂ a₂) :
    DisjointMod 4294967296 a₁ bytes₁ a₂ bytes₂ := by
  unfold checkProfilesDisjointFast2D at hchk
  by_cases hbad : (Nat.beq bytes₁ 0 || !Nat.beq bytes₁ bytes₂) = true
  · rw [if_pos hbad] at hchk; cases hchk
  · rw [if_neg hbad] at hchk
    have hb0 : bytes₁ ≠ 0 := by
      intro h0; apply hbad; rw [h0]; rfl
    have hbeq : bytes₁ = bytes₂ := by
      cases h : Nat.beq bytes₁ bytes₂ with
      | true => exact Nat.eq_of_beq_eq_true h
      | false => exfalso; apply hbad; rw [h]; simp
    subst hbeq
    cases prof₁ with
    | constAddr _ | byTid _ | byTidPart _ => cases hchk
    | simdParts vs₁ tids₁ isS₁ =>
      cases prof₂ with
      | constAddr _ | byTid _ | byTidPart _ => cases hchk
      | simdParts vs₂ tids₂ isS₂ =>
        dsimp only at hchk
        cases hm₁ : simdPartsMaskFast2D base bytes₁ 8192 tids₁ vs₁ with
        | none => rw [hm₁] at hchk; cases hchk
        | some m₁ =>
          cases hm₂ : simdPartsMaskFast2D base bytes₁ 8192 tids₂ vs₂ with
          | none => rw [hm₁, hm₂] at hchk; cases hchk
          | some m₂ =>
            rw [hm₁, hm₂] at hchk
            have hland0 : Nat.land m₁ m₂ = 0 := Nat.eq_of_beq_eq_true hchk
            obtain ⟨v₁, hv₁, ht₁, rfl⟩ := hc₁
            obtain ⟨v₂, hv₂, ht₂, rfl⟩ := hc₂
            have hv₁' : ∃ q₁ : Nat, vs₁[q₁]? = some v₁ := by
              cases isS₁ <;> simp at hv₁
              · exact ⟨p₁, hv₁⟩
              · exact ⟨0, hv₁⟩
            have hv₂' : ∃ q₂ : Nat, vs₂[q₂]? = some v₂ := by
              cases isS₂ <;> simp at hv₂
              · exact ⟨p₂, hv₂⟩
              · exact ⟨0, hv₂⟩
            obtain ⟨q₁, hq₁⟩ := hv₁'
            obtain ⟨q₂, hq₂⟩ := hv₂'
            obtain ⟨hlo₁, htop₁, hmod₁, hbit₁⟩ := simdPartsMaskFast2D_sound (by omega) hm₁ q₁ v₁ hq₁ t₁ ht₁
            obtain ⟨hlo₂, htop₂, hmod₂, hbit₂⟩ := simdPartsMaskFast2D_sound (by omega) hm₂ q₂ v₂ hq₂ t₂ ht₂
            have hne : (simdLane v₁ t₁ - base) / bytes₁ ≠ (simdLane v₂ t₂ - base) / bytes₁ := by
              intro heq
              have hb : (Nat.land m₁ m₂).testBit ((simdLane v₁ t₁ - base) / bytes₁) = true := by
                change (m₁ &&& m₂).testBit _ = true
                rw [Nat.testBit_and, hbit₁, heq, hbit₂]; rfl
              rw [hland0] at hb; simp at hb
            exact disjointMod_of_aligned_slots2D (Nat.pos_of_ne_zero hb0)
              hlo₁ htop₁ hmod₁ hlo₂ htop₂ hmod₂ hne

def precomputeSlotMask2D (bytes : Nat) (bbLo : ℤ) (prof : AddrProfile) : Option (Nat × Nat) :=
  if Nat.beq bytes 0 then none
  else
    match prof with
    | .simdParts vs tids _ =>
      let span := Nat.mul 8192 bytes
      let b := if decide (0 ≤ bbLo) then Nat.mul (Nat.div bbLo.toNat span) span else 0
      forceNatK b fun b' =>
      forceNatK bytes fun bytes' =>
        match simdPartsMaskFast2D b' bytes' 8192 tids vs with
        | some m => some (b', m)
        | none => none
    | _ => none

private theorem precomputeSlotMask2D_sound {bytes b m : Nat} {bbLo : ℤ} {prof : AddrProfile}
    (h : precomputeSlotMask2D bytes bbLo prof = some (b, m)) :
    Nat.beq bytes 0 = false ∧
    ∃ vs tids isSingle, prof = .simdParts vs tids isSingle ∧
      simdPartsMaskFast2D b bytes 8192 tids vs = some m := by
  unfold precomputeSlotMask2D at h
  cases hb0 : Nat.beq bytes 0 with
  | true => rw [hb0] at h; simp at h
  | false =>
    rw [hb0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases prof with
    | constAddr _ | byTid _ | byTidPart _ => cases h
    | simdParts vs tids isSingle =>
      dsimp only at h
      simp only [forceNatK_eq] at h
      cases hm : simdPartsMaskFast2D (if decide (0 ≤ bbLo) then Nat.mul (Nat.div bbLo.toNat (Nat.mul 8192 bytes)) (Nat.mul 8192 bytes) else 0) bytes 8192 tids vs with
      | none => rw [hm] at h; cases h
      | some m0 =>
        rw [hm] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, vs, tids, isSingle, rfl, hm⟩

private theorem checkProfilesDisjointFast2D_of_precompute {bytes₁ bytes₂ b₁ m₁ b₂ m₂ : Nat}
    {bbLo₁ bbLo₂ : ℤ} {prof₁ prof₂ : AddrProfile}
    (h1 : precomputeSlotMask2D bytes₁ bbLo₁ prof₁ = some (b₁, m₁))
    (h2 : precomputeSlotMask2D bytes₂ bbLo₂ prof₂ = some (b₂, m₂))
    (hbe : Nat.beq bytes₁ bytes₂ = true) (hbb : Nat.beq b₁ b₂ = true)
    (hland : Nat.beq (Nat.land m₁ m₂) 0 = true) :
    checkProfilesDisjointFast2D b₁ prof₁ prof₂ bytes₁ bytes₂ = true := by
  obtain ⟨hb0, vs₁, tids₁, isS₁, rfl, hm₁⟩ := precomputeSlotMask2D_sound h1
  obtain ⟨_, vs₂, tids₂, isS₂, rfl, hm₂⟩ := precomputeSlotMask2D_sound h2
  have hbEq : bytes₁ = bytes₂ := Nat.eq_of_beq_eq_true hbe
  have hbaseEq : b₁ = b₂ := Nat.eq_of_beq_eq_true hbb
  subst hbEq; subst hbaseEq
  unfold checkProfilesDisjointFast2D
  rw [hb0, hbe]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [hm₁, hm₂]; exact hland

def optSlotMask2D (need : Bool) (bytes : Nat) (bbLo : ℤ) (prof : AddrProfile) : Option (Nat × Nat) :=
  if need then precomputeSlotMask2D bytes bbLo prof else none

private theorem optSlotMask2D_sound {need : Bool} {bytes b m : Nat} {bbLo : ℤ} {prof : AddrProfile}
    (h : optSlotMask2D need bytes bbLo prof = some (b, m)) :
    precomputeSlotMask2D bytes bbLo prof = some (b, m) := by
  unfold optSlotMask2D at h
  cases need <;> simp at h ⊢; exact h

private def addR1Items2D (adTr : ChunkTable2D ModAddrEntry) (i r0 : Nat)
    (a : SharedAccessSummary) (info : AccessInfo2D) (ge : GuardEntry) (bucket : List Nat) :
    Nat → Nat → List PhaseItem2D → Option (List PhaseItem2D)
  | _, 0, acc => some acc
  | r1, rem + 1, acc =>
    match innerSuperMax2D info r1 with
    | none => addR1Items2D adTr i r0 a info ge bucket (Nat.add r1 1) rem acc
    | some xMax =>
      let s := r0 * info.innerMod + r1
      match info.addrIdxs[s]?, info.bboxes[s]? with
      | some ai, some bb =>
        match ChunkTable2D.get adTr ai with
        | none => none
        | some ae =>
          match optSlotMask2D info.needMask a.bytes bb.1 ae.prof with
          | none =>
            let it : PhaseItem2D :=
              { idx := i, r0, r1, slot := s, xMax, a, info, ge, prof := ae.prof,
                bbLo := bb.1, bbHi := bb.2, bucket, mask? := none }
            addR1Items2D adTr i r0 a info ge bucket (Nat.add r1 1) rem (it :: acc)
          | some (mb, mm) =>
            forceNat2DK mb fun mb' =>
            forceNat2DK mm fun mm' =>
            let it : PhaseItem2D :=
              { idx := i, r0, r1, slot := s, xMax, a, info, ge, prof := ae.prof,
                bbLo := bb.1, bbHi := bb.2, bucket, mask? := some (mb', mm') }
            addR1Items2D adTr i r0 a info ge bucket (Nat.add r1 1) rem (it :: acc)
      | _, _ => none

private theorem addR1Items2D_mem {adTr : ChunkTable2D ModAddrEntry} {i r0 : Nat}
    {a : SharedAccessSummary} {info : AccessInfo2D} {ge : GuardEntry} {bucket : List Nat} :
    ∀ {r1 rem : Nat} {acc res : List PhaseItem2D} {x : PhaseItem2D},
      addR1Items2D adTr i r0 a info ge bucket r1 rem acc = some res →
      x ∈ acc → x ∈ res
  | _, 0, _, _, _, h, hx => by unfold addR1Items2D at h; injection h with h'; subst h'; exact hx
  | r1, rem + 1, acc, res, x, h, hx => by
    unfold addR1Items2D at h
    cases hxm : innerSuperMax2D info r1 with
    | none => rw [hxm] at h; exact addR1Items2D_mem h hx
    | some xMax =>
      rw [hxm] at h; dsimp only at h
      cases hai : info.addrIdxs[r0 * info.innerMod + r1]? with
      | none => rw [hai] at h; cases h
      | some ai =>
        cases hbb : info.bboxes[r0 * info.innerMod + r1]? with
        | none => rw [hai, hbb] at h; cases h
        | some bb =>
          rw [hai, hbb] at h; dsimp only at h
          cases hae : ChunkTable2D.get adTr ai with
          | none => rw [hae] at h; cases h
          | some ae =>
            rw [hae] at h; dsimp only at h
            cases hmk : optSlotMask2D info.needMask a.bytes bb.1 ae.prof with
            | none =>
              rw [hmk] at h; dsimp only at h
              exact addR1Items2D_mem h (List.mem_cons_of_mem _ hx)
            | some bm =>
              rcases bm with ⟨mb, mm⟩
              rw [hmk] at h; dsimp only at h
              rw [forceNat2DK_eq, forceNat2DK_eq] at h
              exact addR1Items2D_mem h (List.mem_cons_of_mem _ hx)

private theorem addR1Items2D_get {adTr : ChunkTable2D ModAddrEntry} {i r0 : Nat}
    {a : SharedAccessSummary} {info : AccessInfo2D} {ge : GuardEntry} {bucket : List Nat} :
    ∀ {r1₀ rem : Nat} {acc res : List PhaseItem2D}
      {r1 xMax ai : Nat} {bb : ℤ × ℤ} {ae : ModAddrEntry},
      addR1Items2D adTr i r0 a info ge bucket r1₀ rem acc = some res →
      r1₀ ≤ r1 → r1 < r1₀ + rem →
      innerSuperMax2D info r1 = some xMax →
      info.addrIdxs[r0 * info.innerMod + r1]? = some ai →
      info.bboxes[r0 * info.innerMod + r1]? = some bb →
      ChunkTable2D.get adTr ai = some ae →
      PhaseItem2D.mk i r0 r1 (r0 * info.innerMod + r1) xMax a info ge ae.prof bb.1 bb.2 bucket
        (optSlotMask2D info.needMask a.bytes bb.1 ae.prof) ∈ res
  | _, 0, _, _, _, _, _, _, _, _, hle, hlt, _, _, _, _ => by omega
  | r1₀, rem + 1, acc, res, r1, xMax, ai, bb, ae, h, hle, hlt, hxm, hai, hbb, hae => by
    unfold addR1Items2D at h
    by_cases heq : r1 = r1₀
    · subst heq
      rw [hxm] at h; dsimp only at h
      rw [hai, hbb] at h; dsimp only at h
      rw [hae] at h; dsimp only at h
      cases hmk : optSlotMask2D info.needMask a.bytes bb.1 ae.prof with
      | none =>
        rw [hmk] at h; dsimp only at h
        exact addR1Items2D_mem h List.mem_cons_self
      | some bm =>
        rcases bm with ⟨mb, mm⟩
        rw [hmk] at h; dsimp only at h
        rw [forceNat2DK_eq, forceNat2DK_eq] at h
        exact addR1Items2D_mem h List.mem_cons_self
    · have hgt : r1₀ + 1 ≤ r1 := by omega
      have hlt' : r1 < (r1₀ + 1) + rem := by omega
      cases hxm0 : innerSuperMax2D info r1₀ with
      | none => rw [hxm0] at h; exact addR1Items2D_get h hgt hlt' hxm hai hbb hae
      | some xm0 =>
        rw [hxm0] at h; dsimp only at h
        cases hai0 : info.addrIdxs[r0 * info.innerMod + r1₀]? with
        | none => rw [hai0] at h; cases h
        | some ai0 =>
          cases hbb0 : info.bboxes[r0 * info.innerMod + r1₀]? with
          | none => rw [hai0, hbb0] at h; cases h
          | some bb0 =>
            rw [hai0, hbb0] at h; dsimp only at h
            cases hae0 : ChunkTable2D.get adTr ai0 with
            | none => rw [hae0] at h; cases h
            | some ae0 =>
              rw [hae0] at h; dsimp only at h
              cases hmk0 : optSlotMask2D info.needMask a.bytes bb0.1 ae0.prof with
              | none =>
                rw [hmk0] at h; dsimp only at h
                exact addR1Items2D_get h hgt hlt' hxm hai hbb hae
              | some bm0 =>
                rcases bm0 with ⟨mb0, mm0⟩
                rw [hmk0] at h; dsimp only at h
                rw [forceNat2DK_eq, forceNat2DK_eq] at h
                exact addR1Items2D_get h hgt hlt' hxm hai hbb hae

private def addR0Items2D (qMax : ℤ) (adTr : ChunkTable2D ModAddrEntry) (i : Nat)
    (a : SharedAccessSummary) (info : AccessInfo2D) (ge : GuardEntry) (bucket : List Nat) :
    Nat → Nat → List PhaseItem2D → Option (List PhaseItem2D)
  | _, 0, acc => some acc
  | r0, rem + 1, acc =>
    if isOuterPhaseDead2D qMax info r0 then
      addR0Items2D qMax adTr i a info ge bucket (Nat.add r0 1) rem acc
    else
      match addR1Items2D adTr i r0 a info ge bucket 0 info.innerMod acc with
      | none => none
      | some acc' => addR0Items2D qMax adTr i a info ge bucket (Nat.add r0 1) rem acc'

private theorem addR0Items2D_mem {qMax : ℤ} {adTr : ChunkTable2D ModAddrEntry} {i : Nat}
    {a : SharedAccessSummary} {info : AccessInfo2D} {ge : GuardEntry} {bucket : List Nat} :
    ∀ {r0 rem : Nat} {acc res : List PhaseItem2D} {x : PhaseItem2D},
      addR0Items2D qMax adTr i a info ge bucket r0 rem acc = some res →
      x ∈ acc → x ∈ res
  | _, 0, _, _, _, h, hx => by unfold addR0Items2D at h; injection h with h'; subst h'; exact hx
  | r0, rem + 1, acc, res, x, h, hx => by
    unfold addR0Items2D at h
    split_ifs at h
    · exact addR0Items2D_mem h hx
    · cases hr1 : addR1Items2D adTr i r0 a info ge bucket 0 info.innerMod acc with
      | none => rw [hr1] at h; cases h
      | some acc' =>
        rw [hr1] at h
        exact addR0Items2D_mem h (addR1Items2D_mem hr1 hx)

private theorem addR0Items2D_get {qMax : ℤ} {adTr : ChunkTable2D ModAddrEntry} {i : Nat}
    {a : SharedAccessSummary} {info : AccessInfo2D} {ge : GuardEntry} {bucket : List Nat} :
    ∀ {r0₀ rem : Nat} {acc res : List PhaseItem2D}
      {r0 r1 xMax ai : Nat} {bb : ℤ × ℤ} {ae : ModAddrEntry},
      addR0Items2D qMax adTr i a info ge bucket r0₀ rem acc = some res →
      r0₀ ≤ r0 → r0 < r0₀ + rem → r1 < info.innerMod →
      isOuterPhaseDead2D qMax info r0 = false →
      innerSuperMax2D info r1 = some xMax →
      info.addrIdxs[r0 * info.innerMod + r1]? = some ai →
      info.bboxes[r0 * info.innerMod + r1]? = some bb →
      ChunkTable2D.get adTr ai = some ae →
      PhaseItem2D.mk i r0 r1 (r0 * info.innerMod + r1) xMax a info ge ae.prof bb.1 bb.2 bucket
        (optSlotMask2D info.needMask a.bytes bb.1 ae.prof) ∈ res
  | _, 0, _, _, _, _, _, _, _, _, _, hle, hlt, _, _, _, _, _, _ => by omega
  | r0₀, rem + 1, acc, res, r0, r1, xMax, ai, bb, ae, h, hle, hlt, hr1Lt, hnd, hxm, hai, hbb, hae => by
    unfold addR0Items2D at h
    by_cases heq : r0 = r0₀
    · subst heq
      rw [hnd] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr1 : addR1Items2D adTr i r0 a info ge bucket 0 info.innerMod acc with
      | none => rw [hr1] at h; cases h
      | some acc' =>
        rw [hr1] at h
        exact addR0Items2D_mem h (addR1Items2D_get hr1 (Nat.zero_le r1) (by omega) hxm hai hbb hae)
    · have hgt : r0₀ + 1 ≤ r0 := by omega
      have hlt' : r0 < (r0₀ + 1) + rem := by omega
      split_ifs at h
      · exact addR0Items2D_get h hgt hlt' hr1Lt hnd hxm hai hbb hae
      · cases hr1 : addR1Items2D adTr i r0₀ a info ge bucket 0 info.innerMod acc with
        | none => rw [hr1] at h; cases h
        | some acc' =>
          rw [hr1] at h
          exact addR0Items2D_get h hgt hlt' hr1Lt hnd hxm hai hbb hae

private def collectPhaseItems2DAux (qMax : ℤ)
    (gdTr : ChunkTable2D GuardEntry) (adTr : ChunkTable2D ModAddrEntry) :
    Nat → List SharedAccessSummary → List AccessInfo2D → List (List Nat) → List PhaseItem2D → Option (List PhaseItem2D)
  | _, [], [], _, acc => some acc
  | i, a :: as, info :: infos, buckets, acc =>
    let (bucket, bRest) := match buckets with | b :: bs => (b, bs) | [] => ([], [])
    match ChunkTable2D.get gdTr info.guardIdx with
    | none => none
    | some ge =>
      if ge.activeTids.isEmpty then
        collectPhaseItems2DAux qMax gdTr adTr (Nat.add i 1) as infos bRest acc
      else
        match addR0Items2D qMax adTr i a info ge bucket 0 info.outerMod acc with
        | none => none
        | some acc' => collectPhaseItems2DAux qMax gdTr adTr (Nat.add i 1) as infos bRest acc'
  | _, _, _, _, _ => none

private theorem collectPhaseItems2DAux_mem {qMax : ℤ}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry} :
    ∀ {i0 : Nat} {as : List SharedAccessSummary} {infos : List AccessInfo2D}
      {bs : List (List Nat)} {acc res : List PhaseItem2D} {x : PhaseItem2D},
      collectPhaseItems2DAux qMax gdTr adTr i0 as infos bs acc = some res →
      x ∈ acc → x ∈ res
  | _, [], [], _, _, _, _, h, hx => by
    unfold collectPhaseItems2DAux at h; injection h with h'; subst h'; exact hx
  | _, [], _ :: _, _, _, _, _, h, _ | _, _ :: _, [], _, _, _, _, h, _ => by cases h
  | i0, a :: as, info :: infos, bs, acc, res, x, h, hx => by
    unfold collectPhaseItems2DAux at h
    cases bs with
    | nil =>
      dsimp only at h
      cases hge : ChunkTable2D.get gdTr info.guardIdx with
      | none => rw [hge] at h; cases h
      | some ge =>
        rw [hge] at h; dsimp only at h
        split_ifs at h
        · exact collectPhaseItems2DAux_mem h hx
        · cases hr0 : addR0Items2D qMax adTr i0 a info ge [] 0 info.outerMod acc with
          | none => rw [hr0] at h; cases h
          | some acc' =>
            rw [hr0] at h
            exact collectPhaseItems2DAux_mem h (addR0Items2D_mem hr0 hx)
    | cons b bs' =>
      dsimp only at h
      cases hge : ChunkTable2D.get gdTr info.guardIdx with
      | none => rw [hge] at h; cases h
      | some ge =>
        rw [hge] at h; dsimp only at h
        split_ifs at h
        · exact collectPhaseItems2DAux_mem h hx
        · cases hr0 : addR0Items2D qMax adTr i0 a info ge b 0 info.outerMod acc with
          | none => rw [hr0] at h; cases h
          | some acc' =>
            rw [hr0] at h
            exact collectPhaseItems2DAux_mem h (addR0Items2D_mem hr0 hx)

private theorem collectPhaseItems2DAux_get {qMax : ℤ}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry} :
    ∀ {i0 : Nat} {as : List SharedAccessSummary} {infos : List AccessInfo2D}
      {bs : List (List Nat)} {acc res : List PhaseItem2D}
      {i r0 r1 xMax ai : Nat} {a : SharedAccessSummary} {info : AccessInfo2D}
      {ge : GuardEntry} {bb : ℤ × ℤ} {ae : ModAddrEntry},
      collectPhaseItems2DAux qMax gdTr adTr i0 as infos bs acc = some res →
      i0 ≤ i → as[i - i0]? = some a → infos[i - i0]? = some info →
      ChunkTable2D.get gdTr info.guardIdx = some ge → ge.activeTids.isEmpty = false →
      r0 < info.outerMod → r1 < info.innerMod →
      isOuterPhaseDead2D qMax info r0 = false →
      innerSuperMax2D info r1 = some xMax →
      info.addrIdxs[r0 * info.innerMod + r1]? = some ai →
      info.bboxes[r0 * info.innerMod + r1]? = some bb →
      ChunkTable2D.get adTr ai = some ae →
      ∃ bucket, PhaseItem2D.mk i r0 r1 (r0 * info.innerMod + r1) xMax a info ge ae.prof bb.1 bb.2 bucket
        (optSlotMask2D info.needMask a.bytes bb.1 ae.prof) ∈ res
  | _, [], [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _, _, _, _, _, _, _, _, _, _ => by cases ha
  | _, [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => by cases h
  | i0, a0 :: as, info0 :: infos, bs, acc, res, i, r0, r1, xMax, ai, a, info, ge, bb, ae,
      h, hle, ha, hi, hge, hne, hr0Lt, hr1Lt, hnd, hxm, hai, hbb, hae => by
    unfold collectPhaseItems2DAux at h
    by_cases heq : i = i0
    · subst heq
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ha hi
      subst ha hi
      cases bs with
      | nil =>
        dsimp only at h
        rw [hge] at h; dsimp only at h
        rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hr0 : addR0Items2D qMax adTr i a0 info0 ge [] 0 info0.outerMod acc with
        | none => rw [hr0] at h; cases h
        | some acc' =>
          rw [hr0] at h
          exact ⟨[], collectPhaseItems2DAux_mem h (addR0Items2D_get hr0 (Nat.zero_le r0) (by omega) hr1Lt hnd hxm hai hbb hae)⟩
      | cons b bs' =>
        dsimp only at h
        rw [hge] at h; dsimp only at h
        rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hr0 : addR0Items2D qMax adTr i a0 info0 ge b 0 info0.outerMod acc with
        | none => rw [hr0] at h; cases h
        | some acc' =>
          rw [hr0] at h
          exact ⟨b, collectPhaseItems2DAux_mem h (addR0Items2D_get hr0 (Nat.zero_le r0) (by omega) hr1Lt hnd hxm hai hbb hae)⟩
    · have hgt : i0 < i := by omega
      have hsub : i - i0 = (i - (i0 + 1)) + 1 := by omega
      rw [hsub] at ha hi
      cases bs with
      | nil =>
        dsimp only at h
        cases hge0 : ChunkTable2D.get gdTr info0.guardIdx with
        | none => rw [hge0] at h; cases h
        | some ge0 =>
          rw [hge0] at h; dsimp only at h
          split_ifs at h
          · exact collectPhaseItems2DAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi)
              hge hne hr0Lt hr1Lt hnd hxm hai hbb hae
          · cases hr0 : addR0Items2D qMax adTr i0 a0 info0 ge0 [] 0 info0.outerMod acc with
            | none => rw [hr0] at h; cases h
            | some acc' =>
              rw [hr0] at h
              exact collectPhaseItems2DAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi)
                hge hne hr0Lt hr1Lt hnd hxm hai hbb hae
      | cons b bs' =>
        dsimp only at h
        cases hge0 : ChunkTable2D.get gdTr info0.guardIdx with
        | none => rw [hge0] at h; cases h
        | some ge0 =>
          rw [hge0] at h; dsimp only at h
          split_ifs at h
          · exact collectPhaseItems2DAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi)
              hge hne hr0Lt hr1Lt hnd hxm hai hbb hae
          · cases hr0 : addR0Items2D qMax adTr i0 a0 info0 ge0 b 0 info0.outerMod acc with
            | none => rw [hr0] at h; cases h
            | some acc' =>
              rw [hr0] at h
              exact collectPhaseItems2DAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi)
                hge hne hr0Lt hr1Lt hnd hxm hai hbb hae

private def mergePhases2DAux : Nat → List PhaseItem2D → List PhaseItem2D → List PhaseItem2D
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if decide (x.bbLo ≤ y.bbLo) then x :: mergePhases2DAux fuel xs (y :: ys)
    else y :: mergePhases2DAux fuel (x :: xs) ys

private theorem mem_mergePhases2DAux {x : PhaseItem2D} : ∀ (fuel : Nat) (xs ys : List PhaseItem2D),
    x ∈ xs ∨ x ∈ ys → x ∈ mergePhases2DAux fuel xs ys
  | 0, _, _, h => List.mem_append.mpr h
  | _ + 1, [], ys, h => by
    simp only [mergePhases2DAux]
    rcases h with h | h
    · cases h
    · exact h
  | _ + 1, a :: as, [], h => by
    simp only [mergePhases2DAux]
    rcases h with h | h
    · exact h
    · cases h
  | fuel + 1, a :: as, b :: bs, h => by
    unfold mergePhases2DAux
    split_ifs
    · rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergePhases2DAux fuel as (b :: bs) (Or.inl h1))
      · exact List.mem_cons_of_mem _ (mem_mergePhases2DAux fuel as (b :: bs) (Or.inr h))
    · rcases h with h | h
      · exact List.mem_cons_of_mem _ (mem_mergePhases2DAux fuel (a :: as) bs (Or.inl h))
      · rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergePhases2DAux fuel (a :: as) bs (Or.inr h1))

private def splitHalfPhases2DAux : List PhaseItem2D → List PhaseItem2D → List PhaseItem2D → List PhaseItem2D × List PhaseItem2D
  | [], l, r => (l, r)
  | [x], l, r => (x :: l, r)
  | x :: y :: rest, l, r => splitHalfPhases2DAux rest (x :: l) (y :: r)

private theorem mem_splitHalfPhases2DAux {x : PhaseItem2D} :
    ∀ (xs l r : List PhaseItem2D),
      (x ∈ xs ∨ x ∈ l ∨ x ∈ r) →
      x ∈ (splitHalfPhases2DAux xs l r).1 ∨ x ∈ (splitHalfPhases2DAux xs l r).2
  | [], l, r, h => by
    unfold splitHalfPhases2DAux
    rcases h with hx | hl | hr
    · cases hx
    · exact Or.inl hl
    · exact Or.inr hr
  | [a], l, r, h => by
    unfold splitHalfPhases2DAux
    rcases h with hx | hl | hr
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl List.mem_cons_self
      · cases hx'
    · exact Or.inl (List.mem_cons_of_mem _ hl)
    · exact Or.inr hr
  | a :: b :: rest, l, r, h => by
    unfold splitHalfPhases2DAux
    apply mem_splitHalfPhases2DAux rest (a :: l) (b :: r)
    rcases h with hx | hl | hr
    · rcases List.mem_cons.mp hx with rfl | h1
      · exact Or.inr (Or.inl List.mem_cons_self)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inl h2
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hl))
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hr))

private def sortPhases2DAux : Nat → List PhaseItem2D → List PhaseItem2D
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | fuel + 1, xs =>
    match splitHalfPhases2DAux xs [] [] with
    | (l, r) => mergePhases2DAux 32768 (sortPhases2DAux fuel l) (sortPhases2DAux fuel r)

private theorem mem_sortPhases2DAux {x : PhaseItem2D} : ∀ (fuel : Nat) (xs : List PhaseItem2D),
    x ∈ xs → x ∈ sortPhases2DAux fuel xs
  | 0, _, h => h
  | _ + 1, [], h => by cases h
  | _ + 1, [_], h => h
  | fuel + 1, a :: b :: rest, h => by
    unfold sortPhases2DAux
    have hsp := mem_splitHalfPhases2DAux (a :: b :: rest) [] [] (Or.inl h)
    cases hpair : splitHalfPhases2DAux (a :: b :: rest) [] [] with
    | mk l r =>
      rw [hpair] at hsp
      dsimp only
      apply mem_mergePhases2DAux
      rcases hsp with hL | hR
      · exact Or.inl (mem_sortPhases2DAux fuel l hL)
      · exact Or.inr (mem_sortPhases2DAux fuel r hR)

private def revPhases2DK {β : Type} : List PhaseItem2D → List PhaseItem2D → (List PhaseItem2D → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => revPhases2DK xs (x :: acc) k

private theorem revPhases2DK_eq {β : Type} : ∀ (xs acc : List PhaseItem2D) (k : List PhaseItem2D → β),
    revPhases2DK xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revPhases2DK]
  | x :: xs, acc, k => by
    unfold revPhases2DK; rw [revPhases2DK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def forcePhases2DK {β : Type} : List PhaseItem2D → List PhaseItem2D → (List PhaseItem2D → β) → β
  | [], acc, k => revPhases2DK acc [] k
  | x :: xs, acc, k => forcePhases2DK xs (x :: acc) k

private theorem forcePhases2DK_eq {β : Type} : ∀ (xs acc : List PhaseItem2D) (k : List PhaseItem2D → β),
    forcePhases2DK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forcePhases2DK, revPhases2DK_eq]
  | x :: xs, acc, k => by
    unfold forcePhases2DK; rw [forcePhases2DK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def checkPrecomputedMaskDisj2D (e₁ e₂ : PhaseItem2D) : Bool :=
  match e₁.mask?, e₂.mask? with
  | some (b₁, m₁), some (b₂, m₂) =>
    Nat.beq e₁.a.bytes e₂.a.bytes && Nat.beq b₁ b₂ && Nat.beq (Nat.land m₁ m₂) 0
  | _, _ => false

private def checkOnePhasePair2D (S : DrfSummary) (qMax : ℤ)
    (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (rlTr : ChunkTable2D PairRule2D)
    (e₁ e₂ : PhaseItem2D) : Bool :=
  if !(e₁.a.write || e₂.a.write) then true
  else if checkBboxDisjoint (e₁.bbLo, e₁.bbHi) (e₂.bbLo, e₂.bbHi) then true
  else if checkPrecomputedMaskDisj2D e₁ e₂ then true
  else
    let p := if Nat.ble e₁.idx e₂.idx then (e₁, e₂) else (e₂, e₁)
    let p₁ := p.1
    let p₂ := p.2
    let key := p₁.slot + 32 * (p₂.slot + 32 * p₂.idx)
    match p₁.bucket.find? (fun code => code % (32 * 32 * 4096) == key) with
    | none => false
    | some code =>
      match ChunkTable2D.get rlTr (code / (32 * 32 * 4096)) with
      | none => false
      | some rule =>
        checkPairRule2D S.sync qMax gMetas anchors (p₁.idx == p₂.idx) p₁.xMax p₂.xMax
          p₁.a p₁.info p₁.r0 p₁.r1 p₁.ge p₁.prof
          p₂.a p₂.info p₂.r0 p₂.r1 p₂.ge p₂.prof rule &&
        checkPairRuleProxyFences2D S qMax gMetas anchors p₁.xMax p₂.xMax
          p₁.a p₁.info p₁.r0 p₁.r1 p₂.a p₂.info p₂.r0 p₂.r1 rule

private def checkSweepInner2D (S : DrfSummary) (qMax : ℤ)
    (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (rlTr : ChunkTable2D PairRule2D)
    (e₁ : PhaseItem2D) : List PhaseItem2D → Bool
  | [] => true
  | e₂ :: rest =>
    if decide (e₁.bbHi ≤ e₂.bbLo) then true
    else
      checkOnePhasePair2D S qMax gMetas anchors rlTr e₁ e₂ &&
      checkSweepInner2D S qMax gMetas anchors rlTr e₁ rest

private def checkSweepOuter2D (S : DrfSummary) (qMax : ℤ)
    (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (rlTr : ChunkTable2D PairRule2D) :
    List PhaseItem2D → Bool
  | [] => true
  | [e₁] => checkOnePhasePair2D S qMax gMetas anchors rlTr e₁ e₁
  | e₁ :: e₂ :: rest =>
    decide (e₁.bbLo ≤ e₂.bbLo) &&
    checkOnePhasePair2D S qMax gMetas anchors rlTr e₁ e₁ &&
    checkSweepInner2D S qMax gMetas anchors rlTr e₁ (e₂ :: rest) &&
    checkSweepOuter2D S qMax gMetas anchors rlTr (e₂ :: rest)

private theorem checkSweepOuter2D_sorted {S : DrfSummary} {qMax : ℤ}
    {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {rlTr : ChunkTable2D PairRule2D} :
    ∀ {xs : List PhaseItem2D} {e₀ e : PhaseItem2D},
      checkSweepOuter2D S qMax gMetas anchors rlTr (e₀ :: xs) = true →
      e ∈ xs → e₀.bbLo ≤ e.bbLo
  | [], _, _, _, he => by cases he
  | e₁ :: rest, e₀, e, h, he => by
    unfold checkSweepOuter2D at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp h0
    obtain ⟨hleB, _⟩ := Bool.and_eq_true_iff.mp h1
    have hle01 : e₀.bbLo ≤ e₁.bbLo := decide_eq_true_eq.mp hleB
    rcases List.mem_cons.mp he with rfl | he'
    · exact hle01
    · exact le_trans hle01 (checkSweepOuter2D_sorted hrest he')

private theorem checkSweepInner2D_sound {S : DrfSummary} {qMax : ℤ}
    {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {rlTr : ChunkTable2D PairRule2D}
    {e₁ : PhaseItem2D} :
    ∀ {xs : List PhaseItem2D} {e₂ : PhaseItem2D},
      checkSweepOuter2D S qMax gMetas anchors rlTr xs = true →
      checkSweepInner2D S qMax gMetas anchors rlTr e₁ xs = true →
      e₂ ∈ xs →
      checkBboxDisjoint (e₁.bbLo, e₁.bbHi) (e₂.bbLo, e₂.bbHi) = true ∨
      checkOnePhasePair2D S qMax gMetas anchors rlTr e₁ e₂ = true
  | [], _, _, _, he => by cases he
  | e0 :: rest, e₂, hOut, hIn, he => by
    unfold checkSweepInner2D at hIn
    by_cases hstop : decide (e₁.bbHi ≤ e0.bbLo) = true
    · left
      have hhi0 : e₁.bbHi ≤ e0.bbLo := decide_eq_true_eq.mp hstop
      have hle02 : e0.bbLo ≤ e₂.bbLo := by
        rcases List.mem_cons.mp he with rfl | he'
        · exact le_refl _
        · exact checkSweepOuter2D_sorted hOut he'
      unfold checkBboxDisjoint; exact decide_eq_true_eq.mpr (Or.inl (le_trans hhi0 hle02))
    · rw [if_neg hstop] at hIn
      obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp hIn
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr h0
      · have hOutRest : checkSweepOuter2D S qMax gMetas anchors rlTr rest = true := by
          cases rest with
          | nil => rfl
          | cons e3 tl =>
            unfold checkSweepOuter2D at hOut; exact (Bool.and_eq_true_iff.mp hOut).2
        exact checkSweepInner2D_sound hOutRest hrest he'

private theorem checkSweepOuter2D_pair {S : DrfSummary} {qMax : ℤ}
    {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {rlTr : ChunkTable2D PairRule2D} :
    ∀ {xs : List PhaseItem2D} {e₁ e₂ : PhaseItem2D},
      checkSweepOuter2D S qMax gMetas anchors rlTr xs = true →
      e₁ ∈ xs → e₂ ∈ xs →
      checkBboxDisjoint (e₁.bbLo, e₁.bbHi) (e₂.bbLo, e₂.bbHi) = true ∨
      checkOnePhasePair2D S qMax gMetas anchors rlTr e₁ e₂ = true ∨
      checkOnePhasePair2D S qMax gMetas anchors rlTr e₂ e₁ = true
  | [], _, _, _, h1, _ => by cases h1
  | [e0], e₁, e₂, h, h1, h2 => by
    simp only [List.mem_singleton] at h1 h2; subst h1 h2
    exact Or.inr (Or.inl h)
  | e0 :: e3 :: rest, e₁, e₂, h, h1, h2 => by
    unfold checkSweepOuter2D at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h0a, hIn⟩ := Bool.and_eq_true_iff.mp h0
    obtain ⟨_, hSelf⟩ := Bool.and_eq_true_iff.mp h0a
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact Or.inr (Or.inl hSelf)
      · rcases checkSweepInner2D_sound hrest hIn h2' with hd | hp
        · exact Or.inl hd
        · exact Or.inr (Or.inl hp)
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rcases checkSweepInner2D_sound hrest hIn h1' with hd | hp
        · left
          unfold checkBboxDisjoint at hd ⊢
          have := decide_eq_true_eq.mp hd
          exact decide_eq_true_eq.mpr this.symm
        · exact Or.inr (Or.inr hp)
      · exact checkSweepOuter2D_pair hrest h1' h2'

/-- Check all pairs `(i, j)` (`i ≤ j`) and phase slots `(s1, s2)` for a `CaseSpec2D` via an
O(N log N) bounding-box sweep-line (sorting active slots by `bbLo` and breaking early when
`e₁.bbHi ≤ e₂.bbLo`), avoiding O(N²) scans over bbox-disjoint pairs. -/
def checkAllPairs2D (S : DrfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (gdTr : ChunkTable2D GuardEntry) (adTr : ChunkTable2D ModAddrEntry) (rlTr : ChunkTable2D PairRule2D)
    (infos : Array AccessInfo2D) (rulesByI : Array (List Nat)) : Bool :=
  match collectPhaseItems2DAux qMax gdTr adTr 0 S.sharedAccesses infos.toList rulesByI.toList [] with
  | none => false
  | some items =>
    forcePhases2DK (sortPhases2DAux 15 items) [] fun sorted =>
      checkSweepOuter2D S qMax gMetas anchors rlTr sorted

/-- Check a single outer-loop anchor given pre-extended `atomsLp` (used by `checkAnchorsCached2D`). -/
private def checkAnchorLoopAtAtoms2D (tmapVals : List (Nat × ℤ)) (fuel : Nat)
    (gm : GroupLoopMeta2D) (placeL : Nat) (body : List SyncItemSummary)
    (Dlp : AffDom) (ib : Option Aff3) (atomsLp : List (SymTerm × SymVal)) (a : Anchor2D)
    (warpMode : Option (Option Nat) := none) : Bool :=
  match a.innerIdx? with
  | none =>
    a.numAff.aX == 0 &&
    match body[a.itemIdx]? with
    | some it => checkSingleSyncOp2D Dlp tmapVals ib atomsLp fuel [placeL] it a warpMode
    | none => false
  | some inIdx =>
    gm.hasInner && a.itemIdx == gm.innerItemIdx && a.innerP ≥ 1 &&
    decide (a.innerP * a.innerXMax + a.innerPhase < gm.innerK) &&
    atomsLp.all (fun p => isXFreeSymVal p.2) &&
    match body[gm.innerItemIdx]? with
    | some (.loop 1 _ placeIn _ _ _ innerBody) =>
      match innerBody[inIdx]? with
      | some itIn =>
        let Din : AffDom := { Dlp with xMax := (a.innerXMax : ℤ), sumMax := Dlp.sumMax + (a.innerXMax : ℤ) }
        let atomsIn := (.var (.iter 1), .aff ⟨if a.innerXMax == 0 then 0 else (a.innerP : ℤ), 0, 0, (a.innerPhase : ℤ)⟩) :: atomsLp
        checkSingleSyncOp2D Din tmapVals ib atomsIn fuel [placeL, placeIn] itIn a warpMode
      | none => false
    | _ => false

private theorem checkAnchorLoopAt_eq_atoms (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gm : GroupLoopMeta2D) (placeL : Nat) (body : List SyncItemSummary)
    (Dlp : AffDom) (ib : Option Aff3) (a : Anchor2D) (warpMode : Option (Option Nat)) :
    checkAnchorLoopAt tmapVals atomsTop sharedLoop fuel gm placeL body Dlp ib a warpMode =
      match extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
      | none => false
      | some atomsLp => checkAnchorLoopAtAtoms2D tmapVals fuel gm placeL body Dlp ib atomsLp a warpMode := rfl

private abbrev LoopAtomsKey2D := Nat × ℤ × Nat × Nat

private def lookupLoopAtoms2D (k : LoopAtomsKey2D) :
    List (LoopAtomsKey2D × List (SymTerm × SymVal)) → Option (List (SymTerm × SymVal))
  | [] => none
  | (k', v) :: rest => if k == k' then some v else lookupLoopAtoms2D k rest

private theorem lookupLoopAtoms2D_mem {k : LoopAtomsKey2D} {v : List (SymTerm × SymVal)} :
    ∀ {c : List (LoopAtomsKey2D × List (SymTerm × SymVal))},
      lookupLoopAtoms2D k c = some v → (k, v) ∈ c
  | [], h => by cases h
  | (k', v') :: rest, h => by
    unfold lookupLoopAtoms2D at h
    by_cases hk : (k == k') = true
    · rw [if_pos hk] at h; injection h with hv; subst hv
      have heq : k = k' := beq_iff_eq.mp hk
      subst heq; exact List.mem_cons_self
    · rw [if_neg hk] at h; exact List.mem_cons_of_mem _ (lookupLoopAtoms2D_mem h)

private def checkAnchorLoopCached2D (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gm : GroupLoopMeta2D) (placeL : Nat) (body : List SyncItemSummary)
    (tQ : Nat) (tC : ℤ) (up ph : Nat) (a : Anchor2D)
    (warpMode : Option (Option Nat))
    (cache : List (LoopAtomsKey2D × List (SymTerm × SymVal))) :
    Option (List (LoopAtomsKey2D × List (SymTerm × SymVal))) :=
  let Dlp := D.withLoop tQ tC
  let ib := some (⟨0, 0, (up : ℤ), (ph : ℤ)⟩ : Aff3)
  let key : LoopAtomsKey2D := (tQ, tC, up, ph)
  match lookupLoopAtoms2D key cache with
  | some atomsLp =>
    if checkAnchorLoopAtAtoms2D tmapVals fuel gm placeL body Dlp ib atomsLp a warpMode then some cache else none
  | none =>
    match extendAtoms Dlp tmapVals ib fuel atomsTop sharedLoop with
    | none => none
    | some atomsLp =>
      forceAtoms2DK atomsLp [] fun atomsLp' =>
        if checkAnchorLoopAtAtoms2D tmapVals fuel gm placeL body Dlp ib atomsLp' a warpMode then
          some ((key, atomsLp') :: cache)
        else none

private theorem checkAnchorLoopCached2D_sound {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gm : GroupLoopMeta2D} {placeL : Nat} {body : List SyncItemSummary}
    {tQ : Nat} {tC : ℤ} {up ph : Nat} {a : Anchor2D} {warpMode : Option (Option Nat)}
    {cache cache' : List (LoopAtomsKey2D × List (SymTerm × SymVal))}
    (hinv : ∀ p ∈ cache,
      extendAtoms (D.withLoop p.1.1 p.1.2.1) tmapVals
        (some ⟨0, 0, (p.1.2.2.1 : ℤ), (p.1.2.2.2 : ℤ)⟩) fuel atomsTop sharedLoop = some p.2)
    (h : checkAnchorLoopCached2D D tmapVals atomsTop sharedLoop fuel gm placeL body tQ tC up ph a warpMode cache = some cache') :
    (∀ p ∈ cache',
      extendAtoms (D.withLoop p.1.1 p.1.2.1) tmapVals
        (some ⟨0, 0, (p.1.2.2.1 : ℤ), (p.1.2.2.2 : ℤ)⟩) fuel atomsTop sharedLoop = some p.2) ∧
    checkAnchorLoopAt tmapVals atomsTop sharedLoop fuel gm placeL body (D.withLoop tQ tC)
      (some ⟨0, 0, (up : ℤ), (ph : ℤ)⟩) a warpMode = true := by
  unfold checkAnchorLoopCached2D at h; dsimp only at h
  cases hlk : lookupLoopAtoms2D (tQ, tC, up, ph) cache with
  | some atomsLp =>
    rw [hlk] at h; dsimp only at h
    by_cases hok : checkAnchorLoopAtAtoms2D tmapVals fuel gm placeL body (D.withLoop tQ tC)
        (some ⟨0, 0, (up : ℤ), (ph : ℤ)⟩) atomsLp a warpMode = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at h; subst h
      have hext := hinv ((tQ, tC, up, ph), atomsLp) (lookupLoopAtoms2D_mem hlk)
      refine ⟨hinv, ?_⟩
      rw [checkAnchorLoopAt_eq_atoms, hext]; exact hok
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | none =>
    rw [hlk] at h; dsimp only at h
    cases hext : extendAtoms (D.withLoop tQ tC) tmapVals (some ⟨0, 0, (up : ℤ), (ph : ℤ)⟩) fuel atomsTop sharedLoop with
    | none => rw [hext] at h; cases h
    | some atomsLp =>
      rw [hext] at h; dsimp only at h
      simp only [forceAtoms2DK_eq, List.reverse_nil, List.nil_append] at h
      by_cases hok : checkAnchorLoopAtAtoms2D tmapVals fuel gm placeL body (D.withLoop tQ tC)
          (some ⟨0, 0, (up : ℤ), (ph : ℤ)⟩) atomsLp a warpMode = true
      · simp only [hok, ↓reduceIte, Option.some.injEq] at h; subst h
        refine ⟨fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hext
          · exact hinv p hp'
        · rw [checkAnchorLoopAt_eq_atoms, hext]; exact hok
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- Check all `Anchor2D`s while caching strictly-forced `atomsLp` per `(tQ, tC, up, ph)`. -/
def checkAnchorsCached2D (S : DlfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (atomsTop : List (SymTerm × SymVal)) (sharedLoop : List SymTerm) (fuel : Nat)
    (gMetas : List GroupLoopMeta2D) :
    List Anchor2D → List (LoopAtomsKey2D × List (SymTerm × SymVal)) → Bool
  | [], _ => true
  | a :: rest, cache =>
    match S.groups[a.grpIdx]?, gMetas[a.grpIdx]? with
    | some g, some gm =>
      let warpMode := groupWarpMode S.explicitWarpSync g.threads
      match splitGroupItems2D g.items with
      | none => false
      | some (pre, lp?, post) =>
        match a.sec with
        | 0 =>
          a.innerIdx?.isNone && a.numAff.aJ == 0 && a.numAff.aX == 0 &&
          (match pre[a.itemIdx]? with
           | some it => checkSingleSyncOp2D D tmapVals none atomsTop fuel [] it a warpMode
           | none => false) &&
          checkAnchorsCached2D S D tmapVals atomsTop sharedLoop fuel gMetas rest cache
        | 1 =>
          match lp? with
          | some (placeL, _, _, body) =>
            if !(gm.hasOuter && gm.outerUnrollP ≥ 1) then false
            else
              let tQ : Nat := (gm.outerTripsQ.toNat + gm.outerUnrollP - 1) / gm.outerUnrollP
              let tC : ℤ := max 1 ((gm.outerTripsC + (gm.outerUnrollP : ℤ) - 1) / (gm.outerUnrollP : ℤ))
              match checkAnchorLoopCached2D D tmapVals atomsTop sharedLoop fuel gm placeL body tQ tC gm.outerUnrollP a.outerPhase a warpMode cache with
              | some cache' =>
                checkAnchorsCached2D S D tmapVals atomsTop sharedLoop fuel gMetas rest cache'
              | none =>
                match checkAnchorLoopCached2D D tmapVals atomsTop sharedLoop fuel gm placeL body 0 1 0 a.outerPhase
                    { a with numAff := ⟨a.numAff.aX, a.numAff.aQ, 0, a.numAff.aC⟩ } warpMode cache with
                | none => false
                | some cache1 =>
                  if decide (gm.outerTripsQ = 0 ∧ (gm.outerUnrollP : ℤ) + (a.outerPhase : ℤ) ≥ gm.outerTripsC) then
                    checkAnchorsCached2D S D tmapVals atomsTop sharedLoop fuel gMetas rest cache1
                  else
                    match checkAnchorLoopCached2D D tmapVals atomsTop sharedLoop fuel gm placeL body tQ tC gm.outerUnrollP (gm.outerUnrollP + a.outerPhase)
                        { a with numAff := ⟨a.numAff.aX, a.numAff.aQ, a.numAff.aJ, a.numAff.aC + a.numAff.aJ⟩ } warpMode cache1 with
                    | none => false
                    | some cache2 =>
                      checkAnchorsCached2D S D tmapVals atomsTop sharedLoop fuel gMetas rest cache2
          | none => false
        | 2 =>
          a.innerIdx?.isNone && a.numAff.aJ == 0 && a.numAff.aX == 0 &&
          (match post[a.itemIdx]? with
           | some it => checkSingleSyncOp2D D tmapVals none atomsTop fuel [] it a warpMode
           | none => false) &&
          checkAnchorsCached2D S D tmapVals atomsTop sharedLoop fuel gMetas rest cache
        | _ => false
    | _, _ => false

private theorem checkAnchorsCached2D_sound {S : DlfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} :
    ∀ {anchors : List Anchor2D} {cache : List (LoopAtomsKey2D × List (SymTerm × SymVal))},
      (∀ p ∈ cache,
        extendAtoms (D.withLoop p.1.1 p.1.2.1) tmapVals
          (some ⟨0, 0, (p.1.2.2.1 : ℤ), (p.1.2.2.2 : ℤ)⟩) fuel atomsTop sharedLoop = some p.2) →
      checkAnchorsCached2D S D tmapVals atomsTop sharedLoop fuel gMetas anchors cache = true →
      ∀ a ∈ anchors, checkAnchor2D S D tmapVals atomsTop sharedLoop fuel gMetas a = true
  | [], _, _, _, _, ha => by cases ha
  | a0 :: rest, cache, hinv, h, a, ha => by
    unfold checkAnchorsCached2D at h
    cases hg : S.groups[a0.grpIdx]? with
    | none => rw [hg] at h; cases h
    | some g =>
      cases hgm : gMetas[a0.grpIdx]? with
      | none => rw [hg, hgm] at h; cases h
      | some gm =>
        rw [hg, hgm] at h; dsimp only at h
        cases hsp : splitGroupItems2D g.items with
        | none => rw [hsp] at h; cases h
        | some triple =>
          rcases triple with ⟨pre, lp?, post⟩
          rw [hsp] at h; dsimp only at h
          cases hsec : a0.sec with
          | zero =>
            rw [hsec] at h
            obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
            rcases List.mem_cons.mp ha with rfl | ha'
            · unfold checkAnchor2D; rw [hg, hgm]; dsimp only; rw [hsp]; dsimp only; rw [hsec]; exact h0
            · exact checkAnchorsCached2D_sound hinv hrest a ha'
          | succ s1 =>
            cases s1 with
            | zero =>
              rw [hsec] at h
              cases lp? with
              | none => cases h
              | some q4 =>
                rcases q4 with ⟨placeL, _, _, body⟩
                dsimp only at h
                by_cases hokG : (gm.hasOuter && decide (gm.outerUnrollP ≥ 1)) = true
                · simp only [hokG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hc1 : checkAnchorLoopCached2D D tmapVals atomsTop sharedLoop fuel gm placeL body
                      ((gm.outerTripsQ.toNat + gm.outerUnrollP - 1) / gm.outerUnrollP)
                      (max 1 ((gm.outerTripsC + (gm.outerUnrollP : ℤ) - 1) / (gm.outerUnrollP : ℤ)))
                      gm.outerUnrollP a0.outerPhase a0 (groupWarpMode S.explicitWarpSync g.threads) cache with
                  | some cache' =>
                    rw [hc1] at h
                    obtain ⟨hinv', hlpOk⟩ := checkAnchorLoopCached2D_sound hinv hc1
                    rcases List.mem_cons.mp ha with rfl | ha'
                    · unfold checkAnchor2D; rw [hg, hgm]; dsimp only; rw [hsp]; dsimp only; rw [hsec]
                      simp only [Bool.and_eq_true] at hokG
                      simp only [hokG.1, hokG.2, hlpOk, Bool.true_and, Bool.true_or]
                    · exact checkAnchorsCached2D_sound hinv' h a ha'
                  | none =>
                    rw [hc1] at h; dsimp only at h
                    cases hc0 : checkAnchorLoopCached2D D tmapVals atomsTop sharedLoop fuel gm placeL body
                        0 1 0 a0.outerPhase { a0 with numAff := ⟨a0.numAff.aX, a0.numAff.aQ, 0, a0.numAff.aC⟩ } (groupWarpMode S.explicitWarpSync g.threads) cache with
                    | none => rw [hsec] at hc0; rw [hc0] at h; cases h
                    | some cache1 =>
                      have hc0' := hc0; rw [hsec] at hc0'; rw [hc0'] at h; dsimp only at h
                      obtain ⟨hinv1, hlp0⟩ := checkAnchorLoopCached2D_sound hinv hc0
                      by_cases hskip : decide (gm.outerTripsQ = 0 ∧ (gm.outerUnrollP : ℤ) + (a0.outerPhase : ℤ) ≥ gm.outerTripsC) = true
                      · simp only [hskip, ↓reduceIte] at h
                        rcases List.mem_cons.mp ha with rfl | ha'
                        · unfold checkAnchor2D; rw [hg, hgm]; dsimp only; rw [hsp]; dsimp only; rw [hsec]
                          simp only [Bool.and_eq_true] at hokG
                          simp only [hsec, Nat.cast_zero] at hlp0
                          simp only [hokG.1, hokG.2, hlp0, hskip, Bool.true_and, Bool.and_true, Bool.true_or, Bool.or_true]
                        · exact checkAnchorsCached2D_sound hinv1 h a ha'
                      · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
                        cases hc2 : checkAnchorLoopCached2D D tmapVals atomsTop sharedLoop fuel gm placeL body
                            ((gm.outerTripsQ.toNat + gm.outerUnrollP - 1) / gm.outerUnrollP)
                            (max 1 ((gm.outerTripsC + (gm.outerUnrollP : ℤ) - 1) / (gm.outerUnrollP : ℤ)))
                            gm.outerUnrollP (gm.outerUnrollP + a0.outerPhase)
                            { a0 with numAff := ⟨a0.numAff.aX, a0.numAff.aQ, a0.numAff.aJ, a0.numAff.aC + a0.numAff.aJ⟩ } (groupWarpMode S.explicitWarpSync g.threads) cache1 with
                        | none => rw [hsec] at hc2; rw [hc2] at h; cases h
                        | some cache2 =>
                          have hc2' := hc2; rw [hsec] at hc2'; rw [hc2'] at h
                          obtain ⟨hinv2, hlp2⟩ := checkAnchorLoopCached2D_sound hinv1 hc2
                          rcases List.mem_cons.mp ha with rfl | ha'
                          · unfold checkAnchor2D; rw [hg, hgm]; dsimp only; rw [hsp]; dsimp only; rw [hsec]
                            simp only [Bool.and_eq_true] at hokG
                            simp only [hsec, Nat.cast_zero] at hlp0 hlp2
                            simp only [hokG.1, hokG.2, hlp0, hlp2, Bool.true_and, Bool.and_true, Bool.true_or, Bool.or_true]
                          · exact checkAnchorsCached2D_sound hinv2 h a ha'
                · simp only [hokG, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at h
            | succ s2 =>
              cases s2 with
              | zero =>
                rw [hsec] at h
                obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
                rcases List.mem_cons.mp ha with rfl | ha'
                · unfold checkAnchor2D; rw [hg, hgm]; dsimp only; rw [hsp]; dsimp only; rw [hsec]; exact h0
                · exact checkAnchorsCached2D_sound hinv hrest a ha'
              | succ _ => rw [hsec] at h; cases h

/-- Complete decidable per-case 2D DRF checker! -/
def checkCase2D (S : DrfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (baseAtoms : List (SymTerm × SymVal)) (sharedTop sharedLoop : List SymTerm)
    (fuel : Nat) (spec : CaseSpec2D) : Bool :=
  checkNoSymGroups S.sync &&
  checkGroupsDisjoint S.sync &&
  match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => false
  | some atomsTopRaw =>
    forceAtoms2DK atomsTopRaw [] fun atomsTop =>
    let constAtoms := extractConstAtoms atomsTop
    match buildCaseModGuardsAndAddrs spec.caseDag constAtoms spec.caseOverrides tmapVals S.ntid
        spec.guardSpecs spec.modKeys spec.addrSpecs with
    | none => false
    | some (guardTable, addrTable) =>
      mkSimdConstsK S.ntid fun sc =>
      ChunkTable2D.ofListK guardTable.toList fun gdTr =>
      ChunkTable2D.ofListK addrTable.toList fun adTr =>
      ChunkTable2D.ofListK spec.rulePool.toList fun rlTr =>
      ChunkTable2D.ofListK spec.anchors.toList fun ancTr =>
      atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) &&
      (spec.gMetas.length == S.sync.groups.length) &&
      ((List.range S.sync.groups.length).all fun gi =>
        match S.sync.groups[gi]?, spec.gMetas[gi]? with
        | some g, some gm => checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm
        | _, _ => false) &&
      checkAnchorsCached2D S.sync D tmapVals atomsTop sharedLoop fuel spec.gMetas spec.anchors.toList [] &&
      checkWaitRoundAnchors2D S.sync D tmapVals atomsTop sharedLoop fuel spec.gMetas spec.anchors.toList &&
      (spec.accessInfos.size == S.sharedAccesses.length) &&
      checkAccessInfosList2D S.sync D tmapVals atomsTop fuel sc gdTr adTr S.sharedAccesses spec.accessInfos.toList &&
      checkAllPairs2D S D.qMax spec.gMetas ancTr gdTr adTr rlTr spec.accessInfos spec.rulesByI

/-! ### Soundness proofs for `CaseDrf2D` -/

private theorem checkProxyFenceForChain2D_sound
    {S : DrfSummary} {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {jDom xDom : LinDom3} {ch : Chain2D} {hF : Hop2D} {aF : Anchor2D}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat} {j₁ j₂ x₁ x₂ : ℤ}
    {aS aD : SharedAccessSummary} {infoS : AccessInfo2D} {r0S r1S tS pS : Nat} {sideS : Bool}
    {itersS : List (Nat × Nat)}
    (hjD : jDom.Holds q j₁ j₂) (hxD : xDom.Holds 1 x₁ x₂)
    (hhF : ch.hops.head? = some hF) (haF : ChunkTable2D.get anchors hF.srcId = some aF)
    (hoccS : S.ActiveSharedOcc L cid M₀ cuts aS tS pS itersS)
    (hSIter :
      (∀ e, (sideIterExprs2D sideS infoS r0S r1S 0).1 = some e → ((itersS.lookup 0).getD 0 : ℤ) = e.eval q j₁ j₂) ∧
      (∀ e, (sideIterExprs2D sideS infoS r0S r1S 0).2 = some e → ((itersS.lookup 1).getD 0 : ℤ) = e.eval 1 x₁ x₂))
    (hFIter :
      let k0 := (gMetas[aF.grpIdx]?.map (·.outerUnrollP)).getD 1 * (hF.srcJRef.eval q j₁ j₂).toNat + aF.outerPhase
      let k1 := aF.innerP * (hF.srcXRef.eval x₁ x₂).toNat + aF.innerPhase
      let itF : List (Nat × Nat) :=
        if aF.sec = 1 then match aF.innerIdx? with | none => [(0, k0)] | some _ => [(1, k1), (0, k0)] else []
      (∀ e, (anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef).1 = some e → ((itF.lookup 0).getD 0 : ℤ) = e.eval q j₁ j₂) ∧
      (∀ e, (anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef).2 = some e → ((itF.lookup 1).getD 0 : ℤ) = e.eval 1 x₁ x₂))
    (hpf : (if !(!aS.async && aD.async) then true
      else match ch.wgBridge?, ch.hops.head? with
        | none, some hF =>
          match ChunkTable2D.get anchors hF.srcId with
          | some aF =>
            !aF.isCopy &&
            let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
            let (k0F?, k1F?) := anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef
            S.proxyFences.any fun f =>
              f.group == aS.group &&
              isGuardImplied f.guard aS.guard &&
              ((itersSymEq f.iters aS.iters &&
                isPartFreeTerm f.guard &&
                ((aS.syncPath == f.syncPath && decide (aS.syncOrder < f.syncOrder)) ||
                 checkPathPosCmp2D true jDom xDom aS.syncPath k0S? k1S? f.syncPath k0S? k1S?) &&
                checkPathPosCmp2D false jDom xDom f.syncPath k0S? k1S? aF.path k0F? k1F?) ||
               (f.iters.isEmpty &&
                isPartIterFreeTerm f.guard &&
                checkPathPosCmp2D true jDom xDom aS.syncPath k0S? k1S? f.syncPath none none &&
                checkPathPosCmp2D false jDom xDom f.syncPath none none aF.path k0F? k1F?) ||
               (match aS.iters, f.iters with
                | [(0, tr0), (1, _)], [(0, tr0')] =>
                  symTermEq tr0 tr0' &&
                  isPartInnerFreeTerm tr0 &&
                  isPartInnerFreeTerm f.guard &&
                  checkPathPosCmp2D true jDom xDom aS.syncPath k0S? k1S? f.syncPath k0S? none &&
                  checkPathPosCmp2D false jDom xDom f.syncPath k0S? none aF.path k0F? k1F?
                | _, _ => false))
          | none => false
        | _, _ => false) = true) :
    aS.async = false → aD.async = true →
      match ch.wgBridge? with
      | none =>
        let k0F := (gMetas[aF.grpIdx]?.map (·.outerUnrollP)).getD 1 * (hF.srcJRef.eval q j₁ j₂).toNat + aF.outerPhase
        let k1F := aF.innerP * (hF.srcXRef.eval x₁ x₂).toNat + aF.innerPhase
        let itF : List (Nat × Nat) :=
          if aF.sec = 1 then
            match aF.innerIdx? with | none => [(0, k0F)] | some _ => [(1, k1F), (0, k0F)]
          else []
        aF.isCopy = false ∧
        ∃ f ∈ S.proxyFences, ∃ itFn : List (Nat × Nat),
          f.group = aS.group ∧
          S.ActiveProxyFence L cid M₀ cuts f tS itFn ∧
          ProgramOrderLt aS.syncPath aS.syncOrder itersS f.syncPath f.syncOrder itFn ∧
          ProgramPosLe f.syncPath itFn aF.path itF
      | some _ => False := by
  intro haSF haDT
  simp only [haSF, haDT, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpf
  cases hwb : ch.wgBridge? with
  | some _ => rw [hwb] at hpf; simp at hpf
  | none =>
    rw [hwb, hhF] at hpf; dsimp only at hpf
    rw [haF] at hpf; dsimp only at hpf
    obtain ⟨hncB, hany⟩ := Bool.and_eq_true_iff.mp hpf
    have hncF : aF.isCopy = false := by cases h : aF.isCopy <;> simp_all
    obtain ⟨f, hfMem, hfOk⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hfOk
    obtain ⟨⟨hfg, hgdImp⟩, hcases⟩ := hfOk
    obtain ⟨htSLt, _, hviS, hgdS⟩ := hoccS
    have hgdF_acc : HoldsIn (accessValEnv cuts L cid tS pS itersS) M₀ f.guard :=
      holdsIn_isGuardImplied hgdImp hgdS
    refine ⟨hncF, f, hfMem, ?_⟩
    rcases Bool.or_eq_true_iff.mp hcases with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with hsame | hempty
      · simp only [Bool.and_eq_true] at hsame
        obtain ⟨⟨⟨hitsEq, hpfG⟩, hltF⟩, hleF⟩ := hsame
        have hfitEq : f.iters = aS.iters := itersSymEq_eq hitsEq
        refine ⟨itersS, hfg, ⟨htSLt, hfitEq ▸ hviS, ?_⟩, ?_, ?_⟩
        · unfold HoldsIn at hgdF_acc ⊢
          rwa [evalVal_iterListEnv_eq_accessValEnv L cid M₀ cuts tS pS itersS f.guard hpfG]
        · rcases Bool.or_eq_true_iff.mp hltF with hsameP | hposLt
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsameP
            exact Or.inr ⟨by rw [hsameP.1]; exact programPosCmp_refl 0 f.syncPath itersS, hsameP.2⟩
          · exact Or.inl (checkPathPosCmp2D_sound (strict := true) hposLt hjD hxD hSIter.1 hSIter.2 hSIter.1 hSIter.2)
        · exact checkPathPosCmp2D_sound (strict := false) hleF hjD hxD hSIter.1 hSIter.2 hFIter.1 hFIter.2
      · simp only [Bool.and_eq_true] at hempty
        obtain ⟨⟨⟨hfeB, hpifG⟩, hltF⟩, hleF⟩ := hempty
        have hfe : f.iters = [] := List.isEmpty_iff.mp hfeB
        refine ⟨[], hfg, ⟨htSLt, ⟨by simp [hfe], fun d tr k hmem => by rw [hfe] at hmem; cases hmem⟩, ?_⟩, ?_, ?_⟩
        · unfold HoldsIn at hgdF_acc ⊢
          rwa [evalVal_emptyIter_eq_accessValEnv L cid M₀ cuts tS pS itersS f.guard hpifG]
        · exact Or.inl (checkPathPosCmp2D_sound (strict := true) hltF hjD hxD hSIter.1 hSIter.2 (fun _ h => by cases h) (fun _ h => by cases h))
        · exact checkPathPosCmp2D_sound (strict := false) hleF hjD hxD (fun _ h => by cases h) (fun _ h => by cases h) hFIter.1 hFIter.2
    · cases hasIt : aS.iters with
      | nil => rw [hasIt] at h3; simp at h3
      | cons p0 r0 =>
        cases r0 with
        | nil => rw [hasIt] at h3; simp at h3
        | cons p1 r1 =>
          cases r1 with
          | cons _ _ => rw [hasIt] at h3; simp at h3
          | nil =>
            rcases p0 with ⟨d0, tr0⟩; rcases p1 with ⟨d1, tr1⟩
            cases d0 with
            | succ _ => rw [hasIt] at h3; simp at h3
            | zero =>
              cases d1 with
              | zero => rw [hasIt] at h3; simp at h3
              | succ d1' =>
                cases d1' with
                | succ _ => rw [hasIt] at h3; simp at h3
                | zero =>
                  cases hfIt : f.iters with
                  | nil => rw [hasIt, hfIt] at h3; simp at h3
                  | cons q0 rq =>
                    cases rq with
                    | cons _ _ => rw [hasIt, hfIt] at h3; simp at h3
                    | nil =>
                      rcases q0 with ⟨fd0, tr0'⟩
                      cases fd0 with
                      | succ _ => rw [hasIt, hfIt] at h3; simp at h3
                      | zero =>
                        rw [hasIt, hfIt] at h3
                        simp only [Bool.and_eq_true] at h3
                        obtain ⟨⟨⟨⟨htrEqB, htr0IF⟩, hgdIF⟩, hltF⟩, hleF⟩ := h3
                        have htrEq : tr0 = tr0' := (symTermEq_iff _ _).mp htrEqB
                        subst htrEq
                        obtain ⟨hmapS, hbdS⟩ := hviS
                        rw [hasIt] at hmapS hbdS
                        cases itersS with
                        | nil => simp at hmapS
                        | cons ik0 rIt =>
                          cases rIt with
                          | nil => simp at hmapS
                          | cons ik1 rIt2 =>
                            cases rIt2 with
                            | cons _ _ => simp at hmapS
                            | nil =>
                              rcases ik0 with ⟨id0, k0⟩; rcases ik1 with ⟨id1, k1⟩
                              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmapS
                              obtain ⟨rfl, rfl⟩ := hmapS
                              have hFn0 : ∀ e, (sideIterExprs2D sideS infoS r0S r1S 0).1 = some e →
                                  ((([(0, k0)].lookup 0).getD 0) : ℤ) = e.eval q j₁ j₂ := by
                                intro e he
                                have h1 := hSIter.1 e he
                                simpa [List.lookup] using h1
                              refine ⟨[(0, k0)], hfg, ⟨htSLt, ⟨by simp [hfIt], ?_⟩, ?_⟩, ?_, ?_⟩
                              · intro d tr k hmem hlk
                                rw [hfIt] at hmem; simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                                obtain ⟨rfl, rfl⟩ := hmem
                                simp [List.lookup] at hlk; subst hlk
                                obtain ⟨n0, hn0Ev, hk0Lt⟩ := hbdS 0 tr k (by simp) (by simp)
                                refine ⟨n0, ?_, hk0Lt⟩
                                unfold evalInt at hn0Ev ⊢
                                rwa [evalVal_outerIter_eq_iterListEnv (k1 := k1) htr0IF]
                              · unfold HoldsIn at hgdF_acc ⊢
                                rwa [evalVal_outerIter_eq_accessValEnv (p := pS) (k1 := k1) hgdIF]
                              · exact Or.inl (checkPathPosCmp2D_sound (strict := true) hltF hjD hxD hSIter.1 hSIter.2 hFn0 (fun _ h => by cases h))
                              · exact checkPathPosCmp2D_sound (strict := false) hleF hjD hxD hFn0 (fun _ h => by cases h) hFIter.1 hFIter.2

private theorem checkChainForPair2D_sound
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {jDom xDom : LinDom3} {dir : Bool} {ch : Chain2D}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat} {j₁ j₂ x₁ x₂ : ℤ}
    {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessInfo2D}
    {r0₁ r1₁ r0₂ r1₂ : Nat} {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)}
    {g₁ g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true) (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds 0 q 0) (hjD : jDom.Holds q j₁ j₂) (hxD : xDom.Holds 1 x₁ x₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, ChunkTable2D.get anchors id = some a →
      checkAnchor2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hRP : ∀ (id : Nat) (a : Anchor2D), ChunkTable2D.get anchors id = some a →
      a.isWait = true → a.isCopy = false → a.wgId? = none →
      (a.objId % 5 = 1 ∨ a.objId % 5 = 4) →
      ∀ (g : SyncGroupSummary) (t : Nat), S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
        ∀ (ht : t < S.sync.numSyncThreads L cid M₀ cuts),
          (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, ht⟩)
    (hg₁ : S.sync.groups[info₁.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[info₂.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hgrpA₁ : a₁.group = info₁.grpIdx) (hgrpA₂ : a₂.group = info₂.grpIdx)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂)
    (hj1nn : 0 ≤ j₁) (hj2nn : 0 ≤ j₂) (hx1nn : 0 ≤ x₁) (hx2nn : 0 ≤ x₂)
    (hit₁ :
      (if info₁.hasOuter then iters₁.lookup 0 = some (info₁.outerMod * j₁.toNat + r0₁) else iters₁.lookup 0 = none) ∧
      (if info₁.hasInner then iters₁.lookup 1 = some (info₁.innerMod * x₁.toNat + r1₁) else iters₁.lookup 1 = none) ∧
      (∀ d, d ≠ 0 → d ≠ 1 → iters₁.lookup d = none))
    (hit₂ :
      (if info₂.hasOuter then iters₂.lookup 0 = some (info₂.outerMod * j₂.toNat + r0₂) else iters₂.lookup 0 = none) ∧
      (if info₂.hasInner then iters₂.lookup 1 = some (info₂.innerMod * x₂.toNat + r1₂) else iters₂.lookup 1 = none) ∧
      (∀ d, d ≠ 0 → d ≠ 1 → iters₂.lookup d = none))
    (hchk : checkChainForPair2D S.sync gMetas anchors jDom xDom dir a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ ch = true)
    (hpf : a₁.async ≠ a₂.async →
      checkProxyFenceForChain2D S gMetas anchors jDom xDom dir a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ ch = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ := by
  have hlookupShift : ∀ (delta : Nat) (its : List (Nat × Nat)),
      ((DlfSummary.shiftDoneIters delta its).lookup 0 = (its.lookup 0).map (· + delta)) ∧
      ((DlfSummary.shiftDoneIters delta its).lookup 1 = its.lookup 1) := by
    intro delta its; induction its with
    | nil => simp [DlfSummary.shiftDoneIters]
    | cons hd tl ih =>
      rcases hd with ⟨d, k⟩
      cases d with
      | zero => simp [DlfSummary.shiftDoneIters, List.lookup, ih.2]
      | succ d' =>
        cases d' with
        | zero => simp [DlfSummary.shiftDoneIters, List.lookup, ih.1]
        | succ _ => simp [DlfSummary.shiftDoneIters, List.lookup, ih.1, ih.2]
  -- Helper proving `SyncBefore` for ordered `(aS, infoS, r0S, r1S, sideS, tS, pS, itersS, gS)` → `(aD, ...)`
  have goDir : ∀ (aS aD : SharedAccessSummary) (infoS infoD : AccessInfo2D)
      (r0S r1S r0D r1D tS pS tD : Nat) (itersS itersD : List (Nat × Nat))
      (gS gD : SyncGroupSummary) (sideS sideD : Bool),
      S.sync.groups[infoS.grpIdx]? = some gS → tS ∈ gS.threads →
      S.sync.groups[infoD.grpIdx]? = some gD → tD ∈ gD.threads →
      aS.group = infoS.grpIdx →
      S.ActiveSharedOcc L cid M₀ cuts aS tS pS itersS →
      (let vJ := if sideS then j₂ else j₁; let vX := if sideS then x₂ else x₁
       0 ≤ vJ ∧ 0 ≤ vX ∧
       (if infoS.hasOuter then itersS.lookup 0 = some (infoS.outerMod * vJ.toNat + r0S) else itersS.lookup 0 = none) ∧
       (if infoS.hasInner then itersS.lookup 1 = some (infoS.innerMod * vX.toNat + r1S) else itersS.lookup 1 = none) ∧
       (∀ d, d ≠ 0 → d ≠ 1 → itersS.lookup d = none)) →
      (let vJ := if sideD then j₂ else j₁; let vX := if sideD then x₂ else x₁
       0 ≤ vJ ∧ 0 ≤ vX ∧
       (if infoD.hasOuter then itersD.lookup 0 = some (infoD.outerMod * vJ.toNat + r0D) else itersD.lookup 0 = none) ∧
       (if infoD.hasInner then itersD.lookup 1 = some (infoD.innerMod * vX.toNat + r1D) else itersD.lookup 1 = none) ∧
       (∀ d, d ≠ 0 → d ≠ 1 → itersD.lookup d = none)) →
      (checkChain2D S.sync gMetas anchors jDom xDom ch &&
        match ch.hops.head?, ch.hops.getLast? with
        | some hF, some hL =>
          match ChunkTable2D.get anchors hF.srcId, ChunkTable2D.get anchors hL.dstId with
          | some aF, some aL =>
            let (k0D?, k1D?) := sideIterExprs2D sideD infoD r0D r1D 0
            let (k0L?, k1L?) := anchorIterExprs2D gMetas aL hL.dstJRef hL.dstXRef
            let startOk := aL.grpIdx == infoD.grpIdx && !aL.isCopy &&
              checkPathPosCmp2D true jDom xDom aL.path k0L? k1L? aD.syncPath k0D? k1D?
            let doneOk :=
              match ch.wgBridge? with
              | none =>
                aF.grpIdx == infoS.grpIdx &&
                let (k0F?, k1F?) := anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef
                if aS.engine then
                  if aF.isCopy then
                    let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
                    (aF.path == aS.syncPath ||
                     (!aS.donePath.isEmpty && !S.sync.hasCopyOpAt infoS.grpIdx aS.syncPath && aF.path == aS.donePath)) &&
                    (match infoS.hasOuter, aF.sec == 1 with
                     | false, false => true
                     | true, true =>
                       match k0F?, k0S? with
                       | some eF0, some eS0 => eF0.leOn eS0 jDom && eS0.leOn eF0 jDom
                       | _, _ => false
                     | _, _ => false) &&
                    (match infoS.hasInner, aF.sec == 1 && aF.innerIdx?.isSome with
                     | false, false => true
                     | true, true =>
                       match k1F?, k1S? with
                       | some eF1, some eS1 => eF1.leOn eS1 xDom && eS1.leOn eF1 xDom
                       | _, _ => false
                     | _, _ => false)
                  else
                    let (k0Sd?, k1Sd?) := sideIterExprs2D sideS infoS r0S r1S aS.doneDelta
                    !aS.donePath.isEmpty && !S.sync.hasCopyOpInGroup infoS.grpIdx &&
                    checkPathPosCmp2D false jDom xDom aS.donePath k0Sd? k1Sd? aF.path k0F? k1F?
                else
                  let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
                  !aF.isCopy &&
                  checkPathPosCmp2D false jDom xDom aS.syncPath k0S? k1S? aF.path k0F? k1F?
              | some wb =>
                aS.engine && !S.sync.hasCopyOpInGroup infoS.grpIdx &&
                match ChunkTable2D.get anchors wb.issId with
                | none => false
                | some aI =>
                  let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
                  let (k0I?, k1I?) := anchorIterExprs2D gMetas aI wb.issJRef wb.issXRef
                  aI.grpIdx == infoS.grpIdx &&
                  checkPathPosCmp2D false jDom xDom aS.syncPath k0S? k1S? aI.path k0I? k1I?
            startOk && doneOk
          | _, _ => false
        | _, _ => false) = true →
      (aS.async = false → aD.async = true →
        (if !(!aS.async && aD.async) then true
         else match ch.wgBridge?, ch.hops.head? with
           | none, some hF =>
             match ChunkTable2D.get anchors hF.srcId with
             | some aF =>
               !aF.isCopy &&
               let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
               let (k0F?, k1F?) := anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef
               S.proxyFences.any fun f =>
                 f.group == aS.group &&
                 isGuardImplied f.guard aS.guard &&
                 ((itersSymEq f.iters aS.iters &&
                   isPartFreeTerm f.guard &&
                   ((aS.syncPath == f.syncPath && decide (aS.syncOrder < f.syncOrder)) ||
                    checkPathPosCmp2D true jDom xDom aS.syncPath k0S? k1S? f.syncPath k0S? k1S?) &&
                   checkPathPosCmp2D false jDom xDom f.syncPath k0S? k1S? aF.path k0F? k1F?) ||
                  (f.iters.isEmpty &&
                   isPartIterFreeTerm f.guard &&
                   checkPathPosCmp2D true jDom xDom aS.syncPath k0S? k1S? f.syncPath none none &&
                   checkPathPosCmp2D false jDom xDom f.syncPath none none aF.path k0F? k1F?) ||
                  (match aS.iters, f.iters with
                   | [(0, tr0), (1, _)], [(0, tr0')] =>
                     symTermEq tr0 tr0' &&
                     isPartInnerFreeTerm tr0 &&
                     isPartInnerFreeTerm f.guard &&
                     checkPathPosCmp2D true jDom xDom aS.syncPath k0S? k1S? f.syncPath k0S? none &&
                     checkPathPosCmp2D false jDom xDom f.syncPath k0S? none aF.path k0F? k1F?
                   | _, _ => false))
             | none => false
           | _, _ => false) = true) →
      S.SyncBefore L cid M₀ cuts aS tS itersS aD tD itersD := by
    intro aS aD infoS infoD r0S r1S r0D r1D tS pS tD itersS itersD gS gD sideS sideD
      hgS htS hgD htD hgrpAS hoccS hSits hDits hC hpfDir
    obtain ⟨hchB, hEnd⟩ := Bool.and_eq_true_iff.mp hC
    cases hhF : ch.hops.head? with
    | none => rw [hhF] at hEnd; simp at hEnd
    | some hF =>
      cases hhL : ch.hops.getLast? with
      | none => rw [hhF, hhL] at hEnd; simp at hEnd
      | some hL =>
        rw [hhF, hhL] at hEnd; dsimp only at hEnd
        cases haF : ChunkTable2D.get anchors hF.srcId with
        | none => rw [haF] at hEnd; simp at hEnd
        | some aF =>
          cases haL : ChunkTable2D.get anchors hL.dstId with
          | none => rw [haF, haL] at hEnd; simp at hEnd
          | some aL =>
            rw [haF, haL] at hEnd; dsimp only at hEnd
            obtain ⟨hStartB, hDoneB⟩ := Bool.and_eq_true_iff.mp hEnd
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hStartB
            obtain ⟨⟨hgrpL, haLnc⟩, hposL⟩ := hStartB
            -- Helper: anchor `(a, jr, xr)` lookup matches `anchorIterExprs2D` when in bounds
            have hancIterEq : ∀ (a : Anchor2D) (jr : JRef) (xr : XRef),
                checkAnchorInBounds2D gMetas jDom xDom a jr xr = true →
                let k0 := (gMetas[a.grpIdx]?.map (·.outerUnrollP)).getD 1 * (jr.eval q j₁ j₂).toNat + a.outerPhase
                let k1 := a.innerP * (xr.eval x₁ x₂).toNat + a.innerPhase
                let itA : List (Nat × Nat) :=
                  if a.sec = 1 then match a.innerIdx? with | none => [(0, k0)] | some _ => [(1, k1), (0, k0)] else []
                (∀ e, (anchorIterExprs2D gMetas a jr xr).1 = some e → ((itA.lookup 0).getD 0 : ℤ) = e.eval q j₁ j₂) ∧
                (∀ e, (anchorIterExprs2D gMetas a jr xr).2 = some e → ((itA.lookup 1).getD 0 : ℤ) = e.eval 1 x₁ x₂) := by
              intro a jr xr hib
              unfold checkAnchorInBounds2D at hib
              cases hgm : gMetas[a.grpIdx]? with
              | none => rw [hgm] at hib; cases hib
              | some gm =>
                rw [hgm] at hib; dsimp only at hib
                obtain ⟨houtB, hinB⟩ := Bool.and_eq_true_iff.mp hib
                constructor
                · intro e he
                  unfold anchorIterExprs2D at he
                  by_cases hs1 : a.sec = 1
                  · simp only [hs1, beq_self_eq_true, ↓reduceIte, hgm, Option.map_some, Option.getD_some, Option.some.injEq] at he houtB
                    subst he
                    have hjnn : 0 ≤ jr.eval q j₁ j₂ := LinExpr3.nonnegOn_sound (Bool.and_eq_true_iff.mp houtB).1 hjD
                    have hto := Int.toNat_of_nonneg hjnn
                    have hlk0 : (if a.sec = 1 then match a.innerIdx? with
                        | none => [(0, gm.outerUnrollP * (jr.eval q j₁ j₂).toNat + a.outerPhase)]
                        | some _ => [(1, a.innerP * (xr.eval x₁ x₂).toNat + a.innerPhase),
                                     (0, gm.outerUnrollP * (jr.eval q j₁ j₂).toNat + a.outerPhase)]
                        else []).lookup 0 = some (gm.outerUnrollP * (jr.eval q j₁ j₂).toNat + a.outerPhase) := by
                      simp only [hs1, ↓reduceIte]; cases a.innerIdx? <;> rfl
                    simp only [hgm, Option.map_some, Option.getD_some, hlk0, Option.getD_some]
                    simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const]
                    unfold JRef.eval at hto ⊢; simp only [LinExpr3.eval] at hto ⊢
                    push_cast; rw [hto]; ring
                  · simp [hs1] at he
                · intro e he
                  unfold anchorIterExprs2D at he
                  by_cases hs1 : a.sec = 1
                  · simp only [hs1, beq_self_eq_true, ↓reduceIte] at he
                    cases hi : a.innerIdx? with
                    | none => rw [hi] at he; simp at he
                    | some _ =>
                      simp only [hi, Option.isSome_some, ↓reduceIte, Option.some.injEq] at he hinB
                      subst he
                      have hxnn : 0 ≤ xr.eval x₁ x₂ := LinExpr3.nonnegOn_sound (Bool.and_eq_true_iff.mp hinB).1 hxD
                      have hto := Int.toNat_of_nonneg hxnn
                      simp only [hs1, ↓reduceIte, hi, List.lookup, beq_self_eq_true, Option.getD_some]
                      simp only [LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const, Nat.cast_one]
                      unfold XRef.eval at hto ⊢; simp only [LinExpr3.eval, Nat.cast_one] at hto ⊢
                      push_cast; rw [hto]; ring
                  · simp [hs1] at he
            -- Helper: side `(info, r0, r1, side, delta)` matches `sideIterExprs2D`
            have hsideEq : ∀ (info : AccessInfo2D) (r0 r1 delta : Nat) (side : Bool) (its : List (Nat × Nat)),
                (let vJ := if side then j₂ else j₁; let vX := if side then x₂ else x₁
                 0 ≤ vJ ∧ 0 ≤ vX ∧
                 (if info.hasOuter then its.lookup 0 = some (info.outerMod * vJ.toNat + r0) else its.lookup 0 = none) ∧
                 (if info.hasInner then its.lookup 1 = some (info.innerMod * vX.toNat + r1) else its.lookup 1 = none)) →
                let its' := if delta = 0 then its else DlfSummary.shiftDoneIters delta its
                (∀ e, (sideIterExprs2D side info r0 r1 delta).1 = some e → ((its'.lookup 0).getD 0 : ℤ) = e.eval q j₁ j₂) ∧
                (∀ e, (sideIterExprs2D side info r0 r1 delta).2 = some e → ((its'.lookup 1).getD 0 : ℤ) = e.eval 1 x₁ x₂) := by
              intro info r0 r1 delta side its hI
              obtain ⟨hvJnn, hvXnn, hO, hIn⟩ := hI
              constructor
              · intro e he
                unfold sideIterExprs2D at he
                cases ho : info.hasOuter with
                | false => rw [ho] at he; simp at he
                | true =>
                  simp only [ho, ↓reduceIte, Option.some.injEq] at he hO; subst he
                  have hlk : ((if delta = 0 then its else DlfSummary.shiftDoneIters delta its).lookup 0).getD 0 =
                      info.outerMod * (if side then j₂ else j₁).toNat + r0 + delta := by
                    by_cases hd0 : delta = 0
                    · subst hd0; simp [hO]
                    · simp only [hd0, ↓reduceIte, (hlookupShift delta its).1, hO, Option.map_some, Option.getD_some]
                  rw [hlk]
                  have hto := Int.toNat_of_nonneg hvJnn
                  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const] at hto ⊢ <;>
                    (push_cast; rw [hto]; ring)
              · intro e he
                unfold sideIterExprs2D at he
                cases hin : info.hasInner with
                | false => rw [hin] at he; simp at he
                | true =>
                  simp only [hin, ↓reduceIte, Option.some.injEq] at he hIn; subst he
                  have hlk : ((if delta = 0 then its else DlfSummary.shiftDoneIters delta its).lookup 1).getD 0 =
                      info.innerMod * (if side then x₂ else x₁).toNat + r1 := by
                    by_cases hd0 : delta = 0
                    · simp only [hd0, ↓reduceIte, hIn, Option.getD_some]
                    · simp only [hd0, ↓reduceIte, (hlookupShift delta its).2, hIn, Option.getD_some]
                  rw [hlk]
                  have hto := Int.toNat_of_nonneg hvXnn
                  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const] at hto ⊢ <;>
                    (push_cast; rw [hto]; ring)
            -- Extract `checkAnchorInBounds2D` for `hF.srcId` and `hL.dstId` from `checkHops2D`
            have hhopsB : checkHops2D S.sync gMetas anchors jDom xDom ch.hops ch.midTids = true :=
              (Bool.and_eq_true_iff.mp hchB).1
            have hheadLastHop : ∀ (hs : List Hop2D) (ms : List Nat),
                checkHops2D S.sync gMetas anchors jDom xDom hs ms = true →
                (∀ h, hs.head? = some h → checkHop2D gMetas anchors jDom xDom h = true) ∧
                (∀ h, hs.getLast? = some h → checkHop2D gMetas anchors jDom xDom h = true) := by
              intro hs; induction hs with
              | nil => intro ms h; simp [checkHops2D] at h
              | cons h1 rest ih =>
                intro ms h
                cases rest with
                | nil =>
                  cases ms with
                  | cons _ _ => simp [checkHops2D] at h
                  | nil => exact ⟨fun _ hx => by cases hx; exact h, fun _ hx => by cases hx; exact h⟩
                | cons h2 rest' =>
                  cases ms with
                  | nil => simp [checkHops2D] at h
                  | cons tM ms' =>
                    unfold checkHops2D at h; simp only [Bool.and_eq_true] at h
                    exact ⟨fun _ hx => by cases hx; exact h.1.1,
                           fun _ hx => (ih ms' h.2).2 _ (by simpa [List.getLast?_cons_cons] using hx)⟩
            have hhopF := (hheadLastHop ch.hops ch.midTids hhopsB).1 hF hhF
            have hhopL := (hheadLastHop ch.hops ch.midTids hhopsB).2 hL hhL
            have hibF : checkAnchorInBounds2D gMetas jDom xDom aF hF.srcJRef hF.srcXRef = true := by
              unfold checkHop2D at hhopF; rw [haF] at hhopF
              cases hd : ChunkTable2D.get anchors hF.dstId with
              | none => rw [hd] at hhopF; cases hhopF
              | some _ => rw [hd] at hhopF; simp only [Bool.and_eq_true] at hhopF; exact hhopF.1.1.1.1.1.1
            have hibL : checkAnchorInBounds2D gMetas jDom xDom aL hL.dstJRef hL.dstXRef = true := by
              unfold checkHop2D at hhopL; rw [haL] at hhopL
              cases hs : ChunkTable2D.get anchors hL.srcId with
              | none => rw [hs] at hhopL; cases hhopL
              | some _ => rw [hs] at hhopL; simp only [Bool.and_eq_true] at hhopL; exact hhopL.1.1.1.1.1.2
            have hLIter := hancIterEq aL hL.dstJRef hL.dstXRef hibL
            have hDIter := hsideEq infoD r0D r1D 0 sideD itersD ⟨hDits.1, hDits.2.1, hDits.2.2.1, hDits.2.2.2.1⟩
            have hFIter := hancIterEq aF hF.srcJRef hF.srcXRef hibF
            have hSIter0 := hsideEq infoS r0S r1S 0 sideS itersS ⟨hSits.1, hSits.2.1, hSits.2.2.1, hSits.2.2.2.1⟩
            have hStartProof : ProgramPosLt aL.path _ aD.syncPath itersD :=
              checkPathPosCmp2D_sound (strict := true) hposL hjD hxD hLIter.1 hLIter.2 hDIter.1 hDIter.2
            apply syncBefore_of_chain2D hnoSym hdisj hD0 hjD hxD htmaps huniTop hatomsTop0
              hgmAll hancAll hchB hE hW hRP hhF hhL haF haL (hgrpL ▸ hgD) htD ⟨haLnc, hStartProof⟩
            · cases hwb : ch.wgBridge? with
              | none =>
                rw [hwb] at hDoneB; dsimp only at hDoneB
                obtain ⟨hgrpF, hDB⟩ := Bool.and_eq_true_iff.mp hDoneB
                have hgrpFEq : aF.grpIdx = infoS.grpIdx := beq_iff_eq.mp hgrpF
                refine ⟨gS, hgrpFEq ▸ hgS, htS, ?_⟩
                cases heng : aS.engine with
                | false =>
                  simp only [heng, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hDB ⊢
                  exact ⟨hDB.1, checkPathPosCmp2D_sound (strict := false) hDB.2 hjD hxD hSIter0.1 hSIter0.2 hFIter.1 hFIter.2⟩
                | true =>
                  simp only [heng, ↓reduceIte] at hDB ⊢
                  cases hic : aF.isCopy with
                  | true =>
                    simp only [hic, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                      List.isEmpty_eq_false_iff, beq_iff_eq] at hDB
                    obtain ⟨⟨hpathOr, h0Eq⟩, h1Eq⟩ := hDB
                    have hpathDisj : aF.path = aS.syncPath ∨
                        (aS.donePath ≠ [] ∧ S.sync.hasCopyOpAt aS.group aS.syncPath = false ∧ aF.path = aS.donePath) := by
                      rcases hpathOr with hp | ⟨⟨hne, hnc⟩, hp⟩
                      · exact Or.inl hp
                      · exact Or.inr ⟨hne, by rw [hgrpAS]; exact hnc, hp⟩
                    left; refine ⟨rfl, hpathDisj, fun d => ?_⟩
                    cases d with
                    | zero =>
                      cases hoS : infoS.hasOuter <;> cases hs1 : aF.sec == 1 <;> simp only [hoS, hs1] at h0Eq
                      · have hne1 : aF.sec ≠ 1 := fun h => by rw [h] at hs1; simp at hs1
                        have hS0 := hSits.2.2.1; simp only [hoS, Bool.false_eq_true, ↓reduceIte] at hS0
                        simp only [hne1, ↓reduceIte, List.lookup, hS0]
                      · simp at h0Eq
                      · simp at h0Eq
                      · have hs1Eq : aF.sec = 1 := beq_iff_eq.mp hs1
                        have hS0 := hSits.2.2.1; simp only [hoS, ↓reduceIte] at hS0
                        cases hkF0 : (anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef).1 with
                        | none => rw [hkF0] at h0Eq; simp at h0Eq
                        | some eF0 =>
                          cases hkS0 : (sideIterExprs2D sideS infoS r0S r1S 0).1 with
                          | none => rw [hkF0, hkS0] at h0Eq; simp at h0Eq
                          | some eS0 =>
                            rw [hkF0, hkS0] at h0Eq
                            obtain ⟨hl1, hl2⟩ := Bool.and_eq_true_iff.mp h0Eq
                            have h1 := LinExpr3.leOn_sound hl1 hjD
                            have h2 := LinExpr3.leOn_sound hl2 hjD
                            have hF0v := hFIter.1 eF0 hkF0
                            have hS0v := hSIter0.1 eS0 hkS0
                            have hlkF : (if aF.sec = 1 then match aF.innerIdx? with
                                | none => [(0, (gMetas[aF.grpIdx]?.map (·.outerUnrollP)).getD 1 * (hF.srcJRef.eval q j₁ j₂).toNat + aF.outerPhase)]
                                | some _ => [(1, aF.innerP * (hF.srcXRef.eval x₁ x₂).toNat + aF.innerPhase),
                                             (0, (gMetas[aF.grpIdx]?.map (·.outerUnrollP)).getD 1 * (hF.srcJRef.eval q j₁ j₂).toNat + aF.outerPhase)]
                                else []).lookup 0 =
                                some ((gMetas[aF.grpIdx]?.map (·.outerUnrollP)).getD 1 * (hF.srcJRef.eval q j₁ j₂).toNat + aF.outerPhase) := by
                              simp only [hs1Eq, ↓reduceIte]; cases aF.innerIdx? <;> rfl
                            rw [hlkF, Option.getD_some] at hF0v
                            simp only [↓reduceIte, hS0, Option.getD_some] at hS0v
                            rw [hlkF, hS0]; congr 1; omega
                    | succ d' =>
                      cases d' with
                      | zero =>
                        cases hiS : infoS.hasInner <;> cases hFIn : (aF.sec == 1 && aF.innerIdx?.isSome) <;>
                          simp only [hiS, hFIn] at h1Eq
                        · have hS1 := hSits.2.2.2.1; rw [hiS] at hS1; simp only [Bool.false_eq_true, ↓reduceIte] at hS1
                          rw [hS1]
                          by_cases hs1 : aF.sec = 1
                          · simp only [hs1, beq_self_eq_true, Bool.true_and, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hFIn
                            simp [hs1, hFIn]
                          · simp [hs1]
                        · simp at h1Eq
                        · simp at h1Eq
                        · obtain ⟨hs1B, hiFB⟩ := Bool.and_eq_true_iff.mp hFIn
                          have hs1Eq : aF.sec = 1 := beq_iff_eq.mp hs1B
                          have hS1 := hSits.2.2.2.1; simp only [hiS, ↓reduceIte] at hS1
                          cases hiF : aF.innerIdx? with
                          | none => rw [hiF] at hiFB; simp at hiFB
                          | some _ =>
                            cases hkF1 : (anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef).2 with
                            | none => rw [hkF1] at h1Eq; simp at h1Eq
                            | some eF1 =>
                              cases hkS1 : (sideIterExprs2D sideS infoS r0S r1S 0).2 with
                              | none => rw [hkF1, hkS1] at h1Eq; simp at h1Eq
                              | some eS1 =>
                                rw [hkF1, hkS1] at h1Eq
                                obtain ⟨hl1, hl2⟩ := Bool.and_eq_true_iff.mp h1Eq
                                have h1 := LinExpr3.leOn_sound hl1 hxD
                                have h2 := LinExpr3.leOn_sound hl2 hxD
                                have hF1v := hFIter.2 eF1 hkF1
                                have hS1v := hSIter0.2 eS1 hkS1
                                simp only [hs1Eq, ↓reduceIte, hiF, List.lookup, beq_self_eq_true, Option.getD_some] at hF1v ⊢
                                simp only [↓reduceIte, hS1, Option.getD_some] at hS1v
                                rw [hS1]; congr 1; omega
                      | succ d'' =>
                        have hSd := hSits.2.2.2.2 (d'' + 2) (by omega) (by omega)
                        rw [hSd]
                        by_cases hs1 : aF.sec = 1
                        · simp only [hs1, ↓reduceIte]; cases aF.innerIdx? <;> simp [List.lookup]
                        · simp [hs1]
                  | false =>
                    simp only [hic, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hDB
                    obtain ⟨⟨hdpNe, hnoCpG⟩, hposDone⟩ := hDB
                    have hdp : aS.donePath ≠ [] := by intro he; rw [he] at hdpNe; simp at hdpNe
                    have hnoCp : S.sync.hasCopyOpAt aS.group aS.syncPath = false := by
                      rw [hgrpAS]; exact S.sync.hasCopyOpAt_false_of_hasCopyOpInGroup hnoCpG aS.syncPath
                    have hSIterD := hsideEq infoS r0S r1S aS.doneDelta sideS itersS ⟨hSits.1, hSits.2.1, hSits.2.2.1, hSits.2.2.2.1⟩
                    have hShiftEq : (if aS.doneDelta = 0 then itersS else DlfSummary.shiftDoneIters aS.doneDelta itersS) =
                        DlfSummary.shiftDoneIters aS.doneDelta itersS := by
                      split_ifs with hd0
                      · rw [hd0]
                        clear * -
                        induction itersS with
                        | nil => rfl
                        | cons hd tl ih =>
                          rcases hd with ⟨d, k⟩
                          cases d with
                          | zero => simp only [DlfSummary.shiftDoneIters, Nat.add_zero, beq_self_eq_true, ↓reduceIte]; rw [← ih]
                          | succ d' =>
                            have hne0 : (d' + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero d')
                            simp only [DlfSummary.shiftDoneIters, hne0, Bool.false_eq_true, ↓reduceIte]; rw [← ih]
                      · rfl
                    rw [hShiftEq] at hSIterD
                    right; exact ⟨hdp, hnoCp, rfl, checkPathPosCmp2D_sound (strict := false) hposDone hjD hxD
                      hSIterD.1 hSIterD.2 hFIter.1 hFIter.2⟩
              | some wb =>
                rw [hwb] at hDoneB; dsimp only at hDoneB
                obtain ⟨hEngCp, hRest⟩ := Bool.and_eq_true_iff.mp hDoneB
                obtain ⟨hengS, hnoCpGB⟩ := Bool.and_eq_true_iff.mp hEngCp
                have hnoCpG : S.sync.hasCopyOpInGroup infoS.grpIdx = false := by
                  cases h : S.sync.hasCopyOpInGroup infoS.grpIdx
                  · rfl
                  · rw [h] at hnoCpGB; cases hnoCpGB
                have hnoCp : S.sync.hasCopyOpAt aS.group aS.syncPath = false := by
                  rw [hgrpAS]; exact S.sync.hasCopyOpAt_false_of_hasCopyOpInGroup hnoCpG aS.syncPath
                cases haI : ChunkTable2D.get anchors wb.issId with
                | none => rw [haI] at hRest; simp at hRest
                | some aI =>
                  rw [haI] at hRest; obtain ⟨hgrpI, hposI⟩ := Bool.and_eq_true_iff.mp hRest
                  have hgrpIEq : aI.grpIdx = infoS.grpIdx := beq_iff_eq.mp hgrpI
                  have hibI : checkAnchorInBounds2D gMetas jDom xDom aI wb.issJRef wb.issXRef = true := by
                    have hwgB := (Bool.and_eq_true_iff.mp hchB).2
                    rw [hwb] at hwgB; dsimp only at hwgB
                    rw [hhF] at hwgB; dsimp only at hwgB
                    rw [haF, haI] at hwgB
                    cases hw : ChunkTable2D.get anchors wb.waitId with
                    | none => rw [hw] at hwgB; cases hwgB
                    | some aW =>
                      rw [hw] at hwgB; dsimp only at hwgB
                      cases hgw : S.sync.groups[aW.grpIdx]? with
                      | none => rw [hgw] at hwgB; cases hwgB
                      | some _ => rw [hgw] at hwgB; simp only [Bool.and_eq_true] at hwgB; exact hwgB.1.1.1.1.1.1.1.1.1.1.1
                  have hIIter := hancIterEq aI wb.issJRef wb.issXRef hibI
                  exact ⟨hengS, hnoCp, aI, gS, haI, hgrpIEq ▸ hgS, htS,
                    checkPathPosCmp2D_sound (strict := false) hposI hjD hxD hSIter0.1 hSIter0.2 hIIter.1 hIIter.2⟩
            · intro haSF haDT
              exact checkProxyFenceForChain2D_sound hjD hxD hhF haF hoccS hSIter0 hFIter (hpfDir haSF haDT) haSF haDT
  unfold checkChainForPair2D at hchk
  cases dir with
  | true =>
    dsimp only at hchk
    exact Or.inl (goDir a₁ a₂ info₁ info₂ r0₁ r1₁ r0₂ r1₂ t₁ p₁ t₂ iters₁ iters₂ g₁ g₂ false true
      hg₁ ht₁ hg₂ ht₂ hgrpA₁ hocc₁ ⟨hj1nn, hx1nn, hit₁⟩ ⟨hj2nn, hx2nn, hit₂⟩ hchk
      (fun h1 h2 => by
        have hne : a₁.async ≠ a₂.async := by rw [h1, h2]; decide
        simpa [checkProxyFenceForChain2D] using hpf hne))
  | false =>
    dsimp only at hchk
    exact Or.inr (goDir a₂ a₁ info₂ info₁ r0₂ r1₂ r0₁ r1₁ t₂ p₂ t₁ iters₂ iters₁ g₂ g₁ true false
      hg₂ ht₂ hg₁ ht₁ hgrpA₂ hocc₂ ⟨hj2nn, hx2nn, hit₂⟩ ⟨hj1nn, hx1nn, hit₁⟩ hchk
      (fun h2 h1 => by
        have hne : a₁.async ≠ a₂.async := by rw [h1, h2]; decide
        simpa [checkProxyFenceForChain2D] using hpf hne))

private theorem checkEqRule2D_sound
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {jDom xDom : LinDom3} {sameIdx itEq itDiff : Bool} {rule : EqRule2D}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat} {j₁ j₂ x₁ x₂ : ℤ} {i j : Nat}
    {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessInfo2D}
    {r0₁ r1₁ r0₂ r1₂ : Nat} {ge₁ ge₂ : GuardEntry} {prof₁ prof₂ : AddrProfile}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)} {g₁ g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true) (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds 0 q 0) (hjD : jDom.Holds q j₁ j₂) (hxD : xDom.Holds 1 x₁ x₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, ChunkTable2D.get anchors id = some a →
      checkAnchor2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hRP : ∀ (id : Nat) (a : Anchor2D), ChunkTable2D.get anchors id = some a →
      a.isWait = true → a.isCopy = false → a.wgId? = none →
      (a.objId % 5 = 1 ∨ a.objId % 5 = 4) →
      ∀ (g : SyncGroupSummary) (t : Nat), S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
        ∀ (ht : t < S.sync.numSyncThreads L cid M₀ cuts),
          (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, ht⟩)
    (hg₁ : S.sync.groups[info₁.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[info₂.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hgrpA₁ : a₁.group = info₁.grpIdx) (hgrpA₂ : a₂.group = info₂.grpIdx)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂)
    (htGe₁ : t₁ ∈ ge₁.activeTids) (htGe₂ : t₂ ∈ ge₂.activeTids)
    (hp₁ : p₁ < a₁.parts) (hp₂ : p₂ < a₂.parts)
    (hne : (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂))
    (hsameIdx : sameIdx = true → i = j)
    (hitEqS : itEq = true → iters₁ = iters₂)
    (hj1nn : 0 ≤ j₁) (hj2nn : 0 ≤ j₂) (hx1nn : 0 ≤ x₁) (hx2nn : 0 ≤ x₂)
    (hit₁ :
      (if info₁.hasOuter then iters₁.lookup 0 = some (info₁.outerMod * j₁.toNat + r0₁) else iters₁.lookup 0 = none) ∧
      (if info₁.hasInner then iters₁.lookup 1 = some (info₁.innerMod * x₁.toNat + r1₁) else iters₁.lookup 1 = none) ∧
      (∀ d, d ≠ 0 → d ≠ 1 → iters₁.lookup d = none))
    (hit₂ :
      (if info₂.hasOuter then iters₂.lookup 0 = some (info₂.outerMod * j₂.toNat + r0₂) else iters₂.lookup 0 = none) ∧
      (if info₂.hasInner then iters₂.lookup 1 = some (info₂.innerMod * x₂.toNat + r1₂) else iters₂.lookup 1 = none) ∧
      (∀ d, d ≠ 0 → d ≠ 1 → iters₂.lookup d = none))
    (hprof₁ : ∀ z, evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some z → prof₁.Contains t₁ p₁ z)
    (hprof₂ : ∀ z, evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some z → prof₂.Contains t₂ p₂ z)
    (hchk : checkEqRule2D S.sync gMetas anchors jDom xDom sameIdx itEq itDiff
      a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ rule = true)
    (hpf : a₁.async ≠ a₂.async →
      checkEqRuleProxyFences2D S gMetas anchors jDom xDom a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
      (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
       DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
         (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  cases rule with
  | syncChain dir ch =>
    exact Or.inl (checkChainForPair2D_sound hnoSym hdisj hD0 hjD hxD htmaps huniTop hatomsTop0
      hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ hj1nn hj2nn hx1nn hx2nn hit₁ hit₂ hchk hpf)
  | singletonSelf =>
    exfalso
    unfold checkEqRule2D at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hsI, hiE⟩, hp1Eq⟩, hp2Eq⟩, hlen1⟩, _⟩, hgeEq⟩ := hchk
    have hij := hsameIdx hsI; have hitE := hitEqS hiE
    have hp1z : p₁ = 0 := by omega
    have hp2z : p₂ = 0 := by omega
    rw [← hgeEq] at htGe₂
    cases hts : ge₁.activeTids with
    | nil => rw [hts] at hlen1; simp at hlen1
    | cons u rest =>
      cases rest with
      | cons _ _ => rw [hts] at hlen1; simp at hlen1
      | nil =>
        rw [hts, List.mem_singleton] at htGe₁ htGe₂
        exact hne (by simp [hij, htGe₁, htGe₂, hp1z, hp2z, hitE])
  | exactDisj skipSameTid skipSameTP sameTidPo =>
    unfold checkEqRule2D at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hSameTid, hSameTP⟩, hDisjProf⟩ := hchk
    by_cases hstPo : skipSameTid = true ∧ sameTidPo = true ∧ t₁ = t₂
    · obtain ⟨hstT, hpoT, htEq⟩ := hstPo
      simp only [hstT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpoT, Bool.and_eq_true,
        Bool.not_eq_true', beq_iff_eq] at hSameTid
      obtain ⟨⟨⟨⟨he1F, he2F⟩, hasyncEq⟩, hgrpEq⟩, hpoCmp⟩ := hSameTid
      have hsideE : ∀ (side : Bool) (info : AccessInfo2D) (r0 r1 : Nat) (its : List (Nat × Nat)),
          (let vJ := if side then j₂ else j₁; let vX := if side then x₂ else x₁
           0 ≤ vJ ∧ 0 ≤ vX ∧
           (if info.hasOuter then its.lookup 0 = some (info.outerMod * vJ.toNat + r0) else its.lookup 0 = none) ∧
           (if info.hasInner then its.lookup 1 = some (info.innerMod * vX.toNat + r1) else its.lookup 1 = none)) →
          (∀ e, (sideIterExprs2D side info r0 r1 0).1 = some e → ((its.lookup 0).getD 0 : ℤ) = e.eval q j₁ j₂) ∧
          (∀ e, (sideIterExprs2D side info r0 r1 0).2 = some e → ((its.lookup 1).getD 0 : ℤ) = e.eval 1 x₁ x₂) := by
        intro side info r0 r1 its ⟨hvJ, hvX, hO, hIn⟩
        constructor
        · intro e he; unfold sideIterExprs2D at he
          cases ho : info.hasOuter with
          | false => rw [ho] at he; simp at he
          | true =>
            simp only [ho, ↓reduceIte, Option.some.injEq] at he hO; subst he
            rw [hO, Option.getD_some]; have hto := Int.toNat_of_nonneg hvJ
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const] at hto ⊢ <;>
              (push_cast; rw [hto]; ring)
        · intro e he; unfold sideIterExprs2D at he
          cases hin : info.hasInner with
          | false => rw [hin] at he; simp at he
          | true =>
            simp only [hin, ↓reduceIte, Option.some.injEq] at he hIn; subst he
            rw [hIn, Option.getD_some]; have hto := Int.toNat_of_nonneg hvX
            cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, LinExpr3.eval, LinExpr3.add, LinExpr3.mulC, LinExpr3.const] at hto ⊢ <;>
              (push_cast; rw [hto]; ring)
      have hS1 := hsideE false info₁ r0₁ r1₁ iters₁ ⟨hj1nn, hx1nn, hit₁.1, hit₁.2.1⟩
      have hS2 := hsideE true info₂ r0₂ r1₂ iters₂ ⟨hj2nn, hx2nn, hit₂.1, hit₂.2.1⟩
      have hgrpA : a₁.group = a₂.group := hgrpA₁.trans (hgrpEq.trans hgrpA₂.symm)
      left
      rcases Bool.or_eq_true_iff.mp hpoCmp with hlt12 | hlt21
      · exact Or.inl (DrfSummary.syncBefore_of_progOrder he1F hgrpA htEq
          (Or.inl (checkPathPosCmp2D_sound (strict := true) hlt12 hjD hxD hS1.1 hS1.2 hS2.1 hS2.2))
          (fun h1 h2 => by rw [h1, h2] at hasyncEq; cases hasyncEq))
      · exact Or.inr (DrfSummary.syncBefore_of_progOrder he2F hgrpA.symm htEq.symm
          (Or.inl (checkPathPosCmp2D_sound (strict := true) hlt21 hjD hxD hS2.1 hS2.2 hS1.1 hS1.2))
          (fun h2 h1 => by rw [h1, h2] at hasyncEq; cases hasyncEq))
    · right
      intro addr₁ addr₂ ha₁ ha₂
      left
      apply disjointMod_of_checkProfilesDisjoint hDisjProf (hprof₁ addr₁ ha₁) (hprof₂ addr₂ ha₂)
      · intro hstT htEq
        by_cases hpo : sameTidPo = true
        · exact hstPo ⟨hstT, hpo, htEq⟩
        · simp only [hstT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpo, Bool.and_eq_true, beq_iff_eq] at hSameTid
          obtain ⟨⟨⟨hsI, hiE⟩, hp1Eq⟩, hp2Eq⟩ := hSameTid
          exact hne (by simp [hsameIdx hsI, htEq, show p₁ = 0 by omega, show p₂ = 0 by omega, hitEqS hiE])
      · intro hstpT htpEq
        simp only [hstpT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSameTP
        have htEq : t₁ = t₂ := congrArg Prod.fst htpEq
        have hpEq : p₁ = p₂ := congrArg Prod.snd htpEq
        exact hne (by simp [hsameIdx hSameTP.1, htEq, hpEq, hitEqS hSameTP.2])

private theorem checkOuterEqRule2D_sound
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {jDomEq : LinDom3} {sameIdx outerEq outerDiff : Bool} {xMax₁ xMax₂ : Nat} {rule : OuterEqRule2D}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat} {j₁ j₂ : ℤ} {x₁ x₂ : Nat} {i j : Nat}
    {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessInfo2D}
    {r0₁ r1₁ r0₂ r1₂ : Nat} {ge₁ ge₂ : GuardEntry} {prof₁ prof₂ : AddrProfile}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)} {g₁ g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true) (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds 0 q 0) (hjD : jDomEq.Holds q j₁ j₂)
    (hx1Le : x₁ ≤ xMax₁) (hx2Le : x₂ ≤ xMax₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, ChunkTable2D.get anchors id = some a →
      checkAnchor2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hRP : ∀ (id : Nat) (a : Anchor2D), ChunkTable2D.get anchors id = some a →
      a.isWait = true → a.isCopy = false → a.wgId? = none →
      (a.objId % 5 = 1 ∨ a.objId % 5 = 4) →
      ∀ (g : SyncGroupSummary) (t : Nat), S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
        ∀ (ht : t < S.sync.numSyncThreads L cid M₀ cuts),
          (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, ht⟩)
    (hg₁ : S.sync.groups[info₁.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[info₂.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hgrpA₁ : a₁.group = info₁.grpIdx) (hgrpA₂ : a₂.group = info₂.grpIdx)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂)
    (htGe₁ : t₁ ∈ ge₁.activeTids) (htGe₂ : t₂ ∈ ge₂.activeTids)
    (hp₁ : p₁ < a₁.parts) (hp₂ : p₂ < a₂.parts)
    (hne : (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂))
    (hsameIdx : sameIdx = true → i = j)
    (hj1nn : 0 ≤ j₁) (hj2nn : 0 ≤ j₂)
    (hio1 : info₁.hasInner = true → info₁.hasOuter = true)
    (hio2 : info₂.hasInner = true → info₂.hasOuter = true)
    (hshape₁ : iters₁ =
      if !info₁.hasOuter then []
      else if !info₁.hasInner then [(0, info₁.outerMod * j₁.toNat + r0₁)]
      else [(0, info₁.outerMod * j₁.toNat + r0₁), (1, info₁.innerMod * x₁ + r1₁)])
    (hshape₂ : iters₂ =
      if !info₂.hasOuter then []
      else if !info₂.hasInner then [(0, info₂.outerMod * j₂.toNat + r0₂)]
      else [(0, info₂.outerMod * j₂.toNat + r0₂), (1, info₂.innerMod * x₂ + r1₂)])
    (houterEqS : outerEq = true → info₁.hasOuter = info₂.hasOuter ∧
      (info₁.hasOuter = true → info₁.outerMod * j₁.toNat + r0₁ = info₂.outerMod * j₂.toNat + r0₂))
    (hprof₁ : ∀ z, evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some z → prof₁.Contains t₁ p₁ z)
    (hprof₂ : ∀ z, evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some z → prof₂.Contains t₂ p₂ z)
    (hchk : checkOuterEqRule2D S.sync gMetas anchors jDomEq sameIdx outerEq outerDiff xMax₁ xMax₂
      a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ rule = true)
    (hpf : a₁.async ≠ a₂.async →
      checkOuterEqRuleProxyFences2D S gMetas anchors jDomEq xMax₁ xMax₂
        a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
      (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
       DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
         (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  have hshapeLk : ∀ (info : AccessInfo2D) (r0 r1 : Nat) (jv : ℤ) (xv : Nat) (its : List (Nat × Nat)),
      (info.hasInner = true → info.hasOuter = true) →
      its = (if !info.hasOuter then [] else if !info.hasInner then [(0, info.outerMod * jv.toNat + r0)]
             else [(0, info.outerMod * jv.toNat + r0), (1, info.innerMod * xv + r1)]) →
      (if info.hasOuter then its.lookup 0 = some (info.outerMod * jv.toNat + r0) else its.lookup 0 = none) ∧
      (if info.hasInner then its.lookup 1 = some (info.innerMod * ((xv : ℤ).toNat) + r1) else its.lookup 1 = none) ∧
      (∀ d, d ≠ 0 → d ≠ 1 → its.lookup d = none) := by
    intro info r0 r1 jv xv its hio hs
    subst hs
    cases ho : info.hasOuter <;> cases hi : info.hasInner
    · simp [List.lookup]
    · exact absurd (hio hi) (by rw [ho]; decide)
    · refine ⟨by simp [List.lookup], by simp [List.lookup], fun d hd0 _ => ?_⟩
      simp [List.lookup, beq_false_of_ne hd0]
    · refine ⟨by simp [List.lookup], by simp [List.lookup], fun d hd0 hd1 => ?_⟩
      simp [List.lookup, beq_false_of_ne hd0, beq_false_of_ne hd1]
  have hit₁ := hshapeLk info₁ r0₁ r1₁ j₁ x₁ iters₁ hio1 hshape₁
  have hit₂ := hshapeLk info₂ r0₂ r1₂ j₂ x₂ iters₂ hio2 hshape₂
  have hxBox : (baseInnerDom2D xMax₁ xMax₂).Holds 1 (x₁ : ℤ) (x₂ : ℤ) := by
    simp only [baseInnerDom2D, LinDom3.Holds]; omega
  cases rule with
  | eq er =>
    unfold checkOuterEqRule2D at hchk; dsimp only at hchk
    have hitEqS : (outerEq && (!info₁.hasInner && !info₂.hasInner)) = true → iters₁ = iters₂ := by
      intro hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hoE, ⟨hi1F, hi2F⟩⟩ := hc
      obtain ⟨hho, hk0⟩ := houterEqS hoE
      rw [hshape₁, hshape₂, hi1F, hi2F, hho]
      cases ho2 : info₂.hasOuter with
      | false => rfl
      | true => simp [hk0 (hho.trans ho2)]
    exact checkEqRule2D_sound hnoSym hdisj hD0 hjD hxBox htmaps huniTop hatomsTop0
      hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
      hsameIdx hitEqS hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
      hit₁ hit₂ hprof₁ hprof₂ hchk hpf
  | innerSplit dLo dHi fwdCh bwdCh midRules =>
    unfold checkOuterEqRule2D at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hi1T, hi2T⟩, hdLe⟩, hbwd⟩, hfwd⟩, hmid⟩ := hchk
    by_cases hlt : (x₂ : ℤ) ≤ (x₁ : ℤ) + (dLo - 1)
    · have hnb1 : ¬ ((xMax₂ : ℤ) < 0) := by omega
      have hnb2 : ¬ (dLo - 1 < 0 - (xMax₁ : ℤ)) := by omega
      simp only [Bool.or_eq_true, decide_eq_true_eq, hnb1, hnb2, false_or] at hbwd
      let xBox0 := baseInnerDom2D xMax₁ xMax₂
      have hxBwd : ({ xBox0 with lo1C := max 0 (-(dLo - 1)), hi2V1 := 1, hi2C := dLo - 1 } : LinDom3).Holds 1 (x₁ : ℤ) (x₂ : ℤ) := by
        simp only [xBox0, baseInnerDom2D, LinDom3.Holds]; omega
      exact Or.inl (checkChainForPair2D_sound hnoSym hdisj hD0 hjD hxBwd htmaps huniTop hatomsTop0
        hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
        hit₁ hit₂ hbwd (fun hneA => by
          have hp := hpf hneA; unfold checkOuterEqRuleProxyFences2D at hp; dsimp only at hp
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hnb1, hnb2, false_or] at hp
          exact hp.1.1))
    · by_cases hgt : (x₁ : ℤ) + (dHi + 1) ≤ (x₂ : ℤ)
      · have hnb : ¬ ((xMax₂ : ℤ) < dHi + 1) := by omega
        simp only [Bool.or_eq_true, decide_eq_true_eq, hnb, false_or] at hfwd
        let xBox0 := baseInnerDom2D xMax₁ xMax₂
        have hxFwd : ({ xBox0 with hi1C := min (xMax₁ : ℤ) ((xMax₂ : ℤ) - (dHi + 1)), lo2V1 := 1, lo2C := dHi + 1 } : LinDom3).Holds 1 (x₁ : ℤ) (x₂ : ℤ) := by
          simp only [xBox0, baseInnerDom2D, LinDom3.Holds]; omega
        exact Or.inl (checkChainForPair2D_sound hnoSym hdisj hD0 hjD hxFwd htmaps huniTop hatomsTop0
          hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
          hit₁ hit₂ hfwd (fun hneA => by
            have hp := hpf hneA; unfold checkOuterEqRuleProxyFences2D at hp; dsimp only at hp
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hnb, false_or] at hp
            exact hp.1.2))
      · set dx : ℤ := (x₂ : ℤ) - (x₁ : ℤ)
        have hdxLo : dLo ≤ dx := by omega
        have hdxHi : dx ≤ dHi := by omega
        set k := (dx - dLo).toNat
        have hkLt : k < (dHi - dLo + 1).toNat := by omega
        have hkEq : dLo + (k : ℤ) = dx := by omega
        have hkm := List.all_eq_true.mp hmid k (List.mem_range.mpr hkLt)
        rw [hkEq] at hkm
        have hnonEmpty : ¬ (min (xMax₁ : ℤ) ((xMax₂ : ℤ) - dx) < max 0 (-dx)) := by omega
        simp only [hnonEmpty, ↓reduceIte] at hkm
        cases hlu : midRules.lookup dx with
        | none => rw [hlu] at hkm; simp at hkm
        | some er =>
          rw [hlu] at hkm; dsimp only at hkm
          let xEqD : LinDom3 :=
            { qMax := 1, lo1C := max 0 (-dx), hi1C := min (xMax₁ : ℤ) ((xMax₂ : ℤ) - dx),
              lo2V1 := 1, lo2C := dx, hi2V1 := 1, hi2C := dx }
          have hxEqD : xEqD.Holds 1 (x₁ : ℤ) (x₂ : ℤ) := by
            simp only [xEqD, LinDom3.Holds]; omega
          have hitEqS : (outerEq && decide ((info₁.innerMod == info₂.innerMod) = true ∧
              ((info₁.innerMod : ℤ) * dx + ((r1₂ : ℤ) - (r1₁ : ℤ)) == 0) = true)) = true → iters₁ = iters₂ := by
            intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            obtain ⟨hoE, hmEq, hk1Z⟩ := hc
            obtain ⟨hho, hk0⟩ := houterEqS hoE
            have ho1T : info₁.hasOuter = true := hio1 hi1T
            have ho2T : info₂.hasOuter = true := hio2 hi2T
            have hk1Eq : info₁.innerMod * x₁ + r1₁ = info₂.innerMod * x₂ + r1₂ := by
              rw [← hmEq]; zify; linarith
            rw [hshape₁, hshape₂, ho1T, ho2T, hi1T, hi2T]; simp [hk0 ho1T, hk1Eq]
          exact checkEqRule2D_sound hnoSym hdisj hD0 hjD hxEqD htmaps huniTop hatomsTop0
            hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
            hsameIdx hitEqS hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
            hit₁ hit₂ hprof₁ hprof₂ hkm (fun hneA => by
              have hp := hpf hneA; unfold checkOuterEqRuleProxyFences2D at hp; dsimp only at hp
              have hpm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 k (List.mem_range.mpr hkLt)
              rw [hkEq] at hpm
              simp only [hnonEmpty, ↓reduceIte, hlu] at hpm
              exact hpm)
  | innerMatrix nx1 nx2 cells =>
    unfold checkOuterEqRule2D at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hx1Lt, hx2Lt⟩, hmat⟩ := hchk
    have hc1 := List.all_eq_true.mp hmat x₁ (List.mem_range.mpr (by omega))
    have hc2 := List.all_eq_true.mp hc1 x₂ (List.mem_range.mpr (by omega))
    have hnb : (xMax₁ < x₁ || xMax₂ < x₂) = false := by
      simp [decide_eq_false (show ¬ xMax₁ < x₁ by omega), decide_eq_false (show ¬ xMax₂ < x₂ by omega)]
    simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hc2
    cases hfd : cells.find? (fun p => p.1 == x₁ && p.2.1 == x₂) with
    | none => rw [hfd] at hc2; simp at hc2
    | some cell =>
      rcases cell with ⟨_, _, er⟩
      rw [hfd] at hc2
      have hxPt : ({ qMax := 1, lo1C := (x₁ : ℤ), hi1C := (x₁ : ℤ), lo2C := (x₂ : ℤ), hi2C := (x₂ : ℤ) } : LinDom3).Holds 1 (x₁ : ℤ) (x₂ : ℤ) := by
        simp only [LinDom3.Holds]; omega
      have hitEqS : (outerEq && ((!info₁.hasInner && !info₂.hasInner) ||
          (info₁.hasInner && info₂.hasInner && info₁.innerMod * x₁ + r1₁ == info₂.innerMod * x₂ + r1₂))) = true →
          iters₁ = iters₂ := by
        intro hc; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        obtain ⟨hoE, hkin⟩ := hc
        obtain ⟨hho, hk0⟩ := houterEqS hoE
        rw [hshape₁, hshape₂, hho]
        rcases hkin with ⟨hi1F, hi2F⟩ | ⟨⟨hi1T, hi2T⟩, hk1Eq⟩
        · rw [hi1F, hi2F]
          cases ho2 : info₂.hasOuter with
          | false => simp
          | true => simp [hk0 (hho.trans ho2)]
        · have ho1T := hio1 hi1T; have ho2T := hio2 hi2T
          rw [hi1T, hi2T, ho2T]; simp [hk0 ho1T, hk1Eq]
      exact checkEqRule2D_sound hnoSym hdisj hD0 hjD hxPt htmaps huniTop hatomsTop0
        hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
        hsameIdx hitEqS hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
        hit₁ hit₂ hprof₁ hprof₂ hc2 (fun hneA => by
          have hp := hpf hneA; unfold checkOuterEqRuleProxyFences2D at hp; dsimp only at hp
          have hp1 := List.all_eq_true.mp hp x₁ (List.mem_range.mpr (by omega))
          have hp2 := List.all_eq_true.mp hp1 x₂ (List.mem_range.mpr (by omega))
          simp only [hnb, Bool.false_eq_true, ↓reduceIte, hfd] at hp2
          exact hp2)

private theorem checkPairRule2D_sound
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {atomsTop : List (SymTerm × SymVal)} {sharedLoop : List SymTerm} {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {sameIdx : Bool} {xMax₁ xMax₂ : Nat} {rule : PairRule2D}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat} {j₁ j₂ : ℤ} {x₁ x₂ : Nat} {i j : Nat}
    {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessInfo2D}
    {r0₁ r1₁ r0₂ r1₂ : Nat} {ge₁ ge₂ : GuardEntry} {prof₁ prof₂ : AddrProfile}
    {t₁ p₁ t₂ p₂ : Nat} {iters₁ iters₂ : List (Nat × Nat)} {g₁ g₂ : SyncGroupSummary}
    (hnoSym : checkNoSymGroups S.sync = true) (hdisj : checkGroupsDisjoint S.sync = true)
    (hD0 : D.Holds 0 q 0)
    (hjBase : (baseOuterDom2D D.qMax info₁ r0₁ info₂ r0₂).Holds q j₁ j₂)
    (hx1Le : x₁ ≤ xMax₁) (hx2Le : x₂ ≤ xMax₂)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 atomsTop)
    (hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
      checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm = true)
    (hancAll : ∀ (id : Nat) a, ChunkTable2D.get anchors id = some a →
      checkAnchor2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    (hRP : ∀ (id : Nat) (a : Anchor2D), ChunkTable2D.get anchors id = some a →
      a.isWait = true → a.isCopy = false → a.wgId? = none →
      (a.objId % 5 = 1 ∨ a.objId % 5 = 4) →
      ∀ (g : SyncGroupSummary) (t : Nat), S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
        ∀ (ht : t < S.sync.numSyncThreads L cid M₀ cuts),
          (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, ht⟩)
    (hg₁ : S.sync.groups[info₁.grpIdx]? = some g₁) (ht₁ : t₁ ∈ g₁.threads)
    (hg₂ : S.sync.groups[info₂.grpIdx]? = some g₂) (ht₂ : t₂ ∈ g₂.threads)
    (hgrpA₁ : a₁.group = info₁.grpIdx) (hgrpA₂ : a₂.group = info₂.grpIdx)
    (hocc₁ : S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁)
    (hocc₂ : S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂)
    (htGe₁ : t₁ ∈ ge₁.activeTids) (htGe₂ : t₂ ∈ ge₂.activeTids)
    (hp₁ : p₁ < a₁.parts) (hp₂ : p₂ < a₂.parts)
    (hne : (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂))
    (hsameIdx : sameIdx = true → i = j)
    (hio1 : info₁.hasInner = true → info₁.hasOuter = true)
    (hio2 : info₂.hasInner = true → info₂.hasOuter = true)
    (hshape₁ : iters₁ =
      if !info₁.hasOuter then []
      else if !info₁.hasInner then [(0, info₁.outerMod * j₁.toNat + r0₁)]
      else [(0, info₁.outerMod * j₁.toNat + r0₁), (1, info₁.innerMod * x₁ + r1₁)])
    (hshape₂ : iters₂ =
      if !info₂.hasOuter then []
      else if !info₂.hasInner then [(0, info₂.outerMod * j₂.toNat + r0₂)]
      else [(0, info₂.outerMod * j₂.toNat + r0₂), (1, info₂.innerMod * x₂ + r1₂)])
    (hprof₁ : ∀ z, evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some z → prof₁.Contains t₁ p₁ z)
    (hprof₂ : ∀ z, evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some z → prof₂.Contains t₂ p₂ z)
    (hchk : checkPairRule2D S.sync D.qMax gMetas anchors sameIdx xMax₁ xMax₂
      a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ rule = true)
    (hpfAll : checkPairRuleProxyFences2D S D.qMax gMetas anchors xMax₁ xMax₂
      a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) :
    S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
    ∀ addr₁ addr₂,
      evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
      evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
      (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
       DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
         (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  have hpfAux : a₁.async ≠ a₂.async →
      checkPairRuleProxyFences2DAux S D.qMax gMetas anchors xMax₁ xMax₂
        a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true := by
    intro hneA
    unfold checkPairRuleProxyFences2D at hpfAll
    have hbf : (a₁.async == a₂.async) = false := beq_eq_false_iff_ne.mpr hneA
    rw [hbf] at hpfAll; exact hpfAll
  have hj1nn : 0 ≤ j₁ := by
    have := hjBase.2.2.1; simp only [baseOuterDom2D, zero_mul, zero_add] at this; exact this
  have hj2nn : 0 ≤ j₂ := by
    have := hjBase.2.2.2.2.1; simp only [baseOuterDom2D, zero_mul, zero_add] at this; exact this
  have hxBox : (baseInnerDom2D xMax₁ xMax₂).Holds 1 (x₁ : ℤ) (x₂ : ℤ) := by
    simp only [baseInnerDom2D, LinDom3.Holds]; omega
  have hshapeLk : ∀ (info : AccessInfo2D) (r0 r1 : Nat) (jv : ℤ) (xv : Nat) (its : List (Nat × Nat)),
      (info.hasInner = true → info.hasOuter = true) →
      its = (if !info.hasOuter then [] else if !info.hasInner then [(0, info.outerMod * jv.toNat + r0)]
             else [(0, info.outerMod * jv.toNat + r0), (1, info.innerMod * xv + r1)]) →
      (if info.hasOuter then its.lookup 0 = some (info.outerMod * jv.toNat + r0) else its.lookup 0 = none) ∧
      (if info.hasInner then its.lookup 1 = some (info.innerMod * ((xv : ℤ).toNat) + r1) else its.lookup 1 = none) ∧
      (∀ d, d ≠ 0 → d ≠ 1 → its.lookup d = none) := by
    intro info r0 r1 jv xv its hio hs; subst hs
    cases ho : info.hasOuter <;> cases hi : info.hasInner
    · simp [List.lookup]
    · exact absurd (hio hi) (by rw [ho]; decide)
    · refine ⟨by simp [List.lookup], by simp [List.lookup], fun d hd0 _ => by simp [List.lookup, beq_false_of_ne hd0]⟩
    · refine ⟨by simp [List.lookup], by simp [List.lookup], fun d hd0 hd1 => by simp [List.lookup, beq_false_of_ne hd0, beq_false_of_ne hd1]⟩
  have hit₁ := hshapeLk info₁ r0₁ r1₁ j₁ x₁ iters₁ hio1 hshape₁
  have hit₂ := hshapeLk info₂ r0₂ r1₂ j₂ x₂ iters₂ hio2 hshape₂
  cases rule with
  | exactDisj skipSameTid skipSameTP sameTidPo =>
    unfold checkPairRule2D at hchk; dsimp only at hchk
    have hitEqS : (!info₁.hasOuter && !info₂.hasOuter && !info₁.hasInner && !info₂.hasInner) = true → iters₁ = iters₂ := by
      intro hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      rw [hshape₁, hshape₂, hc.1.1.1, hc.1.1.2]; rfl
    exact checkEqRule2D_sound hnoSym hdisj hD0 hjBase hxBox htmaps huniTop hatomsTop0
      hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
      hsameIdx hitEqS hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
      hit₁ hit₂ hprof₁ hprof₂ hchk (fun _ => rfl)
  | syncOneDir dir ch =>
    unfold checkPairRule2D at hchk; dsimp only at hchk
    exact Or.inl (checkChainForPair2D_sound hnoSym hdisj hD0 hjBase hxBox htmaps huniTop hatomsTop0
      hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
      hit₁ hit₂ hchk hpfAux)
  | loopSplit2D dLo dHi fwdCh bwdCh midRules =>
    unfold checkPairRule2D at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨ho1T, ho2T⟩, hdLe⟩, hbwd⟩, hfwd⟩, hmid⟩ := hchk
    by_cases hlt : j₂ ≤ j₁ + (dLo - 1)
    · set jBase0 := baseOuterDom2D D.qMax info₁ r0₁ info₂ r0₂
      let lo1CBwd := if jBase0.lo2Q == jBase0.lo1Q then max jBase0.lo1C (jBase0.lo2C - (dLo - 1)) else jBase0.lo1C
      have hjBwd : ({ jBase0 with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 } : LinDom3).Holds q j₁ j₂ := by
        obtain ⟨hq1, hqM, hlo1, hhi1, hlo2, _⟩ := hjBase
        refine ⟨hq1, hqM, ?_, hhi1, hlo2, by simp only [zero_mul, one_mul, zero_add]; exact hlt⟩
        simp only [lo1CBwd]
        split_ifs with hqEq
        · have hqEq' := beq_iff_eq.mp hqEq
          have hlo1' : jBase0.lo1Q * (q : ℤ) + jBase0.lo1C ≤ j₁ := hlo1
          have hlo2' : jBase0.lo2Q * (q : ℤ) + jBase0.lo2C ≤ j₂ := by
            have h0 : jBase0.lo2V1 = 0 := rfl; simpa [h0] using hlo2
          rw [hqEq'] at hlo2'; omega
        · exact hlo1
      exact Or.inl (checkChainForPair2D_sound hnoSym hdisj hD0 hjBwd hxBox htmaps huniTop hatomsTop0
        hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
        hit₁ hit₂ hbwd (fun hneA => by
          have hp := hpfAux hneA; unfold checkPairRuleProxyFences2DAux at hp; dsimp only at hp
          exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1))
    · by_cases hgt : j₁ + (dHi + 1) ≤ j₂
      · set jBase0 := baseOuterDom2D D.qMax info₁ r0₁ info₂ r0₂
        let hi1CFwd := if jBase0.hi2Q == jBase0.hi1Q then min jBase0.hi1C (jBase0.hi2C - (dHi + 1)) else jBase0.hi1C
        have hjFwd : ({ jBase0 with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 } : LinDom3).Holds q j₁ j₂ := by
          obtain ⟨hq1, hqM, hlo1, hhi1, _, hhi2⟩ := hjBase
          refine ⟨hq1, hqM, hlo1, ?_, by simp only [zero_mul, one_mul, zero_add]; exact hgt, hhi2⟩
          simp only [hi1CFwd]
          split_ifs with hqEq
          · have hqEq' := beq_iff_eq.mp hqEq
            have hhi1' : j₁ ≤ jBase0.hi1Q * (q : ℤ) + jBase0.hi1C := hhi1
            have hhi2' : j₂ ≤ jBase0.hi2Q * (q : ℤ) + jBase0.hi2C := by
              have h0 : jBase0.hi2V1 = 0 := rfl; simpa [h0] using hhi2
            rw [hqEq'] at hhi2'; omega
          · exact hhi1
        exact Or.inl (checkChainForPair2D_sound hnoSym hdisj hD0 hjFwd hxBox htmaps huniTop hatomsTop0
          hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ hj1nn hj2nn (Int.natCast_nonneg x₁) (Int.natCast_nonneg x₂)
          hit₁ hit₂ hfwd (fun hneA => by
            have hp := hpfAux hneA; unfold checkPairRuleProxyFences2DAux at hp; dsimp only at hp
            exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2))
      · set d : ℤ := j₂ - j₁
        have hdLo : dLo ≤ d := by omega
        have hdHi : d ≤ dHi := by omega
        set k := (d - dLo).toNat
        have hkLt : k < (dHi - dLo + 1).toNat := by omega
        have hkEq : dLo + (k : ℤ) = d := by omega
        have hkm := List.all_eq_true.mp hmid k (List.mem_range.mpr hkLt)
        rw [hkEq] at hkm
        cases hlu : midRules.lookup d with
        | none => rw [hlu] at hkm; simp at hkm
        | some orule =>
          rw [hlu] at hkm; dsimp only at hkm
          let pHi : ℤ × ℤ :=
            if (outerSuperHi2D info₁ r0₁).1 == (outerSuperHi2D info₂ r0₂).1
            then ((outerSuperHi2D info₁ r0₁).1, min (outerSuperHi2D info₁ r0₁).2 ((outerSuperHi2D info₂ r0₂).2 - d))
            else (outerSuperHi2D info₁ r0₁)
          let jEqD : LinDom3 :=
            { qMax := D.qMax, lo1Q := 0, lo1C := max 0 (-d),
              hi1Q := pHi.1, hi1C := pHi.2,
              lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
          have hjEqD : jEqD.Holds q j₁ j₂ := by
            obtain ⟨hq1, hqM, _, hhi1, _, hhi2⟩ := hjBase
            simp only [baseOuterDom2D, zero_mul, zero_add] at hhi1 hhi2
            refine ⟨hq1, hqM, by simp only [jEqD, zero_mul, zero_add]; omega, ?_,
              by simp only [jEqD, zero_mul, one_mul, zero_add]; omega,
              by simp only [jEqD, zero_mul, one_mul, zero_add]; omega⟩
            simp only [jEqD, pHi]
            split_ifs with hqEq
            · have hqEq' := beq_iff_eq.mp hqEq; dsimp only; rw [← hqEq'] at hhi2; omega
            · exact hhi1
          have houterEqS : decide ((info₁.outerMod == info₂.outerMod) = true ∧
              ((info₁.outerMod : ℤ) * d + ((r0₂ : ℤ) - (r0₁ : ℤ)) == 0) = true) = true →
              info₁.hasOuter = info₂.hasOuter ∧
              (info₁.hasOuter = true → info₁.outerMod * j₁.toNat + r0₁ = info₂.outerMod * j₂.toNat + r0₂) := by
            intro hc; simp only [decide_eq_true_eq, beq_iff_eq] at hc
            refine ⟨by rw [ho1T, ho2T], fun _ => ?_⟩
            have hto1 := Int.toNat_of_nonneg hj1nn; have hto2 := Int.toNat_of_nonneg hj2nn
            rw [← hc.1]; zify; rw [hto1, hto2]; linarith
          exact checkOuterEqRule2D_sound hnoSym hdisj hD0 hjEqD hx1Le hx2Le htmaps huniTop hatomsTop0
            hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
            hsameIdx hj1nn hj2nn hio1 hio2 hshape₁ hshape₂ houterEqS hprof₁ hprof₂ (by simpa [jEqD, pHi] using hkm)
            (fun hneA => by
              have hp := hpfAux hneA; unfold checkPairRuleProxyFences2DAux at hp; dsimp only at hp
              have hpm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 k (List.mem_range.mpr hkLt)
              rw [hkEq, hlu] at hpm
              simpa [jEqD, pHi] using hpm)
  | loopSplit2DMat dLo dHi fwdRule bwdRule midRules =>
    unfold checkPairRule2D at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨⟨ho1T, ho2T⟩, hdLe⟩, hbwd⟩, hfwd⟩, hmid⟩ := hchk
    by_cases hlt : j₂ ≤ j₁ + (dLo - 1)
    · set jBase0 := baseOuterDom2D D.qMax info₁ r0₁ info₂ r0₂
      let lo1CBwd := if jBase0.lo2Q == jBase0.lo1Q then max jBase0.lo1C (jBase0.lo2C - (dLo - 1)) else jBase0.lo1C
      have hjBwd : ({ jBase0 with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 } : LinDom3).Holds q j₁ j₂ := by
        obtain ⟨hq1, hqM, hlo1, hhi1, hlo2, _⟩ := hjBase
        refine ⟨hq1, hqM, ?_, hhi1, hlo2, by simp only [zero_mul, one_mul, zero_add]; exact hlt⟩
        simp only [lo1CBwd]
        split_ifs with hqEq
        · have hqEq' := beq_iff_eq.mp hqEq
          have hlo1' : jBase0.lo1Q * (q : ℤ) + jBase0.lo1C ≤ j₁ := hlo1
          have hlo2' : jBase0.lo2Q * (q : ℤ) + jBase0.lo2C ≤ j₂ := by
            have h0 : jBase0.lo2V1 = 0 := rfl; simpa [h0] using hlo2
          rw [hqEq'] at hlo2'; omega
        · exact hlo1
      exact checkOuterEqRule2D_sound hnoSym hdisj hD0 hjBwd hx1Le hx2Le htmaps huniTop hatomsTop0
        hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
        hsameIdx hj1nn hj2nn hio1 hio2 hshape₁ hshape₂ (fun h => by cases h) hprof₁ hprof₂ hbwd
        (fun hneA => by
          have hp := hpfAux hneA; unfold checkPairRuleProxyFences2DAux at hp; dsimp only at hp
          exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1)
    · by_cases hgt : j₁ + (dHi + 1) ≤ j₂
      · set jBase0 := baseOuterDom2D D.qMax info₁ r0₁ info₂ r0₂
        let hi1CFwd := if jBase0.hi2Q == jBase0.hi1Q then min jBase0.hi1C (jBase0.hi2C - (dHi + 1)) else jBase0.hi1C
        have hjFwd : ({ jBase0 with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 } : LinDom3).Holds q j₁ j₂ := by
          obtain ⟨hq1, hqM, hlo1, hhi1, _, hhi2⟩ := hjBase
          refine ⟨hq1, hqM, hlo1, ?_, by simp only [zero_mul, one_mul, zero_add]; exact hgt, hhi2⟩
          simp only [hi1CFwd]
          split_ifs with hqEq
          · have hqEq' := beq_iff_eq.mp hqEq
            have hhi1' : j₁ ≤ jBase0.hi1Q * (q : ℤ) + jBase0.hi1C := hhi1
            have hhi2' : j₂ ≤ jBase0.hi2Q * (q : ℤ) + jBase0.hi2C := by
              have h0 : jBase0.hi2V1 = 0 := rfl; simpa [h0] using hhi2
            rw [hqEq'] at hhi2'; omega
          · exact hhi1
        exact checkOuterEqRule2D_sound hnoSym hdisj hD0 hjFwd hx1Le hx2Le htmaps huniTop hatomsTop0
          hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
          hsameIdx hj1nn hj2nn hio1 hio2 hshape₁ hshape₂ (fun h => by cases h) hprof₁ hprof₂ hfwd
          (fun hneA => by
            have hp := hpfAux hneA; unfold checkPairRuleProxyFences2DAux at hp; dsimp only at hp
            exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).2)
      · set d : ℤ := j₂ - j₁
        have hdLo : dLo ≤ d := by omega
        have hdHi : d ≤ dHi := by omega
        set k := (d - dLo).toNat
        have hkLt : k < (dHi - dLo + 1).toNat := by omega
        have hkEq : dLo + (k : ℤ) = d := by omega
        have hkm := List.all_eq_true.mp hmid k (List.mem_range.mpr hkLt)
        rw [hkEq] at hkm
        cases hlu : midRules.lookup d with
        | none => rw [hlu] at hkm; simp at hkm
        | some orule =>
          rw [hlu] at hkm; dsimp only at hkm
          let pHi : ℤ × ℤ :=
            if (outerSuperHi2D info₁ r0₁).1 == (outerSuperHi2D info₂ r0₂).1
            then ((outerSuperHi2D info₁ r0₁).1, min (outerSuperHi2D info₁ r0₁).2 ((outerSuperHi2D info₂ r0₂).2 - d))
            else (outerSuperHi2D info₁ r0₁)
          let jEqD : LinDom3 :=
            { qMax := D.qMax, lo1Q := 0, lo1C := max 0 (-d),
              hi1Q := pHi.1, hi1C := pHi.2,
              lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
          have hjEqD : jEqD.Holds q j₁ j₂ := by
            obtain ⟨hq1, hqM, _, hhi1, _, hhi2⟩ := hjBase
            simp only [baseOuterDom2D, zero_mul, zero_add] at hhi1 hhi2
            refine ⟨hq1, hqM, by simp only [jEqD, zero_mul, zero_add]; omega, ?_,
              by simp only [jEqD, zero_mul, one_mul, zero_add]; omega,
              by simp only [jEqD, zero_mul, one_mul, zero_add]; omega⟩
            simp only [jEqD, pHi]
            split_ifs with hqEq
            · have hqEq' := beq_iff_eq.mp hqEq; dsimp only; rw [← hqEq'] at hhi2; omega
            · exact hhi1
          have houterEqS : decide ((info₁.outerMod == info₂.outerMod) = true ∧
              ((info₁.outerMod : ℤ) * d + ((r0₂ : ℤ) - (r0₁ : ℤ)) == 0) = true) = true →
              info₁.hasOuter = info₂.hasOuter ∧
              (info₁.hasOuter = true → info₁.outerMod * j₁.toNat + r0₁ = info₂.outerMod * j₂.toNat + r0₂) := by
            intro hc; simp only [decide_eq_true_eq, beq_iff_eq] at hc
            refine ⟨by rw [ho1T, ho2T], fun _ => ?_⟩
            have hto1 := Int.toNat_of_nonneg hj1nn; have hto2 := Int.toNat_of_nonneg hj2nn
            rw [← hc.1]; zify; rw [hto1, hto2]; linarith
          exact checkOuterEqRule2D_sound hnoSym hdisj hD0 hjEqD hx1Le hx2Le htmaps huniTop hatomsTop0
            hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
            hsameIdx hj1nn hj2nn hio1 hio2 hshape₁ hshape₂ houterEqS hprof₁ hprof₂ (by simpa [jEqD, pHi] using hkm)
            (fun hneA => by
              have hp := hpfAux hneA; unfold checkPairRuleProxyFences2DAux at hp; dsimp only at hp
              have hpm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 k (List.mem_range.mpr hkLt)
              rw [hkEq, hlu] at hpm
              simpa [jEqD, pHi] using hpm)
  | constOuterMatrix nj1 nj2 cells =>
    unfold checkPairRule2D at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hq1z, hq2z⟩, hc1Lt⟩, hc2Lt⟩, hmat⟩ := hchk
    have hj1Hi : j₁ ≤ (outerSuperHi2D info₁ r0₁).2 := by
      have := hjBase.2.2.2.1; simp only [baseOuterDom2D, hq1z, zero_mul, zero_add] at this; exact this
    have hj2Hi : j₂ ≤ (outerSuperHi2D info₂ r0₂).2 := by
      have := hjBase.2.2.2.2.2; simp only [baseOuterDom2D, hq2z, zero_mul, zero_add] at this; exact this
    have hto1 := Int.toNat_of_nonneg hj1nn; have hto2 := Int.toNat_of_nonneg hj2nn
    have hm1 := List.all_eq_true.mp hmat j₁.toNat (List.mem_range.mpr (by omega))
    have hm2 := List.all_eq_true.mp hm1 j₂.toNat (List.mem_range.mpr (by omega))
    have hnb : (decide ((outerSuperHi2D info₁ r0₁).2 < (j₁.toNat : ℤ)) ||
        decide ((outerSuperHi2D info₂ r0₂).2 < (j₂.toNat : ℤ))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hm2
    cases hfd : cells.find? (fun p => p.1 == j₁.toNat && p.2.1 == j₂.toNat) with
    | none => rw [hfd] at hm2; simp at hm2
    | some cell =>
      rcases cell with ⟨_, _, orule⟩
      rw [hfd] at hm2; dsimp only at hm2
      let jPt : LinDom3 :=
        { qMax := D.qMax, lo1C := (j₁.toNat : ℤ), hi1C := (j₁.toNat : ℤ),
          lo2C := (j₂.toNat : ℤ), hi2C := (j₂.toNat : ℤ) }
      have hjPt : jPt.Holds q j₁ j₂ := by
        refine ⟨hjBase.1, hjBase.2.1, ?_, ?_, ?_, ?_⟩ <;> simp only [jPt, zero_mul, zero_add, add_zero] <;> omega
      have houterEqS : ((!info₁.hasOuter && !info₂.hasOuter) ||
          (info₁.hasOuter && info₂.hasOuter && info₁.outerMod * j₁.toNat + r0₁ == info₂.outerMod * j₂.toNat + r0₂)) = true →
          info₁.hasOuter = info₂.hasOuter ∧
          (info₁.hasOuter = true → info₁.outerMod * j₁.toNat + r0₁ = info₂.outerMod * j₂.toNat + r0₂) := by
        intro hc; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        rcases hc with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, hk⟩
        · exact ⟨by rw [h1, h2], fun h => by rw [h1] at h; cases h⟩
        · exact ⟨by rw [h1, h2], fun _ => hk⟩
      exact checkOuterEqRule2D_sound hnoSym hdisj hD0 hjPt hx1Le hx2Le htmaps huniTop hatomsTop0
        hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hocc₁ hocc₂ htGe₁ htGe₂ hp₁ hp₂ hne
        hsameIdx hj1nn hj2nn hio1 hio2 hshape₁ hshape₂ houterEqS hprof₁ hprof₂ hm2
        (fun hneA => by
          have hp := hpfAux hneA; unfold checkPairRuleProxyFences2DAux at hp; dsimp only at hp
          have hp1 := List.all_eq_true.mp hp j₁.toNat (List.mem_range.mpr (by omega))
          have hp2 := List.all_eq_true.mp hp1 j₂.toNat (List.mem_range.mpr (by omega))
          simp only [hnb, Bool.false_eq_true, ↓reduceIte, hfd] at hp2
          exact hp2)

private theorem checkAllPairs2D_lookup
    {S : DrfSummary} {qMax : ℤ} {gMetas : List GroupLoopMeta2D} {anchors : ChunkTable2D Anchor2D}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry} {rlTr : ChunkTable2D PairRule2D}
    {infos : Array AccessInfo2D} {rulesByI : Array (List Nat)}
    (hall : checkAllPairs2D S qMax gMetas anchors gdTr adTr rlTr infos rulesByI = true)
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessInfo2D}
    {ge₁ ge₂ : GuardEntry} {r0₁ r1₁ r0₂ r1₂ xMax₁ xMax₂ ai₁ ai₂ : Nat}
    {bb₁ bb₂ : ℤ × ℤ} {ae₁ ae₂ : ModAddrEntry}
    (hiLt : i < S.sharedAccesses.length) (hjLt : j < S.sharedAccesses.length) (hij : i ≤ j)
    (ha₁ : S.sharedAccesses[i]? = some a₁) (ha₂ : S.sharedAccesses[j]? = some a₂)
    (hinf₁ : infos[i]? = some info₁) (hinf₂ : infos[j]? = some info₂)
    (hge₁ : ChunkTable2D.get gdTr info₁.guardIdx = some ge₁)
    (hge₂ : ChunkTable2D.get gdTr info₂.guardIdx = some ge₂)
    (hne₁ : ge₁.activeTids.isEmpty = false) (hne₂ : ge₂.activeTids.isEmpty = false)
    (hwr : a₁.write = true ∨ a₂.write = true)
    (hr0₁ : r0₁ < info₁.outerMod) (hr1₁ : r1₁ < info₁.innerMod)
    (hr0₂ : r0₂ < info₂.outerMod) (hr1₂ : r1₂ < info₂.innerMod)
    (hxm₁ : innerSuperMax2D info₁ r1₁ = some xMax₁) (hxm₂ : innerSuperMax2D info₂ r1₂ = some xMax₂)
    (hd₁ : isOuterPhaseDead2D qMax info₁ r0₁ = false) (hd₂ : isOuterPhaseDead2D qMax info₂ r0₂ = false)
    (hai₁ : info₁.addrIdxs[r0₁ * info₁.innerMod + r1₁]? = some ai₁)
    (hbb₁ : info₁.bboxes[r0₁ * info₁.innerMod + r1₁]? = some bb₁)
    (hae₁ : ChunkTable2D.get adTr ai₁ = some ae₁)
    (hai₂ : info₂.addrIdxs[r0₂ * info₂.innerMod + r1₂]? = some ai₂)
    (hbb₂ : info₂.bboxes[r0₂ * info₂.innerMod + r1₂]? = some bb₂)
    (hae₂ : ChunkTable2D.get adTr ai₂ = some ae₂) :
    checkBboxDisjoint bb₁ bb₂ = true ∨
    (∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true) ∨
    (∃ rule, checkPairRule2D S.sync qMax gMetas anchors (i == j) xMax₁ xMax₂
      a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof rule = true ∧
      checkPairRuleProxyFences2D S qMax gMetas anchors xMax₁ xMax₂
        a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) ∨
    (i = j ∧ ∃ rule, checkPairRule2D S.sync qMax gMetas anchors true xMax₂ xMax₁
      a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof rule = true ∧
      checkPairRuleProxyFences2D S qMax gMetas anchors xMax₂ xMax₁
        a₂ info₂ r0₂ r1₂ a₁ info₁ r0₁ r1₁ rule = true) := by
  unfold checkAllPairs2D at hall
  cases hcol : collectPhaseItems2DAux qMax gdTr adTr 0 S.sharedAccesses infos.toList rulesByI.toList [] with
  | none => rw [hcol] at hall; cases hall
  | some items =>
    rw [hcol] at hall; dsimp only at hall
    rw [forcePhases2DK_eq] at hall; simp only [List.reverse_nil, List.nil_append] at hall
    have hinfList₁ : infos.toList[i]? = some info₁ := by simpa [Array.getElem?_toList] using hinf₁
    have hinfList₂ : infos.toList[j]? = some info₂ := by simpa [Array.getElem?_toList] using hinf₂
    obtain ⟨bkt₁, hmem₁⟩ := collectPhaseItems2DAux_get hcol (Nat.zero_le i) (by simpa using ha₁) (by simpa using hinfList₁)
      hge₁ hne₁ hr0₁ hr1₁ hd₁ hxm₁ hai₁ hbb₁ hae₁
    obtain ⟨bkt₂, hmem₂⟩ := collectPhaseItems2DAux_get hcol (Nat.zero_le j) (by simpa using ha₂) (by simpa using hinfList₂)
      hge₂ hne₂ hr0₂ hr1₂ hd₂ hxm₂ hai₂ hbb₂ hae₂
    set e₁ : PhaseItem2D :=
      { idx := i, r0 := r0₁, r1 := r1₁, slot := r0₁ * info₁.innerMod + r1₁, xMax := xMax₁,
        a := a₁, info := info₁, ge := ge₁, prof := ae₁.prof, bbLo := bb₁.1, bbHi := bb₁.2, bucket := bkt₁,
        mask? := optSlotMask2D info₁.needMask a₁.bytes bb₁.1 ae₁.prof }
    set e₂ : PhaseItem2D :=
      { idx := j, r0 := r0₂, r1 := r1₂, slot := r0₂ * info₂.innerMod + r1₂, xMax := xMax₂,
        a := a₂, info := info₂, ge := ge₂, prof := ae₂.prof, bbLo := bb₂.1, bbHi := bb₂.2, bucket := bkt₂,
        mask? := optSlotMask2D info₂.needMask a₂.bytes bb₂.1 ae₂.prof }
    have hs₁ : e₁ ∈ sortPhases2DAux 15 items := mem_sortPhases2DAux 15 items hmem₁
    have hs₂ : e₂ ∈ sortPhases2DAux 15 items := mem_sortPhases2DAux 15 items hmem₂
    have hwr₁ : (a₁.write || a₂.write) = true := by rcases hwr with h | h <;> simp [h]
    have hwr₂ : (a₂.write || a₁.write) = true := by rcases hwr with h | h <;> simp [h]
    have hMaskFwd : checkPrecomputedMaskDisj2D e₁ e₂ = true →
        ∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true := by
      intro hm
      unfold checkPrecomputedMaskDisj2D at hm; dsimp only [e₁, e₂] at hm
      cases hm1 : optSlotMask2D info₁.needMask a₁.bytes bb₁.1 ae₁.prof with
      | none => rw [hm1] at hm; cases hm
      | some bm1 =>
        rcases bm1 with ⟨b₁, m₁⟩
        cases hm2 : optSlotMask2D info₂.needMask a₂.bytes bb₂.1 ae₂.prof with
        | none => rw [hm1, hm2] at hm; cases hm
        | some bm2 =>
          rcases bm2 with ⟨b₂, m₂⟩
          rw [hm1, hm2] at hm; simp only [Bool.and_eq_true] at hm
          exact ⟨b₁, checkProfilesDisjointFast2D_of_precompute (optSlotMask2D_sound hm1) (optSlotMask2D_sound hm2) hm.1.1 hm.1.2 hm.2⟩
    have hMaskRev : checkPrecomputedMaskDisj2D e₂ e₁ = true →
        ∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true := by
      intro hm
      unfold checkPrecomputedMaskDisj2D at hm; dsimp only [e₁, e₂] at hm
      cases hm2 : optSlotMask2D info₂.needMask a₂.bytes bb₂.1 ae₂.prof with
      | none => rw [hm2] at hm; cases hm
      | some bm2 =>
        rcases bm2 with ⟨b₂, m₂⟩
        cases hm1 : optSlotMask2D info₁.needMask a₁.bytes bb₁.1 ae₁.prof with
        | none => rw [hm2, hm1] at hm; cases hm
        | some bm1 =>
          rcases bm1 with ⟨b₁, m₁⟩
          rw [hm2, hm1] at hm; simp only [Bool.and_eq_true] at hm
          have hbe' : Nat.beq a₁.bytes a₂.bytes = true := Nat.beq_eq.mpr (Nat.eq_of_beq_eq_true hm.1.1).symm
          have hbb' : Nat.beq b₁ b₂ = true := Nat.beq_eq.mpr (Nat.eq_of_beq_eq_true hm.1.2).symm
          have hland' : Nat.beq (Nat.land m₁ m₂) 0 = true := by
            have h0 := Nat.eq_of_beq_eq_true hm.2
            have hcomm : Nat.land m₁ m₂ = Nat.land m₂ m₁ := Nat.and_comm m₁ m₂
            rw [hcomm, h0]; rfl
          exact ⟨b₁, checkProfilesDisjointFast2D_of_precompute (optSlotMask2D_sound hm1) (optSlotMask2D_sound hm2) hbe' hbb' hland'⟩
    have hFromFwd : checkOnePhasePair2D S qMax gMetas anchors rlTr e₁ e₂ = true →
        checkBboxDisjoint bb₁ bb₂ = true ∨
        (∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true) ∨
        (∃ rule, checkPairRule2D S.sync qMax gMetas anchors (i == j) xMax₁ xMax₂
          a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof rule = true ∧
          checkPairRuleProxyFences2D S qMax gMetas anchors xMax₁ xMax₂
            a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) := by
      intro hp
      unfold checkOnePhasePair2D at hp; dsimp only [e₁, e₂] at hp
      rw [hwr₁] at hp; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      by_cases hbbD : checkBboxDisjoint bb₁ bb₂ = true
      · exact Or.inl hbbD
      · have hbbD' : checkBboxDisjoint (bb₁.1, bb₁.2) (bb₂.1, bb₂.2) = false := by
          cases h : checkBboxDisjoint (bb₁.1, bb₁.2) (bb₂.1, bb₂.2); rfl; exact absurd h hbbD
        rw [hbbD'] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
        by_cases hmd : checkPrecomputedMaskDisj2D e₁ e₂ = true
        · exact Or.inr (Or.inl (hMaskFwd hmd))
        · have hmdF : checkPrecomputedMaskDisj2D e₁ e₂ = false := Bool.eq_false_iff.mpr hmd
          rw [show checkPrecomputedMaskDisj2D
              { idx := i, r0 := r0₁, r1 := r1₁, slot := r0₁ * info₁.innerMod + r1₁, xMax := xMax₁,
                a := a₁, info := info₁, ge := ge₁, prof := ae₁.prof, bbLo := bb₁.1, bbHi := bb₁.2,
                bucket := bkt₁, mask? := optSlotMask2D info₁.needMask a₁.bytes bb₁.1 ae₁.prof }
              { idx := j, r0 := r0₂, r1 := r1₂, slot := r0₂ * info₂.innerMod + r1₂, xMax := xMax₂,
                a := a₂, info := info₂, ge := ge₂, prof := ae₂.prof, bbLo := bb₂.1, bbHi := bb₂.2,
                bucket := bkt₂, mask? := optSlotMask2D info₂.needMask a₂.bytes bb₂.1 ae₂.prof } = false from hmdF] at hp
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          rw [if_pos (Nat.ble_eq.mpr hij)] at hp; dsimp only at hp
          cases hfd : bkt₁.find? (fun code => code % (32 * 32 * 4096) ==
              r0₁ * info₁.innerMod + r1₁ + 32 * (r0₂ * info₂.innerMod + r1₂ + 32 * j)) with
          | none => rw [hfd] at hp; cases hp
          | some code =>
            rw [hfd] at hp; dsimp only at hp
            cases hrl : ChunkTable2D.get rlTr (code / (32 * 32 * 4096)) with
            | none => rw [hrl] at hp; cases hp
            | some rule => rw [hrl] at hp; exact Or.inr (Or.inr ⟨rule, Bool.and_eq_true_iff.mp hp⟩)
    rcases checkSweepOuter2D_pair hall hs₁ hs₂ with hbbD | hpFwd | hpRev
    · exact Or.inl (by simpa [e₁, e₂] using hbbD)
    · rcases hFromFwd hpFwd with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    · by_cases hmdR : checkPrecomputedMaskDisj2D e₂ e₁ = true
      · exact Or.inr (Or.inl (hMaskRev hmdR))
      · have hmdRF : checkPrecomputedMaskDisj2D e₂ e₁ = false := Bool.eq_false_iff.mpr hmdR
        by_cases hlt : i < j
        · have hbleF : Nat.ble j i = false := by
            cases h : Nat.ble j i; rfl; exact absurd (Nat.ble_eq.mp h) (by omega)
          unfold checkOnePhasePair2D at hpRev; rw [hmdRF] at hpRev; dsimp only [e₁, e₂] at hpRev
          rw [hwr₂] at hpRev; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpRev
          by_cases hbbD : checkBboxDisjoint (bb₂.1, bb₂.2) (bb₁.1, bb₁.2) = true
          · left
            unfold checkBboxDisjoint at hbbD ⊢
            exact decide_eq_true_eq.mpr (decide_eq_true_eq.mp hbbD).symm
          · rw [if_neg hbbD] at hpRev
            rw [hbleF] at hpRev; simp only [Bool.false_eq_true, ↓reduceIte] at hpRev
            cases hfd : bkt₁.find? (fun code => code % (32 * 32 * 4096) ==
                r0₁ * info₁.innerMod + r1₁ + 32 * (r0₂ * info₂.innerMod + r1₂ + 32 * j)) with
            | none => rw [hfd] at hpRev; cases hpRev
            | some code =>
              rw [hfd] at hpRev; dsimp only at hpRev
              cases hrl : ChunkTable2D.get rlTr (code / (32 * 32 * 4096)) with
              | none => rw [hrl] at hpRev; cases hpRev
              | some rule => rw [hrl] at hpRev; exact Or.inr (Or.inr (Or.inl ⟨rule, Bool.and_eq_true_iff.mp hpRev⟩))
        · have hijEq : i = j := by omega
          unfold checkOnePhasePair2D at hpRev; rw [hmdRF] at hpRev; dsimp only [e₁, e₂] at hpRev
          rw [hwr₂] at hpRev; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpRev
          by_cases hbbD : checkBboxDisjoint (bb₂.1, bb₂.2) (bb₁.1, bb₁.2) = true
          · left
            unfold checkBboxDisjoint at hbbD ⊢
            exact decide_eq_true_eq.mpr (decide_eq_true_eq.mp hbbD).symm
          · rw [if_neg hbbD] at hpRev
            rw [if_pos (Nat.ble_eq.mpr (by omega))] at hpRev; dsimp only at hpRev
            cases hfd : bkt₂.find? (fun code => code % (32 * 32 * 4096) ==
                r0₂ * info₂.innerMod + r1₂ + 32 * (r0₁ * info₁.innerMod + r1₁ + 32 * i)) with
            | none => rw [hfd] at hpRev; cases hpRev
            | some code =>
              rw [hfd] at hpRev; dsimp only at hpRev
              cases hrl : ChunkTable2D.get rlTr (code / (32 * 32 * 4096)) with
              | none => rw [hrl] at hpRev; cases hpRev
              | some rule =>
                rw [hrl] at hpRev
                have hbeqT : (j == i) = true := beq_iff_eq.mpr hijEq.symm
                rw [hbeqT] at hpRev
                exact Or.inr (Or.inr (Or.inr ⟨hijEq, rule, Bool.and_eq_true_iff.mp hpRev⟩))

set_option maxHeartbeats 800000 in
/-- Core per-case 2D DRF soundness theorem parameterized by any sound pair-lookup witness `hPairLookup`. -/
private theorem trackedSharedDRF_of_case2D_parts
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {baseAtoms : List (SymTerm × SymVal)} {sharedTop sharedLoop : List SymTerm}
    {fuel : Nat}
    {gMetas : List GroupLoopMeta2D} {anchors : Array Anchor2D}
    {caseDag : SymDag} {caseOverrides : List (Nat × ℤ)}
    {modKeys : Array (IterModBind × IterModBind)}
    {guardSpecs : Array GuardSpec} {addrSpecs : Array ModAddrSpec}
    {accessInfos : Array AccessInfo2D}
    {deadSlotGuardIdxs : Array (Array (Option Nat))}
    {atomsTop : List (SymTerm × SymVal)}
    {guardTable : Array GuardEntry} {addrTable : Array ModAddrEntry}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat}
    (hnoSym : checkNoSymGroups S.sync = true)
    (hdisj : checkGroupsDisjoint S.sync = true)
    (hext : extendAtoms D tmapVals none fuel baseAtoms sharedTop = some atomsTop)
    (hbuild : buildCaseModGuardsAndAddrs caseDag (extractConstAtoms atomsTop) caseOverrides tmapVals S.ntid
      guardSpecs modKeys addrSpecs = some (guardTable, addrTable))
    (huniTop : atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) = true)
    (hgmChk : ((List.range S.sync.groups.length).all fun gi =>
      match S.sync.groups[gi]?, gMetas[gi]? with
      | some g, some gm => checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm
      | _, _ => false) = true)
    (hancChk : checkAnchorsCached2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas anchors.toList [] = true)
    (hwrAnc : checkWaitRoundAnchors2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas anchors.toList = true)
    (hinfChk : checkAccessInfosList2D S.sync D tmapVals atomsTop fuel (mkSimdConsts S.ntid)
      (ChunkTable2D.ofList guardTable.toList) (ChunkTable2D.ofList addrTable.toList)
      S.sharedAccesses accessInfos.toList deadSlotGuardIdxs.toList = true)
    (hPairLookup :
      let gdTr := ChunkTable2D.ofList guardTable.toList
      let adTr := ChunkTable2D.ofList addrTable.toList
      let ancTr := ChunkTable2D.ofList anchors.toList
      ∀ {i j : Nat} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessInfo2D}
        {ge₁ ge₂ : GuardEntry} {r0₁ r1₁ r0₂ r1₂ xMax₁ xMax₂ ai₁ ai₂ : Nat}
        {bb₁ bb₂ : ℤ × ℤ} {ae₁ ae₂ : ModAddrEntry},
        i < S.sharedAccesses.length → j < S.sharedAccesses.length → i ≤ j →
        S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
        accessInfos[i]? = some info₁ → accessInfos[j]? = some info₂ →
        ChunkTable2D.get gdTr info₁.guardIdx = some ge₁ →
        ChunkTable2D.get gdTr info₂.guardIdx = some ge₂ →
        ge₁.activeTids.isEmpty = false → ge₂.activeTids.isEmpty = false →
        (a₁.write = true ∨ a₂.write = true) →
        r0₁ < info₁.outerMod → r1₁ < info₁.innerMod →
        r0₂ < info₂.outerMod → r1₂ < info₂.innerMod →
        innerSuperMax2D info₁ r1₁ = some xMax₁ → innerSuperMax2D info₂ r1₂ = some xMax₂ →
        isOuterPhaseDead2D D.qMax info₁ r0₁ = false → isOuterPhaseDead2D D.qMax info₂ r0₂ = false →
        deadSlotAt2D ((deadSlotGuardIdxs[i]?).getD #[]) (r0₁ * info₁.innerMod + r1₁) = none →
        deadSlotAt2D ((deadSlotGuardIdxs[j]?).getD #[]) (r0₂ * info₂.innerMod + r1₂) = none →
        info₁.addrIdxs[r0₁ * info₁.innerMod + r1₁]? = some ai₁ →
        info₁.bboxes[r0₁ * info₁.innerMod + r1₁]? = some bb₁ →
        ChunkTable2D.get adTr ai₁ = some ae₁ →
        info₂.addrIdxs[r0₂ * info₂.innerMod + r1₂]? = some ai₂ →
        info₂.bboxes[r0₂ * info₂.innerMod + r1₂]? = some bb₂ →
        ChunkTable2D.get adTr ai₂ = some ae₂ →
        checkBboxDisjoint bb₁ bb₂ = true ∨
        (∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true) ∨
        (∃ rule, checkPairRule2D S.sync D.qMax gMetas ancTr (i == j) xMax₁ xMax₂
          a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof rule = true ∧
          checkPairRuleProxyFences2D S D.qMax gMetas ancTr xMax₁ xMax₂
            a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) ∨
        (∃ (_ : i = j) (rule : PairRule2D), checkPairRule2D S.sync D.qMax gMetas ancTr (j == i) xMax₂ xMax₁
          a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof rule = true ∧
          checkPairRuleProxyFences2D S D.qMax gMetas ancTr xMax₂ xMax₁
            a₂ info₂ r0₂ r1₂ a₁ info₁ r0₁ r1₁ rule = true))
    (hD0 : D.Holds 0 q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hbase : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 baseAtoms)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
      set constAtoms := extractConstAtoms atomsTop
      have hatomsTop0 : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 atomsTop :=
        extendAtoms_sound hD0 (by simp [cutThreadEnv, withCutVal, threadEnv]) (fun _ h => by cases h)
          htmaps sharedTop baseAtoms atomsTop hbase hext
      have hconstCut : ∀ (t : Nat), ConstAtomsSound (cutThreadEnv cuts L cid t) M₀ constAtoms := by
        intro t p hp
        have h1 : ConstAtomsSound (accessValEnv cuts L cid t 0 []) M₀ constAtoms :=
          constAtomsSound_of_atomsSound hatomsTop0
        obtain ⟨⟨tm, v⟩, _, hfm⟩ := List.mem_filterMap.mp hp
        dsimp only at hfm
        split_ifs at hfm with hcta
        cases hc : v.asConst? with
        | none => rw [hc] at hfm; cases hfm
        | some c =>
          rw [hc] at hfm; simp only [Option.map_some, Option.some.injEq] at hfm
          have hni : guardNoIterPart tm = true := by
            clear * - hcta
            induction tm with
            | const _ => rfl
            | unknown => rfl
            | var v => cases v <;> simp [isCtaConstAddrTerm, guardNoIterPart] at hcta ⊢
            | app1 _ a ih => exact ih hcta
            | app2 _ a b iha ihb =>
              simp only [isCtaConstAddrTerm, Bool.and_eq_true] at hcta
              simp [guardNoIterPart, hcta.1.1, iha hcta.1.2, ihb hcta.2]
            | app3 _ c a b ihc iha ihb =>
              simp only [isCtaConstAddrTerm, Bool.and_eq_true] at hcta
              simp [guardNoIterPart, hcta.1.1.1, ihc hcta.1.1.2, iha hcta.1.2, ihb hcta.2]
          have hev := h1 p hp
          subst hfm
          unfold evalInt at hev ⊢
          rwa [evalVal_accessValEnv_of_guardNoIterPart hni] at hev
      have hconstAcc : ∀ (t p : Nat) (iters : List (Nat × Nat)),
          ConstAtomsSound (fun v => match v with | .accessPart => some (.int (p : ℤ)) | _ => iterListEnv (cutThreadEnv cuts L cid t) iters v) M₀ constAtoms := by
        intro t p iters
        rw [accessValEnv_eq_iterList]
        exact constAtomsSound_of_atomsSound hatomsTop0
      have hgaS := buildCaseModGuardsAndAddrs_sound hbuild
        (env := fun t => cutThreadEnv cuts L cid t) (M₀ := M₀)
        (fun t _ => hconstCut t)
        (fun t _ p iters => hconstAcc t p iters)
        (fun _ _ => rfl)
        (fun pm hpm _ _ => htmaps pm hpm)
      set gdTr := ChunkTable2D.ofList guardTable.toList
      set adTr := ChunkTable2D.ofList addrTable.toList
      set ancTr := ChunkTable2D.ofList anchors.toList
      have hgmAll : ∀ (gi : Nat) g gm, S.sync.groups[gi]? = some g → gMetas[gi]? = some gm →
          checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm = true := by
        intro gi g gm hg hgm
        have hlt : gi < S.sync.groups.length := (List.getElem?_eq_some_iff.mp hg).1
        have h1 := List.all_eq_true.mp hgmChk gi (List.mem_range.mpr hlt)
        rw [hg, hgm] at h1; exact h1
      have hancAll : ∀ (id : Nat) a, ChunkTable2D.get ancTr id = some a →
          checkAnchor2D S.sync D tmapVals atomsTop sharedLoop fuel gMetas a = true := by
        intro id a ha
        rw [ChunkTable2D.get_ofList] at ha
        exact checkAnchorsCached2D_sound (fun _ hp => by cases hp) hancChk a (List.mem_of_getElem? ha)
      have hRP : ∀ (id : Nat) (a : Anchor2D), ChunkTable2D.get ancTr id = some a →
          a.isWait = true → a.isCopy = false → a.wgId? = none →
          (a.objId % 5 = 1 ∨ a.objId % 5 = 4) →
          ∀ (g : SyncGroupSummary) (t : Nat), S.sync.groups[a.grpIdx]? = some g → t ∈ g.threads →
            ∀ (ht : t < S.sync.numSyncThreads L cid M₀ cuts),
              (S.sync.syncModel L cid M₀ cuts).RoundPrev (S.sync.syncPlan L cid M₀ cuts) a.objId ⟨t, ht⟩ := by
        intro id a ha hwait hnc hwg hmod g t hg htMem htNum
        rw [ChunkTable2D.get_ofList] at ha
        have hmem := collectWaitRoundIds2D_mem anchors.toList [] (a.grpIdx, a.objId)
          (Or.inr ⟨a, List.mem_of_getElem? ha, hwait, hnc, hwg, hmod, rfl⟩)
        have hall := List.all_eq_true.mp hwrAnc (a.grpIdx, a.objId) hmem
        dsimp only at hall
        rw [hg] at hall
        cases hgm : gMetas[a.grpIdx]? with
        | none => rw [hgm] at hall; cases hall
        | some gm =>
          rw [hgm] at hall
          exact checkGroupRoundPrev2D_sound hnoSym hdisj hD0 htmaps huniTop hatomsTop0
            hg (hgmAll a.grpIdx g gm hg hgm) hmod hall htMem htNum
      -- Extract all properties of one active shared occurrence `(idx, a, t, p, iters)`
      have extractOcc : ∀ (idx : Nat) (a : SharedAccessSummary) (t p : Nat) (iters : List (Nat × Nat)),
          idx < S.sharedAccesses.length → S.sharedAccesses[idx]? = some a →
          S.ActiveSharedOcc L cid M₀ cuts a t p iters →
          ∃ (info : AccessInfo2D) (ge : GuardEntry) (g : SyncGroupSummary)
            (r0 r1 xMax x ai : Nat) (jVal : ℤ) (bb : ℤ × ℤ) (ae : ModAddrEntry),
            accessInfos[idx]? = some info ∧
            ChunkTable2D.get gdTr info.guardIdx = some ge ∧
            t ∈ ge.activeTids ∧ ge.activeTids.isEmpty = false ∧
            S.sync.groups[info.grpIdx]? = some g ∧ t ∈ g.threads ∧ a.group = info.grpIdx ∧
            (info.hasInner = true → info.hasOuter = true) ∧
            r0 < info.outerMod ∧ r1 < info.innerMod ∧
            isOuterPhaseDead2D D.qMax info r0 = false ∧
            innerSuperMax2D info r1 = some xMax ∧
            0 ≤ jVal ∧ jVal ≤ (outerSuperHi2D info r0).1 * (q : ℤ) + (outerSuperHi2D info r0).2 ∧
            x ≤ xMax ∧
            iters = (if !info.hasOuter then []
                     else if !info.hasInner then [(0, info.outerMod * jVal.toNat + r0)]
                     else [(0, info.outerMod * jVal.toNat + r0), (1, info.innerMod * x + r1)]) ∧
            deadSlotAt2D ((deadSlotGuardIdxs[idx]?).getD #[]) (r0 * info.innerMod + r1) = none ∧
            info.addrIdxs[r0 * info.innerMod + r1]? = some ai ∧
            info.bboxes[r0 * info.innerMod + r1]? = some bb ∧
            ChunkTable2D.get adTr ai = some ae ∧
            ae.prof.BboxValid a.bytes bb ∧
            (∀ z, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some z → ae.prof.Contains t p z) := by
        intro idx a t p iters hidx ha hact
        obtain ⟨htLt, hpLt, hvi, hgd⟩ := hact
        obtain ⟨info0, hinfList, hinfC0⟩ := checkAccessInfosList2D_getElem S.sharedAccesses accessInfos.toList idx a hinfChk ha
        cases hinfG : accessInfos[idx]? with
        | none =>
          have : accessInfos[idx]? = some info0 := by simpa [Array.getElem?_toList] using hinfList
          rw [hinfG] at this; cases this
        | some info =>
          have hinfC : checkAccessInfo2D S.sync D tmapVals atomsTop fuel (mkSimdConsts S.ntid) gdTr adTr a info
              ((deadSlotGuardIdxs[idx]?).getD #[]) = true := by
            have : accessInfos[idx]? = some info0 := by simpa [Array.getElem?_toList] using hinfList
            rw [hinfG] at this; injection this with heq; subst heq
            simpa [Array.getElem?_toList] using hinfC0
          unfold checkAccessInfo2D at hinfC
          simp only [Bool.and_eq_true, beq_iff_eq] at hinfC
          obtain ⟨hgrpEq, hinfB⟩ := hinfC
          cases hgeG : ChunkTable2D.get gdTr info.guardIdx with
          | none => rw [hgeG] at hinfB; simp at hinfB
          | some ge =>
            cases hgG : S.sync.groups[info.grpIdx]? with
            | none => rw [hgeG, hgG] at hinfB; simp at hinfB
            | some g =>
              rw [hgeG, hgG] at hinfB; dsimp only at hinfB
              obtain ⟨hgdPair, hinfRest⟩ := Bool.and_eq_true_iff.mp hinfB
              obtain ⟨hgdNI, hgdImp⟩ := Bool.and_eq_true_iff.mp hgdPair
              have hgeArr : guardTable[info.guardIdx]? = some ge := by
                have := ChunkTable2D.get_ofList guardTable.toList info.guardIdx
                rw [this, Array.getElem?_toList] at hgeG; exact hgeG
              have hgdEval : evalInt (cutThreadEnv cuts L cid t) M₀ ge.guard = some 1 := by
                unfold HoldsIn at hgd
                have h1 := evalVal_one_of_termNoneUnder hgdImp hgd
                rw [evalVal_accessValEnv_of_guardNoIterPart hgdNI] at h1
                unfold evalInt; rw [h1]
              have htMemGe : t ∈ ge.activeTids := hgaS.1 info.guardIdx ge hgeArr t htLt hgdEval
              have hgeNE : ge.activeTids.isEmpty = false := by
                cases h : ge.activeTids with
                | nil => rw [h] at htMemGe; cases htMemGe
                | cons _ _ => rfl
              simp only [hgeNE, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hinfRest
              obtain ⟨⟨⟨⟨⟨hgeInG, hoModPos⟩, hiModPos⟩, _⟩, hitChk⟩, hslots⟩ := hinfRest
              have htMemG : t ∈ g.threads := fastSubset2D_sound hgeInG t htMemGe
              -- Extract `(r0, r1, xMax, x, jVal)` and canonical `iters` from `ValidIters` + `hitChk`
              have hiterExtract :
                  (info.hasInner = true → info.hasOuter = true) ∧
                  ∃ r0 r1 xMax x jVal,
                    r0 < info.outerMod ∧ r1 < info.innerMod ∧
                    isOuterPhaseDead2D D.qMax info r0 = false ∧
                    innerSuperMax2D info r1 = some xMax ∧
                    0 ≤ jVal ∧ jVal ≤ (outerSuperHi2D info r0).1 * (q : ℤ) + (outerSuperHi2D info r0).2 ∧
                    x ≤ xMax ∧
                    iters = (if !info.hasOuter then []
                             else if !info.hasInner then [(0, info.outerMod * jVal.toNat + r0)]
                             else [(0, info.outerMod * jVal.toNat + r0), (1, info.innerMod * x + r1)]) := by
                have hatT := atomsSound_lift_ctaUniform_2d huniTop hatomsTop0 t 0 []
                have hnil : iterListEnv (cutThreadEnv cuts L cid t) [] = cutThreadEnv cuts L cid t := by
                  funext v; cases v <;> rfl
                cases ho : info.hasOuter with
                | false =>
                  cases hi : info.hasInner with
                  | true => rw [ho, hi] at hitChk; simp at hitChk
                  | false =>
                    cases hait : a.iters with
                    | cons _ _ => rw [ho, hi, hait] at hitChk; simp at hitChk
                    | nil =>
                      have hvi0 : iters = [] := by
                        have hmap := hvi.1; rw [hait] at hmap
                        cases iters with | nil => rfl | cons _ _ => simp at hmap
                      refine ⟨(fun h => by cases h), 0, 0, 0, 0, 0, hoModPos, hiModPos,
                        (by simp [isOuterPhaseDead2D, ho]), (by simp [innerSuperMax2D, hi]),
                        le_refl 0, (by simp [outerSuperHi2D, ho]), le_refl 0, (by simp [hvi0])⟩
                | true =>
                  cases hi : info.hasInner with
                  | false =>
                    cases hait : a.iters with
                    | nil => rw [ho, hi, hait] at hitChk; simp at hitChk
                    | cons p0 rest =>
                      cases rest with
                      | cons _ _ => rw [ho, hi, hait] at hitChk; simp at hitChk
                      | nil =>
                        rcases p0 with ⟨d0, tr0⟩
                        cases d0 with
                        | succ _ => rw [ho, hi, hait] at hitChk; simp at hitChk
                        | zero =>
                          rw [ho, hi, hait] at hitChk
                          obtain ⟨h01, htr0B⟩ := Bool.and_eq_true_iff.mp hitChk
                          obtain ⟨htr0NI, hdivB⟩ := Bool.and_eq_true_iff.mp h01
                          have hdiv : info.outerTripsQ % (info.outerMod : ℤ) = 0 := decide_eq_true_eq.mp hdivB
                          cases hv0 : evalSymVal D tmapVals none atomsTop fuel tr0 with
                          | none => rw [hv0] at htr0B; simp at htr0B
                          | some v0 =>
                            cases v0 with
                            | aff e0 =>
                              rw [hv0] at htr0B; simp only [Bool.and_eq_true, beq_iff_eq] at htr0B
                              obtain ⟨⟨⟨heX, heJ⟩, heQ⟩, heC⟩ := htr0B
                              obtain ⟨z0, hz0Ev, hz0M⟩ := evalSymVal_sound hD0 (by rw [hnil]; rfl) (fun _ h => by cases h)
                                (fun pm hpm => by rw [hnil]; exact htmaps pm hpm) hatT fuel tr0 (.aff e0) hv0
                              rw [hnil] at hz0Ev
                              have hz0Eq : z0 = info.outerTripsQ * (q : ℤ) + info.outerTripsC := by
                                simp only [SymVal.Matches, Aff3.eval, heX, heJ, heQ, heC, zero_mul, zero_add] at hz0M; omega
                              rw [hait] at hvi
                              obtain ⟨hmap, hbounds⟩ := hvi
                              cases iters with
                              | nil => simp at hmap
                              | cons ik0 restIt =>
                                cases restIt with
                                | cons _ _ => simp at hmap
                                | nil =>
                                  rcases ik0 with ⟨d0', k0⟩
                                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                                  subst hmap
                                  obtain ⟨n0, hn0Ev, hk0Lt⟩ := hbounds 0 tr0 k0 (by simp) (by simp)
                                  have hn0Eq : n0 = z0 := by
                                    unfold evalInt at hn0Ev hz0Ev
                                    rw [evalVal_iterListEnv_of_guardNoIterPart htr0NI] at hn0Ev
                                    rw [hz0Ev] at hn0Ev; cases hn0Ev; rfl
                                  have hk0Z : (k0 : ℤ) < info.outerTripsQ * (q : ℤ) + info.outerTripsC := by omega
                                  set r0 := k0 % info.outerMod
                                  set jN := k0 / info.outerMod
                                  have hr0Lt : r0 < info.outerMod := Nat.mod_lt k0 hoModPos
                                  have hk0Decomp : info.outerMod * jN + r0 = k0 := by
                                    have := Nat.div_add_mod k0 info.outerMod; omega
                                  have hjLe : (jN : ℤ) ≤ (outerSuperHi2D info r0).1 * (q : ℤ) + (outerSuperHi2D info r0).2 := by
                                    simp only [outerSuperHi2D, ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                    have hqDiv : info.outerTripsQ = (info.outerMod : ℤ) * (info.outerTripsQ / (info.outerMod : ℤ)) := by
                                      have := Int.mul_ediv_add_emod info.outerTripsQ (info.outerMod : ℤ); omega
                                    have h1 : (info.outerMod : ℤ) * (jN : ℤ) ≤
                                        (info.outerMod : ℤ) * ((info.outerTripsQ / (info.outerMod : ℤ)) * (q : ℤ)) + (info.outerTripsC - 1 - (r0 : ℤ)) := by
                                      have : (info.outerMod : ℤ) * (jN : ℤ) + (r0 : ℤ) = (k0 : ℤ) := by exact_mod_cast hk0Decomp
                                      nlinarith
                                    have h2 : (jN : ℤ) - (info.outerTripsQ / (info.outerMod : ℤ)) * (q : ℤ) ≤
                                        (info.outerTripsC - 1 - (r0 : ℤ)) / (info.outerMod : ℤ) := by
                                      exact Int.le_ediv_of_mul_le (by omega) (by nlinarith)
                                    omega
                                  have hnotDead : isOuterPhaseDead2D D.qMax info r0 = false := by
                                    simp only [isOuterPhaseDead2D, ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
                                    have hq1 := hD0.2.2.1; have hqM := hD0.2.2.2.1
                                    have hjNnn : (0 : ℤ) ≤ (jN : ℤ) := Int.natCast_nonneg jN
                                    split_ifs with hqnn
                                    · have : (outerSuperHi2D info r0).1 * (q : ℤ) ≤ (outerSuperHi2D info r0).1 * D.qMax :=
                                        Int.mul_le_mul_of_nonneg_left hqM hqnn
                                      omega
                                    · have : (outerSuperHi2D info r0).1 * (q : ℤ) ≤ (outerSuperHi2D info r0).1 := by nlinarith
                                      omega
                                  exact ⟨(fun h => by cases h), r0, 0, 0, 0, (jN : ℤ), hr0Lt, hiModPos, hnotDead,
                                    (by simp [innerSuperMax2D, hi]), Int.natCast_nonneg jN, hjLe, le_refl 0,
                                    (by simp [ho, hi, hk0Decomp])⟩
                            | _ => rw [hv0] at htr0B; simp at htr0B
                  | true =>
                    cases hait : a.iters with
                    | nil => rw [ho, hi, hait] at hitChk; simp at hitChk
                    | cons p0 rest =>
                      cases rest with
                      | nil => rw [ho, hi, hait] at hitChk; simp at hitChk
                      | cons p1 rest2 =>
                        cases rest2 with
                        | cons _ _ => rw [ho, hi, hait] at hitChk; simp at hitChk
                        | nil =>
                          rcases p0 with ⟨d0, tr0⟩; rcases p1 with ⟨d1, tr1⟩
                          cases d0 with
                          | succ _ => rw [ho, hi, hait] at hitChk; simp at hitChk
                          | zero =>
                            cases d1 with
                            | zero => rw [ho, hi, hait] at hitChk; simp at hitChk
                            | succ d1' =>
                              cases d1' with
                              | succ _ => rw [ho, hi, hait] at hitChk; simp at hitChk
                              | zero =>
                                rw [ho, hi, hait] at hitChk
                                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hitChk
                                obtain ⟨⟨⟨⟨htr0NI, hdiv⟩, hinKPos⟩, htr0B⟩, htr1B⟩ := hitChk
                                cases hv0 : evalSymVal D tmapVals none atomsTop fuel tr0 with
                                | none => rw [hv0] at htr0B; simp at htr0B
                                | some v0 =>
                                  cases v0 with
                                  | aff e0 =>
                                    rw [hv0] at htr0B; simp only [Bool.and_eq_true, beq_iff_eq] at htr0B
                                    obtain ⟨⟨⟨heX, heJ⟩, heQ⟩, heC⟩ := htr0B
                                    obtain ⟨z0, hz0Ev, hz0M⟩ := evalSymVal_sound hD0 (by rw [hnil]; rfl) (fun _ h => by cases h)
                                      (fun pm hpm => by rw [hnil]; exact htmaps pm hpm) hatT fuel tr0 (.aff e0) hv0
                                    rw [hnil] at hz0Ev
                                    have hz0Eq : z0 = info.outerTripsQ * (q : ℤ) + info.outerTripsC := by
                                      simp only [SymVal.Matches, Aff3.eval, heX, heJ, heQ, heC, zero_mul, zero_add] at hz0M; omega
                                    rw [hait] at hvi
                                    obtain ⟨hmap, hbounds⟩ := hvi
                                    cases iters with
                                    | nil => simp at hmap
                                    | cons ik0 restIt =>
                                      cases restIt with
                                      | nil => simp at hmap
                                      | cons ik1 restIt2 =>
                                        cases restIt2 with
                                        | cons _ _ => simp at hmap
                                        | nil =>
                                          rcases ik0 with ⟨d0', k0⟩; rcases ik1 with ⟨d1', k1⟩
                                          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
                                          obtain ⟨rfl, rfl⟩ := hmap
                                          obtain ⟨n0, hn0Ev, hk0Lt⟩ := hbounds 0 tr0 k0 (by simp) (by simp)
                                          obtain ⟨n1, hn1Ev, hk1Lt⟩ := hbounds 1 tr1 k1 (by simp) (by simp)
                                          have hn0Eq : n0 = z0 := by
                                            unfold evalInt at hn0Ev hz0Ev
                                            rw [evalVal_iterListEnv_of_guardNoIterPart htr0NI] at hn0Ev
                                            rw [hz0Ev] at hn0Ev; cases hn0Ev; rfl
                                          have hn1Eq : n1 = (info.innerK : ℤ) := by
                                            cases hta : info.innerTrAddr? with
                                            | none =>
                                              rw [hta] at htr1B; dsimp only at htr1B
                                              obtain ⟨hoqNN, htr1V⟩ := Bool.and_eq_true_iff.mp htr1B
                                              have hoqNN' : 0 ≤ info.outerTripsQ := decide_eq_true_eq.mp hoqNN
                                              set Dlp := D.withLoop info.outerTripsQ.toNat (max 1 info.outerTripsC)
                                              have hDlp : Dlp.Holds 0 q k0 := by
                                                refine ⟨hD0.1, hD0.2.1, hD0.2.2.1, hD0.2.2.2.1, hD0.2.2.2.2.1, hD0.2.2.2.2.2.1, ?_⟩
                                                simp only [Dlp, AffDom.withLoop]
                                                have htoQ : (info.outerTripsQ.toNat : ℤ) = info.outerTripsQ := Int.toNat_of_nonneg hoqNN'
                                                rw [htoQ]; omega
                                              have hatT2 := atomsSound_lift_ctaUniform_2d huniTop hatomsTop0 t k0 [(0, k0), (1, k1)]
                                              cases hv1 : evalSymVal Dlp tmapVals (some ⟨0, 0, 1, 0⟩) atomsTop fuel tr1 with
                                              | none => rw [hv1] at htr1V; simp at htr1V
                                              | some v1 =>
                                                rw [hv1] at htr1V; dsimp only at htr1V
                                                cases hc1 : v1.asConst? with
                                                | none => rw [hc1] at htr1V; simp at htr1V
                                                | some c1 =>
                                                  rw [hc1] at htr1V
                                                  have hcEq : c1 = (info.innerK : ℤ) := by simpa using htr1V
                                                  subst hcEq
                                                  obtain ⟨z1, hz1Ev, hz1M⟩ := evalSymVal_sound hDlp
                                                    (by simp [iterListEnv, cutThreadEnv, withCutVal, threadEnv])
                                                    (by intro e he; cases he; simp [iterListEnv, Aff3.eval])
                                                    (fun pm hpm => by simp [iterListEnv]; exact htmaps pm hpm)
                                                    hatT2 fuel tr1 v1 hv1
                                                  have hz1 := asConst?_matches_2d hc1 hz1M; subst hz1
                                                  rw [hz1Ev] at hn1Ev; cases hn1Ev; rfl
                                            | some trAi =>
                                              rw [hta] at htr1B; dsimp only at htr1B
                                              obtain ⟨htr1NI, htaChk⟩ := Bool.and_eq_true_iff.mp htr1B
                                              cases htaeG : ChunkTable2D.get adTr trAi with
                                              | none => rw [htaeG] at htaChk; simp at htaChk
                                              | some tae =>
                                                rw [htaeG] at htaChk
                                                simp only [Bool.and_eq_true, decide_eq_true_eq] at htaChk
                                                obtain ⟨⟨⟨⟨⟨htrEq, htMemTae⟩, htp1⟩, hm0N⟩, hm1N⟩, hbbT⟩ := htaChk
                                                have htaeArr : addrTable[trAi]? = some tae := by
                                                  have := ChunkTable2D.get_ofList addrTable.toList trAi
                                                  rw [this, Array.getElem?_toList] at htaeG; exact htaeG
                                                have hbbV := AddrProfile.checkBboxFast_sound hbbT
                                                have htInTae : t ∈ tae.tids := fastSubset2D_sound htMemTae t htMemGe
                                                have htr1Eq : tr1 = tae.addr := (symTermEq_iff _ _).mp htrEq
                                                have hevAcc : evalInt (fun v => match v with | .accessPart => some (.int ((0 : Nat) : ℤ)) | _ => iterListEnv (cutThreadEnv cuts L cid t) [] v) M₀ tae.addr = some n1 := by
                                                  rw [accessValEnv_eq_iterList, ← htr1Eq]
                                                  unfold evalInt at hn1Ev ⊢
                                                  rw [evalVal_accessValEnv_of_guardNoIterPart htr1NI]
                                                  rwa [evalVal_iterListEnv_of_guardNoIterPart htr1NI] at hn1Ev
                                                have hcont := hgaS.2 trAi tae htaeArr t 0 [] n1 htLt htInTae (by omega)
                                                  (fun h => by rw [Option.isNone_iff_eq_none.mp hm0N] at h; simp at h)
                                                  (fun h => by rw [Option.isNone_iff_eq_none.mp hm1N] at h; simp at h)
                                                  hevAcc
                                                have hzr := hbbV.2.2.2 t 0 n1 hcont
                                                omega
                                          have hk0Z : (k0 : ℤ) < info.outerTripsQ * (q : ℤ) + info.outerTripsC := by omega
                                          have hk1N : k1 < info.innerK := by omega
                                          set r0 := k0 % info.outerMod
                                          set jN := k0 / info.outerMod
                                          set r1 := k1 % info.innerMod
                                          set xN := k1 / info.innerMod
                                          have hr0Lt : r0 < info.outerMod := Nat.mod_lt k0 hoModPos
                                          have hr1Lt : r1 < info.innerMod := Nat.mod_lt k1 hiModPos
                                          have hk0Decomp : info.outerMod * jN + r0 = k0 := by
                                            have := Nat.div_add_mod k0 info.outerMod; omega
                                          have hk1Decomp : info.innerMod * xN + r1 = k1 := by
                                            have := Nat.div_add_mod k1 info.innerMod; omega
                                          have hr1LtK : r1 < info.innerK := by omega
                                          have hxLeMax : xN ≤ (info.innerK - 1 - r1) / info.innerMod := by
                                            have h1 : info.innerMod * xN ≤ info.innerK - 1 - r1 := by omega
                                            exact (Nat.le_div_iff_mul_le hiModPos).mpr (by rw [Nat.mul_comm]; exact h1)
                                          have hjLe : (jN : ℤ) ≤ (outerSuperHi2D info r0).1 * (q : ℤ) + (outerSuperHi2D info r0).2 := by
                                            simp only [outerSuperHi2D, ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                            have hqDiv : info.outerTripsQ = (info.outerMod : ℤ) * (info.outerTripsQ / (info.outerMod : ℤ)) := by
                                              have := Int.mul_ediv_add_emod info.outerTripsQ (info.outerMod : ℤ); omega
                                            have h1 : (info.outerMod : ℤ) * (jN : ℤ) ≤
                                                (info.outerMod : ℤ) * ((info.outerTripsQ / (info.outerMod : ℤ)) * (q : ℤ)) + (info.outerTripsC - 1 - (r0 : ℤ)) := by
                                              have : (info.outerMod : ℤ) * (jN : ℤ) + (r0 : ℤ) = (k0 : ℤ) := by exact_mod_cast hk0Decomp
                                              nlinarith
                                            have h2 : (jN : ℤ) - (info.outerTripsQ / (info.outerMod : ℤ)) * (q : ℤ) ≤
                                                (info.outerTripsC - 1 - (r0 : ℤ)) / (info.outerMod : ℤ) :=
                                              Int.le_ediv_of_mul_le (by omega) (by nlinarith)
                                            omega
                                          have hnotDead : isOuterPhaseDead2D D.qMax info r0 = false := by
                                            simp only [isOuterPhaseDead2D, ho, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
                                            have hq1 := hD0.2.2.1; have hqM := hD0.2.2.2.1
                                            have hjNnn : (0 : ℤ) ≤ (jN : ℤ) := Int.natCast_nonneg jN
                                            split_ifs with hqnn
                                            · have : (outerSuperHi2D info r0).1 * (q : ℤ) ≤ (outerSuperHi2D info r0).1 * D.qMax :=
                                                Int.mul_le_mul_of_nonneg_left hqM hqnn
                                              omega
                                            · have : (outerSuperHi2D info r0).1 * (q : ℤ) ≤ (outerSuperHi2D info r0).1 := by nlinarith
                                              omega
                                          exact ⟨(fun _ => rfl), r0, r1, (info.innerK - 1 - r1) / info.innerMod, xN, (jN : ℤ),
                                            hr0Lt, hr1Lt, hnotDead, (by simp [innerSuperMax2D, hi, hr1LtK]),
                                            Int.natCast_nonneg jN, hjLe, hxLeMax, (by simp [ho, hi, hk0Decomp, hk1Decomp])⟩
                                  | _ => rw [hv0] at htr0B; simp at htr0B
              obtain ⟨hio, r0, r1, xMax, x, jVal, hr0Lt, hr1Lt, hnotDead, hxmEq, hjnn, hjLe, hxLe, hshape⟩ := hiterExtract
              unfold checkAccessSlots2D at hslots
              simp only [Bool.and_eq_true, beq_iff_eq] at hslots
              have hslotC := List.all_eq_true.mp (List.all_eq_true.mp hslots.2 r0 (List.mem_range.mpr hr0Lt)) r1 (List.mem_range.mpr hr1Lt)
              simp only [isSlotDead2D, hnotDead, hxmEq, hgeNE, Option.isNone_some, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hslotC
              have hModContains : ∀ (ei : Nat) (e : ModAddrEntry),
                  ChunkTable2D.get adTr ei = some e →
                  fastSubset2D ge.activeTids e.tids = true →
                  a.parts ≤ e.parts →
                  checkSlotModBinds2D D.qMax info r0 r1 e = true →
                  ∀ z, evalInt (accessValEnv cuts L cid t p iters) M₀ e.addr = some z → e.prof.Contains t p z := by
                intro ei e heG htInE hpartsLe hmodC z hz
                have heArr : addrTable[ei]? = some e := by
                  have := ChunkTable2D.get_ofList addrTable.toList ei
                  rw [this, Array.getElem?_toList] at heG; exact heG
                unfold checkSlotModBinds2D at hmodC
                obtain ⟨hmod0C, hmod1C⟩ := Bool.and_eq_true_iff.mp hmodC
                have htMemE : t ∈ e.tids := fastSubset2D_sound htInE t htMemGe
                apply hgaS.2 ei e heArr t p iters z htLt htMemE (by omega)
                · intro hm0S
                  cases hm0 : e.mod0? with
                  | none => rw [hm0] at hm0S; simp at hm0S
                  | some mb0 =>
                    rcases mb0 with ⟨mP, rem, bnd⟩
                    rw [hm0] at hmod0C; dsimp only at hmod0C
                    obtain ⟨hoT, hmb0⟩ := Bool.and_eq_true_iff.mp hmod0C
                    refine ⟨info.outerMod * jVal.toNat + r0, ?_, ?_⟩
                    · rw [hshape, hoT]; cases info.hasInner <;> simp [List.lookup]
                    · unfold IterModBind.Holds
                      by_cases hm0z : mP = 0
                      · subst hm0z; simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hmb0 ⊢
                        have hq1 := hD0.2.2.1; have hto := Int.toNat_of_nonneg hjnn
                        have hj0 : jVal.toNat = 0 := by
                          have h1 : (outerSuperHi2D info r0).1 = 0 := hmb0.1.1
                          have h2 : (outerSuperHi2D info r0).2 = 0 := hmb0.1.2
                          rw [h1, h2] at hjLe; simp only [zero_mul, zero_add] at hjLe; omega
                        rw [hj0, Nat.mul_zero, Nat.zero_add, hmb0.2]
                      · simp only [hm0z, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmb0 ⊢
                        obtain ⟨⟨⟨hmaxLe, hremLt⟩, hdivM⟩, hremEq⟩ := hmb0
                        have hk0LtB : info.outerMod * jVal.toNat + r0 < bnd := by
                          have hq1 := hD0.2.2.1; have hqM := hD0.2.2.2.1
                          have hto := Int.toNat_of_nonneg hjnn
                          simp only [outerSuperHi2D, hoT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hjLe
                          have h1 : (info.outerMod : ℤ) * (jVal.toNat : ℤ) ≤
                              (info.outerMod : ℤ) * ((info.outerTripsQ / (info.outerMod : ℤ)) * (q : ℤ) +
                              (info.outerTripsC - 1 - (r0 : ℤ)) / (info.outerMod : ℤ)) :=
                            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                          have h2 : (info.outerMod : ℤ) * (info.outerTripsQ / (info.outerMod : ℤ)) ≤ info.outerTripsQ := by
                            have := Int.mul_ediv_add_emod info.outerTripsQ (info.outerMod : ℤ)
                            have := Int.emod_nonneg info.outerTripsQ (show (info.outerMod : ℤ) ≠ 0 by omega)
                            omega
                          have h3 : (info.outerMod : ℤ) * ((info.outerTripsC - 1 - (r0 : ℤ)) / (info.outerMod : ℤ)) ≤
                              info.outerTripsC - 1 - (r0 : ℤ) := by
                            have := Int.mul_ediv_add_emod (info.outerTripsC - 1 - (r0 : ℤ)) (info.outerMod : ℤ)
                            have := Int.emod_nonneg (info.outerTripsC - 1 - (r0 : ℤ)) (show (info.outerMod : ℤ) ≠ 0 by omega)
                            omega
                          have h4 : info.outerTripsQ * (q : ℤ) + info.outerTripsC ≤
                              (if info.outerTripsQ ≥ 0 then info.outerTripsQ * D.qMax + info.outerTripsC
                               else info.outerTripsQ + info.outerTripsC) := by
                            split_ifs with hqnn
                            · have := Int.mul_le_mul_of_nonneg_left hqM hqnn; omega
                            · nlinarith
                          have h5 : ((info.outerMod * jVal.toNat + r0 : Nat) : ℤ) < info.outerTripsQ * (q : ℤ) + info.outerTripsC := by
                            push_cast; nlinarith
                          omega
                        have hmodEq : (info.outerMod * jVal.toNat + r0) % mP = rem := by
                          obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hdivM
                          rw [hc, Nat.mul_assoc, Nat.mul_add_mod, hremEq]
                        exact ⟨hk0LtB, hremLt, hmodEq⟩
                · intro hm1S
                  cases hm1 : e.mod1? with
                  | none => rw [hm1] at hm1S; simp at hm1S
                  | some mb1 =>
                    rcases mb1 with ⟨mP, rem, bnd⟩
                    rw [hm1] at hmod1C; dsimp only at hmod1C
                    obtain ⟨hiT, hmb1⟩ := Bool.and_eq_true_iff.mp hmod1C
                    have hoT := hio hiT
                    refine ⟨info.innerMod * x + r1, ?_, ?_⟩
                    · rw [hshape, hoT, hiT]; simp [List.lookup]
                    · unfold IterModBind.Holds
                      by_cases hm1z : mP = 0
                      · subst hm1z; simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmb1 ⊢
                        have hxMax0 : xMax = 0 := Option.some.inj (hxmEq.symm.trans hmb1.1)
                        have hx0 : x = 0 := by omega
                        rw [hx0, Nat.mul_zero, Nat.zero_add, hmb1.2]
                      · simp only [hm1z, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmb1 ⊢
                        obtain ⟨⟨⟨hkLeB, hremLt⟩, hdivM⟩, hremEq⟩ := hmb1
                        have hk1LtK : info.innerMod * x + r1 < info.innerK := by
                          unfold innerSuperMax2D at hxmEq
                          simp only [hiT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hxmEq
                          split_ifs at hxmEq with hr1K
                          have hxmV : xMax = (info.innerK - 1 - r1) / info.innerMod := (Option.some.inj hxmEq).symm
                          have h1 : info.innerMod * x ≤ info.innerMod * ((info.innerK - 1 - r1) / info.innerMod) :=
                            Nat.mul_le_mul_left _ (hxmV ▸ hxLe)
                          have h2 := Nat.mul_div_le (info.innerK - 1 - r1) info.innerMod
                          omega
                        have hmodEq : (info.innerMod * x + r1) % mP = rem := by
                          obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hdivM
                          rw [hc, Nat.mul_assoc, Nat.mul_add_mod, hremEq]
                        exact ⟨by omega, hremLt, hmodEq⟩
                · rwa [accessValEnv_eq_iterList]
              cases hdead : deadSlotAt2D ((deadSlotGuardIdxs[idx]?).getD #[]) (r0 * info.innerMod + r1) with
              | some gai =>
                rw [hdead] at hslotC; dsimp only at hslotC
                cases hgaeG : ChunkTable2D.get adTr gai with
                | none => rw [hgaeG] at hslotC; simp at hslotC
                | some gae =>
                  rw [hgaeG] at hslotC
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hslotC
                  obtain ⟨⟨⟨⟨hgaeImp, htInGae⟩, hpartsLeG⟩, hmodGC⟩, hprofZero⟩ := hslotC
                  have hgaeOne : evalInt (accessValEnv cuts L cid t p iters) M₀ gae.addr = some 1 := by
                    unfold HoldsIn at hgd
                    unfold evalInt; rw [evalVal_one_of_termNoneUnder hgaeImp hgd]
                  have hcont := hModContains gai gae hgaeG htInGae hpartsLeG hmodGC 1 hgaeOne
                  rw [hprofZero] at hcont
                  simp [AddrProfile.Contains] at hcont
              | none =>
                rw [hdead] at hslotC; dsimp only at hslotC
                cases haiG : info.addrIdxs[r0 * info.innerMod + r1]? with
                | none => rw [haiG] at hslotC; simp at hslotC
                | some ai =>
                  cases hbbG : info.bboxes[r0 * info.innerMod + r1]? with
                  | none => rw [haiG, hbbG] at hslotC; simp at hslotC
                  | some bb =>
                    rw [haiG, hbbG] at hslotC; dsimp only at hslotC
                    cases haeG : ChunkTable2D.get adTr ai with
                    | none => rw [haeG] at hslotC; simp at hslotC
                    | some ae =>
                      rw [haeG] at hslotC
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hslotC
                      obtain ⟨⟨⟨⟨haddrEq, htInAe⟩, hpartsLe⟩, hmodC⟩, hbbFast⟩ := hslotC
                      have hprof : ∀ z, evalInt (accessValEnv cuts L cid t p iters) M₀ a.addr = some z → ae.prof.Contains t p z := by
                        intro z hz
                        have haEq : a.addr = ae.addr := (symTermEq_iff _ _).mp haddrEq
                        rw [haEq] at hz
                        exact hModContains ai ae haeG htInAe hpartsLe hmodC z hz
                      exact ⟨info, ge, g, r0, r1, xMax, x, ai, jVal, bb, ae,
                        rfl, hgeG, htMemGe, hgeNE, hgG, htMemG, hgrpEq, hio,
                        hr0Lt, hr1Lt, hnotDead, hxmEq, hjnn, hjLe, hxLe, hshape, hdead,
                        haiG, hbbG, haeG, AddrProfile.checkBboxFast_sound hbbFast, hprof⟩
      -- Dispatch any pair `(i, j)` (`i ≤ j`)
      intro i hiLt j hjLt hij a₁ a₂ ha₁ ha₂ hwr t₁ p₁ iters₁ t₂ p₂ iters₂ hact₁ hact₂ hne
      obtain ⟨info₁, ge₁, g₁, r0₁, r1₁, xMax₁, x₁, ai₁, j₁, bb₁, ae₁,
        hinf₁, hge₁, htGe₁, hne₁, hg₁, ht₁, hgrpA₁, hio₁, hr0₁, hr1₁, hd₁, hxm₁, hj1nn, hj1Hi, hx1Le, hshape₁, hndead₁,
        hai₁, hbb₁, hae₁, hbbV₁, hprof₁⟩ := extractOcc i a₁ t₁ p₁ iters₁ hiLt ha₁ hact₁
      obtain ⟨info₂, ge₂, g₂, r0₂, r1₂, xMax₂, x₂, ai₂, j₂, bb₂, ae₂,
        hinf₂, hge₂, htGe₂, hne₂, hg₂, ht₂, hgrpA₂, hio₂, hr0₂, hr1₂, hd₂, hxm₂, hj2nn, hj2Hi, hx2Le, hshape₂, hndead₂,
        hai₂, hbb₂, hae₂, hbbV₂, hprof₂⟩ := extractOcc j a₂ t₂ p₂ iters₂ hjLt ha₂ hact₂
      rcases hPairLookup hiLt hjLt hij ha₁ ha₂ hinf₁ hinf₂ hge₁ hge₂ hne₁ hne₂ hwr
          hr0₁ hr1₁ hr0₂ hr1₂ hxm₁ hxm₂ hd₁ hd₂ hndead₁ hndead₂ hai₁ hbb₁ hae₁ hai₂ hbb₂ hae₂ with hbbDisj | ⟨bM, hsimdD⟩ | ⟨rule, hrule⟩ | ⟨hijEq, rule, hrule⟩
      · right; intro addr₁ addr₂ h1 h2; left
        have hc1 := hbbV₁.2.2.2 t₁ p₁ addr₁ (hprof₁ addr₁ h1)
        have hc2 := hbbV₂.2.2.2 t₂ p₂ addr₂ (hprof₂ addr₂ h2)
        have hsep : addr₁ + (a₁.bytes : ℤ) ≤ addr₂ ∨ addr₂ + (a₂.bytes : ℤ) ≤ addr₁ := by
          have := decide_eq_true_eq.mp hbbDisj; omega
        exact disjointMod_of_spanRange (lo₁ := addr₁) (hi₁ := addr₁ + a₁.bytes - 1)
          (lo₂ := addr₂) (hi₂ := addr₂ + a₂.bytes - 1)
          (by have := hbbV₁.2.1; omega) (by have := hbbV₁.1; omega) ⟨le_refl _, le_refl _⟩
          (by have := hbbV₁.2.2.1; omega)
          (by have := hbbV₂.2.1; omega) (by have := hbbV₂.1; omega) ⟨le_refl _, le_refl _⟩
          (by have := hbbV₂.2.2.1; omega) (by omega)
      · right; intro addr₁ addr₂ h1 h2; left
        exact disjointMod_of_checkProfilesDisjointFast2D hsimdD (hprof₁ addr₁ h1) (hprof₂ addr₂ h2)
      · have hjBase : (baseOuterDom2D D.qMax info₁ r0₁ info₂ r0₂).Holds q j₁ j₂ := by
          refine ⟨hD0.2.2.1, hD0.2.2.2.1, by simp only [baseOuterDom2D, zero_mul, zero_add]; exact hj1nn,
            by simp only [baseOuterDom2D]; exact hj1Hi,
            by simp only [baseOuterDom2D, zero_mul, zero_add]; exact hj2nn,
            by simp only [baseOuterDom2D, zero_mul, add_zero]; exact hj2Hi⟩
        exact checkPairRule2D_sound hnoSym hdisj hD0 hjBase hx1Le hx2Le htmaps huniTop hatomsTop0
          hgmAll hancAll hE hW hRP hg₁ ht₁ hg₂ ht₂ hgrpA₁ hgrpA₂ hact₁ hact₂ htGe₁ htGe₂
          hact₁.2.1 hact₂.2.1 hne (fun h => beq_iff_eq.mp h) hio₁ hio₂ hshape₁ hshape₂
          hprof₁ hprof₂ hrule.1 hrule.2
      · have hjBase' : (baseOuterDom2D D.qMax info₂ r0₂ info₁ r0₁).Holds q j₂ j₁ := by
          refine ⟨hD0.2.2.1, hD0.2.2.2.1, by simp only [baseOuterDom2D, zero_mul, zero_add]; exact hj2nn,
            by simp only [baseOuterDom2D]; exact hj2Hi,
            by simp only [baseOuterDom2D, zero_mul, zero_add]; exact hj1nn,
            by simp only [baseOuterDom2D, zero_mul, add_zero]; exact hj1Hi⟩
        rcases checkPairRule2D_sound hnoSym hdisj hD0 hjBase' hx2Le hx1Le htmaps huniTop hatomsTop0
            hgmAll hancAll hE hW hRP hg₂ ht₂ hg₁ ht₁ hgrpA₂ hgrpA₁ hact₂ hact₁ htGe₂ htGe₁
            hact₂.2.1 hact₁.2.1 (Ne.symm hne) (fun _ => hijEq.symm) hio₂ hio₁ hshape₂ hshape₁
            hprof₂ hprof₁ hrule.1 hrule.2 with hord | hdisjA
        · exact Or.inl hord.symm
        · right
          intro addr₁ addr₂ h1 h2
          rcases hdisjA addr₂ addr₁ h2 h1 with hd | hb
          · exact Or.inl (disjointMod_symm hd)
          · exact Or.inr hb.symm

/-- Master per-case 2D DRF soundness theorem (`checkCase2D`). -/
theorem DrfSummary.trackedSharedDRF_of_case2D
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {baseAtoms : List (SymTerm × SymVal)} {sharedTop sharedLoop : List SymTerm}
    {fuel : Nat} {spec : CaseSpec2D}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat}
    (hCase : checkCase2D S D tmapVals baseAtoms sharedTop sharedLoop fuel spec = true)
    (hD0 : D.Holds 0 q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hbase : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 baseAtoms)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  unfold checkCase2D at hCase
  obtain ⟨hnd, hrest⟩ := Bool.and_eq_true_iff.mp hCase
  obtain ⟨hnoSym, hdisj⟩ := Bool.and_eq_true_iff.mp hnd
  cases hext : extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => rw [hext] at hrest; cases hrest
  | some atomsTop =>
    rw [hext] at hrest; dsimp only at hrest
    rw [forceAtoms2DK_eq] at hrest; simp only [List.reverse_nil, List.nil_append] at hrest
    cases hbuild : buildCaseModGuardsAndAddrs spec.caseDag (extractConstAtoms atomsTop) spec.caseOverrides tmapVals S.ntid
        spec.guardSpecs spec.modKeys spec.addrSpecs with
    | none => rw [hbuild] at hrest; cases hrest
    | some pairGA =>
      rcases pairGA with ⟨guardTable, addrTable⟩
      rw [hbuild] at hrest; dsimp only at hrest
      rw [mkSimdConstsK_eq, ChunkTable2D.ofListK_eq, ChunkTable2D.ofListK_eq, ChunkTable2D.ofListK_eq, ChunkTable2D.ofListK_eq] at hrest
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨⟨⟨⟨huniTop, _⟩, hgmChk⟩, hancChk⟩, hwrAnc⟩, _⟩, hinfChk⟩, hpairsChk⟩ := hrest
      exact trackedSharedDRF_of_case2D_parts (deadSlotGuardIdxs := #[]) hnoSym hdisj hext hbuild huniTop hgmChk hancChk hwrAnc hinfChk
        (fun hiLt hjLt hij ha₁ ha₂ hinf₁ hinf₂ hge₁ hge₂ hne₁ hne₂ hwr hr0₁ hr1₁ hr0₂ hr1₂ hxm₁ hxm₂ hd₁ hd₂ _ _ hai₁ hbb₁ hae₁ hai₂ hbb₂ hae₂ => by
          rcases checkAllPairs2D_lookup hpairsChk hiLt hjLt hij ha₁ ha₂ hinf₁ hinf₂ hge₁ hge₂ hne₁ hne₂ hwr
            hr0₁ hr1₁ hr0₂ hr1₂ hxm₁ hxm₂ hd₁ hd₂ hai₁ hbb₁ hae₁ hai₂ hbb₂ hae₂ with h | h | h | ⟨heq, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr ⟨heq, by simpa [heq] using h⟩)))
        hD0 htmaps hbase hE hW

/-- Master DRF theorem for DeepGEMM persistent SM90 GEMM with period `P = 1` (e.g., `sm90_fp8_gemm_1d1d`),
reusing the already-proven DLF `SyncModel` conditions directly (DP principle). -/
theorem dgPersistent_p1_drf2D
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff numSMs : Nat} {useAlt : Bool}
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hMaxN : 1073741792 / (numSMs : ℤ) + 1 ≤ 8134408)
    (hcx : cid.x < 2 ^ 31)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spInact spN1 spGe2 : CaseSpec2D}
    {stInact stN1 stGe2 slInact slN1 slGe2 : List SymTerm}
    {fuel : Nat}
    (hNoneChk : checkInactiveNoneDrf2D S (dgActTerm paramOff) = true)
    (hInact : checkCase2D S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 0)) .anyInt) stInact slInact fuel spInact = true)
    (hN1 : checkCase2D S { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 1))) stN1 slN1 fuel spN1 = true)
    (hGe2 : checkCase2D S { xMax := 0, qMax := 8134407, nQ := 1, nC := 1, sumMax := 8134408 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 1, 0, 1⟩)) stGe2 slGe2 fuel spGe2 = true) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with
      hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact trackedSharedDRF_of_inactiveNone2D hNoneChk (fun t => dgActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1Lt, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgPersistent_eval_of_zSum (cuts := cuts) (M₀ := M₀) hSM hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    rcases hbBit with rfl | rfl
    · exact DrfSummary.trackedSharedDRF_of_case2D (q := 1) hInact (by simp [AffDom.Holds]) htmaps
        (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const]) trivial) hE hW
    · by_cases hEq1 : N = 1
      · exact DrfSummary.trackedSharedDRF_of_case2D (q := 1) hN1 (by simp [AffDom.Holds]) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq1])) hE hW
      · exact DrfSummary.trackedSharedDRF_of_case2D (q := N - 1) hGe2 (by simp [AffDom.Holds]; omega) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW

/-- Master DRF theorem for DeepGEMM persistent SM90 GEMM with period `P = 3` (e.g., `sm90_bf16_gemm`,
`sm90_fp8_gemm_1d2d`), covering `tAct = none/0`, `N ∈ {1, 2, 3}`, and `N = (1 + r) + 3 * q` (`q ≥ 1`). -/
theorem dgPersistent_p3_drf2D
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff numSMs : Nat} {useAlt : Bool}
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hMaxN : 1073741792 / (numSMs : ℤ) + 1 ≤ 8134408)
    (hcx : cid.x < 2 ^ 31)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spInact spN1 spN2 spN3 spM1 spM2 spM0 : CaseSpec2D}
    {stInact stN1 stN2 stN3 stM1 stM2 stM0 slInact slN1 slN2 slN3 slM1 slM2 slM0 : List SymTerm}
    {fuel : Nat}
    (hNoneChk : checkInactiveNoneDrf2D S (dgActTerm paramOff) = true)
    (hInact : checkCase2D S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 0)) .anyInt) stInact slInact fuel spInact = true)
    (hN1 : checkCase2D S { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 1))) stN1 slN1 fuel spN1 = true)
    (hN2 : checkCase2D S { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 2))) stN2 slN2 fuel spN2 = true)
    (hN3 : checkCase2D S { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 3))) stN3 slN3 fuel spN3 = true)
    (hM1 : checkCase2D S { xMax := 0, qMax := 2711469, nQ := 3, nC := 1, sumMax := 8134408 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 1⟩)) stM1 slM1 fuel spM1 = true)
    (hM2 : checkCase2D S { xMax := 0, qMax := 2711469, nQ := 3, nC := 2, sumMax := 8134409 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 2⟩)) stM2 slM2 fuel spM2 = true)
    (hM0 : checkCase2D S { xMax := 0, qMax := 2711469, nQ := 3, nC := 3, sumMax := 8134410 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 3⟩)) stM0 slM0 fuel spM0 = true) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with
      hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact trackedSharedDRF_of_inactiveNone2D hNoneChk (fun t => dgActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1Lt, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgPersistent_eval_of_zSum (cuts := cuts) (M₀ := M₀) hSM hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    rcases hbBit with rfl | rfl
    · exact DrfSummary.trackedSharedDRF_of_case2D (q := 1) hInact (by simp [AffDom.Holds]) htmaps
        (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const]) trivial) hE hW
    · by_cases hEq1 : N = 1
      · exact DrfSummary.trackedSharedDRF_of_case2D (q := 1) hN1 (by simp [AffDom.Holds]) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq1])) hE hW
      · by_cases hEq2 : N = 2
        · exact DrfSummary.trackedSharedDRF_of_case2D (q := 1) hN2 (by simp [AffDom.Holds]) htmaps
            (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
              (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq2])) hE hW
        · by_cases hEq3 : N = 3
          · exact DrfSummary.trackedSharedDRF_of_case2D (q := 1) hN3 (by simp [AffDom.Holds]) htmaps
              (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq3])) hE hW
          · have hGe4 : 4 ≤ N := by omega
            have hMod := Nat.div_add_mod (N - 1) 3
            set q := (N - 1) / 3
            set rem := (N - 1) % 3
            have hremLt : rem < 3 := Nat.mod_lt (N - 1) (by omega)
            have hqGe1 : 1 ≤ q := by omega
            have hqLe : q ≤ 2711469 := by omega
            have hN_eq : (N : ℤ) = 3 * (q : ℤ) + ((rem + 1 : Nat) : ℤ) := by omega
            cases hrem : rem with
            | zero =>
              have hN1eq : (N : ℤ) = 3 * (q : ℤ) + 1 := by omega
              exact DrfSummary.trackedSharedDRF_of_case2D (q := q) hM1 (by simp [AffDom.Holds]; omega) htmaps
                (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                  (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW
            | succ r1 =>
              cases r1 with
              | zero =>
                have hN2eq : (N : ℤ) = 3 * (q : ℤ) + 2 := by omega
                exact DrfSummary.trackedSharedDRF_of_case2D (q := q) hM2 (by simp [AffDom.Holds]; omega) htmaps
                  (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                    (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW
              | succ r2 =>
                cases r2 with
                | zero =>
                  have hN3eq : (N : ℤ) = 3 * (q : ℤ) + 3 := by omega
                  exact DrfSummary.trackedSharedDRF_of_case2D (q := q) hM0 (by simp [AffDom.Holds]; omega) htmaps
                    (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                      (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW
                | succ _ => omega

/-! ### Fast deduplicated & write-read partitioned 2D DRF checker (`CaseSpec2DFast`) -/

/-- Pure synchronization profile of an active phase slot `(i, r0, r1)`, generalized to a
barrier-free path interval `[syncPath, syncPathHi]` (sharing prefix, differing only in leaf).
Every access whose `syncPath` lies in `[syncPath, syncPathHi]` inherits any pure-sync `PairRule2D`
checked conservatively (`src` at `syncPathHi`, `dst` at `syncPath`, copy anchors singleton). -/
def pathBetween2D : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | [a], [b], [c] => decide (a ≤ b ∧ b ≤ c)
  | x1 :: r1, x2 :: r2, x3 :: r3 =>
    match r1, r2, r3 with
    | [], [], [] => decide (x1 ≤ x2 ∧ x2 ≤ x3)
    | _ :: _, _ :: _, _ :: _ => x1 == x2 && x2 == x3 && pathBetween2D r1 r2 r3
    | _, _, _ => false
  | _, _, _ => false

private theorem pathBetween2D_eq_of_lo_eq_hi :
    ∀ {lo p hi : List Nat}, lo = hi → pathBetween2D lo p hi = true → p = lo
  | [], [], [], _, _ => rfl
  | [], _ :: _, [], _, h => by cases h
  | [a], [b], [c], heq, h => by
    simp only [List.cons.injEq, and_true] at heq; subst heq
    simp only [pathBetween2D, decide_eq_true_eq] at h
    have : b = a := by omega
    rw [this]
  | x1 :: y1 :: r1, x2 :: y2 :: r2, x3 :: y3 :: r3, heq, h => by
    simp only [List.cons.injEq] at heq
    obtain ⟨hx, hy, hr⟩ := heq; subst hx; subst hy; subst hr
    unfold pathBetween2D at h; dsimp only at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h12, _⟩, hrest⟩ := h; subst h12
    have ih := pathBetween2D_eq_of_lo_eq_hi rfl hrest
    rw [ih]
  | [_], [], [_], _, h | [_], _ :: _ :: _, [_], _, h => by simp [pathBetween2D] at h
  | _ :: _ :: _, [], _ :: _ :: _, _, h | _ :: _ :: _, [_], _ :: _ :: _, _, h => by simp [pathBetween2D] at h
  | [], _, _ :: _, heq, _ | _ :: _, _, [], heq, _ => by cases heq
  | [_], _, _ :: _ :: _, heq, _ | _ :: _ :: _, _, [_], heq, _ => by cases heq

private theorem checkPathPosCmp2D_mono_left {strict : Bool} {jDom xDom : LinDom3}
    {lo p hi q : List Nat} {k0₁? k1₁? k0₂? k1₂? : Option LinExpr3}
    (hb : pathBetween2D lo p hi = true)
    (hc : checkPathPosCmp2D strict jDom xDom hi k0₁? k1₁? q k0₂? k1₂? = true) :
    checkPathPosCmp2D strict jDom xDom p k0₁? k1₁? q k0₂? k1₂? = true := by
  cases lo with
  | nil =>
    cases p <;> cases hi <;> simp [pathBetween2D] at hb
    exact hc
  | cons a1 r1 =>
    cases p with
    | nil => simp [pathBetween2D] at hb
    | cons a2 r2 =>
      cases hi with
      | nil => simp [pathBetween2D] at hb
      | cons a3 r3 =>
        cases r1 with
        | nil =>
          cases r2 <;> cases r3 <;> try (simp [pathBetween2D] at hb; done)
          simp only [pathBetween2D, decide_eq_true_eq] at hb
          cases q with
          | nil => simp [checkPathPosCmp2D] at hc
          | cons q1 qr =>
            unfold checkPathPosCmp2D at hc ⊢; dsimp only at hc ⊢
            by_cases h1 : a3 < q1
            · rw [if_pos (by omega : a2 < q1)]
            · rw [if_neg h1] at hc
              by_cases h2 : q1 < a3
              · rw [if_pos h2] at hc; cases hc
              · rw [if_neg h2] at hc
                by_cases hlt : a2 < q1
                · rw [if_pos hlt]
                · rw [if_neg hlt, if_neg (by omega : ¬ q1 < a2)]; exact hc
        | cons b1 rr1 =>
          cases r2 with
          | nil => simp [pathBetween2D] at hb
          | cons b2 rr2 =>
            cases r3 with
            | nil => simp [pathBetween2D] at hb
            | cons b3 rr3 =>
              unfold pathBetween2D at hb; dsimp only at hb
              simp only [Bool.and_eq_true, beq_iff_eq] at hb
              obtain ⟨⟨ha12, ha23⟩, hbr⟩ := hb
              subst ha12; subst ha23
              cases rr1 with
              | nil =>
                cases rr2 <;> cases rr3 <;> try (simp [pathBetween2D] at hbr; done)
                simp only [pathBetween2D, decide_eq_true_eq] at hbr
                cases q with
                | nil => simp [checkPathPosCmp2D] at hc
                | cons q1 qr =>
                  unfold checkPathPosCmp2D at hc ⊢; dsimp only at hc ⊢
                  by_cases h1 : a1 < q1
                  · rw [if_pos h1]
                  · rw [if_neg h1] at hc ⊢
                    by_cases h2 : q1 < a1
                    · rw [if_pos h2] at hc; cases hc
                    · rw [if_neg h2] at hc ⊢
                      cases qr with
                      | nil => cases hc
                      | cons q2 qrr =>
                        cases k0₁? <;> cases k0₂? <;> try cases hc
                        dsimp only at hc ⊢
                        rcases Bool.or_eq_true_iff.mp hc with hlt0 | heq0
                        · exact Bool.or_eq_true_iff.mpr (Or.inl hlt0)
                        · apply Bool.or_eq_true_iff.mpr; right
                          obtain ⟨heq0a, hcmp⟩ := Bool.and_eq_true_iff.mp heq0
                          apply Bool.and_eq_true_iff.mpr; refine ⟨heq0a, ?_⟩
                          by_cases hb1 : b3 < q2
                          · rw [if_pos (by omega : b2 < q2)]
                          · rw [if_neg hb1] at hcmp
                            by_cases hb2 : q2 < b3
                            · rw [if_pos hb2] at hcmp; cases hcmp
                            · rw [if_neg hb2] at hcmp
                              by_cases hblt : b2 < q2
                              · rw [if_pos hblt]
                              · rw [if_neg hblt, if_neg (by omega : ¬ q2 < b2)]; exact hcmp
              | cons c1 rrr1 =>
                cases rr2 with
                | nil => simp [pathBetween2D] at hbr
                | cons c2 rrr2 =>
                  cases rr3 with
                  | nil => simp [pathBetween2D] at hbr
                  | cons c3 rrr3 =>
                    unfold pathBetween2D at hbr; dsimp only at hbr
                    simp only [Bool.and_eq_true, beq_iff_eq] at hbr
                    obtain ⟨⟨hb12, hb23⟩, hcr⟩ := hbr
                    subst hb12; subst hb23
                    cases rrr1 with
                    | nil =>
                      cases rrr2 <;> cases rrr3 <;> try (simp [pathBetween2D] at hcr; done)
                      simp only [pathBetween2D, decide_eq_true_eq] at hcr
                      cases q with
                      | nil => simp [checkPathPosCmp2D] at hc
                      | cons q1 qr =>
                        unfold checkPathPosCmp2D at hc ⊢; dsimp only at hc ⊢
                        by_cases h1 : a1 < q1
                        · rw [if_pos h1]
                        · rw [if_neg h1] at hc ⊢
                          by_cases h2 : q1 < a1
                          · rw [if_pos h2] at hc; cases hc
                          · rw [if_neg h2] at hc ⊢
                            cases qr with
                            | nil => cases hc
                            | cons q2 qrr =>
                              cases k0₁? <;> cases k0₂? <;> try cases hc
                              dsimp only at hc ⊢
                              rcases Bool.or_eq_true_iff.mp hc with hlt0 | heq0
                              · exact Bool.or_eq_true_iff.mpr (Or.inl hlt0)
                              · apply Bool.or_eq_true_iff.mpr; right
                                obtain ⟨heq0a, hcmp⟩ := Bool.and_eq_true_iff.mp heq0
                                apply Bool.and_eq_true_iff.mpr; refine ⟨heq0a, ?_⟩
                                by_cases hb1 : b1 < q2
                                · rw [if_pos hb1]
                                · rw [if_neg hb1] at hcmp ⊢
                                  by_cases hb2 : q2 < b1
                                  · rw [if_pos hb2] at hcmp; cases hcmp
                                  · rw [if_neg hb2] at hcmp ⊢
                                    cases qrr with
                                    | nil => cases hcmp
                                    | cons q3 qrrr =>
                                      cases qrrr with
                                      | cons _ _ => cases hcmp
                                      | nil =>
                                        cases k1₁? <;> cases k1₂? <;> try cases hcmp
                                        dsimp only at hcmp ⊢
                                        rcases Bool.or_eq_true_iff.mp hcmp with hlt1 | heq1
                                        · exact Bool.or_eq_true_iff.mpr (Or.inl hlt1)
                                        · apply Bool.or_eq_true_iff.mpr; right
                                          obtain ⟨heq1a, hz⟩ := Bool.and_eq_true_iff.mp heq1
                                          apply Bool.and_eq_true_iff.mpr; refine ⟨heq1a, ?_⟩
                                          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hz ⊢ <;> omega
                    | cons _ _ =>
                      cases rrr2 <;> cases rrr3 <;> try (simp [pathBetween2D] at hcr; done)
                      cases q with
                      | nil => simp [checkPathPosCmp2D] at hc
                      | cons q1 qr =>
                        unfold checkPathPosCmp2D at hc ⊢; dsimp only at hc ⊢
                        by_cases h1 : a1 < q1
                        · rw [if_pos h1]
                        · rw [if_neg h1] at hc ⊢
                          by_cases h2 : q1 < a1
                          · rw [if_pos h2] at hc; cases hc
                          · rw [if_neg h2] at hc ⊢
                            cases qr with
                            | nil => cases hc
                            | cons q2 qrr =>
                              cases k0₁? <;> cases k0₂? <;> try cases hc
                              dsimp only at hc ⊢
                              rcases Bool.or_eq_true_iff.mp hc with hlt0 | heq0
                              · exact Bool.or_eq_true_iff.mpr (Or.inl hlt0)
                              · apply Bool.or_eq_true_iff.mpr; right
                                obtain ⟨heq0a, hcmp⟩ := Bool.and_eq_true_iff.mp heq0
                                apply Bool.and_eq_true_iff.mpr; refine ⟨heq0a, ?_⟩
                                by_cases hb1 : b1 < q2
                                · rw [if_pos hb1]
                                · rw [if_neg hb1] at hcmp ⊢
                                  by_cases hb2 : q2 < b1
                                  · rw [if_pos hb2] at hcmp; cases hcmp
                                  · rw [if_neg hb2] at hcmp ⊢
                                    cases qrr <;> simp at hcmp

private theorem checkPathPosCmp2D_mono_right {strict : Bool} {jDom xDom : LinDom3}
    {q lo p hi : List Nat} {k0₁? k1₁? k0₂? k1₂? : Option LinExpr3}
    (hb : pathBetween2D lo p hi = true)
    (hc : checkPathPosCmp2D strict jDom xDom q k0₁? k1₁? lo k0₂? k1₂? = true) :
    checkPathPosCmp2D strict jDom xDom q k0₁? k1₁? p k0₂? k1₂? = true := by
  cases lo with
  | nil =>
    cases p <;> cases hi <;> simp [pathBetween2D] at hb
    exact hc
  | cons a1 r1 =>
    cases p with
    | nil => simp [pathBetween2D] at hb
    | cons a2 r2 =>
      cases hi with
      | nil => simp [pathBetween2D] at hb
      | cons a3 r3 =>
        cases r1 with
        | nil =>
          cases r2 <;> cases r3 <;> try (simp [pathBetween2D] at hb; done)
          simp only [pathBetween2D, decide_eq_true_eq] at hb
          cases q with
          | nil => simp [checkPathPosCmp2D]
          | cons q1 qr =>
            unfold checkPathPosCmp2D at hc ⊢; dsimp only at hc ⊢
            by_cases h1 : q1 < a1
            · rw [if_pos (by omega : q1 < a2)]
            · rw [if_neg h1] at hc
              by_cases h2 : a1 < q1
              · rw [if_pos h2] at hc; cases hc
              · rw [if_neg h2] at hc
                by_cases hlt : q1 < a2
                · rw [if_pos hlt]
                · rw [if_neg hlt, if_neg (by omega : ¬ a2 < q1)]; exact hc
        | cons b1 rr1 =>
          cases r2 with
          | nil => simp [pathBetween2D] at hb
          | cons b2 rr2 =>
            cases r3 with
            | nil => simp [pathBetween2D] at hb
            | cons b3 rr3 =>
              unfold pathBetween2D at hb; dsimp only at hb
              simp only [Bool.and_eq_true, beq_iff_eq] at hb
              obtain ⟨⟨ha12, ha23⟩, hbr⟩ := hb
              subst ha12; subst ha23
              cases rr1 with
              | nil =>
                cases rr2 <;> cases rr3 <;> try (simp [pathBetween2D] at hbr; done)
                simp only [pathBetween2D, decide_eq_true_eq] at hbr
                cases q with
                | nil => simp [checkPathPosCmp2D]
                | cons q1 qr =>
                  unfold checkPathPosCmp2D at hc ⊢; dsimp only at hc ⊢
                  by_cases h1 : q1 < a1
                  · rw [if_pos h1]
                  · rw [if_neg h1] at hc ⊢
                    by_cases h2 : a1 < q1
                    · rw [if_pos h2] at hc; cases hc
                    · rw [if_neg h2] at hc ⊢
                      cases qr with
                      | nil => simp
                      | cons q2 qrr =>
                        cases k0₁? <;> cases k0₂? <;> try cases hc
                        dsimp only at hc ⊢
                        rcases Bool.or_eq_true_iff.mp hc with hlt0 | heq0
                        · exact Bool.or_eq_true_iff.mpr (Or.inl hlt0)
                        · apply Bool.or_eq_true_iff.mpr; right
                          obtain ⟨heq0a, hcmp⟩ := Bool.and_eq_true_iff.mp heq0
                          apply Bool.and_eq_true_iff.mpr; refine ⟨heq0a, ?_⟩
                          by_cases hb1 : q2 < b1
                          · rw [if_pos (by omega : q2 < b2)]
                          · rw [if_neg hb1] at hcmp
                            by_cases hb2 : b1 < q2
                            · rw [if_pos hb2] at hcmp; cases hcmp
                            · rw [if_neg hb2] at hcmp
                              by_cases hblt : q2 < b2
                              · rw [if_pos hblt]
                              · rw [if_neg hblt, if_neg (by omega : ¬ b2 < q2)]; exact hcmp
              | cons c1 rrr1 =>
                cases rr2 with
                | nil => simp [pathBetween2D] at hbr
                | cons c2 rrr2 =>
                  cases rr3 with
                  | nil => simp [pathBetween2D] at hbr
                  | cons c3 rrr3 =>
                    unfold pathBetween2D at hbr; dsimp only at hbr
                    simp only [Bool.and_eq_true, beq_iff_eq] at hbr
                    obtain ⟨⟨hb12, hb23⟩, hcr⟩ := hbr
                    subst hb12; subst hb23
                    cases rrr1 with
                    | nil =>
                      cases rrr2 <;> cases rrr3 <;> try (simp [pathBetween2D] at hcr; done)
                      simp only [pathBetween2D, decide_eq_true_eq] at hcr
                      cases q with
                      | nil => simp [checkPathPosCmp2D]
                      | cons q1 qr =>
                        unfold checkPathPosCmp2D at hc ⊢; dsimp only at hc ⊢
                        by_cases h1 : q1 < a1
                        · rw [if_pos h1]
                        · rw [if_neg h1] at hc ⊢
                          by_cases h2 : a1 < q1
                          · rw [if_pos h2] at hc; cases hc
                          · rw [if_neg h2] at hc ⊢
                            cases qr with
                            | nil => simp
                            | cons q2 qrr =>
                              cases k0₁? <;> cases k0₂? <;> try cases hc
                              dsimp only at hc ⊢
                              rcases Bool.or_eq_true_iff.mp hc with hlt0 | heq0
                              · exact Bool.or_eq_true_iff.mpr (Or.inl hlt0)
                              · apply Bool.or_eq_true_iff.mpr; right
                                obtain ⟨heq0a, hcmp⟩ := Bool.and_eq_true_iff.mp heq0
                                apply Bool.and_eq_true_iff.mpr; refine ⟨heq0a, ?_⟩
                                by_cases hb1 : q2 < b1
                                · rw [if_pos hb1]
                                · rw [if_neg hb1] at hcmp ⊢
                                  by_cases hb2 : b1 < q2
                                  · rw [if_pos hb2] at hcmp; cases hcmp
                                  · rw [if_neg hb2] at hcmp ⊢
                                    cases qrr with
                                    | nil => simp
                                    | cons q3 qrrr =>
                                      cases qrrr with
                                      | cons _ _ => cases hcmp
                                      | nil =>
                                        cases k1₁? <;> cases k1₂? <;> try cases hcmp
                                        dsimp only at hcmp ⊢
                                        rcases Bool.or_eq_true_iff.mp hcmp with hlt1 | heq1
                                        · exact Bool.or_eq_true_iff.mpr (Or.inl hlt1)
                                        · apply Bool.or_eq_true_iff.mpr; right
                                          obtain ⟨heq1a, hz⟩ := Bool.and_eq_true_iff.mp heq1
                                          apply Bool.and_eq_true_iff.mpr; refine ⟨heq1a, ?_⟩
                                          cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hz ⊢ <;> omega
                    | cons _ _ =>
                      cases rrr2 <;> cases rrr3 <;> try (simp [pathBetween2D] at hcr; done)
                      cases q with
                      | nil => simp [checkPathPosCmp2D]
                      | cons q1 qr =>
                        unfold checkPathPosCmp2D at hc ⊢; dsimp only at hc ⊢
                        by_cases h1 : q1 < a1
                        · rw [if_pos h1]
                        · rw [if_neg h1] at hc ⊢
                          by_cases h2 : a1 < q1
                          · rw [if_pos h2] at hc; cases hc
                          · rw [if_neg h2] at hc ⊢
                            cases qr with
                            | nil => simp
                            | cons q2 qrr =>
                              cases k0₁? <;> cases k0₂? <;> try cases hc
                              dsimp only at hc ⊢
                              rcases Bool.or_eq_true_iff.mp hc with hlt0 | heq0
                              · exact Bool.or_eq_true_iff.mpr (Or.inl hlt0)
                              · apply Bool.or_eq_true_iff.mpr; right
                                obtain ⟨heq0a, hcmp⟩ := Bool.and_eq_true_iff.mp heq0
                                apply Bool.and_eq_true_iff.mpr; refine ⟨heq0a, ?_⟩
                                by_cases hb1 : q2 < b1
                                · rw [if_pos hb1]
                                · rw [if_neg hb1] at hcmp ⊢
                                  by_cases hb2 : b1 < q2
                                  · rw [if_pos hb2] at hcmp; cases hcmp
                                  · rw [if_neg hb2] at hcmp ⊢
                                    cases qrr with
                                    | nil => simp
                                    | cons _ _ => cases hcmp

structure SyncKey2D where
  grpIdx      : Nat
  syncPath    : List Nat
  syncPathHi  : List Nat
  donePath    : List Nat
  doneDelta   : Nat
  engine      : Bool
  hasOuter    : Bool
  outerMod    : Nat
  outerTripsQ : ℤ
  outerTripsC : ℤ
  hasInner    : Bool
  innerMod    : Nat
  xMax        : Nat
  r0          : Nat
  r1          : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def SyncKey2D.matches (a : SharedAccessSummary) (info : AccessInfo2D) (r0 r1 xMax : Nat) (sk : SyncKey2D) : Bool :=
  info.grpIdx == sk.grpIdx &&
  pathBetween2D sk.syncPath a.syncPath sk.syncPathHi &&
  a.donePath == sk.donePath &&
  a.doneDelta == sk.doneDelta &&
  a.engine == sk.engine &&
  info.hasOuter == sk.hasOuter &&
  info.outerMod == sk.outerMod &&
  info.outerTripsQ == sk.outerTripsQ &&
  info.outerTripsC == sk.outerTripsC &&
  info.hasInner == sk.hasInner &&
  info.innerMod == sk.innerMod &&
  xMax == sk.xMax &&
  r0 == sk.r0 &&
  r1 == sk.r1

private def dummyEpoch2D : AccessEpoch :=
  { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0 }

def SyncKey2D.toDummySrc (sk : SyncKey2D) : SharedAccessSummary :=
  { id := 0, site := 0, group := sk.grpIdx, write := false, engine := sk.engine,
    guard := .const 1, addr := .const 0, bytes := 1, epoch := dummyEpoch2D,
    syncPath := sk.syncPathHi, donePath := sk.donePath, doneDelta := sk.doneDelta }

def SyncKey2D.toDummyDst (sk : SyncKey2D) : SharedAccessSummary :=
  { id := 0, site := 0, group := sk.grpIdx, write := false, engine := sk.engine,
    guard := .const 1, addr := .const 0, bytes := 1, epoch := dummyEpoch2D,
    syncPath := sk.syncPath, donePath := sk.donePath, doneDelta := sk.doneDelta }

def SyncKey2D.toDummyInfo (sk : SyncKey2D) : AccessInfo2D :=
  { guardIdx := 0, grpIdx := sk.grpIdx, hasOuter := sk.hasOuter, outerMod := sk.outerMod,
    outerTripsQ := sk.outerTripsQ, outerTripsC := sk.outerTripsC,
    hasInner := sk.hasInner, innerK := 0, innerMod := sk.innerMod }

def isPureSyncEqRule2D : EqRule2D → Bool
  | .syncChain _ _ => true
  | _ => false

def isPureSyncOuterEqRule2D : OuterEqRule2D → Bool
  | .eq er => isPureSyncEqRule2D er
  | .innerSplit _ _ _ _ midRules => midRules.all (fun p => isPureSyncEqRule2D p.2)
  | .innerMatrix _ _ cells => cells.all (fun p => isPureSyncEqRule2D p.2.2)

def isPureSyncPairRule2D : PairRule2D → Bool
  | .exactDisj .. => false
  | .syncOneDir _ _ => true
  | .loopSplit2D _ _ _ _ midRules => midRules.all (fun p => isPureSyncOuterEqRule2D p.2)
  | .loopSplit2DMat _ _ fwdRule bwdRule midRules =>
    isPureSyncOuterEqRule2D fwdRule && isPureSyncOuterEqRule2D bwdRule && midRules.all (fun p => isPureSyncOuterEqRule2D p.2)
  | .constOuterMatrix _ _ cells => cells.all (fun p => isPureSyncOuterEqRule2D p.2.2)

def checkChainForSyncKey2D (S : DlfSummary) (gMetas : List GroupLoopMeta2D)
    (anchors : ChunkTable2D Anchor2D) (jDom xDom : LinDom3) (dir : Bool)
    (sk₁ sk₂ : SyncKey2D) (ch : Chain2D) : Bool :=
  let skS := if dir then sk₁ else sk₂
  let copyGuard : Bool :=
    match ch.wgBridge?, ch.hops.head? with
    | none, some hF =>
      match ChunkTable2D.get anchors hF.srcId with
      | some aF => !(skS.engine && aF.isCopy) || (skS.syncPath == skS.syncPathHi)
      | none => false
    | _, _ => true
  copyGuard &&
  if dir then
    checkChainForPair2D S gMetas anchors jDom xDom true
      sk₁.toDummySrc sk₁.toDummyInfo sk₁.r0 sk₁.r1
      sk₂.toDummyDst sk₂.toDummyInfo sk₂.r0 sk₂.r1 ch
  else
    checkChainForPair2D S gMetas anchors jDom xDom false
      sk₁.toDummyDst sk₁.toDummyInfo sk₁.r0 sk₁.r1
      sk₂.toDummySrc sk₂.toDummyInfo sk₂.r0 sk₂.r1 ch

private theorem checkChainForSyncKey2D_implies {S : DlfSummary} {gMetas : List GroupLoopMeta2D}
    {anchors : ChunkTable2D Anchor2D} {jDom xDom : LinDom3} {dir : Bool}
    {a₁ : SharedAccessSummary} {info₁ : AccessInfo2D} {r0₁ r1₁ xMax₁ : Nat} {sk₁ : SyncKey2D}
    {a₂ : SharedAccessSummary} {info₂ : AccessInfo2D} {r0₂ r1₂ xMax₂ : Nat} {sk₂ : SyncKey2D}
    {ch : Chain2D}
    (hm₁ : sk₁.matches a₁ info₁ r0₁ r1₁ xMax₁ = true)
    (hm₂ : sk₂.matches a₂ info₂ r0₂ r1₂ xMax₂ = true)
    (hchk : checkChainForSyncKey2D S gMetas anchors jDom xDom dir sk₁ sk₂ ch = true) :
    checkChainForPair2D S gMetas anchors jDom xDom dir a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ ch = true := by
  have helper : ∀ (aS aD : SharedAccessSummary) (infoS infoD : AccessInfo2D) (r0S r1S xMS r0D r1D xMD : Nat)
      (skS skD : SyncKey2D) (sideS sideD : Bool),
      skS.matches aS infoS r0S r1S xMS = true →
      skD.matches aD infoD r0D r1D xMD = true →
      (match ch.wgBridge?, ch.hops.head? with
       | none, some hF =>
         match ChunkTable2D.get anchors hF.srcId with
         | some aF => !(skS.engine && aF.isCopy) || (skS.syncPath == skS.syncPathHi)
         | none => false
       | _, _ => true) = true →
      checkChain2D S gMetas anchors jDom xDom ch = true →
      (match ch.hops.head?, ch.hops.getLast? with
       | some hF, some hL =>
         match ChunkTable2D.get anchors hF.srcId, ChunkTable2D.get anchors hL.dstId with
         | some aF, some aL =>
           let (k0D?, k1D?) := sideIterExprs2D sideD skD.toDummyInfo skD.r0 skD.r1 0
           let (k0L?, k1L?) := anchorIterExprs2D gMetas aL hL.dstJRef hL.dstXRef
           let startOk := aL.grpIdx == skD.toDummyInfo.grpIdx && !aL.isCopy &&
             checkPathPosCmp2D true jDom xDom aL.path k0L? k1L? skD.toDummyDst.syncPath k0D? k1D?
           let doneOk :=
             match ch.wgBridge? with
             | none =>
               aF.grpIdx == skS.toDummyInfo.grpIdx &&
               let (k0F?, k1F?) := anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef
               if skS.toDummySrc.engine then
                 if aF.isCopy then
                   let (k0S?, k1S?) := sideIterExprs2D sideS skS.toDummyInfo skS.r0 skS.r1 0
                   (aF.path == skS.toDummySrc.syncPath ||
                    (!skS.toDummySrc.donePath.isEmpty && !S.hasCopyOpAt skS.toDummyInfo.grpIdx skS.toDummySrc.syncPath && aF.path == skS.toDummySrc.donePath)) &&
                   (match skS.toDummyInfo.hasOuter, aF.sec == 1 with
                    | false, false => true
                    | true, true =>
                      match k0F?, k0S? with
                      | some eF0, some eS0 => eF0.leOn eS0 jDom && eS0.leOn eF0 jDom
                      | _, _ => false
                    | _, _ => false) &&
                   (match skS.toDummyInfo.hasInner, aF.sec == 1 && aF.innerIdx?.isSome with
                    | false, false => true
                    | true, true =>
                      match k1F?, k1S? with
                      | some eF1, some eS1 => eF1.leOn eS1 xDom && eS1.leOn eF1 xDom
                      | _, _ => false
                    | _, _ => false)
                 else
                   let (k0Sd?, k1Sd?) := sideIterExprs2D sideS skS.toDummyInfo skS.r0 skS.r1 skS.toDummySrc.doneDelta
                   !skS.toDummySrc.donePath.isEmpty && !S.hasCopyOpInGroup skS.toDummyInfo.grpIdx &&
                   checkPathPosCmp2D false jDom xDom skS.toDummySrc.donePath k0Sd? k1Sd? aF.path k0F? k1F?
               else
                 let (k0S?, k1S?) := sideIterExprs2D sideS skS.toDummyInfo skS.r0 skS.r1 0
                 !aF.isCopy &&
                 checkPathPosCmp2D false jDom xDom skS.toDummySrc.syncPath k0S? k1S? aF.path k0F? k1F?
             | some wb =>
               skS.toDummySrc.engine && !S.hasCopyOpInGroup skS.toDummyInfo.grpIdx &&
               match ChunkTable2D.get anchors wb.issId with
               | none => false
               | some aI =>
                 let (k0S?, k1S?) := sideIterExprs2D sideS skS.toDummyInfo skS.r0 skS.r1 0
                 let (k0I?, k1I?) := anchorIterExprs2D gMetas aI wb.issJRef wb.issXRef
                 aI.grpIdx == skS.toDummyInfo.grpIdx &&
                 checkPathPosCmp2D false jDom xDom skS.toDummySrc.syncPath k0S? k1S? aI.path k0I? k1I?
           startOk && doneOk
         | _, _ => false
       | _, _ => false) = true →
      (match ch.hops.head?, ch.hops.getLast? with
       | some hF, some hL =>
         match ChunkTable2D.get anchors hF.srcId, ChunkTable2D.get anchors hL.dstId with
         | some aF, some aL =>
           let (k0D?, k1D?) := sideIterExprs2D sideD infoD r0D r1D 0
           let (k0L?, k1L?) := anchorIterExprs2D gMetas aL hL.dstJRef hL.dstXRef
           let startOk := aL.grpIdx == infoD.grpIdx && !aL.isCopy &&
             checkPathPosCmp2D true jDom xDom aL.path k0L? k1L? aD.syncPath k0D? k1D?
           let doneOk :=
             match ch.wgBridge? with
             | none =>
               aF.grpIdx == infoS.grpIdx &&
               let (k0F?, k1F?) := anchorIterExprs2D gMetas aF hF.srcJRef hF.srcXRef
               if aS.engine then
                 if aF.isCopy then
                   let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
                   (aF.path == aS.syncPath ||
                    (!aS.donePath.isEmpty && !S.hasCopyOpAt infoS.grpIdx aS.syncPath && aF.path == aS.donePath)) &&
                   (match infoS.hasOuter, aF.sec == 1 with
                    | false, false => true
                    | true, true =>
                      match k0F?, k0S? with
                      | some eF0, some eS0 => eF0.leOn eS0 jDom && eS0.leOn eF0 jDom
                      | _, _ => false
                    | _, _ => false) &&
                   (match infoS.hasInner, aF.sec == 1 && aF.innerIdx?.isSome with
                    | false, false => true
                    | true, true =>
                      match k1F?, k1S? with
                      | some eF1, some eS1 => eF1.leOn eS1 xDom && eS1.leOn eF1 xDom
                      | _, _ => false
                    | _, _ => false)
                 else
                   let (k0Sd?, k1Sd?) := sideIterExprs2D sideS infoS r0S r1S aS.doneDelta
                   !aS.donePath.isEmpty && !S.hasCopyOpInGroup infoS.grpIdx &&
                   checkPathPosCmp2D false jDom xDom aS.donePath k0Sd? k1Sd? aF.path k0F? k1F?
               else
                 let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
                 !aF.isCopy &&
                 checkPathPosCmp2D false jDom xDom aS.syncPath k0S? k1S? aF.path k0F? k1F?
             | some wb =>
               aS.engine && !S.hasCopyOpInGroup infoS.grpIdx &&
               match ChunkTable2D.get anchors wb.issId with
               | none => false
               | some aI =>
                 let (k0S?, k1S?) := sideIterExprs2D sideS infoS r0S r1S 0
                 let (k0I?, k1I?) := anchorIterExprs2D gMetas aI wb.issJRef wb.issXRef
                 aI.grpIdx == infoS.grpIdx &&
                 checkPathPosCmp2D false jDom xDom aS.syncPath k0S? k1S? aI.path k0I? k1I?
           startOk && doneOk
         | _, _ => false
       | _, _ => false) = true := by
    intro aS aD infoS infoD r0S r1S xMS r0D r1D xMD skS skD sideS sideD hms hmd hcg _ hbody
    simp only [SyncKey2D.matches, Bool.and_eq_true, beq_iff_eq] at hms hmd
    rcases hms with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgS, hspS⟩, hdpS⟩, hddS⟩, heS⟩, hoS⟩, homS⟩, hqS⟩, hcS⟩, hiS⟩, himS⟩, _⟩, hr0S⟩, hr1S⟩
    rcases hmd with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgD, hspD⟩, hdpD⟩, hddD⟩, heD⟩, hoD⟩, homD⟩, hqD⟩, hcD⟩, hiD⟩, himD⟩, _⟩, hr0D⟩, hr1D⟩
    cases hhd : ch.hops.head? with
    | none => rw [hhd] at hbody; cases hbody
    | some hF =>
      cases hlt : ch.hops.getLast? with
      | none => rw [hhd, hlt] at hbody; cases hbody
      | some hL =>
        rw [hhd, hlt] at hbody; dsimp only at hbody ⊢
        cases haF : ChunkTable2D.get anchors hF.srcId with
        | none => rw [haF] at hbody; cases hbody
        | some aF =>
          cases haL : ChunkTable2D.get anchors hL.dstId with
          | none => rw [haF, haL] at hbody; cases hbody
          | some aL =>
            rw [haF, haL] at hbody; dsimp only at hbody ⊢
            obtain ⟨hst, hdn⟩ := Bool.and_eq_true_iff.mp hbody
            apply Bool.and_eq_true_iff.mpr; constructor
            · simp only [Bool.and_eq_true, SyncKey2D.toDummyInfo, SyncKey2D.toDummyDst, sideIterExprs2D] at hst ⊢
              rw [hgD, hoD, homD, hiD, himD, hr0D, hr1D]
              exact ⟨hst.1, checkPathPosCmp2D_mono_right hspD hst.2⟩
            · cases hwb : ch.wgBridge? with
              | none =>
                rw [hwb] at hdn hcg; rw [hhd] at hcg; dsimp only at hdn hcg ⊢; rw [haF] at hcg; dsimp only at hcg
                simp only [SyncKey2D.toDummyInfo, SyncKey2D.toDummySrc, sideIterExprs2D] at hdn ⊢
                rw [hgS, heS, hoS, homS, hiS, himS, hr0S, hr1S, hdpS, hddS]
                obtain ⟨hgF, hdn2⟩ := Bool.and_eq_true_iff.mp hdn
                apply Bool.and_eq_true_iff.mpr; refine ⟨hgF, ?_⟩
                cases heng : skS.engine with
                | true =>
                  simp only [heng, ↓reduceIte] at hdn2 hcg ⊢
                  cases hcp : aF.isCopy with
                  | true =>
                    simp only [hcp, ↓reduceIte, Bool.and_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hdn2 hcg ⊢
                    have hpeq := pathBetween2D_eq_of_lo_eq_hi hcg hspS
                    rw [hpeq, hcg]; exact hdn2
                  | false =>
                    simp only [hcp, Bool.false_eq_true, ↓reduceIte] at hdn2 ⊢; exact hdn2
                | false =>
                  simp only [heng, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hdn2 ⊢
                  exact ⟨hdn2.1, checkPathPosCmp2D_mono_left hspS hdn2.2⟩
              | some wb =>
                rw [hwb] at hdn; dsimp only at hdn ⊢
                simp only [SyncKey2D.toDummyInfo, SyncKey2D.toDummySrc, sideIterExprs2D] at hdn ⊢
                rw [heS, hgS, hoS, homS, hiS, himS, hr0S, hr1S]
                obtain ⟨he1, hdn2⟩ := Bool.and_eq_true_iff.mp hdn
                apply Bool.and_eq_true_iff.mpr; refine ⟨he1, ?_⟩
                cases haI : ChunkTable2D.get anchors wb.issId with
                | none => rw [haI] at hdn2; cases hdn2
                | some aI =>
                  rw [haI] at hdn2; dsimp only at hdn2 ⊢
                  obtain ⟨hgI, hcmp⟩ := Bool.and_eq_true_iff.mp hdn2
                  exact Bool.and_eq_true_iff.mpr ⟨hgI, checkPathPosCmp2D_mono_left hspS hcmp⟩
  unfold checkChainForSyncKey2D at hchk
  cases dir with
  | true =>
    simp only [↓reduceIte, Bool.and_eq_true] at hchk
    unfold checkChainForPair2D at hchk ⊢; simp only [↓reduceIte, Bool.and_eq_true] at hchk ⊢
    exact ⟨hchk.2.1, helper a₁ a₂ info₁ info₂ r0₁ r1₁ xMax₁ r0₂ r1₂ xMax₂ sk₁ sk₂ false true hm₁ hm₂ hchk.1 hchk.2.1 hchk.2.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    unfold checkChainForPair2D at hchk ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk ⊢
    exact ⟨hchk.2.1, helper a₂ a₁ info₂ info₁ r0₂ r1₂ xMax₂ r0₁ r1₁ xMax₁ sk₂ sk₁ true false hm₂ hm₁ hchk.1 hchk.2.1 hchk.2.2⟩

def checkEqRuleSyncKey2D (S : DlfSummary) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (jDom xDom : LinDom3) (sk₁ sk₂ : SyncKey2D) (rule : EqRule2D) : Bool :=
  match rule with
  | .syncChain dir ch => checkChainForSyncKey2D S gMetas anchors jDom xDom dir sk₁ sk₂ ch
  | _ => false

private theorem checkEqRuleSyncKey2D_implies {S : DlfSummary} {gMetas : List GroupLoopMeta2D}
    {anchors : ChunkTable2D Anchor2D} {jDom xDom : LinDom3}
    {sameIdx itEq itDiff : Bool}
    {a₁ : SharedAccessSummary} {info₁ : AccessInfo2D} {r0₁ r1₁ xMax₁ : Nat} {ge₁ : GuardEntry} {prof₁ : AddrProfile} {sk₁ : SyncKey2D}
    {a₂ : SharedAccessSummary} {info₂ : AccessInfo2D} {r0₂ r1₂ xMax₂ : Nat} {ge₂ : GuardEntry} {prof₂ : AddrProfile} {sk₂ : SyncKey2D}
    {rule : EqRule2D}
    (hm₁ : sk₁.matches a₁ info₁ r0₁ r1₁ xMax₁ = true)
    (hm₂ : sk₂.matches a₂ info₂ r0₂ r1₂ xMax₂ = true)
    (hchk : checkEqRuleSyncKey2D S gMetas anchors jDom xDom sk₁ sk₂ rule = true) :
    checkEqRule2D S gMetas anchors jDom xDom sameIdx itEq itDiff
      a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ rule = true := by
  cases rule with
  | syncChain dir ch =>
    unfold checkEqRuleSyncKey2D at hchk
    unfold checkEqRule2D
    exact checkChainForSyncKey2D_implies hm₁ hm₂ hchk
  | exactDisj _ _ _ => cases hchk
  | singletonSelf => cases hchk

def checkOuterEqRuleSyncKey2D (S : DlfSummary) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (jDomEq : LinDom3) (sk₁ sk₂ : SyncKey2D) (rule : OuterEqRule2D) : Bool :=
  let xBox := baseInnerDom2D sk₁.xMax sk₂.xMax
  match rule with
  | .eq er =>
    checkEqRuleSyncKey2D S gMetas anchors jDomEq xBox sk₁ sk₂ er
  | .innerSplit dLo dHi fwdCh bwdCh midRules =>
    sk₁.hasInner && sk₂.hasInner && decide (dLo ≤ dHi) &&
    (let xBwd : LinDom3 := { xBox with lo1C := max 0 (-(dLo - 1)), hi2V1 := 1, hi2C := dLo - 1 }
     decide ((sk₂.xMax : ℤ) < 0) ||
     decide (dLo - 1 < 0 - (sk₁.xMax : ℤ)) ||
     checkChainForSyncKey2D S gMetas anchors jDomEq xBwd false sk₁ sk₂ bwdCh) &&
    (let xFwd : LinDom3 := { xBox with hi1C := min (sk₁.xMax : ℤ) ((sk₂.xMax : ℤ) - (dHi + 1)), lo2V1 := 1, lo2C := dHi + 1 }
     decide ((sk₂.xMax : ℤ) < dHi + 1) ||
     checkChainForSyncKey2D S gMetas anchors jDomEq xFwd true sk₁ sk₂ fwdCh) &&
    (let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let dx : ℤ := dLo + (k : ℤ)
       let xLo1 := max 0 (-dx)
       let xHi1 := min (sk₁.xMax : ℤ) ((sk₂.xMax : ℤ) - dx)
       if xHi1 < xLo1 then true
       else
         let xEq : LinDom3 := { qMax := 1, lo1C := xLo1, hi1C := xHi1, lo2V1 := 1, lo2C := dx, hi2V1 := 1, hi2C := dx }
         match midRules.lookup dx with
         | none => false
         | some er => checkEqRuleSyncKey2D S gMetas anchors jDomEq xEq sk₁ sk₂ er)
  | .innerMatrix nx1 nx2 cells =>
    decide (sk₁.xMax < nx1) && decide (sk₂.xMax < nx2) &&
    (List.range nx1).all fun c1 =>
      (List.range nx2).all fun c2 =>
        if sk₁.xMax < c1 || sk₂.xMax < c2 then true
        else
          let xPt : LinDom3 := { qMax := 1, lo1C := (c1 : ℤ), hi1C := (c1 : ℤ), lo2C := (c2 : ℤ), hi2C := (c2 : ℤ) }
          match cells.find? (fun p => p.1 == c1 && p.2.1 == c2) with
          | none => false
          | some (_, _, er) => checkEqRuleSyncKey2D S gMetas anchors jDomEq xPt sk₁ sk₂ er

private theorem checkOuterEqRuleSyncKey2D_implies {S : DlfSummary} {gMetas : List GroupLoopMeta2D}
    {anchors : ChunkTable2D Anchor2D} {jDomEq : LinDom3}
    {sameIdx oEq oDiff : Bool}
    {a₁ : SharedAccessSummary} {info₁ : AccessInfo2D} {r0₁ r1₁ xMax₁ : Nat} {ge₁ : GuardEntry} {prof₁ : AddrProfile} {sk₁ : SyncKey2D}
    {a₂ : SharedAccessSummary} {info₂ : AccessInfo2D} {r0₂ r1₂ xMax₂ : Nat} {ge₂ : GuardEntry} {prof₂ : AddrProfile} {sk₂ : SyncKey2D}
    {rule : OuterEqRule2D}
    (hm₁ : sk₁.matches a₁ info₁ r0₁ r1₁ xMax₁ = true)
    (hm₂ : sk₂.matches a₂ info₂ r0₂ r1₂ xMax₂ = true)
    (hchk : checkOuterEqRuleSyncKey2D S gMetas anchors jDomEq sk₁ sk₂ rule = true) :
    checkOuterEqRule2D S gMetas anchors jDomEq sameIdx oEq oDiff xMax₁ xMax₂
      a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ rule = true := by
  have hm₁' := hm₁; have hm₂' := hm₂
  simp only [SyncKey2D.matches, Bool.and_eq_true, beq_iff_eq] at hm₁' hm₂'
  rcases hm₁' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hi1⟩, _⟩, hxm1⟩, _⟩, _⟩
  rcases hm₂' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hi2⟩, _⟩, hxm2⟩, _⟩, _⟩
  cases rule with
  | eq er =>
    unfold checkOuterEqRuleSyncKey2D at hchk
    unfold checkOuterEqRule2D; dsimp only at hchk ⊢
    rw [hxm1, hxm2]
    exact checkEqRuleSyncKey2D_implies hm₁ hm₂ hchk
  | innerSplit dLo dHi fwdCh bwdCh midRules =>
    unfold checkOuterEqRuleSyncKey2D at hchk
    unfold checkOuterEqRule2D; dsimp only at hchk ⊢
    rw [hi1, hi2, hxm1, hxm2]
    simp only [Bool.and_eq_true] at hchk ⊢
    refine ⟨⟨⟨hchk.1.1.1, ?_⟩, ?_⟩, ?_⟩
    · rcases Bool.or_eq_true_iff.mp hchk.1.1.2 with h12 | hch
      · exact Bool.or_eq_true_iff.mpr (Or.inl h12)
      · exact Bool.or_eq_true_iff.mpr (Or.inr (checkChainForSyncKey2D_implies hm₁ hm₂ hch))
    · rcases Bool.or_eq_true_iff.mp hchk.1.2 with h1 | hch
      · exact Bool.or_eq_true_iff.mpr (Or.inl h1)
      · exact Bool.or_eq_true_iff.mpr (Or.inr (checkChainForSyncKey2D_implies hm₁ hm₂ hch))
    · rw [List.all_eq_true] at hchk ⊢
      intro k hk
      have hck := hchk.2 k hk
      split_ifs at hck ⊢
      · rfl
      · cases hlk : midRules.lookup (dLo + ↑k) with
        | none => rw [hlk] at hck; cases hck
        | some er =>
          rw [hlk] at hck
          exact checkEqRuleSyncKey2D_implies hm₁ hm₂ hck
  | innerMatrix nx1 nx2 cells =>
    unfold checkOuterEqRuleSyncKey2D at hchk
    unfold checkOuterEqRule2D; dsimp only at hchk ⊢
    rw [hxm1, hxm2]
    simp only [Bool.and_eq_true] at hchk ⊢
    refine ⟨hchk.1, ?_⟩
    rw [List.all_eq_true] at hchk ⊢
    intro c1 hc1
    have hck1 := hchk.2 c1 hc1
    rw [List.all_eq_true] at hck1 ⊢
    intro c2 hc2
    have hck2 := hck1 c2 hc2
    split_ifs at hck2 ⊢
    · rfl
    · cases hfd : cells.find? (fun p => p.1 == c1 && p.2.1 == c2) with
      | none => rw [hfd] at hck2; cases hck2
      | some cell =>
        rcases cell with ⟨_, _, er⟩
        rw [hfd] at hck2
        exact checkEqRuleSyncKey2D_implies hm₁ hm₂ hck2

def checkPairRuleSyncKey2D (S : DlfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (sk₁ sk₂ : SyncKey2D) (rule : PairRule2D) : Bool :=
  let jBase := baseOuterDom2D qMax sk₁.toDummyInfo sk₁.r0 sk₂.toDummyInfo sk₂.r0
  let xBox := baseInnerDom2D sk₁.xMax sk₂.xMax
  match rule with
  | .exactDisj .. => false
  | .syncOneDir dir ch =>
    checkChainForSyncKey2D S gMetas anchors jBase xBox dir sk₁ sk₂ ch
  | .loopSplit2D dLo dHi fwdCh bwdCh midRules =>
    sk₁.hasOuter && sk₂.hasOuter && decide (dLo ≤ dHi) &&
    (let lo1CBwd := if jBase.lo2Q == jBase.lo1Q then max jBase.lo1C (jBase.lo2C - (dLo - 1)) else jBase.lo1C
     let jBwd : LinDom3 := { jBase with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 }
     checkChainForSyncKey2D S gMetas anchors jBwd xBox false sk₁ sk₂ bwdCh) &&
    (let hi1CFwd := if jBase.hi2Q == jBase.hi1Q then min jBase.hi1C (jBase.hi2C - (dHi + 1)) else jBase.hi1C
     let jFwd : LinDom3 := { jBase with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 }
     checkChainForSyncKey2D S gMetas anchors jFwd xBox true sk₁ sk₂ fwdCh) &&
    (let (h1Q, h1C) := outerSuperHi2D sk₁.toDummyInfo sk₁.r0
     let (h2Q, h2C) := outerSuperHi2D sk₂.toDummyInfo sk₂.r0
     let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let d : ℤ := dLo + (k : ℤ)
       let lo1C := max 0 (-d)
       let (eqHiQ, eqHiC) := if h1Q == h2Q then (h1Q, min h1C (h2C - d)) else (h1Q, h1C)
       let jEq : LinDom3 := { qMax := qMax, lo1Q := 0, lo1C := lo1C, hi1Q := eqHiQ, hi1C := eqHiC,
                              lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
       match midRules.lookup d with
       | none => false
       | some orule => checkOuterEqRuleSyncKey2D S gMetas anchors jEq sk₁ sk₂ orule)
  | .loopSplit2DMat dLo dHi fwdRule bwdRule midRules =>
    sk₁.hasOuter && sk₂.hasOuter && decide (dLo ≤ dHi) &&
    (let lo1CBwd := if jBase.lo2Q == jBase.lo1Q then max jBase.lo1C (jBase.lo2C - (dLo - 1)) else jBase.lo1C
     let jBwd : LinDom3 := { jBase with lo1C := lo1CBwd, hi2Q := 0, hi2V1 := 1, hi2C := dLo - 1 }
     checkOuterEqRuleSyncKey2D S gMetas anchors jBwd sk₁ sk₂ bwdRule) &&
    (let hi1CFwd := if jBase.hi2Q == jBase.hi1Q then min jBase.hi1C (jBase.hi2C - (dHi + 1)) else jBase.hi1C
     let jFwd : LinDom3 := { jBase with hi1C := hi1CFwd, lo2Q := 0, lo2V1 := 1, lo2C := dHi + 1 }
     checkOuterEqRuleSyncKey2D S gMetas anchors jFwd sk₁ sk₂ fwdRule) &&
    (let (h1Q, h1C) := outerSuperHi2D sk₁.toDummyInfo sk₁.r0
     let (h2Q, h2C) := outerSuperHi2D sk₂.toDummyInfo sk₂.r0
     let count := (dHi - dLo + 1).toNat
     (List.range count).all fun k =>
       let d : ℤ := dLo + (k : ℤ)
       let lo1C := max 0 (-d)
       let (eqHiQ, eqHiC) := if h1Q == h2Q then (h1Q, min h1C (h2C - d)) else (h1Q, h1C)
       let jEq : LinDom3 := { qMax := qMax, lo1Q := 0, lo1C := lo1C, hi1Q := eqHiQ, hi1C := eqHiC,
                              lo2Q := 0, lo2V1 := 1, lo2C := d, hi2Q := 0, hi2V1 := 1, hi2C := d }
       match midRules.lookup d with
       | none => false
       | some orule => checkOuterEqRuleSyncKey2D S gMetas anchors jEq sk₁ sk₂ orule)
  | .constOuterMatrix nj1 nj2 cells =>
    let (h1Q, h1C) := outerSuperHi2D sk₁.toDummyInfo sk₁.r0
    let (h2Q, h2C) := outerSuperHi2D sk₂.toDummyInfo sk₂.r0
    h1Q == 0 && h2Q == 0 && decide (h1C < (nj1 : ℤ)) && decide (h2C < (nj2 : ℤ)) &&
    (List.range nj1).all fun c1 =>
      (List.range nj2).all fun c2 =>
        if h1C < (c1 : ℤ) || h2C < (c2 : ℤ) then true
        else
          let jPt : LinDom3 := { qMax := qMax, lo1C := (c1 : ℤ), hi1C := (c1 : ℤ), lo2C := (c2 : ℤ), hi2C := (c2 : ℤ) }
          match cells.find? (fun p => p.1 == c1 && p.2.1 == c2) with
          | none => false
          | some (_, _, orule) => checkOuterEqRuleSyncKey2D S gMetas anchors jPt sk₁ sk₂ orule

theorem checkPairRuleSyncKey2D_implies {S : DlfSummary} {qMax : ℤ} {gMetas : List GroupLoopMeta2D}
    {anchors : ChunkTable2D Anchor2D} {sameIdx : Bool}
    {a₁ : SharedAccessSummary} {info₁ : AccessInfo2D} {r0₁ r1₁ xMax₁ : Nat} {ge₁ : GuardEntry} {prof₁ : AddrProfile} {sk₁ : SyncKey2D}
    {a₂ : SharedAccessSummary} {info₂ : AccessInfo2D} {r0₂ r1₂ xMax₂ : Nat} {ge₂ : GuardEntry} {prof₂ : AddrProfile} {sk₂ : SyncKey2D}
    {rule : PairRule2D}
    (hm₁ : sk₁.matches a₁ info₁ r0₁ r1₁ xMax₁ = true)
    (hm₂ : sk₂.matches a₂ info₂ r0₂ r1₂ xMax₂ = true)
    (hchk : checkPairRuleSyncKey2D S qMax gMetas anchors sk₁ sk₂ rule = true) :
    checkPairRule2D S qMax gMetas anchors sameIdx xMax₁ xMax₂
      a₁ info₁ r0₁ r1₁ ge₁ prof₁ a₂ info₂ r0₂ r1₂ ge₂ prof₂ rule = true := by
  have hm₁' := hm₁; have hm₂' := hm₂
  simp only [SyncKey2D.matches, Bool.and_eq_true, beq_iff_eq] at hm₁' hm₂'
  rcases hm₁' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, ho1⟩, hom1⟩, hq1⟩, hc1⟩, _⟩, _⟩, hxm1⟩, hr01⟩, _⟩
  rcases hm₂' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, ho2⟩, hom2⟩, hq2⟩, hc2⟩, _⟩, _⟩, hxm2⟩, hr02⟩, _⟩
  have hsh1 : outerSuperHi2D info₁ r0₁ = outerSuperHi2D sk₁.toDummyInfo sk₁.r0 := by
    unfold outerSuperHi2D SyncKey2D.toDummyInfo; rw [ho1, hom1, hq1, hc1, hr01]
  have hsh2 : outerSuperHi2D info₂ r0₂ = outerSuperHi2D sk₂.toDummyInfo sk₂.r0 := by
    unfold outerSuperHi2D SyncKey2D.toDummyInfo; rw [ho2, hom2, hq2, hc2, hr02]
  have hjb : baseOuterDom2D qMax info₁ r0₁ info₂ r0₂ =
      baseOuterDom2D qMax sk₁.toDummyInfo sk₁.r0 sk₂.toDummyInfo sk₂.r0 := by
    unfold baseOuterDom2D; rw [hsh1, hsh2]
  cases rule with
  | exactDisj _ _ _ => cases hchk
  | syncOneDir dir ch =>
    unfold checkPairRuleSyncKey2D at hchk
    unfold checkPairRule2D; dsimp only at hchk ⊢
    rw [hjb, hxm1, hxm2]
    exact checkChainForSyncKey2D_implies hm₁ hm₂ hchk
  | loopSplit2D dLo dHi fwdCh bwdCh midRules =>
    unfold checkPairRuleSyncKey2D at hchk
    unfold checkPairRule2D; dsimp only at hchk ⊢
    rw [hjb, hsh1, hsh2, ho1, ho2, hxm1, hxm2]
    simp only [Bool.and_eq_true] at hchk ⊢
    refine ⟨⟨⟨hchk.1.1.1, checkChainForSyncKey2D_implies hm₁ hm₂ hchk.1.1.2⟩,
            checkChainForSyncKey2D_implies hm₁ hm₂ hchk.1.2⟩, ?_⟩
    rw [List.all_eq_true] at hchk ⊢
    intro k hk
    have hck := hchk.2 k hk
    cases hlk : midRules.lookup (dLo + ↑k) with
    | none => rw [hlk] at hck; cases hck
    | some orule =>
      rw [hlk] at hck
      exact checkOuterEqRuleSyncKey2D_implies (hxm1 ▸ hm₁) (hxm2 ▸ hm₂) hck
  | loopSplit2DMat dLo dHi fwdRule bwdRule midRules =>
    unfold checkPairRuleSyncKey2D at hchk
    unfold checkPairRule2D; dsimp only at hchk ⊢
    rw [hjb, hsh1, hsh2, ho1, ho2]
    simp only [Bool.and_eq_true] at hchk ⊢
    refine ⟨⟨⟨hchk.1.1.1, checkOuterEqRuleSyncKey2D_implies hm₁ hm₂ hchk.1.1.2⟩,
            checkOuterEqRuleSyncKey2D_implies hm₁ hm₂ hchk.1.2⟩, ?_⟩
    rw [List.all_eq_true] at hchk ⊢
    intro k hk
    have hck := hchk.2 k hk
    cases hlk : midRules.lookup (dLo + ↑k) with
    | none => rw [hlk] at hck; cases hck
    | some orule =>
      rw [hlk] at hck
      exact checkOuterEqRuleSyncKey2D_implies hm₁ hm₂ hck
  | constOuterMatrix nj1 nj2 cells =>
    unfold checkPairRuleSyncKey2D at hchk
    unfold checkPairRule2D; dsimp only at hchk ⊢
    rw [hsh1, hsh2]
    simp only [Bool.and_eq_true] at hchk ⊢
    refine ⟨hchk.1, ?_⟩
    rw [List.all_eq_true] at hchk ⊢
    intro c1 hc1
    have hck1 := hchk.2 c1 hc1
    rw [List.all_eq_true] at hck1 ⊢
    intro c2 hc2
    have hck2 := hck1 c2 hc2
    split_ifs at hck2 ⊢
    · rfl
    · cases hfd : cells.find? (fun p => p.1 == c1 && p.2.1 == c2) with
      | none => rw [hfd] at hck2; cases hck2
      | some cell =>
        rcases cell with ⟨_, _, orule⟩
        rw [hfd] at hck2
        exact checkOuterEqRuleSyncKey2D_implies hm₁ hm₂ hck2

/-! #### Write-read partitioned two-pointer sweep-line -/

private def checkSweepOneVsList2D {α : Type} (chk : α → α → Bool) (bbLo bbHi : α → ℤ)
    (e₁ : α) : List α → Bool
  | [] => true
  | e₂ :: rest =>
    if decide (bbHi e₁ ≤ bbLo e₂) then true
    else
      (if decide (bbHi e₂ ≤ bbLo e₁) then true else chk e₁ e₂) &&
      checkSweepOneVsList2D chk bbLo bbHi e₁ rest

private def checkListSorted2D {α : Type} (bbLo : α → ℤ) : List α → Bool
  | [] => true
  | [_] => true
  | e₁ :: e₂ :: rest => decide (bbLo e₁ ≤ bbLo e₂) && checkListSorted2D bbLo (e₂ :: rest)

private theorem checkListSorted2D_le {α : Type} {bbLo : α → ℤ} :
    ∀ {xs : List α} {e₀ e : α},
      checkListSorted2D bbLo (e₀ :: xs) = true → e ∈ xs → bbLo e₀ ≤ bbLo e
  | [], _, _, _, he => by cases he
  | e₁ :: rest, e₀, e, h, he => by
    unfold checkListSorted2D at h
    obtain ⟨h01, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hle01 : bbLo e₀ ≤ bbLo e₁ := decide_eq_true_eq.mp h01
    rcases List.mem_cons.mp he with rfl | he'
    · exact hle01
    · exact le_trans hle01 (checkListSorted2D_le hrest he')

private theorem checkSweepOneVsList2D_sound {α : Type} {chk : α → α → Bool} {bbLo bbHi : α → ℤ}
    {e₁ : α} :
    ∀ {xs : List α} {e₂ : α},
      checkListSorted2D bbLo xs = true →
      checkSweepOneVsList2D chk bbLo bbHi e₁ xs = true →
      e₂ ∈ xs →
      bbHi e₁ ≤ bbLo e₂ ∨ bbHi e₂ ≤ bbLo e₁ ∨ chk e₁ e₂ = true
  | [], _, _, _, he => by cases he
  | e₀ :: rest, e₂, hSort, hSw, he => by
    unfold checkSweepOneVsList2D at hSw
    by_cases hstop : decide (bbHi e₁ ≤ bbLo e₀) = true
    · left
      have h0 : bbHi e₁ ≤ bbLo e₀ := decide_eq_true_eq.mp hstop
      rcases List.mem_cons.mp he with rfl | he'
      · exact h0
      · exact le_trans h0 (checkListSorted2D_le hSort he')
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hSw
      obtain ⟨hcur, hrest⟩ := Bool.and_eq_true_iff.mp hSw
      rcases List.mem_cons.mp he with rfl | he'
      · by_cases hd2 : decide (bbHi e₂ ≤ bbLo e₁) = true
        · exact Or.inr (Or.inl (decide_eq_true_eq.mp hd2))
        · simp only [hd2, Bool.false_eq_true, ↓reduceIte] at hcur; exact Or.inr (Or.inr hcur)
      · have hSortRest : checkListSorted2D bbLo rest = true := by
          cases rest with
          | nil => rfl
          | cons _ _ => exact (Bool.and_eq_true_iff.mp hSort).2
        exact checkSweepOneVsList2D_sound hSortRest hrest he'

private def dropDisjR2D {α : Type} (bbHi : α → ℤ) (wLo : ℤ) : List α → List α
  | [] => []
  | r :: rs => if decide (bbHi r ≤ wLo) then dropDisjR2D bbHi wLo rs else r :: rs

private theorem dropDisjR2D_sorted {α : Type} {bbLo bbHi : α → ℤ} {wLo : ℤ} :
    ∀ {rs : List α}, checkListSorted2D bbLo rs = true → checkListSorted2D bbLo (dropDisjR2D bbHi wLo rs) = true
  | [], h => h
  | r :: rs, h => by
    unfold dropDisjR2D
    by_cases hd : decide (bbHi r ≤ wLo) = true
    · simp only [hd, ↓reduceIte]
      have hrest : checkListSorted2D bbLo rs = true := by
        cases rs with
        | nil => rfl
        | cons _ _ => unfold checkListSorted2D at h; exact (Bool.and_eq_true_iff.mp h).2
      exact dropDisjR2D_sorted hrest
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact h

private theorem dropDisjR2D_mem_or {α : Type} {bbHi : α → ℤ} {wLo : ℤ} :
    ∀ {rs : List α} {r : α}, r ∈ rs → bbHi r ≤ wLo ∨ r ∈ dropDisjR2D bbHi wLo rs
  | [], _, h => by cases h
  | r0 :: rs, r, h => by
    unfold dropDisjR2D
    by_cases hd : decide (bbHi r0 ≤ wLo) = true
    · simp only [hd, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl (decide_eq_true_eq.mp hd)
      · exact dropDisjR2D_mem_or h'
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr h

private def checkSweepWR2D {α : Type} (chk : α → α → Bool) (bbLo bbHi : α → ℤ) : List α → List α → Bool
  | [], _ => true
  | w :: ws, rs =>
    let rs' := dropDisjR2D bbHi (bbLo w) rs
    checkSweepOneVsList2D chk bbLo bbHi w rs' &&
    checkSweepWR2D chk bbLo bbHi ws rs'

private theorem checkSweepWR2D_sound {α : Type} {chk : α → α → Bool} {bbLo bbHi : α → ℤ} :
    ∀ {ws rs : List α} {w r : α},
      checkListSorted2D bbLo ws = true →
      checkListSorted2D bbLo rs = true →
      checkSweepWR2D chk bbLo bbHi ws rs = true →
      w ∈ ws → r ∈ rs →
      bbHi w ≤ bbLo r ∨ bbHi r ≤ bbLo w ∨ chk w r = true
  | [], _, _, _, _, _, _, hw, _ => by cases hw
  | w₀ :: ws, rs, w, r, hSw, hSr, hWR, hw, hr => by
    unfold checkSweepWR2D at hWR; dsimp only at hWR
    obtain ⟨h1, hrest⟩ := Bool.and_eq_true_iff.mp hWR
    have hSr' : checkListSorted2D bbLo (dropDisjR2D bbHi (bbLo w₀) rs) = true := dropDisjR2D_sorted hSr
    rcases dropDisjR2D_mem_or (bbHi := bbHi) (wLo := bbLo w₀) hr with hhi0 | hr'
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact Or.inr (Or.inl hhi0)
      · exact Or.inr (Or.inl (le_trans hhi0 (checkListSorted2D_le hSw hw')))
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact checkSweepOneVsList2D_sound hSr' h1 hr'
      · have hSwRest : checkListSorted2D bbLo ws = true := by
          cases ws with
          | nil => rfl
          | cons _ _ => unfold checkListSorted2D at hSw; exact (Bool.and_eq_true_iff.mp hSw).2
        exact checkSweepWR2D_sound hSwRest hSr' hrest hw' hr'

private def checkSweepSorted2D {α : Type} (chk : α → α → Bool) (bbLo bbHi : α → ℤ) : List α → Bool
  | [] => true
  | [e₁] => chk e₁ e₁
  | e₁ :: e₂ :: rest =>
    decide (bbLo e₁ ≤ bbLo e₂) &&
    chk e₁ e₁ &&
    checkSweepOneVsList2D chk bbLo bbHi e₁ (e₂ :: rest) &&
    checkSweepSorted2D chk bbLo bbHi (e₂ :: rest)

private theorem checkSweepSorted2D_sorted {α : Type} {chk : α → α → Bool} {bbLo bbHi : α → ℤ} :
    ∀ {xs : List α}, checkSweepSorted2D chk bbLo bbHi xs = true → checkListSorted2D bbLo xs = true
  | [], _ => rfl
  | [_], _ => rfl
  | e₁ :: e₂ :: rest, h => by
    unfold checkSweepSorted2D at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.mp h0
    obtain ⟨hle, _⟩ := Bool.and_eq_true_iff.mp h1
    unfold checkListSorted2D
    exact Bool.and_eq_true_iff.mpr ⟨hle, checkSweepSorted2D_sorted hrest⟩

private theorem checkSweepSorted2D_pair {α : Type} {chk : α → α → Bool} {bbLo bbHi : α → ℤ} :
    ∀ {xs : List α} {e₁ e₂ : α},
      checkSweepSorted2D chk bbLo bbHi xs = true →
      e₁ ∈ xs → e₂ ∈ xs →
      bbHi e₁ ≤ bbLo e₂ ∨ bbHi e₂ ≤ bbLo e₁ ∨ chk e₁ e₂ = true ∨ chk e₂ e₁ = true
  | [], _, _, _, h1, _ => by cases h1
  | [e₀], e₁, e₂, h, h1, h2 => by
    simp only [List.mem_singleton] at h1 h2; subst h1 h2
    exact Or.inr (Or.inr (Or.inl h))
  | e₀ :: e₃ :: rest, e₁, e₂, h, h1, h2 => by
    unfold checkSweepSorted2D at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h0a, hIn⟩ := Bool.and_eq_true_iff.mp h0
    obtain ⟨_, hSelf⟩ := Bool.and_eq_true_iff.mp h0a
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact Or.inr (Or.inr (Or.inl hSelf))
      · rcases checkSweepOneVsList2D_sound (checkSweepSorted2D_sorted hrest) hIn h2' with hd1 | hd2 | hc
        · exact Or.inl hd1
        · exact Or.inr (Or.inl hd2)
        · exact Or.inr (Or.inr (Or.inl hc))
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rcases checkSweepOneVsList2D_sound (checkSweepSorted2D_sorted hrest) hIn h1' with hd1 | hd2 | hc
        · exact Or.inr (Or.inl hd1)
        · exact Or.inl hd2
        · exact Or.inr (Or.inr (Or.inr hc))
      · exact checkSweepSorted2D_pair hrest h1' h2'

/-! #### `CaseSpec2DFast`, rule-slice checker, and fast sweep-line checker -/

/-- Deduplicated rule entry: `(some (sk1, sk2), rule)` for pure-sync rules verified once via
`checkSyncRulesSlice2D`; `(none, rule)` for non-pure-sync fallback rules verified in the sweep-line. -/
abbrev RuleEntry2DFast := Option (Nat × Nat) × PairRule2D

structure CaseSpec2DFast where
  gMetas            : List GroupLoopMeta2D
  anchors           : Array Anchor2D
  caseDag           : SymDag
  caseOverrides     : List (Nat × ℤ)
  modKeys           : Array (IterModBind × IterModBind)
  guardSpecs        : Array GuardSpec
  addrSpecs         : Array ModAddrSpec
  accessInfos       : Array AccessInfo2D
  syncKeys          : Array SyncKey2D
  syncSlotIds       : Array (List Nat)
  ruleEntries       : Array RuleEntry2DFast
  rulesBySlot       : Array (List (List Nat))
  deadSlotGuardIdxs : Array (Array (Option Nat)) := #[]
  slotStride        : Nat := 32

def checkSyncRuleEntry2D (S : DlfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D)
    (ancTr : ChunkTable2D Anchor2D) (skTr : ChunkTable2D SyncKey2D)
    (entry : RuleEntry2DFast) : Bool :=
  match entry.1 with
  | none => true
  | some (sk1Id, sk2Id) =>
    match ChunkTable2D.get skTr sk1Id, ChunkTable2D.get skTr sk2Id with
    | some sk1, some sk2 =>
      checkPairRuleSyncKey2D S qMax gMetas ancTr sk1 sk2 entry.2
    | _, _ => false

private def checkSyncRulesRangeAux (S : DlfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D)
    (ancTr : ChunkTable2D Anchor2D) (skTr : ChunkTable2D SyncKey2D) (reTr : ChunkTable2D RuleEntry2DFast) :
    Nat → Nat → Bool
  | _, 0 => true
  | k, rem + 1 =>
    (match ChunkTable2D.get reTr k with
     | none => true
     | some entry => checkSyncRuleEntry2D S qMax gMetas ancTr skTr entry) &&
    checkSyncRulesRangeAux S qMax gMetas ancTr skTr reTr (k + 1) rem

private theorem checkSyncRulesRangeAux_get {S : DlfSummary} {qMax : ℤ} {gMetas : List GroupLoopMeta2D}
    {ancTr : ChunkTable2D Anchor2D} {skTr : ChunkTable2D SyncKey2D} {reTr : ChunkTable2D RuleEntry2DFast} :
    ∀ {k0 rem k : Nat} {entry : RuleEntry2DFast},
      checkSyncRulesRangeAux S qMax gMetas ancTr skTr reTr k0 rem = true →
      k0 ≤ k → k < k0 + rem →
      ChunkTable2D.get reTr k = some entry →
      checkSyncRuleEntry2D S qMax gMetas ancTr skTr entry = true
  | _, 0, _, _, _, _, hlt, _ => by omega
  | k0, rem + 1, k, entry, h, hle, hlt, hget => by
    unfold checkSyncRulesRangeAux at h
    obtain ⟨h0, hrest⟩ := Bool.and_eq_true_iff.mp h
    by_cases heq : k = k0
    · subst heq; rw [hget] at h0; exact h0
    · exact checkSyncRulesRangeAux_get hrest (by omega) (by omega) hget

/-- Decidable verifier for a slice `[lo, hi)` of `spec.ruleEntries`, suitable for parallel sharding. -/
def checkSyncRulesSlice2D (S : DlfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D)
    (anchors : Array Anchor2D) (syncKeys : Array SyncKey2D) (ruleEntries : Array RuleEntry2DFast)
    (lo hi : Nat) : Bool :=
  ChunkTable2D.ofListK anchors.toList fun ancTr =>
  ChunkTable2D.ofListK syncKeys.toList fun skTr =>
  ChunkTable2D.ofListK ruleEntries.toList fun reTr =>
    checkSyncRulesRangeAux S qMax gMetas ancTr skTr reTr lo (hi - lo)

def SyncRulesValid2D (S : DlfSummary) (qMax : ℤ) (spec : CaseSpec2DFast) : Prop :=
  ∀ (k : Nat) (entry : RuleEntry2DFast), spec.ruleEntries[k]? = some entry →
    checkSyncRuleEntry2D S qMax spec.gMetas
      (ChunkTable2D.ofList spec.anchors.toList)
      (ChunkTable2D.ofList spec.syncKeys.toList) entry = true

def SyncRulesValidUpTo2D (S : DlfSummary) (qMax : ℤ) (spec : CaseSpec2DFast) (hi : Nat) : Prop :=
  ∀ (k : Nat) (entry : RuleEntry2DFast), k < hi → spec.ruleEntries[k]? = some entry →
    checkSyncRuleEntry2D S qMax spec.gMetas
      (ChunkTable2D.ofList spec.anchors.toList)
      (ChunkTable2D.ofList spec.syncKeys.toList) entry = true

theorem syncRulesValidUpTo2D_zero (S : DlfSummary) (qMax : ℤ) (spec : CaseSpec2DFast) :
    SyncRulesValidUpTo2D S qMax spec 0 := fun _ _ hk _ => by omega

theorem syncRulesValidUpTo2D_step {S : DlfSummary} {qMax : ℤ} {spec : CaseSpec2DFast} {lo hi : Nat}
    (hprev : SyncRulesValidUpTo2D S qMax spec lo)
    (hslice : checkSyncRulesSlice2D S qMax spec.gMetas spec.anchors spec.syncKeys spec.ruleEntries lo hi = true) :
    SyncRulesValidUpTo2D S qMax spec hi := by
  intro k entry hk hget
  by_cases hlt : k < lo
  · exact hprev k entry hlt hget
  · unfold checkSyncRulesSlice2D at hslice
    rw [ChunkTable2D.ofListK_eq, ChunkTable2D.ofListK_eq, ChunkTable2D.ofListK_eq] at hslice
    have hgetTr : ChunkTable2D.get (ChunkTable2D.ofList spec.ruleEntries.toList) k = some entry := by
      rw [ChunkTable2D.get_ofList, Array.getElem?_toList]; exact hget
    exact checkSyncRulesRangeAux_get hslice (by omega) (by omega) hgetTr

theorem syncRulesValid2D_of_upTo {S : DlfSummary} {qMax : ℤ} {spec : CaseSpec2DFast} {hi : Nat}
    (hle : spec.ruleEntries.size ≤ hi)
    (h : SyncRulesValidUpTo2D S qMax spec hi) :
    SyncRulesValid2D S qMax spec := by
  intro k entry hget
  have hlt : k < spec.ruleEntries.size := by
    have hL : spec.ruleEntries.toList[k]? = some entry := by simpa [Array.getElem?_toList] using hget
    have := (List.getElem?_eq_some_iff.mp hL).1
    simpa using this
  exact h k entry (by omega) hget

theorem syncRulesValid2D_of_slice {S : DlfSummary} {qMax : ℤ} {spec : CaseSpec2DFast}
    (h : checkSyncRulesSlice2D S qMax spec.gMetas spec.anchors spec.syncKeys spec.ruleEntries 0 spec.ruleEntries.size = true) :
    SyncRulesValid2D S qMax spec :=
  syncRulesValid2D_of_upTo (le_refl _) (syncRulesValidUpTo2D_step (syncRulesValidUpTo2D_zero S qMax spec) h)

private structure PhaseItemFast2D where
  idx    : Nat
  r0     : Nat
  r1     : Nat
  slot   : Nat
  xMax   : Nat
  skId   : Nat
  a      : SharedAccessSummary
  info   : AccessInfo2D
  ge     : GuardEntry
  prof   : AddrProfile
  bbLo   : ℤ
  bbHi   : ℤ
  bucket : List Nat
  mask?  : Option (Nat × Nat)

private def addR1ItemsFast2D (adTr : ChunkTable2D ModAddrEntry) (skTr : ChunkTable2D SyncKey2D) (i r0 : Nat)
    (a : SharedAccessSummary) (info : AccessInfo2D) (ge : GuardEntry)
    (skIds : List Nat) (slotBuckets : List (List Nat)) (deadSlots : Array (Option Nat)) :
    Nat → Nat → List PhaseItemFast2D → Option (List PhaseItemFast2D)
  | _, 0, acc => some acc
  | r1, rem + 1, acc =>
    match innerSuperMax2D info r1 with
    | none => addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots (Nat.add r1 1) rem acc
    | some xMax =>
      let s := r0 * info.innerMod + r1
      if (deadSlotAt2D deadSlots s).isSome then
        addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots (Nat.add r1 1) rem acc
      else
        match info.addrIdxs[s]?, info.bboxes[s]?, skIds[s]? with
        | some ai, some bb, some skId =>
          match ChunkTable2D.get adTr ai, ChunkTable2D.get skTr skId with
          | some ae, some sk =>
            if !sk.matches a info r0 r1 xMax then none
            else
              let bucket := (slotBuckets[s]?).getD []
              match optSlotMask2D info.needMask a.bytes bb.1 ae.prof with
              | none =>
                let it : PhaseItemFast2D :=
                  { idx := i, r0, r1, slot := s, xMax, skId, a, info, ge, prof := ae.prof,
                    bbLo := bb.1, bbHi := bb.2, bucket, mask? := none }
                addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots (Nat.add r1 1) rem (it :: acc)
              | some (mb, mm) =>
                forceNat2DK mb fun mb' => forceNat2DK mm fun mm' =>
                  let it : PhaseItemFast2D :=
                    { idx := i, r0, r1, slot := s, xMax, skId, a, info, ge, prof := ae.prof,
                      bbLo := bb.1, bbHi := bb.2, bucket, mask? := some (mb', mm') }
                  addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots (Nat.add r1 1) rem (it :: acc)
          | _, _ => none
        | _, _, _ => none

private theorem addR1ItemsFast2D_mem {adTr : ChunkTable2D ModAddrEntry} {skTr : ChunkTable2D SyncKey2D} {i r0 : Nat}
    {a : SharedAccessSummary} {info : AccessInfo2D} {ge : GuardEntry}
    {skIds : List Nat} {slotBuckets : List (List Nat)} {deadSlots : Array (Option Nat)} :
    ∀ {r1 rem : Nat} {acc res : List PhaseItemFast2D} {x : PhaseItemFast2D},
      addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots r1 rem acc = some res →
      x ∈ acc → x ∈ res
  | _, 0, _, _, _, h, hx => by unfold addR1ItemsFast2D at h; injection h with h'; subst h'; exact hx
  | r1, rem + 1, acc, res, x, h, hx => by
    unfold addR1ItemsFast2D at h
    cases hxm : innerSuperMax2D info r1 with
    | none => rw [hxm] at h; exact addR1ItemsFast2D_mem h hx
    | some xMax =>
      rw [hxm] at h; dsimp only at h
      split_ifs at h
      · exact addR1ItemsFast2D_mem h hx
      · cases hai : info.addrIdxs[r0 * info.innerMod + r1]? with
        | none => rw [hai] at h; cases h
        | some ai =>
          cases hbb : info.bboxes[r0 * info.innerMod + r1]? with
          | none => rw [hai, hbb] at h; cases h
          | some bb =>
            cases hskid : skIds[r0 * info.innerMod + r1]? with
            | none => rw [hai, hbb, hskid] at h; cases h
            | some skId =>
              rw [hai, hbb, hskid] at h; dsimp only at h
              cases hae : ChunkTable2D.get adTr ai with
              | none => rw [hae] at h; cases h
              | some ae =>
                cases hsk : ChunkTable2D.get skTr skId with
                | none => rw [hae, hsk] at h; cases h
                | some sk =>
                  rw [hae, hsk] at h; dsimp only at h
                  by_cases hmt : sk.matches a info r0 r1 xMax = true
                  · simp only [hmt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases hmk : optSlotMask2D info.needMask a.bytes bb.1 ae.prof with
                    | none =>
                      rw [hmk] at h; dsimp only at h
                      exact addR1ItemsFast2D_mem h (List.mem_cons_of_mem _ hx)
                    | some bm =>
                      rcases bm with ⟨mb, mm⟩
                      rw [hmk] at h; dsimp only at h
                      rw [forceNat2DK_eq, forceNat2DK_eq] at h
                      exact addR1ItemsFast2D_mem h (List.mem_cons_of_mem _ hx)
                  · have hmtF : sk.matches a info r0 r1 xMax = false := Bool.eq_false_iff.mpr hmt
                    simp only [hmtF, Bool.not_false, ↓reduceIte] at h; cases h

private theorem addR1ItemsFast2D_get {adTr : ChunkTable2D ModAddrEntry} {skTr : ChunkTable2D SyncKey2D} {i r0 : Nat}
    {a : SharedAccessSummary} {info : AccessInfo2D} {ge : GuardEntry}
    {skIds : List Nat} {slotBuckets : List (List Nat)} {deadSlots : Array (Option Nat)} :
    ∀ {r1₀ rem : Nat} {acc res : List PhaseItemFast2D}
      {r1 xMax ai : Nat} {bb : ℤ × ℤ} {ae : ModAddrEntry},
      addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots r1₀ rem acc = some res →
      r1₀ ≤ r1 → r1 < r1₀ + rem →
      innerSuperMax2D info r1 = some xMax →
      deadSlotAt2D deadSlots (r0 * info.innerMod + r1) = none →
      info.addrIdxs[r0 * info.innerMod + r1]? = some ai →
      info.bboxes[r0 * info.innerMod + r1]? = some bb →
      ChunkTable2D.get adTr ai = some ae →
      ∃ skId sk bucket,
        ChunkTable2D.get skTr skId = some sk ∧
        sk.matches a info r0 r1 xMax = true ∧
        PhaseItemFast2D.mk i r0 r1 (r0 * info.innerMod + r1) xMax skId a info ge ae.prof bb.1 bb.2 bucket
          (optSlotMask2D info.needMask a.bytes bb.1 ae.prof) ∈ res
  | _, 0, _, _, _, _, _, _, _, _, hle, hlt, _, _, _, _, _ => by omega
  | r1₀, rem + 1, acc, res, r1, xMax, ai, bb, ae, h, hle, hlt, hxm, hndead, hai, hbb, hae => by
    unfold addR1ItemsFast2D at h
    by_cases heq : r1 = r1₀
    · subst heq
      rw [hxm] at h; dsimp only at h
      rw [hndead] at h; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      cases hskid : skIds[r0 * info.innerMod + r1]? with
      | none => rw [hai, hbb, hskid] at h; cases h
      | some skId =>
        rw [hai, hbb, hskid] at h; dsimp only at h
        cases hsk : ChunkTable2D.get skTr skId with
        | none => rw [hae, hsk] at h; cases h
        | some sk =>
          rw [hae, hsk] at h; dsimp only at h
          by_cases hmt : sk.matches a info r0 r1 xMax = true
          · simp only [hmt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hmk : optSlotMask2D info.needMask a.bytes bb.1 ae.prof with
            | none =>
              rw [hmk] at h; dsimp only at h
              exact ⟨skId, sk, (slotBuckets[r0 * info.innerMod + r1]?).getD [], hsk, hmt,
                addR1ItemsFast2D_mem h List.mem_cons_self⟩
            | some bm =>
              rcases bm with ⟨mb, mm⟩
              rw [hmk] at h; dsimp only at h
              rw [forceNat2DK_eq, forceNat2DK_eq] at h
              exact ⟨skId, sk, (slotBuckets[r0 * info.innerMod + r1]?).getD [], hsk, hmt,
                addR1ItemsFast2D_mem h List.mem_cons_self⟩
          · have hmtF : sk.matches a info r0 r1 xMax = false := Bool.eq_false_iff.mpr hmt
            simp only [hmtF, Bool.not_false, ↓reduceIte] at h; cases h
    · have hgt : r1₀ + 1 ≤ r1 := by omega
      have hlt' : r1 < (r1₀ + 1) + rem := by omega
      cases hxm0 : innerSuperMax2D info r1₀ with
      | none => rw [hxm0] at h; exact addR1ItemsFast2D_get h hgt hlt' hxm hndead hai hbb hae
      | some xm0 =>
        rw [hxm0] at h; dsimp only at h
        split_ifs at h
        · exact addR1ItemsFast2D_get h hgt hlt' hxm hndead hai hbb hae
        · cases hai0 : info.addrIdxs[r0 * info.innerMod + r1₀]? with
          | none => rw [hai0] at h; cases h
          | some ai0 =>
            cases hbb0 : info.bboxes[r0 * info.innerMod + r1₀]? with
            | none => rw [hai0, hbb0] at h; cases h
            | some bb0 =>
              cases hskid0 : skIds[r0 * info.innerMod + r1₀]? with
              | none => rw [hai0, hbb0, hskid0] at h; cases h
              | some skId0 =>
                rw [hai0, hbb0, hskid0] at h; dsimp only at h
                cases hae0 : ChunkTable2D.get adTr ai0 with
                | none => rw [hae0] at h; cases h
                | some ae0 =>
                  cases hsk0 : ChunkTable2D.get skTr skId0 with
                  | none => rw [hae0, hsk0] at h; cases h
                  | some sk0 =>
                    rw [hae0, hsk0] at h; dsimp only at h
                    by_cases hmt0 : sk0.matches a info r0 r1₀ xm0 = true
                    · simp only [hmt0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases hmk0 : optSlotMask2D info.needMask a.bytes bb0.1 ae0.prof with
                      | none =>
                        rw [hmk0] at h; dsimp only at h
                        exact addR1ItemsFast2D_get h hgt hlt' hxm hndead hai hbb hae
                      | some bm0 =>
                        rcases bm0 with ⟨mb0, mm0⟩
                        rw [hmk0] at h; dsimp only at h
                        rw [forceNat2DK_eq, forceNat2DK_eq] at h
                        exact addR1ItemsFast2D_get h hgt hlt' hxm hndead hai hbb hae
                    · have hmt0F : sk0.matches a info r0 r1₀ xm0 = false := Bool.eq_false_iff.mpr hmt0
                      simp only [hmt0F, Bool.not_false, ↓reduceIte] at h; cases h

private def addR0ItemsFast2D (qMax : ℤ) (adTr : ChunkTable2D ModAddrEntry) (skTr : ChunkTable2D SyncKey2D) (i : Nat)
    (a : SharedAccessSummary) (info : AccessInfo2D) (ge : GuardEntry)
    (skIds : List Nat) (slotBuckets : List (List Nat)) (deadSlots : Array (Option Nat)) :
    Nat → Nat → List PhaseItemFast2D → Option (List PhaseItemFast2D)
  | _, 0, acc => some acc
  | r0, rem + 1, acc =>
    if isOuterPhaseDead2D qMax info r0 then
      addR0ItemsFast2D qMax adTr skTr i a info ge skIds slotBuckets deadSlots (Nat.add r0 1) rem acc
    else
      match addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots 0 info.innerMod acc with
      | none => none
      | some acc' => addR0ItemsFast2D qMax adTr skTr i a info ge skIds slotBuckets deadSlots (Nat.add r0 1) rem acc'

private theorem addR0ItemsFast2D_mem {qMax : ℤ} {adTr : ChunkTable2D ModAddrEntry} {skTr : ChunkTable2D SyncKey2D} {i : Nat}
    {a : SharedAccessSummary} {info : AccessInfo2D} {ge : GuardEntry}
    {skIds : List Nat} {slotBuckets : List (List Nat)} {deadSlots : Array (Option Nat)} :
    ∀ {r0 rem : Nat} {acc res : List PhaseItemFast2D} {x : PhaseItemFast2D},
      addR0ItemsFast2D qMax adTr skTr i a info ge skIds slotBuckets deadSlots r0 rem acc = some res →
      x ∈ acc → x ∈ res
  | _, 0, _, _, _, h, hx => by unfold addR0ItemsFast2D at h; injection h with h'; subst h'; exact hx
  | r0, rem + 1, acc, res, x, h, hx => by
    unfold addR0ItemsFast2D at h
    split_ifs at h
    · exact addR0ItemsFast2D_mem h hx
    · cases hr1 : addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots 0 info.innerMod acc with
      | none => rw [hr1] at h; cases h
      | some acc' =>
        rw [hr1] at h
        exact addR0ItemsFast2D_mem h (addR1ItemsFast2D_mem hr1 hx)

private theorem addR0ItemsFast2D_get {qMax : ℤ} {adTr : ChunkTable2D ModAddrEntry} {skTr : ChunkTable2D SyncKey2D} {i : Nat}
    {a : SharedAccessSummary} {info : AccessInfo2D} {ge : GuardEntry}
    {skIds : List Nat} {slotBuckets : List (List Nat)} {deadSlots : Array (Option Nat)} :
    ∀ {r0₀ rem : Nat} {acc res : List PhaseItemFast2D}
      {r0 r1 xMax ai : Nat} {bb : ℤ × ℤ} {ae : ModAddrEntry},
      addR0ItemsFast2D qMax adTr skTr i a info ge skIds slotBuckets deadSlots r0₀ rem acc = some res →
      r0₀ ≤ r0 → r0 < r0₀ + rem → r1 < info.innerMod →
      isOuterPhaseDead2D qMax info r0 = false →
      innerSuperMax2D info r1 = some xMax →
      deadSlotAt2D deadSlots (r0 * info.innerMod + r1) = none →
      info.addrIdxs[r0 * info.innerMod + r1]? = some ai →
      info.bboxes[r0 * info.innerMod + r1]? = some bb →
      ChunkTable2D.get adTr ai = some ae →
      ∃ skId sk bucket,
        ChunkTable2D.get skTr skId = some sk ∧
        sk.matches a info r0 r1 xMax = true ∧
        PhaseItemFast2D.mk i r0 r1 (r0 * info.innerMod + r1) xMax skId a info ge ae.prof bb.1 bb.2 bucket
          (optSlotMask2D info.needMask a.bytes bb.1 ae.prof) ∈ res
  | _, 0, _, _, _, _, _, _, _, _, _, hle, hlt, _, _, _, _, _, _, _ => by omega
  | r0₀, rem + 1, acc, res, r0, r1, xMax, ai, bb, ae, h, hle, hlt, hr1Lt, hnd, hxm, hndead, hai, hbb, hae => by
    unfold addR0ItemsFast2D at h
    by_cases heq : r0 = r0₀
    · subst heq
      rw [hnd] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hr1 : addR1ItemsFast2D adTr skTr i r0 a info ge skIds slotBuckets deadSlots 0 info.innerMod acc with
      | none => rw [hr1] at h; cases h
      | some acc' =>
        rw [hr1] at h
        obtain ⟨skId, sk, bkt, hsk, hmt, hmem⟩ := addR1ItemsFast2D_get hr1 (Nat.zero_le r1) (by omega) hxm hndead hai hbb hae
        exact ⟨skId, sk, bkt, hsk, hmt, addR0ItemsFast2D_mem h hmem⟩
    · have hgt : r0₀ + 1 ≤ r0 := by omega
      have hlt' : r0 < (r0₀ + 1) + rem := by omega
      split_ifs at h
      · exact addR0ItemsFast2D_get h hgt hlt' hr1Lt hnd hxm hndead hai hbb hae
      · cases hr1 : addR1ItemsFast2D adTr skTr i r0₀ a info ge skIds slotBuckets deadSlots 0 info.innerMod acc with
        | none => rw [hr1] at h; cases h
        | some acc' =>
          rw [hr1] at h
          exact addR0ItemsFast2D_get h hgt hlt' hr1Lt hnd hxm hndead hai hbb hae

private def collectPhaseItemsFast2DAux (qMax : ℤ)
    (gdTr : ChunkTable2D GuardEntry) (adTr : ChunkTable2D ModAddrEntry) (skTr : ChunkTable2D SyncKey2D) :
    Nat → List SharedAccessSummary → List AccessInfo2D → List (List Nat) → List (List (List Nat)) →
    List (Array (Option Nat)) →
    List PhaseItemFast2D → List PhaseItemFast2D → Option (List PhaseItemFast2D × List PhaseItemFast2D)
  | _, [], [], _, _, _, accW, accR => some (accW, accR)
  | i, a :: as, info :: infos, skIdss, sbss, deadss, accW, accR =>
    let skIds := skIdss.headD []
    let skRest := skIdss.tail
    let sbs := sbss.headD []
    let sbRest := sbss.tail
    let dSlots := deadss.headD #[]
    let dRest := deadss.tail
    match ChunkTable2D.get gdTr info.guardIdx with
    | none => none
    | some ge =>
      if ge.activeTids.isEmpty then
        collectPhaseItemsFast2DAux qMax gdTr adTr skTr (Nat.add i 1) as infos skRest sbRest dRest accW accR
      else if a.write then
        match addR0ItemsFast2D qMax adTr skTr i a info ge skIds sbs dSlots 0 info.outerMod accW with
        | none => none
        | some accW' =>
          collectPhaseItemsFast2DAux qMax gdTr adTr skTr (Nat.add i 1) as infos skRest sbRest dRest accW' accR
      else
        match addR0ItemsFast2D qMax adTr skTr i a info ge skIds sbs dSlots 0 info.outerMod accR with
        | none => none
        | some accR' =>
          collectPhaseItemsFast2DAux qMax gdTr adTr skTr (Nat.add i 1) as infos skRest sbRest dRest accW accR'
  | _, _, _, _, _, _, _, _ => none

private theorem collectPhaseItemsFast2DAux_mem {qMax : ℤ}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry} {skTr : ChunkTable2D SyncKey2D} :
    ∀ {i0 : Nat} {as : List SharedAccessSummary} {infos : List AccessInfo2D}
      {skIdss : List (List Nat)} {sbss : List (List (List Nat))}
      {deadss : List (Array (Option Nat))}
      {accW accR resW resR : List PhaseItemFast2D},
      collectPhaseItemsFast2DAux qMax gdTr adTr skTr i0 as infos skIdss sbss deadss accW accR = some (resW, resR) →
      (∀ x ∈ accW, x ∈ resW) ∧ (∀ x ∈ accR, x ∈ resR)
  | _, [], [], _, _, _, _, _, _, _, h => by
    unfold collectPhaseItemsFast2DAux at h; injection h with h'; cases h'
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  | _, [], _ :: _, _, _, _, _, _, _, _, h | _, _ :: _, [], _, _, _, _, _, _, _, h => by cases h
  | i0, a :: as, info :: infos, skIdss, sbss, deadss, accW, accR, resW, resR, h => by
    unfold collectPhaseItemsFast2DAux at h
    dsimp only at h
    cases hge : ChunkTable2D.get gdTr info.guardIdx with
    | none => rw [hge] at h; cases h
    | some ge =>
      rw [hge] at h; dsimp only at h
      split_ifs at h with hne hwr
      · exact collectPhaseItemsFast2DAux_mem h
      · cases hr0 : addR0ItemsFast2D qMax adTr skTr i0 a info ge (skIdss.headD []) (sbss.headD []) (deadss.headD #[]) 0 info.outerMod accW with
        | none => rw [hr0] at h; cases h
        | some accW' =>
          rw [hr0] at h
          have ih := collectPhaseItemsFast2DAux_mem h
          exact ⟨fun x hx => ih.1 x (addR0ItemsFast2D_mem hr0 hx), ih.2⟩
      · cases hr0 : addR0ItemsFast2D qMax adTr skTr i0 a info ge (skIdss.headD []) (sbss.headD []) (deadss.headD #[]) 0 info.outerMod accR with
        | none => rw [hr0] at h; cases h
        | some accR' =>
          rw [hr0] at h
          have ih := collectPhaseItemsFast2DAux_mem h
          exact ⟨ih.1, fun x hx => ih.2 x (addR0ItemsFast2D_mem hr0 hx)⟩

private theorem collectPhaseItemsFast2DAux_get {qMax : ℤ}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry} {skTr : ChunkTable2D SyncKey2D} :
    ∀ {i0 : Nat} {as : List SharedAccessSummary} {infos : List AccessInfo2D}
      {skIdss : List (List Nat)} {sbss : List (List (List Nat))}
      {deadss : List (Array (Option Nat))}
      {accW accR resW resR : List PhaseItemFast2D}
      {i r0 r1 xMax ai : Nat} {a : SharedAccessSummary} {info : AccessInfo2D}
      {ge : GuardEntry} {bb : ℤ × ℤ} {ae : ModAddrEntry},
      collectPhaseItemsFast2DAux qMax gdTr adTr skTr i0 as infos skIdss sbss deadss accW accR = some (resW, resR) →
      i0 ≤ i → as[i - i0]? = some a → infos[i - i0]? = some info →
      ChunkTable2D.get gdTr info.guardIdx = some ge → ge.activeTids.isEmpty = false →
      r0 < info.outerMod → r1 < info.innerMod →
      isOuterPhaseDead2D qMax info r0 = false →
      innerSuperMax2D info r1 = some xMax →
      deadSlotAt2D ((deadss[i - i0]?).getD #[]) (r0 * info.innerMod + r1) = none →
      info.addrIdxs[r0 * info.innerMod + r1]? = some ai →
      info.bboxes[r0 * info.innerMod + r1]? = some bb →
      ChunkTable2D.get adTr ai = some ae →
      ∃ skId sk bucket,
        ChunkTable2D.get skTr skId = some sk ∧
        sk.matches a info r0 r1 xMax = true ∧
        PhaseItemFast2D.mk i r0 r1 (r0 * info.innerMod + r1) xMax skId a info ge ae.prof bb.1 bb.2 bucket
          (optSlotMask2D info.needMask a.bytes bb.1 ae.prof) ∈ (if a.write then resW else resR)
  | _, [], [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _, _, _, _, _, _, _, _, _, _, _ => by cases ha
  | _, [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _
  | _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases h
  | i0, a0 :: as, info0 :: infos, skIdss, sbss, deadss, accW, accR, resW, resR,
      i, r0, r1, xMax, ai, a, info, ge, bb, ae,
      h, hle, ha, hi, hge, hne, hr0Lt, hr1Lt, hnd, hxm, hndead, hai, hbb, hae => by
    unfold collectPhaseItemsFast2DAux at h
    dsimp only at h
    by_cases heq : i = i0
    · subst heq
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ha hi hndead
      subst ha hi
      rw [← list_headD_getElem?_zero] at hndead
      rw [hge] at h; dsimp only at h
      rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hwr : a0.write with
      | true =>
        simp only [hwr, ↓reduceIte] at h ⊢
        cases hr0 : addR0ItemsFast2D qMax adTr skTr i a0 info0 ge (skIdss.headD []) (sbss.headD []) (deadss.headD #[]) 0 info0.outerMod accW with
        | none => rw [hr0] at h; cases h
        | some accW' =>
          rw [hr0] at h
          obtain ⟨skId, sk, bkt, hsk, hmt, hmem⟩ :=
            addR0ItemsFast2D_get hr0 (Nat.zero_le r0) (by omega) hr1Lt hnd hxm hndead hai hbb hae
          exact ⟨skId, sk, bkt, hsk, hmt, (collectPhaseItemsFast2DAux_mem h).1 _ hmem⟩
      | false =>
        simp only [hwr, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hr0 : addR0ItemsFast2D qMax adTr skTr i a0 info0 ge (skIdss.headD []) (sbss.headD []) (deadss.headD #[]) 0 info0.outerMod accR with
        | none => rw [hr0] at h; cases h
        | some accR' =>
          rw [hr0] at h
          obtain ⟨skId, sk, bkt, hsk, hmt, hmem⟩ :=
            addR0ItemsFast2D_get hr0 (Nat.zero_le r0) (by omega) hr1Lt hnd hxm hndead hai hbb hae
          exact ⟨skId, sk, bkt, hsk, hmt, (collectPhaseItemsFast2DAux_mem h).2 _ hmem⟩
    · have hgt : i0 < i := by omega
      have hsub : i - i0 = (i - (i0 + 1)) + 1 := by omega
      rw [hsub] at ha hi hndead
      have hndead' : deadSlotAt2D ((deadss.tail[i - (i0 + 1)]?).getD #[]) (r0 * info.innerMod + r1) = none := by
        simpa [list_tail_getElem?] using hndead
      cases hge0 : ChunkTable2D.get gdTr info0.guardIdx with
      | none => rw [hge0] at h; cases h
      | some ge0 =>
        rw [hge0] at h; dsimp only at h
        split_ifs at h with hne0 hwr0
        · exact collectPhaseItemsFast2DAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi)
            hge hne hr0Lt hr1Lt hnd hxm hndead' hai hbb hae
        · cases hr0 : addR0ItemsFast2D qMax adTr skTr i0 a0 info0 ge0 (skIdss.headD []) (sbss.headD []) (deadss.headD #[]) 0 info0.outerMod accW with
          | none => rw [hr0] at h; cases h
          | some accW' =>
            rw [hr0] at h
            exact collectPhaseItemsFast2DAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi)
              hge hne hr0Lt hr1Lt hnd hxm hndead' hai hbb hae
        · cases hr0 : addR0ItemsFast2D qMax adTr skTr i0 a0 info0 ge0 (skIdss.headD []) (sbss.headD []) (deadss.headD #[]) 0 info0.outerMod accR with
          | none => rw [hr0] at h; cases h
          | some accR' =>
            rw [hr0] at h
            exact collectPhaseItemsFast2DAux_get h (by change i0 + 1 ≤ i; omega) (by simpa using ha) (by simpa using hi)
              hge hne hr0Lt hr1Lt hnd hxm hndead' hai hbb hae

private def mergePhasesFast2DAux : Nat → List PhaseItemFast2D → List PhaseItemFast2D → List PhaseItemFast2D
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if decide (x.bbLo ≤ y.bbLo) then x :: mergePhasesFast2DAux fuel xs (y :: ys)
    else y :: mergePhasesFast2DAux fuel (x :: xs) ys

private theorem mem_mergePhasesFast2DAux {x : PhaseItemFast2D} : ∀ (fuel : Nat) (xs ys : List PhaseItemFast2D),
    x ∈ xs ∨ x ∈ ys → x ∈ mergePhasesFast2DAux fuel xs ys
  | 0, _, _, h => List.mem_append.mpr h
  | _ + 1, [], ys, h => by rcases h with h | h; cases h; exact h
  | _ + 1, a :: as, [], h => by rcases h with h | h; exact h; cases h
  | fuel + 1, a :: as, b :: bs, h => by
    unfold mergePhasesFast2DAux
    split_ifs
    · rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergePhasesFast2DAux fuel as (b :: bs) (Or.inl h1))
      · exact List.mem_cons_of_mem _ (mem_mergePhasesFast2DAux fuel as (b :: bs) (Or.inr h))
    · rcases h with h | h
      · exact List.mem_cons_of_mem _ (mem_mergePhasesFast2DAux fuel (a :: as) bs (Or.inl h))
      · rcases List.mem_cons.mp h with rfl | h1
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_mergePhasesFast2DAux fuel (a :: as) bs (Or.inr h1))

private def splitHalfPhasesFast2DAux :
    List PhaseItemFast2D → List PhaseItemFast2D → List PhaseItemFast2D →
    List PhaseItemFast2D × List PhaseItemFast2D
  | [], l, r => (l, r)
  | [x], l, r => (x :: l, r)
  | x :: y :: rest, l, r => splitHalfPhasesFast2DAux rest (x :: l) (y :: r)

private theorem mem_splitHalfPhasesFast2DAux {x : PhaseItemFast2D} :
    ∀ (xs l r : List PhaseItemFast2D),
      (x ∈ xs ∨ x ∈ l ∨ x ∈ r) →
      x ∈ (splitHalfPhasesFast2DAux xs l r).1 ∨ x ∈ (splitHalfPhasesFast2DAux xs l r).2
  | [], l, r, h => by
    unfold splitHalfPhasesFast2DAux
    rcases h with hx | hl | hr; cases hx; exact Or.inl hl; exact Or.inr hr
  | [a], l, r, h => by
    unfold splitHalfPhasesFast2DAux
    rcases h with hx | hl | hr
    · rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl List.mem_cons_self; cases hx'
    · exact Or.inl (List.mem_cons_of_mem _ hl)
    · exact Or.inr hr
  | a :: b :: rest, l, r, h => by
    unfold splitHalfPhasesFast2DAux
    apply mem_splitHalfPhasesFast2DAux rest (a :: l) (b :: r)
    rcases h with hx | hl | hr
    · rcases List.mem_cons.mp hx with rfl | h1
      · exact Or.inr (Or.inl List.mem_cons_self)
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact Or.inl h2
    · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hl))
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hr))

private def sortPhasesFast2DAux : Nat → List PhaseItemFast2D → List PhaseItemFast2D
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | fuel + 1, xs =>
    match splitHalfPhasesFast2DAux xs [] [] with
    | (l, r) => mergePhasesFast2DAux 32768 (sortPhasesFast2DAux fuel l) (sortPhasesFast2DAux fuel r)

private theorem mem_sortPhasesFast2DAux {x : PhaseItemFast2D} : ∀ (fuel : Nat) (xs : List PhaseItemFast2D),
    x ∈ xs → x ∈ sortPhasesFast2DAux fuel xs
  | 0, _, h => h
  | _ + 1, [], h => by cases h
  | _ + 1, [_], h => h
  | fuel + 1, a :: b :: rest, h => by
    unfold sortPhasesFast2DAux
    have hsp := mem_splitHalfPhasesFast2DAux (a :: b :: rest) [] [] (Or.inl h)
    cases hpair : splitHalfPhasesFast2DAux (a :: b :: rest) [] [] with
    | mk l r =>
      rw [hpair] at hsp; dsimp only
      apply mem_mergePhasesFast2DAux
      rcases hsp with hL | hR
      · exact Or.inl (mem_sortPhasesFast2DAux fuel l hL)
      · exact Or.inr (mem_sortPhasesFast2DAux fuel r hR)

private def revPhasesFast2DK {β : Type} : List PhaseItemFast2D → List PhaseItemFast2D → (List PhaseItemFast2D → β) → β
  | [], acc, k => k acc
  | x :: xs, acc, k => revPhasesFast2DK xs (x :: acc) k

private theorem revPhasesFast2DK_eq {β : Type} : ∀ (xs acc : List PhaseItemFast2D) (k : List PhaseItemFast2D → β),
    revPhasesFast2DK xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [revPhasesFast2DK]
  | x :: xs, acc, k => by
    unfold revPhasesFast2DK; rw [revPhasesFast2DK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def forcePhasesFast2DK {β : Type} : List PhaseItemFast2D → List PhaseItemFast2D → (List PhaseItemFast2D → β) → β
  | [], acc, k => revPhasesFast2DK acc [] k
  | x :: xs, acc, k => forcePhasesFast2DK xs (x :: acc) k

private theorem forcePhasesFast2DK_eq {β : Type} : ∀ (xs acc : List PhaseItemFast2D) (k : List PhaseItemFast2D → β),
    forcePhasesFast2DK xs acc k = k (acc.reverse ++ xs)
  | [], acc, k => by simp [forcePhasesFast2DK, revPhasesFast2DK_eq]
  | x :: xs, acc, k => by
    unfold forcePhasesFast2DK; rw [forcePhasesFast2DK_eq xs (x :: acc) k]; simp [List.reverse_cons, List.append_assoc]

private def checkPrecomputedMaskDisjFast2D (e₁ e₂ : PhaseItemFast2D) : Bool :=
  match e₁.mask?, e₂.mask? with
  | some (b₁, m₁), some (b₂, m₂) =>
    Nat.beq e₁.a.bytes e₂.a.bytes && Nat.beq b₁ b₂ && Nat.beq (Nat.land m₁ m₂) 0
  | _, _ => false

private def checkOnePhasePairFast2D (S : DrfSummary) (qMax : ℤ)
    (gMetas : List GroupLoopMeta2D) (anchors : ChunkTable2D Anchor2D)
    (reTr : ChunkTable2D RuleEntry2DFast) (slotStride : Nat := 32)
    (e₁ e₂ : PhaseItemFast2D) : Bool :=
  if checkPrecomputedMaskDisjFast2D e₁ e₂ then true
  else
    let p := if Nat.ble e₁.idx e₂.idx then (e₁, e₂) else (e₂, e₁)
    let p₁ := p.1
    let p₂ := p.2
    let key := p₂.slot + slotStride * p₂.idx
    match p₁.bucket.find? (fun code => code % (slotStride * 4096) == key) with
    | none => false
    | some code =>
      match ChunkTable2D.get reTr (code / (slotStride * 4096)) with
      | none => false
      | some (some (sk1Id, sk2Id), rule) =>
        Nat.beq p₁.skId sk1Id && Nat.beq p₂.skId sk2Id &&
        checkPairRuleProxyFences2D S qMax gMetas anchors p₁.xMax p₂.xMax
          p₁.a p₁.info p₁.r0 p₁.r1 p₂.a p₂.info p₂.r0 p₂.r1 rule
      | some (none, rule) =>
        checkPairRule2D S.sync qMax gMetas anchors (p₁.idx == p₂.idx) p₁.xMax p₂.xMax
          p₁.a p₁.info p₁.r0 p₁.r1 p₁.ge p₁.prof
          p₂.a p₂.info p₂.r0 p₂.r1 p₂.ge p₂.prof rule &&
        checkPairRuleProxyFences2D S qMax gMetas anchors p₁.xMax p₂.xMax
          p₁.a p₁.info p₁.r0 p₁.r1 p₂.a p₂.info p₂.r0 p₂.r1 rule

/-- Write-read partitioned, deduplicated sweep-line checker over all active phase slots. -/
def checkAllPairsFast2D (S : DrfSummary) (qMax : ℤ) (gMetas : List GroupLoopMeta2D)
    (anchors : ChunkTable2D Anchor2D) (gdTr : ChunkTable2D GuardEntry)
    (adTr : ChunkTable2D ModAddrEntry) (skTr : ChunkTable2D SyncKey2D)
    (reTr : ChunkTable2D RuleEntry2DFast)
    (infos : Array AccessInfo2D) (syncSlotIds : Array (List Nat))
    (rulesBySlot : Array (List (List Nat)))
    (deadSlotGuardIdxs : Array (Array (Option Nat)) := #[])
    (slotStride : Nat := 32) : Bool :=
  match collectPhaseItemsFast2DAux qMax gdTr adTr skTr 0 S.sharedAccesses infos.toList
      syncSlotIds.toList rulesBySlot.toList deadSlotGuardIdxs.toList [] [] with
  | none => false
  | some (writes, reads) =>
    forcePhasesFast2DK (sortPhasesFast2DAux 15 writes) [] fun ws =>
    forcePhasesFast2DK (sortPhasesFast2DAux 15 reads) [] fun rs =>
      let chk := checkOnePhasePairFast2D S qMax gMetas anchors reTr slotStride
      checkListSorted2D (·.bbLo) rs &&
      checkSweepSorted2D chk (·.bbLo) (·.bbHi) ws &&
      checkSweepWR2D chk (·.bbLo) (·.bbHi) ws rs

private theorem checkAllPairsFast2D_lookup
    {S : DrfSummary} {qMax : ℤ} {spec : CaseSpec2DFast}
    {gdTr : ChunkTable2D GuardEntry} {adTr : ChunkTable2D ModAddrEntry}
    (hall : checkAllPairsFast2D S qMax spec.gMetas
      (ChunkTable2D.ofList spec.anchors.toList) gdTr adTr
      (ChunkTable2D.ofList spec.syncKeys.toList) (ChunkTable2D.ofList spec.ruleEntries.toList)
      spec.accessInfos spec.syncSlotIds spec.rulesBySlot spec.deadSlotGuardIdxs spec.slotStride = true)
    (hSyncRules : SyncRulesValid2D S.sync qMax spec)
    {i j : Nat} {a₁ a₂ : SharedAccessSummary} {info₁ info₂ : AccessInfo2D}
    {ge₁ ge₂ : GuardEntry} {r0₁ r1₁ r0₂ r1₂ xMax₁ xMax₂ ai₁ ai₂ : Nat}
    {bb₁ bb₂ : ℤ × ℤ} {ae₁ ae₂ : ModAddrEntry}
    (hiLt : i < S.sharedAccesses.length) (hjLt : j < S.sharedAccesses.length) (hij : i ≤ j)
    (ha₁ : S.sharedAccesses[i]? = some a₁) (ha₂ : S.sharedAccesses[j]? = some a₂)
    (hinf₁ : spec.accessInfos[i]? = some info₁) (hinf₂ : spec.accessInfos[j]? = some info₂)
    (hge₁ : ChunkTable2D.get gdTr info₁.guardIdx = some ge₁)
    (hge₂ : ChunkTable2D.get gdTr info₂.guardIdx = some ge₂)
    (hne₁ : ge₁.activeTids.isEmpty = false) (hne₂ : ge₂.activeTids.isEmpty = false)
    (hwr : a₁.write = true ∨ a₂.write = true)
    (hr0₁ : r0₁ < info₁.outerMod) (hr1₁ : r1₁ < info₁.innerMod)
    (hr0₂ : r0₂ < info₂.outerMod) (hr1₂ : r1₂ < info₂.innerMod)
    (hxm₁ : innerSuperMax2D info₁ r1₁ = some xMax₁) (hxm₂ : innerSuperMax2D info₂ r1₂ = some xMax₂)
    (hd₁ : isOuterPhaseDead2D qMax info₁ r0₁ = false) (hd₂ : isOuterPhaseDead2D qMax info₂ r0₂ = false)
    (hndead₁ : deadSlotAt2D ((spec.deadSlotGuardIdxs[i]?).getD #[]) (r0₁ * info₁.innerMod + r1₁) = none)
    (hndead₂ : deadSlotAt2D ((spec.deadSlotGuardIdxs[j]?).getD #[]) (r0₂ * info₂.innerMod + r1₂) = none)
    (hai₁ : info₁.addrIdxs[r0₁ * info₁.innerMod + r1₁]? = some ai₁)
    (hbb₁ : info₁.bboxes[r0₁ * info₁.innerMod + r1₁]? = some bb₁)
    (hae₁ : ChunkTable2D.get adTr ai₁ = some ae₁)
    (hai₂ : info₂.addrIdxs[r0₂ * info₂.innerMod + r1₂]? = some ai₂)
    (hbb₂ : info₂.bboxes[r0₂ * info₂.innerMod + r1₂]? = some bb₂)
    (hae₂ : ChunkTable2D.get adTr ai₂ = some ae₂) :
    checkBboxDisjoint bb₁ bb₂ = true ∨
    (∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true) ∨
    (∃ rule, checkPairRule2D S.sync qMax spec.gMetas (ChunkTable2D.ofList spec.anchors.toList) (i == j) xMax₁ xMax₂
      a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof rule = true ∧
      checkPairRuleProxyFences2D S qMax spec.gMetas (ChunkTable2D.ofList spec.anchors.toList) xMax₁ xMax₂
        a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) ∨
    (∃ (_ : i = j) (rule : PairRule2D),
      checkPairRule2D S.sync qMax spec.gMetas (ChunkTable2D.ofList spec.anchors.toList) (j == i) xMax₂ xMax₁
      a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof rule = true ∧
      checkPairRuleProxyFences2D S qMax spec.gMetas (ChunkTable2D.ofList spec.anchors.toList) xMax₂ xMax₁
        a₂ info₂ r0₂ r1₂ a₁ info₁ r0₁ r1₁ rule = true) := by
  set ancTr := ChunkTable2D.ofList spec.anchors.toList
  set skTr := ChunkTable2D.ofList spec.syncKeys.toList
  set reTr := ChunkTable2D.ofList spec.ruleEntries.toList
  unfold checkAllPairsFast2D at hall
  cases hcol : collectPhaseItemsFast2DAux qMax gdTr adTr skTr 0 S.sharedAccesses spec.accessInfos.toList
      spec.syncSlotIds.toList spec.rulesBySlot.toList spec.deadSlotGuardIdxs.toList [] [] with
  | none => rw [hcol] at hall; cases hall
  | some wrPair =>
    rcases wrPair with ⟨writes, reads⟩
    rw [hcol] at hall; dsimp only at hall
    rw [forcePhasesFast2DK_eq, forcePhasesFast2DK_eq] at hall
    simp only [List.reverse_nil, List.nil_append] at hall
    obtain ⟨h1, hWR⟩ := Bool.and_eq_true_iff.mp hall
    obtain ⟨hRsSort, hWW⟩ := Bool.and_eq_true_iff.mp h1
    have hWsSort : checkListSorted2D (·.bbLo) (sortPhasesFast2DAux 15 writes) = true :=
      checkSweepSorted2D_sorted hWW
    have hinfList₁ : spec.accessInfos.toList[i]? = some info₁ := by simpa [Array.getElem?_toList] using hinf₁
    have hinfList₂ : spec.accessInfos.toList[j]? = some info₂ := by simpa [Array.getElem?_toList] using hinf₂
    obtain ⟨skId₁, sk₁, bkt₁, hsk₁, hmt₁, hmem₁⟩ :=
      collectPhaseItemsFast2DAux_get hcol (Nat.zero_le i) (by simpa using ha₁) (by simpa using hinfList₁)
        hge₁ hne₁ hr0₁ hr1₁ hd₁ hxm₁ (by simpa [Array.getElem?_toList] using hndead₁) hai₁ hbb₁ hae₁
    obtain ⟨skId₂, sk₂, bkt₂, hsk₂, hmt₂, hmem₂⟩ :=
      collectPhaseItemsFast2DAux_get hcol (Nat.zero_le j) (by simpa using ha₂) (by simpa using hinfList₂)
        hge₂ hne₂ hr0₂ hr1₂ hd₂ hxm₂ (by simpa [Array.getElem?_toList] using hndead₂) hai₂ hbb₂ hae₂
    set e₁ : PhaseItemFast2D :=
      { idx := i, r0 := r0₁, r1 := r1₁, slot := r0₁ * info₁.innerMod + r1₁, xMax := xMax₁, skId := skId₁,
        a := a₁, info := info₁, ge := ge₁, prof := ae₁.prof, bbLo := bb₁.1, bbHi := bb₁.2, bucket := bkt₁,
        mask? := optSlotMask2D info₁.needMask a₁.bytes bb₁.1 ae₁.prof }
    set e₂ : PhaseItemFast2D :=
      { idx := j, r0 := r0₂, r1 := r1₂, slot := r0₂ * info₂.innerMod + r1₂, xMax := xMax₂, skId := skId₂,
        a := a₂, info := info₂, ge := ge₂, prof := ae₂.prof, bbLo := bb₂.1, bbHi := bb₂.2, bucket := bkt₂,
        mask? := optSlotMask2D info₂.needMask a₂.bytes bb₂.1 ae₂.prof }
    have hMaskFwd : checkPrecomputedMaskDisjFast2D e₁ e₂ = true →
        ∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true := by
      intro hm
      unfold checkPrecomputedMaskDisjFast2D at hm; dsimp only [e₁, e₂] at hm
      cases hm1 : optSlotMask2D info₁.needMask a₁.bytes bb₁.1 ae₁.prof with
      | none => rw [hm1] at hm; cases hm
      | some bm1 =>
        rcases bm1 with ⟨b₁, m₁⟩
        cases hm2 : optSlotMask2D info₂.needMask a₂.bytes bb₂.1 ae₂.prof with
        | none => rw [hm1, hm2] at hm; cases hm
        | some bm2 =>
          rcases bm2 with ⟨b₂, m₂⟩
          rw [hm1, hm2] at hm; simp only [Bool.and_eq_true] at hm
          exact ⟨b₁, checkProfilesDisjointFast2D_of_precompute (optSlotMask2D_sound hm1) (optSlotMask2D_sound hm2) hm.1.1 hm.1.2 hm.2⟩
    have hMaskRev : checkPrecomputedMaskDisjFast2D e₂ e₁ = true →
        ∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true := by
      intro hm
      unfold checkPrecomputedMaskDisjFast2D at hm; dsimp only [e₁, e₂] at hm
      cases hm2 : optSlotMask2D info₂.needMask a₂.bytes bb₂.1 ae₂.prof with
      | none => rw [hm2] at hm; cases hm
      | some bm2 =>
        rcases bm2 with ⟨b₂, m₂⟩
        cases hm1 : optSlotMask2D info₁.needMask a₁.bytes bb₁.1 ae₁.prof with
        | none => rw [hm2, hm1] at hm; cases hm
        | some bm1 =>
          rcases bm1 with ⟨b₁, m₁⟩
          rw [hm2, hm1] at hm; simp only [Bool.and_eq_true] at hm
          have hbe' : Nat.beq a₁.bytes a₂.bytes = true := Nat.beq_eq.mpr (Nat.eq_of_beq_eq_true hm.1.1).symm
          have hbb' : Nat.beq b₁ b₂ = true := Nat.beq_eq.mpr (Nat.eq_of_beq_eq_true hm.1.2).symm
          have hland' : Nat.beq (Nat.land m₁ m₂) 0 = true := by
            have h0 := Nat.eq_of_beq_eq_true hm.2
            have hcomm : Nat.land m₁ m₂ = Nat.land m₂ m₁ := Nat.and_comm m₁ m₂
            rw [hcomm, h0]; rfl
          exact ⟨b₁, checkProfilesDisjointFast2D_of_precompute (optSlotMask2D_sound hm1) (optSlotMask2D_sound hm2) hbe' hbb' hland'⟩
    have hRuleFromEntry : ∀ (rIdx : Nat) (entry : RuleEntry2DFast),
        ChunkTable2D.get reTr rIdx = some entry →
        (match entry with
         | (some (sk1Id, sk2Id), rule) =>
           Nat.beq skId₁ sk1Id && Nat.beq skId₂ sk2Id &&
           checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₁ xMax₂
             a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule
         | (none, rule) =>
           checkPairRule2D S.sync qMax spec.gMetas ancTr (i == j) xMax₁ xMax₂
             a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof rule &&
           checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₁ xMax₂
             a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule) = true →
        ∃ rule, checkPairRule2D S.sync qMax spec.gMetas ancTr (i == j) xMax₁ xMax₂
          a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof rule = true ∧
          checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₁ xMax₂
            a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true := by
      intro rIdx entry hget hok
      rcases entry with ⟨optSk, rule⟩
      cases optSk with
      | none => exact ⟨rule, Bool.and_eq_true_iff.mp hok⟩
      | some skPair =>
        rcases skPair with ⟨sk1Id, sk2Id⟩
        obtain ⟨hskEq, hpf⟩ := Bool.and_eq_true_iff.mp hok
        obtain ⟨h1eq, h2eq⟩ := Bool.and_eq_true_iff.mp hskEq
        have h1' : skId₁ = sk1Id := Nat.eq_of_beq_eq_true h1eq
        have h2' : skId₂ = sk2Id := Nat.eq_of_beq_eq_true h2eq
        subst h1'; subst h2'
        have harr : spec.ruleEntries[rIdx]? = some (some (skId₁, skId₂), rule) := by
          have := ChunkTable2D.get_ofList spec.ruleEntries.toList rIdx
          rw [this, Array.getElem?_toList] at hget; exact hget
        have hval := hSyncRules rIdx (some (skId₁, skId₂), rule) harr
        unfold checkSyncRuleEntry2D at hval; dsimp only at hval
        rw [hsk₁, hsk₂] at hval; dsimp only at hval
        exact ⟨rule, checkPairRuleSyncKey2D_implies hmt₁ hmt₂ hval, hpf⟩
    have hRuleFromEntryRev : ∀ (rIdx : Nat) (entry : RuleEntry2DFast),
        ChunkTable2D.get reTr rIdx = some entry →
        (match entry with
         | (some (sk1Id, sk2Id), rule) =>
           Nat.beq skId₂ sk1Id && Nat.beq skId₁ sk2Id &&
           checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₂ xMax₁
             a₂ info₂ r0₂ r1₂ a₁ info₁ r0₁ r1₁ rule
         | (none, rule) =>
           checkPairRule2D S.sync qMax spec.gMetas ancTr (j == i) xMax₂ xMax₁
             a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof rule &&
           checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₂ xMax₁
             a₂ info₂ r0₂ r1₂ a₁ info₁ r0₁ r1₁ rule) = true →
        ∃ rule, checkPairRule2D S.sync qMax spec.gMetas ancTr (j == i) xMax₂ xMax₁
          a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof rule = true ∧
          checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₂ xMax₁
            a₂ info₂ r0₂ r1₂ a₁ info₁ r0₁ r1₁ rule = true := by
      intro rIdx entry hget hok
      rcases entry with ⟨optSk, rule⟩
      cases optSk with
      | none => exact ⟨rule, Bool.and_eq_true_iff.mp hok⟩
      | some skPair =>
        rcases skPair with ⟨sk1Id, sk2Id⟩
        obtain ⟨hskEq, hpf⟩ := Bool.and_eq_true_iff.mp hok
        obtain ⟨h1eq, h2eq⟩ := Bool.and_eq_true_iff.mp hskEq
        have h1' : skId₂ = sk1Id := Nat.eq_of_beq_eq_true h1eq
        have h2' : skId₁ = sk2Id := Nat.eq_of_beq_eq_true h2eq
        subst h1'; subst h2'
        have harr : spec.ruleEntries[rIdx]? = some (some (skId₂, skId₁), rule) := by
          have := ChunkTable2D.get_ofList spec.ruleEntries.toList rIdx
          rw [this, Array.getElem?_toList] at hget; exact hget
        have hval := hSyncRules rIdx (some (skId₂, skId₁), rule) harr
        unfold checkSyncRuleEntry2D at hval; dsimp only at hval
        rw [hsk₂, hsk₁] at hval; dsimp only at hval
        exact ⟨rule, checkPairRuleSyncKey2D_implies hmt₂ hmt₁ hval, hpf⟩
    have hFromFwd : checkOnePhasePairFast2D S qMax spec.gMetas ancTr reTr spec.slotStride e₁ e₂ = true →
        (∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true) ∨
        (∃ rule, checkPairRule2D S.sync qMax spec.gMetas ancTr (i == j) xMax₁ xMax₂
          a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof rule = true ∧
          checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₁ xMax₂
            a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) := by
      intro hp
      by_cases hmd : checkPrecomputedMaskDisjFast2D e₁ e₂ = true
      · exact Or.inl (hMaskFwd hmd)
      · have hmdF : checkPrecomputedMaskDisjFast2D e₁ e₂ = false := Bool.eq_false_iff.mpr hmd
        unfold checkOnePhasePairFast2D at hp
        rw [hmdF] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
        dsimp only [e₁, e₂] at hp
        rw [if_pos (Nat.ble_eq.mpr hij)] at hp; dsimp only at hp
        cases hfd : bkt₁.find? (fun code => code % (spec.slotStride * 4096) == (r0₂ * info₂.innerMod + r1₂) + spec.slotStride * j) with
        | none => rw [hfd] at hp; cases hp
        | some code =>
          rw [hfd] at hp; dsimp only at hp
          cases hre : ChunkTable2D.get reTr (code / (spec.slotStride * 4096)) with
          | none => rw [hre] at hp; cases hp
          | some entry =>
            rcases entry with ⟨optSk, rule⟩
            cases optSk with
            | none =>
              rw [hre] at hp; exact Or.inr ⟨rule, Bool.and_eq_true_iff.mp hp⟩
            | some skPair =>
              rcases skPair with ⟨sk1Id, sk2Id⟩
              rw [hre] at hp
              exact Or.inr (hRuleFromEntry (code / (spec.slotStride * 4096)) (some (sk1Id, sk2Id), rule) hre hp)
    have hFromRev : checkOnePhasePairFast2D S qMax spec.gMetas ancTr reTr spec.slotStride e₂ e₁ = true →
        (∃ b, checkProfilesDisjointFast2D b ae₁.prof ae₂.prof a₁.bytes a₂.bytes = true) ∨
        (∃ rule, checkPairRule2D S.sync qMax spec.gMetas ancTr (i == j) xMax₁ xMax₂
          a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof rule = true ∧
          checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₁ xMax₂
            a₁ info₁ r0₁ r1₁ a₂ info₂ r0₂ r1₂ rule = true) ∨
        (∃ (_ : i = j) (rule : PairRule2D),
          checkPairRule2D S.sync qMax spec.gMetas ancTr (j == i) xMax₂ xMax₁
          a₂ info₂ r0₂ r1₂ ge₂ ae₂.prof a₁ info₁ r0₁ r1₁ ge₁ ae₁.prof rule = true ∧
          checkPairRuleProxyFences2D S qMax spec.gMetas ancTr xMax₂ xMax₁
            a₂ info₂ r0₂ r1₂ a₁ info₁ r0₁ r1₁ rule = true) := by
      intro hp
      by_cases hmdR : checkPrecomputedMaskDisjFast2D e₂ e₁ = true
      · exact Or.inl (hMaskRev hmdR)
      · have hmdRF : checkPrecomputedMaskDisjFast2D e₂ e₁ = false := Bool.eq_false_iff.mpr hmdR
        unfold checkOnePhasePairFast2D at hp
        rw [hmdRF] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
        dsimp only [e₁, e₂] at hp
        by_cases hlt : i < j
        · have hbleF : Nat.ble j i = false := by
            cases h : Nat.ble j i; rfl; exact absurd (Nat.ble_eq.mp h) (by omega)
          rw [hbleF] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
          cases hfd : bkt₁.find? (fun code => code % (spec.slotStride * 4096) == (r0₂ * info₂.innerMod + r1₂) + spec.slotStride * j) with
          | none => rw [hfd] at hp; cases hp
          | some code =>
            rw [hfd] at hp; dsimp only at hp
            cases hre : ChunkTable2D.get reTr (code / (spec.slotStride * 4096)) with
            | none => rw [hre] at hp; cases hp
            | some entry =>
              rcases entry with ⟨optSk, rule⟩
              cases optSk with
              | none =>
                rw [hre] at hp; exact Or.inr (Or.inl ⟨rule, Bool.and_eq_true_iff.mp hp⟩)
              | some skPair =>
                rcases skPair with ⟨sk1Id, sk2Id⟩
                rw [hre] at hp
                exact Or.inr (Or.inl (hRuleFromEntry (code / (spec.slotStride * 4096)) (some (sk1Id, sk2Id), rule) hre hp))
        · have hijEq : i = j := by omega
          rw [if_pos (Nat.ble_eq.mpr (by omega))] at hp; dsimp only at hp
          cases hfd : bkt₂.find? (fun code => code % (spec.slotStride * 4096) == (r0₁ * info₁.innerMod + r1₁) + spec.slotStride * i) with
          | none => rw [hfd] at hp; cases hp
          | some code =>
            rw [hfd] at hp; dsimp only at hp
            cases hre : ChunkTable2D.get reTr (code / (spec.slotStride * 4096)) with
            | none => rw [hre] at hp; cases hp
            | some entry =>
              rcases entry with ⟨optSk, rule⟩
              cases optSk with
              | none =>
                rw [hre] at hp; exact Or.inr (Or.inr ⟨hijEq, rule, Bool.and_eq_true_iff.mp hp⟩)
              | some skPair =>
                rcases skPair with ⟨sk1Id, sk2Id⟩
                rw [hre] at hp
                obtain ⟨rule', hrl⟩ := hRuleFromEntryRev (code / (spec.slotStride * 4096)) (some (sk1Id, sk2Id), rule) hre hp
                exact Or.inr (Or.inr ⟨hijEq, rule', hrl⟩)
    cases hw1 : a₁.write with
    | true =>
      simp only [hw1, ↓reduceIte] at hmem₁
      have hs₁ : e₁ ∈ sortPhasesFast2DAux 15 writes := mem_sortPhasesFast2DAux 15 writes hmem₁
      cases hw2 : a₂.write with
      | true =>
        simp only [hw2, ↓reduceIte] at hmem₂
        have hs₂ : e₂ ∈ sortPhasesFast2DAux 15 writes := mem_sortPhasesFast2DAux 15 writes hmem₂
        rcases checkSweepSorted2D_pair hWW hs₁ hs₂ with hd1 | hd2 | hpFwd | hpRev
        · exact Or.inl (decide_eq_true_eq.mpr (Or.inl hd1))
        · exact Or.inl (decide_eq_true_eq.mpr (Or.inr hd2))
        · rcases hFromFwd hpFwd with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (hFromRev hpRev)
      | false =>
        simp only [hw2, Bool.false_eq_true, ↓reduceIte] at hmem₂
        have hs₂ : e₂ ∈ sortPhasesFast2DAux 15 reads := mem_sortPhasesFast2DAux 15 reads hmem₂
        rcases checkSweepWR2D_sound hWsSort hRsSort hWR hs₁ hs₂ with hd1 | hd2 | hpFwd
        · exact Or.inl (decide_eq_true_eq.mpr (Or.inl hd1))
        · exact Or.inl (decide_eq_true_eq.mpr (Or.inr hd2))
        · rcases hFromFwd hpFwd with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
    | false =>
      have hw2 : a₂.write = true := by rcases hwr with h | h; rw [hw1] at h; cases h; exact h
      simp only [hw1, Bool.false_eq_true, ↓reduceIte] at hmem₁
      simp only [hw2, ↓reduceIte] at hmem₂
      have hs₁ : e₁ ∈ sortPhasesFast2DAux 15 reads := mem_sortPhasesFast2DAux 15 reads hmem₁
      have hs₂ : e₂ ∈ sortPhasesFast2DAux 15 writes := mem_sortPhasesFast2DAux 15 writes hmem₂
      rcases checkSweepWR2D_sound hWsSort hRsSort hWR hs₂ hs₁ with hd1 | hd2 | hpRev
      · exact Or.inl (decide_eq_true_eq.mpr (Or.inr hd1))
      · exact Or.inl (decide_eq_true_eq.mpr (Or.inl hd2))
      · exact Or.inr (hFromRev hpRev)

/-- Base per-case 2D DRF checker for `CaseSpec2DFast` (Phases 1–3 + write-read partitioned sweep-line
with O(1) `skId` lookup for pure-sync rules; pure-sync rules themselves are checked once via
`checkSyncRulesSlice2D` and supplied as `SyncRulesValid2D`). -/
def checkCase2DFastBase (S : DrfSummary) (D : AffDom) (tmapVals : List (Nat × ℤ))
    (baseAtoms : List (SymTerm × SymVal)) (sharedTop sharedLoop : List SymTerm)
    (fuel : Nat) (spec : CaseSpec2DFast) : Bool :=
  checkNoSymGroups S.sync &&
  checkGroupsDisjoint S.sync &&
  match extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => false
  | some atomsTopRaw =>
    forceAtoms2DK atomsTopRaw [] fun atomsTop =>
    let constAtoms := extractConstAtoms atomsTop
    match buildCaseModGuardsAndAddrs spec.caseDag constAtoms spec.caseOverrides tmapVals S.ntid
        spec.guardSpecs spec.modKeys spec.addrSpecs with
    | none => false
    | some (guardTable, addrTable) =>
      mkSimdConstsK S.ntid fun sc =>
      ChunkTable2D.ofListK guardTable.toList fun gdTr =>
      ChunkTable2D.ofListK addrTable.toList fun adTr =>
      ChunkTable2D.ofListK spec.anchors.toList fun ancTr =>
      ChunkTable2D.ofListK spec.syncKeys.toList fun skTr =>
      ChunkTable2D.ofListK spec.ruleEntries.toList fun reTr =>
      atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) &&
      (spec.gMetas.length == S.sync.groups.length) &&
      ((List.range S.sync.groups.length).all fun gi =>
        match S.sync.groups[gi]?, spec.gMetas[gi]? with
        | some g, some gm => checkGroupLoopMeta2D D tmapVals atomsTop fuel g gm
        | _, _ => false) &&
      checkAnchorsCached2D S.sync D tmapVals atomsTop sharedLoop fuel spec.gMetas spec.anchors.toList [] &&
      checkWaitRoundAnchors2D S.sync D tmapVals atomsTop sharedLoop fuel spec.gMetas spec.anchors.toList &&
      (spec.accessInfos.size == S.sharedAccesses.length) &&
      checkAccessInfosList2D S.sync D tmapVals atomsTop fuel sc gdTr adTr S.sharedAccesses spec.accessInfos.toList
        spec.deadSlotGuardIdxs.toList &&
      checkAllPairsFast2D S D.qMax spec.gMetas ancTr gdTr adTr skTr reTr
        spec.accessInfos spec.syncSlotIds spec.rulesBySlot spec.deadSlotGuardIdxs spec.slotStride

/-- Per-case 2D DRF soundness theorem for `CaseSpec2DFast` (base check + sharded `SyncRulesValid2D`). -/
theorem DrfSummary.trackedSharedDRF_of_case2DFast
    {S : DrfSummary} {D : AffDom} {tmapVals : List (Nat × ℤ)}
    {baseAtoms : List (SymTerm × SymVal)} {sharedTop sharedLoop : List SymTerm}
    {fuel : Nat} {spec : CaseSpec2DFast}
    {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {q : Nat}
    (hCase : checkCase2DFastBase S D tmapVals baseAtoms sharedTop sharedLoop fuel spec = true)
    (hSyncRules : SyncRulesValid2D S.sync D.qMax spec)
    (hD0 : D.Holds 0 q 0)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hbase : AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 baseAtoms)
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts)) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  unfold checkCase2DFastBase at hCase
  obtain ⟨hnd, hrest⟩ := Bool.and_eq_true_iff.mp hCase
  obtain ⟨hnoSym, hdisj⟩ := Bool.and_eq_true_iff.mp hnd
  cases hext : extendAtoms D tmapVals none fuel baseAtoms sharedTop with
  | none => rw [hext] at hrest; cases hrest
  | some atomsTop =>
    rw [hext] at hrest; dsimp only at hrest
    rw [forceAtoms2DK_eq] at hrest; simp only [List.reverse_nil, List.nil_append] at hrest
    cases hbuild : buildCaseModGuardsAndAddrs spec.caseDag (extractConstAtoms atomsTop) spec.caseOverrides tmapVals S.ntid
        spec.guardSpecs spec.modKeys spec.addrSpecs with
    | none => rw [hbuild] at hrest; cases hrest
    | some pairGA =>
      rcases pairGA with ⟨guardTable, addrTable⟩
      rw [hbuild] at hrest; dsimp only at hrest
      rw [mkSimdConstsK_eq, ChunkTable2D.ofListK_eq, ChunkTable2D.ofListK_eq, ChunkTable2D.ofListK_eq,
          ChunkTable2D.ofListK_eq, ChunkTable2D.ofListK_eq] at hrest
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨⟨⟨⟨huniTop, _⟩, hgmChk⟩, hancChk⟩, hwrAnc⟩, _⟩, hinfChk⟩, hpairsChk⟩ := hrest
      exact trackedSharedDRF_of_case2D_parts (deadSlotGuardIdxs := spec.deadSlotGuardIdxs) hnoSym hdisj hext hbuild huniTop hgmChk hancChk hwrAnc hinfChk
        (fun hiLt hjLt hij ha₁ ha₂ hinf₁ hinf₂ hge₁ hge₂ hne₁ hne₂ hwr hr0₁ hr1₁ hr0₂ hr1₂ hxm₁ hxm₂ hd₁ hd₂ hndead₁ hndead₂ hai₁ hbb₁ hae₁ hai₂ hbb₂ hae₂ =>
          checkAllPairsFast2D_lookup hpairsChk hSyncRules hiLt hjLt hij ha₁ ha₂ hinf₁ hinf₂ hge₁ hge₂ hne₁ hne₂ hwr
            hr0₁ hr1₁ hr0₂ hr1₂ hxm₁ hxm₂ hd₁ hd₂ hndead₁ hndead₂ hai₁ hbb₁ hae₁ hai₂ hbb₂ hae₂)
        hD0 htmaps hbase hE hW

/-- Fast deduplicated master DRF theorem for DeepGEMM persistent SM90 GEMM with period `P = 1`. -/
theorem dgPersistent_p1_drf2DFast
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff numSMs : Nat} {useAlt : Bool}
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hMaxN : 1073741792 / (numSMs : ℤ) + 1 ≤ 8134408)
    (hcx : cid.x < 2 ^ 31)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spInact spN1 spGe2 : CaseSpec2DFast}
    {stInact stN1 stGe2 slInact slN1 slGe2 : List SymTerm}
    {fuel : Nat}
    (hNoneChk : checkInactiveNoneDrf2D S (dgActTerm paramOff) = true)
    (hInact : checkCase2DFastBase S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 0)) .anyInt) stInact slInact fuel spInact = true)
    (hInactRules : SyncRulesValid2D S.sync 1 spInact)
    (hN1 : checkCase2DFastBase S { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 1))) stN1 slN1 fuel spN1 = true)
    (hN1Rules : SyncRulesValid2D S.sync 1 spN1)
    (hGe2 : checkCase2DFastBase S { xMax := 0, qMax := 8134407, nQ := 1, nC := 1, sumMax := 8134408 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 1, 0, 1⟩)) stGe2 slGe2 fuel spGe2 = true)
    (hGe2Rules : SyncRulesValid2D S.sync 8134407 spGe2) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with
      hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact trackedSharedDRF_of_inactiveNone2D hNoneChk (fun t => dgActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1Lt, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgPersistent_eval_of_zSum (cuts := cuts) (M₀ := M₀) hSM hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    rcases hbBit with rfl | rfl
    · exact DrfSummary.trackedSharedDRF_of_case2DFast (q := 1) hInact hInactRules (by simp [AffDom.Holds]) htmaps
        (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const]) trivial) hE hW
    · by_cases hEq1 : N = 1
      · exact DrfSummary.trackedSharedDRF_of_case2DFast (q := 1) hN1 hN1Rules (by simp [AffDom.Holds]) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq1])) hE hW
      · exact DrfSummary.trackedSharedDRF_of_case2DFast (q := N - 1) hGe2 hGe2Rules (by simp [AffDom.Holds]; omega) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW

/-- Fast deduplicated master DRF theorem for DeepGEMM persistent SM90 GEMM with period `P = 3`. -/
theorem dgPersistent_p3_drf2DFast
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff numSMs : Nat} {useAlt : Bool}
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hMaxN : 1073741792 / (numSMs : ℤ) + 1 ≤ 8134408)
    (hcx : cid.x < 2 ^ 31)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spInact spN1 spN2 spN3 spM1 spM2 spM0 : CaseSpec2DFast}
    {stInact stN1 stN2 stN3 stM1 stM2 stM0 slInact slN1 slN2 slN3 slM1 slM2 slM0 : List SymTerm}
    {fuel : Nat}
    (hNoneChk : checkInactiveNoneDrf2D S (dgActTerm paramOff) = true)
    (hInact : checkCase2DFastBase S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 0)) .anyInt) stInact slInact fuel spInact = true)
    (hInactRules : SyncRulesValid2D S.sync 1 spInact)
    (hN1 : checkCase2DFastBase S { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 1))) stN1 slN1 fuel spN1 = true)
    (hN1Rules : SyncRulesValid2D S.sync 1 spN1)
    (hN2 : checkCase2DFastBase S { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 2))) stN2 slN2 fuel spN2 = true)
    (hN2Rules : SyncRulesValid2D S.sync 1 spN2)
    (hN3 : checkCase2DFastBase S { xMax := 0, qMax := 1, nQ := 0, nC := 3, sumMax := 3 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const 3))) stN3 slN3 fuel spN3 = true)
    (hN3Rules : SyncRulesValid2D S.sync 1 spN3)
    (hM1 : checkCase2DFastBase S { xMax := 0, qMax := 2711469, nQ := 3, nC := 1, sumMax := 8134408 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 1⟩)) stM1 slM1 fuel spM1 = true)
    (hM1Rules : SyncRulesValid2D S.sync 2711469 spM1)
    (hM2 : checkCase2DFastBase S { xMax := 0, qMax := 2711469, nQ := 3, nC := 2, sumMax := 8134409 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 2⟩)) stM2 slM2 fuel spM2 = true)
    (hM2Rules : SyncRulesValid2D S.sync 2711469 spM2)
    (hM0 : checkCase2DFastBase S { xMax := 0, qMax := 2711469, nQ := 3, nC := 3, sumMax := 8134410 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, 3, 0, 3⟩)) stM0 slM0 fuel spM0 = true)
    (hM0Rules : SyncRulesValid2D S.sync 2711469 spM0) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with
      hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact trackedSharedDRF_of_inactiveNone2D hNoneChk (fun t => dgActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1Lt, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgPersistent_eval_of_zSum (cuts := cuts) (M₀ := M₀) hSM hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    rcases hbBit with rfl | rfl
    · exact DrfSummary.trackedSharedDRF_of_case2DFast (q := 1) hInact hInactRules (by simp [AffDom.Holds]) htmaps
        (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const]) trivial) hE hW
    · by_cases hEq1 : N = 1
      · exact DrfSummary.trackedSharedDRF_of_case2DFast (q := 1) hN1 hN1Rules (by simp [AffDom.Holds]) htmaps
          (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
            (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq1])) hE hW
      · by_cases hEq2 : N = 2
        · exact DrfSummary.trackedSharedDRF_of_case2DFast (q := 1) hN2 hN2Rules (by simp [AffDom.Holds]) htmaps
            (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
              (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq2])) hE hW
        · by_cases hEq3 : N = 3
          · exact DrfSummary.trackedSharedDRF_of_case2DFast (q := 1) hN3 hN3Rules (by simp [AffDom.Holds]) htmaps
              (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                (by simp [SymVal.Matches, Aff3.eval, Aff3.const, hEq3])) hE hW
          · have hGe4 : 4 ≤ N := by omega
            have hMod := Nat.div_add_mod (N - 1) 3
            set q := (N - 1) / 3
            set rem := (N - 1) % 3
            have hremLt : rem < 3 := Nat.mod_lt (N - 1) (by omega)
            have hqGe1 : 1 ≤ q := by omega
            have hqLe : q ≤ 2711469 := by omega
            have hN_eq : (N : ℤ) = 3 * (q : ℤ) + ((rem + 1 : Nat) : ℤ) := by omega
            cases hrem : rem with
            | zero =>
              have hN1eq : (N : ℤ) = 3 * (q : ℤ) + 1 := by omega
              exact DrfSummary.trackedSharedDRF_of_case2DFast (q := q) hM1 hM1Rules (by simp [AffDom.Holds]; omega) htmaps
                (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                  (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW
            | succ r1 =>
              cases r1 with
              | zero =>
                have hN2eq : (N : ℤ) = 3 * (q : ℤ) + 2 := by omega
                exact DrfSummary.trackedSharedDRF_of_case2DFast (q := q) hM2 hM2Rules (by simp [AffDom.Holds]; omega) htmaps
                  (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                    (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW
              | succ r2 =>
                cases r2 with
                | zero =>
                  have hN3eq : (N : ℤ) = 3 * (q : ℤ) + 3 := by omega
                  exact DrfSummary.trackedSharedDRF_of_case2DFast (q := q) hM0 hM0Rules (by simp [AffDom.Holds]; omega) htmaps
                    (dgBaseAtoms_sound hActEv hNEv hNAltEv (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
                      (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW
                | succ _ => omega

/-- General periodic case-split bundle for 2D fast DRF of any period `P ≥ 1` and minimum head-peel `minHead ≥ 1`. -/
theorem periodic_drf2DFast
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {P minHead maxN qMax : Nat} {bAct : ℤ} {N : Nat}
    {mkBase : SymVal → SymVal → List (SymTerm × SymVal)} {fuel : Nat}
    (hP : 1 ≤ P)
    (hHead : 1 ≤ minHead)
    (hQMax : maxN ≤ P * qMax + (P + minHead - 1))
    (hbBit : bAct = 0 ∨ bAct = 1)
    (hN : 1 ≤ N ∧ N ≤ maxN)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hBase : ∀ (vAct vN : SymVal) (q : Nat),
      vAct.Matches 0 q 0 0 bAct → vN.Matches 0 q 0 0 (N : ℤ) →
      AtomsSound (cutThreadEnv cuts L cid 0) M₀ 0 q 0 0 (mkBase vAct vN))
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spInact : CaseSpec2DFast} {stInact slInact : List SymTerm}
    (hInact : checkCase2DFastBase S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (mkBase (.aff (Aff3.const 0)) .anyInt) stInact slInact fuel spInact = true)
    (hInactRules : SyncRulesValid2D S.sync 1 spInact)
    (spSmall : Fin (P + minHead - 1) → CaseSpec2DFast) (stSmall slSmall : Fin (P + minHead - 1) → List SymTerm)
    (hSmall : ∀ r : Fin (P + minHead - 1),
      checkCase2DFastBase S { xMax := 0, qMax := 1, nQ := 0, nC := ((r.1 + 1 : Nat) : ℤ), sumMax := ((r.1 + 1 : Nat) : ℤ) } tmapVals
        (mkBase (.aff (Aff3.const 1)) (.aff (Aff3.const ((r.1 + 1 : Nat) : ℤ))))
        (stSmall r) (slSmall r) fuel (spSmall r) = true)
    (hSmallRules : ∀ r : Fin (P + minHead - 1), SyncRulesValid2D S.sync 1 (spSmall r))
    (spMod : Fin P → CaseSpec2DFast) (stMod slMod : Fin P → List SymTerm)
    (hMod : ∀ r : Fin P,
      checkCase2DFastBase S
        { xMax := 0, qMax := (qMax : ℤ), nQ := (P : ℤ), nC := ((r.1 + minHead : Nat) : ℤ),
          sumMax := (P : ℤ) * (qMax : ℤ) + ((r.1 + minHead : Nat) : ℤ) } tmapVals
        (mkBase (.aff (Aff3.const 1)) (.aff ⟨0, (P : ℤ), 0, ((r.1 + minHead : Nat) : ℤ)⟩))
        (stMod r) (slMod r) fuel (spMod r) = true)
    (hModRules : ∀ r : Fin P, SyncRulesValid2D S.sync (qMax : ℤ) (spMod r)) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  rcases hbBit with rfl | rfl
  · exact DrfSummary.trackedSharedDRF_of_case2DFast (q := 1) hInact hInactRules
      (by simp [AffDom.Holds]) htmaps
      (hBase _ _ 1 (by simp [SymVal.Matches, Aff3.eval, Aff3.const]) trivial) hE hW
  · by_cases hLeP : N ≤ P + minHead - 1
    · let r : Fin (P + minHead - 1) := ⟨N - 1, by omega⟩
      exact DrfSummary.trackedSharedDRF_of_case2DFast (q := 1) (hSmall r) (hSmallRules r)
        (by simp [AffDom.Holds]; omega) htmaps
        (hBase _ _ 1 (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
          (by simp [SymVal.Matches, Aff3.eval, Aff3.const, r]; omega)) hE hW
    · have hDiv := Nat.div_add_mod (N - minHead) P
      let q : Nat := (N - minHead) / P
      let r : Fin P := ⟨(N - minHead) % P, Nat.mod_lt _ (by omega)⟩
      have hqGe1 : 1 ≤ q := by dsimp only [q]; exact Nat.div_pos (by omega) (by omega)
      have hqLe : q ≤ qMax := by dsimp only [q]; exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
      have hNEq : (N : ℤ) = (P : ℤ) * (q : ℤ) + ((r.1 + minHead : Nat) : ℤ) := by dsimp only [q, r]; omega
      have hMulLe : (P : ℤ) * (q : ℤ) ≤ (P : ℤ) * (qMax : ℤ) :=
        Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hqLe) (Int.natCast_nonneg P)
      exact DrfSummary.trackedSharedDRF_of_case2DFast (q := q) (hMod r) (hModRules r)
        (by simp [AffDom.Holds]; omega) htmaps
        (hBase _ _ q (by simp [SymVal.Matches, Aff3.eval, Aff3.const])
          (by simp [SymVal.Matches, Aff3.eval]; omega)) hE hW

/-- Fast deduplicated master DRF theorem for DeepGEMM persistent SM90 GEMM of any period `P ≥ 1`. -/
theorem dgPersistent_periodic_drf2DFast
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff numSMs P qMax : Nat} {useAlt : Bool} {fuel : Nat}
    (hP : 1 ≤ P)
    (hSM : 1 ≤ numSMs ∧ numSMs ≤ 1024)
    (hQMax : 1073741792 / (numSMs : ℤ) + 1 ≤ (P : ℤ) * (qMax : ℤ) + (P : ℤ))
    (hcx : cid.x < 2 ^ 31)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spInact : CaseSpec2DFast} {stInact slInact : List SymTerm}
    (hNoneChk : checkInactiveNoneDrf2D S (dgActTerm paramOff) = true)
    (hInact : checkCase2DFastBase S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 0)) .anyInt) stInact slInact fuel spInact = true)
    (hInactRules : SyncRulesValid2D S.sync 1 spInact)
    (spSmall : Fin P → CaseSpec2DFast) (stSmall slSmall : Fin P → List SymTerm)
    (hSmall : ∀ r : Fin P,
      checkCase2DFastBase S { xMax := 0, qMax := 1, nQ := 0, nC := ((r.1 + 1 : Nat) : ℤ), sumMax := ((r.1 + 1 : Nat) : ℤ) } tmapVals
        (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff (Aff3.const ((r.1 + 1 : Nat) : ℤ))))
        (stSmall r) (slSmall r) fuel (spSmall r) = true)
    (hSmallRules : ∀ r : Fin P, SyncRulesValid2D S.sync 1 (spSmall r))
    (spMod : Fin P → CaseSpec2DFast) (stMod slMod : Fin P → List SymTerm)
    (hMod : ∀ r : Fin P,
      checkCase2DFastBase S
        { xMax := 0, qMax := (qMax : ℤ), nQ := (P : ℤ), nC := ((r.1 + 1 : Nat) : ℤ),
          sumMax := (P : ℤ) * (qMax : ℤ) + ((r.1 + 1 : Nat) : ℤ) } tmapVals
        (dgBaseAtoms paramOff numSMs useAlt (.aff (Aff3.const 1)) (.aff ⟨0, (P : ℤ), 0, ((r.1 + 1 : Nat) : ℤ)⟩))
        (stMod r) (slMod r) fuel (spMod r) = true)
    (hModRules : ∀ r : Fin P, SyncRulesValid2D S.sync (qMax : ℤ) (spMod r)) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with
      hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact trackedSharedDRF_of_inactiveNone2D hNoneChk (fun t => dgActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1Lt, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgPersistent_eval_of_zSum (cuts := cuts) (M₀ := M₀) hSM hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    exact periodic_drf2DFast (P := P) (minHead := 1) (maxN := P * qMax + P) (qMax := qMax)
      hP (le_refl _) (by omega) hbBit ⟨hN1Lt, by omega⟩ htmaps
      (fun vAct vN q hA hNv => dgBaseAtoms_sound hActEv hNEv hNAltEv hA hNv)
      hE hW hInact hInactRules spSmall stSmall slSmall hSmall hSmallRules
      spMod stMod slMod hMod hModRules

/-- Fast deduplicated master DRF theorem for SM100 DeepGEMM 148-SM persistent GEMM of any period `P ≥ 1`
and minimum head-peel `minHead ≥ 1`. -/
theorem dgSm100Magic148_periodic_drf2DFast
    {S : DrfSummary} {L : Launch 𝕜} {cid : Dim3} {M₀ : Mem 𝕜} {cuts : CutVal}
    {tmapVals : List (Nat × ℤ)} {paramOff shlAmt P minHead qMax : Nat} {fuel : Nat}
    (hP : 1 ≤ P)
    (hHead : 1 ≤ minHead)
    (hShl : shlAmt ≤ 31)
    (hQMax : 29020050 ≤ P * qMax + (P + minHead - 1))
    (hcx : cid.x < 2 ^ 31)
    (htmaps : ∀ p ∈ tmapVals, cutThreadEnv cuts L cid 0 (.tmapBytes p.1) = some (.int p.2))
    (hE : (S.sync.syncModel L cid M₀ cuts).Exact (S.sync.syncPlan L cid M₀ cuts))
    (hW : (S.sync.syncModel L cid M₀ cuts).WellNumbered (S.sync.syncPlan L cid M₀ cuts))
    {spInact : CaseSpec2DFast} {stInact slInact : List SymTerm}
    (hNoneChk : checkInactiveNoneDrf2D S (dgSm100ActTerm paramOff shlAmt) = true)
    (hInact : checkCase2DFastBase S { xMax := 0, qMax := 1, sumMax := 0 } tmapVals
      (dgSm100BaseAtoms paramOff shlAmt (.aff (Aff3.const 0)) .anyInt) stInact slInact fuel spInact = true)
    (hInactRules : SyncRulesValid2D S.sync 1 spInact)
    (spSmall : Fin (P + minHead - 1) → CaseSpec2DFast) (stSmall slSmall : Fin (P + minHead - 1) → List SymTerm)
    (hSmall : ∀ r : Fin (P + minHead - 1),
      checkCase2DFastBase S { xMax := 0, qMax := 1, nQ := 0, nC := ((r.1 + 1 : Nat) : ℤ), sumMax := ((r.1 + 1 : Nat) : ℤ) } tmapVals
        (dgSm100BaseAtoms paramOff shlAmt (.aff (Aff3.const 1)) (.aff (Aff3.const ((r.1 + 1 : Nat) : ℤ))))
        (stSmall r) (slSmall r) fuel (spSmall r) = true)
    (hSmallRules : ∀ r : Fin (P + minHead - 1), SyncRulesValid2D S.sync 1 (spSmall r))
    (spMod : Fin P → CaseSpec2DFast) (stMod slMod : Fin P → List SymTerm)
    (hMod : ∀ r : Fin P,
      checkCase2DFastBase S
        { xMax := 0, qMax := (qMax : ℤ), nQ := (P : ℤ), nC := ((r.1 + minHead : Nat) : ℤ),
          sumMax := (P : ℤ) * (qMax : ℤ) + ((r.1 + minHead : Nat) : ℤ) } tmapVals
        (dgSm100BaseAtoms paramOff shlAmt (.aff (Aff3.const 1)) (.aff ⟨0, (P : ℤ), 0, ((r.1 + minHead : Nat) : ℤ)⟩))
        (stMod r) (slMod r) fuel (spMod r) = true)
    (hModRules : ∀ r : Fin P, SyncRulesValid2D S.sync (qMax : ℤ) (spMod r)) :
    ∀ i < S.sharedAccesses.length, ∀ j < S.sharedAccesses.length, i ≤ j →
      ∀ a₁ a₂, S.sharedAccesses[i]? = some a₁ → S.sharedAccesses[j]? = some a₂ →
      (a₁.write = true ∨ a₂.write = true) →
      ∀ (t₁ p₁ : Nat) (iters₁ : List (Nat × Nat)) (t₂ p₂ : Nat) (iters₂ : List (Nat × Nat)),
        S.ActiveSharedOcc L cid M₀ cuts a₁ t₁ p₁ iters₁ →
        S.ActiveSharedOcc L cid M₀ cuts a₂ t₂ p₂ iters₂ →
        (i, t₁, p₁, iters₁) ≠ (j, t₂, p₂, iters₂) →
        S.SyncHbOrdered L cid M₀ cuts a₁ t₁ iters₁ a₂ t₂ iters₂ ∨
        ∀ addr₁ addr₂,
          evalInt (accessValEnv cuts L cid t₁ p₁ iters₁) M₀ a₁.addr = some addr₁ →
          evalInt (accessValEnv cuts L cid t₂ p₂ iters₂) M₀ a₂.addr = some addr₂ →
          (DisjointMod 4294967296 addr₁ a₁.bytes addr₂ a₂.bytes ∨
           DrfSummary.BenignSharedOverlap M₀ (accessValEnv cuts L cid t₁ p₁ iters₁) a₁ addr₁
             (accessValEnv cuts L cid t₂ p₂ iters₂) a₂ addr₂) := by
  rcases dgSumTerm_evalVal_cases (L := L) (cid := cid) (M₀ := M₀) (cuts := cuts) (paramOff := paramOff) with
      hNone | ⟨zSum, hzSumLo, hzSumHi, hSumEv⟩
  · exact trackedSharedDRF_of_inactiveNone2D hNoneChk (fun t => dgSm100ActTerm_none_of_sum_none (hNone t))
  · obtain ⟨bAct, N, hbBit, hN1Lt, hNHi, hActEv, hNEv, hNAltEv⟩ :=
      dgSm100Magic148_eval_of_zSum (cuts := cuts) (M₀ := M₀) hShl hcx ⟨hzSumLo, hzSumHi⟩ hSumEv
    exact periodic_drf2DFast (P := P) (minHead := minHead) (maxN := 29020050) (qMax := qMax)
      hP hHead hQMax hbBit ⟨hN1Lt, hNHi⟩ htmaps
      (fun vAct vN q hA hNv => dgSm100BaseAtoms_sound hActEv hNEv hNAltEv hA hNv)
      hE hW hInact hInactRules spSmall stSmall slSmall hSmall hSmallRules
      spMod stMod slMod hMod hModRules

end CaseDrf2D

end PtxSem.Symbolic.Reconstruct.DlfDrf.PipeDrf2D
