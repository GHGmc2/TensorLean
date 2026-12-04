import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Reconstruct.Bridge
import Reconstruct.TermEquiv

/-!
# General Transcendental Constant Approximation Bridge (`ApproxBridge`)

Elementary, zero-`sorry`, zero-SMT real-analysis and `SymTerm.evalVal` lemmas connecting PTX's
compiled floating-point transcendental idioms (such as `ex2.approx.f32 (x * 0f3FB8AA3B)` for
`exp(x)`, where `0f3FB8AA3B = 12102203 / 2^23 ≈ log₂(e)`) to their exact mathematical counterparts
(`Real.exp`, `sigmoid`, `silu`) within `.allclose` tolerances.

All proofs are completely elementary (AM-GM + `Real.add_one_le_exp` + `Real.log_two_gt_d9` /
`Real.log_two_lt_d9`), requiring no calculus or numerical axioms.
-/

namespace PtxSem.Symbolic.Reconstruct.ApproxBridge
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.Reconstruct.Bridge
open PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.Summary
open Spec Spec.Lowering Frontend

/-! ## 1. Exact IEEE-754 Constant Decodings & Elementary Real Analysis Bounds -/

/-- The IEEE-754 fp32 bit pattern `0x3FB8AA3B` (`1069066811`) for `log₂(e)` decodes exactly to
`(12102203 / 2^23 : ℝ)` under `FP.ofBits .fp32`. -/
theorem fp_ofBits_log2e_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1069066811 = some (((12102203 / (2 ^ 23 : ℝ) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

/-- The IEEE-754 fp32 bit pattern `0x3F800000` (`1065353216`) decodes to `1 : ℝ`. -/
theorem fp_ofBits_one_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1065353216 = some (((1 : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

/-- The IEEE-754 fp32 bit pattern `0` decodes to `0 : ℝ`. -/
theorem fp_ofBits_zero_real :
    FP.ofBits (𝕜 := ℝ) .fp32 0 = some (((0 : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

/-- Exact numeric accuracy of `fp32(log₂ e) * ln 2 ≈ 1`:
`|(12102203 / 2^23) * Real.log 2 - 1| < 15 / 10^9`. -/
theorem fp32Log2e_mul_log2_close :
    |(12102203 / (2 ^ 23 : ℝ)) * Real.log 2 - 1| < 15 / (10 ^ 9 : ℝ) := by
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  rw [abs_lt]
  constructor <;> linarith

/-- Elementary helper: for `0 ≤ s ≤ 1/2`, `exp s - exp (-s) ≤ 4 * s`.
Proof uses only `1 - s ≤ exp (-s)` (`Real.add_one_le_exp`), so `exp s = (exp (-s))⁻¹ ≤ (1 - s)⁻¹`. -/
theorem exp_sub_exp_neg_le_four_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    Real.exp s - Real.exp (-s) ≤ 4 * s := by
  have h1 : 1 - s ≤ Real.exp (-s) := by
    have := Real.add_one_le_exp (-s); linarith
  have hpos : 0 < 1 - s := by linarith
  have hexp_inv : Real.exp s = (Real.exp (-s))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  have h2 : Real.exp s ≤ (1 - s)⁻¹ := by
    rw [hexp_inv]
    exact inv_anti₀ hpos h1
  have h3 : (1 - s)⁻¹ - (1 - s) ≤ 4 * s := by
    have hmul : (1 - s) * ((1 - s)⁻¹ - (1 - s)) = 1 - (1 - s) ^ 2 := by
      field_simp
    have h4 : 1 - (1 - s) ^ 2 ≤ (1 - s) * (4 * s) := by nlinarith
    have : (1 - s) * ((1 - s)⁻¹ - (1 - s)) ≤ (1 - s) * (4 * s) := by linarith
    exact le_of_mul_le_mul_left this hpos
  linarith

/-- Elementary logistic-function Lipschitz bound (no calculus/MVT required!):
for any `u, v : ℝ` with `|u - v| ≤ 1`,
`|1 / (1 + exp (-u)) - 1 / (1 + exp (-v))| ≤ |u - v| / 2`. -/
theorem sigmoid_diff_le_half (u v : ℝ) (huv : |u - v| ≤ 1) :
    |1 / (1 + Real.exp (-u)) - 1 / (1 + Real.exp (-v))| ≤ |u - v| / 2 := by
  have hle : ∀ a b : ℝ, a ≤ b → b - a ≤ 1 →
      |1 / (1 + Real.exp (-b)) - 1 / (1 + Real.exp (-a))| ≤ (b - a) / 2 := by
    intro a b hab hba1
    set s : ℝ := (b - a) / 2
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 / 2 := by dsimp [s]; linarith
    have hEa : 0 < Real.exp (-a) := Real.exp_pos (-a)
    have hEb : 0 < Real.exp (-b) := Real.exp_pos (-b)
    have hDa : 0 < 1 + Real.exp (-a) := by linarith
    have hDb : 0 < 1 + Real.exp (-b) := by linarith
    have hsub : 1 / (1 + Real.exp (-b)) - 1 / (1 + Real.exp (-a)) =
        (Real.exp (-a) - Real.exp (-b)) / ((1 + Real.exp (-b)) * (1 + Real.exp (-a))) := by
      field_simp; ring
    have hEa_ge_Eb : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have hdiff_nn : 0 ≤ 1 / (1 + Real.exp (-b)) - 1 / (1 + Real.exp (-a)) := by
      rw [hsub]
      exact div_nonneg (by linarith) (mul_pos hDb hDa).le
    rw [abs_of_nonneg hdiff_nn, hsub]
    set m : ℝ := -(a + b) / 2
    have hma : -a = m + s := by dsimp [m, s]; ring
    have hmb : -b = m + (-s) := by dsimp [m, s]; ring
    have hEm : 0 < Real.exp m := Real.exp_pos m
    have hnum : Real.exp (-a) - Real.exp (-b) = Real.exp m * (Real.exp s - Real.exp (-s)) := by
      rw [hma, hmb, Real.exp_add, Real.exp_add]; ring
    have hden_ge : 4 * Real.exp m ≤ (1 + Real.exp (-b)) * (1 + Real.exp (-a)) := by
      rw [hma, hmb, Real.exp_add, Real.exp_add]
      have hprod : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hsq1 : 0 ≤ (1 - Real.exp m) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (Real.exp (s / 2) - Real.exp (-(s / 2))) ^ 2 := sq_nonneg _
      have hsum : 2 ≤ Real.exp s + Real.exp (-s) := by
        have hp1 : Real.exp (s / 2) * Real.exp (s / 2) = Real.exp s := by
          rw [← Real.exp_add]; congr 1; ring
        have hp2 : Real.exp (-(s / 2)) * Real.exp (-(s / 2)) = Real.exp (-s) := by
          rw [← Real.exp_add]; congr 1; ring
        have hp3 : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [hsq2, hp1, hp2, hp3]
      have hmul_eq : (1 + Real.exp m * Real.exp (-s)) * (1 + Real.exp m * Real.exp s) =
          1 + Real.exp m * (Real.exp s + Real.exp (-s)) + Real.exp m * Real.exp m := by
        calc (1 + Real.exp m * Real.exp (-s)) * (1 + Real.exp m * Real.exp s)
            = 1 + Real.exp m * (Real.exp s + Real.exp (-s)) +
                Real.exp m * Real.exp m * (Real.exp (-s) * Real.exp s) := by ring
          _ = 1 + Real.exp m * (Real.exp s + Real.exp (-s)) + Real.exp m * Real.exp m := by
                rw [hprod, mul_one]
      rw [hmul_eq]
      nlinarith [hsq1, hEm, hsum]
    have hexp_bd : Real.exp s - Real.exp (-s) ≤ 4 * s := exp_sub_exp_neg_le_four_mul hs0 hs1
    rw [div_le_iff₀ (mul_pos hDb hDa), hnum]
    have : Real.exp m * (Real.exp s - Real.exp (-s)) ≤ Real.exp m * (4 * s) :=
      mul_le_mul_of_nonneg_left hexp_bd hEm.le
    nlinarith [hden_ge, hs0]
  rcases le_total u v with hle_uv | hle_vu
  · rw [abs_sub_comm (1 / (1 + Real.exp (-u))), abs_sub_comm u v]
    have hsub : v - u = |v - u| := (abs_of_nonneg (by linarith)).symm
    rw [← hsub]
    exact hle u v hle_uv (by rw [hsub, abs_sub_comm]; exact huv)
  · have hsub : u - v = |u - v| := (abs_of_nonneg (by linarith)).symm
    rw [← hsub]
    exact hle v u hle_vu (by rw [hsub]; exact huv)

/-- General scaled-SiLU approximation bound:
`|b * (z / (1 + exp (-κ * z))) - b * (z / (1 + exp (-z)))| ≤ |b| * z^2 * |κ - 1| / 2`
whenever `|κ - 1| * |z| ≤ 1`. -/
theorem silu_mul_scale_close (b z κ : ℝ) (hsmall : |κ - 1| * |z| ≤ 1) :
    |b * (z / (1 + Real.exp (-(κ * z)))) - b * (z / (1 + Real.exp (-z)))| ≤
      |b| * z ^ 2 * |κ - 1| / 2 := by
  have hfactor : b * (z / (1 + Real.exp (-(κ * z)))) - b * (z / (1 + Real.exp (-z))) =
      b * z * (1 / (1 + Real.exp (-(κ * z))) - 1 / (1 + Real.exp (-z))) := by ring
  rw [hfactor, abs_mul, abs_mul]
  have huv : |κ * z - z| ≤ 1 := by
    have : κ * z - z = (κ - 1) * z := by ring
    rw [this, abs_mul]; exact hsmall
  have hsig := sigmoid_diff_le_half (κ * z) z huv
  have hkz : |κ * z - z| = |κ - 1| * |z| := by
    have : κ * z - z = (κ - 1) * z := by ring
    rw [this, abs_mul]
  rw [hkz] at hsig
  have hmul : |b| * |z| * |1 / (1 + Real.exp (-(κ * z))) - 1 / (1 + Real.exp (-z))| ≤
      |b| * |z| * (|κ - 1| * |z| / 2) :=
    mul_le_mul_of_nonneg_left hsig (mul_nonneg (abs_nonneg b) (abs_nonneg z))
  have hrhs : |b| * |z| * (|κ - 1| * |z| / 2) = |b| * z ^ 2 * |κ - 1| / 2 := by
    have hzsq : |z| * |z| = z ^ 2 := by rw [← sq, sq_abs]
    calc |b| * |z| * (|κ - 1| * |z| / 2)
        = |b| * (|z| * |z|) * |κ - 1| / 2 := by ring
      _ = |b| * z ^ 2 * |κ - 1| / 2 := by rw [hzsq]
  linarith

/-- Corollary specialized to PTX's `ex2(x * fp32(log₂ e))`: when `|b| ≤ B`, `|z| ≤ Z`, and
`(15 / 10^9) * Z ≤ 1`,
`|b * (z / (1 + exp (-(z * (12102203 / 2^23) * log 2)))) - b * (z / (1 + exp (-z)))| ≤ B * Z^2 * (15 / (2 * 10^9))`. -/
theorem silu_mul_fp32Log2e_close {b z B Z : ℝ}
    (hb : |b| ≤ B) (hz : |z| ≤ Z) (hsmall : (15 / (10 ^ 9 : ℝ)) * Z ≤ 1) :
    |b * (z / (1 + Real.exp (-((12102203 / (2 ^ 23 : ℝ)) * Real.log 2 * z)))) -
      b * (z / (1 + Real.exp (-z)))| ≤ B * Z ^ 2 * (15 / (2 * 10 ^ 9 : ℝ)) := by
  set κ : ℝ := (12102203 / (2 ^ 23 : ℝ)) * Real.log 2
  have hκ : |κ - 1| < 15 / (10 ^ 9 : ℝ) := fp32Log2e_mul_log2_close
  have hZ0 : 0 ≤ Z := le_trans (abs_nonneg z) hz
  have hB0 : 0 ≤ B := le_trans (abs_nonneg b) hb
  have hkz : |κ - 1| * |z| ≤ 1 := by
    calc |κ - 1| * |z| ≤ (15 / (10 ^ 9 : ℝ)) * Z :=
          mul_le_mul hκ.le hz (abs_nonneg z) (by positivity)
      _ ≤ 1 := hsmall
  have h1 := silu_mul_scale_close b z κ hkz
  have hz2 : z ^ 2 ≤ Z ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) hz 2
  have h2 : |b| * z ^ 2 * |κ - 1| / 2 ≤ B * Z ^ 2 * (15 / (10 ^ 9 : ℝ)) / 2 := by
    have ha : |b| * z ^ 2 ≤ B * Z ^ 2 := mul_le_mul hb hz2 (sq_nonneg z) hB0
    have hb' : |b| * z ^ 2 * |κ - 1| ≤ B * Z ^ 2 * (15 / (10 ^ 9 : ℝ)) :=
      mul_le_mul ha hκ.le (abs_nonneg _) (mul_nonneg hB0 (sq_nonneg Z))
    linarith
  calc |b * (z / (1 + Real.exp (-(κ * z)))) - b * (z / (1 + Real.exp (-z)))|
      ≤ |b| * z ^ 2 * |κ - 1| / 2 := h1
    _ ≤ B * Z ^ 2 * (15 / (10 ^ 9 : ℝ)) / 2 := h2
    _ = B * Z ^ 2 * (15 / (2 * 10 ^ 9 : ℝ)) := by ring

/-! ## 2. General Packed-2 Spec-Backed Memory Read Extractor -/

/-- For any packed 2-element read `r ∈ w.reads` (`r.span = 2`) backed by `ReadsLand` at a specific
`(sz, s, i_in)` satisfying `LoweredSpec.pre`: extracts the exact spec tensor view, indices `e₀, e₁`,
float formats `f₀, f₁`, and values `x₀, x₁` held in `M₀` at `r.addr`! -/
theorem load_packed2_spec_of_readLands {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hL : E.LaunchFits block L)
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hcells : MemRead.CellsDisjoint M₀)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {sz : Sizes} {s : State sz} {i_in : In sz}
    (hp_sz : (LoweredSpec.of (spec sz) params binding L).pre s i_in M₀)
    {layout : Spec.Layout (State sz) (In sz) (Out sz)}
    (hlayout : (spec sz).Layout = some layout)
    {w : WriteSummary} (hw : w ∈ E.writes)
    {r : ValueRead} (hr : r ∈ w.reads) (hsp2 : r.span = 2)
    {c : Fin L.nctaid.size} {i_th : Fin E.ntid}
    (hguard : w.guard.holdsIn (gridEnvV L E.ntid c i_th) M₀)
    (hcond : r.cond.holdsIn (gridEnvV L E.ntid c i_th) M₀) :
    ∃ (view' : TensorLayout (State sz × In sz)) (_ : layout.inputs[r.elem.view]? = some view')
      (f' : view'.shape.Tensor Spec.Layout.Expr) (_ : view'.f_layout = some f')
      (a_r : Nat) (e₀ e₁ : view'.shape.Index) (q₀ q₁ : ℤ) (f₀ f₁ : Spec.Numerics.FloatFormat)
      (x₀ x₁ : ExtReal 𝕜),
      r.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int a_r) ∧
      M₀.load a_r r.width = some (.pair (.num f₀ x₀) (.num f₁ x₁)) ∧
      eval binding params L M₀ (view'.var[e₀] + f'[e₀]) = some (.pointer q₀ (.float f₀)) ∧
      eval binding params L M₀ (view'.var[e₁] + f'[e₁]) = some (.pointer q₁ (.float f₁)) ∧
      (⌞(view'.tensor (s, i_in))[e₀]⌟ : Option (SrcValue 𝕜)) = some (.real x₀) ∧
      (⌞(view'.tensor (s, i_in))[e₁]⌟ : Option (SrcValue 𝕜)) = some (.real x₁) := by
  obtain ⟨-, -, hspec, -, -, hmem⟩ := hpre
  obtain ⟨layout', hlayout', hins, -⟩ := hforms sz
  dsimp only [MemSpec.of, MemSpec.HasViewForms] at hlayout' hins
  rw [hlayout] at hlayout'; cases hlayout'
  have hgrid : Summary.InGrid L E.ntid (L.nctaid.pos c.val) i_th.val := inGrid_of_fin c i_th
  dsimp only [MemSpec.of, KernelSummary.ReadsLand, KernelSummary.WriteReadsLand] at hreads
  obtain ⟨view', hv', f', hf'', idx', _, start', hstart', -, hrunr⟩ :=
    hreads L M₀ sz s i_in hL hspec hp_sz w hw r hr (L.nctaid.pos c.val) i_th.val hgrid hguard hcond layout hlayout
  have hin' : view' ∈ layout.inputs := List.mem_of_getElem? hv'
  have hinm := ((hmem sz s i_in hp_sz).1 layout hlayout).1 view' hin' f' hf''
  obtain ⟨hshape₀, hat₀⟩ := hrunr 0 (by omega)
  obtain ⟨e₀, he₀⟩ := hshape₀.exists_toInts
  obtain ⟨q₀, t₀, w₀, heval₀, hw₀, hbytes₀, hsq₀, hal₀⟩ := hat₀ e₀ he₀
  obtain ⟨hshape₁, hat₁⟩ := hrunr 1 (by omega)
  obtain ⟨e₁, he₁⟩ := hshape₁.exists_toInts
  obtain ⟨q₁, t₁, w₁, heval₁, hw₁, hbytes₁, hsq₁, hal₁⟩ := hat₁ e₁ he₁
  have hw10 : w₀ = w₁ := width_eq_of_bytes (by rw [hsp2] at hbytes₀ hbytes₁; omega)
  rcases hw10 with rfl
  obtain ⟨hq0, hqlt0⟩ := hinm e₀ q₀ t₀ w₀ heval₀ hw₀
  obtain ⟨hq1, hqlt1⟩ := hinm e₁ q₁ t₁ w₀ heval₁ hw₁
  rcases hal₀ with h | ⟨hal_r, ⟨f₀, rfl⟩, x₀, hx₀⟩
  · omega
  rcases hal₁ with h | ⟨-, ⟨f₁, rfl⟩, x₁, hx₁⟩
  · omega
  obtain ⟨hst_eq, hq1_eq⟩ := Summary.run_places_of_width (by omega)
    (by omega : 1 < r.span) hbytes₀ ⟨hq0, hqlt0⟩ ⟨hq1, hqlt1⟩ hsq₀ hsq₁ (.inr hal_r)
  have hpre_exact : ∀ (e : view'.shape.Index) (q : ℤ) (F : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜),
      eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer q (.float F)) →
      (⌞(view'.tensor (s, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x) →
      SrcValue.Same (read M₀ q (.float F)) (some (.real x)) := by
    intro e q F x hev hx
    have hlow := hp_sz
    dsimp only [LoweredSpec.of] at hlow
    rw [hlayout] at hlow
    simp only [lower] at hlow
    have hv_in := hlow.2 view' hin'
    rw [hins view' hin', Tolerance.holds_none] at hv_in
    have hve := hv_in e
    have habs : Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i_in))[e] = false :=
      absent_eq_false_of_srcValue_some hx
    dsimp only [getElem] at hev habs hx ⊢
    simp only [hf'', getElem, deref, habs, Bool.false_eq_true, ↓reduceIte, hev, hx, Tolerance.ElemHolds] at hve
    exact hve
  have hl₀ := Summary.load_of_same_float hw₀ (hpre_exact e₀ q₀ f₀ x₀ heval₀ hx₀)
  have hl₁ := Summary.load_of_same_float hw₁ (hpre_exact e₁ q₁ f₁ x₁ heval₁ hx₁)
  have hd : w₀.double? = some r.width :=
    Summary.double_of_bytes (by rw [hsp2] at hbytes₀; omega)
  have hal_nat : q₀.toNat % r.width.bytes = 0 :=
    Summary.toNat_emod_eq_zero hq0 (by simpa using hal_r)
  have hload : M₀.load q₀.toNat r.width = some (.pair (.num f₀ x₀) (.num f₁ x₁)) := by
    have h1' : MemRead.load M₀ (q₀.toNat + w₀.bytes) w₀ = some (.num f₁ x₁) := by
      rw [show q₀.toNat + w₀.bytes = q₁.toNat by omega]; exact hl₁.2
    exact MemRead.load_double_of_halves hcells hd hal_nat hl₀.2 h1'
  have haddr_val : r.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int q₀.toNat) := by
    rw [Int.toNat_of_nonneg hq0, ← hst_eq]
    exact evalInt_eq_some_iff.mp hstart'
  exact ⟨view', hv', f', hf'', q₀.toNat, e₀, e₁, q₀, q₁, f₀, f₁, x₀, x₁,
    haddr_val, hload, heval₀, heval₁, hx₀, hx₁⟩

/-- Indexed variant of `load_packed2_spec_of_readLands`: additionally exposes the symbolic index
tuple `idx'` (`r.elem.indicesAt = some idx'`) and exact lane index witnesses `e₀.toInts = bumpLast idx' 0`,
`e₁.toInts = bumpLast idx' 1`, allowing `DirectValuesBridge` to align input tensor elements directly
with output indices. -/
theorem load_packed2_spec_indexed_of_readLands {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hL : E.LaunchFits block L)
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hcells : MemRead.CellsDisjoint M₀)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {sz : Sizes} {s : State sz} {i_in : In sz}
    (hp_sz : (LoweredSpec.of (spec sz) params binding L).pre s i_in M₀)
    {layout : Spec.Layout (State sz) (In sz) (Out sz)}
    (hlayout : (spec sz).Layout = some layout)
    {w : WriteSummary} (hw : w ∈ E.writes)
    {r : ValueRead} (hr : r ∈ w.reads) (hsp2 : r.span = 2)
    {c : Fin L.nctaid.size} {i_th : Fin E.ntid}
    (hguard : w.guard.holdsIn (gridEnvV L E.ntid c i_th) M₀)
    (hcond : r.cond.holdsIn (gridEnvV L E.ntid c i_th) M₀) :
    ∃ (view' : TensorLayout (State sz × In sz)) (_ : layout.inputs[r.elem.view]? = some view')
      (f' : view'.shape.Tensor Spec.Layout.Expr) (_ : view'.f_layout = some f')
      (idx' : List ℤ) (_ : r.elem.indicesAt (gridEnvV L E.ntid c i_th) M₀ = some idx')
      (a_r : Nat) (e₀ e₁ : view'.shape.Index) (q₀ q₁ : ℤ) (f₀ f₁ : Spec.Numerics.FloatFormat)
      (x₀ x₁ : ExtReal 𝕜),
      e₀.toInts = Summary.bumpLast idx' 0 ∧
      e₁.toInts = Summary.bumpLast idx' 1 ∧
      r.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int a_r) ∧
      M₀.load a_r r.width = some (.pair (.num f₀ x₀) (.num f₁ x₁)) ∧
      eval binding params L M₀ (view'.var[e₀] + f'[e₀]) = some (.pointer q₀ (.float f₀)) ∧
      eval binding params L M₀ (view'.var[e₁] + f'[e₁]) = some (.pointer q₁ (.float f₁)) ∧
      (⌞(view'.tensor (s, i_in))[e₀]⌟ : Option (SrcValue 𝕜)) = some (.real x₀) ∧
      (⌞(view'.tensor (s, i_in))[e₁]⌟ : Option (SrcValue 𝕜)) = some (.real x₁) := by
  obtain ⟨-, -, hspec, -, -, hmem⟩ := hpre
  obtain ⟨layout', hlayout', hins, -⟩ := hforms sz
  dsimp only [MemSpec.of, MemSpec.HasViewForms] at hlayout' hins
  rw [hlayout] at hlayout'; cases hlayout'
  have hgrid : Summary.InGrid L E.ntid (L.nctaid.pos c.val) i_th.val := inGrid_of_fin c i_th
  dsimp only [MemSpec.of, KernelSummary.ReadsLand, KernelSummary.WriteReadsLand] at hreads
  obtain ⟨view', hv', f', hf'', idx', hidx', start', hstart', -, hrunr⟩ :=
    hreads L M₀ sz s i_in hL hspec hp_sz w hw r hr (L.nctaid.pos c.val) i_th.val hgrid hguard hcond layout hlayout
  have hin' : view' ∈ layout.inputs := List.mem_of_getElem? hv'
  have hinm := ((hmem sz s i_in hp_sz).1 layout hlayout).1 view' hin' f' hf''
  obtain ⟨hshape₀, hat₀⟩ := hrunr 0 (by omega)
  obtain ⟨e₀, he₀⟩ := hshape₀.exists_toInts
  obtain ⟨q₀, t₀, w₀, heval₀, hw₀, hbytes₀, hsq₀, hal₀⟩ := hat₀ e₀ he₀
  obtain ⟨hshape₁, hat₁⟩ := hrunr 1 (by omega)
  obtain ⟨e₁, he₁⟩ := hshape₁.exists_toInts
  obtain ⟨q₁, t₁, w₁, heval₁, hw₁, hbytes₁, hsq₁, hal₁⟩ := hat₁ e₁ he₁
  have hw10 : w₀ = w₁ := width_eq_of_bytes (by rw [hsp2] at hbytes₀ hbytes₁; omega)
  rcases hw10 with rfl
  obtain ⟨hq0, hqlt0⟩ := hinm e₀ q₀ t₀ w₀ heval₀ hw₀
  obtain ⟨hq1, hqlt1⟩ := hinm e₁ q₁ t₁ w₀ heval₁ hw₁
  rcases hal₀ with h | ⟨hal_r, ⟨f₀, rfl⟩, x₀, hx₀⟩
  · omega
  rcases hal₁ with h | ⟨-, ⟨f₁, rfl⟩, x₁, hx₁⟩
  · omega
  obtain ⟨hst_eq, hq1_eq⟩ := Summary.run_places_of_width (by omega)
    (by omega : 1 < r.span) hbytes₀ ⟨hq0, hqlt0⟩ ⟨hq1, hqlt1⟩ hsq₀ hsq₁ (.inr hal_r)
  have hpre_exact : ∀ (e : view'.shape.Index) (q : ℤ) (F : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜),
      eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer q (.float F)) →
      (⌞(view'.tensor (s, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x) →
      SrcValue.Same (read M₀ q (.float F)) (some (.real x)) := by
    intro e q F x hev hx
    have hlow := hp_sz
    dsimp only [LoweredSpec.of] at hlow
    rw [hlayout] at hlow
    simp only [lower] at hlow
    have hv_in := hlow.2 view' hin'
    rw [hins view' hin', Tolerance.holds_none] at hv_in
    have hve := hv_in e
    have habs : Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i_in))[e] = false :=
      absent_eq_false_of_srcValue_some hx
    dsimp only [getElem] at hev habs hx ⊢
    simp only [hf'', getElem, deref, habs, Bool.false_eq_true, ↓reduceIte, hev, hx, Tolerance.ElemHolds] at hve
    exact hve
  have hl₀ := Summary.load_of_same_float hw₀ (hpre_exact e₀ q₀ f₀ x₀ heval₀ hx₀)
  have hl₁ := Summary.load_of_same_float hw₁ (hpre_exact e₁ q₁ f₁ x₁ heval₁ hx₁)
  have hd : w₀.double? = some r.width :=
    Summary.double_of_bytes (by rw [hsp2] at hbytes₀; omega)
  have hal_nat : q₀.toNat % r.width.bytes = 0 :=
    Summary.toNat_emod_eq_zero hq0 (by simpa using hal_r)
  have hload : M₀.load q₀.toNat r.width = some (.pair (.num f₀ x₀) (.num f₁ x₁)) := by
    have h1' : MemRead.load M₀ (q₀.toNat + w₀.bytes) w₀ = some (.num f₁ x₁) := by
      rw [show q₀.toNat + w₀.bytes = q₁.toNat by omega]; exact hl₁.2
    exact MemRead.load_double_of_halves hcells hd hal_nat hl₀.2 h1'
  have haddr_val : r.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int q₀.toNat) := by
    rw [Int.toNat_of_nonneg hq0, ← hst_eq]
    exact evalInt_eq_some_iff.mp hstart'
  exact ⟨view', hv', f', hf'', idx', hidx', q₀.toNat, e₀, e₁, q₀, q₁, f₀, f₁, x₀, x₁,
    he₀, he₁, haddr_val, hload, heval₀, heval₁, hx₀, hx₁⟩

/-- Pure check that two lists of symbolic index terms evaluate identically across all threads `< ntid`. -/
def symIndicesEquivCheck (ntid : Nat) (xs ys : List SymTerm) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (x, y) => symTermEquivCheck ntid x y

/-- Soundness of `symIndicesEquivCheck`: equal `SymElem.indicesAt` whenever index lists match. -/
theorem elemIndices_eq_of_equivCheck {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {ntid : Nat} {M₀ : Mem 𝕜} (c : Fin L.nctaid.size) (i : Fin ntid)
    {e₁ e₂ : ViewElem} (h : symIndicesEquivCheck ntid e₁.indices e₂.indices = true) :
    e₁.indicesAt (gridEnvV L ntid c i) M₀ = e₂.indicesAt (gridEnvV L ntid c i) M₀ := by
  simp only [ViewElem.indicesAt]
  simp only [symIndicesEquivCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hgo : ∀ (xs ys : List SymTerm), xs.length = ys.length →
      (∀ p ∈ xs.zip ys, symTermEquivCheck ntid p.1 p.2 = true) →
      xs.mapM (·.evalIntS (gridEnvV L ntid c i) M₀) = ys.mapM (·.evalIntS (gridEnvV L ntid c i) M₀) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hly _
      cases ys with | nil => rfl | cons _ _ => simp at hly
    | cons x tx ih =>
      intro ys hly ha
      cases ys with
      | nil => simp at hly
      | cons y ty =>
        have hxy : symTermEquivCheck ntid x y = true := ha (x, y) (by simp)
        have hev : x.evalIntS (gridEnvV L ntid c i) M₀ = y.evalIntS (gridEnvV L ntid c i) M₀ := by
          unfold SymTerm.evalIntS Summary.evalInt
          rw [symTermEquivCheck_sound c i hxy]
        have iht := ih ty (by simp at hly; exact hly) (fun p hp => ha p (by simp [hp]))
        simp [hev, iht]
  exact hgo e₁.indices e₂.indices hlen hall

/-- General pointer-target extractor: when a source variable `name` is bound to a `.param` pointer
to `target'`, any `eval ... (.add (.var name) offset) = some (.pointer p target)` forces
`target = target'`. -/
theorem target_of_eval_var_add_pointer {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {name ptxName : String} {delta : ℕ} {target target' : SrcType}
    {off : Spec.Layout.Expr} {p : ℤ}
    (hbind : binding name = some (.param ptxName delta (.pointer target')))
    (heval : eval binding params L M₀ (.add (.var name) off) = some (.pointer p target)) :
    target = target' := by
  simp only [eval, srcVar, hbind, Option.bind_eq_bind, Option.bind_eq_some_iff] at heval
  obtain ⟨v₁, hv₁, v₂, _, hadd⟩ := heval
  obtain ⟨prm, _, hread⟩ := hv₁
  unfold Spec.Lowering.read at hread
  have hnn : ¬((prm.offset : ℤ) + (delta : ℤ) < 0) := by omega
  simp only [hnn, ↓reduceIte, SrcType.ptxWidth, Option.bind_some, Option.bind_eq_some_iff] at hread
  obtain ⟨wval, _, hdec⟩ := hread
  cases wval with
  | int bits =>
    simp only [SrcType.decode, Option.some.injEq] at hdec; subst hdec
    cases v₂ with
    | int k =>
      simp only [SrcValue.add, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hadd
      obtain ⟨_, _, hp⟩ := hadd
      cases hp; rfl
    | real _ | pointer _ _ | str _ => simp [SrcValue.add] at hadd
  | num _ _ | pair _ _ => simp [SrcType.decode] at hdec

/-- General scalar float-parameter extractor: when a source variable `name` is bound to a `.param`
of type `.float fmt` at byte offset `off`, `SrcValue.Same (eval ... (.var name)) (some (.real x))`
gives `L.param.load off w = some (.num fmt x)` directly. -/
theorem param_load_float_of_srcValue_same {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {name ptxName : String} {delta : ℕ} {prm : Param} {off : Nat}
    {fmt : Spec.Numerics.FloatFormat} {w : Width} {x : ExtReal 𝕜}
    (hbind : binding name = some (.param ptxName delta (.float fmt)))
    (hfind : params.find? (·.name == ptxName) = some prm)
    (hoff : prm.offset + delta = off)
    (hw : fmt.regWidth? = some w)
    (hsame : SrcValue.Same (eval binding params L M₀ (.var name)) (some (.real x))) :
    L.param.load off w = some (.num fmt x) := by
  simp only [eval, srcVar, hbind, hfind, Option.bind_eq_bind, Option.bind_some] at hsame
  unfold Spec.Lowering.read at hsame
  have hoff_z : (prm.offset : ℤ) + (delta : ℤ) = (off : ℤ) := by omega
  rw [hoff_z] at hsame
  have hnn : ¬((off : ℤ) < 0) := by omega
  simp only [hnn, ↓reduceIte, Int.toNat_natCast, SrcType.ptxWidth, hw, Option.bind_some] at hsame
  cases hld : MemRead.load L.param off w with
  | none =>
    rw [hld] at hsame; simp [SrcValue.Same] at hsame
  | some v =>
    rw [hld] at hsame
    cases v with
    | num f' y =>
      simp only [Option.bind_some, SrcType.decode] at hsame
      split_ifs at hsame with hf
      · subst hf; simp only [SrcValue.Same, Option.some.injEq, SrcValue.real.injEq] at hsame
        subst hsame; exact hld
      · simp [SrcValue.Same] at hsame
    | int _ | pair _ _ =>
      simp [SrcType.decode, SrcValue.Same] at hsame

/-- Helper: `⌞(x : ℝ)⌟` lowers to `some (.real (x : ExtReal ℝ))`. -/
theorem srcValue_real_eq (x : ℝ) :
    (⌞x⌟ : Option (SrcValue ℝ)) = some (.real (x : ExtReal ℝ)) := by
  unfold Spec.Lowering.srcValue
  simp [Spec.HasSpecEntryType.specEntryType, Spec.SpecEntryType.type, Spec.SpecEntryType.lower]
  rfl

/-! ## 3. General `SymTerm.evalVal` Lemmas for Scalar & Packed Float Idioms -/

theorem evalVal_lo_b32_pair {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {t : SymTerm} {lo hi : Val ℝ} (ht : t.evalVal env M₀ = some (.pair lo hi)) :
    (SymTerm.app1 (.lo .b32) t).evalVal env M₀ = some lo := by
  simp [SymTerm.evalVal, ht, Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread,
    Scratch.regs, Scratch.r, Thread.eval, RegFile.get, Val.half, Thread.setOpt, Thread.set,
    Thread.next, RegFile.set, PtxSem.Semantics.upd, PackTy.part, withSome]

theorem evalVal_hi_b32_pair {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {t : SymTerm} {lo hi : Val ℝ} (ht : t.evalVal env M₀ = some (.pair lo hi)) :
    (SymTerm.app1 (.hi .b32) t).evalVal env M₀ = some hi := by
  simp [SymTerm.evalVal, ht, Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread,
    Scratch.regs, Scratch.r, Thread.eval, RegFile.get, Val.half, Thread.setOpt, Thread.set,
    Thread.next, RegFile.set, PtxSem.Semantics.upd, PackTy.part, withSome]

theorem evalVal_cvtData_bf16_to_f32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {t : SymTerm} {x : ExtReal ℝ}
    (ht : t.evalVal env M₀ = some (.num .bf16 x)) :
    (SymTerm.app1 (.cvtData none m (.flt .f32) (.flt .bf16) .w32 .w16) t).evalVal env M₀ =
      some (.num .fp32 x) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ht, Option.bind_some]
  rw [Fn1.evalVal_cvtData_flt_nosat M₀ m hm .f32 .bf16 rfl rfl rfl rfl (.num .bf16 x)]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt]

theorem evalVal_fbin_f32_mul {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a b : SymTerm} {r₁ r₂ : ℝ}
    (ha : a.evalVal env M₀ = some (.num .fp32 (r₁ : ExtReal ℝ)))
    (hb : b.evalVal env M₀ = some (.num .fp32 (r₂ : ExtReal ℝ))) :
    (SymTerm.app2 (.fbin .mul m .f32) a b).evalVal env M₀ =
      some (.num .fp32 ((r₁ * r₂ : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]
  rw [Fn2.evalVal_fbin_nosat env M₀ .mul m hm .f32 rfl]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt, FP.bin, FP.mul]

theorem evalVal_fbin_f32_mul_log2e {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a : SymTerm} {r : ℝ}
    (ha : a.evalVal env M₀ = some (.num .fp32 (r : ExtReal ℝ))) :
    (SymTerm.app2 (.fbin .mul m .f32) a (.const 1069066811)).evalVal env M₀ =
      some (.num .fp32 ((r * (12102203 / (2 ^ 23 : ℝ)) : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  rw [Fn2.evalVal_fbin_nosat env M₀ .mul m hm .f32 rfl]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt, fp_ofBits_log2e_real, FP.bin, FP.mul]

theorem evalVal_fbin_f32_add_one {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a : SymTerm} {r : ℝ}
    (ha : a.evalVal env M₀ = some (.num .fp32 (r : ExtReal ℝ))) :
    (SymTerm.app2 (.fbin .add m .f32) a (.const 1065353216)).evalVal env M₀ =
      some (.num .fp32 ((r + 1 : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  rw [Fn2.evalVal_fbin_nosat env M₀ .add m hm .f32 rfl]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt, fp_ofBits_one_real, FP.bin, FP.add]

theorem evalVal_fbin_f32_one_div {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {b : SymTerm} {r : ℝ} (hne : r ≠ 0)
    (hb : b.evalVal env M₀ = some (.num .fp32 (r : ExtReal ℝ))) :
    (SymTerm.app2 (.fbin .div m .f32) (.const 1065353216) b).evalVal env M₀ =
      some (.num .fp32 ((1 / r : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, hb, Option.bind_some]
  rw [Fn2.evalVal_fbin_nosat env M₀ .div m hm .f32 rfl]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt, fp_ofBits_one_real, FP.bin, FP.div, hne]

theorem evalVal_fun1_f32_neg {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} {a : SymTerm} {r : ℝ}
    (ha : a.evalVal env M₀ = some (.num .fp32 (r : ExtReal ℝ))) :
    (SymTerm.app1 (.fun1 .neg m .f32) a).evalVal env M₀ =
      some (.num .fp32 ((-r : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  rw [Fn1.evalVal_fun1 M₀ .neg m .f32 rfl]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt, FP.un, FP.neg]

theorem evalVal_fun1_f32_exp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} {a : SymTerm} {r : ℝ}
    (ha : a.evalVal env M₀ = some (.num .fp32 (r : ExtReal ℝ))) :
    (SymTerm.app1 (.fun1 .exp m .f32) a).evalVal env M₀ =
      some (.num .fp32 ((Real.exp r : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  rw [Fn1.evalVal_fun1 M₀ .exp m .f32 rfl]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt, FP.un]
  rfl

theorem evalVal_fun1_f32_ex2 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} {a : SymTerm} {r : ℝ}
    (ha : a.evalVal env M₀ = some (.num .fp32 (r : ExtReal ℝ))) :
    (SymTerm.app1 (.fun1 .ex2 m .f32) a).evalVal env M₀ =
      some (.num .fp32 ((Real.exp (r * Real.log 2) : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  rw [Fn1.evalVal_fun1 M₀ .ex2 m .f32 rfl]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt, FP.un]
  rfl

theorem evalVal_ffma_f32_zero {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a b : SymTerm} {r₁ r₂ : ℝ}
    (ha : a.evalVal env M₀ = some (.num .fp32 (r₁ : ExtReal ℝ)))
    (hb : b.evalVal env M₀ = some (.num .fp32 (r₂ : ExtReal ℝ))) :
    (SymTerm.app3 (.ffma m .f32) a b (.const 0)).evalVal env M₀ =
      some (.num .fp32 ((r₁ * r₂ : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]
  rw [Fn3.evalVal_ffma m hm .f32 rfl]
  simp [FP.scalar, FP.ofVal, FTy.packed, FTy.fmt, fp_ofBits_zero_real, FP.fma, FP.mul, FP.add]

theorem evalVal_cvtPack_bf16x2 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {hi lo : SymTerm} {r₁ r₀ : ℝ}
    (hhi : hi.evalVal env M₀ = some (.num .fp32 (r₁ : ExtReal ℝ)))
    (hlo : lo.evalVal env M₀ = some (.num .fp32 (r₀ : ExtReal ℝ))) :
    (SymTerm.app2 (.cvtPack .bf16x2) hi lo).evalVal env M₀ =
      some (.pair (.num .bf16 (r₀ : ExtReal ℝ)) (.num .bf16 (r₁ : ExtReal ℝ))) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, hhi, hlo, Option.bind_some]
  rw [Fn2.evalVal_cvtPack env M₀ .bf16x2 rfl]
  simp [FP.ofVal_num_self, FTy.fmt]

theorem evalVal_fbin_bf16x2_mul {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a b : SymTerm} {a₀ a₁ b₀ b₁ : ℝ}
    (ha : a.evalVal env M₀ = some (.pair (.num .bf16 (a₀ : ExtReal ℝ)) (.num .bf16 (a₁ : ExtReal ℝ))))
    (hb : b.evalVal env M₀ = some (.pair (.num .bf16 (b₀ : ExtReal ℝ)) (.num .bf16 (b₁ : ExtReal ℝ)))) :
    (SymTerm.app2 (.fbin .mul m .bf16x2) a b).evalVal env M₀ =
      some (.pair (.num .bf16 ((a₀ * b₀ : ℝ) : ExtReal ℝ))
                  (.num .bf16 ((a₁ * b₁ : ℝ) : ExtReal ℝ))) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]
  rw [Fn2.evalVal_fbin_packed env M₀ .mul m hm .bf16x2 rfl]
  simp [FP.ofVal_num_self, FTy.fmt, FP.bin, FP.mul]

/-! ## 4. General Reflective `ex2`-vs-`exp` SiLU-Mul (`bf16x2`) Value Bridge -/

/-- Check that `t_conc` and `t_ev` are respectively the compiled `ex2(x * fp32Log2e)` and exact
`exp(x)` forms of `silu(g * a_lane)` for a packed `bf16` lane (`laneFn` = `.lo .b32` or `.hi .b32`). -/
def siluLaneEx2MatchesCheck (ntid : Nat) (laneFn : Fn1) (a_addr_ev g_term : SymTerm)
    (t_conc t_ev : SymTerm) : Bool :=
  match t_conc, t_ev with
  | .app2 (.fbin .mul m1c .f32)
      (.app2 (.fbin .mul m2c .f32) g1c
        (.app1 (.cvtData none m3c (.flt .f32) (.flt .bf16) .w32 .w16)
          (.app1 l1c (.app1 (.initCell .w32) a1c))))
      (.app2 (.fbin .div m4c .f32) (.const 1065353216)
        (.app2 (.fbin .add m5c .f32)
          (.app1 (.fun1 .ex2 m6c .f32)
            (.app2 (.fbin .mul m9c .f32)
              (.app3 (.ffma m7c .f32)
                (.app1 (.fun1 .neg m10c .f32) g2c)
                (.app1 (.cvtData none m8c (.flt .f32) (.flt .bf16) .w32 .w16)
                  (.app1 l2c (.app1 (.initCell .w32) a2c)))
                (.const 0))
              (.const 1069066811)))
          (.const 1065353216))),
    .app2 (.fbin .mul m1e .f32)
      (.app2 (.fbin .mul m2e .f32) g1e
        (.app1 (.cvtData none m3e (.flt .f32) (.flt .bf16) .w32 .w16)
          (.app1 l1e (.app1 (.initCell .w32) a1e))))
      (.app2 (.fbin .div m4e .f32) (.const 1065353216)
        (.app2 (.fbin .add m5e .f32)
          (.app1 (.fun1 .exp m6e .f32)
            (.app3 (.ffma m7e .f32)
              (.app1 (.fun1 .neg m10e .f32) g2e)
              (.app1 (.cvtData none m8e (.flt .f32) (.flt .bf16) .w32 .w16)
                (.app1 l2e (.app1 (.initCell .w32) a2e)))
              (.const 0)))
          (.const 1065353216))) =>
    let _ := (m6c, m10c, m6e, m10e)
    !m1c.sat && !m2c.sat && !m3c.sat && !m4c.sat && !m5c.sat && !m7c.sat && !m8c.sat && !m9c.sat &&
    !m1e.sat && !m2e.sat && !m3e.sat && !m4e.sat && !m5e.sat && !m7e.sat && !m8e.sat &&
    l1c == laneFn && l2c == laneFn && l1e == laneFn && l2e == laneFn &&
    symTermEquivCheck ntid g1c g_term && symTermEquivCheck ntid g2c g_term &&
    symTermEquivCheck ntid g1e g_term && symTermEquivCheck ntid g2e g_term &&
    symTermEquivCheck ntid a1c a_addr_ev && symTermEquivCheck ntid a2c a_addr_ev &&
    symTermEquivCheck ntid a1e a_addr_ev && symTermEquivCheck ntid a2e a_addr_ev
  | _, _ => false

/-- Check that `t_conc` and `t_ev` are the compiled `ex2` and exact `exp` `bf16x2` SiLU-mul terms
`b * cvtPack(silu(g * hi(a)), silu(g * lo(a)))`. -/
def siluMulBf16x2Ex2MatchesCheck (ntid : Nat) (b_addr_ev a_addr_ev g_term : SymTerm)
    (t_conc t_ev : SymTerm) : Bool :=
  match t_conc, t_ev with
  | .app2 (.fbin .mul m_c .bf16x2) (.app1 (.initCell .w32) b_c) (.app2 (.cvtPack .bf16x2) hi_c lo_c),
    .app2 (.fbin .mul m_e .bf16x2) (.app1 (.initCell .w32) b_e) (.app2 (.cvtPack .bf16x2) hi_e lo_e) =>
    !m_c.sat && !m_e.sat &&
    symTermEquivCheck ntid b_c b_addr_ev &&
    symTermEquivCheck ntid b_e b_addr_ev &&
    siluLaneEx2MatchesCheck ntid (.hi .b32) a_addr_ev g_term hi_c hi_e &&
    siluLaneEx2MatchesCheck ntid (.lo .b32) a_addr_ev g_term lo_c lo_e
  | _, _ => false

private theorem evalVal_siluLane_pair
    {L : Launch ℝ} {ntid : Nat} {M₀ : Mem ℝ} (c : Fin L.nctaid.size) (i : Fin ntid)
    {laneFn : Fn1} {a_addr_ev g_term t_conc t_ev : SymTerm}
    {a_r : Nat} {a₀ a₁ g : ℝ}
    (hchk : siluLaneEx2MatchesCheck ntid laneFn a_addr_ev g_term t_conc t_ev = true)
    (ha_addr : a_addr_ev.evalVal (gridEnvV L ntid c i) M₀ = some (.int a_r))
    (ha_load : M₀.load a_r .w32 = some (.pair (.num .bf16 (a₀ : ExtReal ℝ)) (.num .bf16 (a₁ : ExtReal ℝ))))
    (hg_val : g_term.evalVal (gridEnvV L ntid c i) M₀ = some (.num .fp32 (g : ExtReal ℝ)))
    (hlane : laneFn = .lo .b32 ∨ laneFn = .hi .b32) :
    let a_l := if laneFn = .lo .b32 then a₀ else a₁
    let z := g * a_l
    t_conc.evalVal (gridEnvV L ntid c i) M₀ =
      some (.num .fp32 ((z * (1 / (Real.exp (-((12102203 / (2 ^ 23 : ℝ)) * Real.log 2 * z)) + 1)) : ℝ) : ExtReal ℝ)) ∧
    t_ev.evalVal (gridEnvV L ntid c i) M₀ =
      some (.num .fp32 ((z * (1 / (Real.exp (-z) + 1)) : ℝ) : ExtReal ℝ)) := by
  unfold siluLaneEx2MatchesCheck at hchk
  split at hchk
  · rename_i m1c m2c g1c m3c l1c a1c m4c m5c m6c m9c m7c m10c g2c m8c l2c a2c
      m1e m2e g1e m3e l1e a1e m4e m5e m6e m7e m10e g2e m8e l2e a2e
    dsimp only at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm1c, hm2c⟩, hm3c⟩, hm4c⟩, hm5c⟩, hm7c⟩, hm8c⟩, hm9c⟩,
      hm1e⟩, hm2e⟩, hm3e⟩, hm4e⟩, hm5e⟩, hm7e⟩, hm8e⟩, hl1c⟩, hl2c⟩, hl1e⟩, hl2e⟩,
      hg1c⟩, hg2c⟩, hg1e⟩, hg2e⟩, ha1c⟩, ha2c⟩, ha1e⟩, ha2e⟩ := hchk
    rw [hl1c, hl2c, hl1e, hl2e]
    have hev_a : ∀ a_t, symTermEquivCheck ntid a_t a_addr_ev = true →
        (SymTerm.app1 (.initCell .w32) a_t).evalVal (gridEnvV L ntid c i) M₀ =
          some (.pair (.num .bf16 (a₀ : ExtReal ℝ)) (.num .bf16 (a₁ : ExtReal ℝ))) := by
      intro a_t hta
      simp only [SymTerm.evalVal, Option.bind_eq_bind, symTermEquivCheck_sound c i hta, ha_addr,
        Option.bind_some, Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, ha_load]
    have hev_lane : ∀ a_t, symTermEquivCheck ntid a_t a_addr_ev = true →
        (SymTerm.app1 laneFn (.app1 (.initCell .w32) a_t)).evalVal (gridEnvV L ntid c i) M₀ =
          some (.num .bf16 ((if laneFn = .lo .b32 then a₀ else a₁ : ℝ) : ExtReal ℝ)) := by
      intro a_t hta
      rcases hlane with rfl | rfl
      · simp only [↓reduceIte]; exact evalVal_lo_b32_pair (hev_a a_t hta)
      · simp only [reduceCtorEq, ↓reduceIte]; exact evalVal_hi_b32_pair (hev_a a_t hta)
    set a_l := if laneFn = .lo .b32 then a₀ else a₁
    have hg1c' := (symTermEquivCheck_sound c i hg1c).trans hg_val
    have hg2c' := (symTermEquivCheck_sound c i hg2c).trans hg_val
    have hg1e' := (symTermEquivCheck_sound c i hg1e).trans hg_val
    have hg2e' := (symTermEquivCheck_sound c i hg2e).trans hg_val
    have hneg_c := evalVal_fun1_f32_neg (m := m10c) hg2c'
    have hneg_e := evalVal_fun1_f32_neg (m := m10e) hg2e'
    have hcvt1c := evalVal_cvtData_bf16_to_f32 hm3c (hev_lane _ ha1c)
    have hcvt2c := evalVal_cvtData_bf16_to_f32 hm8c (hev_lane _ ha2c)
    have hcvt1e := evalVal_cvtData_bf16_to_f32 hm3e (hev_lane _ ha1e)
    have hcvt2e := evalVal_cvtData_bf16_to_f32 hm8e (hev_lane _ ha2e)
    have hmul_c := evalVal_fbin_f32_mul hm2c hg1c' hcvt1c
    have hmul_e := evalVal_fbin_f32_mul hm2e hg1e' hcvt1e
    have hfma_c := evalVal_ffma_f32_zero hm7c hneg_c hcvt2c
    have hfma_e := evalVal_ffma_f32_zero hm7e hneg_e hcvt2e
    have hlog_c := evalVal_fbin_f32_mul_log2e hm9c hfma_c
    have hex2_c := evalVal_fun1_f32_ex2 (m := m6c) hlog_c
    have hexp_e := evalVal_fun1_f32_exp (m := m6e) hfma_e
    have hadd_c := evalVal_fbin_f32_add_one hm5c hex2_c
    have hadd_e := evalVal_fbin_f32_add_one hm5e hexp_e
    have hden_c_ne : Real.exp (-g * a_l * (12102203 / (2 ^ 23 : ℝ)) * Real.log 2) + 1 ≠ 0 := by
      have := Real.exp_pos (-g * a_l * (12102203 / (2 ^ 23 : ℝ)) * Real.log 2); linarith
    have hden_e_ne : Real.exp (-g * a_l) + 1 ≠ 0 := by
      have := Real.exp_pos (-g * a_l); linarith
    have hdiv_c := evalVal_fbin_f32_one_div hm4c hden_c_ne hadd_c
    have hdiv_e := evalVal_fbin_f32_one_div hm4e hden_e_ne hadd_e
    have hout_c := evalVal_fbin_f32_mul hm1c hmul_c hdiv_c
    have hout_e := evalVal_fbin_f32_mul hm1e hmul_e hdiv_e
    refine ⟨?_, ?_⟩
    · have hrw : -g * a_l * (12102203 / (2 ^ 23 : ℝ)) * Real.log 2 =
          -((12102203 / (2 ^ 23 : ℝ)) * Real.log 2 * (g * a_l)) := by ring
      rw [hrw] at hout_c
      exact hout_c
    · have hrw : -g * a_l = -(g * a_l) := by ring
      rw [hrw] at hout_e
      exact hout_e
  · simp at hchk

/-- **General `bf16x2` SiLU-Mul `ex2`-vs-`exp` Value Bridge**:
given a reflective `siluMulBf16x2Ex2MatchesCheck = true` certificate (`by decide`), packed `bf16x2`
inputs `(a₀, a₁)` and `(b₀, b₁)` with `|b_k| ≤ B`, `|g * a_k| ≤ Z`, and `(15 / 10^9) * Z ≤ 1`,
proves that `t_conc` and `t_ev` both evaluate to packed `bf16x2` pairs whose elements at lane
`pos ∈ {0, 1}` differ by at most `B * Z^2 * (15 / (2 * 10^9))`. -/
theorem evalVal_siluMul_bf16x2_ex2_close
    {L : Launch ℝ} {ntid : Nat} {M₀ : Mem ℝ} (c : Fin L.nctaid.size) (i : Fin ntid)
    {b_addr_ev a_addr_ev g_term t_conc t_ev : SymTerm}
    {b_r a_r : Nat} {b₀ b₁ a₀ a₁ g B Z : ℝ}
    (hchk : siluMulBf16x2Ex2MatchesCheck ntid b_addr_ev a_addr_ev g_term t_conc t_ev = true)
    (hb_addr : b_addr_ev.evalVal (gridEnvV L ntid c i) M₀ = some (.int b_r))
    (hb_load : M₀.load b_r .w32 = some (.pair (.num .bf16 (b₀ : ExtReal ℝ)) (.num .bf16 (b₁ : ExtReal ℝ))))
    (ha_addr : a_addr_ev.evalVal (gridEnvV L ntid c i) M₀ = some (.int a_r))
    (ha_load : M₀.load a_r .w32 = some (.pair (.num .bf16 (a₀ : ExtReal ℝ)) (.num .bf16 (a₁ : ExtReal ℝ))))
    (hg_val : g_term.evalVal (gridEnvV L ntid c i) M₀ = some (.num .fp32 (g : ExtReal ℝ)))
    (hb₀ : |b₀| ≤ B) (hb₁ : |b₁| ≤ B)
    (hz₀ : |g * a₀| ≤ Z) (hz₁ : |g * a₁| ≤ Z)
    (hsmall : (15 / (10 ^ 9 : ℝ)) * Z ≤ 1)
    {pos : Nat} {u_E elem_E : Val ℝ}
    (hu_E : t_ev.evalVal (gridEnvV L ntid c i) M₀ = some u_E)
    (helem_E : u_E.elemOf 2 pos = some elem_E) :
    ∃ (u_conc elem_conc : Val ℝ) (y_c y_e : ℝ),
      t_conc.evalVal (gridEnvV L ntid c i) M₀ = some u_conc ∧
      u_conc.elemOf 2 pos = some elem_conc ∧
      elem_conc = .num .bf16 (y_c : ExtReal ℝ) ∧
      elem_E = .num .bf16 (y_e : ExtReal ℝ) ∧
      |y_c - y_e| ≤ B * Z ^ 2 * (15 / (2 * 10 ^ 9 : ℝ)) := by
  unfold siluMulBf16x2Ex2MatchesCheck at hchk
  split at hchk
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨hmc, hme⟩, hbc⟩, hbe⟩, hhi⟩, hlo⟩ := hchk
    have hev_b : ∀ b_t, symTermEquivCheck ntid b_t b_addr_ev = true →
        (SymTerm.app1 (.initCell .w32) b_t).evalVal (gridEnvV L ntid c i) M₀ =
          some (.pair (.num .bf16 (b₀ : ExtReal ℝ)) (.num .bf16 (b₁ : ExtReal ℝ))) := by
      intro b_t htb
      simp only [SymTerm.evalVal, Option.bind_eq_bind, symTermEquivCheck_sound c i htb, hb_addr,
        Option.bind_some, Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hb_load]
    obtain ⟨hhi_c, hhi_e⟩ := evalVal_siluLane_pair c i hhi ha_addr ha_load hg_val (Or.inr rfl)
    obtain ⟨hlo_c, hlo_e⟩ := evalVal_siluLane_pair c i hlo ha_addr ha_load hg_val (Or.inl rfl)
    simp only [reduceCtorEq, ↓reduceIte] at hhi_c hhi_e
    simp only [↓reduceIte] at hlo_c hlo_e
    have hpack_c := evalVal_cvtPack_bf16x2 hhi_c hlo_c
    have hpack_e := evalVal_cvtPack_bf16x2 hhi_e hlo_e
    have hconc := evalVal_fbin_bf16x2_mul hmc (hev_b _ hbc) hpack_c
    have hev := evalVal_fbin_bf16x2_mul hme (hev_b _ hbe) hpack_e
    rw [hev, Option.some.injEq] at hu_E; subst hu_E
    have hpos_lt : pos = 0 ∨ pos = 1 := by
      unfold Val.elemOf valElementOf at helem_E
      cases pos with
      | zero => exact Or.inl rfl
      | succ k =>
        cases k with
        | zero => exact Or.inr rfl
        | succ _ => simp [Val.partAt] at helem_E
    rcases hpos_lt with rfl | rfl
    · simp only [Val.elemOf, valElementOf, Val.partAt, Nat.pow_zero, Nat.zero_lt_one, ↓reduceIte,
        Option.some.injEq] at helem_E
      subst helem_E
      refine ⟨_, _, _, _, hconc, rfl, rfl, rfl, ?_⟩
      have hbd := silu_mul_fp32Log2e_close hb₀ hz₀ hsmall
      have hrew : b₀ * (g * a₀ * (1 / (Real.exp (-((12102203 / (2 ^ 23 : ℝ)) * Real.log 2 * (g * a₀))) + 1))) -
          b₀ * (g * a₀ * (1 / (Real.exp (-(g * a₀)) + 1))) =
          b₀ * (g * a₀ / (1 + Real.exp (-((12102203 / (2 ^ 23 : ℝ)) * Real.log 2 * (g * a₀))))) -
          b₀ * (g * a₀ / (1 + Real.exp (-(g * a₀)))) := by ring
      rwa [hrew]
    · simp only [Val.elemOf, valElementOf, Val.partAt, Nat.pow_zero, Nat.lt_irrefl, ↓reduceIte,
        Nat.sub_self, Option.some.injEq] at helem_E
      subst helem_E
      refine ⟨_, _, _, _, hconc, rfl, rfl, rfl, ?_⟩
      have hbd := silu_mul_fp32Log2e_close hb₁ hz₁ hsmall
      have hrew : b₁ * (g * a₁ * (1 / (Real.exp (-((12102203 / (2 ^ 23 : ℝ)) * Real.log 2 * (g * a₁))) + 1))) -
          b₁ * (g * a₁ * (1 / (Real.exp (-(g * a₁)) + 1))) =
          b₁ * (g * a₁ / (1 + Real.exp (-((12102203 / (2 ^ 23 : ℝ)) * Real.log 2 * (g * a₁))))) -
          b₁ * (g * a₁ / (1 + Real.exp (-(g * a₁)))) := by ring
      rwa [hrew]
  · simp at hchk

/-! ## 5. Elementary `tanh`, `__nv_tanhf`, and `gelu_tanh` Approximation Bounds -/

theorem fp_ofBits_half_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1056964608 = some (((1 / 2 : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_neg2_real :
    FP.ofBits (𝕜 := ℝ) .fp32 3221225472 = some (((-2 : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_geluC1_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1027024659 = some (((12003091 / (2 ^ 28 : ℝ) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_geluC2_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1061962282 = some (((13386282 / (2 ^ 24 : ℝ) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_tanhThrPoly_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1058642330 = some (((10066330 / (2 ^ 24 : ℝ) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_tanhC9_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1015083138 = some (((8450178 / (2 ^ 29 : ℝ) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_tanhC7_real :
    FP.ofBits (𝕜 := ℝ) .fp32 3176545454 = some (((-(14040238 / (2 ^ 28 : ℝ)) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_tanhC5_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1040734529 = some (((8935745 / (2 ^ 26 : ℝ) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_tanhC3_real :
    FP.ofBits (𝕜 := ℝ) .fp32 3198855661 = some (((-(11184621 / (2 ^ 25 : ℝ)) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_twoLog2e_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1077455419 = some (((12102203 / (2 ^ 22 : ℝ) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem fp_ofBits_tanhThrSat_real :
    FP.ofBits (𝕜 := ℝ) .fp32 1091579060 = some (((9448628 / (2 ^ 20 : ℝ) : ℝ) : ExtReal ℝ)) := by
  unfold FP.ofBits FloatBits.decode FloatBits.width FP.negInf FP.posInf
  norm_num [Spec.Numerics.FloatFormat.fp32]

theorem tanh_eq_one_sub_two_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hx : 0 < Real.exp x := Real.exp_pos x
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hd1 : Real.exp x + Real.exp (-x) ≠ 0 := by
    have := Real.exp_pos (-x); linarith
  have hd2 : Real.exp (2 * x) + 1 ≠ 0 := by
    have := Real.exp_pos (2 * x); linarith
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [eq_sub_iff_add_eq]
  field_simp [hd1, hd2]
  rw [show x * 2 = 2 * x by ring, h2x]
  nlinarith [hneg]

theorem tanh_eq_two_sigmoid_sub_one (x : ℝ) :
    Real.tanh x = 2 * (1 / (1 + Real.exp (-(2 * x)))) - 1 := by
  rw [tanh_eq_one_sub_two_div]
  have he : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  have hne : Real.exp (2 * x) * Real.exp (-(2 * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hd1 : Real.exp (2 * x) + 1 ≠ 0 := by linarith
  have hd2 : 1 + Real.exp (-(2 * x)) ≠ 0 := by have := Real.exp_pos (-(2 * x)); linarith
  field_simp [hd1, hd2]
  nlinarith [hne]

theorem abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [tanh_eq_one_sub_two_div, abs_lt]
  have he : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
  have hpos : 0 < 2 / (Real.exp (2 * x) + 1) := div_pos (by norm_num) (by linarith)
  have hlt2 : 2 / (Real.exp (2 * x) + 1) < 2 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  constructor <;> linarith

theorem tanh_neg_real (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]

/-- Global elementary Lipschitz bound for `Real.tanh`: `|tanh u - tanh v| ≤ 2 * |u - v|`. -/
theorem tanh_diff_le_two_mul (u v : ℝ) : |Real.tanh u - Real.tanh v| ≤ 2 * |u - v| := by
  have hhalf : ∀ a b : ℝ, |a - b| ≤ 1 / 2 → |Real.tanh a - Real.tanh b| ≤ 2 * |a - b| := by
    intro a b hab
    rw [tanh_eq_two_sigmoid_sub_one a, tanh_eq_two_sigmoid_sub_one b]
    have hfac : (2 * (1 / (1 + Real.exp (-(2 * a)))) - 1) - (2 * (1 / (1 + Real.exp (-(2 * b)))) - 1) =
        2 * (1 / (1 + Real.exp (-(2 * a))) - 1 / (1 + Real.exp (-(2 * b)))) := by ring
    rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |2 * a - 2 * b| ≤ 1 := by
      have : 2 * a - 2 * b = 2 * (a - b) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hs := sigmoid_diff_le_half (2 * a) (2 * b) h2
    have h2' : |2 * a - 2 * b| = 2 * |a - b| := by
      have : 2 * a - 2 * b = 2 * (a - b) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2'] at hs
    linarith
  by_cases h1 : |u - v| ≤ 1 / 2
  · exact hhalf u v h1
  · by_cases h2 : |u - v| ≤ 1
    · set m : ℝ := (u + v) / 2
      have hm1 : |u - m| ≤ 1 / 2 := by
        have : u - m = (u - v) / 2 := by dsimp [m]; ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hm2 : |m - v| ≤ 1 / 2 := by
        have : m - v = (u - v) / 2 := by dsimp [m]; ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have htri : |Real.tanh u - Real.tanh v| ≤
          |Real.tanh u - Real.tanh m| + |Real.tanh m - Real.tanh v| := by
        have : Real.tanh u - Real.tanh v = (Real.tanh u - Real.tanh m) + (Real.tanh m - Real.tanh v) := by ring
        rw [this]; exact abs_add_le _ _
      have hsum : |u - m| + |m - v| = |u - v| := by
        have e1 : u - m = (u - v) / 2 := by dsimp [m]; ring
        have e2 : m - v = (u - v) / 2 := by dsimp [m]; ring
        rw [e1, e2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      linarith [hhalf u m hm1, hhalf m v hm2]
    · have hu := abs_tanh_lt_one u
      have hv := abs_tanh_lt_one v
      have htri : |Real.tanh u - Real.tanh v| ≤ |Real.tanh u| + |Real.tanh v| := abs_sub _ _
      linarith

/-- Degree-9 odd minimax polynomial used by `__nv_tanhf` for `|x| < 10066330 / 2^24`. -/
noncomputable def nvTanhfPoly (x : ℝ) : ℝ :=
  let s := x * x
  (((((8450178 / (2 ^ 29 : ℝ)) * s + -(14040238 / (2 ^ 28 : ℝ))) * s +
      (8935745 / (2 ^ 26 : ℝ))) * s + -(11184621 / (2 ^ 25 : ℝ))) * s + 0) * x + x

/-- Exact piecewise real function computed by compiled PTX `__nv_tanhf`. -/
noncomputable def nvTanhfReal (x : ℝ) : ℝ :=
  if |x| < 10066330 / (2 ^ 24 : ℝ) then nvTanhfPoly x
  else
    let y := if (9448628 / (2 ^ 20 : ℝ)) ≤ |x| then (1 : ℝ)
             else (Real.exp (|x| * (12102203 / (2 ^ 22 : ℝ)) * Real.log 2) + 1)⁻¹ * (-2) + 1
    if x < 0 then -y else y

private theorem nvTanhfPoly_close_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 601 / 1000) :
    |nvTanhfPoly x - Real.tanh x| ≤ 3 / 10000 := by
  have hx_le1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hnx_le1 : |-x| ≤ 1 := by simpa using hx_le1
  have he1 := Real.exp_bound hx_le1 (n := 6) (by norm_num)
  have he2 := Real.exp_bound hnx_le1 (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.reduceMul, abs_neg, abs_of_nonneg hx0] at he1 he2
  set ch5 : ℝ := 1 + x ^ 2 / 2 + x ^ 4 / 24
  set sh5 : ℝ := x + x ^ 3 / 6 + x ^ 5 / 120
  have hch_err : |Real.cosh x - ch5| ≤ x ^ 6 * (7 / 4320) := by
    have hdiff : Real.cosh x - ch5 =
        ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)) +
         (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120))) / 2 := by
      rw [Real.cosh_eq]; dsimp only [ch5]; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le
      (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120))
      (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120))
    have h7 : (7 : ℝ) / 4320 = ((6 + 1 : ℕ) : ℝ) / ((720 : ℝ) * 6) := by norm_num
    linarith
  have hsh_err : |Real.sinh x - sh5| ≤ x ^ 6 * (7 / 4320) := by
    have hdiff : Real.sinh x - sh5 =
        ((Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)) -
         (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120))) / 2 := by
      rw [Real.sinh_eq]; dsimp only [sh5]; ring
    rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub
      (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120))
      (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6 + (-x) ^ 4 / 24 + (-x) ^ 5 / 120))
    have h7 : (7 : ℝ) / 4320 = ((6 + 1 : ℕ) : ℝ) / ((720 : ℝ) * 6) := by norm_num
    linarith
  have hpow : ∀ k : ℕ, x ^ k ≤ (601 / 1000 : ℝ) ^ k := fun k => pow_le_pow_left₀ hx0 hx1 k
  have hx6_bd : x ^ 6 * (7 / 4320) ≤ 8 / 100000 := by
    have h6 := hpow 6
    nlinarith [show (601 / 1000 : ℝ) ^ 6 * (7 / 4320) ≤ 8 / 100000 by norm_num]
  have hp_abs : |nvTanhfPoly x| ≤ 1 := by
    have hrew : nvTanhfPoly x =
        x + (-(11184621 / (2 ^ 25 : ℝ))) * x ^ 3 + (8935745 / (2 ^ 26 : ℝ)) * x ^ 5 +
        (-(14040238 / (2 ^ 28 : ℝ))) * x ^ 7 + (8450178 / (2 ^ 29 : ℝ)) * x ^ 9 := by
      unfold nvTanhfPoly; ring
    rw [hrew]
    have htri : |x + -(11184621 / (2 ^ 25 : ℝ)) * x ^ 3 + 8935745 / (2 ^ 26 : ℝ) * x ^ 5 +
        -(14040238 / (2 ^ 28 : ℝ)) * x ^ 7 + 8450178 / (2 ^ 29 : ℝ) * x ^ 9| ≤
        |x| + |-(11184621 / (2 ^ 25 : ℝ)) * x ^ 3| + |8935745 / (2 ^ 26 : ℝ) * x ^ 5| +
        |-(14040238 / (2 ^ 28 : ℝ)) * x ^ 7| + |8450178 / (2 ^ 29 : ℝ) * x ^ 9| := by
      have t1 := abs_add_le (x + -(11184621 / (2 ^ 25 : ℝ)) * x ^ 3 + 8935745 / (2 ^ 26 : ℝ) * x ^ 5 +
        -(14040238 / (2 ^ 28 : ℝ)) * x ^ 7) (8450178 / (2 ^ 29 : ℝ) * x ^ 9)
      have t2 := abs_add_le (x + -(11184621 / (2 ^ 25 : ℝ)) * x ^ 3 + 8935745 / (2 ^ 26 : ℝ) * x ^ 5)
        (-(14040238 / (2 ^ 28 : ℝ)) * x ^ 7)
      have t3 := abs_add_le (x + -(11184621 / (2 ^ 25 : ℝ)) * x ^ 3) (8935745 / (2 ^ 26 : ℝ) * x ^ 5)
      have t4 := abs_add_le x (-(11184621 / (2 ^ 25 : ℝ)) * x ^ 3)
      linarith
    have habs_p : ∀ k : ℕ, |x ^ k| = x ^ k := fun k => abs_of_nonneg (pow_nonneg hx0 k)
    simp only [abs_mul, abs_neg, abs_of_nonneg hx0, habs_p,
      abs_of_pos (by norm_num : (0 : ℝ) < 11184621 / 2 ^ 25),
      abs_of_pos (by norm_num : (0 : ℝ) < 8935745 / 2 ^ 26),
      abs_of_pos (by norm_num : (0 : ℝ) < 14040238 / 2 ^ 28),
      abs_of_pos (by norm_num : (0 : ℝ) < 8450178 / 2 ^ 29)] at htri
    have h3 := hpow 3; have h5 := hpow 5; have h7 := hpow 7; have h9 := hpow 9
    have hnum : (601 / 1000 : ℝ) + (11184621 / (2 ^ 25 : ℝ)) * (601 / 1000) ^ 3 +
        (8935745 / (2 ^ 26 : ℝ)) * (601 / 1000) ^ 5 + (14040238 / (2 ^ 28 : ℝ)) * (601 / 1000) ^ 7 +
        (8450178 / (2 ^ 29 : ℝ)) * (601 / 1000) ^ 9 ≤ 1 := by norm_num
    linarith
  have hpoly_rem : |nvTanhfPoly x * ch5 - sh5| ≤ 1 / 10000 := by
    have hrew : nvTanhfPoly x * ch5 - sh5 =
        (569 / 100663296 : ℝ) * x ^ 3 + (-(44677 / 251658240 : ℝ)) * x ^ 5 +
        (103045 / 268435456 : ℝ) * x ^ 7 + (-(7834435 / 1610612736 : ℝ)) * x ^ 9 +
        (18330415 / 3221225472 : ℝ) * x ^ 11 + (1408363 / 2147483648 : ℝ) * x ^ 13 := by
      unfold nvTanhfPoly; dsimp only [ch5, sh5]; ring
    rw [hrew]
    have htri : |(569 / 100663296 : ℝ) * x ^ 3 + -(44677 / 251658240 : ℝ) * x ^ 5 +
        (103045 / 268435456 : ℝ) * x ^ 7 + -(7834435 / 1610612736 : ℝ) * x ^ 9 +
        (18330415 / 3221225472 : ℝ) * x ^ 11 + (1408363 / 2147483648 : ℝ) * x ^ 13| ≤
        |(569 / 100663296 : ℝ) * x ^ 3| + |-(44677 / 251658240 : ℝ) * x ^ 5| +
        |(103045 / 268435456 : ℝ) * x ^ 7| + |-(7834435 / 1610612736 : ℝ) * x ^ 9| +
        |(18330415 / 3221225472 : ℝ) * x ^ 11| + |(1408363 / 2147483648 : ℝ) * x ^ 13| := by
      have t1 := abs_add_le ((569 / 100663296 : ℝ) * x ^ 3 + -(44677 / 251658240 : ℝ) * x ^ 5 +
        (103045 / 268435456 : ℝ) * x ^ 7 + -(7834435 / 1610612736 : ℝ) * x ^ 9 +
        (18330415 / 3221225472 : ℝ) * x ^ 11) ((1408363 / 2147483648 : ℝ) * x ^ 13)
      have t2 := abs_add_le ((569 / 100663296 : ℝ) * x ^ 3 + -(44677 / 251658240 : ℝ) * x ^ 5 +
        (103045 / 268435456 : ℝ) * x ^ 7 + -(7834435 / 1610612736 : ℝ) * x ^ 9)
        ((18330415 / 3221225472 : ℝ) * x ^ 11)
      have t3 := abs_add_le ((569 / 100663296 : ℝ) * x ^ 3 + -(44677 / 251658240 : ℝ) * x ^ 5 +
        (103045 / 268435456 : ℝ) * x ^ 7) (-(7834435 / 1610612736 : ℝ) * x ^ 9)
      have t4 := abs_add_le ((569 / 100663296 : ℝ) * x ^ 3 + -(44677 / 251658240 : ℝ) * x ^ 5)
        ((103045 / 268435456 : ℝ) * x ^ 7)
      have t5 := abs_add_le ((569 / 100663296 : ℝ) * x ^ 3) (-(44677 / 251658240 : ℝ) * x ^ 5)
      linarith
    have habs_p : ∀ k : ℕ, |x ^ k| = x ^ k := fun k => abs_of_nonneg (pow_nonneg hx0 k)
    simp only [abs_mul, abs_neg, habs_p,
      abs_of_pos (by norm_num : (0 : ℝ) < 569 / 100663296),
      abs_of_pos (by norm_num : (0 : ℝ) < 44677 / 251658240),
      abs_of_pos (by norm_num : (0 : ℝ) < 103045 / 268435456),
      abs_of_pos (by norm_num : (0 : ℝ) < 7834435 / 1610612736),
      abs_of_pos (by norm_num : (0 : ℝ) < 18330415 / 3221225472),
      abs_of_pos (by norm_num : (0 : ℝ) < 1408363 / 2147483648)] at htri
    have h3 := hpow 3; have h5 := hpow 5; have h7 := hpow 7
    have h9 := hpow 9; have h11 := hpow 11; have h13 := hpow 13
    have hnum : (569 / 100663296 : ℝ) * (601 / 1000) ^ 3 + (44677 / 251658240 : ℝ) * (601 / 1000) ^ 5 +
        (103045 / 268435456 : ℝ) * (601 / 1000) ^ 7 + (7834435 / 1610612736 : ℝ) * (601 / 1000) ^ 9 +
        (18330415 / 3221225472 : ℝ) * (601 / 1000) ^ 11 + (1408363 / 2147483648 : ℝ) * (601 / 1000) ^ 13
        ≤ 1 / 10000 := by norm_num
    linarith
  have hcosh_ge1 : 1 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    have h1 := Real.add_one_le_exp x
    have h2 := Real.add_one_le_exp (-x)
    linarith
  have hcosh_pos : 0 < Real.cosh x := by linarith
  have hdiv_eq : nvTanhfPoly x - Real.tanh x =
      ((nvTanhfPoly x * ch5 - sh5) + nvTanhfPoly x * (Real.cosh x - ch5) - (Real.sinh x - sh5)) /
      Real.cosh x := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_pos.ne']
    ring
  rw [hdiv_eq, abs_div, abs_of_pos hcosh_pos]
  have hnum_bd : |(nvTanhfPoly x * ch5 - sh5) + nvTanhfPoly x * (Real.cosh x - ch5) - (Real.sinh x - sh5)| ≤
      3 / 10000 := by
    have t1 := abs_sub ((nvTanhfPoly x * ch5 - sh5) + nvTanhfPoly x * (Real.cosh x - ch5)) (Real.sinh x - sh5)
    have t2 := abs_add_le (nvTanhfPoly x * ch5 - sh5) (nvTanhfPoly x * (Real.cosh x - ch5))
    rw [abs_mul] at t2
    have hm : |nvTanhfPoly x| * |Real.cosh x - ch5| ≤ 1 * (8 / 100000) :=
      mul_le_mul hp_abs (le_trans hch_err hx6_bd) (abs_nonneg _) (by norm_num)
    linarith
  calc |(nvTanhfPoly x * ch5 - sh5) + nvTanhfPoly x * (Real.cosh x - ch5) - (Real.sinh x - sh5)| / Real.cosh x
      ≤ (3 / 10000 : ℝ) / Real.cosh x := div_le_div_of_nonneg_right hnum_bd hcosh_pos.le
    _ ≤ (3 / 10000 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hcosh_ge1
    _ = 3 / 10000 := div_one _

/-- **Elementary Uniform Error Bound for Compiled PTX `__nv_tanhf`**:
for EVERY `x : ℝ`, `|nvTanhfReal x - Real.tanh x| ≤ 3 / 10000` (zero calculus, zero SMT). -/
theorem nv_tanhf_close (x : ℝ) : |nvTanhfReal x - Real.tanh x| ≤ 3 / 10000 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → |nvTanhfReal t - Real.tanh t| ≤ 3 / 10000 := by
    intro t ht0
    unfold nvTanhfReal
    rw [abs_of_nonneg ht0]
    by_cases hpoly : t < 10066330 / (2 ^ 24 : ℝ)
    · simp only [hpoly, ↓reduceIte]
      exact nvTanhfPoly_close_nonneg ht0 (by linarith)
    · simp only [hpoly, ↓reduceIte, not_lt.mpr ht0]
      by_cases hsat : (9448628 / (2 ^ 20 : ℝ)) ≤ t
      · simp only [hsat, ↓reduceIte]
        rw [tanh_eq_one_sub_two_div]
        have hsub : (1 : ℝ) - (1 - 2 / (Real.exp (2 * t) + 1)) = 2 / (Real.exp (2 * t) + 1) := by ring
        have he_pos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
        rw [hsub, abs_of_pos (div_pos (by norm_num) (by linarith))]
        have h2t : (18 : ℝ) ≤ 2 * t := by linarith
        have h2le : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
        have hpow18 : (2 : ℝ) ^ 18 ≤ Real.exp 18 := by
          have h18 : (18 : ℝ) = (18 : ℕ) * (1 : ℝ) := by norm_num
          rw [h18, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) h2le 18
        have hexp_ge : (2 : ℝ) ^ 18 ≤ Real.exp (2 * t) := le_trans hpow18 (Real.exp_le_exp.mpr h2t)
        rw [div_le_iff₀ (by linarith)]
        nlinarith [show (2 : ℝ) ^ 18 = 262144 by norm_num]
      · simp only [hsat, ↓reduceIte]
        set u : ℝ := t * (12102203 / (2 ^ 22 : ℝ)) * Real.log 2
        have hu_pos : 0 < Real.exp u := Real.exp_pos u
        have hinv_eq : (Real.exp u + 1)⁻¹ * (-2) + 1 = 2 * (1 / (1 + Real.exp (-u))) - 1 := by
          have hne : Real.exp u * Real.exp (-u) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hd1 : Real.exp u + 1 ≠ 0 := by linarith
          have hd2 : 1 + Real.exp (-u) ≠ 0 := by have := Real.exp_pos (-u); linarith
          field_simp [hd1, hd2]
          nlinarith [hne]
        rw [hinv_eq, tanh_eq_two_sigmoid_sub_one t]
        have hfac : (2 * (1 / (1 + Real.exp (-u))) - 1) - (2 * (1 / (1 + Real.exp (-(2 * t)))) - 1) =
            2 * (1 / (1 + Real.exp (-u)) - 1 / (1 + Real.exp (-(2 * t)))) := by ring
        rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hκ := fp32Log2e_mul_log2_close
        have hu_sub : u - 2 * t = 2 * t * ((12102203 / (2 ^ 23 : ℝ)) * Real.log 2 - 1) := by
          dsimp only [u]; ring
        have hdiff_bd : |u - 2 * t| ≤ 2 * (9448628 / (2 ^ 20 : ℝ)) * (15 / (10 ^ 9 : ℝ)) := by
          rw [hu_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * t)]
          exact mul_le_mul (by linarith) hκ.le (abs_nonneg _) (by norm_num)
        have hdiff_le1 : |u - 2 * t| ≤ 1 := by linarith [show 2 * (9448628 / (2 ^ 20 : ℝ)) * (15 / (10 ^ 9 : ℝ)) ≤ 1 by norm_num]
        have hs := sigmoid_diff_le_half u (2 * t) hdiff_le1
        linarith [show 2 * (9448628 / (2 ^ 20 : ℝ)) * (15 / (10 ^ 9 : ℝ)) ≤ 3 / 10000 by norm_num]
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have hodd : nvTanhfReal (-x) = -nvTanhfReal x := by
      unfold nvTanhfReal
      rw [abs_neg]
      by_cases hpoly : |x| < 10066330 / (2 ^ 24 : ℝ)
      · simp only [hpoly, ↓reduceIte]
        unfold nvTanhfPoly; ring
      · simp only [hpoly, ↓reduceIte]
        have hx_ne : x ≠ 0 := by intro h0; subst h0; simp [abs_zero] at hpoly
        have hx_lt : x < 0 := lt_of_le_of_ne hx hx_ne
        have hnx_nlt : ¬ (-x < 0) := by linarith
        simp [hx_lt, hnx_nlt]
    have hrew : nvTanhfReal x - Real.tanh x = -(nvTanhfReal (-x) - Real.tanh (-x)) := by
      rw [hodd, tanh_neg_real]; ring
    rw [hrew, abs_neg]
    exact hnonneg (-x) (by linarith)

theorem fp32_sqrt2OverPi_close :
    |13386282 / (2 ^ 24 : ℝ) - Real.sqrt (2 / Real.pi)| < 1 / 10 ^ 6 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := by linarith
  have hlo_sq : (13386282 / (2 ^ 24 : ℝ) - 1 / 10 ^ 6) ^ 2 < 2 / Real.pi := by
    rw [lt_div_iff₀ hpi_pos]
    nlinarith
  have hhi_sq : 2 / Real.pi < (13386282 / (2 ^ 24 : ℝ) + 1 / 10 ^ 6) ^ 2 := by
    rw [div_lt_iff₀ hpi_pos]
    nlinarith
  have hlo : 13386282 / (2 ^ 24 : ℝ) - 1 / 10 ^ 6 < Real.sqrt (2 / Real.pi) :=
    (Real.lt_sqrt (by norm_num)).mpr hlo_sq
  have hhi : Real.sqrt (2 / Real.pi) < 13386282 / (2 ^ 24 : ℝ) + 1 / 10 ^ 6 :=
    (Real.sqrt_lt' (by norm_num)).mpr hhi_sq
  rw [abs_lt]
  constructor <;> linarith

/-- **Elementary End-to-End Accuracy Bound for Compiled PTX `gelu_tanh(a) * b`**:
for `|a| ≤ 6` and `|b| ≤ 6`, the compiled PTX value `b * ((a * (1/2)) * (nvTanhfReal z_p + 1))`
is within `1 / 100` (`1e-2`) of `Spec.Tensor.gelu_tanh a * b`. -/
theorem gelu_tanh_mul_nv_close {a b : ℝ} (ha : |a| ≤ 6) (hb : |b| ≤ 6) :
    let z_p := (a * a * a * (12003091 / (2 ^ 28 : ℝ)) + a) * (13386282 / (2 ^ 24 : ℝ))
    |b * ((a * (1 / 2)) * (nvTanhfReal z_p + 1)) - Spec.Tensor.gelu_tanh a * b| ≤ 1 / 100 := by
  intro z_p
  set z_e : ℝ := Real.sqrt (2 / Real.pi) * (a + 0.044715 * a ^ 3)
  have hgelu_eq : Spec.Tensor.gelu_tanh a * b = b * ((a * (1 / 2)) * (Real.tanh z_e + 1)) := by
    unfold Spec.Tensor.gelu_tanh
    change (a / 2 * (1 + Real.tanh (Real.sqrt (2 / Real.pi) * (a + 0.044715 * a ^ 3)))) * b = _
    dsimp only [z_e]
    ring
  rw [hgelu_eq]
  have hfac : b * ((a * (1 / 2)) * (nvTanhfReal z_p + 1)) - b * ((a * (1 / 2)) * (Real.tanh z_e + 1)) =
      (b * a / 2) * (nvTanhfReal z_p - Real.tanh z_e) := by ring
  rw [hfac, abs_mul]
  have ha3 : |a ^ 3| ≤ 216 := by
    rw [abs_pow]
    calc |a| ^ 3 ≤ 6 ^ 3 := pow_le_pow_left₀ (abs_nonneg a) ha 3
      _ = 216 := by norm_num
  have hpoly_bd : |a + 0.044715 * a ^ 3| ≤ 16 := by
    have t1 := abs_add_le a (0.044715 * a ^ 3)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.044715)] at t1
    linarith
  have hc1_err : |12003091 / (2 ^ 28 : ℝ) - 0.044715| ≤ 1 / 10 ^ 8 := by
    rw [abs_le]; constructor <;> norm_num
  have hc2_err : |13386282 / (2 ^ 24 : ℝ) - Real.sqrt (2 / Real.pi)| ≤ 1 / 10 ^ 6 :=
    fp32_sqrt2OverPi_close.le
  have hz_diff : |z_p - z_e| ≤ 2 / 100000 := by
    have hsplit : z_p - z_e =
        (13386282 / (2 ^ 24 : ℝ) - Real.sqrt (2 / Real.pi)) * (a + 0.044715 * a ^ 3) +
        (13386282 / (2 ^ 24 : ℝ)) * ((12003091 / (2 ^ 28 : ℝ) - 0.044715) * a ^ 3) := by
      dsimp only [z_p, z_e]; ring
    rw [hsplit]
    have t1 := abs_add_le
      ((13386282 / (2 ^ 24 : ℝ) - Real.sqrt (2 / Real.pi)) * (a + 0.044715 * a ^ 3))
      ((13386282 / (2 ^ 24 : ℝ)) * ((12003091 / (2 ^ 28 : ℝ) - 0.044715) * a ^ 3))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 13386282 / 2 ^ 24)] at t1
    have m1 : |13386282 / (2 ^ 24 : ℝ) - Real.sqrt (2 / Real.pi)| * |a + 0.044715 * a ^ 3| ≤
        (1 / 10 ^ 6) * 16 :=
      mul_le_mul hc2_err hpoly_bd (abs_nonneg _) (by norm_num)
    have m2 : |12003091 / (2 ^ 28 : ℝ) - 0.044715| * |a ^ 3| ≤ (1 / 10 ^ 8) * 216 :=
      mul_le_mul hc1_err ha3 (abs_nonneg _) (by norm_num)
    nlinarith [show (13386282 / (2 ^ 24 : ℝ)) ≤ 1 by norm_num]
  have htanh_err : |nvTanhfReal z_p - Real.tanh z_e| ≤ 34 / 100000 := by
    have htri : |nvTanhfReal z_p - Real.tanh z_e| ≤
        |nvTanhfReal z_p - Real.tanh z_p| + |Real.tanh z_p - Real.tanh z_e| := by
      have : nvTanhfReal z_p - Real.tanh z_e =
          (nvTanhfReal z_p - Real.tanh z_p) + (Real.tanh z_p - Real.tanh z_e) := by ring
      rw [this]; exact abs_add_le _ _
    have h1 := nv_tanhf_close z_p
    have h2 := tanh_diff_le_two_mul z_p z_e
    linarith
  have hba_bd : |b * a / 2| ≤ 18 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm : |b| * |a| ≤ 6 * 6 := mul_le_mul hb ha (abs_nonneg a) (by norm_num)
    linarith
  calc |b * a / 2| * |nvTanhfReal z_p - Real.tanh z_e|
      ≤ 18 * (34 / 100000) := mul_le_mul hba_bd htanh_err (abs_nonneg _) (by norm_num)
    _ ≤ 1 / 100 := by norm_num

/-! ## 6. General `SymTerm.evalVal` Lemmas & General Finite-`f32` `iteGuards` Checker -/

/-- General `fbin` evaluation over any two values whose `FP.ofVal .fp32` is finite (works for both
`.num .fp32 r` and exact-bit `.int b` encodings!). -/
theorem evalVal_fbin_f32_ofVal {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {op : FBin} {m : FMods} (hm : m.sat = false) {a b : SymTerm} {va vb : Val ℝ} {r₁ r₂ : ℝ}
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r₁ : ExtReal ℝ))
    (hb : b.evalVal env M₀ = some vb) (hfb : FP.ofVal .fp32 vb = some (r₂ : ExtReal ℝ)) :
    (SymTerm.app2 (.fbin op m .f32) a b).evalVal env M₀ =
      (FP.bin op (r₁ : ExtReal ℝ) (r₂ : ExtReal ℝ)).map (.num .fp32) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]
  rw [Fn2.evalVal_fbin_nosat env M₀ op m hm .f32 rfl]
  simp [FP.scalar, FTy.packed, FTy.fmt, hfa, hfb]

theorem evalVal_fbin_f32_add_ofVal {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a b : SymTerm} {va vb : Val ℝ} {r₁ r₂ : ℝ}
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r₁ : ExtReal ℝ))
    (hb : b.evalVal env M₀ = some vb) (hfb : FP.ofVal .fp32 vb = some (r₂ : ExtReal ℝ)) :
    (SymTerm.app2 (.fbin .add m .f32) a b).evalVal env M₀ =
      some (.num .fp32 ((r₁ + r₂ : ℝ) : ExtReal ℝ)) := by
  rw [evalVal_fbin_f32_ofVal hm ha hfa hb hfb]; rfl

theorem evalVal_fbin_f32_sub_ofVal {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a b : SymTerm} {va vb : Val ℝ} {r₁ r₂ : ℝ}
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r₁ : ExtReal ℝ))
    (hb : b.evalVal env M₀ = some vb) (hfb : FP.ofVal .fp32 vb = some (r₂ : ExtReal ℝ)) :
    (SymTerm.app2 (.fbin .sub m .f32) a b).evalVal env M₀ =
      some (.num .fp32 ((r₁ - r₂ : ℝ) : ExtReal ℝ)) := by
  rw [evalVal_fbin_f32_ofVal hm ha hfa hb hfb]; rfl

theorem evalVal_fbin_f32_mul_ofVal {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a b : SymTerm} {va vb : Val ℝ} {r₁ r₂ : ℝ}
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r₁ : ExtReal ℝ))
    (hb : b.evalVal env M₀ = some vb) (hfb : FP.ofVal .fp32 vb = some (r₂ : ExtReal ℝ)) :
    (SymTerm.app2 (.fbin .mul m .f32) a b).evalVal env M₀ =
      some (.num .fp32 ((r₁ * r₂ : ℝ) : ExtReal ℝ)) := by
  rw [evalVal_fbin_f32_ofVal hm ha hfa hb hfb]; rfl

theorem evalVal_ffma_f32_ofVal {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} (hm : m.sat = false) {a b c : SymTerm} {va vb vc : Val ℝ} {r₁ r₂ r₃ : ℝ}
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r₁ : ExtReal ℝ))
    (hb : b.evalVal env M₀ = some vb) (hfb : FP.ofVal .fp32 vb = some (r₂ : ExtReal ℝ))
    (hc : c.evalVal env M₀ = some vc) (hfc : FP.ofVal .fp32 vc = some (r₃ : ExtReal ℝ)) :
    (SymTerm.app3 (.ffma m .f32) a b c).evalVal env M₀ =
      some (.num .fp32 ((r₁ * r₂ + r₃ : ℝ) : ExtReal ℝ)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, hc, Option.bind_some]
  rw [Fn3.evalVal_ffma m hm .f32 rfl]
  simp [FP.scalar, FTy.packed, FTy.fmt, hfa, hfb, hfc, FP.fma, FP.mul, FP.add]

theorem evalVal_fun1_f32_ofVal {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {op : FUn} {m : FMods} {a : SymTerm} {va : Val ℝ} {r : ℝ}
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r : ExtReal ℝ)) :
    (SymTerm.app1 (.fun1 op m .f32) a).evalVal env M₀ =
      (FP.un op (r : ExtReal ℝ)).map (.num .fp32) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, Option.bind_some]
  rw [Fn1.evalVal_fun1 M₀ op m .f32 rfl]
  simp [FP.scalar, FTy.packed, FTy.fmt, hfa]

theorem evalVal_fun1_f32_abs {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} {a : SymTerm} {va : Val ℝ} {r : ℝ}
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r : ExtReal ℝ)) :
    (SymTerm.app1 (.fun1 .abs m .f32) a).evalVal env M₀ =
      some (.num .fp32 ((|r| : ℝ) : ExtReal ℝ)) := by
  rw [evalVal_fun1_f32_ofVal ha hfa]; rfl

theorem evalVal_fun1_f32_rcp {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {m : FMods} {a : SymTerm} {va : Val ℝ} {r : ℝ} (hne : r ≠ 0)
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r : ExtReal ℝ)) :
    (SymTerm.app1 (.fun1 .rcp m .f32) a).evalVal env M₀ =
      some (.num .fp32 ((r⁻¹ : ℝ) : ExtReal ℝ)) := by
  rw [evalVal_fun1_f32_ofVal ha hfa]
  simp [FP.un, hne]

/-- General `fsetp` evaluation on any two finite `fp32`-decodable operands: returns `some (.int (if cmp.eval r₁ r₂ then 1 else 0))`. -/
theorem evalVal_fsetp_f32_ofVal {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {cmp : Cmp} {u : Bool} {a b : SymTerm} {va vb : Val ℝ} {r₁ r₂ : ℝ}
    (ha : a.evalVal env M₀ = some va) (hfa : FP.ofVal .fp32 va = some (r₁ : ExtReal ℝ))
    (hb : b.evalVal env M₀ = some vb) (hfb : FP.ofVal .fp32 vb = some (r₂ : ExtReal ℝ)) :
    (SymTerm.app2 (.fsetp cmp u .f32 false) a b).evalVal env M₀ =
      some (.int (if cmp.eval (r₁ : ExtReal ℝ) (r₂ : ExtReal ℝ) then 1 else 0)) := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]
  have hfn : Fn2.evalVal env M₀ (.fsetp cmp u .f32 false) va vb =
      Scratch.run (.fsetp cmp u false .f32 ⟨0⟩ (some ⟨9⟩) (Scratch.r 1) (Scratch.r 2)) .pred 0 [va, vb] := by
    cases va <;> cases vb <;> rfl
  rw [hfn]
  have helem : ∀ v : Val ℝ, FP.elem .f32 false v = FP.ofVal .fp32 v := fun v => rfl
  simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, RegFile.get,
    FP.setp, helem, hfa, hfb, FTy.packed, withSome, Thread.setOpt, Thread.set, Thread.next,
    RegFile.set, PtxSem.Semantics.upd]

/-- Pure decidable predicate checking whether an integer bit pattern decodes to a finite IEEE-754
`fp32` number (exponent bits `< 255`). -/
def isFiniteF32Bits (z : ℤ) : Bool :=
  ((z % 2 ^ 32).toNat / 2 ^ 23) % 2 ^ 8 < 255

private theorem decode_fp32_eq (c : BitVec (FloatBits.width .fp32)) :
    FloatBits.decode (α := ℝ) .fp32 c =
      let m : Nat := c.toNat % 2 ^ 23
      let e : Nat := c.toNat / 2 ^ 23 % 2 ^ 8
      let sign : ℝ := if c.toNat / 2 ^ 31 = 1 then -1 else 1
      if e = 255 then none
      else if e = 0 then some (sign * (m : ℝ) * (2 : ℝ) ^ ((-126 : ℤ) - 23))
      else some (sign * ((2 : ℝ) ^ 23 + (m : ℝ)) * (2 : ℝ) ^ ((e : ℤ) - 127 - 23)) := by
  unfold FloatBits.decode
  simp only [Spec.Numerics.FloatFormat.fp32, Spec.Numerics.FloatFormat.emin,
    show 2 ^ 8 - 1 = 255 by decide, show 23 + 8 = 31 by decide,
    show (1 : ℤ) - (127 : ℕ) = -126 by decide, decide_eq_true_eq]
  rfl

theorem fp_ofBits_finite_of_check {z : ℤ} (h : isFiniteF32Bits z = true) :
    ∃ r : ℝ, FP.ofBits (𝕜 := ℝ) .fp32 z = some (r : ExtReal ℝ) := by
  simp only [isFiniteF32Bits, decide_eq_true_eq] at h
  have hbv : (BitVec.ofInt (FloatBits.width .fp32) z).toNat = (z % 2 ^ 32).toNat := by
    change (BitVec.ofInt 32 z).toNat = (z % 2 ^ 32).toNat
    simp only [BitVec.toNat_ofInt]
    have h0 : 0 ≤ z % (2 ^ 32 : ℤ) := Int.emod_nonneg z (by decide)
    omega
  have hne_neg : z % 2 ^ 32 ≠ FP.negInf .fp32 := by
    intro heq
    have : (z % 2 ^ 32).toNat = 4286578688 := by rw [heq]; decide
    omega
  have hne_pos : z % 2 ^ 32 ≠ FP.posInf .fp32 := by
    intro heq
    have : (z % 2 ^ 32).toNat = 2139095040 := by rw [heq]; decide
    omega
  unfold FP.ofBits
  have hw : FloatBits.width .fp32 = 32 := rfl
  simp only [hw, hne_neg, hne_pos, and_false, ↓reduceIte]
  rw [decode_fp32_eq]
  dsimp only
  have he : (BitVec.ofInt (FloatBits.width .fp32) z).toNat / 2 ^ 23 % 2 ^ 8 ≠ 255 := by
    rw [hbv]; omega
  simp only [he, ↓reduceIte]
  split_ifs <;> exact ⟨_, rfl⟩

/-- Helper: bitwise OR with `2^31` equals `+ 2^31` for any `b < 2^31`. -/
private theorem nat_or_two_pow_31 {b : Nat} (hb : b < 2 ^ 31) :
    2147483648 ||| b = 2 ^ 31 + b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]
  by_cases hk : k < 31
  · have hne : 31 ≠ k := by omega
    have hdiv : (2 ^ 31 + b) / 2 ^ k = 2 ^ (31 - k) + b / 2 ^ k := by
      have hsp : 2 ^ 31 = 2 ^ k * 2 ^ (31 - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hsp, Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    have heven : 2 ^ (31 - k) % 2 = 0 := by
      have hge1 : 1 ≤ 31 - k := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hge1
      rw [hm, Nat.pow_add, Nat.pow_one]; omega
    simp only [hne, decide_false, Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.one_and_eq_mod_two, hdiv, Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  · by_cases hk31 : k = 31
    · subst hk31
      have hd : (2 ^ 31 + b) / 2 ^ 31 = 1 := by omega
      simp only [decide_true, Bool.true_or, Nat.testBit, Nat.shiftRight_eq_div_pow, hd]
      decide
    · have hne : 31 ≠ k := by omega
      have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [hne, decide_false, Bool.false_or, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

section PolyIbin
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

omit [IsStrictOrderedRing 𝕜] in
/-- General polymorphic reduction of `Fn2.evalVal` on `and.b32 (.num .fp32 z) (.int m)`.
Proved polymorphically over `𝕜` so `exec` is never unfolded at concrete `ℝ`. -/
private theorem Fn2.evalVal_ibin_and_num_int (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (z : ExtReal 𝕜) (m : ℤ) :
    Fn2.evalVal env M (.ibin .and ⟨.b, .w32⟩) (.num .fp32 z) (.int m) =
      match Val.bits? .w32 (.num .fp32 z) with
      | some bz => (IBin.eval .and ⟨.b, .w32⟩ (ITy.read ⟨.b, .w32⟩ bz) (ITy.read ⟨.b, .w32⟩ m)).map
          (fun r => .int (r % 2 ^ Width.w32.bits))
      | none => laneBin .and .w32 (.num .fp32 z) (.int m) := by
  have hfn : Fn2.evalVal env M (.ibin .and ⟨.b, .w32⟩) (.num .fp32 z) (.int m) =
      Scratch.run (.ibin .and ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w32) 0
        [.num .fp32 z, .int m] := rfl
  rw [hfn]
  have he1 : (Scratch.thread [.num .fp32 z, .int m]).eval
      (Scratch.r 1 : Operand (.bits .w32)) = .num .fp32 z := rfl
  have he2 : (Scratch.thread [.num .fp32 z, .int m]).eval
      (Scratch.r 2 : Operand (.bits .w32)) = .int m := rfl
  unfold Scratch.run
  simp only [exec, he1, he2, reduceCtorEq, ↓reduceIte, withIntOr]
  cases hbits : Val.bits? .w32 (.num .fp32 z) with
  | none =>
    cases hlb : laneBin .and .w32 (.num .fp32 z) (.int m) <;>
      simp [withSome, Thread.set, Thread.next, RegFile.set, RegFile.get, PtxSem.Semantics.upd]
  | some bz =>
    have hbm : Val.bits? (𝕜 := 𝕜) .w32 (.int m) = some m := rfl
    simp only [hbm]
    cases hr : IBin.eval .and ⟨.b, .w32⟩ (ITy.read ⟨.b, .w32⟩ bz) (ITy.read ⟨.b, .w32⟩ m) <;>
      simp [withSome, Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get,
        PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
/-- Polymorphic `SymTerm.evalVal` unfolding for `.app2`: avoids unfolding `Fn2.evalVal` at concrete `ℝ`. -/
private theorem evalVal_app2_of {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {f : Fn2} {a b : SymTerm} {va vb : Val 𝕜}
    (ha : a.evalVal env M₀ = some va) (hb : b.evalVal env M₀ = some vb) :
    (SymTerm.app2 f a b).evalVal env M₀ = Fn2.evalVal env M₀ f va vb := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, ha, hb, Option.bind_some]

omit [IsStrictOrderedRing 𝕜] in
/-- Polymorphic `Fn2.evalVal` on `.ibin` with two integer operands. -/
private theorem Fn2.evalVal_ibin_int_int (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (op : IBin) (t : ITy) (x y : ℤ) :
    Fn2.evalVal env M (.ibin op t) (.int x) (.int y) =
      (IBin.eval op t (t.read x) (t.read y)).map (fun r => .int (r % 2 ^ t.width.bits)) := by
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    Option.map_map]
  rfl

omit [IsStrictOrderedRing 𝕜] in
/-- General polymorphic reduction of `Fn2.evalVal` on `or.b32 (.int m) (.num .fp32 y)`.
Proved polymorphically over `𝕜` so `exec` is never unfolded at concrete `ℝ`. -/
private theorem Fn2.evalVal_ibin_or_int_num (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (m : ℤ) (y : ExtReal 𝕜) :
    Fn2.evalVal env M (.ibin .or ⟨.b, .w32⟩) (.int m) (.num .fp32 y) =
      match Val.bits? .w32 (.num .fp32 y) with
      | some by_ => (IBin.eval .or ⟨.b, .w32⟩ (ITy.read ⟨.b, .w32⟩ m) (ITy.read ⟨.b, .w32⟩ by_)).map
          (fun r => .int (r % 2 ^ Width.w32.bits))
      | none => laneBin .or .w32 (.int m) (.num .fp32 y) := by
  have hfn : Fn2.evalVal env M (.ibin .or ⟨.b, .w32⟩) (.int m) (.num .fp32 y) =
      Scratch.run (.ibin .or ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits .w32) 0
        [.int m, .num .fp32 y] := rfl
  rw [hfn]
  have he1 : (Scratch.thread [.int m, .num .fp32 y]).eval
      (Scratch.r 1 : Operand (.bits .w32)) = .int m := rfl
  have he2 : (Scratch.thread [.int m, .num .fp32 y]).eval
      (Scratch.r 2 : Operand (.bits .w32)) = .num .fp32 y := rfl
  have horH : orHalves .w32 (.int m) (.num .fp32 y) = none := by
    simp [orHalves, Width.half?, Val.half]
  have hbm : Val.bits? (𝕜 := 𝕜) .w32 (.int m) = some m := rfl
  unfold Scratch.run
  simp only [exec, he1, he2, horH, ↓reduceIte, withIntOr, hbm]
  cases hbits : Val.bits? .w32 (.num .fp32 y) with
  | none =>
    cases hlb : laneBin .or .w32 (.int m) (.num .fp32 y) <;>
      simp [withSome, Thread.set, Thread.next, RegFile.set, RegFile.get, PtxSem.Semantics.upd]
  | some by_ =>
    cases hr : IBin.eval .or ⟨.b, .w32⟩ (ITy.read ⟨.b, .w32⟩ m) (ITy.read ⟨.b, .w32⟩ by_) <;>
      simp [hr, withSome, Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get,
        PtxSem.Semantics.upd]

end PolyIbin

/-- Isolate `Val.bits? .w32 (.num .fp32 z) = some bz` into an existentially-quantified `BitVec`
so downstream proofs never carry `FloatBits.encode (α := ℝ)` in their kernel proof terms. -/
private theorem val_bits_fp32_some {z : ℝ} {bz : ℤ}
    (hbits : Val.bits? .w32 (.num .fp32 (z : ExtReal ℝ)) = some bz) :
    ∃ c : BitVec (FloatBits.width .fp32),
      FloatBits.decode (α := ℝ) .fp32 c = some z ∧ bz = c.toNat := by
  have hreg : Spec.Numerics.FloatFormat.fp32.regWidth? = some .w32 := rfl
  simp only [Val.bits?, hreg, ↓reduceIte, FP.toBits] at hbits
  by_cases hdec : FloatBits.decode (α := ℝ) .fp32 (FloatBits.encode (α := ℝ) .fp32 z) = some z
  · simp only [hdec, ↓reduceIte, Option.some.injEq] at hbits
    exact ⟨FloatBits.encode (α := ℝ) .fp32 z, hdec, hbits.symm⟩
  · simp only [hdec, ↓reduceIte, reduceCtorEq] at hbits

/-- General sign-bit extraction via `and.b32 z 2147483648` for ANY nonzero finite `fp32` real `z`,
handling BOTH `FP.toBits = none` (`floatMask`) and `FP.toBits = some` (exact IEEE bit code)! -/
private theorem evalVal_signBit_f32 {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {zt : SymTerm} {z : ℝ} (hz_ne : z ≠ 0)
    (hz : zt.evalVal env M₀ = some (.num .fp32 (z : ExtReal ℝ))) :
    (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) zt (.const 2147483648)).evalVal env M₀ =
      some (.int (if z < 0 then 2147483648 else 0)) := by
  rw [evalVal_app2_of hz rfl, Fn2.evalVal_ibin_and_num_int]
  cases hbits : Val.bits? .w32 (.num .fp32 (z : ExtReal ℝ)) with
  | none =>
    have hlt_iff : ((z : ExtReal ℝ) < (0 : ExtReal ℝ)) ↔ z < 0 :=
      WithBot.coe_lt_coe.trans WithTop.coe_lt_coe
    have hlw : laneWidth? (.num .fp32 (z : ExtReal ℝ)) (.int 2147483648) = some .w32 := rfl
    have hfm : floatMask .and .w32 .fp32 (z : ExtReal ℝ) 2147483648 =
        some (.int (if z < 0 then 2147483648 else 0)) := by
      unfold floatMask signMask
      simp only [Width.bits, Int.reducePow, Int.reduceMod, Int.reduceSub, hlt_iff]
      split_ifs <;> first | omega | rfl
    simp only [laneBin, hlw, Val.lanes, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
      List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, laneLogic, hfm,
      Option.pure_def, Val.ofLanes]
  | some bz =>
    obtain ⟨c, hdec, rfl⟩ := val_bits_fp32_some hbits
    have hclt : c.toNat < 2 ^ 32 := c.isLt
    have hsign_bit : (c.toNat &&& 2147483648) = if z < 0 then 2147483648 else 0 := by
      rw [decode_fp32_eq] at hdec
      dsimp only at hdec
      have hbit_hi : c.toNat / 2 ^ 31 = 1 → c.toNat &&& 2147483648 = 2147483648 := by
        intro h1
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]
        by_cases hk : 31 = k
        · subst hk; simp only [decide_true, Bool.and_true, Nat.testBit, Nat.shiftRight_eq_div_pow, h1]; decide
        · simp [hk]
      have hbit_lo : c.toNat / 2 ^ 31 ≠ 1 → c.toNat &&& 2147483648 = 0 := by
        intro h0
        have h0' : c.toNat / 2 ^ 31 = 0 := by omega
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.zero_testBit, show (2147483648 : Nat) = 2 ^ 31 by decide, Nat.testBit_two_pow]
        by_cases hk : 31 = k
        · subst hk; simp only [decide_true, Bool.and_true, Nat.testBit, Nat.shiftRight_eq_div_pow, h0']; decide
        · simp [hk]
      by_cases hnf : c.toNat / 2 ^ 23 % 2 ^ 8 = 255
      · simp only [hnf, ↓reduceIte] at hdec; cases hdec
      · simp only [hnf, ↓reduceIte] at hdec
        by_cases he0 : c.toNat / 2 ^ 23 % 2 ^ 8 = 0
        · simp only [he0, ↓reduceIte, Option.some.injEq] at hdec
          have hm_nn : (0 : ℝ) ≤ (c.toNat % 2 ^ 23 : ℕ) := Nat.cast_nonneg _
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((-126 : ℤ) - 23) := zpow_pos (by norm_num) _
          have hprod_nn : (0 : ℝ) ≤ (c.toNat % 2 ^ 23 : ℕ) * (2 : ℝ) ^ ((-126 : ℤ) - 23) :=
            mul_nonneg hm_nn hpow_pos.le
          by_cases hneg : c.toNat / 2 ^ 31 = 1
          · have hz_le : z ≤ 0 := by
              rw [← hdec]; simp only [hneg, ↓reduceIte]; linarith
            have hz_lt : z < 0 := lt_of_le_of_ne hz_le hz_ne
            simp [hz_lt, hbit_hi hneg]
          · have hz_ge : 0 ≤ z := by
              rw [← hdec]; simp only [hneg, ↓reduceIte]; linarith
            simp [not_lt.mpr hz_ge, hbit_lo hneg]
        · simp only [he0, ↓reduceIte, Option.some.injEq] at hdec
          have hm_pos : (0 : ℝ) < (2 : ℝ) ^ 23 + (c.toNat % 2 ^ 23 : ℕ) :=
            add_pos_of_pos_of_nonneg (pow_pos (by norm_num) 23) (Nat.cast_nonneg _)
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (((c.toNat / 2 ^ 23 % 2 ^ 8 : ℕ) : ℤ) - 127 - 23) :=
            zpow_pos (by norm_num) _
          have hprod_pos : (0 : ℝ) < ((2 : ℝ) ^ 23 + (c.toNat % 2 ^ 23 : ℕ)) *
              (2 : ℝ) ^ (((c.toNat / 2 ^ 23 % 2 ^ 8 : ℕ) : ℤ) - 127 - 23) :=
            mul_pos hm_pos hpow_pos
          by_cases hneg : c.toNat / 2 ^ 31 = 1
          · have hz_lt : z < 0 := by
              rw [← hdec]; simp only [hneg, ↓reduceIte]; linarith
            simp [hz_lt, hbit_hi hneg]
          · have hz_pos : 0 < z := by
              rw [← hdec]; simp only [hneg, ↓reduceIte]; linarith
            simp [not_lt.mpr hz_pos.le, hbit_lo hneg]
    have hmod_c : (c.toNat : ℤ) % 4294967296 = c.toNat := by omega
    have h231_nat : Int.toNat (2147483648 : ℤ) = 2147483648 := rfl
    simp only [ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
      Int.reducePow, hmod_c, Int.toNat_natCast, Int.reduceMod, h231_nat, Option.map_some,
      hsign_bit]
    split_ifs <;> rfl

/-- Flipping the sign bit (`+ 2^31`) of a positive `fp32` bit pattern (`b < 2^31`) negates its
decoded real value under `FP.ofBits .fp32`. -/
private theorem fp_ofBits_flipSign_pos {b : Nat} {y : ℝ}
    (hb : b < 2 ^ 31) (hdec : FP.ofBits (𝕜 := ℝ) .fp32 b = some (y : ExtReal ℝ)) :
    FP.ofBits (𝕜 := ℝ) .fp32 ((2 ^ 31 + b : Nat) : ℤ) = some ((-y : ℝ) : ExtReal ℝ) := by
  have hb32 : (b : ℤ) % 2 ^ 32 = b := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  have hfb32 : ((2 ^ 31 + b : Nat) : ℤ) % 2 ^ 32 = (2 ^ 31 + b : Nat) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
  have hbv1 : (BitVec.ofInt (FloatBits.width .fp32) (b : ℤ)).toNat = b := by
    change (BitVec.ofInt 32 (b : ℤ)).toNat = b
    simp only [BitVec.toNat_ofInt]; omega
  have hbv2 : (BitVec.ofInt (FloatBits.width .fp32) ((2 ^ 31 + b : Nat) : ℤ)).toNat = 2 ^ 31 + b := by
    change (BitVec.ofInt 32 ((2 ^ 31 + b : Nat) : ℤ)).toNat = 2 ^ 31 + b
    simp only [BitVec.toNat_ofInt]; omega
  unfold FP.ofBits at hdec ⊢
  rw [decode_fp32_eq] at hdec ⊢
  dsimp only at hdec ⊢
  simp only [hbv1] at hdec
  simp only [hbv2]
  have hm_eq : (2 ^ 31 + b) % 2 ^ 23 = b % 2 ^ 23 := by omega
  have he_eq : (2 ^ 31 + b) / 2 ^ 23 % 2 ^ 8 = b / 2 ^ 23 % 2 ^ 8 := by omega
  have hneg1 : b / 2 ^ 31 ≠ 1 := by omega
  have hneg2 : (2 ^ 31 + b) / 2 ^ 31 = 1 := by omega
  have hw : FloatBits.width .fp32 = 32 := rfl
  have hieee : Spec.Numerics.FloatFormat.fp32.nonFinite = .ieee := rfl
  have hnot_neg1 : (b : ℤ) % 2 ^ 32 ≠ FP.negInf .fp32 := by
    rw [hb32]; change (b : ℤ) ≠ 4286578688; omega
  have hnot_pos1 : (b : ℤ) % 2 ^ 32 ≠ FP.posInf .fp32 := by
    intro hp
    simp only [hw, hieee, hp, and_true, ↓reduceIte] at hdec
    cases hdec
  simp only [hw, hnot_neg1, hnot_pos1, and_false, hneg1, ↓reduceIte] at hdec
  by_cases hnf : b / 2 ^ 23 % 2 ^ 8 = 255
  · simp only [hnf, ↓reduceIte] at hdec; cases hdec
  · have hne_neg : ((2 ^ 31 + b : Nat) : ℤ) % 2 ^ 32 ≠ FP.negInf .fp32 := by
      rw [hfb32]; change ((2 ^ 31 + b : Nat) : ℤ) ≠ 4286578688; omega
    have hne_pos : ((2 ^ 31 + b : Nat) : ℤ) % 2 ^ 32 ≠ FP.posInf .fp32 := by
      rw [hfb32]; change ((2 ^ 31 + b : Nat) : ℤ) ≠ 2139095040; omega
    simp only [hnf, ↓reduceIte] at hdec
    simp only [hw, hne_neg, hne_pos, and_false, he_eq, hm_eq, hneg2, hnf, ↓reduceIte]
    by_cases he0 : b / 2 ^ 23 % 2 ^ 8 = 0
    · simp only [he0, ↓reduceIte, Option.map_some, Option.some.injEq,
        WithBot.coe_inj, WithTop.coe_inj] at hdec ⊢
      rw [← hdec]; ring
    · simp only [he0, ↓reduceIte, Option.map_some, Option.some.injEq,
        WithBot.coe_inj, WithTop.coe_inj] at hdec ⊢
      rw [← hdec]; ring

/-- General `copysign` evaluation via `or.b32 (and.b32 z 2147483648) y`: for ANY nonzero finite
`fp32` real `z` and positive `y > 0` held as either `.num .fp32 y` or a positive bit code
`.int b` (`b < 2^31`, `FP.ofBits .fp32 b = some y`), evaluates to a value `v` whose `FP.ofVal .fp32`
is EXACTLY `some (if z < 0 then -y else y)`. -/
theorem evalVal_copysign_f32_ofVal {env : Var → Option (Val ℝ)} {M₀ : Mem ℝ}
    {zt yt : SymTerm} {vy : Val ℝ} {z y : ℝ}
    (hz_ne : z ≠ 0) (hy_pos : 0 < y)
    (hz : zt.evalVal env M₀ = some (.num .fp32 (z : ExtReal ℝ)))
    (hy : yt.evalVal env M₀ = some vy)
    (hvy : vy = .num .fp32 (y : ExtReal ℝ) ∨
      ∃ b : Nat, vy = .int b ∧ b < 2 ^ 31 ∧ FP.ofBits (𝕜 := ℝ) .fp32 b = some (y : ExtReal ℝ)) :
    ∃ v : Val ℝ,
      (SymTerm.app2 (.ibin .or ⟨.b, .w32⟩)
        (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) zt (.const 2147483648)) yt).evalVal env M₀ = some v ∧
      FP.ofVal .fp32 v = some (((if z < 0 then -y else y : ℝ) : ExtReal ℝ)) := by
  have hsb := evalVal_signBit_f32 hz_ne hz
  rw [evalVal_app2_of hsb hy]
  set sb : ℤ := if z < 0 then 2147483648 else 0
  rcases hvy with rfl | ⟨b, rfl, hb_lt, hb_dec⟩
  · -- `vy = .num .fp32 y`: handle both `FP.toBits = none` (`floatMask`) and `FP.toBits = some`!
    rw [Fn2.evalVal_ibin_or_int_num]
    cases hbits : Val.bits? .w32 (.num .fp32 (y : ExtReal ℝ)) with
    | none =>
      have hlw : laneWidth? (.int sb) (.num .fp32 (y : ExtReal ℝ)) = some .w32 := rfl
      have hfm : floatMask .or .w32 .fp32 (y : ExtReal ℝ) sb =
          some (.num .fp32 (((if z < 0 then -y else y : ℝ) : ExtReal ℝ))) := by
        unfold floatMask signMask
        by_cases hzl : z < 0
        · have hsb_eq : sb = 2147483648 := by simp [sb, hzl]
          simp only [hsb_eq, Width.bits, Nat.reduceSub, Int.reducePow, Int.reduceMod,
            OfNat.ofNat_ne_zero, ↓reduceIte, ExtReal.toReal?_coe, abs_of_pos hy_pos, hzl]
        · have hsb_eq : sb = 0 := by simp [sb, hzl]
          simp only [hsb_eq, Width.bits, Int.reducePow, Int.zero_emod, ↓reduceIte, hzl]
      have hlb : laneBin .or .w32 (.int sb) (.num .fp32 (y : ExtReal ℝ)) =
          some (.num .fp32 (((if z < 0 then -y else y : ℝ) : ExtReal ℝ))) := by
        simp only [laneBin, hlw, Val.lanes, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
          List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, laneLogic, hfm,
          Option.pure_def, Val.ofLanes]
      exact ⟨.num .fp32 (((if z < 0 then -y else y : ℝ) : ExtReal ℝ)), hlb, by simp [FP.ofVal]⟩
    | some by_bits =>
      obtain ⟨c, hdec, rfl⟩ := val_bits_fp32_some hbits
      have hlt32 : c.toNat < 2 ^ 32 := c.isLt
      have hclt : c.toNat < 2 ^ 31 := by
        have hdec' := hdec
        rw [decode_fp32_eq] at hdec'
        dsimp only at hdec'
        by_contra hge
        have hneg : c.toNat / 2 ^ 31 = 1 := by omega
        simp only [hneg, ↓reduceIte] at hdec'
        by_cases hnf : c.toNat / 2 ^ 23 % 2 ^ 8 = 255
        · simp only [hnf, ↓reduceIte] at hdec'; cases hdec'
        · simp only [hnf, ↓reduceIte] at hdec'
          by_cases he0 : c.toNat / 2 ^ 23 % 2 ^ 8 = 0
          · simp only [he0, ↓reduceIte, Option.some.injEq] at hdec'
            have hm_nn : (0 : ℝ) ≤ (c.toNat % 2 ^ 23 : ℕ) := Nat.cast_nonneg _
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((-126 : ℤ) - 23) := zpow_pos (by norm_num) _
            have hprod_nn : (0 : ℝ) ≤ (c.toNat % 2 ^ 23 : ℕ) * (2 : ℝ) ^ ((-126 : ℤ) - 23) :=
              mul_nonneg hm_nn hpow_pos.le
            linarith
          · simp only [he0, ↓reduceIte, Option.some.injEq] at hdec'
            have hm_pos : (0 : ℝ) < (2 : ℝ) ^ 23 + (c.toNat % 2 ^ 23 : ℕ) :=
              add_pos_of_pos_of_nonneg (pow_pos (by norm_num) 23) (Nat.cast_nonneg _)
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (((c.toNat / 2 ^ 23 % 2 ^ 8 : ℕ) : ℤ) - 127 - 23) :=
              zpow_pos (by norm_num) _
            have hprod_pos : (0 : ℝ) < ((2 : ℝ) ^ 23 + (c.toNat % 2 ^ 23 : ℕ)) *
                (2 : ℝ) ^ (((c.toNat / 2 ^ 23 % 2 ^ 8 : ℕ) : ℤ) - 127 - 23) :=
              mul_pos hm_pos hpow_pos
            linarith
      have hc_ofBits : FP.ofBits (𝕜 := ℝ) .fp32 c.toNat = some (y : ExtReal ℝ) := by
        have hbv : BitVec.ofInt (FloatBits.width .fp32) (c.toNat : ℤ) = c := by
          apply BitVec.eq_of_toNat_eq
          have hw : FloatBits.width .fp32 = 32 := rfl
          simp only [BitVec.toNat_ofInt, hw]
          have : (c.toNat : ℤ) % 2 ^ 32 = c.toNat := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
          omega
        unfold FP.ofBits
        have hw : FloatBits.width .fp32 = 32 := rfl
        have hne_neg : (c.toNat : ℤ) % 2 ^ 32 ≠ FP.negInf .fp32 := by
          have : (c.toNat : ℤ) % 2 ^ 32 = c.toNat := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
          rw [this]; change (c.toNat : ℤ) ≠ 4286578688; omega
        have hne_pos : (c.toNat : ℤ) % 2 ^ 32 ≠ FP.posInf .fp32 := by
          intro heq
          have : (c.toNat : ℤ) % 2 ^ 32 = c.toNat := Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
          rw [this] at heq; change (c.toNat : ℤ) = 2139095040 at heq
          have hc_eq : c.toNat = 2139095040 := by omega
          rw [decode_fp32_eq] at hdec
          have h255 : 2139095040 / 2 ^ 23 % 2 ^ 8 = 255 := by decide
          dsimp only at hdec
          simp only [hc_eq, h255, ↓reduceIte] at hdec
          cases hdec
        simp only [hw, hne_neg, hne_pos, and_false, ↓reduceIte]
        rw [hbv, hdec]
        rfl
      have hmod_c : (c.toNat : ℤ) % 4294967296 = c.toNat := by omega
      have h231_nat : Int.toNat (2147483648 : ℤ) = 2147483648 := rfl
      simp only [ITy.read, IBin.eval, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
        Int.reducePow, hmod_c, Int.toNat_natCast, Option.map_some]
      by_cases hzl : z < 0
      · have hsb_eq : sb = 2147483648 := by simp [sb, hzl]
        have hor_eq := nat_or_two_pow_31 hclt
        have hm2 : ((2 ^ 31 + c.toNat : Nat) : ℤ) % 4294967296 = (2 ^ 31 + c.toNat : Nat) := by omega
        simp only [hsb_eq, Int.reduceMod, h231_nat, hor_eq, hm2, hzl, ↓reduceIte]
        exact ⟨_, rfl, fp_ofBits_flipSign_pos hclt hc_ofBits⟩
      · have hsb_eq : sb = 0 := by simp [sb, hzl]
        simp only [hsb_eq, Int.zero_emod, Int.toNat_zero, Nat.zero_or, hmod_c, hzl, ↓reduceIte]
        exact ⟨_, rfl, hc_ofBits⟩
  · -- `vy = .int b` with `b < 2^31`
    rw [Fn2.evalVal_ibin_int_int]
    have hmod_b : (b : ℤ) % 4294967296 = b := by omega
    have h231_nat : Int.toNat (2147483648 : ℤ) = 2147483648 := rfl
    simp only [IBin.eval, ITy.read, bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
      Int.reducePow, hmod_b, Int.toNat_natCast, Option.map_some]
    by_cases hzl : z < 0
    · have hsb_eq : sb = 2147483648 := by simp [sb, hzl]
      have hor_eq := nat_or_two_pow_31 hb_lt
      have hm2 : ((2 ^ 31 + b : Nat) : ℤ) % 4294967296 = (2 ^ 31 + b : Nat) := by omega
      simp only [hsb_eq, Int.reduceMod, h231_nat, hor_eq, hm2, hzl, ↓reduceIte]
      exact ⟨_, rfl, fp_ofBits_flipSign_pos hb_lt hb_dec⟩
    · have hsb_eq : sb = 0 := by simp [sb, hzl]
      simp only [hsb_eq, Int.zero_emod, Int.toNat_zero, Nat.zero_or, hmod_b, hzl, ↓reduceIte]
      exact ⟨_, rfl, hb_dec⟩

/-- General reflective checker for terms that unconditionally evaluate to a finite `fp32`-decodable
value given a list of packed `bf16x2` global-read addresses `readAddrs`. -/
def isEvalFiniteF32 (ntid : Nat) (readAddrs : List SymTerm) : SymTerm → Bool
  | .const z => isFiniteF32Bits z
  | .app1 (.cvtData none m (.flt .f32) (.flt .bf16) .w32 .w16)
      (.app1 l (.app1 (.initCell .w32) a)) =>
    !m.sat && (l == .lo .b32 || l == .hi .b32) &&
    readAddrs.any (fun a_ev => symTermEquivCheck ntid a a_ev)
  | .app1 (.fun1 op _ .f32) a =>
    (op == .neg || op == .abs || op == .exp || op == .ex2 || op == .tanh) &&
    isEvalFiniteF32 ntid readAddrs a
  | .app2 (.fbin op m .f32) a b =>
    !m.sat && (op == .add || op == .sub || op == .mul) &&
    isEvalFiniteF32 ntid readAddrs a && isEvalFiniteF32 ntid readAddrs b
  | .app3 (.ffma m .f32) a b c =>
    !m.sat &&
    isEvalFiniteF32 ntid readAddrs a &&
    isEvalFiniteF32 ntid readAddrs b &&
    isEvalFiniteF32 ntid readAddrs c
  | _ => false

theorem evalVal_finiteF32_of_check
    {L : Launch ℝ} {ntid : Nat} {M₀ : Mem ℝ} (c : Fin L.nctaid.size) (i : Fin ntid)
    {readAddrs : List SymTerm}
    (hreads : ∀ a_ev ∈ readAddrs, ∃ (a_r : Nat) (x₀ x₁ : ℝ),
      a_ev.evalVal (gridEnvV L ntid c i) M₀ = some (.int a_r) ∧
      M₀.load a_r .w32 = some (.pair (.num .bf16 (x₀ : ExtReal ℝ)) (.num .bf16 (x₁ : ExtReal ℝ)))) :
    ∀ {t : SymTerm}, isEvalFiniteF32 ntid readAddrs t = true →
      ∃ (v : Val ℝ) (r : ℝ),
        t.evalVal (gridEnvV L ntid c i) M₀ = some v ∧
        FP.ofVal .fp32 v = some (r : ExtReal ℝ) := by
  intro t
  induction t with
  | const z =>
    intro h
    obtain ⟨r, hr⟩ := fp_ofBits_finite_of_check h
    exact ⟨.int z, r, rfl, hr⟩
  | var _ => intro h; simp [isEvalFiniteF32] at h
  | unknown => intro h; simp [isEvalFiniteF32] at h
  | app1 f a iha =>
    intro h
    cases f with
    | cvtData rnd m dt st dw sw =>
      cases rnd <;> cases dt <;> cases st <;> cases dw <;> cases sw <;>
        try simp [isEvalFiniteF32] at h
      rename_i fdt fst
      cases fdt <;> cases fst <;> try simp [isEvalFiniteF32] at h
      cases a with
      | app1 l inner =>
        cases inner with
        | app1 fi a_t =>
          cases fi with
          | initCell w =>
            cases w <;> try (simp [isEvalFiniteF32] at h; done)
            simp only [isEvalFiniteF32, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
              beq_iff_eq, List.any_eq_true] at h
            obtain ⟨⟨hm, hl⟩, a_ev, ha_mem, ha_eq⟩ := h
            obtain ⟨a_r, x₀, x₁, ha_addr, ha_load⟩ := hreads a_ev ha_mem
            have hcell : (SymTerm.app1 (.initCell .w32) a_t).evalVal (gridEnvV L ntid c i) M₀ =
                some (.pair (.num .bf16 (x₀ : ExtReal ℝ)) (.num .bf16 (x₁ : ExtReal ℝ))) := by
              simp only [SymTerm.evalVal, Option.bind_eq_bind, symTermEquivCheck_sound c i ha_eq,
                ha_addr, Option.bind_some, Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte,
                Int.toNat_natCast, ha_load]
            rcases hl with rfl | rfl
            · have hlo := evalVal_lo_b32_pair hcell
              exact ⟨_, x₀, evalVal_cvtData_bf16_to_f32 hm hlo, by simp [FP.ofVal]⟩
            · have hhi := evalVal_hi_b32_pair hcell
              exact ⟨_, x₁, evalVal_cvtData_bf16_to_f32 hm hhi, by simp [FP.ofVal]⟩
          | _ => simp [isEvalFiniteF32] at h
        | _ => simp [isEvalFiniteF32] at h
      | _ => simp [isEvalFiniteF32] at h
    | fun1 op m ty =>
      cases ty <;> try (simp [isEvalFiniteF32] at h; done)
      simp only [isEvalFiniteF32, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨hop, ha⟩ := h
      obtain ⟨va, r, hva, hfa⟩ := iha ha
      have hev := evalVal_fun1_f32_ofVal (op := op) (m := m) hva hfa
      rcases hop with (((rfl | rfl) | rfl) | rfl) | rfl
      · exact ⟨_, -r, by simpa [FP.un, FP.neg] using hev, by simp [FP.ofVal]⟩
      · exact ⟨_, |r|, by simpa [FP.un] using hev, by simp [FP.ofVal]⟩
      · exact ⟨_, Real.exp r, by simpa [FP.un, Spec.Transcendental.exp] using hev, by simp [FP.ofVal]⟩
      · exact ⟨_, Real.exp (r * Real.log 2),
          by simpa [FP.un, Spec.Transcendental.exp, Spec.Transcendental.log] using hev, by simp [FP.ofVal]⟩
      · exact ⟨_, Real.tanh r, by simpa [FP.un, Spec.Transcendental.tanh] using hev, by simp [FP.ofVal]⟩
    | _ => simp [isEvalFiniteF32] at h
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | fbin op m ty =>
      cases ty <;> try (simp [isEvalFiniteF32] at h; done)
      simp only [isEvalFiniteF32, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hm, hop⟩, ha⟩, hb⟩ := h
      obtain ⟨va, r₁, hva, hfa⟩ := iha ha
      obtain ⟨vb, r₂, hvb, hfb⟩ := ihb hb
      rcases hop with (rfl | rfl) | rfl
      · exact ⟨_, r₁ + r₂, evalVal_fbin_f32_add_ofVal hm hva hfa hvb hfb, by simp [FP.ofVal]⟩
      · exact ⟨_, r₁ - r₂, evalVal_fbin_f32_sub_ofVal hm hva hfa hvb hfb, by simp [FP.ofVal]⟩
      · exact ⟨_, r₁ * r₂, evalVal_fbin_f32_mul_ofVal hm hva hfa hvb hfb, by simp [FP.ofVal]⟩
    | _ => simp [isEvalFiniteF32] at h
  | app3 f a b d iha ihb ihd =>
    intro h
    cases f with
    | ffma m ty =>
      cases ty <;> try (simp [isEvalFiniteF32] at h; done)
      simp only [isEvalFiniteF32, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hm, ha⟩, hb⟩, hd⟩ := h
      obtain ⟨va, r₁, hva, hfa⟩ := iha ha
      obtain ⟨vb, r₂, hvb, hfb⟩ := ihb hb
      obtain ⟨vd, r₃, hvd, hfd⟩ := ihd hd
      exact ⟨_, r₁ * r₂ + r₃, evalVal_ffma_f32_ofVal hm hva hfa hvb hfb hvd hfd, by simp [FP.ofVal]⟩
    | _ => simp [isEvalFiniteF32] at h

/-- General reflective checker for a list of `iteGuards`: verifies that every guard is a scalar
`fsetp` comparison over finite `f32` terms backed by `readAddrs`. -/
def iteGuardsFiniteF32Check (ntid : Nat) (readAddrs : List SymTerm) (gs : List SymTerm) : Bool :=
  gs.all fun g =>
    match g with
    | .app2 (.fsetp _ _ .f32 false) a b =>
      isEvalFiniteF32 ntid readAddrs a && isEvalFiniteF32 ntid readAddrs b
    | _ => false

theorem iteGuards_sound_of_finiteF32Check
    {L : Launch ℝ} {ntid : Nat} {M₀ : Mem ℝ} {readAddrs : List SymTerm} {gs : List SymTerm}
    (hchk : iteGuardsFiniteF32Check ntid readAddrs gs = true)
    (hreads : ∀ (c : Fin L.nctaid.size) (i : Fin ntid), ∀ a_ev ∈ readAddrs,
      ∃ (a_r : Nat) (x₀ x₁ : ℝ),
        a_ev.evalVal (gridEnvV L ntid c i) M₀ = some (.int a_r) ∧
        M₀.load a_r .w32 = some (.pair (.num .bf16 (x₀ : ExtReal ℝ)) (.num .bf16 (x₁ : ExtReal ℝ)))) :
    ∀ (c : Fin L.nctaid.size) (i : Fin ntid), ∀ g ∈ gs,
      ∃ b : Bool, g.evalVal (gridEnvV L ntid c i) M₀ = some (.int (if b then 1 else 0)) := by
  intro c i g hg
  have h1 := (List.all_eq_true.mp hchk) g hg
  cases g with
  | app2 f a b =>
    cases f with
    | fsetp cmp u ty hi =>
      cases ty <;> cases hi <;> try (simp at h1; done)
      simp only [Bool.and_eq_true] at h1
      obtain ⟨va, r₁, hva, hfa⟩ := evalVal_finiteF32_of_check c i (hreads c i) h1.1
      obtain ⟨vb, r₂, hvb, hfb⟩ := evalVal_finiteF32_of_check c i (hreads c i) h1.2
      exact ⟨cmp.eval (r₁ : ExtReal ℝ) (r₂ : ExtReal ℝ),
        evalVal_fsetp_f32_ofVal hva hfa hvb hfb⟩
    | _ => simp at h1
  | _ => simp at h1

/-! ## 7. General Reflective `__nv_tanhf` and `gelu_tanh`-Mul (`bf16x2`) Value Bridge -/

/-- General reflective checker for compiled PTX `__nv_tanhf(z_term)`: verifies that `t` computes
the exact piecewise polynomial / `ex2`+`rcp` / saturation + sign-restoration formula on `z_term`.
Reusable across any kernel calling `__nv_tanhf` (GeGLU, DyT, etc.). -/
def nvTanhfMatchesCheck (ntid : Nat) (z_term t : SymTerm) : Bool :=
  let eqZ (x : SymTerm) : Bool := symTermEquivCheck ntid x z_term
  let isZSq (x : SymTerm) : Bool :=
    match x with
    | .app2 (.fbin .mul m .f32) a b => !m.sat && eqZ a && eqZ b
    | _ => false
  let isAbsZ (x : SymTerm) : Bool :=
    match x with
    | .app1 (.fun1 .abs _ .f32) a => eqZ a
    | _ => false
  match t with
  | .app3 .selp
      (.app2 (.fsetp .lt _ .f32 false) abs1 (.const 1058642330))
      (.app3 (.ffma m5 .f32)
        (.app3 (.ffma m4 .f32)
          (.app3 (.ffma m3 .f32)
            (.app3 (.ffma m2 .f32)
              (.app3 (.ffma m1 .f32) (.const 1015083138) s1 (.const 3176545454))
              s2 (.const 1040734529))
            s3 (.const 3198855661))
          s4 (.const 0))
        z1 z2)
      (.app2 (.ibin .or ⟨.b, .w32⟩)
        (.app2 (.ibin .and ⟨.b, .w32⟩) z3 (.const 2147483648))
        (.app3 .selp
          (.app2 (.fsetp .ge _ .f32 false) abs2 (.const 1091579060))
          (.const 1065353216)
          (.app3 (.ffma m6 .f32)
            (.app1 (.fun1 .rcp _ .f32)
              (.app2 (.fbin .add m7 .f32)
                (.app1 (.fun1 .ex2 _ .f32)
                  (.app2 (.fbin .mul m8 .f32) abs3 (.const 1077455419)))
                (.const 1065353216)))
            (.const 3221225472) (.const 1065353216)))) =>
    !m1.sat && !m2.sat && !m3.sat && !m4.sat && !m5.sat && !m6.sat && !m7.sat && !m8.sat &&
    isAbsZ abs1 && isAbsZ abs2 && isAbsZ abs3 &&
    isZSq s1 && isZSq s2 && isZSq s3 && isZSq s4 &&
    eqZ z1 && eqZ z2 && eqZ z3
  | _ => false

theorem evalVal_nvTanhf_ofVal
    {L : Launch ℝ} {ntid : Nat} {M₀ : Mem ℝ} (c : Fin L.nctaid.size) (i : Fin ntid)
    {z_term t : SymTerm} {z : ℝ}
    (hchk : nvTanhfMatchesCheck ntid z_term t = true)
    (hz : z_term.evalVal (gridEnvV L ntid c i) M₀ = some (.num .fp32 (z : ExtReal ℝ))) :
    ∃ v : Val ℝ,
      t.evalVal (gridEnvV L ntid c i) M₀ = some v ∧
      FP.ofVal .fp32 v = some ((nvTanhfReal z : ℝ) : ExtReal ℝ) := by
  unfold nvTanhfMatchesCheck at hchk
  dsimp only at hchk
  split at hchk
  · rename_i u1 abs1 m5 m4 m3 m2 m1 s1 s2 s3 s4 z1 z2 z3 u2 abs2 m6 m_rcp m7 m_ex2 m8 abs3
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩, hm5⟩, hm6⟩, hm7⟩, hm8⟩,
      habs1⟩, habs2⟩, habs3⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hz1⟩, hz2⟩, hz3⟩ := hchk
    have hev_z : ∀ zt : SymTerm, symTermEquivCheck ntid zt z_term = true →
        zt.evalVal (gridEnvV L ntid c i) M₀ = some (.num .fp32 (z : ExtReal ℝ)) :=
      fun zt h => (symTermEquivCheck_sound c i h).trans hz
    have hev_abs : ∀ at_ : SymTerm, (match at_ with | .app1 (.fun1 .abs _ .f32) a => symTermEquivCheck ntid a z_term | _ => false) = true →
        at_.evalVal (gridEnvV L ntid c i) M₀ = some (.num .fp32 ((|z| : ℝ) : ExtReal ℝ)) := by
      intro at_ ha
      cases at_ with
      | app1 f a =>
        cases f with
        | fun1 op m ty =>
          cases op <;> cases ty <;> try (simp at ha; done)
          exact evalVal_fun1_f32_abs (hev_z a ha) (by simp [FP.ofVal])
        | _ => simp at ha
      | _ => simp at ha
    have hev_sq : ∀ st : SymTerm, (match st with | .app2 (.fbin .mul m .f32) a b => !m.sat && symTermEquivCheck ntid a z_term && symTermEquivCheck ntid b z_term | _ => false) = true →
        st.evalVal (gridEnvV L ntid c i) M₀ = some (.num .fp32 ((z * z : ℝ) : ExtReal ℝ)) := by
      intro st hs
      cases st with
      | app2 f a b =>
        cases f with
        | fbin op m ty =>
          cases op <;> cases ty <;> try (simp at hs; done)
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
          exact evalVal_fbin_f32_mul hs.1.1 (hev_z a hs.1.2) (hev_z b hs.2)
        | _ => simp at hs
      | _ => simp at hs
    have hconst : ∀ z_c : ℤ, (SymTerm.const z_c).evalVal (gridEnvV L ntid c i) M₀ = some (.int z_c) := fun _ => rfl
    have hcond1 : (SymTerm.app2 (.fsetp .lt u1 .f32 false) abs1 (.const 1058642330)).evalVal (gridEnvV L ntid c i) M₀ =
        some (.int (if |z| < 10066330 / (2 ^ 24 : ℝ) then 1 else 0)) := by
      have h := evalVal_fsetp_f32_ofVal (cmp := .lt) (u := u1)
        (hev_abs abs1 habs1) (FP.ofVal_num_self .fp32 ((|z| : ℝ) : ExtReal ℝ))
        (hconst 1058642330) fp_ofBits_tanhThrPoly_real
      have hcmp : Cmp.eval .lt ((|z| : ℝ) : ExtReal ℝ) ((10066330 / (2 ^ 24 : ℝ) : ℝ) : ExtReal ℝ) =
          decide (|z| < 10066330 / (2 ^ 24 : ℝ)) := by
        simp [Cmp.eval, WithBot.coe_lt_coe, WithTop.coe_lt_coe]
      simpa [hcmp] using h
    unfold nvTanhfReal
    have hselp_outer : ∀ (a b : SymTerm),
        (SymTerm.app3 .selp (SymTerm.app2 (.fsetp .lt u1 .f32 false) abs1 (.const 1058642330)) a b).evalVal
          (gridEnvV L ntid c i) M₀ =
        if |z| < 10066330 / (2 ^ 24 : ℝ) then a.evalVal (gridEnvV L ntid c i) M₀
        else b.evalVal (gridEnvV L ntid c i) M₀ := by
      intro a b
      conv_lhs => unfold SymTerm.evalVal
      simp only [Option.bind_eq_bind, hcond1, Option.bind_some]
      by_cases hc : |z| < 10066330 / (2 ^ 24 : ℝ) <;> simp [hc]
    rw [hselp_outer]
    by_cases hpoly : |z| < 10066330 / (2 ^ 24 : ℝ)
    · simp only [hpoly, ↓reduceIte]
      have hf1 := evalVal_ffma_f32_ofVal hm1 (hconst 1015083138) fp_ofBits_tanhC9_real
        (hev_sq s1 hs1) (FP.ofVal_num_self .fp32 _) (hconst 3176545454) fp_ofBits_tanhC7_real
      have hf2 := evalVal_ffma_f32_ofVal hm2 hf1 (FP.ofVal_num_self .fp32 _)
        (hev_sq s2 hs2) (FP.ofVal_num_self .fp32 _) (hconst 1040734529) fp_ofBits_tanhC5_real
      have hf3 := evalVal_ffma_f32_ofVal hm3 hf2 (FP.ofVal_num_self .fp32 _)
        (hev_sq s3 hs3) (FP.ofVal_num_self .fp32 _) (hconst 3198855661) fp_ofBits_tanhC3_real
      have hf4 := evalVal_ffma_f32_ofVal hm4 hf3 (FP.ofVal_num_self .fp32 _)
        (hev_sq s4 hs4) (FP.ofVal_num_self .fp32 _) (hconst 0) fp_ofBits_zero_real
      have hf5 := evalVal_ffma_f32_ofVal hm5 hf4 (FP.ofVal_num_self .fp32 _)
        (hev_z z1 hz1) (FP.ofVal_num_self .fp32 _) (hev_z z2 hz2) (FP.ofVal_num_self .fp32 _)
      exact ⟨_, hf5, by simp [FP.ofVal, nvTanhfPoly]⟩
    · simp only [hpoly, ↓reduceIte]
      have hz_ne : z ≠ 0 := by intro h0; subst h0; simp [abs_zero] at hpoly
      have hcond2 : (SymTerm.app2 (.fsetp .ge u2 .f32 false) abs2 (.const 1091579060)).evalVal (gridEnvV L ntid c i) M₀ =
          some (.int (if (9448628 / (2 ^ 20 : ℝ)) ≤ |z| then 1 else 0)) := by
        have h := evalVal_fsetp_f32_ofVal (cmp := .ge) (u := u2)
          (hev_abs abs2 habs2) (FP.ofVal_num_self .fp32 ((|z| : ℝ) : ExtReal ℝ))
          (hconst 1091579060) fp_ofBits_tanhThrSat_real
        have hcmp : Cmp.eval .ge ((|z| : ℝ) : ExtReal ℝ) ((9448628 / (2 ^ 20 : ℝ) : ℝ) : ExtReal ℝ) =
            decide ((9448628 / (2 ^ 20 : ℝ)) ≤ |z|) := by
          simp [Cmp.eval, WithBot.coe_le_coe, WithTop.coe_le_coe]
        simpa [hcmp] using h
      by_cases hsat : (9448628 / (2 ^ 20 : ℝ)) ≤ |z|
      · simp only [hsat, ↓reduceIte]
        have hinner : (SymTerm.app3 .selp
            (.app2 (.fsetp .ge u2 .f32 false) abs2 (.const 1091579060)) (.const 1065353216)
            (.app3 (.ffma m6 .f32)
              (.app1 (.fun1 .rcp m_rcp .f32)
                (.app2 (.fbin .add m7 .f32)
                  (.app1 (.fun1 .ex2 m_ex2 .f32)
                    (.app2 (.fbin .mul m8 .f32) abs3 (.const 1077455419)))
                  (.const 1065353216)))
              (.const 3221225472) (.const 1065353216))).evalVal (gridEnvV L ntid c i) M₀ =
            some (.int 1065353216) := by
          conv_lhs => unfold SymTerm.evalVal
          simp only [Option.bind_eq_bind, hcond2, hsat, ↓reduceIte, Option.bind_some]
          rfl
        exact evalVal_copysign_f32_ofVal hz_ne (by norm_num : (0 : ℝ) < 1) (hev_z z3 hz3) hinner
          (Or.inr ⟨1065353216, rfl, by decide, fp_ofBits_one_real⟩)
      · simp only [hsat, ↓reduceIte]
        set y : ℝ := (Real.exp (|z| * (12102203 / (2 ^ 22 : ℝ)) * Real.log 2) + 1)⁻¹ * (-2) + 1
        have harg_pos : 0 < |z| * (12102203 / (2 ^ 22 : ℝ)) * Real.log 2 := by
          have habs_pos : 0 < |z| := abs_pos.mpr hz_ne
          have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        have hexp_gt1 : 1 < Real.exp (|z| * (12102203 / (2 ^ 22 : ℝ)) * Real.log 2) :=
          Real.one_lt_exp_iff.mpr harg_pos
        have hden_ne : Real.exp (|z| * (12102203 / (2 ^ 22 : ℝ)) * Real.log 2) + 1 ≠ 0 := by linarith
        have hy_pos : 0 < y := by
          dsimp only [y]
          have hinv_lt : (Real.exp (|z| * (12102203 / (2 ^ 22 : ℝ)) * Real.log 2) + 1)⁻¹ < 1 / 2 := by
            rw [inv_lt_comm₀ (by linarith) (by norm_num)]
            norm_num; linarith
          linarith
        have hmul := evalVal_fbin_f32_mul_ofVal hm8 (hev_abs abs3 habs3) (FP.ofVal_num_self .fp32 _)
          (hconst 1077455419) fp_ofBits_twoLog2e_real
        have hex2 := evalVal_fun1_f32_ex2 (m := m_ex2) hmul
        have hadd := evalVal_fbin_f32_add_one hm7 hex2
        have hrcp := evalVal_fun1_f32_rcp (m := m_rcp) hden_ne hadd (FP.ofVal_num_self .fp32 _)
        have hfma := evalVal_ffma_f32_ofVal hm6 hrcp (FP.ofVal_num_self .fp32 _)
          (hconst 3221225472) fp_ofBits_neg2_real (hconst 1065353216) fp_ofBits_one_real
        have hinner : (SymTerm.app3 .selp
            (.app2 (.fsetp .ge u2 .f32 false) abs2 (.const 1091579060)) (.const 1065353216)
            (.app3 (.ffma m6 .f32)
              (.app1 (.fun1 .rcp m_rcp .f32)
                (.app2 (.fbin .add m7 .f32)
                  (.app1 (.fun1 .ex2 m_ex2 .f32)
                    (.app2 (.fbin .mul m8 .f32) abs3 (.const 1077455419)))
                  (.const 1065353216)))
              (.const 3221225472) (.const 1065353216))).evalVal (gridEnvV L ntid c i) M₀ =
            some (.num .fp32 (y : ExtReal ℝ)) := by
          conv_lhs => unfold SymTerm.evalVal
          simp only [Option.bind_eq_bind, hcond2, hsat, ↓reduceIte, Option.bind_some]
          exact hfma
        exact evalVal_copysign_f32_ofVal hz_ne hy_pos (hev_z z3 hz3) hinner (Or.inl rfl)
  · simp at hchk

/-- Check that `t` computes `gelu_tanh_lane(a_lane)` via compiled PTX `__nv_tanhf` for a packed
`bf16` lane (`laneFn` = `.lo .b32` or `.hi .b32`). -/
def geluTanhLaneMatchesCheck (ntid : Nat) (laneFn : Fn1) (a_addr_ev t : SymTerm) : Bool :=
  let isALane (x : SymTerm) : Bool :=
    match x with
    | .app1 (.cvtData none m (.flt .f32) (.flt .bf16) .w32 .w16)
        (.app1 l (.app1 (.initCell .w32) a)) =>
      !m.sat && l == laneFn && symTermEquivCheck ntid a a_addr_ev
    | _ => false
  let isZTerm (x : SymTerm) : Bool :=
    match x with
    | .app2 (.fbin .mul m1 .f32)
        (.app3 (.ffma m2 .f32)
          (.app2 (.fbin .mul m3 .f32) (.app2 (.fbin .mul m4 .f32) a1 a2) a3)
          (.const 1027024659) a4)
        (.const 1061962282) =>
      !m1.sat && !m2.sat && !m3.sat && !m4.sat &&
      isALane a1 && isALane a2 && isALane a3 && isALane a4
    | _ => false
  match t with
  | .app2 (.fbin .mul m1 .f32)
      (.app2 (.fbin .mul m2 .f32) a0 (.const 1056964608))
      (.app2 (.fbin .add m3 .f32) tanh_t (.const 1065353216)) =>
    match tanh_t with
    | .app3 .selp (.app2 (.fsetp .lt _ .f32 _) (.app1 (.fun1 .abs _ .f32) z_term) (.const 1058642330)) _ _ =>
      !m1.sat && !m2.sat && !m3.sat &&
      isALane a0 && isZTerm z_term && nvTanhfMatchesCheck ntid z_term tanh_t
    | _ => false
  | _ => false

/-- Check that `t_conc` is the compiled `bf16x2` GeGLU term `b * cvtPack(gelu_tanh(hi(a)), gelu_tanh(lo(a)))`. -/
def geluTanhMulBf16x2MatchesCheck (ntid : Nat) (b_addr_ev a_addr_ev t_conc : SymTerm) : Bool :=
  match t_conc with
  | .app2 (.fbin .mul m_c .bf16x2) (.app1 (.initCell .w32) b_c) (.app2 (.cvtPack .bf16x2) hi_c lo_c) =>
    !m_c.sat &&
    symTermEquivCheck ntid b_c b_addr_ev &&
    geluTanhLaneMatchesCheck ntid (.hi .b32) a_addr_ev hi_c &&
    geluTanhLaneMatchesCheck ntid (.lo .b32) a_addr_ev lo_c
  | _ => false

private theorem evalVal_geluTanhLane
    {L : Launch ℝ} {ntid : Nat} {M₀ : Mem ℝ} (c : Fin L.nctaid.size) (i : Fin ntid)
    {laneFn : Fn1} {a_addr_ev t : SymTerm} {a_r : Nat} {a₀ a₁ : ℝ}
    (hchk : geluTanhLaneMatchesCheck ntid laneFn a_addr_ev t = true)
    (ha_addr : a_addr_ev.evalVal (gridEnvV L ntid c i) M₀ = some (.int a_r))
    (ha_load : M₀.load a_r .w32 = some (.pair (.num .bf16 (a₀ : ExtReal ℝ)) (.num .bf16 (a₁ : ExtReal ℝ))))
    (hlane : laneFn = .lo .b32 ∨ laneFn = .hi .b32) :
    let a_l := if laneFn = .lo .b32 then a₀ else a₁
    let z_p := (a_l * a_l * a_l * (12003091 / (2 ^ 28 : ℝ)) + a_l) * (13386282 / (2 ^ 24 : ℝ))
    t.evalVal (gridEnvV L ntid c i) M₀ =
      some (.num .fp32 (((a_l * (1 / 2)) * (nvTanhfReal z_p + 1) : ℝ) : ExtReal ℝ)) := by
  unfold geluTanhLaneMatchesCheck at hchk
  dsimp only at hchk
  split at hchk
  · rename_i m1 m2 a0 m3 tanh_t
    split at hchk
    · rename_i u1 ftz1 m_abs z_term b1 b2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, ha0⟩, hz_chk⟩, htanh_chk⟩ := hchk
      set a_l := if laneFn = .lo .b32 then a₀ else a₁
      have hev_a : ∀ x : SymTerm, (match x with
          | .app1 (.cvtData none m (.flt .f32) (.flt .bf16) .w32 .w16)
              (.app1 l (.app1 (.initCell .w32) a)) =>
            !m.sat && l == laneFn && symTermEquivCheck ntid a a_addr_ev
          | _ => false) = true →
          x.evalVal (gridEnvV L ntid c i) M₀ = some (.num .fp32 (a_l : ExtReal ℝ)) := by
        intro x hx
        split at hx
        · rename_i mx lx ax
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hx
          obtain ⟨⟨hmx, rfl⟩, hax⟩ := hx
          have hcell : (SymTerm.app1 (.initCell .w32) ax).evalVal (gridEnvV L ntid c i) M₀ =
              some (.pair (.num .bf16 (a₀ : ExtReal ℝ)) (.num .bf16 (a₁ : ExtReal ℝ))) := by
            simp only [SymTerm.evalVal, Option.bind_eq_bind, symTermEquivCheck_sound c i hax,
              ha_addr, Option.bind_some, Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte,
              Int.toNat_natCast, ha_load]
          have hln : (SymTerm.app1 lx (.app1 (.initCell .w32) ax)).evalVal (gridEnvV L ntid c i) M₀ =
              some (.num .bf16 (a_l : ExtReal ℝ)) := by
            rcases hlane with rfl | rfl
            · dsimp only [a_l]; simp only [↓reduceIte]; exact evalVal_lo_b32_pair hcell
            · dsimp only [a_l]; simp only [reduceCtorEq, ↓reduceIte]; exact evalVal_hi_b32_pair hcell
          exact evalVal_cvtData_bf16_to_f32 hmx hln
        · simp at hx
      have hconst : ∀ z_c : ℤ, (SymTerm.const z_c).evalVal (gridEnvV L ntid c i) M₀ = some (.int z_c) := fun _ => rfl
      have hz_ev : z_term.evalVal (gridEnvV L ntid c i) M₀ =
          some (.num .fp32 (((a_l * a_l * a_l * (12003091 / (2 ^ 28 : ℝ)) + a_l) *
            (13386282 / (2 ^ 24 : ℝ)) : ℝ) : ExtReal ℝ)) := by
        split at hz_chk
        · rename_i mz1 mz2 mz3 mz4 a1 a2 a3 a4
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz_chk
          obtain ⟨⟨⟨⟨⟨⟨⟨hmz1, hmz2⟩, hmz3⟩, hmz4⟩, ha1⟩, ha2⟩, ha3⟩, ha4⟩ := hz_chk
          have hm12 := evalVal_fbin_f32_mul hmz4 (hev_a a1 ha1) (hev_a a2 ha2)
          have hm123 := evalVal_fbin_f32_mul hmz3 hm12 (hev_a a3 ha3)
          have hfma := evalVal_ffma_f32_ofVal hmz2 hm123 (FP.ofVal_num_self .fp32 _)
            (hconst 1027024659) fp_ofBits_geluC1_real (hev_a a4 ha4) (FP.ofVal_num_self .fp32 _)
          exact evalVal_fbin_f32_mul_ofVal hmz1 hfma (FP.ofVal_num_self .fp32 _)
            (hconst 1061962282) fp_ofBits_geluC2_real
        · simp at hz_chk
      obtain ⟨vt, hvt, hfvt⟩ := evalVal_nvTanhf_ofVal c i htanh_chk hz_ev
      have hhalf := evalVal_fbin_f32_mul_ofVal hm2 (hev_a a0 ha0) (FP.ofVal_num_self .fp32 _)
        (hconst 1056964608) fp_ofBits_half_real
      have hadd := evalVal_fbin_f32_add_ofVal hm3 hvt hfvt (hconst 1065353216) fp_ofBits_one_real
      exact evalVal_fbin_f32_mul hm1 hhalf hadd
    · simp at hchk
  · simp at hchk

/-- **General `bf16x2` GeGLU (`gelu_tanh(a) * b`) Direct Value Bridge**:
given `geluTanhMulBf16x2MatchesCheck = true` (`by decide`) and packed `bf16x2` inputs `(a₀, a₁)`
and `(b₀, b₁)` with `|a_k| ≤ 6`, `|b_k| ≤ 6`, proves that `t_conc` evaluates to a packed `bf16x2`
pair whose lane `pos ∈ {0, 1}` is within `1 / 100` (`1e-2`) of `Spec.Tensor.gelu_tanh a_pos * b_pos`. -/
theorem evalVal_geluTanhMul_bf16x2_close
    {L : Launch ℝ} {ntid : Nat} {M₀ : Mem ℝ} (c : Fin L.nctaid.size) (i : Fin ntid)
    {b_addr_ev a_addr_ev t_conc : SymTerm}
    {b_r a_r : Nat} {b₀ b₁ a₀ a₁ : ℝ}
    (hchk : geluTanhMulBf16x2MatchesCheck ntid b_addr_ev a_addr_ev t_conc = true)
    (hb_addr : b_addr_ev.evalVal (gridEnvV L ntid c i) M₀ = some (.int b_r))
    (hb_load : M₀.load b_r .w32 = some (.pair (.num .bf16 (b₀ : ExtReal ℝ)) (.num .bf16 (b₁ : ExtReal ℝ))))
    (ha_addr : a_addr_ev.evalVal (gridEnvV L ntid c i) M₀ = some (.int a_r))
    (ha_load : M₀.load a_r .w32 = some (.pair (.num .bf16 (a₀ : ExtReal ℝ)) (.num .bf16 (a₁ : ExtReal ℝ))))
    (ha₀ : |a₀| ≤ 6) (ha₁ : |a₁| ≤ 6) (hb₀ : |b₀| ≤ 6) (hb₁ : |b₁| ≤ 6)
    {pos : Nat} (hpos : pos < 2) :
    ∃ (u_conc elem_conc : Val ℝ) (y_c : ℝ),
      t_conc.evalVal (gridEnvV L ntid c i) M₀ = some u_conc ∧
      u_conc.elemOf 2 pos = some elem_conc ∧
      elem_conc = .num .bf16 (y_c : ExtReal ℝ) ∧
      |y_c - Spec.Tensor.gelu_tanh (if pos = 0 then a₀ else a₁) * (if pos = 0 then b₀ else b₁)| ≤ 1 / 100 := by
  unfold geluTanhMulBf16x2MatchesCheck at hchk
  split at hchk
  · rename_i m_c b_c hi_c lo_c
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨hmc, hbc⟩, hhi⟩, hlo⟩ := hchk
    have hev_b : (SymTerm.app1 (.initCell .w32) b_c).evalVal (gridEnvV L ntid c i) M₀ =
        some (.pair (.num .bf16 (b₀ : ExtReal ℝ)) (.num .bf16 (b₁ : ExtReal ℝ))) := by
      simp only [SymTerm.evalVal, Option.bind_eq_bind, symTermEquivCheck_sound c i hbc, hb_addr,
        Option.bind_some, Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hb_load]
    have hhi_ev := evalVal_geluTanhLane c i hhi ha_addr ha_load (Or.inr rfl)
    have hlo_ev := evalVal_geluTanhLane c i hlo ha_addr ha_load (Or.inl rfl)
    simp only [reduceCtorEq, ↓reduceIte] at hhi_ev
    simp only [↓reduceIte] at hlo_ev
    have hpack := evalVal_cvtPack_bf16x2 hhi_ev hlo_ev
    have hconc := evalVal_fbin_bf16x2_mul hmc hev_b hpack
    rcases (by omega : pos = 0 ∨ pos = 1) with rfl | rfl
    · refine ⟨_, _, _, hconc, rfl, rfl, ?_⟩
      simp only [↓reduceIte]
      exact gelu_tanh_mul_nv_close ha₀ hb₀
    · refine ⟨_, _, _, hconc, rfl, rfl, ?_⟩
      simp only [Nat.one_ne_zero, ↓reduceIte]
      exact gelu_tanh_mul_nv_close ha₁ hb₁
  · simp at hchk

end PtxSem.Symbolic.Reconstruct.ApproxBridge
