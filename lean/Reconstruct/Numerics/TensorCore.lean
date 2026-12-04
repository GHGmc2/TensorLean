import Reconstruct.Numerics.FloatSemantics
import Reconstruct.Numerics.Fold

/-!
# A tensor core's accumulation

`mma.sync.m16n8k16` with f16 or bf16 elements and an f32 accumulator, as MMA-Sim models it bit for
bit (Xie, Wang, Yang, Yang, "MMA-Sim: Bit-Accurate Reference Model of Tensor Cores and Matrix
Cores", arXiv:2511.10909, §IV-C; Table III: `HMMA.16816.F32` and `HMMA.16816.F32.BF16` are
`FDA(F=25)` on Hopper and Blackwell). The products are exact; every term is cut toward zero to `F`
fractional bits below the largest exponent; the terms are summed exactly and the sum rounded toward
zero to f32. The PTX ISA leaves this open; it is an assumption about the hardware, checked against
the GPUs bit for bit.
-/

namespace ErrorBound

open PtxSem.Semantics Spec.Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The exponent a tensor core reads off an element `x` of format `F` (MMA-Sim's Step 2): its
binade's, or the smallest normal one for a subnormal value or zero (`x = s · 2^e`, `|s| < 2`). -/
def rawExp (F : FloatFormat) (x : 𝕜) : ℤ := if x = 0 then F.emin else max (Int.log 2 |x|) F.emin

/-- `x` cut toward zero to a multiple of `unit`. -/
def truncate (unit x : 𝕜) : 𝕜 := unit * ((if 0 ≤ x then ⌊x / unit⌋ else ⌈x / unit⌉ : ℤ) : 𝕜)

/-- Generalized MMA-Sim fused dot-add `FDA(F)` rounded toward zero to `p_out` bits of significand
(`p_out = 24` for FP32 `HMMA`/`HGMMA`, `p_out = 14` for Hopper FP8 `QGMMA` `RZ-E8M13`,
arXiv:2511.10909 Table III). -/
def fusedDotAddWith (F p_out : ℕ) (fmt : FloatFormat) (c : 𝕜) (products : List (𝕜 × 𝕜)) : 𝕜 :=
  let terms : List (𝕜 × ℤ) := ((c, rawExp .fp32 c) :: products.map fun (a, b) =>
    (a * b, rawExp fmt a + rawExp fmt b)).filter (·.1 ≠ 0)
  let emax : ℤ := terms.foldl (fun e term => max e term.2) ((terms.head?.map (·.2)).getD 0)
  let unit : 𝕜 := 2 ^ (emax - F)
  let sum := (terms.map fun term => truncate unit term.1).sum
  if (2 : 𝕜) ^ (128 : ℕ) ≤ |sum| then sum else roundTowardZero p_out FloatFormat.fp32.emin sum

/-- MMA-Sim's fused dot-add `FDA(F)` of `c` (f32) and the products of `products`' pairs of type
`ty` elements: each product exact, its exponent its factors' (`rawExp`) summed; every term, `c`
included, cut toward zero to `F` fractional bits below the largest exponent of the nonzero terms
(a zero term's exponent does not count: found on the GPU, MMA-Sim does not say); their sum exact,
then rounded toward zero to f32's grid. A sum of magnitude `2^128` or more is infinite (Step 5): it
is returned as it is, and fitting it to f32 (`FP.fit`) gives that infinity. -/
def fusedDotAdd (F : ℕ) (ty : FTy) (c : 𝕜) (products : List (𝕜 × 𝕜)) : 𝕜 :=
  fusedDotAddWith F FloatFormat.fp32.p ty.fmt c products

/-- TF32 input truncation: drop the low 13 bits of an f32 mantissa toward zero (`p = 11`,
`emin = -126`, PTX ISA §9.7.17.4.1 & MMA-Sim arXiv:2511.10909 Table III `HGMMA.64xNx8.F32.TF32`). -/
def tf32Trunc (x : 𝕜) : 𝕜 := roundTowardZero 11 (-126) x

/-- Truncating toward zero never increases magnitude. -/
theorem abs_tf32Trunc_le (x : 𝕜) : |tf32Trunc x| ≤ |x| := by
  unfold tf32Trunc roundTowardZero
  have hulp := ulp_pos (𝕜 := 𝕜) 11 (-126) x
  split_ifs with hx
  · unfold roundDown
    have hdiv0 : (0 : 𝕜) ≤ x / ulp 11 (-126) x := div_nonneg hx hulp.le
    have hfl0 : (0 : 𝕜) ≤ (⌊x / ulp 11 (-126) x⌋ : 𝕜) := by
      exact_mod_cast Int.floor_nonneg.mpr hdiv0
    have hflLe : (⌊x / ulp 11 (-126) x⌋ : 𝕜) ≤ x / ulp 11 (-126) x := Int.floor_le _
    have hnn : 0 ≤ ulp 11 (-126) x * (⌊x / ulp 11 (-126) x⌋ : 𝕜) := mul_nonneg hulp.le hfl0
    have hle : ulp 11 (-126) x * (⌊x / ulp 11 (-126) x⌋ : 𝕜) ≤ x := by
      calc ulp 11 (-126) x * (⌊x / ulp 11 (-126) x⌋ : 𝕜)
          ≤ ulp 11 (-126) x * (x / ulp 11 (-126) x) := mul_le_mul_of_nonneg_left hflLe hulp.le
        _ = x := by field_simp
    rw [abs_of_nonneg hnn, abs_of_nonneg hx]; exact hle
  · unfold roundUp
    have hxlt : x < 0 := not_le.mp hx
    have hdiv0 : x / ulp 11 (-126) x ≤ (0 : 𝕜) := div_nonpos_of_nonpos_of_nonneg hxlt.le hulp.le
    have hce0 : (⌈x / ulp 11 (-126) x⌉ : 𝕜) ≤ 0 := by
      exact_mod_cast Int.ceil_nonpos.mpr hdiv0
    have hceGe : x / ulp 11 (-126) x ≤ (⌈x / ulp 11 (-126) x⌉ : 𝕜) := Int.le_ceil _
    have hnp : ulp 11 (-126) x * (⌈x / ulp 11 (-126) x⌉ : 𝕜) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hulp.le hce0
    have hge : x ≤ ulp 11 (-126) x * (⌈x / ulp 11 (-126) x⌉ : 𝕜) := by
      calc x = ulp 11 (-126) x * (x / ulp 11 (-126) x) := by field_simp
        _ ≤ ulp 11 (-126) x * (⌈x / ulp 11 (-126) x⌉ : 𝕜) := mul_le_mul_of_nonneg_left hceGe hulp.le
    rw [abs_of_nonpos hnp, abs_of_neg hxlt]; linarith

/-- Error of truncating an f32 operand to TF32 (`2^-10 · |x| + 2^-136`). -/
theorem abs_tf32Trunc_sub_le (x : 𝕜) :
    |tf32Trunc x - x| ≤ (2 : 𝕜) ^ (-10 : ℤ) * |x| + (2 : 𝕜) ^ (-136 : ℤ) := by
  simpa [tf32Trunc] using abs_roundTowardZero_sub_le (𝕜 := 𝕜) 11 (-126) x

/-- MMA-Sim's fused dot-add `FDA(F)` for input type `ty`:
- `bf16` / `f16`: exact inputs into `fusedDotAdd F ty`;
- `f32` (TF32 tensor core): inputs truncated to 10-bit mantissa TF32 before `fusedDotAdd F .f32`. -/
def fusedDotAddFor (F : ℕ) (ty : FTy) (c : 𝕜) (products : List (𝕜 × 𝕜)) : 𝕜 :=
  if ty = .f32 then fusedDotAdd F .f32 c (products.map fun (a, b) => (tf32Trunc a, tf32Trunc b))
  else fusedDotAdd F ty c products

/-- The tensor core's accumulation as the hardware performs it: an assumption about the GPU beyond the PTX ISA, which
leaves it open (`Unspecified.mma` and `Unspecified.mmaFp8`).
- Of f16, bf16, or tf32 (`FTy.f32`) multiplicands into f32, MMA-Sim's fused dot-add with `F = 25` fractional bits
  (`fusedDotAddFor 25`, `RZ` to FP32 `p_out = 24`), Hopper's `HMMA` and `HGMMA` (`mma.sync`, `wgmma`) alike
  (arXiv:2511.10909, Table III; for TF32, inputs truncated to 10-bit mantissa before `FDA(25)`, PTX ISA §9.7.17.4.1).
- Of FP8 (`e4m3fn` or `e5m2`) multiplicands into f32, Hopper's `QGMMA` (`wgmma.mma_async.*.f32.e4m3/e5m2`):
  `FDA(13)` rounded toward zero to `RZ-E8M13` (`p_out = 14, emin = -126`, arXiv:2511.10909, Table III).
A theorem that reads a tensor core's result assumes it, as a premise beside `WithinIsa`. -/
def Unspecified.TensorCoreModel (unspecified : Unspecified 𝕜) : Prop :=
  (∀ (ty : FTy) (c : 𝕜) (products : List (𝕜 × 𝕜)), (ty = .bf16 ∨ ty = .f16 ∨ ty = .f32) →
    unspecified.mma ty c products = fusedDotAddFor 25 ty c products) ∧
  (∀ (fmt : FloatFormat) (c : 𝕜) (products : List (𝕜 × 𝕜)), (fmt = .e4m3fn ∨ fmt = .e5m2) →
    unspecified.mmaFp8 fmt c products = fusedDotAddWith 13 14 fmt c products)

theorem Unspecified.TensorCoreModel.ofHalf {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel) (ty : FTy) (c : 𝕜) (products : List (𝕜 × 𝕜))
    (hty : ty = .bf16 ∨ ty = .f16) :
    unspecified.mma ty c products = fusedDotAdd 25 ty c products := by
  have h := htc.1 ty c products (hty.imp_right Or.inl)
  rcases hty with rfl | rfl <;> simpa [fusedDotAddFor] using h

theorem Unspecified.TensorCoreModel.ofFp8 {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel) (fmt : FloatFormat) (c : 𝕜) (products : List (𝕜 × 𝕜))
    (hfmt : fmt = .e4m3fn ∨ fmt = .e5m2) :
    unspecified.mmaFp8 fmt c products = fusedDotAddWith 13 14 fmt c products :=
  htc.2 fmt c products hfmt

/-- The architectures whose tensor core accumulation is modelled. -/
inductive Arch | sm90 | sm100
  deriving DecidableEq, Repr

/-- `mma.sync.m16n8k16`'s accumulation (f16 or bf16 elements, f32 accumulator) on `arch`:
`FDA(25)` on both (MMA-Sim, Table III). -/
def Arch.mmaSync : Arch → FTy → 𝕜 → List (𝕜 × 𝕜) → 𝕜
  | .sm90 | .sm100 => fusedDotAdd 25

/-! ## The error of one accumulation

`FDA(F)` against the exact `c + Σ a·b` (`abs_fusedDotAdd_sub_le`): each term cut by less than the
unit `2^(emax - F)`, the unit within `2^-F` of the largest term's magnitude (plus the power a
subnormal term's binade reads), then the sum rounded toward zero to f32. Each step of a GEMM's
accumulation so meets `sumFold_error`'s step (`ErrorBound/Fold.lean`). -/

/-- The power of two a tensor core reads off `x` is at most `x`'s magnitude, or the smallest normal
power where that is larger (`x` subnormal or zero). -/
theorem two_zpow_rawExp_le (F : FloatFormat) (x : 𝕜) : (2 : 𝕜) ^ rawExp F x ≤ max |x| (2 ^ F.emin) := by
  unfold rawExp
  split_ifs with hx
  · exact le_max_right _ _
  · have hlog : (2 : 𝕜) ^ Int.log 2 |x| ≤ |x| := by
      have := Int.zpow_log_le_self (R := 𝕜) (b := 2) (by norm_num) (abs_pos.mpr hx)
      exact_mod_cast this
    rcases le_total (Int.log 2 |x|) F.emin with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_trans hlog (le_max_left _ _)

/-- A value cut toward zero to a multiple of `unit` moves by at most `unit`. -/
theorem abs_truncate_sub_le {unit : 𝕜} (hunit : 0 < unit) (x : 𝕜) : |truncate unit x - x| ≤ unit := by
  unfold truncate
  have hdiv : x = unit * (x / unit) := by field_simp
  split_ifs with hx
  · have h1 := Int.floor_le (x / unit)
    have h2 := Int.lt_floor_add_one (x / unit)
    rw [abs_le]
    constructor <;> nlinarith
  · have h1 := Int.le_ceil (x / unit)
    have h2 := Int.ceil_lt_add_one (x / unit)
    rw [abs_le]
    constructor <;> nlinarith

omit [FloorRing 𝕜] in
/-- Dropping the zero values of a list of values and exponents keeps the values' sum. -/
theorem sum_filter_ne_zero (l : List (𝕜 × ℤ)) :
    ((l.filter (·.1 ≠ 0)).map (·.1)).sum = (l.map (·.1)).sum := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t.1 = 0
    · simp [h]; simpa using ih
    · simp [h]; simpa using ih

/-- Each value cut to a multiple of `unit`: the sum moves by at most `unit` a value. -/
theorem abs_sum_truncate_sub_le {unit : 𝕜} (hunit : 0 < unit) (l : List (𝕜 × ℤ)) :
    |(l.map fun t => truncate unit t.1).sum - (l.map (·.1)).sum| ≤ l.length * unit := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := abs_truncate_sub_le hunit t.1
    have htri := abs_add_le (truncate unit t.1 - t.1)
      ((l.map fun t => truncate unit t.1).sum - (l.map (·.1)).sum)
    rw [show truncate unit t.1 - t.1 + ((l.map fun t => truncate unit t.1).sum - (l.map (·.1)).sum) =
      truncate unit t.1 + (l.map fun t => truncate unit t.1).sum - (t.1 + (l.map (·.1)).sum) by ring] at htri
    push_cast
    linarith

/-- The largest exponent `foldl max` finds from `init` is `init` or one of the list's. -/
theorem foldl_max_mem {α : Type} (l : List (α × ℤ)) (init : ℤ) :
    l.foldl (fun e t => max e t.2) init = init ∨ ∃ t ∈ l, l.foldl (fun e t => max e t.2) init = t.2 := by
  induction l generalizing init with
  | nil => left; rfl
  | cons t l ih =>
    simp only [List.foldl_cons]
    rcases ih (max init t.2) with h | ⟨t', ht', h⟩
    · rw [h]
      rcases le_total init t.2 with hle | hle
      · right; exact ⟨t, List.mem_cons_self .., max_eq_right hle⟩
      · left; exact max_eq_left hle
    · right; exact ⟨t', List.mem_cons_of_mem _ ht', h⟩

omit [FloorRing 𝕜] in
/-- A list's sum is at most its terms' magnitudes summed. -/
theorem abs_sum_map_le {α : Type} (l : List α) (f : α → 𝕜) :
    |(l.map f).sum| ≤ (l.map fun x => |f x|).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (abs_add_le _ _) (by linarith)

/-- Generalized `FDA(F)` + `RZ` to `p_out` significand bits error bound (covers both FP32 `p_out = 24`
for `HMMA`/`HGMMA` and Hopper FP8 `QGMMA` `E8M13` `p_out = 14`). -/
theorem abs_fusedDotAddWith_sub_le (F p_out : ℕ) (fmt : FloatFormat) (c : 𝕜) (products : List (𝕜 × 𝕜)) (A B pad : 𝕜)
    (hA : ∀ p ∈ products, |p.1| ≤ A) (hB : ∀ p ∈ products, |p.2| ≤ B)
    (hpadC : (2 : 𝕜) ^ FloatFormat.fp32.emin ≤ pad)
    (hpadP : 2 ^ fmt.emin * (A + B) + 2 ^ fmt.emin * 2 ^ fmt.emin ≤ pad) :
    |fusedDotAddWith F p_out fmt c products - (c + (products.map fun p => p.1 * p.2).sum)| ≤
      ((products.length + 1) * 2 ^ (-(F : ℤ)) * (1 + 2 ^ (1 - (p_out : ℤ)))
          + 2 ^ (1 - (p_out : ℤ))) * (|c| + (products.map fun p => |p.1 * p.2|).sum)
        + (products.length + 1) * 2 ^ (-(F : ℤ)) * (1 + 2 ^ (1 - (p_out : ℤ))) * pad
        + 2 ^ (FloatFormat.fp32.emin - p_out + 1) := by
  set size := |c| + (products.map fun p => |p.1 * p.2|).sum with hsize
  set rel : 𝕜 := 2 ^ (1 - (p_out : ℤ)) with hrel
  set tiny : 𝕜 := 2 ^ (FloatFormat.fp32.emin - p_out + 1) with htiny
  set step : 𝕜 := 2 ^ (-(F : ℤ)) with hstep
  have hrel0 : 0 < rel := zpow_pos (by norm_num) _
  have htiny0 : 0 < tiny := zpow_pos (by norm_num) _
  have hstep0 : 0 < step := zpow_pos (by norm_num) _
  set all : List (𝕜 × ℤ) := (c, rawExp .fp32 c) :: products.map fun (a, b) =>
    (a * b, rawExp fmt a + rawExp fmt b) with hall
  have hsumAll : (all.map (·.1)).sum = c + (products.map fun p => p.1 * p.2).sum := by
    simp [hall, Function.comp_def]
  have hlenAll : all.length = products.length + 1 := by simp [hall]
  have hprodsNonneg : 0 ≤ (products.map fun p => |p.1 * p.2|).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _
  have hsize0 : 0 ≤ size := by positivity
  have hmag : ∀ t ∈ all, |t.1| ≤ size := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp only; linarith
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      have : |p.1 * p.2| ≤ (products.map fun p => |p.1 * p.2|).sum :=
        List.single_le_sum (fun x hx => by
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
          exact abs_nonneg _) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp only; linarith [abs_nonneg c]
  have hpow : ∀ t ∈ all, (2 : 𝕜) ^ t.2 ≤ |t.1| + pad := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · have := two_zpow_rawExp_le FloatFormat.fp32 c
      simp only
      have : max |c| (2 ^ FloatFormat.fp32.emin) ≤ |c| + pad := by
        apply max_le <;> linarith [abs_nonneg c, (zpow_pos (by norm_num : (0 : 𝕜) < 2) FloatFormat.fp32.emin).le]
      linarith
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      have hm0 : (0 : 𝕜) < 2 ^ fmt.emin := zpow_pos (by norm_num) _
      have ha := two_zpow_rawExp_le fmt p.1
      have hb := two_zpow_rawExp_le fmt p.2
      have ha' : (2 : 𝕜) ^ rawExp fmt p.1 ≤ |p.1| + 2 ^ fmt.emin :=
        le_trans ha (max_le (by linarith) (by linarith [abs_nonneg p.1]))
      have hb' : (2 : 𝕜) ^ rawExp fmt p.2 ≤ |p.2| + 2 ^ fmt.emin :=
        le_trans hb (max_le (by linarith) (by linarith [abs_nonneg p.2]))
      have hpa := hA p hp
      have hpb := hB p hp
      simp only
      rw [zpow_add₀ (by norm_num : (2 : 𝕜) ≠ 0), abs_mul]
      have h0a : (0 : 𝕜) ≤ 2 ^ rawExp fmt p.1 := (zpow_pos (by norm_num) _).le
      have h0b : (0 : 𝕜) ≤ 2 ^ rawExp fmt p.2 := (zpow_pos (by norm_num) _).le
      have hprod : (2 : 𝕜) ^ rawExp fmt p.1 * 2 ^ rawExp fmt p.2 ≤
          (|p.1| + 2 ^ fmt.emin) * (|p.2| + 2 ^ fmt.emin) :=
        mul_le_mul ha' hb' h0b (by linarith [abs_nonneg p.1])
      nlinarith [abs_nonneg p.1, abs_nonneg p.2]
  unfold fusedDotAddWith
  simp only
  rw [← hall]
  set terms := all.filter (·.1 ≠ 0) with hterms
  have hsumTerms : (terms.map (·.1)).sum = c + (products.map fun p => p.1 * p.2).sum := by
    rw [hterms, sum_filter_ne_zero, hsumAll]
  set emax : ℤ := terms.foldl (fun e term => max e term.2) ((terms.head?.map (·.2)).getD 0) with hemax
  set unit : 𝕜 := 2 ^ (emax - F) with hunit
  have hunit0 : 0 < unit := zpow_pos (by norm_num) _
  set sum := (terms.map fun term => truncate unit term.1).sum with hsum
  have hlenTerms : terms.length ≤ products.length + 1 := by
    rw [← hlenAll]; exact List.length_filter_le _ _
  have hcut : |sum - (c + (products.map fun p => p.1 * p.2).sum)| ≤ (products.length + 1) * unit := by
    rw [← hsumTerms]
    have := abs_sum_truncate_sub_le hunit0 terms
    have hlen : (terms.length : 𝕜) * unit ≤ (products.length + 1) * unit := by
      apply mul_le_mul_of_nonneg_right _ hunit0.le
      exact_mod_cast hlenTerms
    linarith
  have hexactLe : |c + (products.map fun p => p.1 * p.2).sum| ≤ size := by
    have := abs_sum_map_le products fun p => p.1 * p.2
    have := abs_add_le c (products.map fun p => p.1 * p.2).sum
    linarith
  have hrhs0 : 0 ≤ ((products.length + 1) * step * (1 + rel) + rel) * size
      + (products.length + 1) * step * (1 + rel) * pad + tiny := by
    have hpad0 : 0 ≤ pad := le_trans (zpow_pos (by norm_num) _).le hpadC
    positivity
  rcases hnil : terms with _ | ⟨t0, rest⟩
  · have hsum0 : sum = 0 := by simp [hsum, hnil]
    have hexact : c + (products.map fun p => p.1 * p.2).sum = 0 := by
      rw [← hsumTerms, hnil]; rfl
    rw [hsum0, hexact]
    simp only [abs_zero, roundTowardZero_zero, ite_self, sub_zero]
    linarith
  · have hmem : ∃ t ∈ terms, emax = t.2 := by
      rcases foldl_max_mem terms ((terms.head?.map (·.2)).getD 0) with h | h
      · refine ⟨t0, by rw [hnil]; exact List.mem_cons_self .., ?_⟩
        rw [hemax, h, hnil]; rfl
      · exact h
    obtain ⟨t, ht, hte⟩ := hmem
    have htAll : t ∈ all := (List.mem_filter.mp ht).1
    have hunitEq : unit = 2 ^ t.2 * step := by
      rw [hunit, hstep, hte, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : 𝕜) ≠ 0)]
    have hunitLe : unit ≤ step * (size + pad) := by
      rw [hunitEq, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hstep0.le
      linarith [hpow t htAll, hmag t htAll]
    have hcut' : |sum - (c + (products.map fun p => p.1 * p.2).sum)| ≤
        (products.length + 1) * step * (size + pad) := by
      have : (products.length + 1) * unit ≤ (products.length + 1) * (step * (size + pad)) :=
        mul_le_mul_of_nonneg_left hunitLe (by positivity)
      linarith
    have hpad0 : 0 ≤ pad := le_trans (zpow_pos (by norm_num) _).le hpadC
    have hD0 : 0 ≤ (products.length + 1) * step * (size + pad) := by positivity
    split_ifs with hbig
    · nlinarith [mul_nonneg hrel0.le hD0, mul_nonneg hrel0.le hsize0]
    · have hround := abs_roundTowardZero_sub_le p_out FloatFormat.fp32.emin sum
      rw [← hrel, ← htiny] at hround
      have htri := abs_add_le (roundTowardZero p_out FloatFormat.fp32.emin sum - sum)
        (sum - (c + (products.map fun p => p.1 * p.2).sum))
      rw [show roundTowardZero p_out FloatFormat.fp32.emin sum - sum +
        (sum - (c + (products.map fun p => p.1 * p.2).sum)) =
        roundTowardZero p_out FloatFormat.fp32.emin sum -
          (c + (products.map fun p => p.1 * p.2).sum) by ring] at htri
      have hsumLe : |sum| ≤ size + (products.length + 1) * step * (size + pad) := by
        have := abs_add_le (sum - (c + (products.map fun p => p.1 * p.2).sum))
          (c + (products.map fun p => p.1 * p.2).sum)
        rw [sub_add_cancel] at this
        linarith
      have hrelSum : rel * |sum| ≤ rel * (size + (products.length + 1) * step * (size + pad)) :=
        mul_le_mul_of_nonneg_left hsumLe hrel0.le
      nlinarith

/-- One accumulation `FDA(F)` of `c` and `products` (elements at most `A`, `B`) against the exact
`c + Σ a·b`: each of the `n + 1` terms cut by less than the unit `2^(emax - F)`, `2^emax` at most the
largest term's magnitude plus `pad` (`2^rawExp x ≤ max |x| 2^emin`: f32's smallest normal for `c`,
`m (A + B) + m²` for a product, `m` the elements' smallest normal); then the sum rounded toward zero
to f32, `2^-23` of it and `2^-149`. With `size = |c| + Σ |a·b|`:
`|FDA − (c + Σ a·b)| ≤ ((n+1) 2^-F (1 + 2^-23) + 2^-23) · size + (n+1) 2^-F (1 + 2^-23) · pad + 2^-149`. -/
theorem abs_fusedDotAdd_sub_le (F : ℕ) (ty : FTy) (c : 𝕜) (products : List (𝕜 × 𝕜)) (A B pad : 𝕜)
    (hA : ∀ p ∈ products, |p.1| ≤ A) (hB : ∀ p ∈ products, |p.2| ≤ B)
    (hpadC : (2 : 𝕜) ^ FloatFormat.fp32.emin ≤ pad)
    (hpadP : 2 ^ ty.fmt.emin * (A + B) + 2 ^ ty.fmt.emin * 2 ^ ty.fmt.emin ≤ pad) :
    |fusedDotAdd F ty c products - (c + (products.map fun p => p.1 * p.2).sum)| ≤
      ((products.length + 1) * 2 ^ (-(F : ℤ)) * (1 + 2 ^ (1 - (FloatFormat.fp32.p : ℤ)))
          + 2 ^ (1 - (FloatFormat.fp32.p : ℤ))) * (|c| + (products.map fun p => |p.1 * p.2|).sum)
        + (products.length + 1) * 2 ^ (-(F : ℤ)) * (1 + 2 ^ (1 - (FloatFormat.fp32.p : ℤ))) * pad
        + 2 ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p + 1) :=
  abs_fusedDotAddWith_sub_le F FloatFormat.fp32.p ty.fmt c products A B pad hA hB hpadC hpadP


/-- A tensor core's accumulation over `n` steps, `acc (k + 1) = FDA(F)(acc k, products k)` from
`acc 0`, each step `length` products of elements at most `A`, `B`: against the exact
`acc 0 + Σ_k Σ a·b`, `sumFold_error` with each step's error `abs_fusedDotAdd_sub_le`'s. -/
theorem abs_fusedDotAddFold_sub_le (F : ℕ) (ty : FTy) (n length : ℕ) (acc : ℕ → 𝕜)
    (products : ℕ → List (𝕜 × 𝕜)) (A B pad : 𝕜)
    (hlength : ∀ k < n, (products k).length = length)
    (hA : ∀ k < n, ∀ p ∈ products k, |p.1| ≤ A) (hB : ∀ k < n, ∀ p ∈ products k, |p.2| ≤ B)
    (hpadC : (2 : 𝕜) ^ FloatFormat.fp32.emin ≤ pad)
    (hpadP : 2 ^ ty.fmt.emin * (A + B) + 2 ^ ty.fmt.emin * 2 ^ ty.fmt.emin ≤ pad)
    (hacc : ∀ k < n, acc (k + 1) = fusedDotAdd F ty (acc k) (products k)) :
    let stepRel : 𝕜 := (length + 1) * 2 ^ (-(F : ℤ)) * (1 + 2 ^ (1 - (FloatFormat.fp32.p : ℤ)))
      + 2 ^ (1 - (FloatFormat.fp32.p : ℤ))
    let stepAbs : 𝕜 := (length + 1) * 2 ^ (-(F : ℤ)) * (1 + 2 ^ (1 - (FloatFormat.fp32.p : ℤ))) * pad
      + 2 ^ (FloatFormat.fp32.emin - FloatFormat.fp32.p + 1)
    |acc n - (acc 0 + ∑ k ∈ Finset.range n, ((products k).map fun p => p.1 * p.2).sum)| ≤
      ((1 + stepRel) ^ n - 1) * (|acc 0| + ∑ k ∈ Finset.range n, ((products k).map fun p => |p.1 * p.2|).sum)
        + n * (1 + stepRel) ^ n * stepAbs := by
  intro stepRel stepAbs
  have hpad0 : 0 ≤ pad := le_trans (zpow_pos (by norm_num) _).le hpadC
  have hrel0 : 0 ≤ stepRel := by positivity
  have habs0 : 0 ≤ stepAbs := by positivity
  -- the exact sums: `acc 0` and each step's products
  let exact (k : ℕ) : 𝕜 := acc 0 + ∑ j ∈ Finset.range k, ((products j).map fun p => p.1 * p.2).sum
  have hexactStep : ∀ k, exact (k + 1) - exact k = ((products k).map fun p => p.1 * p.2).sum := by
    intro k; simp only [exact, Finset.sum_range_succ]; ring
  have := sumFold_error n exact acc (fun k => ((products k).map fun p => |p.1 * p.2|).sum)
    0 |acc 0| stepRel stepAbs hrel0 habs0 (by simp [exact]) (by simp [exact])
    (fun k _ => by rw [hexactStep]; exact abs_sum_map_le _ _)
    (fun k hk => by
      have hstep := abs_fusedDotAdd_sub_le F ty (acc k) (products k) A B pad (hA k hk) (hB k hk) hpadC hpadP
      rw [hlength k hk] at hstep
      rw [hexactStep, hacc k hk]
      simp only [stepRel, stepAbs]
      linarith)
  simpa [exact] using this

end ErrorBound
