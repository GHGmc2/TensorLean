import Reconstruct.Numerics.FwdReplay

/-!
# Backward-Attention & TensorCore Magnitude-Scaled Replay Rules (`Reconstruct.Numerics.BwdReplay`)

Pure, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT, zero `sorryAx`,
zero `native_decide`, zero `opaque`, zero custom axioms) verification rules for FlashAttention-3
backward kernels (`FlashAttnBwdSm90`):

1. `ShiftMagHolds` algebra, conversion, selection, `familyReadOf`, `wgElemOf`, and `readOf` rules.
2. Assumed-range `ex2.approx` rule (`rule_shift_assumedEx2`): narrows `ex2(arg)` via
   `AssumedFloatRangesHold` (`2^x ≤ aHi ≤ 2 → x ≤ 1`) and discharges error via `ex2_approx_hw_le` +
   `ex2_approx_hw_tail` even when `arg`'s independent interval exceeds `128`.
3. Pure-integer `replace` soundness bridge (`evalVal_replace_bound_pureInt`) and direct
   `.reduce .msum` uniform TensorCore dot-product rule (`rule_shift_familyDot_reduceMsum_dyMag`),
   proving `UniformDotDyMagHolds` for a 16-term `Σmma` dot without unrolling 16 copies.
4. Single-step TensorCore `mmaAcc` (`rule_shift_mmaAcc_dyMag`) and closed-form TensorCore
   accumulation fold (`rule_shift_mmaAccFold_dyMag`) producing both `ShiftDyHolds` and
   `ShiftMagHolds` via O(log(N_max · j)) `dyPowUpFuel` checks. -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.Numerics.Gemm

open PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound

/-! ## 1. `ShiftMagHolds` Algebra & Structural Rules -/

section ShiftMagRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Rule: weaken a `ShiftMagHolds` estimate (`MagDyEst.leWeaken`). -/
theorem rule_shift_magWeaken {sites : List Nat} {src dst : MagDyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (hchk : src.leWeaken dst = true)
    (h : ShiftMagHolds sites src unspecified envS envHw M0 F t) :
    ShiftMagHolds sites dst unspecified envS envHw M0 F t := by
  simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hm0, ha0⟩, hh0⟩, hmLe⟩, haLe⟩, hhLe⟩ := hchk
  refine ⟨Dy.nonneg_sound hm0, Dy.nonneg_sound ha0, Dy.nonneg_sound hh0, fun vE hvE => ?_⟩
  obtain ⟨ex, hw, M, vH, hhw, hofE, hofH, hexM, hMhi, herr⟩ := h.2.2.2 vE hvE
  have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hexM
  have h1 := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hmLe) hM0
  have h2 := Dy.le_sound (𝕜 := 𝕜) haLe
  exact ⟨ex, hw, M, vH, hhw, hofE, hofH, hexM, hMhi.trans (Dy.le_sound hhLe), by linarith⟩

/-- Rule: derive `ShiftMagHolds` from `ShiftDyHolds` (`M = |exact| ≤ e.size`). -/
theorem rule_shift_magOfDy {sites : List Nat} {e : DyEst} {out : MagDyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (hchk : checkMagOfDyEst e out = true)
    (he : ShiftDyHolds sites e unspecified envS envHw M0 F t) :
    ShiftMagHolds sites out unspecified envS envHw M0 F t := by
  simp only [checkMagOfDyEst, MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hm0, ha0⟩, hh0⟩, hmLe⟩, haLe⟩, hhLe⟩ := hchk
  refine ⟨Dy.nonneg_sound hm0, Dy.nonneg_sound ha0, Dy.nonneg_sound hh0, fun vE hvE => ?_⟩
  obtain ⟨ex, hw, vH, hhw, hofE, hofH, hlo, hhi, herr⟩ := he.2.2 vE hvE
  have hxs := DyEst.abs_le_size hlo hhi
  have h1 := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hmLe) (abs_nonneg ex)
  have h2 := Dy.le_sound (𝕜 := 𝕜) haLe
  exact ⟨ex, hw, |ex|, vH, hhw, hofE, hofH, le_rfl, hxs.trans (Dy.le_sound hhLe), by linarith⟩

/-- Rule: opaque term vacuously satisfies any valid `ShiftMagHolds`. -/
theorem rule_shift_magOpaque {sites : List Nat} {m : MagDyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (hop : isOpaqueTerm t = true) (hval : m.valid = true) :
    ShiftMagHolds sites m unspecified envS envHw M0 F t := by
  simp only [MagDyEst.valid, Bool.and_eq_true] at hval
  refine ⟨Dy.nonneg_sound hval.1.1, Dy.nonneg_sound hval.1.2, Dy.nonneg_sound hval.2, fun vE hvE => ?_⟩
  rw [shiftVal_of_isOpaqueTerm hop] at hvE; cases hvE

/-- Rule: non-shift `.assumed s` passthrough for `ShiftMagHolds`. -/
theorem rule_shift_magAssumedPass {sites : List Nat} {m : MagDyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {s : Nat} {a : SymTerm}
    (hs : sites.contains s = false)
    (ha : ShiftMagHolds sites m unspecified envS envHw M0 F a) :
    ShiftMagHolds sites m unspecified envS envHw M0 F (.app1 (.assumed s) a) := by
  refine ⟨ha.1, ha.2.1, ha.2.2.1, fun vE hvE => ?_⟩
  have hshEq : shiftVal sites unspecified envS envHw M0 (.app1 (.assumed s) a) =
      shiftVal sites unspecified envS envHw M0 a := by
    simp only [shiftVal, readExpShift_assumed_notMem hs, shiftEvalVal, hs, Bool.false_eq_true, ↓reduceIte]
  rw [hshEq] at hvE
  obtain ⟨ex, hw, M, vH, hhw, rest⟩ := ha.2.2.2 vE hvE
  exact ⟨ex, hw, M, vH, by simp [SymTerm.hwVal, hhw, Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal], rest⟩

/-- Rule: unary `neg`/`abs` for `ShiftMagHolds`. -/
theorem rule_shift_magFun1Basic {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : FUn} {m : FMods} {ty : FTy} {a : SymTerm} {ma out : MagDyEst}
    (hty : ty.packed = false) (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    (hop : op = .neg ∨ op = .abs)
    (hnm : readsMath (.app1 (.fun1 op m ty) a) = false)
    (hchk : checkMagFit ty.fmt m.ftz (ma.flush ty.fmt m.ftz).mag (ma.flush ty.fmt m.ftz).abs
              (ma.flush ty.fmt m.ftz).magHi out = true)
    (ha : ShiftMagHolds sites ma unspecified envS envHw M0 ty.fmt a) :
    ShiftMagHolds sites out unspecified envS envHw M0 ty.fmt (.app1 (.fun1 op m ty) a) := by
  have hOutNN : (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField := by
    unfold checkMagFit at hchk
    simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
    exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2, Dy.nonneg_sound hchk.2.1.1.1.2⟩
  refine ⟨hOutNN.1, hOutNN.2.1, hOutNN.2.2, fun vE hvE => ?_⟩
  obtain ⟨va, hva, hf⟩ := shiftVal_app1_some hnm rfl hvE
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨_, _, hMxHi', hfxE⟩ := magFlush_sound ty.fmt m.ftz ha.1 ha.2.1 hMxHi hxE
  rcases hop with rfl | rfl
  · have hnegE : |(-flushVal ty.fmt m.ftz xHw) - (-x)| ≤
        (ma.flush ty.fmt m.ftz).mag.toField * Mx + (ma.flush ty.fmt m.ftz).abs.toField := by
      rw [abs_neg_sub_neg]; exact hfxE
    obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk (by rwa [abs_neg]) hMxHi' hnegE
    rw [evalVal_fun1_exact M0 .neg m ty va, exactLanes_scalar _ _ hty, elem_of_ofVal hty hxv] at hf
    simp only [Option.bind_some, FP.un, FP.neg, Option.map_some, Option.some.injEq] at hf; subst hf
    refine ⟨-x, rHw, Mx, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    apply fn1_hwEvalWithInf_of_some
    simp only [Fn1.hwEval, FUn.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
      flushIn_coe, FP.un, FP.neg, hwFit_eq_ftz_nearest ty hrnd, hrHw]
  · have habsE : abs (abs (flushVal ty.fmt m.ftz xHw) - abs x) ≤
        (ma.flush ty.fmt m.ftz).mag.toField * Mx + (ma.flush ty.fmt m.ftz).abs.toField :=
      le_trans (abs_abs_sub_abs_le _ _) hfxE
    obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk (by rwa [abs_abs]) hMxHi' habsE
    rw [evalVal_fun1_exact M0 .abs m ty va, exactLanes_scalar _ _ hty, elem_of_ofVal hty hxv] at hf
    simp only [Option.bind_some, FP.un, Option.map_some, Option.some.injEq] at hf; subst hf
    refine ⟨|x|, rHw, Mx, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    apply fn1_hwEvalWithInf_of_some
    simp only [Fn1.hwEval, FUn.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, Option.bind_eq_bind, Option.map_some, Option.bind_some,
      flushIn_coe, FP.un, hwFit_eq_ftz_nearest ty hrnd, hrHw]

/-- Rule: binary float arithmetic (`add`, `sub`, `mul`, with `.ftz`) for `ShiftMagHolds`. -/
theorem rule_shift_magFbin {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : FBin} {m : FMods} {ty : FTy} {a b : SymTerm} {ma mb out : MagDyEst}
    (hty : ty.packed = false) (hsat : m.sat = false) (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    (hnm : readsMath (.app2 (.fbin op m ty) a b) = false)
    (hchk : checkMagFbin ty.fmt op m.ftz ma mb out = true)
    (ha : ShiftMagHolds sites ma unspecified envS envHw M0 ty.fmt a)
    (hb : ShiftMagHolds sites mb unspecified envS envHw M0 ty.fmt b) :
    ShiftMagHolds sites out unspecified envS envHw M0 ty.fmt (.app2 (.fbin op m ty) a b) := by
  unfold checkMagFbin at hchk
  have hCheckOut : (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField := by
    cases op <;> simp only [reduceCtorEq] at hchk <;>
    · unfold checkMagFit at hchk; simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
      exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2, Dy.nonneg_sound hchk.2.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vE hvE => ?_⟩
  obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some hnm hvE
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hb.2.2.2 vb hvb
  obtain ⟨hfxM, hfxA, hMxHi', hfxE⟩ := magFlush_sound ty.fmt m.ftz ha.1 ha.2.1 hMxHi hxE
  obtain ⟨hfyM, hfyA, hMyHi', hfyE⟩ := magFlush_sound ty.fmt m.ftz hb.1 hb.2.1 hMyHi hyE
  have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg x) hxM
  have hMy0 : 0 ≤ My := le_trans (abs_nonneg y) hyM
  cases op <;> simp only [reduceCtorEq] at hchk
  · -- add
    have hcar : |(flushVal ty.fmt m.ftz xHw + flushVal ty.fmt m.ftz yHw) - (x + y)| ≤
        ((ma.flush ty.fmt m.ftz).mag.max (mb.flush ty.fmt m.ftz).mag).toField * (Mx + My) +
        ((ma.flush ty.fmt m.ftz).abs.add (mb.flush ty.fmt m.ftz).abs).toField := by
      rw [Dy.toField_max, Dy.toField_add]
      have htri := abs_add_sub_add_le x y (flushVal ty.fmt m.ftz xHw) (flushVal ty.fmt m.ftz yHw)
      have h1 := mul_le_mul_of_nonneg_right (le_max_left ((ma.flush ty.fmt m.ftz).mag.toField : 𝕜)
        (mb.flush ty.fmt m.ftz).mag.toField) hMx0
      have h2 := mul_le_mul_of_nonneg_right (le_max_right ((ma.flush ty.fmt m.ftz).mag.toField : 𝕜)
        (mb.flush ty.fmt m.ftz).mag.toField) hMy0
      linarith
    obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk
      ((abs_add_le x y).trans (add_le_add hxM hyM)) (by rw [Dy.toField_add]; linarith) hcar
    rw [evalVal_fbin_exact envS M0 .add m hsat ty va vb, exactLanes_scalar _ _ hty,
        elem_of_ofVal hty hxv, elem_of_ofVal hty hyv] at hf
    simp only [Option.bind_some, FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
    refine ⟨x + y, rHw, Mx + My, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, Option.bind_eq_bind, Option.pure_def,
      Option.map_some, Option.bind_some, flushIn_coe, FP.bin, FP.add, hsat, Bool.false_eq_true,
      ↓reduceIte, hwFit_eq_ftz_nearest ty hrnd, hrHw]
  · -- sub
    have hcar : |(flushVal ty.fmt m.ftz xHw - flushVal ty.fmt m.ftz yHw) - (x - y)| ≤
        ((ma.flush ty.fmt m.ftz).mag.max (mb.flush ty.fmt m.ftz).mag).toField * (Mx + My) +
        ((ma.flush ty.fmt m.ftz).abs.add (mb.flush ty.fmt m.ftz).abs).toField := by
      rw [Dy.toField_max, Dy.toField_add]
      have htri := abs_sub_sub_sub_le x y (flushVal ty.fmt m.ftz xHw) (flushVal ty.fmt m.ftz yHw)
      have h1 := mul_le_mul_of_nonneg_right (le_max_left ((ma.flush ty.fmt m.ftz).mag.toField : 𝕜)
        (mb.flush ty.fmt m.ftz).mag.toField) hMx0
      have h2 := mul_le_mul_of_nonneg_right (le_max_right ((ma.flush ty.fmt m.ftz).mag.toField : 𝕜)
        (mb.flush ty.fmt m.ftz).mag.toField) hMy0
      linarith
    obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk
      ((abs_sub x y).trans (add_le_add hxM hyM)) (by rw [Dy.toField_add]; linarith) hcar
    rw [evalVal_fbin_exact envS M0 .sub m hsat ty va vb, exactLanes_scalar _ _ hty,
        elem_of_ofVal hty hxv, elem_of_ofVal hty hyv] at hf
    simp only [Option.bind_some, FP.bin, FP.sub, Option.map_some, Option.some.injEq] at hf; subst hf
    refine ⟨x - y, rHw, Mx + My, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, Option.bind_eq_bind, Option.pure_def,
      Option.map_some, Option.bind_some, flushIn_coe, FP.bin, FP.sub, hsat, Bool.false_eq_true,
      ↓reduceIte, hwFit_eq_ftz_nearest ty hrnd, hrHw]
  · -- mul
    set af := ma.flush ty.fmt m.ftz
    set bf := mb.flush ty.fmt m.ftz
    have hcar : |(flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw) - (x * y)| ≤
        (af.mag.add (bf.mag.add (af.mag.mul bf.mag))).toField * (Mx * My) +
        ((af.abs.mul bf.magHi).add ((bf.abs.mul af.magHi).add
          (((af.mag.mul bf.abs).mul af.magHi).add
          (((bf.mag.mul af.abs).mul bf.magHi).add (af.abs.mul bf.abs))))).toField := by
      simp only [Dy.toField_add, Dy.toField_mul]
      have hbase := abs_mul_sub_mul_le x y (flushVal ty.fmt m.ftz xHw) (flushVal ty.fmt m.ftz yHw)
      set ex := |flushVal ty.fmt m.ftz xHw - x|
      set ey := |flushVal ty.fmt m.ftz yHw - y|
      have hex0 : 0 ≤ ex := abs_nonneg _
      have hey0 : 0 ≤ ey := abs_nonneg _
      have h1 : |y| * ex ≤ My * (af.mag.toField * Mx + af.abs.toField) := mul_le_mul hyM hfxE hex0 hMy0
      have h2 : |x| * ey ≤ Mx * (bf.mag.toField * My + bf.abs.toField) := mul_le_mul hxM hfyE hey0 hMx0
      have h3 : ex * ey ≤ (af.mag.toField * Mx + af.abs.toField) * (bf.mag.toField * My + bf.abs.toField) :=
        mul_le_mul hfxE hfyE hey0 (by positivity)
      have h4 : af.abs.toField * My ≤ af.abs.toField * bf.magHi.toField := mul_le_mul_of_nonneg_left hMyHi' hfxA
      have h5 : bf.abs.toField * Mx ≤ bf.abs.toField * af.magHi.toField := mul_le_mul_of_nonneg_left hMxHi' hfyA
      have h6 : af.mag.toField * bf.abs.toField * Mx ≤ af.mag.toField * bf.abs.toField * af.magHi.toField :=
        mul_le_mul_of_nonneg_left hMxHi' (mul_nonneg hfxM hfyA)
      have h7 : bf.mag.toField * af.abs.toField * My ≤ bf.mag.toField * af.abs.toField * bf.magHi.toField :=
        mul_le_mul_of_nonneg_left hMyHi' (mul_nonneg hfyM hfxA)
      nlinarith
    have hMprod : |x * y| ≤ Mx * My := by rw [abs_mul]; exact mul_le_mul hxM hyM (abs_nonneg y) hMx0
    have hMhiProd : Mx * My ≤ (af.magHi.mul bf.magHi).toField := by
      rw [Dy.toField_mul]; exact mul_le_mul hMxHi' hMyHi' hMy0 (hMx0.trans hMxHi')
    obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk hMprod hMhiProd hcar
    rw [evalVal_fbin_exact envS M0 .mul m hsat ty va vb, exactLanes_scalar _ _ hty,
        elem_of_ofVal hty hxv, elem_of_ofVal hty hyv] at hf
    simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
    refine ⟨x * y, rHw, Mx * My, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, Option.bind_eq_bind, Option.pure_def,
      Option.map_some, Option.bind_some, flushIn_coe, FP.bin, FP.mul, hsat, Bool.false_eq_true,
      ↓reduceIte, hwFit_eq_ftz_nearest ty hrnd, hrHw]
  · -- min
    have hcar : |min (flushVal ty.fmt m.ftz xHw) (flushVal ty.fmt m.ftz yHw) - min x y| ≤
        ((ma.flush ty.fmt m.ftz).mag.max (mb.flush ty.fmt m.ftz).mag).toField * max Mx My +
        ((ma.flush ty.fmt m.ftz).abs.max (mb.flush ty.fmt m.ftz).abs).toField := by
      rw [Dy.toField_max, Dy.toField_max]
      have htri := abs_min_sub_min_le x y (flushVal ty.fmt m.ftz xHw) (flushVal ty.fmt m.ftz yHw)
      have h1 : (ma.flush ty.fmt m.ftz).mag.toField * Mx ≤
          max ((ma.flush ty.fmt m.ftz).mag.toField : 𝕜) (mb.flush ty.fmt m.ftz).mag.toField * max Mx My :=
        mul_le_mul (le_max_left _ _) (le_max_left _ _) hMx0 (le_trans hfxM (le_max_left _ _))
      have h2 : (mb.flush ty.fmt m.ftz).mag.toField * My ≤
          max ((ma.flush ty.fmt m.ftz).mag.toField : 𝕜) (mb.flush ty.fmt m.ftz).mag.toField * max Mx My :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) hMy0 (le_trans hfyM (le_max_right _ _))
      have h3 : (ma.flush ty.fmt m.ftz).abs.toField ≤
          max ((ma.flush ty.fmt m.ftz).abs.toField : 𝕜) (mb.flush ty.fmt m.ftz).abs.toField := le_max_left _ _
      have h4 : (mb.flush ty.fmt m.ftz).abs.toField ≤
          max ((ma.flush ty.fmt m.ftz).abs.toField : 𝕜) (mb.flush ty.fmt m.ftz).abs.toField := le_max_right _ _
      exact htri.trans (max_le (by linarith) (by linarith))
    have hMmin : |min x y| ≤ max Mx My := by
      rcases le_total x y with h | h
      · rw [min_eq_left h]; exact hxM.trans (le_max_left _ _)
      · rw [min_eq_right h]; exact hyM.trans (le_max_right _ _)
    have hMhiMin : max Mx My ≤ ((ma.flush ty.fmt m.ftz).magHi.max (mb.flush ty.fmt m.ftz).magHi).toField := by
      rw [Dy.toField_max]; exact max_le (hMxHi'.trans (le_max_left _ _)) (hMyHi'.trans (le_max_right _ _))
    obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk hMmin hMhiMin hcar
    rw [evalVal_fbin_exact envS M0 .min m hsat ty va vb, exactLanes_scalar _ _ hty,
        elem_of_ofVal hty hxv, elem_of_ofVal hty hyv] at hf
    simp only [Option.bind_some, FP.bin, extReal_min_coe, Option.map_some, Option.some.injEq] at hf; subst hf
    refine ⟨min x y, rHw, max Mx My, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, Option.bind_eq_bind, Option.pure_def,
      Option.map_some, Option.bind_some, flushIn_coe, FP.bin, extReal_min_coe, hsat, Bool.false_eq_true,
      ↓reduceIte, hwFit_eq_ftz_nearest ty hrnd, hrHw]
  · -- max
    have hcar : |max (flushVal ty.fmt m.ftz xHw) (flushVal ty.fmt m.ftz yHw) - max x y| ≤
        ((ma.flush ty.fmt m.ftz).mag.max (mb.flush ty.fmt m.ftz).mag).toField * max Mx My +
        ((ma.flush ty.fmt m.ftz).abs.max (mb.flush ty.fmt m.ftz).abs).toField := by
      rw [Dy.toField_max, Dy.toField_max]
      have htri := abs_max_sub_max_le x y (flushVal ty.fmt m.ftz xHw) (flushVal ty.fmt m.ftz yHw)
      have h1 : (ma.flush ty.fmt m.ftz).mag.toField * Mx ≤
          max ((ma.flush ty.fmt m.ftz).mag.toField : 𝕜) (mb.flush ty.fmt m.ftz).mag.toField * max Mx My :=
        mul_le_mul (le_max_left _ _) (le_max_left _ _) hMx0 (le_trans hfxM (le_max_left _ _))
      have h2 : (mb.flush ty.fmt m.ftz).mag.toField * My ≤
          max ((ma.flush ty.fmt m.ftz).mag.toField : 𝕜) (mb.flush ty.fmt m.ftz).mag.toField * max Mx My :=
        mul_le_mul (le_max_right _ _) (le_max_right _ _) hMy0 (le_trans hfyM (le_max_right _ _))
      have h3 : (ma.flush ty.fmt m.ftz).abs.toField ≤
          max ((ma.flush ty.fmt m.ftz).abs.toField : 𝕜) (mb.flush ty.fmt m.ftz).abs.toField := le_max_left _ _
      have h4 : (mb.flush ty.fmt m.ftz).abs.toField ≤
          max ((ma.flush ty.fmt m.ftz).abs.toField : 𝕜) (mb.flush ty.fmt m.ftz).abs.toField := le_max_right _ _
      exact htri.trans (max_le (by linarith) (by linarith))
    have hMmax : |max x y| ≤ max Mx My := by
      rcases le_total x y with h | h
      · rw [max_eq_right h]; exact hyM.trans (le_max_right _ _)
      · rw [max_eq_left h]; exact hxM.trans (le_max_left _ _)
    have hMhiMax : max Mx My ≤ ((ma.flush ty.fmt m.ftz).magHi.max (mb.flush ty.fmt m.ftz).magHi).toField := by
      rw [Dy.toField_max]; exact max_le (hMxHi'.trans (le_max_left _ _)) (hMyHi'.trans (le_max_right _ _))
    obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk hMmax hMhiMax hcar
    rw [evalVal_fbin_exact envS M0 .max m hsat ty va vb, exactLanes_scalar _ _ hty,
        elem_of_ofVal hty hxv, elem_of_ofVal hty hyv] at hf
    simp only [Option.bind_some, FP.bin, extReal_max_coe, Option.map_some, Option.some.injEq] at hf; subst hf
    refine ⟨max x y, rHw, max Mx My, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, Option.bind_eq_bind, Option.pure_def,
      Option.map_some, Option.bind_some, flushIn_coe, FP.bin, extReal_max_coe, hsat, Bool.false_eq_true,
      ↓reduceIte, hwFit_eq_ftz_nearest ty hrnd, hrHw]

/-- Rule: `fma.rn{.ftz}` for `ShiftMagHolds`. -/
theorem rule_shift_magFfma {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {ty : FTy} {a b c : SymTerm} {ma mb mc out : MagDyEst}
    (hty : ty.packed = false) (hsat : m.sat = false) (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    (hnm : readsMath (.app3 (.ffma m ty) a b c) = false)
    (hchk : checkMagFfma ty.fmt m.ftz ma mb mc out = true)
    (ha : ShiftMagHolds sites ma unspecified envS envHw M0 ty.fmt a)
    (hb : ShiftMagHolds sites mb unspecified envS envHw M0 ty.fmt b)
    (hc : ShiftMagHolds sites mc unspecified envS envHw M0 ty.fmt c) :
    ShiftMagHolds sites out unspecified envS envHw M0 ty.fmt (.app3 (.ffma m ty) a b c) := by
  unfold checkMagFfma at hchk
  have hCheckOut : (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField := by
    unfold checkMagFit at hchk; simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
    exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2, Dy.nonneg_sound hchk.2.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vE hvE => ?_⟩
  obtain ⟨va, vb, vc, hva, hvb, hvc, hf⟩ := shiftVal_ffma_some hnm hvE
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hb.2.2.2 vb hvb
  obtain ⟨z, zHw, Mz, vcHw, hcHw, hzv, hzvHw, hzM, hMzHi, hzE⟩ := hc.2.2.2 vc hvc
  obtain ⟨hfxM, hfxA, hMxHi', hfxE⟩ := magFlush_sound ty.fmt m.ftz ha.1 ha.2.1 hMxHi hxE
  obtain ⟨hfyM, hfyA, hMyHi', hfyE⟩ := magFlush_sound ty.fmt m.ftz hb.1 hb.2.1 hMyHi hyE
  obtain ⟨hfzM, hfzA, hMzHi', hfzE⟩ := magFlush_sound ty.fmt m.ftz hc.1 hc.2.1 hMzHi hzE
  have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg x) hxM
  have hMy0 : 0 ≤ My := le_trans (abs_nonneg y) hyM
  have hMz0 : 0 ≤ Mz := le_trans (abs_nonneg z) hzM
  set af := ma.flush ty.fmt m.ftz
  set bf := mb.flush ty.fmt m.ftz
  set cf := mc.flush ty.fmt m.ftz
  set m1 := af.mag.add (bf.mag.add (af.mag.mul bf.mag))
  set a1 := (af.abs.mul bf.magHi).add ((bf.abs.mul af.magHi).add
    (((af.mag.mul bf.abs).mul af.magHi).add (((bf.mag.mul af.abs).mul bf.magHi).add (af.abs.mul bf.abs))))
  have hmulCar : |(flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw) - (x * y)| ≤
      m1.toField * (Mx * My) + a1.toField := by
    simp only [m1, a1, Dy.toField_add, Dy.toField_mul]
    have hbase := abs_mul_sub_mul_le x y (flushVal ty.fmt m.ftz xHw) (flushVal ty.fmt m.ftz yHw)
    have h1 : |y| * |flushVal ty.fmt m.ftz xHw - x| ≤ My * (af.mag.toField * Mx + af.abs.toField) := mul_le_mul hyM hfxE (abs_nonneg _) hMy0
    have h2 : |x| * |flushVal ty.fmt m.ftz yHw - y| ≤ Mx * (bf.mag.toField * My + bf.abs.toField) := mul_le_mul hxM hfyE (abs_nonneg _) hMx0
    have h3 : |flushVal ty.fmt m.ftz xHw - x| * |flushVal ty.fmt m.ftz yHw - y| ≤ (af.mag.toField * Mx + af.abs.toField) * (bf.mag.toField * My + bf.abs.toField) :=
      mul_le_mul hfxE hfyE (abs_nonneg _) (by positivity)
    have h4 : af.abs.toField * My ≤ af.abs.toField * bf.magHi.toField := mul_le_mul_of_nonneg_left hMyHi' hfxA
    have h5 : bf.abs.toField * Mx ≤ bf.abs.toField * af.magHi.toField := mul_le_mul_of_nonneg_left hMxHi' hfyA
    have h6 : af.mag.toField * bf.abs.toField * Mx ≤ af.mag.toField * bf.abs.toField * af.magHi.toField :=
      mul_le_mul_of_nonneg_left hMxHi' (mul_nonneg hfxM hfyA)
    have h7 : bf.mag.toField * af.abs.toField * My ≤ bf.mag.toField * af.abs.toField * bf.magHi.toField :=
      mul_le_mul_of_nonneg_left hMyHi' (mul_nonneg hfyM hfxA)
    have hexp :
        My * (af.mag.toField * Mx + af.abs.toField) +
        Mx * (bf.mag.toField * My + bf.abs.toField) +
        (af.mag.toField * Mx + af.abs.toField) * (bf.mag.toField * My + bf.abs.toField) =
        (af.mag.toField + (bf.mag.toField + af.mag.toField * bf.mag.toField)) * (Mx * My) +
        af.abs.toField * My + bf.abs.toField * Mx +
        af.mag.toField * bf.abs.toField * Mx + bf.mag.toField * af.abs.toField * My +
        af.abs.toField * bf.abs.toField := by ring
    linarith only [hbase, h1, h2, h3, h4, h5, h6, h7, hexp]
  have hcar : |(flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw + flushVal ty.fmt m.ftz zHw) - (x * y + z)| ≤
      (m1.max cf.mag).toField * (Mx * My + Mz) + (a1.add cf.abs).toField := by
    have htri : |(flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw + flushVal ty.fmt m.ftz zHw) - (x * y + z)| ≤
        |flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw - x * y| + |flushVal ty.fmt m.ftz zHw - z| := by
      rw [show (flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw + flushVal ty.fmt m.ftz zHw) - (x * y + z) =
          (flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw - x * y) + (flushVal ty.fmt m.ftz zHw - z) by ring]
      exact abs_add_le _ _
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (m1.toField : 𝕜) cf.mag.toField) (mul_nonneg hMx0 hMy0)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (m1.toField : 𝕜) cf.mag.toField) hMz0
    have hfzE' : |flushVal ty.fmt m.ftz zHw - z| ≤ cf.mag.toField * Mz + cf.abs.toField := hfzE
    have hEnd : max m1.toField cf.mag.toField * (Mx * My + Mz) + (a1.toField + cf.abs.toField) =
        (m1.max cf.mag).toField * (Mx * My + Mz) + (a1.add cf.abs).toField :=
      congrArg₂ (· + ·) (congrArg (· * _) (Dy.toField_max m1 cf.mag).symm) (Dy.toField_add a1 cf.abs).symm
    calc |(flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw + flushVal ty.fmt m.ftz zHw) - (x * y + z)|
        ≤ |flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw - x * y| + |flushVal ty.fmt m.ftz zHw - z| := htri
      _ ≤ (m1.toField * (Mx * My) + a1.toField) + (cf.mag.toField * Mz + cf.abs.toField) := add_le_add hmulCar hfzE'
      _ ≤ (max m1.toField cf.mag.toField * (Mx * My) + a1.toField) + (max m1.toField cf.mag.toField * Mz + cf.abs.toField) :=
          add_le_add (add_le_add h1 le_rfl) (add_le_add h2 le_rfl)
      _ = max m1.toField cf.mag.toField * (Mx * My + Mz) + (a1.toField + cf.abs.toField) := by ring
      _ = (m1.max cf.mag).toField * (Mx * My + Mz) + (a1.add cf.abs).toField := hEnd
  have hMprod : |x * y + z| ≤ Mx * My + Mz := by
    have := abs_add_le (x * y) z
    have hxy : |x * y| ≤ Mx * My := by rw [abs_mul]; exact mul_le_mul hxM hyM (abs_nonneg y) hMx0
    linarith
  have hMhiProd : Mx * My + Mz ≤ ((af.magHi.mul bf.magHi).add cf.magHi).toField := by
    rw [Dy.toField_add, Dy.toField_mul]
    have := mul_le_mul hMxHi' hMyHi' hMy0 (hMx0.trans hMxHi')
    linarith
  obtain ⟨_, _, _, rHw, hrHw, hwM, hMle, hrE⟩ := checkMagFit_sound ty hchk hMprod hMhiProd hcar
  rw [evalVal_ffma_exact m hsat ty va vb vc, exactLanes_scalar _ _ hty,
      elem_of_ofVal hty hxv, elem_of_ofVal hty hyv, elem_of_ofVal hty hzv] at hf
  simp only [Option.bind_some, FP.fma, FP.mul, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  refine ⟨x * y + z, rHw, Mx * My + Mz, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hwM, hMle, hrE⟩
  simp only [SymTerm.hwVal, haHw, hbHw, hcHw, Option.bind_eq_bind, Option.bind_some]
  apply fn3_hwEvalWithInf_of_some
  simp only [Fn3.hwEval, hwLanes_scalar _ _ _ hty,
    elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, elem_of_ofVal hty hzvHw,
    Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some, flushIn_coe,
    FP.fma, FP.mul, FP.add, hsat, Bool.false_eq_true, ↓reduceIte, hwFit_eq_ftz_nearest ty hrnd, hrHw]

/-- Rule: float-to-float `cvt` for `ShiftMagHolds`. -/
theorem rule_shift_magCvt {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {dstTy srcTy : FTy} {dw sw : Width} {a : SymTerm} {ma out : MagDyEst}
    (hdst : dstTy.packed = false) (hsrc : srcTy.packed = false)
    (hm : m = {} ∨ m = { rnd := some .rn })
    (hdw : dw = dstTy.width) (hsw : sw = srcTy.width)
    (hchk : checkMagCvt dstTy.fmt ma out = true)
    (ha : ShiftMagHolds sites ma unspecified envS envHw M0 srcTy.fmt a) :
    ShiftMagHolds sites out unspecified envS envHw M0 dstTy.fmt
      (.app1 (.cvtData none m (.flt dstTy) (.flt srcTy) dw sw) a) := by
  have hsat : m.sat = false := by rcases hm with rfl | rfl <;> rfl
  have hftz : m.ftz = false := by rcases hm with rfl | rfl <;> rfl
  have hrnd : m.rnd = none ∨ m.rnd = some .rn := by rcases hm with rfl | rfl <;> simp
  have hCheckOut : (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField := by
    unfold checkMagCvt checkMagFit at hchk
    simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
    exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2, Dy.nonneg_sound hchk.2.1.1.1.2⟩
  have hnm : readsMath (.app1 (.cvtData none m (.flt dstTy) (.flt srcTy) dw sw) a) = false := rfl
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vE hvE => ?_⟩
  obtain ⟨va, hva, hf⟩ := shiftVal_app1_some hnm rfl hvE
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound dstTy hchk hxM hMxHi hxE
  subst hdw hsw
  have hEvalEq : Fn1.evalVal M0 (.cvtData none m (.flt dstTy) (.flt srcTy) dstTy.width srcTy.width) va =
      Fn1.evalVal M0 (.cvtData none {} (.flt dstTy) (.flt srcTy) dstTy.width srcTy.width) va := by
    rcases hm with rfl | rfl
    · rfl
    · exact evalVal_cvtData_rn M0 none (.flt dstTy) (.flt srcTy) dstTy.width srcTy.width va
  rw [hEvalEq] at hf
  have hEv : Fn1.evalVal M0 (.cvtData none {} (.flt dstTy) (.flt srcTy) dstTy.width srcTy.width) va =
      some (.num dstTy.fmt (x : ExtReal 𝕜)) := by
    rw [PtxSem.Symbolic.Fn1.evalVal_cvtData_flt M0 {} rfl rfl rfl dstTy srcTy hdst hsrc rfl rfl va]
    simp [FP.scalar, hsrc, hxv]
  rw [hEv, Option.some.injEq] at hf; subst hf
  refine ⟨x, rHw, Mx, .num dstTy.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
  simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
  apply fn1_hwEvalWithInf_of_some
  simp only [Fn1.hwEval]
  have hRn : hwCvtToFloat none m dstTy (.flt srcTy) dstTy.width srcTy.width vaHw =
      hwCvtToFloat none {} dstTy (.flt srcTy) dstTy.width srcTy.width vaHw := by
    rcases hm with rfl | rfl
    · rfl
    · exact hwCvtToFloat_rn none dstTy (.flt srcTy) dstTy.width srcTy.width vaHw
  rw [hRn, hwCvtToFloat_scalar dstTy srcTy hdst vaHw]
  simp [FP.scalar, hsrc, hxvHw, hrHw]

/-- Rule: exact-condition `selp c a b` for `ShiftMagHolds`. -/
theorem rule_shift_magSelp {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {F : FloatFormat} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    {ma mb out : MagDyEst}
    (hchk : checkMagSelpHull ma mb out = true)
    (ha : ShiftMagHolds sites ma unspecified envS envHw M0 F a)
    (hb : ShiftMagHolds sites mb unspecified envS envHw M0 F b) :
    ShiftMagHolds sites out unspecified envS envHw M0 F (.app3 .selp c a b) := by
  simp only [checkMagSelpHull, MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hoM, hoA⟩, hoH⟩, hwM⟩, hwA⟩, hwH⟩ := hchk
  have hMle : max (ma.mag.toField : 𝕜) mb.mag.toField ≤ out.mag.toField := by
    simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hwM
  have hAle : max (ma.abs.toField : 𝕜) mb.abs.toField ≤ out.abs.toField := by
    simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hwA
  have hHle : max (ma.magHi.toField : 𝕜) mb.magHi.toField ≤ out.magHi.toField := by
    simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hwH
  refine ⟨Dy.nonneg_sound hoM, Dy.nonneg_sound hoA, Dy.nonneg_sound hoH, fun vE hvE => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvE
  rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 vE hbr
    have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg x) hxM
    refine ⟨x, xHw, Mx, vaHw, by simp [SymTerm.hwVal, hcvHw, h1, haHw], hxv, hxvHw, hxM,
      hMxHi.trans ((le_max_left _ _).trans hHle), ?_⟩
    have hm1 := mul_le_mul_of_nonneg_right ((le_max_left (ma.mag.toField : 𝕜) mb.mag.toField).trans hMle) hMx0
    have ha1 := (le_max_left (ma.abs.toField : 𝕜) mb.abs.toField).trans hAle
    linarith
  · obtain ⟨x, xHw, Mx, vbHw, hbHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := hb.2.2.2 vE hbr
    have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg x) hxM
    refine ⟨x, xHw, Mx, vbHw, by simp [SymTerm.hwVal, hcvHw, h1, hbHw], hxv, hxvHw, hxM,
      hMxHi.trans ((le_max_right _ _).trans hHle), ?_⟩
    have hm1 := mul_le_mul_of_nonneg_right ((le_max_right (ma.mag.toField : 𝕜) mb.mag.toField).trans hMle) hMx0
    have ha1 := (le_max_right (ma.abs.toField : 𝕜) mb.abs.toField).trans hAle
    linarith

/-- Rule: calling a `familyDef` for `ShiftMagHolds`. -/
theorem rule_shift_magFamilyCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {F : FloatFormat} {m : MagDyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftMagHolds S.shiftSites m unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body) :
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have h0 := hbody 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  refine ⟨h0.1, h0.2.1, h0.2.2.1, fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvE
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hvE
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hvE
        cases vt <;> try (simp [Fn2.evalVal] at hvE)
        cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kv
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
        obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv isv hlen).2.2.2 vE hvE
        refine ⟨ex, hw, M, vH, ?_, rest⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
        rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2, hhw]

/-- Rule: calling a `wgDef` for `ShiftMagHolds`. -/
theorem rule_shift_magWgCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {F : FloatFormat} {m : MagDyEst}
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    (hbody : ∀ tv kv nv : ℤ,
      ShiftMagHolds S.shiftSites m unspecified
        (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  have h0 := hbody 0 0 0
  refine ⟨h0.1, h0.2.1, h0.2.2.1, fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
  have hnEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hnNoR hnNe
  simp only [shiftVal] at htEq hkEq hnEq
  rw [htEq, hkEq, hnEq] at hvE
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvE
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvE
    | some vk =>
      cases hnE : nArg.evalVal envHw M0 with
      | none => simp [htE, hkE, hnE] at hvE
      | some vn =>
        simp only [htE, hkE, hnE, Option.bind_some] at hvE
        cases vt <;> try (simp [Fn2.evalVal] at hvE)
        cases vk <;> try (simp [Fn2.evalVal] at hvE)
        cases vn <;> try (simp at hvE)
        rename_i tv kv nv
        rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl, hshRuns.2.2.1 d hd tv kv nv] at hvE
        obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv nv).2.2.2 vE hvE
        refine ⟨ex, hw, M, vH, ?_, rest⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
          Option.bind_eq_bind, Option.bind_some]
        rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl, (hruns.2.2.2.1 d hd tv kv nv).2, hhw]

/-- Rule: calling a `readDef` for `ShiftMagHolds`. -/
theorem rule_shift_magReadCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {F : FloatFormat} {m : MagDyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hbody : ∀ tv kv : ℤ,
      ShiftMagHolds S.shiftSites m unspecified
        (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body) :
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F
      (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  have h0 := hbody 0 0
  refine ⟨h0.1, h0.2.1, h0.2.2.1, fun vE hvE => ?_⟩
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkNoR hkNe] at hvk
  cases vt <;> try (simp [Fn2.evalVal] at hf)
  cases vk <;> try (simp [Fn2.evalVal] at hf)
  rename_i tv kv
  simp only [Fn2.evalVal, hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv] at hf
  obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv).2.2.2 vE hf
  refine ⟨ex, hw, M, vH, ?_, rest⟩
  simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt,
    hwVal_eq_evalVal _ _ _ _ hkNoR, hvk, Option.bind_eq_bind, Option.bind_some]
  apply fn2_hwEvalWithInf_of_some
  simp only [Fn2.hwEval, hagH (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2, hhw]

/-- Rule: pack `ShiftDyHolds` + `ShiftMagHolds` into `ShiftWriteHolds (.one F e (some m))`. -/
theorem rule_shift_writeOne_dyMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {e : DyEst} {m : MagDyEst} {t : SymTerm}
    (hdy : ShiftDyHolds sites e unspecified envS envHw M0 F t)
    (hmag : ShiftMagHolds sites m unspecified envS envHw M0 F t) :
    ShiftWriteHolds sites unspecified envS envHw M0 (.one F e (some m)) t :=
  ⟨hdy, hmag⟩

/-- Paired two-lane magnitude-scaled estimate (`ShiftMagLaneHolds`) for packed `f16x2`/`bf16x2`. -/
def ShiftMagLaneHolds (sites : List Nat) (ml mh : MagDyEst) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (ty : FTy) (t : SymTerm) : Prop :=
  (0 : 𝕜) ≤ ml.mag.toField ∧ (0 : 𝕜) ≤ ml.abs.toField ∧ (0 : 𝕜) ≤ ml.magHi.toField ∧
  (0 : 𝕜) ≤ mh.mag.toField ∧ (0 : 𝕜) ≤ mh.abs.toField ∧ (0 : 𝕜) ≤ mh.magHi.toField ∧
  ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 t = some vE →
    ∃ vH : Val 𝕜, t.hwVal unspecified envHw M0 = some vH ∧
      ∀ hi : Bool,
        let m := if hi then mh else ml
        ∃ exact hw M : 𝕜,
          FP.elem ty hi vE = some (exact : ExtReal 𝕜) ∧
          FP.elem ty hi vH = some (hw : ExtReal 𝕜) ∧
          |exact| ≤ M ∧ M ≤ m.magHi.toField ∧
          |hw - exact| ≤ m.mag.toField * M + m.abs.toField

/-- Rule: `cvtPack pt a b` holds `ShiftMagLaneHolds ml mh` (`b` is lo lane, `a` is hi lane). -/
theorem rule_shift_magLane_cvtPack {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm} {ma mb ml mh : MagDyEst}
    (hchkB : checkMagFit pt.fmt false mb.mag mb.abs mb.magHi ml = true)
    (hchkA : checkMagFit pt.fmt false ma.mag ma.abs ma.magHi mh = true)
    (ha : ShiftMagHolds sites ma unspecified envS envHw M0 .fp32 a)
    (hb : ShiftMagHolds sites mb unspecified envS envHw M0 .fp32 b) :
    ShiftMagLaneHolds sites ml mh unspecified envS envHw M0 pt (.app2 (.cvtPack pt) a b) := by
  have hNN : ∀ {src dst : MagDyEst}, checkMagFit pt.fmt false src.mag src.abs src.magHi dst = true →
      (0 : 𝕜) ≤ dst.mag.toField ∧ (0 : 𝕜) ≤ dst.abs.toField ∧ (0 : 𝕜) ≤ dst.magHi.toField := by
    intro src dst hc
    unfold checkMagFit at hc
    simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hc
    exact ⟨Dy.nonneg_sound hc.2.1.1.1.1.1, Dy.nonneg_sound hc.2.1.1.1.1.2, Dy.nonneg_sound hc.2.1.1.1.2⟩
  have hL := hNN hchkB; have hH := hNN hchkA
  refine ⟨hL.1, hL.2.1, hL.2.2, hH.1, hH.2.1, hH.2.2, fun vE hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, hcvt⟩ := shiftVal_app2_some rfl hv
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hb.2.2.2 vb hvb
  obtain ⟨_, _, _, rHwA, hrHwA, hMA, hMAhi, hEA⟩ := checkMagFit_sound pt hchkA hxM hMxHi hxE
  obtain ⟨_, _, _, rHwB, hrHwB, hMB, hMBhi, hEB⟩ := checkMagFit_sound pt hchkB hyM hMyHi hyE
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack envS M0 pt hp] at hcvt
  simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
  have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified envHw M0 =
      some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified envHw M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
  refine ⟨_, hHwPack, fun hi => ?_⟩
  cases hi with
  | false => exact ⟨y, rHwB, My, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hMB, hMBhi, hEB⟩
  | true => exact ⟨x, rHwA, Mx, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hMA, hMAhi, hEA⟩

/-- Rule: exact-condition `selp` on `ShiftMagLaneHolds`. -/
theorem rule_shift_magLane_selp {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {ty : FTy} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    {mla mha mlb mhb mlo mho : MagDyEst}
    (hchkL : checkMagSelpHull mla mlb mlo = true) (hchkH : checkMagSelpHull mha mhb mho = true)
    (ha : ShiftMagLaneHolds sites mla mha unspecified envS envHw M0 ty a)
    (hb : ShiftMagLaneHolds sites mlb mhb unspecified envS envHw M0 ty b) :
    ShiftMagLaneHolds sites mlo mho unspecified envS envHw M0 ty (.app3 .selp c a b) := by
  have hL : ∀ {x y M : 𝕜} {m1 m2 mo : MagDyEst}, checkMagSelpHull m1 m2 mo = true →
      (|x| ≤ M ∧ M ≤ m1.magHi.toField ∧ |y - x| ≤ m1.mag.toField * M + m1.abs.toField) →
      (|x| ≤ M ∧ M ≤ mo.magHi.toField ∧ |y - x| ≤ mo.mag.toField * M + mo.abs.toField) := by
    intro x y M m1 m2 mo hc ⟨hxM, hMhi, herr⟩
    simp only [checkMagSelpHull, MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hm⟩, ha1⟩, hh⟩ := hc
    have hM0 : 0 ≤ M := le_trans (abs_nonneg x) hxM
    have hm1 : (m1.mag.toField : 𝕜) ≤ mo.mag.toField := (le_max_left _ _).trans (by simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hm)
    have ha2 : (m1.abs.toField : 𝕜) ≤ mo.abs.toField := (le_max_left _ _).trans (by simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) ha1)
    have hh2 : (m1.magHi.toField : 𝕜) ≤ mo.magHi.toField := (le_max_left _ _).trans (by simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hh)
    exact ⟨hxM, hMhi.trans hh2, le_trans herr (add_le_add (mul_le_mul_of_nonneg_right hm1 hM0) ha2)⟩
  have hR : ∀ {x y M : 𝕜} {m1 m2 mo : MagDyEst}, checkMagSelpHull m1 m2 mo = true →
      (|x| ≤ M ∧ M ≤ m2.magHi.toField ∧ |y - x| ≤ m2.mag.toField * M + m2.abs.toField) →
      (|x| ≤ M ∧ M ≤ mo.magHi.toField ∧ |y - x| ≤ mo.mag.toField * M + mo.abs.toField) := by
    intro x y M m1 m2 mo hc ⟨hxM, hMhi, herr⟩
    simp only [checkMagSelpHull, MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hm⟩, ha1⟩, hh⟩ := hc
    have hM0 : 0 ≤ M := le_trans (abs_nonneg x) hxM
    have hm1 : (m2.mag.toField : 𝕜) ≤ mo.mag.toField := (le_max_right _ _).trans (by simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hm)
    have ha2 : (m2.abs.toField : 𝕜) ≤ mo.abs.toField := (le_max_right _ _).trans (by simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) ha1)
    have hh2 : (m2.magHi.toField : 𝕜) ≤ mo.magHi.toField := (le_max_right _ _).trans (by simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hh)
    exact ⟨hxM, hMhi.trans hh2, le_trans herr (add_le_add (mul_le_mul_of_nonneg_right hm1 hM0) ha2)⟩
  have hchkL' := hchkL
  have hchkH' := hchkH
  simp only [checkMagSelpHull, MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchkL' hchkH'
  obtain ⟨⟨⟨⟨⟨hlM0, hlA0⟩, hlH0⟩, _⟩, _⟩, _⟩ := hchkL'
  obtain ⟨⟨⟨⟨⟨hhM0, hhA0⟩, hhH0⟩, _⟩, _⟩, _⟩ := hchkH'
  refine ⟨Dy.nonneg_sound hlM0, Dy.nonneg_sound hlA0, Dy.nonneg_sound hlH0,
          Dy.nonneg_sound hhM0, Dy.nonneg_sound hhA0, Dy.nonneg_sound hhH0,
          fun vE hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨vH, hhw, hls⟩ := ha.2.2.2.2.2.2 vE hbr
    refine ⟨vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], fun hi => ?_⟩
    obtain ⟨x, y, M, hx, hy, hbd⟩ := hls hi
    cases hi
    · exact ⟨x, y, M, hx, hy, hL hchkL hbd⟩
    · exact ⟨x, y, M, hx, hy, hL hchkH hbd⟩
  · obtain ⟨vH, hhw, hls⟩ := hb.2.2.2.2.2.2 vE hbr
    refine ⟨vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], fun hi => ?_⟩
    obtain ⟨x, y, M, hx, hy, hbd⟩ := hls hi
    cases hi
    · exact ⟨x, y, M, hx, hy, hR hchkL hbd⟩
    · exact ⟨x, y, M, hx, hy, hR hchkH hbd⟩

/-- Rule: opaque term vacuously satisfies `ShiftMagLaneHolds`. -/
theorem rule_shift_magLane_opaque {sites : List Nat} {ml mh : MagDyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {ty : FTy} {t : SymTerm}
    (hop : isOpaqueTerm t = true) (hvl : ml.valid = true) (hvh : mh.valid = true) :
    ShiftMagLaneHolds sites ml mh unspecified envS envHw M0 ty t := by
  simp only [MagDyEst.valid, Bool.and_eq_true] at hvl hvh
  refine ⟨Dy.nonneg_sound hvl.1.1, Dy.nonneg_sound hvl.1.2, Dy.nonneg_sound hvl.2,
          Dy.nonneg_sound hvh.1.1, Dy.nonneg_sound hvh.1.2, Dy.nonneg_sound hvh.2, fun vE hv => ?_⟩
  rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv

/-- Rule: extract low or high 16-bit lane from `ShiftLaneHolds` into `ShiftDyHolds`. -/
theorem rule_shift_dyHalf_of_lane {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) (hi : Bool) {u : SymTerm} {lanes : DyEst × DyEst}
    (hu : ShiftLaneHolds sites lanes unspecified envS envHw M0 ty u) :
    ShiftDyHolds sites (if hi then lanes.2 else lanes.1) unspecified envS envHw M0 ty.fmt
      (.app1 (if hi then .hi .b32 else .lo .b32) u) := by
  have hp : ty.packed = true := by rcases hty with rfl | rfl <;> rfl
  have hpart : ty.part = .w16 := by rcases hty with rfl | rfl <;> rfl
  have hhalfNm : readsMath (.app1 (if hi then .hi .b32 else .lo .b32) u) = false := by cases hi <;> rfl
  have hhalfNs : isShiftSiteNode sites (.app1 (if hi then .hi .b32 else .lo .b32) u) = false := by cases hi <;> rfl
  have hhalf_elem : ∀ w r : Val 𝕜,
      Fn1.evalVal M0 (if hi then .hi .b32 else .lo .b32) w = some r →
      FP.ofVal (𝕜 := 𝕜) ty.fmt r = FP.elem ty hi w := by
    intro w r hr
    cases w with
    | int z =>
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [Fn1.evalVal_lo_b32_int, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half, Width.bits]
      | true =>
        simp only [↓reduceIte] at hr
        rw [Fn1.evalVal_hi_b32_int, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half, Width.bits]
    | pair p q =>
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [Fn1.evalVal_lo_b32_pair, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half]
      | true =>
        simp only [↓reduceIte] at hr
        rw [Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half]
    | num _ _ =>
      cases hi <;> simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, Scratch.thread,
        Scratch.regs, Scratch.r, Thread.eval, RegFile.get, PackTy.part, Val.half, withSome] at hr
  have hnn : (0 : 𝕜) ≤ (if hi then lanes.2 else lanes.1).rel.toField ∧
      (0 : 𝕜) ≤ (if hi then lanes.2 else lanes.1).abs.toField := by
    simpa [LaneDyEst.lane] using hu.1 hi
  refine ⟨hnn.1, hnn.2, fun vE hv => ?_⟩
  obtain ⟨vu, hvu, hfn⟩ := shiftVal_app1_some hhalfNm hhalfNs hv
  obtain ⟨vuHw, hvuHw, hls⟩ := hu.2 vu hvu
  obtain ⟨ex, hw, hofE, hofH, hlo, hhi, herr⟩ := hls hi
  simp only [LaneDyEst.lane] at hlo hhi herr
  have hofE' : FP.ofVal ty.fmt vE = some (ex : ExtReal 𝕜) := by rw [hhalf_elem vu vE hfn, hofE]
  cases vuHw with
  | int z =>
    cases hi with
    | false =>
      refine ⟨ex, hw, .int (z % 2 ^ 16), ?_, hofE', ?_, hlo, hhi, herr⟩
      · simp only [SymTerm.hwVal, hvuHw, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
        apply fn1_hwEvalWithInf_of_some; simp [Fn1.hwEval, Fn1.evalVal_lo_b32_int]
      · simpa [FP.elem, hp, hpart, Val.half, Width.bits] using hofH
    | true =>
      refine ⟨ex, hw, .int ((z / 2 ^ 16) % 2 ^ 16), ?_, hofE', ?_, hlo, hhi, herr⟩
      · simp only [SymTerm.hwVal, hvuHw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
        apply fn1_hwEvalWithInf_of_some; simp [Fn1.hwEval, Fn1.evalVal_hi_b32_int]
      · simpa [FP.elem, hp, hpart, Val.half, Width.bits] using hofH
  | pair p q =>
    cases hi with
    | false =>
      refine ⟨ex, hw, p, ?_, hofE', ?_, hlo, hhi, herr⟩
      · simp only [SymTerm.hwVal, hvuHw, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
        apply fn1_hwEvalWithInf_of_some; simp [Fn1.hwEval, Fn1.evalVal_lo_b32_pair]
      · simpa [FP.elem, hp, hpart, Val.half] using hofH
    | true =>
      refine ⟨ex, hw, q, ?_, hofE', ?_, hlo, hhi, herr⟩
      · simp only [SymTerm.hwVal, hvuHw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
        apply fn1_hwEvalWithInf_of_some; simp [Fn1.hwEval, Fn1.evalVal_hi_b32_pair]
      · simpa [FP.elem, hp, hpart, Val.half] using hofH
  | num _ _ =>
    simp [FP.elem, hp, hpart, Val.half] at hofH

/-- Rule: extract low or high 16-bit lane from `ShiftMagLaneHolds` into `ShiftMagHolds`. -/
theorem rule_shift_magHalf_of_lane {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) (hi : Bool) {u : SymTerm} {ml mh : MagDyEst}
    (hu : ShiftMagLaneHolds sites ml mh unspecified envS envHw M0 ty u) :
    ShiftMagHolds sites (if hi then mh else ml) unspecified envS envHw M0 ty.fmt
      (.app1 (if hi then .hi .b32 else .lo .b32) u) := by
  have hp : ty.packed = true := by rcases hty with rfl | rfl <;> rfl
  have hpart : ty.part = .w16 := by rcases hty with rfl | rfl <;> rfl
  have hhalfNm : readsMath (.app1 (if hi then .hi .b32 else .lo .b32) u) = false := by cases hi <;> rfl
  have hhalfNs : isShiftSiteNode sites (.app1 (if hi then .hi .b32 else .lo .b32) u) = false := by cases hi <;> rfl
  have hhalf_elem : ∀ w r : Val 𝕜,
      Fn1.evalVal M0 (if hi then .hi .b32 else .lo .b32) w = some r →
      FP.ofVal (𝕜 := 𝕜) ty.fmt r = FP.elem ty hi w := by
    intro w r hr
    cases w with
    | int z =>
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [Fn1.evalVal_lo_b32_int, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half, Width.bits]
      | true =>
        simp only [↓reduceIte] at hr
        rw [Fn1.evalVal_hi_b32_int, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half, Width.bits]
    | pair p q =>
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [Fn1.evalVal_lo_b32_pair, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half]
      | true =>
        simp only [↓reduceIte] at hr
        rw [Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half]
    | num _ _ =>
      cases hi <;> simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, Scratch.thread,
        Scratch.regs, Scratch.r, Thread.eval, RegFile.get, PackTy.part, Val.half, withSome] at hr
  have hnn : (0 : 𝕜) ≤ (if hi then mh else ml).mag.toField ∧
      (0 : 𝕜) ≤ (if hi then mh else ml).abs.toField ∧
      (0 : 𝕜) ≤ (if hi then mh else ml).magHi.toField := by
    cases hi <;> simp [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2.1]
  refine ⟨hnn.1, hnn.2.1, hnn.2.2, fun vE hv => ?_⟩
  obtain ⟨vu, hvu, hfn⟩ := shiftVal_app1_some hhalfNm hhalfNs hv
  obtain ⟨vuHw, hvuHw, hls⟩ := hu.2.2.2.2.2.2 vu hvu
  obtain ⟨ex, hw, M, hofE, hofH, hxM, hMhi, herr⟩ := hls hi
  have hofE' : FP.ofVal ty.fmt vE = some (ex : ExtReal 𝕜) := by rw [hhalf_elem vu vE hfn, hofE]
  cases vuHw with
  | int z =>
    cases hi with
    | false =>
      refine ⟨ex, hw, M, .int (z % 2 ^ 16), ?_, hofE', ?_, hxM, hMhi, herr⟩
      · simp only [SymTerm.hwVal, hvuHw, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
        apply fn1_hwEvalWithInf_of_some; simp [Fn1.hwEval, Fn1.evalVal_lo_b32_int]
      · simpa [FP.elem, hp, hpart, Val.half, Width.bits] using hofH
    | true =>
      refine ⟨ex, hw, M, .int ((z / 2 ^ 16) % 2 ^ 16), ?_, hofE', ?_, hxM, hMhi, herr⟩
      · simp only [SymTerm.hwVal, hvuHw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
        apply fn1_hwEvalWithInf_of_some; simp [Fn1.hwEval, Fn1.evalVal_hi_b32_int]
      · simpa [FP.elem, hp, hpart, Val.half, Width.bits] using hofH
  | pair p q =>
    cases hi with
    | false =>
      refine ⟨ex, hw, M, p, ?_, hofE', ?_, hxM, hMhi, herr⟩
      · simp only [SymTerm.hwVal, hvuHw, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
        apply fn1_hwEvalWithInf_of_some; simp [Fn1.hwEval, Fn1.evalVal_lo_b32_pair]
      · simpa [FP.elem, hp, hpart, Val.half] using hofH
    | true =>
      refine ⟨ex, hw, M, q, ?_, hofE', ?_, hxM, hMhi, herr⟩
      · simp only [SymTerm.hwVal, hvuHw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
        apply fn1_hwEvalWithInf_of_some; simp [Fn1.hwEval, Fn1.evalVal_hi_b32_pair]
      · simpa [FP.elem, hp, hpart, Val.half] using hofH
  | num _ _ => simp [FP.elem, hp, Val.half] at hofH

/-- Rule: pack `ShiftLaneHolds` + `ShiftMagLaneHolds` into `ShiftWriteHolds (.pair ty lanes (some (ml, mh)))`. -/
theorem rule_shift_writePair_dyMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {ty : FTy} {lanes : LaneDyEst} {ml mh : MagDyEst} {t : SymTerm}
    (hl : ShiftLaneHolds sites lanes unspecified envS envHw M0 ty t)
    (hm : ShiftMagLaneHolds sites ml mh unspecified envS envHw M0 ty t) :
    ShiftWriteHolds sites unspecified envS envHw M0 (.pair ty lanes (some (ml, mh))) t := by
  refine ⟨hl, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, fun vE hv => ?_⟩
  obtain ⟨vH, hhw, hls⟩ := hm.2.2.2.2.2.2 vE hv
  exact ⟨vH, hhw, hls false, hls true⟩

/-- Rule: single read element of ANY float format `F` (e.g., `.fp32` for `LSE`/`dPsum`, or `.bf16`)
with `ShiftExact` and input range inside `[lo, hi]` satisfies `ShiftDyHolds ⟨0, 0, lo, hi⟩ F`. -/
theorem rule_shift_readLeaf {S : KernelNumericsSummary} {reads : List ReadSummary} {sites : List Nat}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {F : FloatFormat} {lo hi : Dy} {r : ReadSummary} {ρ : Numerics.InputRange} {t : SymTerm}
    (hr : r ∈ reads) (hmem : t ∈ readElements r)
    (hρ : S.inputRange F r.view = some ρ)
    (hse : ShiftExact t)
    (hrng : (!ρ.negInf && lo.leRat ρ.lo && Dy.ratLe ρ.hi hi) = true) :
    ShiftDyHolds sites ⟨Dy.zero, Dy.zero, lo, hi⟩ unspecified envS envHw M0 F t := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrng
  refine ⟨by simp, by simp, fun vE hv => ?_⟩
  rw [shiftVal_of_noRounding hsh hse.1 hse.2] at hv
  rcases hreads.1 r hr t hmem F ρ hρ vE hv with ⟨hinf, _⟩ | ⟨x, hof, hx1, hx2⟩
  · simp [hrng.1.1] at hinf
  · exact ⟨x, x, vE, by rw [hwVal_eq_evalVal _ _ _ _ hse.1, hv], hof, hof,
      (Dy.leRat_sound hrng.1.2).trans hx1, hx2.trans (Dy.ratLe_sound hrng.2), by simp⟩

end ShiftMagRules

/-! ## 2. Assumed-Range `ex2.approx` Rule (`rule_shift_assumedEx2`) -/

section AssumedEx2Rule

private theorem bwd_ex2_approx_hw_tail {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    (ftz : Bool) {xEx xHw eRel eAbs : ℝ}
    (hRel0 : 0 ≤ eRel) (hRelMax : eRel ≤ (2 : ℝ) ^ (-16 : ℤ))
    (hAbsMax : eAbs ≤ 1 / 16) (hTail : xEx < -130)
    (hDiff : |xHw - xEx| ≤ eRel * |xEx| + eAbs) :
    ∃ rHw : ℝ,
      FP.fit .f32 { ftz := ftz, approx := true }
        ((unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 (flushVal .fp32 ftz xHw) : ℝ) : ExtReal ℝ) =
        some (rHw : ExtReal ℝ) ∧
      |rHw - Real.exp (xEx * Real.log 2)| ≤ (2 : ℝ) ^ (-124 : ℤ) := by
  have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
  have hflBound : |flushVal .fp32 ftz xHw - xHw| ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    unfold flushVal
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    rw [hemin]; split_ifs with h
    · rw [zero_sub, abs_neg]; exact h.2.le
    · rw [sub_self, abs_zero]; positivity
  set pFl : ℝ := flushVal .fp32 ftz xHw
  have hpFlNeg : pFl ≤ -129 := by
    have h1 := (abs_le.mp hDiff).2
    rw [abs_of_neg (by linarith : xEx < 0)] at h1
    have h1' : xHw ≤ (1 - eRel) * xEx + eAbs := by
      have : xEx + eRel * (-xEx) = (1 - eRel) * xEx := by ring
      linarith only [h1, this]
    have h2 : (1 - eRel) * xEx ≤ (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130) := by
      have hA : (1 - eRel) * xEx ≤ (1 - eRel) * (-130) :=
        mul_le_mul_of_nonneg_left hTail.le (by norm_num at hRelMax ⊢; linarith)
      have hB : (1 - eRel) * (-130) ≤ (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130) := by linarith
      exact hA.trans hB
    have hfl := (abs_le.mp hflBound).2
    have hconst : (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130 : ℝ) + 1 / 16 + (2 : ℝ) ^ (-126 : ℤ) ≤ -129 := by norm_num
    have hstep : pFl ≤ (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130 : ℝ) + 1 / 16 + (2 : ℝ) ^ (-126 : ℤ) := by
      calc pFl = xHw + (pFl - xHw) := by ring
        _ ≤ ((1 - eRel) * xEx + eAbs) + (2 : ℝ) ^ (-126 : ℤ) := add_le_add h1' hfl
        _ ≤ ((1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130) + 1 / 16) + (2 : ℝ) ^ (-126 : ℤ) := add_le_add (add_le_add h2 hAbsMax) le_rfl
        _ = (1 - (2 : ℝ) ^ (-16 : ℤ)) * (-130 : ℝ) + 1 / 16 + (2 : ℝ) ^ (-126 : ℤ) := by ring
    exact hstep.trans hconst
  set ex2Fl : ℝ := Real.exp (pFl * Real.log 2)
  set ex2Ex : ℝ := Real.exp (xEx * Real.log 2)
  have hex2FlPos : 0 < ex2Fl := Real.exp_pos _
  have hex2ExPos : 0 < ex2Ex := Real.exp_pos _
  have hex2FlLe : ex2Fl ≤ (2 : ℝ) ^ (-129 : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right hpFlNeg hlog2Pos.le
    calc ex2Fl ≤ Real.exp ((-129 : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hm
      _ = Real.exp (Real.log ((2 : ℝ) ^ (-129 : ℤ))) := by rw [Real.log_zpow]; norm_num
      _ = (2 : ℝ) ^ (-129 : ℤ) := Real.exp_log (zpow_pos (by norm_num) _)
  have hex2ExLe : ex2Ex ≤ (2 : ℝ) ^ (-130 : ℤ) := by
    have hm := mul_le_mul_of_nonneg_right hTail.le hlog2Pos.le
    calc ex2Ex ≤ Real.exp ((-130 : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hm
      _ = Real.exp (Real.log ((2 : ℝ) ^ (-130 : ℤ))) := by rw [Real.log_zpow]; norm_num
      _ = (2 : ℝ) ^ (-130 : ℤ) := Real.exp_log (zpow_pos (by norm_num) _)
  set yApprox : ℝ := unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 pFl
  have hWithin : withinUlps .fp32 2 ex2Fl yApprox :=
    hisa.1 .ex2 { ftz := ftz, approx := true } .f32 pFl ex2Fl rfl
  have hyErr := abs_sub_le_of_withinUlps .fp32 (k := 2) (by norm_num)
    (by norm_num [FloatFormat.fp32, FloatFormat.p]) hWithin
  rw [abs_of_pos hex2FlPos] at hyErr
  have hyErr2 : |yApprox - ex2Fl| ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * ex2Fl + (2 : ℝ) ^ (-147 : ℤ) := by
    have hq : ulpRel .fp32 2 ≤ (21 / 4 : ℚ) * (2 : ℚ) ^ (-24 : ℤ) := by
      norm_num [ulpRel, FloatFormat.fp32, FloatFormat.p]
    have hU : ((ulpRel .fp32 2 : ℚ) : ℝ) ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) := by
      have h := Rat.cast_le (K := ℝ).mpr hq; push_cast at h; exact h
    have hmul := mul_le_mul_of_nonneg_right hU hex2FlPos.le
    exact hyErr.trans (add_le_add hmul ulpAbs_fp32_two_le)
  have hyApproxMax : |yApprox| ≤ FloatFormat.fp32.maxFinite := by
    have h1 := abs_sub_abs_le_abs_sub yApprox ex2Fl
    rw [abs_of_pos hex2FlPos] at h1
    have hm := mul_le_mul_of_nonneg_left hex2FlLe (by positivity : (0 : ℝ) ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ))
    have hc : (2 : ℝ) ^ (-129 : ℤ) + (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-147 : ℤ) ≤
        (2 : ℝ) ^ (24 : ℤ) := by norm_num
    have hmaxF : (2 : ℝ) ^ (24 : ℤ) ≤ FloatFormat.fp32.maxFinite := two_zpow_le_fp32_maxFinite (kPow := 24) (by decide)
    linarith
  have hfitEq : FP.fit .f32 { ftz := ftz, approx := true } (yApprox : ExtReal ℝ) =
      FP.fit .f32 { ftz := ftz } (yApprox : ExtReal ℝ) :=
    congrFun (fit_eq_ftz_nearest (𝕜 := ℝ) .f32 (m := { ftz := ftz, approx := true }) (Or.inl rfl)) _
  obtain ⟨rHw, hrHw0⟩ := fit_some_of_abs_le .f32 ftz hyApproxMax
  have hrHw : FP.fit .f32 { ftz := ftz, approx := true } (yApprox : ExtReal ℝ) = some (rHw : ExtReal ℝ) := by
    rw [hfitEq]; exact hrHw0
  have hrFitErr := fit_exact_le .f32 ftz hyApproxMax hrHw0
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl] at hrFitErr
  have hflEtaLe : ((Dy.flushEta .fp32 ftz).toField : ℝ) ≤ (2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ) := by
    rw [Dy.flushEta_toField]
    have hemin : FloatFormat.fp32.emin = -126 := by decide
    have hp : FloatFormat.fp32.p = 24 := by decide
    rw [hemin, hp]; split_ifs <;> norm_num
  refine ⟨rHw, hrHw, ?_⟩
  have ht1 := abs_sub_le rHw yApprox ex2Fl
  have ht2 := abs_sub_le rHw ex2Fl ex2Ex
  have ht3 := abs_sub ex2Fl ex2Ex
  rw [abs_of_pos hex2FlPos, abs_of_pos hex2ExPos] at ht3
  have hm := mul_le_mul_of_nonneg_left hex2FlLe (by positivity : (0 : ℝ) ≤ (21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ))
  have hc : ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ)) +
      ((21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-147 : ℤ)) +
      ((2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-130 : ℤ)) ≤ (2 : ℝ) ^ (-124 : ℤ) := by norm_num
  have hStep : |rHw - ex2Ex| ≤ ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ)) +
      ((21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-147 : ℤ)) +
      ((2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-130 : ℤ)) := by
    have hA : |rHw - ex2Fl| ≤ ((2 : ℝ) ^ (-126 : ℤ) + (2 : ℝ) ^ (-149 : ℤ)) +
        ((21 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-147 : ℤ)) :=
      ht1.trans (add_le_add (hrFitErr.trans hflEtaLe) (hyErr2.trans (add_le_add hm le_rfl)))
    have hB : |ex2Fl - ex2Ex| ≤ (2 : ℝ) ^ (-129 : ℤ) + (2 : ℝ) ^ (-130 : ℤ) :=
      ht3.trans (add_le_add hex2FlLe hex2ExLe)
    exact ht2.trans (add_le_add hA hB)
  exact hStep.trans hc

/-- Decidable check for `rule_shift_assumedEx2`: verifies `0 ≤ aLo ≤ aHi ≤ 2`, splits `xEx < -130`
vs `-130 ≤ xEx ≤ 1` using `δ = eArg.rel * min(eArg.size, 130) + eArg.abs` and
`tHi * (1 + rExp) ≤ rExp`, and widens `[aLo, aHi]` into `[out.lo, out.hi]`. -/
def checkAssumedEx2 (aLo aHi : ℚ) (eArg out : DyEst) : Bool :=
  let szCap := eArg.size.min (Dy.ofInt 130)
  let δ := (eArg.rel.mul szCap).add eArg.abs
  let rExp := out.rel.sub ((Dy.ofInt 23).mul (Dy.pow2 (-26)))
  let tHi := (δ.add (Dy.pow2 (-126))).mul dyLn2HiTight
  eArg.valid && out.valid &&
  Dy.zero.leRat aLo && Dy.ratLe aHi (Dy.ofInt 2) &&
  out.lo.leRat aLo && Dy.ratLe aHi out.hi &&
  eArg.rel.le (Dy.pow2 (-16)) && eArg.abs.le (Dy.pow2 (-4)) &&
  δ.le (Dy.pow2 (-4)) && rExp.nonneg && rExp.le (Dy.pow2 (-4)) &&
  (tHi.mul (Dy.one.add rExp)).le rExp &&
  (Dy.pow2 (-124)).le out.abs

/-- Rule: `assumed s (ex2.approx{.ftz}.f32 arg)` where `AssumedFloatRangesHold` asserts the exact
result lies in `[aLo, aHi] ⊆ [0, 2]` (e.g., `FlashAttnBwdSm90`'s `P ∈ [0, 1025/1024]`).
From `2^xE ≤ aHi ≤ 2`, we infer `xE ≤ 1` directly inside the proof even when `eArg.hi` is huge
(e.g. `381024`), then apply `ex2_approx_hw_le` (`-130 ≤ xE ≤ 1`) and `ex2_approx_hw_tail` (`xE < -130`). -/
theorem rule_shift_assumedEx2 {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hFR : S.AssumedFloatRangesHold unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {s : Nat} {ftz : Bool} {aLo aHi : ℚ} {arg : SymTerm} {eArg out : DyEst}
    (hsNotShift : S.shiftSites.contains s = false)
    (hmem : (s, .fp32, aLo, aHi, .app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) ∈ S.assumedFloatRanges)
    (hnm : readsMath (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) = false)
    (hchk : checkAssumedEx2 aLo aHi eArg out = true)
    (harg : ShiftDyHolds S.shiftSites eArg unspecified envS envHw M0 .fp32 arg) :
    ShiftDyHolds S.shiftSites out unspecified envS envHw M0 .fp32
      (.app1 (.assumed s) (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg)) := by
  unfold checkAssumedEx2 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, DyEst.valid] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hERel0, hEAbs0⟩, _⟩, ⟨⟨hORel0, hOAbs0⟩, _⟩⟩, _⟩, haHi2⟩,
    hLoLe⟩, hHiLe⟩, hERel16⟩, hEAbs4⟩, hδLe⟩, hrExp0⟩, hrExpMax⟩, hExpChk⟩, hAbsLe⟩ := hchk
  have hORel0' : (0 : ℝ) ≤ out.rel.toField := Dy.nonneg_sound hORel0
  have hOAbs0' : (0 : ℝ) ≤ out.abs.toField := Dy.nonneg_sound hOAbs0
  have hERel0' : (0 : ℝ) ≤ eArg.rel.toField := Dy.nonneg_sound hERel0
  have hEAbs0' : (0 : ℝ) ≤ eArg.abs.toField := Dy.nonneg_sound hEAbs0
  have hERel16' : (eArg.rel.toField : ℝ) ≤ (2 : ℝ) ^ (-16 : ℤ) := by
    simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hERel16
  have hEAbs4' : (eArg.abs.toField : ℝ) ≤ 1 / 16 := by
    have := Dy.le_sound (𝕜 := ℝ) hEAbs4; norm_num [Dy.toField_pow2] at this ⊢; linarith
  have hAbsBnd : (2 : ℝ) ^ (-124 : ℤ) ≤ out.abs.toField := by
    simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hAbsLe
  refine ⟨hORel0', hOAbs0', fun vE hvE => ?_⟩
  obtain ⟨yR, hofR, hyLoR, hyHiR⟩ := hFR s .fp32 aLo aHi _ hmem envS envHw hagS hagH hsh hth vE hvE
  have hShEq : shiftVal S.shiftSites unspecified envS envHw M0
      (.app1 (.assumed s) (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg)) =
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) := by
    simp only [shiftVal, readExpShift_assumed_notMem hsNotShift, shiftEvalVal, hsNotShift,
      Bool.false_eq_true, ↓reduceIte]
  rw [hShEq] at hvE
  obtain ⟨va, hva, hf⟩ := shiftVal_app1_some hnm rfl hvE
  obtain ⟨xE, xH, vaH, haHw, hofE, hofH, hxLo, hxHi, hxErr⟩ := harg.2.2 va hva
  rw [evalVal_fun1_exact M0 .ex2 { ftz := ftz, approx := true } .f32 va,
      exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofE, Option.bind_some] at hf
  simp only [FP.un, Option.map_some, Option.some.injEq] at hf; subst hf
  have hyEq : Real.exp (xE * Real.log 2) = yR := by
    simp only [FTy.fmt, FP.ofVal, ↓reduceIte, Option.some.injEq] at hofR
    exact WithTop.coe_inj.mp (WithBot.coe_inj.mp hofR)
  set yEx : ℝ := Real.exp (xE * Real.log 2)
  have hyExPos : 0 < yEx := Real.exp_pos _
  have hyLe2 : yEx ≤ 2 := by
    have h2 : (aHi : ℝ) ≤ 2 := by simpa [Dy.toField_ofInt] using Dy.ratLe_sound (𝕜 := ℝ) haHi2
    rw [hyEq]; exact hyHiR.trans h2
  have hxLe1 : xE ≤ 1 := by
    have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
    have hexp1 : Real.exp (1 * Real.log 2) = 2 := by rw [one_mul, Real.exp_log (by norm_num)]
    have hmul : xE * Real.log 2 ≤ 1 * Real.log 2 := Real.exp_le_exp.mp (hyLe2.trans_eq hexp1.symm)
    exact le_of_mul_le_mul_right hmul hlog2Pos
  have hMain : ∃ rHw : ℝ,
      FP.fit .f32 { ftz := ftz, approx := true }
        ((unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 (flushVal .fp32 ftz xH) : ℝ) : ExtReal ℝ) =
        some (rHw : ExtReal ℝ) ∧
      |rHw - yEx| ≤ out.rel.toField * |yEx| + out.abs.toField := by
    by_cases hTail : xE < -130
    · obtain ⟨rHw, hrHw, herr⟩ := bwd_ex2_approx_hw_tail hisa ftz hERel0' hERel16' hEAbs4' hTail hxErr
      refine ⟨rHw, hrHw, ?_⟩
      have hnonneg : 0 ≤ out.rel.toField * |yEx| := mul_nonneg hORel0' (abs_nonneg _)
      linarith only [herr, hAbsBnd, hnonneg]
    · push Not at hTail
      have hxAbs130 : |xE| ≤ 130 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hxAbsSz : |xE| ≤ eArg.size.toField := DyEst.abs_le_size hxLo hxHi
      set szCapDy := eArg.size.min (Dy.ofInt 130)
      set δDy := (eArg.rel.mul szCapDy).add eArg.abs
      set rExpDy := out.rel.sub ((Dy.ofInt 23).mul (Dy.pow2 (-26)))
      have hxAbsCap : |xE| ≤ szCapDy.toField := by
        simp only [szCapDy, Dy.toField_min, Dy.toField_ofInt]
        exact le_min hxAbsSz (by exact_mod_cast hxAbs130)
      have hxDiffδ : |xH - xE| ≤ δDy.toField := by
        simp only [δDy, Dy.toField_add, Dy.toField_mul]
        have := mul_le_mul_of_nonneg_left hxAbsCap hERel0'
        linarith only [hxErr, this]
      have hδ0 : (0 : ℝ) ≤ δDy.toField := le_trans (abs_nonneg _) hxDiffδ
      have hδMax : δDy.toField ≤ (1 / 16 : ℝ) := by
        have := Dy.le_sound (𝕜 := ℝ) hδLe; norm_num [Dy.toField_pow2] at this ⊢; linarith
      have hrExp0' : (0 : ℝ) ≤ rExpDy.toField := Dy.nonneg_sound hrExp0
      have hrExpMax' : rExpDy.toField ≤ (1 / 16 : ℝ) := by
        have := Dy.le_sound (𝕜 := ℝ) hrExpMax; norm_num [Dy.toField_pow2] at this ⊢; linarith
      have hExpChk' : (δDy.toField + (2 : ℝ) ^ (-126 : ℤ)) * (6931471808 / 10000000000 : ℝ) *
          (1 + rExpDy.toField) ≤ rExpDy.toField := by
        have h1 := Dy.le_sound (𝕜 := ℝ) hExpChk
        simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_pow2] at h1
        have hln := ln2_le_dyLn2HiTight
        have h2 : (δDy.toField + (2 : ℝ) ^ (-126 : ℤ)) * (6931471808 / 10000000000 : ℝ) ≤
            (δDy.toField + (2 : ℝ) ^ (-126 : ℤ)) * dyLn2HiTight.toField :=
          mul_le_mul_of_nonneg_left hln (by positivity)
        exact (mul_le_mul_of_nonneg_right h2 (by linarith)).trans h1
      obtain ⟨rHw, hrHw, herr⟩ := ex2_approx_hw_le hisa ftz hδ0 hδMax hrExp0' hrExpMax' hExpChk' hxLe1 hxDiffδ
      refine ⟨rHw, hrHw, ?_⟩
      rw [abs_of_pos hyExPos]
      have h125 : (2 : ℝ) ^ (-125 : ℤ) ≤ out.abs.toField := le_trans (by norm_num) hAbsBnd
      have hUlpLe : (5001 / 1000 : ℝ) * (1 + rExpDy.toField) ≤ 23 / 4 := by linarith
      have hRelLe : rExpDy.toField + (5001 / 1000 : ℝ) * (1 + rExpDy.toField) * (2 : ℝ) ^ (-24 : ℤ) ≤ out.rel.toField := by
        have hm := mul_le_mul_of_nonneg_right hUlpLe (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ))
        have hSumR : rExpDy.toField + (23 / 4 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) = out.rel.toField := by
          simp only [rExpDy, Dy.toField_sub, Dy.toField_mul, Dy.toField_ofInt, Dy.toField_pow2]
          norm_num
        linarith only [hm, hSumR]
      have hmExp := mul_le_mul_of_nonneg_right hRelLe hyExPos.le
      exact herr.trans (add_le_add hmExp h125)
  obtain ⟨rHw, hrHw, hrErr⟩ := hMain
  have hHw : (SymTerm.app1 (.assumed s) (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg)).hwVal
      unspecified envHw M0 = some (.num .fp32 (rHw : ExtReal ℝ)) := by
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    have hInner : Fn1.hwEvalWithInf unspecified M0 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) vaH =
        some (.num .fp32 (rHw : ExtReal ℝ)) := by
      apply fn1_hwEvalWithInf_of_some
      simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
        elem_of_ofVal (ty := .f32) rfl hofH, Option.bind_eq_bind, Option.bind_some, flushIn_coe,
        show FTy.f32.fmt = FloatFormat.fp32 from rfl, FP.un, Option.pure_def, approxLane,
        ExtReal.toReal?_coe, hrHw, Option.map_some]
    rw [hInner]; rfl
  refine ⟨yEx, rHw, .num .fp32 (rHw : ExtReal ℝ), hHw, by rw [hyEq]; exact hofR, by simp [FP.ofVal], ?_, ?_, hrErr⟩
  · rw [hyEq]; exact (Dy.leRat_sound hLoLe).trans hyLoR
  · rw [hyEq]; exact hyHiR.trans (Dy.ratLe_sound hHiLe)

end AssumedEx2Rule

/-! ## 3. Pure-Integer `substBound` Bridge & `.reduce .msum` TensorCore Dot Rules -/

section ReduceMsumDotRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Transparent substitution of `.bound k ↦ .const c` using `mk1`/`mk2`/`mk3` (matches `SymTerm.replace`
on reduction-free terms via decidable `symTermEq`). -/
def substBound (k : Nat) (c : ℤ) : SymTerm → SymTerm
  | .var v => if v == .bound k then .const c else .var v
  | .app1 f a => SymTerm.mk1 f (substBound k c a)
  | .app2 f a b => SymTerm.mk2 f (substBound k c a) (substBound k c b)
  | .app3 f a b d => SymTerm.mk3 f (substBound k c a) (substBound k c b) (substBound k c d)
  | t => t

/-- Whether `t` is a pure integer index term whose variables all belong to `allowed` and which uses
no data ops, `cutValue`, `pbin`, `reduce`, or `unknown`. -/
def isPureIntOver (allowed : List Var) : SymTerm → Bool
  | .const _ => true
  | .var v => allowed.contains v
  | .unknown => false
  | .app1 f a => !f.isData && isPureIntOver allowed a
  | .app2 (.cutValue _ _) _ _ => false
  | .app2 (.pbin _) _ _ => false
  | .app2 f a b => !f.isData && isPureIntOver allowed a && isPureIntOver allowed b
  | .app3 (.reduce _ _) _ _ _ => false
  | .app3 f a b c => !f.isData && isPureIntOver allowed a && isPureIntOver allowed b && isPureIntOver allowed c

/-- Whether `t` is an `idxCons`-terminated list of `isPureIntOver allowed` terms. -/
def isPureIntIdxList (allowed : List Var) : SymTerm → Bool
  | .const 0 => true
  | .app2 .idxCons x rest => isPureIntOver allowed x && isPureIntIdxList allowed rest
  | _ => false

private theorem fn2_rounds_of_not_isData {f : Fn2} (h : f.isData = false) : f.rounds = false := by
  cases f <;> simp [Fn2.isData, Fn2.rounds] at h ⊢

private theorem fn3_rounds_of_not_isData {f : Fn3} (h : f.isData = false) : f.rounds = false := by
  cases f <;> simp [Fn3.isData, Fn3.rounds] at h ⊢

private theorem isPureIntOver_app2 {allowed : List Var} {f : Fn2} {a b : SymTerm}
    (h : isPureIntOver allowed (.app2 f a b) = true) :
    f.isData = false ∧ (∀ s w, f ≠ .cutValue s w) ∧ (∀ op, f ≠ .pbin op) ∧
    isPureIntOver allowed a = true ∧ isPureIntOver allowed b = true := by
  cases f <;> simp [isPureIntOver] at h ⊢
  all_goals exact ⟨h.1.1, h.1.2, h.2⟩

private theorem isPureIntOver_app3 {allowed : List Var} {f : Fn3} {a b c : SymTerm}
    (h : isPureIntOver allowed (.app3 f a b c) = true) :
    f.isData = false ∧ (∀ op k, f ≠ .reduce op k) ∧
    isPureIntOver allowed a = true ∧ isPureIntOver allowed b = true ∧ isPureIntOver allowed c = true := by
  cases f <;> simp [isPureIntOver] at h ⊢
  all_goals exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem isPureIntOver_noRounding {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntOver allowed t = true → t.noRounding = true
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, h => by simp [isPureIntOver] at h
  | .app1 f a, h => by
    simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnr : f.rounds = false := by cases f <;> simp [Fn1.isData, Fn1.rounds] at h ⊢
    simp [SymTerm.noRounding, hnr, isPureIntOver_noRounding h.2]
  | .app2 f a b, h => by
    obtain ⟨hd, _, _, ha, hb⟩ := isPureIntOver_app2 h
    simp [SymTerm.noRounding, fn2_rounds_of_not_isData hd, isPureIntOver_noRounding ha, isPureIntOver_noRounding hb]
  | .app3 f a b c, h => by
    obtain ⟨hd, _, ha, hb, hc⟩ := isPureIntOver_app3 h
    simp [SymTerm.noRounding, fn3_rounds_of_not_isData hd, isPureIntOver_noRounding ha,
      isPureIntOver_noRounding hb, isPureIntOver_noRounding hc]

def intEnvNoCell (env : Var → Option (Val 𝕜)) : Var → Option ℤ :=
  fun v => match v with
    | .initCell _ _ => none
    | _ => match env v with | some (.int z) => some z | _ => none

theorem evalVal_eq_map_eval_of_pureIntOver {allowed : List Var}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, ∀ val, env v = some val → ∃ z : ℤ, val = .int z) :
    ∀ {t : SymTerm}, isPureIntOver allowed t = true →
      t.evalVal env M0 = (t.eval (intEnvNoCell env)).map .int
  | .const c, _ => rfl
  | .var v, h => by
    have hv : v ∈ allowed := List.contains_iff_mem.mp h
    have hnc := hNoCell v hv
    cases hz : env v with
    | none =>
      have hEnv : intEnvNoCell env v = none := by
        unfold intEnvNoCell
        split
        · exact absurd rfl (hnc _ _)
        · simp [hz]
      simp [SymTerm.evalVal, SymTerm.eval, hz, hEnv]
    | some val =>
      obtain ⟨z, rfl⟩ := hInt v hv val hz
      have hEnv : intEnvNoCell env v = some z := by
        unfold intEnvNoCell
        split
        · exact absurd rfl (hnc _ _)
        · simp [hz]
      simp [SymTerm.evalVal, SymTerm.eval, hz, hEnv]
  | .unknown, h => by simp [isPureIntOver] at h
  | .app1 f a, h => by
    simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at h
    have iha := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt h.2
    simp only [SymTerm.evalVal, SymTerm.eval, Option.bind_eq_bind, iha]
    cases ha : a.eval (intEnvNoCell env) with
    | none => rfl
    | some za =>
      simp only [Option.map_some, Option.bind_some]
      rw [Fn1.evalIn_of_not_isData (intEnvNoCell env) (by simp [h.1]), Fn1.evalVal_int h.1]
  | .app2 f a b, h => by
    obtain ⟨hd, hcut, _, ha0, hb0⟩ := isPureIntOver_app2 h
    have iha := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt ha0
    have ihb := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt hb0
    simp only [SymTerm.evalVal, SymTerm.eval, Option.bind_eq_bind, iha, ihb]
    cases ha : a.eval (intEnvNoCell env) with
    | none => rfl
    | some za =>
      cases hb : b.eval (intEnvNoCell env) with
      | none => rfl
      | some zb =>
        simp only [Option.map_some, Option.bind_some]
        exact Fn2.evalVal_int hd hcut env M0 za zb
  | .app3 f a b c, h => by
    obtain ⟨hd, hred, ha0, hb0, hc0⟩ := isPureIntOver_app3 h
    have iha := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt ha0
    have ihb := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt hb0
    have ihc := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hInt hc0
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.evalVal, SymTerm.eval, Option.bind_eq_bind, iha]
      cases ha : a.eval (intEnvNoCell env) with
      | none => rfl
      | some za =>
        simp only [Option.map_some, Option.bind_some, Val.int.injEq]
        split_ifs <;> [exact ihb; exact ihc]
    · have hfSpec : ∀ x y z, (SymTerm.app3 f x y z).evalVal env M0 =
          (x.evalVal env M0).bind fun vx => (y.evalVal env M0).bind fun vy =>
            (z.evalVal env M0).bind fun vz => f.evalVal vx vy vz := by
        cases f <;> try (exact absurd rfl hselp) <;> try (exact absurd rfl (hred _ _))
        all_goals (try simp [Fn3.isData] at hd; done)
        all_goals (intro _ _ _; rfl)
      have hfEval : ∀ x y z, (SymTerm.app3 f x y z).eval (intEnvNoCell env) =
          (x.eval (intEnvNoCell env)).bind fun vx => (y.eval (intEnvNoCell env)).bind fun vy =>
            (z.eval (intEnvNoCell env)).bind fun vz => f.eval vx vy vz := by
        cases f <;> try (exact absurd rfl hselp) <;> try (exact absurd rfl (hred _ _))
        all_goals (intro _ _ _; rfl)
      rw [hfSpec, hfEval, iha, ihb, ihc]
      cases ha : a.eval (intEnvNoCell env) with
      | none => rfl
      | some za =>
        cases hb : b.eval (intEnvNoCell env) with
        | none => rfl
        | some zb =>
          cases hc : c.eval (intEnvNoCell env) with
          | none => rfl
          | some zc =>
            simp only [Option.map_some, Option.bind_some]
            exact Fn3.evalVal_int hd za zb zc

theorem eval_substBound_pureInt {allowed : List Var} {env : Var → Option ℤ}
    {k : Nat} {c : ℤ} :
    ∀ {t : SymTerm} {z : ℤ}, isPureIntOver allowed t = true →
      t.eval (fun v => if v == .bound k then some c else env v) = some z →
      (substBound k c t).eval env = some z := by
  intro t
  induction t with
  | const n => intro z _ hev; simpa [substBound, SymTerm.eval] using hev
  | var v =>
    intro z _ hev
    simp only [substBound]
    by_cases hvk : v == .bound k
    · simp only [hvk, ↓reduceIte, SymTerm.eval] at hev ⊢; exact hev
    · simp only [hvk, Bool.false_eq_true, ↓reduceIte, SymTerm.eval] at hev ⊢; exact hev
  | unknown => intro z ht _; simp [isPureIntOver] at ht
  | app1 f a iha =>
    intro z ht hev
    simp only [isPureIntOver, Bool.and_eq_true, Bool.not_eq_true'] at ht
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    obtain ⟨za, hza, hf⟩ := hev
    have hza' := iha ht.2 hza
    simp only [substBound]
    rw [SymTerm.eval_mk1]
    simp only [SymTerm.eval, Option.bind_eq_bind, hza', Option.bind_some]
    rw [Fn1.evalIn_of_not_isData _ (by simp [ht.1])] at hf
    rw [Fn1.evalIn_of_not_isData env (by simp [ht.1])]
    exact hf
  | app2 f a b iha ihb =>
    intro z ht hev
    obtain ⟨_, _, hnp, ha0, hb0⟩ := isPureIntOver_app2 ht
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    obtain ⟨za, hza, zb, hzb, hf⟩ := hev
    have hza' := iha ha0 hza
    have hzb' := ihb hb0 hzb
    simp only [substBound]
    rw [SymTerm.eval_mk2_of_not_pbin env hnp]
    simp [SymTerm.eval, hza', hzb', hf]
  | app3 f a b d iha ihb ihd =>
    intro z ht hev
    obtain ⟨hd, hred, ha0, hb0, hd0⟩ := isPureIntOver_app3 ht
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨za, hza, hbr⟩ := hev
      have hza' := iha ha0 hza
      simp only [substBound]
      apply SymTerm.eval_mk3
      simp only [SymTerm.eval, Option.bind_eq_bind, hza', Option.bind_some]
      split_ifs at hbr ⊢
      · exact ihb hb0 hbr
      · exact ihd hd0 hbr
    · have hfEval : ∀ (e' : Var → Option ℤ) x y w, (SymTerm.app3 f x y w).eval e' =
          (x.eval e').bind fun vx => (y.eval e').bind fun vy => (w.eval e').bind fun vw => f.eval vx vy vw := by
        cases f <;> try (exact absurd rfl hselp) <;> try (exact absurd rfl (hred _ _))
        all_goals (intro _ _ _ _; rfl)
      rw [hfEval] at hev
      simp only [Option.bind_eq_some_iff] at hev
      obtain ⟨za, hza, zb, hzb, zd, hzd, hf⟩ := hev
      have hza' := iha ha0 hza
      have hzb' := ihb hb0 hzb
      have hzd' := ihd hd0 hzd
      simp only [substBound]
      apply SymTerm.eval_mk3
      rw [hfEval]
      simp [hza', hzb', hzd', hf]

/-- Any term with an integer `SymTerm.eval` under `intEnvNoCell env` evaluates to that exact integer
under `SymTerm.hwVal` (no rounding, zero `mk1/mk2/mk3` unfolding). -/
private theorem hwVal_of_eval_noCell {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {t : SymTerm} {z : ℤ}, t.eval (intEnvNoCell env) = some z →
      t.hwVal unspecified env M0 = some (.int z) := by
  intro t
  induction t with
  | const c => intro z h; simp only [SymTerm.eval, Option.some.injEq] at h; simp [SymTerm.hwVal, h]
  | var v =>
    intro z h
    simp only [SymTerm.eval, intEnvNoCell] at h
    split at h
    · cases h
    · cases h' : env v with
      | none => simp [h'] at h
      | some val => cases val <;> simp_all [SymTerm.hwVal]
  | unknown => intro z h; simp [SymTerm.eval] at h
  | app1 f a iha =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, hf⟩ := h
    simp only [SymTerm.hwVal, iha hza, Option.bind_eq_bind, Option.bind_some]
    cases hd : f.isData
    · have hr : f.rounds = false := by cases f <;> simp [Fn1.isData, Fn1.rounds] at hd ⊢
      rw [Fn1.evalIn_of_not_isData _ (by simp [hd])] at hf
      have hev : f.evalVal M0 (.int za) = some (.int z) := by rw [Fn1.evalVal_int hd, hf, Option.map_some]
      exact fn1_hwEvalWithInf_of_some (by rw [fn1_hwEval_of_rounds_false unspecified M0 f hr, hev])
    · cases f with
      | initCell w => simp [Fn1.evalIn, intEnvNoCell] at hf
      | _ => rw [Fn1.evalIn_of_ne _ (by intro w hc; cases hc), Fn1.eval_of_isData hd] at hf; cases hf
  | app2 f a b iha ihb =>
    intro z h
    simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨za, hza, zb, hzb, hf⟩ := h
    have hnotMma : f ≠ .mmaAcc := by intro hc; subst hc; simp [Fn2.eval] at hf
    have hfHw : (SymTerm.app2 f a b).hwVal unspecified env M0 =
        (a.hwVal unspecified env M0).bind fun vx => (b.hwVal unspecified env M0).bind fun vy =>
          f.hwEvalWithInf unspecified env M0 vx vy := by
      cases f <;> try (exact absurd rfl hnotMma)
      all_goals rfl
    rw [hfHw, iha hza, ihb hzb]
    simp only [Option.bind_some]
    cases hd : f.isData
    · have hr : f.rounds = false := fn2_rounds_of_not_isData hd
      have hev : f.evalVal env M0 (.int za) (.int zb) = some (.int z) := by
        rw [Fn2.evalVal_int hd (fun s w hc => by subst hc; simp [Fn2.eval] at hf), hf, Option.map_some]
      exact fn2_hwEvalWithInf_of_some (by rw [fn2_hwEval_of_rounds_false unspecified env M0 f hr, hev])
    · cases f with
      | zbin op t =>
        simp only [Fn2.eval] at hf
        exact fn2_hwEvalWithInf_of_some (by simp [Fn2.hwEval, Fn2.evalVal, hf])
      | zcmp c =>
        simp only [Fn2.eval, Option.some.injEq] at hf; subst hf
        exact fn2_hwEvalWithInf_of_some (by simp [Fn2.hwEval, Fn2.evalVal])
      | _ => rw [Fn2.eval_of_isData hd rfl] at hf; cases hf
  | app3 f a b c iha ihb ihc =>
    intro z h
    by_cases hselp : f = .selp
    · subst hselp
      simp only [SymTerm.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, hbr⟩ := h
      simp only [SymTerm.hwVal, iha hza, Option.bind_eq_bind, Option.bind_some, Val.int.injEq]
      split_ifs at hbr ⊢
      · exact ihb hbr
      · exact ihc hbr
    · have hfEval : (SymTerm.app3 f a b c).eval (intEnvNoCell env) =
          (a.eval (intEnvNoCell env)).bind fun vx => (b.eval (intEnvNoCell env)).bind fun vy =>
            (c.eval (intEnvNoCell env)).bind fun vz => f.eval vx vy vz := by
        cases f <;> try (exact absurd rfl hselp)
        all_goals rfl
      rw [hfEval] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨za, hza, zb, hzb, zc, hzc, hf⟩ := h
      have hd : f.isData = false := by cases f <;> simp [Fn3.isData, Fn3.eval] at hf ⊢
      have hr : f.rounds = false := fn3_rounds_of_not_isData hd
      have hfHw : (SymTerm.app3 f a b c).hwVal unspecified env M0 =
          (a.hwVal unspecified env M0).bind fun vx => (b.hwVal unspecified env M0).bind fun vy =>
            (c.hwVal unspecified env M0).bind fun vz => f.hwEvalWithInf vx vy vz := by
        cases f <;> first | exact absurd rfl hselp | (simp [Fn3.eval] at hf; done) | rfl
      rw [hfHw, iha hza, ihb hzb, ihc hzc]
      simp only [Option.bind_some]
      have hev : f.evalVal (.int za : Val 𝕜) (.int zb) (.int zc) = some (.int z) := by
        rw [Fn3.evalVal_int hd, hf, Option.map_some]
      exact fn3_hwEvalWithInf_of_some (by rw [fn3_hwEval_of_rounds_false f hr, hev])

/-- Key `substBound` bridge for pure integer index expressions (both `evalVal` and `hwVal`). -/
theorem hwVal_substBound_pureInt {allowed : List Var} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, env v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} (ht : isPureIntOver allowed t = true)
    {z : ℤ} (hev : t.evalVal (fun v => if v == .bound k then some (.int c) else env v) M0 = some (.int z)) :
    (substBound k c t).hwVal unspecified env M0 = some (.int z) := by
  have hIntExt : ∀ v ∈ allowed, ∀ val, (if v == .bound k then some (.int c) else env v) = some val →
      ∃ zv : ℤ, val = .int zv := by
    intro v hv val hval
    by_cases hvk : v = .bound k
    · subst hvk; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hval; exact ⟨c, hval.symm⟩
    · simp only [beq_iff_eq, hvk, ↓reduceIte] at hval; exact hInt v hv hvk val hval
  rw [evalVal_eq_map_eval_of_pureIntOver hNoCell hIntExt ht] at hev
  obtain ⟨z', he, hval⟩ := Option.map_eq_some_iff.mp hev
  cases hval
  have hEnvEq : intEnvNoCell (fun v => if v == .bound k then some (.int c) else env v) =
      (fun v => if v == .bound k then some c else intEnvNoCell env v) := by
    funext v
    unfold intEnvNoCell
    split
    · rename_i a w
      have hne : (Var.initCell a w == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
      simp [hne]
    · by_cases hvk : v == .bound k <;> simp [hvk]
  rw [hEnvEq] at he
  exact hwVal_of_eval_noCell (eval_substBound_pureInt (allowed := allowed) (env := intEnvNoCell env) ht he)

/-- Key `substBound` bridge for pure integer index expressions: evaluating `t` with `bound k ↦ c`
equals evaluating `substBound k c t` in `env`. -/
theorem evalVal_substBound_pureInt {allowed : List Var} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, env v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} (ht : isPureIntOver allowed t = true)
    {z : ℤ} (hev : t.evalVal (fun v => if v == .bound k then some (.int c) else env v) M0 = some (.int z)) :
    (substBound k c t).evalVal env M0 = some (.int z) := by
  have hIntExt : ∀ v ∈ allowed, ∀ val, (if v == .bound k then some (.int c) else env v) = some val →
      ∃ zv : ℤ, val = .int zv := by
    intro v hv val hval
    by_cases hvk : v = .bound k
    · subst hvk; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hval; exact ⟨c, hval.symm⟩
    · simp only [beq_iff_eq, hvk, ↓reduceIte] at hval; exact hInt v hv hvk val hval
  rw [evalVal_eq_map_eval_of_pureIntOver hNoCell hIntExt ht] at hev
  obtain ⟨z', he, hval⟩ := Option.map_eq_some_iff.mp hev
  cases hval
  have hEnvEq : intEnvNoCell (fun v => if v == .bound k then some (.int c) else env v) =
      (fun v => if v == .bound k then some c else intEnvNoCell env v) := by
    funext v
    unfold intEnvNoCell
    split
    · rename_i a w
      have hne : (Var.initCell a w == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
      simp [hne]
    · by_cases hvk : v == .bound k <;> simp [hvk]
  rw [hEnvEq] at he
  have hRep := eval_substBound_pureInt (allowed := allowed) (env := intEnvNoCell env) ht he
  refine SymTerm.evalVal_of_eval M0 (fun v zv h => ?_) (fun a w zv h => by simp [intEnvNoCell] at h) _ hRep
  unfold intEnvNoCell at h
  split at h
  · cases h
  · cases h' : env v with
    | none => simp [h'] at h
    | some val => cases val <;> simp_all

/-- `substBound` preserves `indexInts` on pure-integer index lists. -/
theorem indexInts_substBound_pureInt {allowed : List Var} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, env v = some val → ∃ z : ℤ, val = .int z) :
    ∀ {t : SymTerm} {isv : List ℤ}, isPureIntIdxList allowed t = true →
      t.indexInts (fun v => if v == .bound k then some (.int c) else env v) = some isv →
      (substBound k c t).indexInts env = some isv := by
  intro t
  induction t with
  | const z =>
    intro isv ht hi
    cases z with
    | ofNat n =>
      cases n with
      | zero => simpa [substBound, SymTerm.indexInts] using hi
      | succ _ => change false = true at ht; cases ht
    | negSucc _ => change false = true at ht; cases ht
  | app2 f a b _ ihb =>
    intro isv ht hi
    cases f with
    | idxCons =>
      simp only [isPureIntIdxList, Bool.and_eq_true] at ht
      simp only [SymTerm.indexInts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hi
      obtain ⟨za, hza, rest, hrest, rfl⟩ := hi
      have hRest' := ihb ht.2 hrest
      have hza' : (substBound k c a).eval (fun v => match env v with | some (.int z) => some z | _ => none) = some za := by
        apply eval_substBound_pureInt (allowed := allowed) ht.1
        convert hza using 2
        funext v
        by_cases hvk : v == .bound k
        · simp [hvk]
        · simp only [hvk, Bool.false_eq_true, ↓reduceIte]
          cases env v with
          | none => rfl
          | some val => cases val <;> rfl
      have hNotUnkA : substBound k c a ≠ .unknown := by
        intro h; rw [h] at hza'; simp [SymTerm.eval] at hza'
      have hNotUnkB : substBound k c b ≠ .unknown := by
        intro h; rw [h] at hRest'; simp [SymTerm.indexInts] at hRest'
      have hmk : SymTerm.mk2 .idxCons (substBound k c a) (substBound k c b) =
          .app2 .idxCons (substBound k c a) (substBound k c b) := by
        unfold SymTerm.mk2
        split <;> simp_all [Fn2.eval, Fn2.isData]
      simp only [substBound, hmk, SymTerm.indexInts, Option.bind_eq_bind, hRest', Option.bind_some, Option.pure_def]
      have hEvEq : (substBound k c a).eval (fun v => match env v with | some (.int z) => some z | _ => none) = some za := hza'
      calc ((substBound k c a).eval (fun v => match env v with | some (.int z) => some z | _ => none)).bind
            (fun z => some (z :: rest))
          = (some za).bind (fun z => some (z :: rest)) := by congr 1
        _ = some (za :: rest) := rfl
    | _ => simp [isPureIntIdxList] at ht
  | _ => intro _ ht _; simp [isPureIntIdxList] at ht

/-- Whether `t` is a direct call (`wgElemOf`, `familyReadOf`, `readOf`) whose index args are pure int. -/
def isSubstCall (allowed : List Var) : SymTerm → Bool
  | .app3 (.wgElemOf _ _ _) tA kA nA =>
    isPureIntOver allowed tA && isPureIntOver allowed kA && isPureIntOver allowed nA
  | .app3 (.familyReadOf _ _ _) tA kA iA =>
    isPureIntOver allowed tA && isPureIntOver allowed kA && isPureIntIdxList allowed iA
  | .app2 (.readOf _ _ _) tA kA =>
    isPureIntOver allowed tA && isPureIntOver allowed kA
  | _ => false

/-- Whether `t` is safe for transparent `substBound` under `hwVal` (a widened `cvt.f32.{bf16,f16}`
or `decodeFloat` of a direct call, or a direct call itself). -/
def isSubstSafe (allowed : List Var) : SymTerm → Bool
  | .app1 (.cvtData none m (.flt .f32) (.flt ty) dw sw) a =>
    (m == {}) && (ty == .bf16 || ty == .f16) && dw == FTy.f32.width && sw == ty.width && isSubstCall allowed a
  | .app1 (.decodeFloat F) a =>
    (F == .e4m3fn || F == .e5m2) && isSubstCall allowed a
  | t => isSubstCall allowed t

theorem substBound_ne_unknown_of_hwVal_some {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm} {v : Val 𝕜}
    (h : t.hwVal unspecified env M0 = some v) : t ≠ .unknown := by
  intro hu; subst hu; simp [SymTerm.hwVal] at h

theorem evalVal_ne_unknown {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm} {v : Val 𝕜}
    (h : t.evalVal env M0 = some v) : t ≠ .unknown := by
  intro hu; subst hu; simp [SymTerm.evalVal] at h

private theorem hwVal_substBound_call {allowed : List Var} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, env v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} {vH : Val 𝕜} (ht : isSubstCall allowed t = true)
    (hhw : t.hwVal unspecified (fun v => if v == .bound k then some (.int c) else env v) M0 = some vH) :
    (substBound k c t).hwVal unspecified env M0 = some vH ∧
    (∀ srcTy dw sw, SymTerm.mk1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t) =
      .app1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t)) ∧
    (∀ F, SymTerm.mk1 (.decodeFloat F) (substBound k c t) =
      .app1 (.decodeFloat F) (substBound k c t)) := by
  set env' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int c) else env v
  have hIntExt : ∀ v ∈ allowed, ∀ val, env' v = some val → ∃ zv : ℤ, val = .int zv := by
    intro v hv val hval
    by_cases hvk : v = .bound k
    · subst hvk; simp only [env', beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hval; exact ⟨c, hval.symm⟩
    · have hne : (v == .bound k) = false := Bool.eq_false_iff.mpr (by simpa using hvk)
      simp only [env', hne, Bool.false_eq_true, ↓reduceIte] at hval
      exact hInt v hv hvk val hval
  cases t with
  | app2 f a b =>
    cases f with
    | readOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1),
        hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.2), Option.bind_eq_bind] at hhw
      cases ha : a.evalVal env' M0 with
      | none => simp [ha] at hhw
      | some va =>
        cases hb : b.evalVal env' M0 with
        | none => simp [ha, hb] at hhw
        | some vb =>
          simp only [ha, hb, Option.bind_some] at hhw
          have haMap := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hIntExt ht.1
          have hbMap := evalVal_eq_map_eval_of_pureIntOver (M0 := M0) hNoCell hIntExt ht.2
          rw [ha] at haMap; rw [hb] at hbMap
          cases haE : a.eval (intEnvNoCell env') with
          | none => simp [haE] at haMap
          | some tv =>
            cases hbE : b.eval (intEnvNoCell env') with
            | none => simp [hbE] at hbMap
            | some kv =>
              simp only [haE, Option.map_some, Option.some.injEq] at haMap; subst haMap
              simp only [hbE, Option.map_some, Option.some.injEq] at hbMap; subst hbMap
              have ha' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1 ha
              have hb' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.2 hb
              have hna := substBound_ne_unknown_of_hwVal_some ha'
              have hnb := substBound_ne_unknown_of_hwVal_some hb'
              have hmk : SymTerm.mk2 (.readOf g s p) (substBound k c a) (substBound k c b) =
                  .app2 (.readOf g s p) (substBound k c a) (substBound k c b) := by
                unfold SymTerm.mk2; split <;> simp_all [Fn2.eval, Fn2.isData]
              refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl,
                fun _ => by simp only [substBound, hmk]; rfl⟩
              simp only [substBound, hmk, SymTerm.hwVal, ha', hb', Option.bind_eq_bind, Option.bind_some]
              have hne : (Var.readHwAt g s p tv kv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
              simpa [Fn2.hwEvalWithInf, Fn2.hwEval, env', hne] using hhw
    | _ => simp [isSubstCall] at ht
  | app3 f a b d =>
    cases f with
    | wgElemOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1.1),
        hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1.2),
        hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.2), Option.bind_eq_bind] at hhw
      cases ha : a.evalVal env' M0 with
      | none => simp [ha] at hhw
      | some va =>
        cases hb : b.evalVal env' M0 with
        | none => simp [ha, hb] at hhw
        | some vb =>
          cases hd : d.evalVal env' M0 with
          | none => simp [ha, hb, hd] at hhw
          | some vd =>
            simp only [ha, hb, hd, Option.bind_some] at hhw
            cases va <;> try (simp at hhw; done)
            cases vb <;> try (simp at hhw; done)
            cases vd <;> try (simp at hhw; done)
            rename_i tv kv nv
            have ha' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1.1 ha
            have hb' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1.2 hb
            have hd' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.2 hd
            have hna := substBound_ne_unknown_of_hwVal_some ha'
            have hnb := substBound_ne_unknown_of_hwVal_some hb'
            have hnd := substBound_ne_unknown_of_hwVal_some hd'
            have hmk : SymTerm.mk3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) =
                .app3 (.wgElemOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) := by
              unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl,
              fun _ => by simp only [substBound, hmk]; rfl⟩
            simp only [substBound, hmk, SymTerm.hwVal, ha', hb', hd', Option.bind_eq_bind, Option.bind_some]
            have hne : (Var.wgElemHwAt g s p tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
            simpa [env', hne] using hhw
    | familyReadOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1.1),
        hwVal_eq_evalVal _ _ _ _ (isPureIntOver_noRounding ht.1.2), Option.bind_eq_bind] at hhw
      cases ha : a.evalVal env' M0 with
      | none => simp [ha] at hhw
      | some va =>
        cases hb : b.evalVal env' M0 with
        | none => simp [ha, hb] at hhw
        | some vb =>
          cases hd : d.indexInts env' with
          | none => simp [ha, hb, hd] at hhw
          | some isv =>
            simp only [ha, hb, hd, Option.bind_some] at hhw
            cases va <;> try (simp at hhw; done)
            cases vb <;> try (simp at hhw; done)
            rename_i tv kv
            have ha' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1.1 ha
            have hb' := hwVal_substBound_pureInt (unspecified := unspecified) hNoCell hInt ht.1.2 hb
            have hd' := indexInts_substBound_pureInt (M0 := M0) hNoCell hInt ht.2 hd
            have hna := substBound_ne_unknown_of_hwVal_some ha'
            have hnb := substBound_ne_unknown_of_hwVal_some hb'
            have hnd : substBound k c d ≠ .unknown := by
              intro h; rw [h] at hd'; simp [SymTerm.indexInts] at hd'
            have hmk : SymTerm.mk3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) =
                .app3 (.familyReadOf g s p) (substBound k c a) (substBound k c b) (substBound k c d) := by
              unfold SymTerm.mk3; split <;> simp_all [Fn3.eval, Fn3.isData]
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl,
              fun _ => by simp only [substBound, hmk]; rfl⟩
            simp only [substBound, hmk, SymTerm.hwVal, ha', hb', hd', Option.bind_eq_bind, Option.bind_some]
            have hne : (Var.familyHwAt g s p tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
            simpa [env', hne] using hhw
    | _ => simp [isSubstCall] at ht
  | _ => simp [isSubstCall] at ht

/-- Key `hwVal` preservation under `substBound` for dot-product factors (`wgElemOf`, `familyReadOf`,
`readOf`, wrapped in `cvt.f32.{bf16,f16}`). -/
theorem hwVal_substBound_eq {allowed : List Var} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {c : ℤ}
    (hNoCell : ∀ v ∈ allowed, ∀ a w, v ≠ .initCell a w)
    (hInt : ∀ v ∈ allowed, v ≠ .bound k → ∀ val, env v = some val → ∃ z : ℤ, val = .int z)
    {t : SymTerm} {vH : Val 𝕜} (ht : isSubstSafe allowed t = true)
    (hhw : t.hwVal unspecified (fun v => if v == .bound k then some (.int c) else env v) M0 = some vH) :
    (substBound k c t).hwVal unspecified env M0 = some vH := by
  cases t with
  | app1 f a =>
    cases f with
    | cvtData ir m dt st dw sw =>
      cases ir with
      | some _ => simp [isSubstSafe, isSubstCall] at ht
      | none =>
        cases dt with
        | flt dstTy =>
          cases dstTy with
          | f32 =>
            cases st with
            | flt srcTy =>
              simp only [isSubstSafe, Bool.and_eq_true, beq_iff_eq] at ht
              obtain ⟨⟨⟨⟨hm, _⟩, _⟩, _⟩, hcall⟩ := ht
              subst hm
              simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hhw
              obtain ⟨va, hva, hfn⟩ := hhw
              obtain ⟨hva', hmk, _⟩ := hwVal_substBound_call hNoCell hInt hcall hva
              simp only [substBound, hmk srcTy dw sw, SymTerm.hwVal, hva', Option.bind_eq_bind,
                Option.bind_some, hfn]
            | _ => simp [isSubstSafe, isSubstCall] at ht
          | _ => simp [isSubstSafe, isSubstCall] at ht
        | _ => simp [isSubstSafe, isSubstCall] at ht
    | decodeFloat F =>
      simp only [isSubstSafe, Bool.and_eq_true] at ht
      simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hhw
      obtain ⟨va, hva, hfn⟩ := hhw
      obtain ⟨hva', _, hmk⟩ := hwVal_substBound_call hNoCell hInt ht.2 hva
      simp only [substBound, hmk F, SymTerm.hwVal, hva', Option.bind_eq_bind,
        Option.bind_some, hfn]
    | _ => simp [isSubstSafe, isSubstCall] at ht
  | app2 f a b => exact (hwVal_substBound_call hNoCell hInt ht hhw).1
  | app3 f a b d => exact (hwVal_substBound_call hNoCell hInt ht hhw).1
  | _ => simp [isSubstSafe, isSubstCall] at ht

/-- Pure integer index terms contain no `.reduce` binder. -/
theorem isPureIntOver_hasReduce_false {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntOver allowed t = true → SymTerm.hasReduce t = false
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, h => by simp [isPureIntOver] at h
  | .app1 _ a, h => by
    simp only [isPureIntOver, Bool.and_eq_true] at h
    simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false h.2]
  | .app2 f a b, h => by
    obtain ⟨_, _, _, ha, hb⟩ := isPureIntOver_app2 h
    simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false ha, isPureIntOver_hasReduce_false hb]
  | .app3 f a b c, h => by
    obtain ⟨_, hnr, ha, hb, hc⟩ := isPureIntOver_app3 h
    cases f with
    | reduce op k => exact absurd rfl (hnr op k)
    | _ => simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false ha, isPureIntOver_hasReduce_false hb, isPureIntOver_hasReduce_false hc]

theorem isPureIntIdxList_hasReduce_false {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntIdxList allowed t = true → SymTerm.hasReduce t = false := by
  intro t
  induction t with
  | const z => intro _; rfl
  | app2 f a b _ ihb =>
    intro h
    cases f with
    | idxCons =>
      simp only [isPureIntIdxList, Bool.and_eq_true] at h
      simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false h.1, ihb h.2]
    | _ => simp [isPureIntIdxList] at h
  | var _ | unknown | app1 _ _ | app3 _ _ _ _ => intro h; simp [isPureIntIdxList] at h

theorem isSubstCall_hasReduce_false {allowed : List Var} {t : SymTerm}
    (ht : isSubstCall allowed t = true) : SymTerm.hasReduce t = false := by
  cases t with
  | app3 f a b c =>
    cases f with
    | wgElemOf _ _ _ =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false ht.1.1, isPureIntOver_hasReduce_false ht.1.2, isPureIntOver_hasReduce_false ht.2]
    | familyReadOf _ _ _ =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false ht.1.1, isPureIntOver_hasReduce_false ht.1.2, isPureIntIdxList_hasReduce_false ht.2]
    | _ => simp [isSubstCall] at ht
  | app2 f a b =>
    cases f with
    | readOf _ _ _ =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false ht.1, isPureIntOver_hasReduce_false ht.2]
    | _ => simp [isSubstCall] at ht
  | _ => simp [isSubstCall] at ht

theorem isSubstSafe_hasReduce_false {allowed : List Var} {t : SymTerm}
    (ht : isSubstSafe allowed t = true) : SymTerm.hasReduce t = false := by
  cases t with
  | app1 f a =>
    cases f with
    | cvtData ext m dst src dw sw =>
      cases ext <;> cases dst <;> cases src <;> try (simp [isSubstSafe, isSubstCall] at ht)
      rename_i dt st
      cases dt with
      | f32 =>
        simp only [isSubstSafe, Bool.and_eq_true] at ht
        simp [SymTerm.hasReduce, isSubstCall_hasReduce_false ht.2]
      | _ => simp [isSubstSafe, isSubstCall] at ht
    | decodeFloat F =>
      simp only [isSubstSafe, Bool.and_eq_true] at ht
      simp [SymTerm.hasReduce, isSubstCall_hasReduce_false ht.2]
    | _ => simp [isSubstSafe, isSubstCall] at ht
  | app2 _ _ _ | app3 _ _ _ _ => exact isSubstCall_hasReduce_false ht
  | _ => simp [isSubstSafe, isSubstCall] at ht

/-- `SymTerm.replaceSimple` for `bound k ↦ const c` is definitionally identical to `substBound k c`. -/
theorem replaceSimple_eq_substBound (k : Nat) (c : ℤ) :
    ∀ t : SymTerm, SymTerm.replaceSimple (fun v => if v == .bound k then some (.const c) else none) t = substBound k c t
  | .const _ => rfl
  | .var v => by
    simp only [SymTerm.replaceSimple, substBound]
    by_cases hv : v == .bound k <;> simp [hv]
  | .unknown => rfl
  | .app1 f a => by simp only [SymTerm.replaceSimple, substBound, replaceSimple_eq_substBound k c a]
  | .app2 f a b => by simp only [SymTerm.replaceSimple, substBound, replaceSimple_eq_substBound k c a, replaceSimple_eq_substBound k c b]
  | .app3 f a b d => by simp only [SymTerm.replaceSimple, substBound, replaceSimple_eq_substBound k c a, replaceSimple_eq_substBound k c b, replaceSimple_eq_substBound k c d]

/-- For any `isSubstSafe` dot-product factor, `SymTerm.replace (bound k ↦ const c)` equals `substBound k c`
for EVERY `c : ℤ` (no runtime `DecidableEq SymTerm` / `structHash` check needed in `by decide`). -/
theorem replace_eq_substBound_of_isSubstSafe {allowed : List Var} {k : Nat} {c : ℤ} {t : SymTerm}
    (ht : isSubstSafe allowed t = true) :
    (t.replace fun v => if v == .bound k then some (.const c) else none) = substBound k c t := by
  simp only [SymTerm.replace, isSubstSafe_hasReduce_false ht, Bool.not_false, ↓reduceIte]
  exact replaceSimple_eq_substBound k c t

/-- Unified TensorCore dot-product predicate carrying BOTH `DyEst` bounds (`eA, eB`) and
magnitude-scaled `MagDyEst` bounds (`mA, mB`) across all `n` factor pairs. -/
def UniformDotDyMagHolds (sites : List Nat) (ty : FTy) (n : Nat)
    (eA eB : DyEst) (mA mB : MagDyEst)
    (unspecified : Unspecified 𝕜) (envS envHw : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (d : SymTerm) : Prop :=
  (ty = .bf16 ∨ ty = .f16 ∨ ty = .f32) ∧
  (0 : 𝕜) ≤ eA.rel.toField ∧ (0 : 𝕜) ≤ eA.abs.toField ∧
  (0 : 𝕜) ≤ eB.rel.toField ∧ (0 : 𝕜) ≤ eB.abs.toField ∧
  (0 : 𝕜) ≤ mA.mag.toField ∧ (0 : 𝕜) ≤ mA.abs.toField ∧ (0 : 𝕜) ≤ mA.magHi.toField ∧
  (0 : 𝕜) ≤ mB.mag.toField ∧ (0 : 𝕜) ≤ mB.abs.toField ∧ (0 : 𝕜) ≤ mB.magHi.toField ∧
  ∀ vD : Val 𝕜, shiftVal sites unspecified envS envHw M0 d = some vD →
    ∃ (psEx psHw ms : List (𝕜 × 𝕜))
      (hEx : psEx.length = n) (hHw : psHw.length = n) (hMs : ms.length = n),
      d.hwProducts unspecified envHw M0 = some (ty, psHw) ∧
      FP.ofVal .fp32 vD = some (((psEx.map fun p => p.1 * p.2).sum : 𝕜) : ExtReal 𝕜) ∧
      ∀ j (hj : j < n),
        eA.lo.toField ≤ (psEx[j]'(by omega)).1 ∧ (psEx[j]'(by omega)).1 ≤ eA.hi.toField ∧
        |(psHw[j]'(by omega)).1 - (psEx[j]'(by omega)).1| ≤
          eA.rel.toField * |(psEx[j]'(by omega)).1| + eA.abs.toField ∧
        |(psEx[j]'(by omega)).1| ≤ (ms[j]'(by omega)).1 ∧ (ms[j]'(by omega)).1 ≤ mA.magHi.toField ∧
        |(psHw[j]'(by omega)).1 - (psEx[j]'(by omega)).1| ≤
          mA.mag.toField * (ms[j]'(by omega)).1 + mA.abs.toField ∧
        eB.lo.toField ≤ (psEx[j]'(by omega)).2 ∧ (psEx[j]'(by omega)).2 ≤ eB.hi.toField ∧
        |(psHw[j]'(by omega)).2 - (psEx[j]'(by omega)).2| ≤
          eB.rel.toField * |(psEx[j]'(by omega)).2| + eB.abs.toField ∧
        |(psEx[j]'(by omega)).2| ≤ (ms[j]'(by omega)).2 ∧ (ms[j]'(by omega)).2 ≤ mB.magHi.toField ∧
        |(psHw[j]'(by omega)).2 - (psEx[j]'(by omega)).2| ≤
          mB.mag.toField * (ms[j]'(by omega)).2 + mB.abs.toField

/-- Allowed integer variables inside a `.reduce .msum` dot-product factor's index expressions. -/
def dotAllowedVars (S : KernelNumericsSummary) (d : ReadDefSummary) (k : Nat) : List Var :=
  .bound k :: .tid :: .iter d.depth :: d.indices ++
    (S.intParams.map fun p => .param p.1 p.2.1) ++
    (S.sregRanges.map fun s => .sreg s.1)

/-- Decidable check for `rule_shift_familyDot_reduceMsum_dyMag`. -/
def checkReduceMsumDot (S : KernelNumericsSummary) (d : ReadDefSummary) (k : Nat) (lo hi : ℤ)
    (ty : FTy) (x y : SymTerm) : Bool :=
  let n := (hi - lo).toNat
  let allowed := dotAllowedVars S d k
  decide (0 < n) &&
  decide (lo + (n : ℤ) = hi) &&
  (ty == .bf16 || ty == .f16 || ty == .f32) &&
  d.indices.all isLocalVar &&
  symTermEq d.body (.app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y)) &&
  (widenedElem? x == some ty) &&
  (widenedElem? y == some ty) &&
  !readsMath x && !readsMath y &&
  isSubstSafe allowed x && isSubstSafe allowed y

private theorem msumOf_fadd_exact {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {vs : List (Option (Val 𝕜))} {vD : Val 𝕜},
      msumOf (fun a b => Fn2.mmaSum.evalVal env M0 a b) vs = some vD →
      (∀ o ∈ vs, ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜)) →
      ∃ rs : List 𝕜, ∃ hlen : rs.length = vs.length,
        FP.ofVal .fp32 vD = some ((rs.sum : 𝕜) : ExtReal 𝕜) ∧
        ∀ j (hj : j < vs.length), ∃ vj : Val 𝕜, vs[j]'hj = some vj ∧
          FP.ofVal .fp32 vj = some ((rs[j]'(by omega) : 𝕜) : ExtReal 𝕜) := by
  intro vs
  cases vs with
  | nil => intro vD h _; simp [msumOf] at h
  | cons v0 rest =>
    intro vD h hfin
    simp only [msumOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u0, hu0, hfold⟩ := h
    subst hu0
    obtain ⟨r0, hr0⟩ := hfin (some u0) (List.mem_cons_self ..) u0 rfl
    have hgen : ∀ (l : List (Option (Val 𝕜))) (acc vOut : Val 𝕜) (rAcc : 𝕜),
        FP.ofVal .fp32 acc = some (rAcc : ExtReal 𝕜) →
        (∀ o ∈ l, ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜)) →
        l.foldlM (init := acc) (fun a b => do Fn2.mmaSum.evalVal env M0 a (← b)) = some vOut →
        ∃ rs : List 𝕜, ∃ hlen : rs.length = l.length,
          FP.ofVal .fp32 vOut = some (((rAcc + rs.sum : 𝕜)) : ExtReal 𝕜) ∧
          ∀ j (hj : j < l.length), ∃ vj : Val 𝕜, l[j]'hj = some vj ∧
            FP.ofVal .fp32 vj = some ((rs[j]'(by omega) : 𝕜) : ExtReal 𝕜) := by
      intro l
      induction l with
      | nil =>
        intro acc vOut rAcc hacc _ hf
        simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hf; subst hf
        exact ⟨[], rfl, by simpa using hacc, fun j hj => by simp at hj⟩
      | cons o os ih =>
        intro acc vOut rAcc hacc hfinL hf
        simp only [List.foldlM_cons, Bind.bind, Option.bind_eq_some_iff] at hf
        obtain ⟨v1, hv1, hrest⟩ := hf
        cases o with
        | none => simp at hv1
        | some vo =>
          obtain ⟨_, hEq, hv1⟩ := hv1
          injection hEq with hEq; subst hEq
          have hvo : some vo = some vo := rfl
          obtain ⟨rb, hrb⟩ := hfinL (some vo) (List.mem_cons_self ..) vo rfl
          rw [evalVal_mmaSum_eq_fadd, evalVal_fbin_exact env M0 .add {} rfl .f32 acc vo,
              exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hacc,
              elem_of_ofVal (ty := .f32) rfl hrb, Option.bind_some, Option.bind_some] at hv1
          simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hv1
          subst hv1
          obtain ⟨rs, hlen, hvOut, hitem⟩ :=
            ih _ vOut (rAcc + rb) (by simp [FP.ofVal, FTy.fmt])
              (fun o' ho' => hfinL o' (List.mem_cons_of_mem _ ho')) hrest
          refine ⟨rb :: rs, by simp [hlen], ?_, fun j hj => ?_⟩
          · rw [hvOut, List.sum_cons]; congr 1; congr 1; congr 1; ring
          · cases j with
            | zero => exact ⟨vo, hvo, hrb⟩
            | succ j' => exact hitem j' (by simp only [List.length_cons] at hj; omega)
    obtain ⟨rs, hlen, hvOut, hitem⟩ :=
      hgen rest u0 vD r0 hr0 (fun o' ho' => hfin o' (List.mem_cons_of_mem _ ho')) hfold
    refine ⟨r0 :: rs, by simp [hlen], by simpa [List.sum_cons] using hvOut, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨u0, rfl, hr0⟩
    | succ j' => exact hitem j' (by simpa using hj)

private theorem dotAllowedVars_noCell_int {S : KernelNumericsSummary} {d : ReadDefSummary} {k : Nat}
    {envHw0 : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin envHw0 M0)
    (hloc : d.indices.all isLocalVar = true)
    (tv kv : ℤ) (isv : List ℤ) (hlen : isv.length = d.indices.length) :
    (∀ v ∈ dotAllowedVars S d k, ∀ a w, v ≠ .initCell a w) ∧
    (∀ v ∈ dotAllowedVars S d k, v ≠ .bound k → ∀ val,
      envAtIndices envHw0 d.depth tv kv d.indices isv v = some val → ∃ z : ℤ, val = .int z) := by
  have hmemIdx : ∀ v ∈ d.indices, ∃ z : ℤ, (d.indices.zip isv).lookup v = some z := by
    intro v hv
    have hgo : ∀ (vs : List Var) (zs : List ℤ), zs.length = vs.length → v ∈ vs →
        ∃ z : ℤ, (vs.zip zs).lookup v = some z := by
      intro vs
      induction vs with
      | nil => intro _ _ h; cases h
      | cons a as ih =>
        intro zs hz hmem
        cases zs with
        | nil => simp at hz
        | cons z0 zs' =>
          simp only [List.zip_cons_cons, List.lookup]
          by_cases hva : v == a
          · exact ⟨z0, by simp [hva]⟩
          · simp only [hva]
            have hne : v ≠ a := fun h => hva (beq_iff_eq.mpr h)
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact absurd rfl hne
            · exact ih zs' (by simpa using hz) htl
    exact hgo d.indices isv hlen hv
  have hag : EnvGlobalAgree envHw0 (envAtIndices envHw0 d.depth tv kv d.indices isv) :=
    (EnvGlobalAgree.refl envHw0).envAtIndices d.depth tv kv hloc isv
  constructor
  · intro v hv a w hEq; subst hEq
    simp only [dotAllowedVars, List.mem_append, List.mem_cons, List.mem_map] at hv
    rcases hv with (((h | h | h | h) | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> try (cases h; done)
    have hl := List.all_eq_true.mp hloc _ h; simp [isLocalVar] at hl
  · intro v hv hne val hval
    simp only [dotAllowedVars, List.mem_append, List.mem_cons, List.mem_map] at hv
    rcases hv with (((rfl | rfl | rfl | hvIdx) | ⟨p, hp, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact absurd rfl hne
    · cases hl : (d.indices.zip isv).lookup .tid with
      | some z => simp only [envAtIndices, hl, Option.some.injEq] at hval; exact ⟨z, hval.symm⟩
      | none => simp only [envAtIndices, envAt, hl, ↓reduceIte, Option.some.injEq] at hval; exact ⟨tv, hval.symm⟩
    · cases hl : (d.indices.zip isv).lookup (.iter d.depth) with
      | some z => simp only [envAtIndices, hl, Option.some.injEq] at hval; exact ⟨z, hval.symm⟩
      | none =>
        have hneIt : Var.iter d.depth ≠ .tid := by intro h; cases h
        simp only [envAtIndices, envAt, hl, hneIt, ↓reduceIte, Option.some.injEq] at hval
        exact ⟨kv, hval.symm⟩
    · obtain ⟨z, hz⟩ := hmemIdx v hvIdx
      simp only [envAtIndices, hz, Option.some.injEq] at hval
      exact ⟨z, hval.symm⟩
    · cases hfind : S.intParams.find? (fun q => q.1 == p.1 && q.2.1 == p.2.1) with
      | none =>
        have hfalse := List.find?_eq_none.mp hfind p hp
        simp at hfalse
      | some q =>
        have h1 := hparams.2.1 p.1 p.2.1 q.2.2.1 q.2.2.2
          (by simp [KernelNumericsSummary.intParamRange, hfind]) val
          (by simp only [SymTerm.evalVal]; rw [hag (.param p.1 p.2.1) rfl] at hval; exact hval)
        obtain ⟨n, rfl, _⟩ := h1
        exact ⟨n, rfl⟩
    · have h1 := hparams.2.2.1 s.1 s.2.1 s.2.2 hs val
        (by simp only [SymTerm.evalVal]; rw [hag (.sreg s.1) rfl] at hval; exact hval)
      obtain ⟨n, rfl, _⟩ := h1
      exact ⟨n, rfl⟩

private theorem readExpShift_eq_self_of_isSubstCall {sites : List Nat} {allowed : List Var}
    {t : SymTerm} (ht : isSubstCall allowed t = true) :
    readExpShift sites t = t := by
  cases t with
  | app2 f a b =>
    cases f with
    | readOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [readExpShift, readExpShiftChildren,
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.2)]
    | _ => simp [isSubstCall] at ht
  | app3 f a b d =>
    cases f with
    | wgElemOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      simp only [readExpShift, readExpShiftChildren,
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.1),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.2),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.2)]
    | familyReadOf g s p =>
      simp only [isSubstCall, Bool.and_eq_true] at ht
      have hiNr : d.noRounding = true := by
        induction d with
        | const _ => rfl
        | app2 f' x y ihx ihy =>
          cases f' with
          | idxCons =>
            simp only [isPureIntIdxList, Bool.and_eq_true] at ht
            simp [SymTerm.noRounding, Fn2.rounds, isPureIntOver_noRounding ht.2.1, ihy ⟨ht.1, ht.2.2⟩]
          | _ => simp [isPureIntIdxList] at ht
        | _ => simp [isPureIntIdxList] at ht
      simp only [readExpShift, readExpShiftChildren,
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.1),
        readExpShift_eq_self_of_noRounding (isPureIntOver_noRounding ht.1.2),
        readExpShift_eq_self_of_noRounding hiNr]
    | _ => simp [isSubstCall] at ht
  | _ => simp [isSubstCall] at ht

private theorem readExpShift_eq_self_of_isSubstSafe {sites : List Nat} {allowed : List Var}
    {t : SymTerm} (ht : isSubstSafe allowed t = true) :
    readExpShift sites t = t := by
  cases t with
  | app1 f a =>
    cases f with
    | cvtData g m dst src dw sw =>
      cases g <;> cases dst <;> cases src <;>
        try (simp [isSubstSafe, isSubstCall] at ht; done)
      rename_i dstF srcF
      cases dstF <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
      simp only [isSubstSafe, Bool.and_eq_true] at ht
      have haEq := readExpShift_eq_self_of_isSubstCall (sites := sites) ht.2
      simp only [readExpShift, readExpShiftChildren, haEq]
    | decodeFloat _ =>
      simp only [isSubstSafe, Bool.and_eq_true] at ht
      have haEq := readExpShift_eq_self_of_isSubstCall (sites := sites) ht.2
      simp only [readExpShift, readExpShiftChildren, haEq]
    | _ => exact readExpShift_eq_self_of_isSubstCall (allowed := allowed) ht
  | _ => exact readExpShift_eq_self_of_isSubstCall (allowed := allowed) ht

/-- Rule: calling a `.reduce .msum` dot-product `familyDef` (`Σmma j ∈ [lo, hi), mul.f32(x, y)`)
directly yields `UniformDotDyMagHolds` from ONE quantified bound on `x` and ONE on `y`
(no 16× unrolling). -/
theorem rule_shift_familyDot_reduceMsum_dyMag {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin envHw0 M0)
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {k : Nat} {lo hi : ℤ} {ty : FTy} {x y : SymTerm}
    {eA eB : DyEst} {mA mB : MagDyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hchk : checkReduceMsumDot S d k lo hi ty x y = true)
    (hx : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x ∧
      ShiftMagHolds S.shiftSites mA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x)
    (hy : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eB unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 y ∧
      ShiftMagHolds S.shiftSites mB unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 y) :
    UniformDotDyMagHolds S.shiftSites ty (hi - lo).toNat eA eB mA mB unspecified envS envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  unfold checkReduceMsumDot at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnPos, hloHi⟩, htyOr⟩, hloc⟩, hbodyEq⟩, hwx⟩, hwy⟩, hnmX⟩, hnmY⟩, hsafeX⟩, hsafeY⟩ := hchk
  have hbody : d.body = .app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y) :=
    symTermEq_eq hbodyEq
  have h0x := hx 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
  have h0y := hy 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
  set n := (hi - lo).toNat
  have hdp : dotPairs d.body = some (ty, (List.range n).map fun (i : ℕ) =>
      (x.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none,
       y.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none)) := by
    rw [hbody]
    simp only [dotPairs, guard, Pure.pure, Bind.bind, hwx, hwy, ↓reduceIte,
      Option.bind_some, List.map_cons, List.map_nil, n]
    congr 1; congr 1
    induction (List.range (hi - lo).toNat) with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  have htyOr' : ty = .bf16 ∨ ty = .f16 ∨ ty = .f32 := by
    rcases htyOr with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  refine ⟨htyOr', h0x.1.1, h0x.1.2.1, h0y.1.1, h0y.1.2.1,
    h0x.2.1, h0x.2.2.1, h0x.2.2.2.1, h0y.2.1, h0y.2.2.1, h0y.2.2.2.1, fun vD hvD => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvD
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvD
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvD
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvD
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hvD
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hvD
        cases vt <;> try (simp at hvD)
        cases vk <;> try (simp at hvD)
        rename_i tv kv
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen, hbody] at hvD
        simp only [shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind, Option.bind_some] at hvD
        have hRng : (do let a ← List.range (hi - lo).toNat; pure (a : ℤ)) =
            (List.range n).map (fun a : ℕ => (a : ℤ)) := by
          simp only [Bind.bind, Pure.pure, List.bind_eq_flatMap, List.pure_def, n]
          induction (List.range (hi - lo).toNat) with
          | nil => rfl
          | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
        rw [hRng, List.map_map] at hvD
        have hrxEq : readExpShift S.shiftSites x = x := readExpShift_eq_self_of_isSubstSafe hsafeX
        have hryEq : readExpShift S.shiftSites y = y := readExpShift_eq_self_of_isSubstSafe hsafeY
        set envS' := envAtIndices envS0 d.depth tv kv d.indices isv
        set envH' := envAtIndices envHw0 d.depth tv kv d.indices isv
        have hAllFin : ∀ o ∈ ((List.range n).map fun i : ℕ =>
            shiftEvalVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0
              (readExpShift S.shiftSites (.app2 (.fbin .mul {} .f32) x y))),
            ∀ vj, o = some vj → ∃ r : 𝕜, FP.ofVal .fp32 vj = some (r : ExtReal 𝕜) := by
          intro o ho vj heq
          rw [List.mem_map] at ho
          obtain ⟨i, hiMem, rfl⟩ := ho
          rw [List.mem_range] at hiMem
          have hnmMul : readsMath (.app2 (.fbin .mul {} .f32) x y) = false := by
            cases x with
            | app1 f _ => cases f <;> simp [widenedElem?] at hwx <;> rfl
            | app3 f _ _ _ => cases f <;> simp [widenedElem?] at hwx <;> rfl
            | _ => simp [widenedElem?] at hwx
          rw [readExpShift_of_readsMath_false hnmMul rfl, readExpShiftChildren, hrxEq, hryEq] at heq
          simp only [shiftEvalVal, Bind.bind] at heq
          rw [Option.bind_eq_some_iff] at heq
          obtain ⟨vx, hvx, heq⟩ := heq
          rw [Option.bind_eq_some_iff] at heq
          obtain ⟨vy, hvy, hmul⟩ := heq
          have hxi := (hx tv kv isv hlen (lo + (i : ℤ)) (by omega) (by omega)).1
          have hyi := (hy tv kv isv hlen (lo + (i : ℤ)) (by omega) (by omega)).1
          have hvx' : shiftVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0 x = some vx := by
            simp only [shiftVal, hrxEq]; exact hvx
          have hvy' : shiftVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0 y = some vy := by
            simp only [shiftVal, hryEq]; exact hvy
          obtain ⟨exA, _, _, _, hofA, _⟩ := hxi.2.2 vx hvx'
          obtain ⟨exB, _, _, _, hofB, _⟩ := hyi.2.2 vy hvy'
          rw [evalVal_fbin_exact _ M0 .mul {} rfl .f32 vx vy, exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofA, elem_of_ofVal (ty := .f32) rfl hofB] at hmul
          simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
          subst hmul; exact ⟨exA * exB, by simp [FP.ofVal, FTy.fmt]⟩
        obtain ⟨rs, hLenRs, hofD, hTerm⟩ := msumOf_fadd_exact hvD hAllFin
        rw [List.length_map, List.length_range] at hLenRs
        -- Extract per-index `(aEx, bEx)`, `(aHw, bHw)`, `(mA_j, mB_j)` and match `FamilyDotRuns`
        obtain ⟨hNoCell, hIntH⟩ := dotAllowedVars_noCell_int hparams hloc tv kv isv hlen
        have hPerIdx : ∀ i (hi' : i < n),
            ∃ (aEx bEx aHw bHw mAj mBj : 𝕜) (vHa vHb : Val 𝕜),
              rs[i]'(by omega) = aEx * bEx ∧
              (x.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHa ∧
              FP.ofVal .fp32 vHa = some (aHw : ExtReal 𝕜) ∧
              (y.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHb ∧
              FP.ofVal .fp32 vHb = some (bHw : ExtReal 𝕜) ∧
              eA.lo.toField ≤ aEx ∧ aEx ≤ eA.hi.toField ∧
              |aHw - aEx| ≤ eA.rel.toField * |aEx| + eA.abs.toField ∧
              |aEx| ≤ mAj ∧ mAj ≤ mA.magHi.toField ∧
              |aHw - aEx| ≤ mA.mag.toField * mAj + mA.abs.toField ∧
              eB.lo.toField ≤ bEx ∧ bEx ≤ eB.hi.toField ∧
              |bHw - bEx| ≤ eB.rel.toField * |bEx| + eB.abs.toField ∧
              |bEx| ≤ mBj ∧ mBj ≤ mB.magHi.toField ∧
              |bHw - bEx| ≤ mB.mag.toField * mBj + mB.abs.toField := by
          intro i hi'
          obtain ⟨vj, hvj, hofVj⟩ := hTerm i (by simp [hi'])
          simp only [List.getElem_map, List.getElem_range] at hvj
          have hnmMul : readsMath (.app2 (.fbin .mul {} .f32) x y) = false := by
            cases x with
            | app1 f _ => cases f <;> simp [widenedElem?] at hwx <;> rfl
            | app3 f _ _ _ => cases f <;> simp [widenedElem?] at hwx <;> rfl
            | _ => simp [widenedElem?] at hwx
          rw [readExpShift_of_readsMath_false hnmMul rfl, readExpShiftChildren, hrxEq, hryEq] at hvj
          simp only [shiftEvalVal, Function.comp_apply, Bind.bind, Option.bind_eq_bind] at hvj
          rw [Option.bind_eq_some_iff] at hvj
          obtain ⟨vx, hvx, hvj⟩ := hvj
          rw [Option.bind_eq_some_iff] at hvj
          obtain ⟨vy, hvy, hmul⟩ := hvj
          have hvx' : shiftVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0 x = some vx := by
            simp only [shiftVal, hrxEq]; exact hvx
          have hvy' : shiftVal S.shiftSites unspecified
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envS' v)
              (fun v => if v == .bound k then some (.int (lo + (i : ℤ))) else envH' v) M0 y = some vy := by
            simp only [shiftVal, hryEq]; exact hvy
          have hxi := hx tv kv isv hlen (lo + i) (by omega) (by omega)
          have hyi := hy tv kv isv hlen (lo + i) (by omega) (by omega)
          obtain ⟨aEx, aHw, vHa, haHw, hofAE, hofAH, hALo, hAHi, hAErr⟩ := hxi.1.2.2 vx hvx'
          obtain ⟨aEx2, aHw2, mAj, vHa2, haHw2, hofAE2, hofAH2, hAM, hAMhi, hAMErr⟩ := hxi.2.2.2.2 vx hvx'
          rw [haHw, Option.some.injEq] at haHw2; subst haHw2
          rw [hofAE, Option.some.injEq] at hofAE2; have := WithTop.coe_inj.mp (WithBot.coe_inj.mp hofAE2); subst this
          rw [hofAH, Option.some.injEq] at hofAH2; have := WithTop.coe_inj.mp (WithBot.coe_inj.mp hofAH2); subst this
          obtain ⟨bEx, bHw, vHb, hbHw, hofBE, hofBH, hBLo, hBHi, hBErr⟩ := hyi.1.2.2 vy hvy'
          obtain ⟨bEx2, bHw2, mBj, vHb2, hbHw2, hofBE2, hofBH2, hBM, hBMhi, hBMErr⟩ := hyi.2.2.2.2 vy hvy'
          rw [hbHw, Option.some.injEq] at hbHw2; subst hbHw2
          rw [hofBE, Option.some.injEq] at hofBE2; have := WithTop.coe_inj.mp (WithBot.coe_inj.mp hofBE2); subst this
          rw [hofBH, Option.some.injEq] at hofBH2; have := WithTop.coe_inj.mp (WithBot.coe_inj.mp hofBH2); subst this
          rw [evalVal_fbin_exact _ M0 .mul {} rfl .f32 vx vy, exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofBE] at hmul
          simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
          subst hmul
          simp only [FP.ofVal, FTy.fmt, ↓reduceIte, Option.some.injEq] at hofVj
          have hrsEq : rs[i]'(by omega) = aEx * bEx := (WithTop.coe_inj.mp (WithBot.coe_inj.mp hofVj)).symm
          have haRepHw : (x.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHa := by
            rw [replace_eq_substBound_of_isSubstSafe hsafeX]
            exact hwVal_substBound_eq hNoCell hIntH hsafeX haHw
          have hbRepHw : (y.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHb := by
            rw [replace_eq_substBound_of_isSubstSafe hsafeY]
            exact hwVal_substBound_eq hNoCell hIntH hsafeY hbHw
          exact ⟨aEx, bEx, aHw, bHw, mAj, mBj, vHa, vHb, hrsEq, haRepHw, hofAH, hbRepHw, hofBH,
            hALo, hAHi, hAErr, hAM, hAMhi, hAMErr, hBLo, hBHi, hBErr, hBM, hBMhi, hBMErr⟩
        -- Assemble `psEx`, `psHw`, `ms` by classical choice over `Fin n`
        choose fAEx fBEx fAHw fBHw fMA fMB fVHa fVHb hAll using hPerIdx
        let psEx : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fAEx j.1 j.2, fBEx j.1 j.2)
        let psHw : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fAHw j.1 j.2, fBHw j.1 j.2)
        let ms : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fMA j.1 j.2, fMB j.1 j.2)
        have hExLen : psEx.length = n := by simp [psEx]
        have hHwLen : psHw.length = n := by simp [psHw]
        have hMsLen : ms.length = n := by simp [ms]
        have hSumEq : (psEx.map fun p => p.1 * p.2).sum = rs.sum := by
          congr 1
          apply List.ext_getElem (by simp [psEx, hLenRs])
          intro j hj1 hj2
          simp only [psEx, List.getElem_map, List.getElem_finRange]
          exact (hAll j (by simpa [psEx] using hj1)).1.symm
        obtain ⟨⟨code, hcode, htyEnv⟩, hlenEnv, hfacEnv⟩ := (hruns.2.2.2.2.2.2.1 d hd).1 ty _ hdp
        have hHwProds : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwProducts
            unspecified envHw M0 = some (ty, psHw) := by
          simp only [SymTerm.hwProducts, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyDotTyAt d.group d.site d.part) rfl, htyEnv]
          simp only [Option.bind_some]
          rw [hagH (.familyDotLenAt d.group d.site d.part) rfl, hlenEnv]
          simp only [List.length_map, List.length_range, Int.toNat_natCast, Option.bind_some]
          set stepM : ℕ → Option (𝕜 × 𝕜) := fun j =>
            (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun vf =>
            (FP.ofVal .fp32 vf).bind fun ef =>
            match ef.toReal? with
            | some x =>
              (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vt =>
              (FP.ofVal .fp32 vt).bind fun et =>
              match et.toReal? with
              | some y => some (x, y)
              | none => none
            | none => none
          have hMapM : (List.range n).mapM stepM = some psHw := by
            have hEachM : ∀ j (hj : j < n), stepM j = some (psHw[j]'(by omega)) := by
              intro j hj
              have hfac := hfacEnv tv kv isv hlen j (by simp [hj])
              simp only [List.getElem_map, List.getElem_range] at hfac
              have hSpec := hAll j hj
              simp only [stepM]
              rw [hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) rfl, hfac.1, hSpec.2.1,
                  hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) rfl, hfac.2, hSpec.2.2.2.1]
              simp [hSpec.2.2.1, hSpec.2.2.2.2.1, psHw]
            have hTake : ∀ m (hm : m ≤ n), (List.range m).mapM stepM = some (psHw.take m) := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ m ihm =>
                intro hm
                rw [List.range_succ, List.mapM_append, ihm (by omega), List.mapM_cons, List.mapM_nil,
                    hEachM m (by omega), List.take_succ_eq_append_getElem (by omega)]
                rfl
            have h := hTake n le_rfl
            have htk : psHw.take n = psHw := by rw [← hHwLen, List.take_length]
            rwa [htk] at h
          have hFunEq : (fun j =>
              (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun vf =>
              (FP.ofVal .fp32 vf).bind fun ef =>
              match ef.toReal? with
              | some x =>
                (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vt =>
                (FP.ofVal .fp32 vt).bind fun et =>
                match et.toReal? with
                | some y => pure (x, y)
                | _ => none
              | _ => none) = stepM := by
            funext j; simp only [stepM]
            cases envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) with
            | none => rfl
            | some vf =>
              simp only [Option.bind_some]
              cases FP.ofVal .fp32 vf with
              | none => rfl
              | some ef =>
                simp only [Option.bind_some]
                cases ef.toReal? with
                | none => rfl
                | some x =>
                  cases envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) with
                  | none => rfl
                  | some vt =>
                    simp only [Option.bind_some]
                    cases FP.ofVal .fp32 vt with
                    | none => rfl
                    | some et =>
                      simp only [Option.bind_some]
                      cases et.toReal? <;> rfl
          rcases htyOr with (rfl | rfl) | rfl
          · simp [dotTyCode] at hcode; subst hcode
            simp only [show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
            convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FTy.bf16, ps)) = some (FTy.bf16, psHw) by
              rw [hMapM]; rfl) using 2
            exact congrArg (fun f => (List.range n).mapM f) hFunEq
          · simp [dotTyCode] at hcode; subst hcode
            simp only [↓reduceIte]
            convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FTy.f16, ps)) = some (FTy.f16, psHw) by
              rw [hMapM]; rfl) using 2
            exact congrArg (fun f => (List.range n).mapM f) hFunEq
          · simp [dotTyCode] at hcode; subst hcode
            simp only [show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte]
            convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FTy.f32, ps)) = some (FTy.f32, psHw) by
              rw [hMapM]; rfl) using 2
            exact congrArg (fun f => (List.range n).mapM f) hFunEq
        refine ⟨psEx, psHw, ms, hExLen, hHwLen, hMsLen, hHwProds, by rwa [hSumEq], fun j hj => ?_⟩
        have hSpec := hAll j hj
        simpa [psEx, psHw, ms] using hSpec.2.2.2.2.2

theorem EnvShiftAgree.setBound {envS envHw : Var → Option (Val 𝕜)}
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ) :
    EnvShiftAgree (fun v => if v == .bound k then some (.int j) else envS v)
                  (fun v => if v == .bound k then some (.int j) else envHw v) := by
  intro v hv
  by_cases hvk : v == .bound k
  · simp [hvk]
  · simp only [hvk, Bool.false_eq_true, ↓reduceIte]
    exact hsh v hv

/-- Rule: paired `(ShiftDyHolds, ShiftMagHolds)` for `wgElemOf` under a `.bound k ↦ j` extension
of `envS`/`envHw` (used inside `rule_shift_familyDot_reduceMsum_dyMag`). -/
theorem rule_shift_wgCall_inBound {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    (hbody : ∀ tv kv nv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) ∧
    ShiftMagHolds S.shiftSites m unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := fun v hv => by
    by_cases hvk : v == .bound k <;> simp [envS', envH', hvk, hsh v hv]
  have h0 := hbody 0 0 0
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS' envH' M0 (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) = some vE →
      ∃ tv kv nv : ℤ,
        shiftVal S.shiftSites unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 d.body = some vE ∧
        (SymTerm.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg).hwVal unspecified envH' M0 =
          d.body.hwVal unspecified (envAtElem envHw0 d.depth tv kv nv) M0 := by
    intro vE hvE
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hkNoR hkNe
    have hnEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hnNoR hnNe
    simp only [shiftVal] at htEq hkEq hnEq
    rw [htEq, hkEq, hnEq] at hvE
    cases htE : tArg.evalVal envH' M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : kArg.evalVal envH' M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        cases hnE : nArg.evalVal envH' M0 with
        | none => simp [htE, hkE, hnE] at hvE
        | some vn =>
          simp only [htE, hkE, hnE, Option.bind_some] at hvE
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          cases vn <;> try (simp at hvE)
          rename_i tv kv nv
          have hneS : (Var.wgElemAt d.group d.site d.part tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          have hneH : (Var.wgElemHwAt d.group d.site d.part tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          simp only [envS', hneS, Bool.false_eq_true, ↓reduceIte] at hvE
          rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl, hshRuns.2.2.1 d hd tv kv nv] at hvE
          refine ⟨tv, kv, nv, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
            Option.bind_eq_bind, Option.bind_some, envH', hneH, Bool.false_eq_true, ↓reduceIte]
          rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl, (hruns.2.2.2.1 d hd tv kv nv).2]
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, nv, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv nv).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, nv, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv nv).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Rule: paired `(ShiftDyHolds, ShiftMagHolds)` for `readOf` under a `.bound k ↦ j` extension
of `envS`/`envHw` (used inside dot-product reductions). -/
theorem rule_shift_readCall_inBound {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hbody : ∀ tv kv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app2 (.readOf d.group d.site d.part) tArg kArg) ∧
    ShiftMagHolds S.shiftSites m unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := fun v hv => by
    by_cases hvk : v = .bound k
    · subst hvk; simp [envS', envH']
    · simp [envS', envH', hvk, hsh v hv]
  have h0 := hbody 0 0
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS' envH' M0 (.app2 (.readOf d.group d.site d.part) tArg kArg) = some vE →
      ∃ tv kv : ℤ,
        shiftVal S.shiftSites unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 d.body = some vE ∧
        (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwVal unspecified envH' M0 =
          d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 := by
    intro vE hvE
    obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hvE
    rw [shiftVal_of_noRounding hsh' htNoR htNe] at hvt
    rw [shiftVal_of_noRounding hsh' hkNoR hkNe] at hvk
    cases vt <;> try (simp [Fn2.evalVal] at hf)
    cases vk <;> try (simp [Fn2.evalVal] at hf)
    rename_i tv kv
    have hneS : (Var.readAt d.group d.site d.part tv kv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
    have hneH : (Var.readHwAt d.group d.site d.part tv kv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
    simp only [envS', hneS, Bool.false_eq_true, ↓reduceIte] at hf
    rw [hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv] at hf
    refine ⟨tv, kv, hf, ?_⟩
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt,
      hwVal_eq_evalVal _ _ _ _ hkNoR, hvk, Option.bind_eq_bind, Option.bind_some]
    cases hdb : d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 with
    | none =>
      simp only [Fn2.hwEvalWithInf, Fn2.hwEval, envH', hneH, Bool.false_eq_true, ↓reduceIte,
        hagH (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2, hdb]; rfl
    | some vH =>
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, envH', hneH, Bool.false_eq_true, ↓reduceIte,
        hagH (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2, hdb]
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Rule: paired `(ShiftDyHolds, ShiftMagHolds)` for `familyReadOf` under a `.bound k ↦ j` extension
of `envS`/`envHw` (used inside `rule_shift_familyDot_reduceMsum_dyMag`). -/
theorem rule_shift_familyCall_inBound {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (k : Nat) (j : ℤ)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftDyHolds S.shiftSites e unspecified (envAtIndices envS0 d.depth tv kv d.indices isv) (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified (envAtIndices envS0 d.depth tv kv d.indices isv) (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) ∧
    ShiftMagHolds S.shiftSites m unspecified
      (fun v => if v == .bound k then some (.int j) else envS v)
      (fun v => if v == .bound k then some (.int j) else envHw v) M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  set envS' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envS v
  set envH' : Var → Option (Val 𝕜) := fun v => if v == .bound k then some (.int j) else envHw v
  have hsh' : EnvShiftAgree envS' envH' := fun v hv => by
    by_cases hvk : v == .bound k <;> simp [envS', envH', hvk, hsh v hv]
  have h0 := hbody 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS' envH' M0 (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) = some vE →
      ∃ tv kv : ℤ, ∃ isv : List ℤ, isv.length = d.indices.length ∧
        shiftVal S.shiftSites unspecified (envAtIndices envS0 d.depth tv kv d.indices isv) (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal unspecified envH' M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hvE
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hkNoR hkNe
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvE
    cases htE : tArg.evalVal envH' M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : kArg.evalVal envH' M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        cases hiE : iArg.indexInts envS' with
        | none => simp [htE, hkE, hiE] at hvE
        | some isv =>
          simp only [htE, hkE, hiE, Option.bind_some] at hvE
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          rename_i tv kv
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envH' = some isv := by rwa [← indexInts_of_shiftAgree hsh' hiNe]
          have hneS : (Var.familyAt d.group d.site d.part tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          have hneH : (Var.familyHwAt d.group d.site d.part tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          simp only [envS', hneS, Bool.false_eq_true, ↓reduceIte] at hvE
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, isv, hlen, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH,
            Option.bind_eq_bind, Option.bind_some, envH', hneH, Bool.false_eq_true, ↓reduceIte]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv isv hlen).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv isv hlen).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

end ReduceMsumDotRules

/-! ## 4. TensorCore `mmaAcc` Magnitude-Scaled & Dyadic Rules -/

section MmaAccDyMagRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- TensorCore `FDA(25)` relative step factor `((n + 1) * 2^-25 * (1 + 2^-23)) + 2^-23`. -/
def mmaStepRelDy (n : Nat) : Dy :=
  (((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).add (Dy.pow2 (-23))

/-- TensorCore `FDA(25)` additive step floor `((n + 1) * 2^-25 * (1 + 2^-23)) * pad + 2^-148`. -/
def mmaStepAbsDy (ty : FTy) (n : Nat) (eA eB : DyEst) : Dy :=
  let hwSzA := eA.size.add ((eA.rel.mul eA.size).add eA.abs)
  let hwSzB := eB.size.add ((eB.rel.mul eB.size).add eB.abs)
  let emin := Dy.pow2 ty.fmt.emin
  let pad := (Dy.pow2 FloatFormat.fp32.emin).max ((emin.mul (hwSzA.add hwSzB)).add (emin.mul emin))
  ((((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).mul pad).add (Dy.pow2 (-148))

/-- Effective per-factor magnitude estimate entering `fusedDotAdd`: unchanged for `bf16`/`f16`;
for `f32` (TF32 tensor core), composes hardware TF32 input truncation `2^-10 · |x| + 2^-136`. -/
def mmaEffMag (ty : FTy) (m : MagDyEst) : MagDyEst :=
  if ty == .f32 then
    let u := Dy.pow2 (-10)
    let eta := Dy.pow2 (-136)
    ⟨(u.mul (Dy.one.add m.mag)).add m.mag,
     ((Dy.one.add u).mul m.abs).add eta,
     m.magHi⟩
  else m

theorem mmaEffMag_magHi (ty : FTy) (m : MagDyEst) : (mmaEffMag ty m).magHi = m.magHi := by
  unfold mmaEffMag; split_ifs <;> rfl

theorem mmaEffMag_nonneg {ty : FTy} {m : MagDyEst}
    (hm : (0 : 𝕜) ≤ m.mag.toField) (ha : (0 : 𝕜) ≤ m.abs.toField) (hh : (0 : 𝕜) ≤ m.magHi.toField) :
    (0 : 𝕜) ≤ (mmaEffMag ty m).mag.toField ∧ (0 : 𝕜) ≤ (mmaEffMag ty m).abs.toField ∧
    (0 : 𝕜) ≤ (mmaEffMag ty m).magHi.toField := by
  unfold mmaEffMag
  split_ifs
  · refine ⟨?_, ?_, hh⟩
    · simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]; positivity
    · simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]; positivity
  · exact ⟨hm, ha, hh⟩

/-- Product magnitude-relative error `mA.mag + mB.mag + mA.mag * mB.mag`. -/
def mmaProdMagDy (mA mB : MagDyEst) : Dy :=
  mA.mag.add (mB.mag.add (mA.mag.mul mB.mag))

/-- Product additive error for `MagDyEst`. -/
def mmaProdAbsDy (mA mB : MagDyEst) : Dy :=
  (mA.abs.mul mB.magHi).add ((mB.abs.mul mA.magHi).add
    (((mA.mag.mul mB.abs).mul mA.magHi).add
    (((mB.mag.mul mA.abs).mul mB.magHi).add (mA.abs.mul mB.abs))))

/-- Check deriving `DyEst` from `MagDyEst`: `[-m.magHi, m.magHi]` with `abs ≥ m.mag * m.magHi + m.abs`. -/
def checkDyOfMag (m : MagDyEst) (e : DyEst) : Bool :=
  m.valid && e.valid &&
  e.lo.le m.magHi.neg && m.magHi.le e.hi &&
  ((m.mag.mul m.magHi).add m.abs).le e.abs

/-- Rule: derive `ShiftDyHolds` from `ShiftMagHolds` (`[-magHi, magHi]`, `abs = mag * magHi + abs`). -/
theorem rule_shift_dyOfMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {m : MagDyEst} {e : DyEst} {t : SymTerm}
    (hchk : checkDyOfMag m e = true)
    (hm : ShiftMagHolds sites m unspecified envS envHw M0 F t) :
    ShiftDyHolds sites e unspecified envS envHw M0 F t := by
  simp only [checkDyOfMag, MagDyEst.valid, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨_, ⟨⟨her, hea⟩, _⟩⟩, hlo⟩, hhi⟩, habs⟩ := hchk
  refine ⟨Dy.nonneg_sound her, Dy.nonneg_sound hea, fun vE hvE => ?_⟩
  obtain ⟨ex, hw, M, vH, hhw, hofE, hofH, hexM, hMhi, herr⟩ := hm.2.2.2 vE hvE
  have hExLe : |ex| ≤ m.magHi.toField := hexM.trans hMhi
  have hBounds := abs_le.mp hExLe
  have hlo' : (e.lo.toField : 𝕜) ≤ -(m.magHi.toField : 𝕜) := by simpa [Dy.toField_neg] using Dy.le_sound (𝕜 := 𝕜) hlo
  have hhi' : (m.magHi.toField : 𝕜) ≤ (e.hi.toField : 𝕜) := Dy.le_sound (𝕜 := 𝕜) hhi
  have habs' : (m.mag.toField : 𝕜) * m.magHi.toField + m.abs.toField ≤ e.abs.toField := by
    simpa [Dy.toField_add, Dy.toField_mul] using Dy.le_sound (𝕜 := 𝕜) habs
  have hmul : m.mag.toField * M ≤ m.mag.toField * m.magHi.toField := mul_le_mul_of_nonneg_left hMhi hm.1
  have hrel0 : 0 ≤ e.rel.toField * |ex| := mul_nonneg (Dy.nonneg_sound her) (abs_nonneg _)
  exact ⟨ex, hw, vH, hhw, hofE, hofH, by linarith, by linarith, by linarith⟩

/-- Core single-step TensorCore `mmaAcc c d` lemma for magnitude-scaled error.
Given `c` with `(mcMag, mcAbs, mcHi)` and `d` satisfying `UniformDotDyMagHolds`,
produces the exact next magnitude witness `M_next = Mc + Σ mA_j * mB_j` and proves `|rHw - exSum|`
with coefficient `g * max mcMag mProd + stepRel` and additive floor `g * (mcAbs + n * aProd) + stepAbs`. -/
theorem mmaAcc_mag_step {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} {n : Nat} {c d : SymTerm}
    {eA eB : DyEst} {mA mB : MagDyEst}
    (hd : UniformDotDyMagHolds sites ty n eA eB mA mB unspecified envS envHw M0 d)
    {cMag cAbs cHi : 𝕜} (hcMag0 : 0 ≤ cMag) (hcAbs0 : 0 ≤ cAbs)
    (hMax : cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) +
      ((1 + (mmaStepRelDy n).toField) * max cMag (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField + (mmaStepRelDy n).toField) *
        (cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
      ((1 + (mmaStepRelDy n).toField) * (cAbs + (n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
        (mmaStepAbsDy ty n eA eB).toField) ≤ FloatFormat.fp32.maxFinite)
    (hc : ∀ vc : Val 𝕜, shiftVal sites unspecified envS envHw M0 c = some vc →
      ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), c.hwVal unspecified envHw M0 = some vcHw ∧
        FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
        |cEx| ≤ Mc ∧ Mc ≤ cHi ∧ |cHw - cEx| ≤ cMag * Mc + cAbs) :
    ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc c d) = some vE →
      ∃ (exSum rHw Mnext : 𝕜) (vH : Val 𝕜), (SymTerm.app2 .mmaAcc c d).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (exSum : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vH = some (rHw : ExtReal 𝕜) ∧
        |exSum| ≤ Mnext ∧
        Mnext ≤ cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
        |rHw - exSum| ≤
          ((1 + (mmaStepRelDy n).toField) * max cMag (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField + (mmaStepRelDy n).toField) * Mnext +
          ((1 + (mmaStepRelDy n).toField) * (cAbs + (n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
            (mmaStepAbsDy ty n eA eB).toField) := by
  intro vE hvE
  obtain ⟨vc, vd, hvc, hvd, hf⟩ := shiftVal_app2_some rfl hvE
  obtain ⟨cEx, cHw, Mc, vcHw, hcHw, hcOfE, hcOfH, hcM, hcMhi, hcErr⟩ := hc vc hvc
  obtain ⟨psEx, psHw, ms, hLE, hLH, hLM, hdHw, hdOfE, hItem⟩ := hd.2.2.2.2.2.2.2.2.2.2.2 vd hvd
  rw [evalVal_mmaAcc_eq_fadd, evalVal_fbin_exact envS M0 .add {} rfl .f32 vc vd,
    exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hcOfE, elem_of_ofVal (ty := .f32) rfl hdOfE,
    Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  have hmAM0 := hd.2.2.2.2.2.1; have hmAA0 := hd.2.2.2.2.2.2.1; have hmAH0 := hd.2.2.2.2.2.2.2.1
  have hmBM0 := hd.2.2.2.2.2.2.2.2.1; have hmBA0 := hd.2.2.2.2.2.2.2.2.2.1; have hmBH0 := hd.2.2.2.2.2.2.2.2.2.2.1
  have heAR0 := hd.2.1; have heAA0 := hd.2.2.1; have heBR0 := hd.2.2.2.1; have heBA0 := hd.2.2.2.2.1
  set mAe := mmaEffMag ty mA
  set mBe := mmaEffMag ty mB
  obtain ⟨hmAeM0, hmAeA0, hmAeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty) hmAM0 hmAA0 hmAH0
  obtain ⟨hmBeM0, hmBeA0, hmBeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty) hmBM0 hmBA0 hmBH0
  have hmAeHi : mAe.magHi = mA.magHi := mmaEffMag_magHi ty mA
  have hmBeHi : mBe.magHi = mB.magHi := mmaEffMag_magHi ty mB
  -- Hardware products entering `fusedDotAdd` (for TF32, truncated to 10-bit mantissa)
  set psHw' : List (𝕜 × 𝕜) := if ty = .f32 then psHw.map fun (a, b) => (tf32Trunc a, tf32Trunc b) else psHw
  have hLH' : psHw'.length = n := by dsimp [psHw']; split_ifs <;> simp [hLH]
  have hFdaEq : fusedDotAddFor 25 ty cHw psHw = fusedDotAdd 25 ty cHw psHw' := by
    unfold fusedDotAddFor; dsimp [psHw']; split_ifs with h
    · subst h; rfl
    · rfl
  -- Per-element sums over `j < n`
  set mProd : 𝕜 := (mmaProdMagDy mAe mBe).toField
  set aProd : 𝕜 := (mmaProdAbsDy mAe mBe).toField
  set hwSzA : 𝕜 := eA.size.toField + (eA.rel.toField * eA.size.toField + eA.abs.toField)
  set hwSzB : 𝕜 := eB.size.toField + (eB.rel.toField * eB.size.toField + eB.abs.toField)
  have hPerSum :
      (∀ p ∈ psHw', |p.1| ≤ hwSzA ∧ |p.2| ≤ hwSzB) ∧
      |(psEx.map fun p => p.1 * p.2).sum| ≤ (ms.map fun p => p.1 * p.2).sum ∧
      (ms.map fun p => p.1 * p.2).sum ≤ (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
      0 ≤ (ms.map fun p => p.1 * p.2).sum ∧
      |(psHw'.map fun p => p.1 * p.2).sum - (psEx.map fun p => p.1 * p.2).sum| ≤
        mProd * (ms.map fun p => p.1 * p.2).sum + (n : 𝕜) * aProd ∧
      (psHw'.map fun p => |p.1 * p.2|).sum ≤
        (1 + mProd) * (ms.map fun p => p.1 * p.2).sum + (n : 𝕜) * aProd := by
    have hEach : ∀ j (hj : j < n),
        |(psHw'[j]'(by omega)).1| ≤ hwSzA ∧ |(psHw'[j]'(by omega)).2| ≤ hwSzB ∧
        |(psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2| ≤ (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ∧
        (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ≤ mA.magHi.toField * mB.magHi.toField ∧
        0 ≤ (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ∧
        |(psHw'[j]'(by omega)).1 * (psHw'[j]'(by omega)).2 - (psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2| ≤
          mProd * ((ms[j]'(by omega)).1 * (ms[j]'(by omega)).2) + aProd := by
      intro j hj
      obtain ⟨hALo, hAHi, hAE, hAM, hAMhi, hAME, hBLo, hBHi, hBE, hBM, hBMhi, hBME⟩ := hItem j hj
      set ax := (psEx[j]'(by omega)).1; set bx := (psEx[j]'(by omega)).2
      set ah0 := (psHw[j]'(by omega)).1; set bh0 := (psHw[j]'(by omega)).2
      set ah := (psHw'[j]'(by omega)).1; set bh := (psHw'[j]'(by omega)).2
      set ma := (ms[j]'(by omega)).1; set mb := (ms[j]'(by omega)).2
      have hma0 : 0 ≤ ma := le_trans (abs_nonneg ax) hAM
      have hmb0 : 0 ≤ mb := le_trans (abs_nonneg bx) hBM
      have haSz : |ax| ≤ eA.size.toField := DyEst.abs_le_size hALo hAHi
      have hbSz : |bx| ≤ eB.size.toField := DyEst.abs_le_size hBLo hBHi
      have hah0Sz : |ah0| ≤ hwSzA := by
        have := abs_sub_abs_le_abs_sub ah0 ax
        have := mul_le_mul_of_nonneg_left haSz heAR0
        linarith
      have hbh0Sz : |bh0| ≤ hwSzB := by
        have := abs_sub_abs_le_abs_sub bh0 bx
        have := mul_le_mul_of_nonneg_left hbSz heBR0
        linarith
      have hEffA : |ah| ≤ hwSzA ∧ |ah - ax| ≤ mAe.mag.toField * ma + mAe.abs.toField := by
        by_cases hty : ty = .f32
        · have hahEq : ah = tf32Trunc ah0 := by simp [ah, ah0, psHw', hty]
          rw [hahEq]
          refine ⟨(abs_tf32Trunc_le ah0).trans hah0Sz, ?_⟩
          have htr := abs_tf32Trunc_sub_le ah0
          have htri := abs_sub_le (tf32Trunc ah0) ah0 ax
          have hah0Le : |ah0| ≤ (1 + mA.mag.toField) * ma + mA.abs.toField := by
            have := abs_sub_abs_le_abs_sub ah0 ax; linarith
          have hmulU : (2 : 𝕜) ^ (-10 : ℤ) * |ah0| ≤ (2 : 𝕜) ^ (-10 : ℤ) * ((1 + mA.mag.toField) * ma + mA.abs.toField) :=
            mul_le_mul_of_nonneg_left hah0Le (by positivity)
          simp only [mAe, mmaEffMag, hty, beq_self_eq_true, ↓reduceIte,
            Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]
          linarith
        · have hahEq : ah = ah0 := by simp [ah, ah0, psHw', hty]
          have hmEq : mAe = mA := by simp [mAe, mmaEffMag, hty]
          rw [hahEq, hmEq]; exact ⟨hah0Sz, hAME⟩
      have hEffB : |bh| ≤ hwSzB ∧ |bh - bx| ≤ mBe.mag.toField * mb + mBe.abs.toField := by
        by_cases hty : ty = .f32
        · have hbhEq : bh = tf32Trunc bh0 := by simp [bh, bh0, psHw', hty]
          rw [hbhEq]
          refine ⟨(abs_tf32Trunc_le bh0).trans hbh0Sz, ?_⟩
          have htr := abs_tf32Trunc_sub_le bh0
          have htri := abs_sub_le (tf32Trunc bh0) bh0 bx
          have hbh0Le : |bh0| ≤ (1 + mB.mag.toField) * mb + mB.abs.toField := by
            have := abs_sub_abs_le_abs_sub bh0 bx; linarith
          have hmulU : (2 : 𝕜) ^ (-10 : ℤ) * |bh0| ≤ (2 : 𝕜) ^ (-10 : ℤ) * ((1 + mB.mag.toField) * mb + mB.abs.toField) :=
            mul_le_mul_of_nonneg_left hbh0Le (by positivity)
          simp only [mBe, mmaEffMag, hty, beq_self_eq_true, ↓reduceIte,
            Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]
          linarith
        · have hbhEq : bh = bh0 := by simp [bh, bh0, psHw', hty]
          have hmEq : mBe = mB := by simp [mBe, mmaEffMag, hty]
          rw [hbhEq, hmEq]; exact ⟨hbh0Sz, hBME⟩
      have hahSz := hEffA.1; have hAME' := hEffA.2
      have hbhSz := hEffB.1; have hBME' := hEffB.2
      have hProdM : |ax * bx| ≤ ma * mb := by rw [abs_mul]; exact mul_le_mul hAM hBM (abs_nonneg _) hma0
      have hProdHi : ma * mb ≤ mA.magHi.toField * mB.magHi.toField := mul_le_mul hAMhi hBMhi hmb0 hmAH0
      have hMulErr : |ah * bh - ax * bx| ≤ mProd * (ma * mb) + aProd := by
        simp only [mProd, aProd, mmaProdMagDy, mmaProdAbsDy, hmAeHi, hmBeHi, Dy.toField_add, Dy.toField_mul]
        have hbase := abs_mul_sub_mul_le ax bx ah bh
        have h1 : |bx| * |ah - ax| ≤ mb * (mAe.mag.toField * ma + mAe.abs.toField) := mul_le_mul hBM hAME' (abs_nonneg _) hmb0
        have h2 : |ax| * |bh - bx| ≤ ma * (mBe.mag.toField * mb + mBe.abs.toField) := mul_le_mul hAM hBME' (abs_nonneg _) hma0
        have h3 : |ah - ax| * |bh - bx| ≤ (mAe.mag.toField * ma + mAe.abs.toField) * (mBe.mag.toField * mb + mBe.abs.toField) :=
          mul_le_mul hAME' hBME' (abs_nonneg _) (by positivity)
        have h4 : mAe.abs.toField * mb ≤ mAe.abs.toField * mB.magHi.toField := mul_le_mul_of_nonneg_left hBMhi hmAeA0
        have h5 : mBe.abs.toField * ma ≤ mBe.abs.toField * mA.magHi.toField := mul_le_mul_of_nonneg_left hAMhi hmBeA0
        have h6 : mAe.mag.toField * mBe.abs.toField * ma ≤ mAe.mag.toField * mBe.abs.toField * mA.magHi.toField :=
          mul_le_mul_of_nonneg_left hAMhi (mul_nonneg hmAeM0 hmBeA0)
        have h7 : mBe.mag.toField * mAe.abs.toField * mb ≤ mBe.mag.toField * mAe.abs.toField * mB.magHi.toField :=
          mul_le_mul_of_nonneg_left hBMhi (mul_nonneg hmBeM0 hmAeA0)
        have hexp :
            mb * (mAe.mag.toField * ma + mAe.abs.toField) +
            ma * (mBe.mag.toField * mb + mBe.abs.toField) +
            (mAe.mag.toField * ma + mAe.abs.toField) * (mBe.mag.toField * mb + mBe.abs.toField) =
            (mAe.mag.toField + (mBe.mag.toField + mAe.mag.toField * mBe.mag.toField)) * (ma * mb) +
            mAe.abs.toField * mb + mBe.abs.toField * ma +
            mAe.mag.toField * mBe.abs.toField * ma + mBe.mag.toField * mAe.abs.toField * mb +
            mAe.abs.toField * mBe.abs.toField := by ring
        linarith only [hbase, h1, h2, h3, h4, h5, h6, h7, hexp]
      exact ⟨hahSz, hbhSz, hProdM, hProdHi, mul_nonneg hma0 hmb0, hMulErr⟩
    -- Sum induction over `k ≤ n`
    have hInd : ∀ (k : Nat) (hk : k ≤ n),
        |((psEx.take k).map fun p => p.1 * p.2).sum| ≤ ((ms.take k).map fun p => p.1 * p.2).sum ∧
        ((ms.take k).map fun p => p.1 * p.2).sum ≤ (k : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
        0 ≤ ((ms.take k).map fun p => p.1 * p.2).sum ∧
        |((psHw'.take k).map fun p => p.1 * p.2).sum - ((psEx.take k).map fun p => p.1 * p.2).sum| ≤
          mProd * ((ms.take k).map fun p => p.1 * p.2).sum + (k : 𝕜) * aProd ∧
        ((psHw'.take k).map fun p => |p.1 * p.2|).sum ≤
          (1 + mProd) * ((ms.take k).map fun p => p.1 * p.2).sum + (k : 𝕜) * aProd := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
        obtain ⟨_, _, e3, e4, e5, e6⟩ := hEach k (by omega)
        rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
            List.take_succ_eq_append_getElem (by omega)]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
          add_zero, Nat.cast_add, Nat.cast_one]
        have hHwAbsK : |(psHw'[k]'(by omega)).1 * (psHw'[k]'(by omega)).2| ≤
            (1 + mProd) * ((ms[k]'(by omega)).1 * (ms[k]'(by omega)).2) + aProd := by
          have := abs_sub_abs_le_abs_sub ((psHw'[k]'(by omega)).1 * (psHw'[k]'(by omega)).2)
            ((psEx[k]'(by omega)).1 * (psEx[k]'(by omega)).2)
          linarith
        refine ⟨(abs_add_le _ _).trans (by linarith), by linarith, by linarith, ?_, by linarith⟩
        have htri := abs_add_sub_add_le ((psEx.take k).map fun p => p.1 * p.2).sum
          ((psEx[k]'(by omega)).1 * (psEx[k]'(by omega)).2)
          ((psHw'.take k).map fun p => p.1 * p.2).sum
          ((psHw'[k]'(by omega)).1 * (psHw'[k]'(by omega)).2)
        linarith
    have hFull := hInd n le_rfl
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hFull
    refine ⟨fun p hp => ?_, hFull⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨(hEach j (by omega)).1, (hEach j (by omega)).2.1⟩
  obtain ⟨hHwAB, hExSumM, hMsHi, hMs0, hOpDiff, hHwAbsSum⟩ := hPerSum
  set Ms : 𝕜 := (ms.map fun p => p.1 * p.2).sum
  set Mnext : 𝕜 := Mc + Ms
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg cEx) hcM
  have hMnext0 : 0 ≤ Mnext := add_nonneg hMc0 hMs0
  set pad : 𝕜 := max ((2 : 𝕜) ^ FloatFormat.fp32.emin)
    ((2 : 𝕜) ^ ty.fmt.emin * (hwSzA + hwSzB) + (2 : 𝕜) ^ ty.fmt.emin * (2 : 𝕜) ^ ty.fmt.emin)
  have hFda := abs_fusedDotAdd_sub_le 25 ty cHw psHw' hwSzA hwSzB pad
    (fun p hp => (hHwAB p hp).1) (fun p hp => (hHwAB p hp).2) (le_max_left _ _) (le_max_right _ _)
  rw [hLH'] at hFda
  have hFp32P : (FloatFormat.fp32.p : ℤ) = 24 := by decide
  have hFp32Emin : FloatFormat.fp32.emin = -126 := by decide
  rw [hFp32P, hFp32Emin] at hFda
  set sRel : 𝕜 := (mmaStepRelDy n).toField
  set sAbs : 𝕜 := (mmaStepAbsDy ty n eA eB).toField
  have hsRelEq : sRel = ((n : 𝕜) + 1) * (2 : 𝕜) ^ (-25 : ℤ) * (1 + (2 : 𝕜) ^ (-23 : ℤ)) + (2 : 𝕜) ^ (-23 : ℤ) := by
    simp only [sRel, mmaStepRelDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsAbsEq : sAbs = ((n : 𝕜) + 1) * (2 : 𝕜) ^ (-25 : ℤ) * (1 + (2 : 𝕜) ^ (-23 : ℤ)) * pad + (2 : 𝕜) ^ (-148 : ℤ) := by
    simp only [sAbs, mmaStepAbsDy, pad, hwSzA, hwSzB, Dy.toField_add, Dy.toField_mul, Dy.toField_one,
      Dy.toField_pow2, Dy.toField_ofInt, Dy.toField_max, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsRel0 : 0 ≤ sRel := by rw [hsRelEq]; positivity
  set fdaVal : 𝕜 := fusedDotAdd 25 ty cHw psHw'
  set exSum : 𝕜 := cEx + (psEx.map fun p => p.1 * p.2).sum
  set hwSum : 𝕜 := cHw + (psHw'.map fun p => p.1 * p.2).sum
  have hcHwAbs : |cHw| ≤ (1 + cMag) * Mc + cAbs := by
    have := abs_sub_abs_le_abs_sub cHw cEx; linarith
  have hSub2 : (2 : 𝕜) ^ (-149 : ℤ) + (2 : 𝕜) ^ (-149 : ℤ) = (2 : 𝕜) ^ (-148 : ℤ) := by norm_num
  have hFdaDiff : |fdaVal - exSum| + (2 : 𝕜) ^ (-149 : ℤ) ≤
      ((1 + sRel) * max cMag mProd + sRel) * Mnext +
      ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by
    have hTri1 : |fdaVal - exSum| ≤ |fdaVal - hwSum| + |hwSum - exSum| := by
      have := abs_add_le (fdaVal - hwSum) (hwSum - exSum); rwa [sub_add_sub_cancel] at this
    have hOp : |hwSum - exSum| ≤ cMag * Mc + mProd * Ms + (cAbs + (n : 𝕜) * aProd) := by
      have heq : hwSum - exSum = (cHw - cEx) + ((psHw'.map fun p => p.1 * p.2).sum - (psEx.map fun p => p.1 * p.2).sum) := by
        simp [hwSum, exSum]; ring
      rw [heq]; exact (abs_add_le _ _).trans (by linarith)
    have hSizeLe : |cHw| + (psHw'.map fun p => |p.1 * p.2|).sum ≤
        (1 + cMag) * Mc + (1 + mProd) * Ms + (cAbs + (n : 𝕜) * aProd) := by linarith
    have hMul := mul_le_mul_of_nonneg_left hSizeLe hsRel0
    have h1 : cMag * Mc ≤ max cMag mProd * Mc := mul_le_mul_of_nonneg_right (le_max_left _ _) hMc0
    have h2 : mProd * Ms ≤ max cMag mProd * Ms := mul_le_mul_of_nonneg_right (le_max_right _ _) hMs0
    have hFda' : |fdaVal - hwSum| + (2 : 𝕜) ^ (-149 : ℤ) ≤
        sRel * (|cHw| + (psHw'.map fun p => |p.1 * p.2|).sum) + sAbs := by
      rw [hsRelEq, hsAbsEq]; norm_num at hFda ⊢; linarith [hFda, hSub2]
    have hExp : (1 + sRel) * (cMag * Mc + mProd * Ms) ≤ (1 + sRel) * (max cMag mProd * Mnext) := by
      have : cMag * Mc + mProd * Ms ≤ max cMag mProd * Mnext := by simp only [Mnext]; linarith only [h1, h2]
      exact mul_le_mul_of_nonneg_left this (by linarith only [hsRel0])
    have hAlg :
        sRel * ((1 + cMag) * Mc + (1 + mProd) * Ms + (cAbs + (n : 𝕜) * aProd)) + sAbs +
        (cMag * Mc + mProd * Ms + (cAbs + (n : 𝕜) * aProd)) =
        (1 + sRel) * (cMag * Mc + mProd * Ms) + sRel * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by simp only [Mnext]; ring
    have hAlg2 :
        (1 + sRel) * (max cMag mProd * Mnext) + sRel * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) =
        ((1 + sRel) * max cMag mProd + sRel) * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by ring
    linarith only [hTri1, hOp, hFda', hMul, hExp, hAlg, hAlg2]
  have hExM : |exSum| ≤ Mnext := (abs_add_le _ _).trans (by linarith)
  have hMnextHi : Mnext ≤ cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) := by linarith
  have hFdaMax : |fdaVal| ≤ FloatFormat.fp32.maxFinite := by
    have htri := abs_sub_abs_le_abs_sub fdaVal exSum
    have hCoef0 : 0 ≤ (1 + sRel) * max cMag mProd + sRel := by
      have : 0 ≤ max cMag mProd := le_max_of_le_left hcMag0
      positivity
    have hMulHi := mul_le_mul_of_nonneg_left hMnextHi hCoef0
    have h2pos : (0 : 𝕜) ≤ (2 : 𝕜) ^ (-149 : ℤ) := by positivity
    linarith
  obtain ⟨rHw, hrHw⟩ := fit_some_of_abs_le .f32 false hFdaMax
  have hFitErr := fit_exact_le .f32 false hFdaMax hrHw
  have hSubEq : ((Dy.flushEta .fp32 false).toField : 𝕜) = (2 : 𝕜) ^ (-149 : ℤ) := by
    rw [Dy.flushEta_toField]; simp [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hSubEq] at hFitErr
  have hHwAcc : (SymTerm.app2 .mmaAcc c d).hwVal unspecified envHw M0 = some (.num .fp32 rHw) := by
    have hrHw' : FP.fit .f32 {} ((fusedDotAddFor 25 ty cHw psHw : 𝕜) : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) := by
      rw [hFdaEq]; simpa [fdaVal, show ({ ftz := false } : FMods) = {} from rfl] using hrHw
    simp only [SymTerm.hwVal, hcHw, hcOfH, ExtReal.toReal?_coe, hdHw, htc.1 ty cHw psHw hd.1,
      Option.bind_eq_bind, Option.bind_some, hrHw', Option.map_some]
  refine ⟨exSum, rHw, Mnext, .num .fp32 rHw, hHwAcc, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
    hExM, hMnextHi, ?_⟩
  have htri := abs_sub_le rHw fdaVal exSum
  linarith

/-- Decidable check for single-step `rule_shift_mmaAcc_dyMag`. -/
def checkMmaAccDyMag (ty : FTy) (n : Nat) (eA eB : DyEst) (mc mA mB outMag : MagDyEst) (outDy : DyEst) : Bool :=
  let sRel := mmaStepRelDy n
  let sAbs := mmaStepAbsDy ty n eA eB
  let g := Dy.one.add sRel
  let mProd := mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)
  let aProd := mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)
  let nextMag := (g.mul (mc.mag.max mProd)).add sRel
  let nextAbs := (g.mul (mc.abs.add ((Dy.ofInt n).mul aProd))).add sAbs
  let nextHi := mc.magHi.add ((Dy.ofInt n).mul (mA.magHi.mul mB.magHi))
  let nextEst : MagDyEst := ⟨nextMag, nextAbs, nextHi⟩
  (ty == .bf16 || ty == .f16 || ty == .f32) && eA.valid && eB.valid && mc.valid && mA.valid && mB.valid &&
  (nextHi.add ((nextMag.mul nextHi).add nextAbs)).le (Dy.maxFinite .fp32) &&
  nextEst.leWeaken outMag &&
  checkDyOfMag outMag outDy

/-- Rule: single-step TensorCore `mmaAcc c d` producing `ShiftDyHolds ∧ ShiftMagHolds`. -/
theorem rule_shift_mmaAcc_dyMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} {n : Nat} {c d : SymTerm} {eA eB outDy : DyEst} {mc mA mB outMag : MagDyEst}
    (hchk : checkMmaAccDyMag ty n eA eB mc mA mB outMag outDy = true)
    (hc : ShiftMagHolds sites mc unspecified envS envHw M0 .fp32 c)
    (hd : UniformDotDyMagHolds sites ty n eA eB mA mB unspecified envS envHw M0 d) :
    ShiftDyHolds sites outDy unspecified envS envHw M0 .fp32 (.app2 .mmaAcc c d) ∧
    ShiftMagHolds sites outMag unspecified envS envHw M0 .fp32 (.app2 .mmaAcc c d) := by
  unfold checkMmaAccDyMag at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hPre, hMaxB⟩, hWeak⟩, hDyChk⟩ := hchk
  have hMax : mc.magHi.toField + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) +
      ((1 + (mmaStepRelDy n).toField) * max mc.mag.toField (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField + (mmaStepRelDy n).toField) *
        (mc.magHi.toField + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
      ((1 + (mmaStepRelDy n).toField) * (mc.abs.toField + (n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
        (mmaStepAbsDy ty n eA eB).toField) ≤ FloatFormat.fp32.maxFinite := by
    have h := Dy.le_sound (𝕜 := 𝕜) hMaxB
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_max,
      Dy.maxFinite_toField, Int.cast_natCast] at h
    linarith
  have hStep := mmaAcc_mag_step htc hd hc.1 hc.2.1 hMax hc.2.2.2
  obtain ⟨hmAeM0, hmAeA0, hmAeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty)
    hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.1
  obtain ⟨hmBeM0, hmBeA0, hmBeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty)
    hd.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2.2.2.2.1
  have hNextMag : ShiftMagHolds sites
      ⟨((Dy.one.add (mmaStepRelDy n)).mul (mc.mag.max (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)))).add (mmaStepRelDy n),
       ((Dy.one.add (mmaStepRelDy n)).mul (mc.abs.add ((Dy.ofInt n).mul (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB))))).add (mmaStepAbsDy ty n eA eB),
       mc.magHi.add ((Dy.ofInt n).mul (mA.magHi.mul mB.magHi))⟩
      unspecified envS envHw M0 .fp32 (.app2 .mmaAcc c d) := by
    have hNN1 : (0 : 𝕜) ≤ (mmaStepRelDy n).toField := by
      simp only [mmaStepRelDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
        Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one]; positivity
    have hNN2 : (0 : 𝕜) ≤ (mmaStepAbsDy ty n eA eB).toField := by
      simp only [mmaStepAbsDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
        Dy.toField_ofInt, Dy.toField_max, Int.cast_add, Int.cast_natCast, Int.cast_one]
      apply add_nonneg
      · apply mul_nonneg
        · positivity
        · exact le_max_of_le_left (zpow_pos (by norm_num) _).le
      · positivity
    have hProdA0 : (0 : 𝕜) ≤ (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField := by
      simp only [mmaProdAbsDy, Dy.toField_add, Dy.toField_mul]
      positivity
    have hM0 : (0 : 𝕜) ≤ max mc.mag.toField (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField := le_max_of_le_left hc.1
    refine ⟨by simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_max]; positivity,
            by simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]; positivity [hc.2.1],
            by simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]; positivity [hc.2.2.1, hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1],
            fun vE hvE => ?_⟩
    obtain ⟨exSum, rHw, Mnext, vH, hhw, hofE, hofH, hexM, hMhi, herr⟩ := hStep vE hvE
    refine ⟨exSum, rHw, Mnext, vH, hhw, hofE, hofH, hexM, ?_, ?_⟩
    · simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast] using hMhi
    · simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_max, Int.cast_natCast] using herr
  have hMag := rule_shift_magWeaken hWeak hNextMag
  exact ⟨rule_shift_dyOfMag hDyChk hMag, hMag⟩

end MmaAccDyMagRules

/-! ## 5. Closed-Form TensorCore Accumulation Fold Rule (`rule_shift_mmaAccFold_dyMag`) -/

section MmaAccFoldRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Build a left-nested chain `mmaAcc (... (mmaAcc init d_0) ...) d_{j-1}`. -/
def mkMmaAccChain (init : SymTerm) : List SymTerm → SymTerm
  | [] => init
  | d :: ds => mkMmaAccChain (.app2 .mmaAcc init d) ds

/-- Decidable O(log(N_max * j)) check for `rule_shift_mmaAccFold_dyMag`. -/
def checkMmaAccFoldDyMag (ty : FTy) (n N_max j : Nat) (eA eB : DyEst)
    (mA mB outMag : MagDyEst) (outDy : DyEst) : Bool :=
  let T := N_max * j
  let sRel := mmaStepRelDy n
  let sAbs := mmaStepAbsDy ty n eA eB
  let g := Dy.one.add sRel
  let gPow := dyPowUpFuel 20 g T
  let mProd := mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)
  let aProd := mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)
  let Astep := (g.mul ((Dy.ofInt n).mul aProd)).add sAbs
  let finalMag := (gPow.mul (Dy.one.add mProd)).sub Dy.one
  let finalAbs := ((Dy.ofInt T).mul gPow).mul Astep
  let finalHi := (Dy.ofInt (T * n)).mul (mA.magHi.mul mB.magHi)
  let finalEst : MagDyEst := ⟨finalMag, finalAbs, finalHi⟩
  (ty == .bf16 || ty == .f16 || ty == .f32) && decide (T < 2 ^ 20) &&
  eA.valid && eB.valid && mA.valid && mB.valid &&
  (finalHi.add ((finalMag.mul finalHi).add finalAbs)).le (Dy.maxFinite .fp32) &&
  finalEst.leWeaken outMag &&
  checkDyOfMag outMag outDy

set_option maxHeartbeats 800000 in
theorem iterPack_noExactCallVars {base : SymTerm} {d : ℕ} (h : noExactCallVars base = true) :
    noExactCallVars (iterPack base d) = true := by
  induction d with
  | zero => exact h
  | succ d ih => simp [iterPack, noExactCallVars, isExactCallVar, ih]

theorem shiftEvalVal_iterPack_of {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {base : SymTerm} {d : ℕ} {kb : ℤ}
    (hb : shiftEvalVal sites unspecified envS envHw M0 base = some (.int kb))
    (hout : ∀ i < d, ∃ zi : ℤ, envS (.iter i) = some (.int zi)) :
    shiftEvalVal sites unspecified envS envHw M0 (iterPack base d) = some (.int (foldKey envS d kb)) := by
  induction d with
  | zero => exact hb
  | succ d ih =>
    obtain ⟨zd, hzd⟩ := hout d (Nat.lt_succ_self d)
    have hprev := ih (fun i hi => hout i (Nat.lt_succ_of_lt hi))
    simp only [iterPack, shiftEvalVal, Option.bind_eq_bind, hprev, hzd, Option.bind_some,
      Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Option.map_some]
    congr 2
    cases d with
    | zero => simp [foldKey, outerIterOffset, hzd]
    | succ d' => simp [foldKey, outerIterOffset, hzd]; push_cast; ring

/-- Chain induction over a list of uniform TensorCore dot-products (`mkMmaAccChain initTerm ls`),
stepping the cumulative count from `r` to `r + ls.length`. Reused by both `rule_shift_mmaAccFold_dyMag`
and block-scaled FP8 QGMMA folds. -/
theorem mmaAccChain_mag_ind {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} {n T : Nat} {eA eB : DyEst} {mA mB : MagDyEst}
    (hsRel0 : (0 : 𝕜) ≤ (mmaStepRelDy n).toField)
    (hmProd0 : (0 : 𝕜) ≤ (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField)
    (hAstep0 : (0 : 𝕜) ≤ (1 + (mmaStepRelDy n).toField) * ((n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
      (mmaStepAbsDy ty n eA eB).toField)
    (hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      (r : 𝕜) * ((n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
        ((n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
      ((1 + (mmaStepRelDy n).toField) * max ((1 + (mmaStepRelDy n).toField) ^ r * (1 + (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) - 1)
        (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField + (mmaStepRelDy n).toField) *
        ((r : 𝕜) * ((n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
          ((n : 𝕜) * (mA.magHi.toField * mB.magHi.toField))) +
      ((1 + (mmaStepRelDy n).toField) *
        ((r : 𝕜) * (1 + (mmaStepRelDy n).toField) ^ r *
          ((1 + (mmaStepRelDy n).toField) * ((n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
            (mmaStepAbsDy ty n eA eB).toField) +
          (n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) + (mmaStepAbsDy ty n eA eB).toField) ≤ FloatFormat.fp32.maxFinite) :
    ∀ (ls : List SymTerm) (initTerm : SymTerm) (r : ℕ),
      r + ls.length ≤ T →
      (∀ d ∈ ls, UniformDotDyMagHolds sites ty n eA eB mA mB unspecified envS envHw M0 d) →
      (∀ vc : Val 𝕜, shiftVal sites unspecified envS envHw M0 initTerm = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), initTerm.hwVal unspecified envHw M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ (r : 𝕜) * ((n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) ∧
          |cHw - cEx| ≤ ((1 + (mmaStepRelDy n).toField) ^ r * (1 + (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) - 1) * Mc +
            (r : 𝕜) * (1 + (mmaStepRelDy n).toField) ^ r *
              ((1 + (mmaStepRelDy n).toField) * ((n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
                (mmaStepAbsDy ty n eA eB).toField)) →
      ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 (mkMmaAccChain initTerm ls) = some vE →
        ∃ (ex hw M : 𝕜) (vH : Val 𝕜), (mkMmaAccChain initTerm ls).hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
          |ex| ≤ M ∧ M ≤ ((r + ls.length : ℕ) : 𝕜) * ((n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) ∧
          |hw - ex| ≤ ((1 + (mmaStepRelDy n).toField) ^ (r + ls.length) * (1 + (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) - 1) * M +
            ((r + ls.length : ℕ) : 𝕜) * (1 + (mmaStepRelDy n).toField) ^ (r + ls.length) *
              ((1 + (mmaStepRelDy n).toField) * ((n : 𝕜) * (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField) +
                (mmaStepAbsDy ty n eA eB).toField) := by
  set sRel : 𝕜 := (mmaStepRelDy n).toField
  set sAbs : 𝕜 := (mmaStepAbsDy ty n eA eB).toField
  set g : 𝕜 := 1 + sRel
  set mProd : 𝕜 := (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField
  set aProd : 𝕜 := (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField
  set Astep : 𝕜 := g * ((n : 𝕜) * aProd) + sAbs
  set stepHi : 𝕜 := (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)
  have hg1 : (1 : 𝕜) ≤ g := by linarith
  intro ls
  induction ls with
  | nil =>
    intro initTerm r _ _ hInit vE hvE
    simpa [mkMmaAccChain] using hInit vE hvE
  | cons d rest ih =>
    intro initTerm r hLen hDots hInit vE hvE
    have hr1 : r + 1 ≤ T := by simp only [List.length_cons] at hLen; omega
    have hCmag0 : 0 ≤ g ^ r * (1 + mProd) - 1 := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mProd)
      linarith
    have hCabs0 : 0 ≤ (r : 𝕜) * g ^ r * Astep :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by linarith) r)) hAstep0
    have hStep := mmaAcc_mag_step htc (hDots d (List.mem_cons_self ..)) hCmag0 hCabs0 (hStepMonotone r hr1) hInit
    have hNextInit : ∀ vc : Val 𝕜,
        shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc initTerm d) = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), (SymTerm.app2 .mmaAcc initTerm d).hwVal unspecified envHw M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ ((r + 1 : ℕ) : 𝕜) * stepHi ∧
          |cHw - cEx| ≤ (g ^ (r + 1) * (1 + mProd) - 1) * Mc + ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
      intro vc hvc
      obtain ⟨ex1, hw1, M1, vH1, hhw1, hofE1, hofH1, hexM1, hMhi1, herr1⟩ := hStep vc hvc
      have hMaxEq : max (g ^ r * (1 + mProd) - 1) mProd = g ^ r * (1 + mProd) - 1 := by
        apply max_eq_left
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mProd)
        linarith
      have hMagEq : g * (g ^ r * (1 + mProd) - 1) + sRel = g ^ (r + 1) * (1 + mProd) - 1 := by
        rw [pow_succ']; simp only [g]; ring
      have hAbsLe : g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs ≤
          ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
        have hgR1 : (1 : 𝕜) ≤ g ^ (r + 1) := one_le_pow₀ hg1
        have heq : g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs =
            (r : 𝕜) * g ^ (r + 1) * Astep + Astep := by rw [pow_succ']; simp only [Astep]; ring
        have hA1 : Astep ≤ g ^ (r + 1) * Astep := by simpa using mul_le_mul_of_nonneg_right hgR1 hAstep0
        rw [heq, Nat.cast_add, Nat.cast_one]; linarith
      refine ⟨ex1, hw1, M1, vH1, hhw1, hofE1, hofH1, hexM1, by push_cast; linarith, ?_⟩
      rw [hMaxEq, hMagEq] at herr1
      linarith
    have hRes := ih (.app2 .mmaAcc initTerm d) (r + 1)
      (by simp only [List.length_cons] at hLen; omega)
      (fun d' hd' => hDots d' (List.mem_cons_of_mem _ hd'))
      hNextInit vE hvE
    have hLenEq : r + 1 + rest.length = r + (d :: rest).length := by simp; omega
    rw [mkMmaAccChain, ← hLenEq]
    exact hRes

private theorem mmaAccFold_step_monotone {sRel sAbs mProd aProd stepHi gPow : 𝕜} {n T : ℕ}
    (hsRel0 : 0 ≤ sRel) (hmProd0 : 0 ≤ mProd) (hAstep0 : 0 ≤ (1 + sRel) * ((n : 𝕜) * aProd) + sAbs)
    (hStepHi0 : 0 ≤ stepHi) (hgPowLe : (1 + sRel) ^ T ≤ gPow)
    (hMaxFinal : (T : 𝕜) * stepHi + (gPow * (1 + mProd) - 1) * ((T : 𝕜) * stepHi) +
      ((T : 𝕜) * gPow * ((1 + sRel) * ((n : 𝕜) * aProd) + sAbs)) ≤ FloatFormat.fp32.maxFinite)
    (r : ℕ) (hr : r + 1 ≤ T) :
    (r : 𝕜) * stepHi + stepHi +
    ((1 + sRel) * max ((1 + sRel) ^ r * (1 + mProd) - 1) mProd + sRel) * ((r : 𝕜) * stepHi + stepHi) +
    ((1 + sRel) * ((r : 𝕜) * (1 + sRel) ^ r * ((1 + sRel) * ((n : 𝕜) * aProd) + sAbs) + (n : 𝕜) * aProd) + sAbs)
      ≤ FloatFormat.fp32.maxFinite := by
  set g : 𝕜 := 1 + sRel
  set Astep : 𝕜 := g * ((n : 𝕜) * aProd) + sAbs
  have hg1 : (1 : 𝕜) ≤ g := by linarith
  have hgPow1 : (1 : 𝕜) ≤ g ^ r := one_le_pow₀ hg1
  have hMaxEq : max (g ^ r * (1 + mProd) - 1) mProd = g ^ r * (1 + mProd) - 1 :=
    max_eq_left (by nlinarith)
  have hMagStep : g * (g ^ r * (1 + mProd) - 1) + sRel = g ^ (r + 1) * (1 + mProd) - 1 := by
    rw [pow_succ']; simp only [g]; ring
  have hAbsStep : g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs ≤
      ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
    have hgR1 : (1 : 𝕜) ≤ g ^ (r + 1) := one_le_pow₀ hg1
    have heq : g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs =
        (r : 𝕜) * g ^ (r + 1) * Astep + Astep := by rw [pow_succ']; simp only [Astep]; ring
    rw [heq, Nat.cast_add, Nat.cast_one]
    nlinarith
  have hrT : ((r + 1 : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hr
  have hgRT : g ^ (r + 1) ≤ g ^ T := pow_le_pow_right₀ hg1 hr
  have hgRFinal : g ^ (r + 1) ≤ gPow := hgRT.trans hgPowLe
  have hMagLe : g ^ (r + 1) * (1 + mProd) - 1 ≤ gPow * (1 + mProd) - 1 := by nlinarith
  have hHiLe : ((r + 1 : ℕ) : 𝕜) * stepHi ≤ (T : 𝕜) * stepHi := mul_le_mul_of_nonneg_right hrT hStepHi0
  have hMag0 : 0 ≤ g ^ (r + 1) * (1 + mProd) - 1 := by have : 1 ≤ g ^ (r + 1) := one_le_pow₀ hg1; nlinarith
  have hProdLe : (g ^ (r + 1) * (1 + mProd) - 1) * (((r + 1 : ℕ) : 𝕜) * stepHi) ≤
      (gPow * (1 + mProd) - 1) * ((T : 𝕜) * stepHi) :=
    mul_le_mul hMagLe hHiLe (mul_nonneg (Nat.cast_nonneg _) hStepHi0) (le_trans hMag0 hMagLe)
  have hAbsLe : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep ≤ (T : 𝕜) * gPow * Astep := by
    have h1 : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) ≤ (T : 𝕜) * gPow :=
      mul_le_mul hrT hgRFinal (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 hAstep0
  have hHiEq : (r : 𝕜) * stepHi + stepHi = ((r + 1 : ℕ) : 𝕜) * stepHi := by push_cast; ring
  rw [hMaxEq, hMagStep, hHiEq]
  linarith

/-- Rule: closed-form TensorCore accumulation fold (`init = 0`, `update = mkMmaAccChain self ds`,
`0 ≤ kv ≤ N_max`) producing BOTH `ShiftDyHolds outDy` and `ShiftMagHolds outMag` in O(log(N_max · j)). -/
theorem rule_shift_mmaAccFold_dyMag {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {f : FoldSummary} (hf : f ∈ S.folds)
    (hth : f.thread = .var .tid)
    (hinit : f.init = .const 0)
    {ds : List SymTerm}
    (hupd : f.update = mkMmaAccChain (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) ds)
    {ty : FTy} {n N_max : Nat} {eA eB outDy : DyEst} {mA mB outMag : MagDyEst}
    {tArg kInner : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kInner.noRounding = true) (hkNe : noExactCallVars kInner = true)
    (hkLe : ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m)
    (hchk : checkMmaAccFoldDyMag ty n N_max ds.length eA eB mA mB outMag outDy = true)
    (hds : ∀ tv : ℤ, ∀ q : ℕ, q < N_max → ∀ d ∈ ds,
      UniformDotDyMagHolds S.shiftSites ty n eA eB mA mB unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 d)
    (hOuterH : ∀ i < f.depth, envHw (.iter i) = envHw0 (.iter i) := by intro _ h; exact absurd h (Nat.not_lt_zero _))
    (hOuterS : ∀ i < f.depth, envS0 (.iter i) = envHw0 (.iter i) := by intro _ h; exact absurd h (Nat.not_lt_zero _)) :
    ShiftDyHolds S.shiftSites outDy unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) ∧
    ShiftMagHolds S.shiftSites outMag unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
  unfold checkMmaAccFoldDyMag at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hTlt⟩, _⟩, _⟩, hmAval⟩, hmBval⟩, hMaxB⟩, hWeak⟩, hDyChk⟩ := hchk
  simp only [MagDyEst.valid, Bool.and_eq_true] at hmAval hmBval
  have hmAM0 : (0 : 𝕜) ≤ mA.mag.toField := Dy.nonneg_sound hmAval.1.1
  have hmAA0 : (0 : 𝕜) ≤ mA.abs.toField := Dy.nonneg_sound hmAval.1.2
  have hmAH0 : (0 : 𝕜) ≤ mA.magHi.toField := Dy.nonneg_sound hmAval.2
  have hmBM0 : (0 : 𝕜) ≤ mB.mag.toField := Dy.nonneg_sound hmBval.1.1
  have hmBA0 : (0 : 𝕜) ≤ mB.abs.toField := Dy.nonneg_sound hmBval.1.2
  have hmBH0 : (0 : 𝕜) ≤ mB.magHi.toField := Dy.nonneg_sound hmBval.2
  set T := N_max * ds.length
  set sRel : 𝕜 := (mmaStepRelDy n).toField
  set sAbs : 𝕜 := (mmaStepAbsDy ty n eA eB).toField
  set g : 𝕜 := 1 + sRel
  set mProd : 𝕜 := (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField
  set aProd : 𝕜 := (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)).toField
  set Astep : 𝕜 := g * ((n : 𝕜) * aProd) + sAbs
  set stepHi : 𝕜 := (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)
  obtain ⟨hmAeM0, hmAeA0, hmAeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty) hmAM0 hmAA0 hmAH0
  obtain ⟨hmBeM0, hmBeA0, hmBeH0⟩ := mmaEffMag_nonneg (𝕜 := 𝕜) (ty := ty) hmBM0 hmBA0 hmBH0
  have hsRel0 : 0 ≤ sRel := by
    simp only [sRel, mmaStepRelDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one]; positivity
  have hsAbs0 : 0 ≤ sAbs := by
    simp only [sAbs, mmaStepAbsDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Dy.toField_max, Int.cast_add, Int.cast_natCast, Int.cast_one]
    apply add_nonneg
    · apply mul_nonneg
      · positivity
      · exact le_max_of_le_left (zpow_pos (by norm_num) _).le
    · positivity
  have hg1 : (1 : 𝕜) ≤ g := by linarith
  have hmProd0 : 0 ≤ mProd := by simp only [mProd, mmaProdMagDy, Dy.toField_add, Dy.toField_mul]; positivity
  have haProd0 : 0 ≤ aProd := by simp only [aProd, mmaProdAbsDy, Dy.toField_add, Dy.toField_mul]; positivity
  have hAstep0 : 0 ≤ Astep := by positivity
  have hStepHi0 : 0 ≤ stepHi := by positivity
  have hgPowLe : g ^ T ≤ (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField := by
    have := dyPowUpFuel_sound (𝕜 := 𝕜) (base := Dy.one.add (mmaStepRelDy n))
      (by simp only [Dy.toField_add, Dy.toField_one]; linarith) 20 T hTlt
    simpa only [g, sRel, Dy.toField_add, Dy.toField_one] using this
  have hMaxFinal :
      (T : 𝕜) * stepHi +
      ((dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * (1 + mProd) - 1) * ((T : 𝕜) * stepHi) +
      ((T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * Astep) ≤ FloatFormat.fp32.maxFinite := by
    have h := Dy.le_sound (𝕜 := 𝕜) hMaxB
    simp only [Dy.toField_add, Dy.toField_sub, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt,
      Dy.maxFinite_toField, Int.cast_mul, Int.cast_natCast] at h
    have heq1 : ((T : 𝕜) * (n : 𝕜)) * (mA.magHi.toField * mB.magHi.toField) = (T : 𝕜) * stepHi := by simp [stepHi]; ring
    rw [heq1] at h
    simpa [g, sRel, sAbs, mProd, aProd, Astep, add_assoc] using h
  -- Step invariant at cumulative step count `r ≤ T`:
  have hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      (r : 𝕜) * stepHi + stepHi +
      (g * max (g ^ r * (1 + mProd) - 1) mProd + sRel) * ((r : 𝕜) * stepHi + stepHi) +
      (g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs) ≤ FloatFormat.fp32.maxFinite :=
    mmaAccFold_step_monotone hsRel0 hmProd0 hAstep0 hStepHi0 hgPowLe hMaxFinal
  -- Outer induction on fold iteration `k : ℕ`
  have hkPackNoR : (iterPack kInner f.depth).noRounding = true := iterPack_noRounding hkNoR
  have hkPackNe : noExactCallVars (iterPack kInner f.depth) = true := iterPack_noExactCallVars hkNe
  generalize hgpEq : dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T = gPowDy at hgPowLe hMaxFinal hStepMonotone hWeak
  have hMagOut : ShiftMagHolds S.shiftSites
      ⟨(gPowDy.mul (Dy.one.add (mmaProdMagDy (mmaEffMag ty mA) (mmaEffMag ty mB)))).sub Dy.one,
       (((Dy.ofInt T).mul gPowDy).mul
         (((Dy.one.add (mmaStepRelDy n)).mul ((Dy.ofInt n).mul (mmaProdAbsDy (mmaEffMag ty mA) (mmaEffMag ty mB)))).add (mmaStepAbsDy ty n eA eB))),
       (Dy.ofInt (T * n)).mul (mA.magHi.mul mB.magHi)⟩
      unspecified envS envHw M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
    have hgPowGe1 : (1 : 𝕜) ≤ gPowDy.toField :=
      (one_le_pow₀ hg1).trans hgPowLe
    refine ⟨by
              simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
              change 0 ≤ gPowDy.toField * (1 + mProd) - 1
              have := mul_le_mul_of_nonneg_right hgPowGe1 (by linarith only [hmProd0] : (0 : 𝕜) ≤ 1 + mProd)
              linarith only [this, hmProd0],
            by
              simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
              change 0 ≤ (T : 𝕜) * gPowDy.toField * Astep
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (zero_le_one.trans hgPowGe1)) hAstep0,
            by
              simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_mul, Int.cast_natCast]
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg n)) (mul_nonneg hmAH0 hmBH0),
            fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkPackNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkPackNoR hkPackNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkPackE : (iterPack kInner f.depth).evalVal envHw M0 with
      | none => simp [htE, hkPackE] at hvE
      | some vk =>
        simp only [htE, hkPackE, Option.bind_some] at hvE
        cases vt <;> try (simp [Fn2.evalVal] at hvE)
        cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kvTot
        obtain ⟨kv, hkE, hkvTotEq, houtHw⟩ := evalVal_iterPack hkPackE
        have houtHw0 : ∀ i < f.depth, ∃ zi : ℤ, envHw0 (.iter i) = some (.int zi) := fun i hi => by
          rw [← hOuterH i hi]; exact houtHw i hi
        have houtS0 : ∀ i < f.depth, ∃ zi : ℤ, envS0 (.iter i) = some (.int zi) := fun i hi => by
          rw [hOuterS i hi]; exact houtHw0 i hi
        have hkvTot0 : kvTot = foldKey envHw0 f.depth kv := hkvTotEq.trans (foldKey_congr kv hOuterH)
        obtain ⟨hkv0, hkvN, htrips⟩ := hkLe kv hkE
        have hkvEq : (kv.toNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
        have hkvNat : kv.toNat ≤ N_max := by omega
        -- Induction on `q ≤ kv.toNat`
        have hInd : ∀ (q : ℕ), q ≤ kv.toNat →
            ∀ vq : Val 𝕜, envS0 (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) = some vq →
              ∃ (ex hw M : 𝕜) (vH : Val 𝕜), envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) = some vH ∧
                FP.ofVal .fp32 vq = some (ex : ExtReal 𝕜) ∧
                FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
                |ex| ≤ M ∧ M ≤ ((q * ds.length : ℕ) : 𝕜) * stepHi ∧
                |hw - ex| ≤ (g ^ (q * ds.length) * (1 + mProd) - 1) * M +
                  ((q * ds.length : ℕ) : 𝕜) * g ^ (q * ds.length) * Astep := by
          intro q
          induction q with
          | zero =>
            intro _ vq hvq
            obtain ⟨hinitS, _⟩ := hshRuns.2.2.2 f hf hth tv
            obtain ⟨_, hinitH, _⟩ := hruns.2.2.1 f hf hth tv
            simp only [Nat.cast_zero] at hvq ⊢
            rw [hinitS, hinit] at hvq
            simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvq; subst hvq
            rw [hinitH, hinit]
            have hdec0 : FP.ofVal (𝕜 := 𝕜) .fp32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
              have h := decodeDy_sound (𝕜 := 𝕜) (F := .fp32) (z := 0) (d := ⟨0, -149⟩) (by decide)
              simpa [Dy.toField] using h
            exact ⟨0, 0, 0, .int 0, rfl, hdec0, hdec0, by simp, by simp, by simp⟩
          | succ q ih =>
            intro hqLe vq hvq
            have hqLtKv : (q : ℤ) < kv := by omega
            have hqLtN : q < N_max := by omega
            have hTripQ := htrips tv htE q hqLtKv
            obtain ⟨_, hstepS⟩ := hshRuns.2.2.2 f hf hth tv
            obtain ⟨_, _, hstepH⟩ := hruns.2.2.1 f hf hth tv
            have hCast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
            rw [hCast, hstepS (q : ℤ) (Int.natCast_nonneg q) hTripQ, hupd] at hvq
            have hSelf : ∀ vc : Val 𝕜,
                shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
                  (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) = some vc →
                ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜),
                  (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)).hwVal unspecified
                    (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
                  FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
                  FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
                  |cEx| ≤ Mc ∧ Mc ≤ ((q * ds.length : ℕ) : 𝕜) * stepHi ∧
                  |cHw - cEx| ≤ (g ^ (q * ds.length) * (1 + mProd) - 1) * Mc +
                    ((q * ds.length : ℕ) : 𝕜) * g ^ (q * ds.length) * Astep := by
              intro vc hvc
              have hneIt : Var.iter f.depth ≠ .tid := by intro h; cases h
              have hneC1 : Var.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q) ≠ .tid := by intro h; cases h
              have hneC2 : Var.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q) ≠ .iter f.depth := by intro h; cases h
              have hneH1 : Var.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q) ≠ .tid := by intro h; cases h
              have hneH2 : Var.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q) ≠ .iter f.depth := by intro h; cases h
              have hSelfPackNoR : (iterPack (.var (.iter f.depth)) f.depth).noRounding = true :=
                iterPack_noRounding (base := .var (.iter f.depth)) rfl
              have hrSelf := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hSelfPackNoR
              have houtAtS : ∀ i < f.depth, ∃ zi : ℤ, envAt envS0 f.depth tv q (.iter i) = some (.int zi) := by
                intro i hi
                have h1 : Var.iter i ≠ .tid := by intro h; cases h
                have h2 : Var.iter i ≠ .iter f.depth := by intro h; cases h; omega
                simp [envAt, h1, h2, houtS0 i hi]
              have houtAtH : ∀ i < f.depth, ∃ zi : ℤ, envAt envHw0 f.depth tv q (.iter i) = some (.int zi) := by
                intro i hi
                have h1 : Var.iter i ≠ .tid := by intro h; cases h
                have h2 : Var.iter i ≠ .iter f.depth := by intro h; cases h; omega
                simp [envAt, h1, h2, houtHw0 i hi]
              have hKeyS : foldKey (envAt envS0 f.depth tv q) f.depth q = foldKey envHw0 f.depth q := by
                rw [foldKey_envAt, foldKey_congr q hOuterS]
              have hKeyH : foldKey (envAt envHw0 f.depth tv q) f.depth q = foldKey envHw0 f.depth q :=
                foldKey_envAt envHw0 f.depth tv q q
              have hPackShift : shiftEvalVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
                  (iterPack (.var (.iter f.depth)) f.depth) = some (.int (foldKey envHw0 f.depth q)) := by
                rw [← hKeyS]
                exact shiftEvalVal_iterPack_of (by simp [shiftEvalVal, envAt, hneIt]) houtAtS
              have hPackHw : (iterPack (.var (.iter f.depth)) f.depth).evalVal (envAt envHw0 f.depth tv q) M0 =
                  some (.int (foldKey envHw0 f.depth q)) := by
                rw [← hKeyH]
                exact evalVal_iterPack_of (by simp [SymTerm.evalVal, envAt, hneIt]) houtAtH
              have hrCar : readExpShift S.shiftSites
                  (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) =
                  .app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth) := by
                rw [readExpShift_of_readsMath_false rfl rfl, readExpShiftChildren,
                  readExpShift_eq_self_of_noRounding (t := .var .tid) rfl, hrSelf]
              have hTidShift : shiftEvalVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
                  (.var .tid) = some (.int tv) := by
                simp [shiftEvalVal, envAt]
              rw [shiftVal, hrCar, shiftEvalVal, hTidShift, hPackShift] at hvc
              change envAt envS0 f.depth tv q (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) = some vc at hvc
              simp only [envAt, hneC1, hneC2, ↓reduceIte] at hvc
              obtain ⟨ex, hw, M, vH, hH, rest⟩ := ih (by omega) vc hvc
              refine ⟨ex, hw, M, vH, ?_, rest⟩
              have hTidHw : (SymTerm.var .tid).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some (.int tv) := by
                simp [SymTerm.hwVal, envAt]
              have hPackHw' : (iterPack (.var (.iter f.depth)) f.depth).hwVal unspecified (envAt envHw0 f.depth tv q) M0 =
                  some (.int (foldKey envHw0 f.depth q)) := by
                rw [hwVal_eq_evalVal _ _ _ _ hSelfPackNoR]; exact hPackHw
              rw [SymTerm.hwVal]
              · simp only [hTidHw, hPackHw', Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwBeyond,
                  Fn2.hwEval, envAt, hneH1, hneH2, ↓reduceIte, hH]
              · intro h; cases h
            have hLenR : q * ds.length + ds.length ≤ T := by
              simpa [T, Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right ds.length (by omega : q + 1 ≤ N_max)
            obtain ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, hMhi, herr⟩ :=
              mmaAccChain_mag_ind htc hsRel0 hmProd0 hAstep0 hStepMonotone ds _ (q * ds.length) hLenR (hds tv q hqLtN) hSelf vq hvq
            have hMulEq : q * ds.length + ds.length = (q + 1) * ds.length := by ring
            rw [hCast, (hstepH (q : ℤ) (Int.natCast_nonneg q) hTripQ).2, hupd]
            exact ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, by simpa [hMulEq] using hMhi, by simpa [hMulEq] using herr⟩
        rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kvTot) rfl, hkvTot0, ← hkvEq] at hvE
        obtain ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, hMhi, herr⟩ := hInd kv.toNat le_rfl vE hvE
        have hrLeT : kv.toNat * ds.length ≤ T := Nat.mul_le_mul_right _ hkvNat
        have hrCast : ((kv.toNat * ds.length : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hrLeT
        have hgLeFinal : g ^ (kv.toNat * ds.length) ≤ gPowDy.toField :=
          (pow_le_pow_right₀ hg1 hrLeT).trans hgPowLe
        have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hexM
        refine ⟨ex, hw, M, vH, ?_, hofE, hofH, hexM, ?_, ?_⟩
        · simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkPackNoR, hkPackE, Option.bind_eq_bind, Option.bind_some,
            Fn2.hwEvalWithInf, Fn2.hwEval]
          rw [hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kvTot) rfl, hkvTot0, ← hkvEq, hH]
        · simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
          have hStepEq : (T : 𝕜) * (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) = (T : 𝕜) * stepHi := by
            simp [stepHi]; ring
          rw [hStepEq]
          exact hMhi.trans (mul_le_mul_of_nonneg_right hrCast hStepHi0)
        · simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt,
            Int.cast_natCast]
          have h1 : (g ^ (kv.toNat * ds.length) * (1 + mProd) - 1) * M ≤
              (gPowDy.toField * (1 + mProd) - 1) * M := by
            apply mul_le_mul_of_nonneg_right _ hM0
            have := mul_le_mul_of_nonneg_right hgLeFinal (by linarith only [hmProd0] : (0 : 𝕜) ≤ 1 + mProd)
            linarith only [this]
          have h2 : ((kv.toNat * ds.length : ℕ) : 𝕜) * g ^ (kv.toNat * ds.length) * Astep ≤
              (T : 𝕜) * gPowDy.toField * Astep :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hrCast hgLeFinal (pow_nonneg (by linarith only [hg1]) _) (Nat.cast_nonneg _)) hAstep0
          linarith only [herr, h1, h2]
  have hMag := rule_shift_magWeaken hWeak hMagOut
  exact ⟨rule_shift_dyOfMag hDyChk hMag, hMag⟩

end MmaAccFoldRules

/-! ## 5b. Closed-Form FP32 Addition Accumulation Fold Rule (`rule_shift_addFold_dyMag`) -/

section AddFoldRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Build a left-nested chain `add.{ftz}.f32 (... (add.{ftz}.f32 init r_0) ...) r_{j-1}`. -/
def mkAddChain (ftz : Bool) (init : SymTerm) : List SymTerm → SymTerm
  | [] => init
  | r :: rs => mkAddChain ftz (.app2 (.fbin .add { ftz := ftz } .f32) init r) rs

/-- Per-input flush error for fp32 under `ftz`. -/
def addFlushInDy (ftz : Bool) : Dy :=
  if ftz then Dy.pow2 FloatFormat.fp32.emin else Dy.zero

/-- Decidable O(log(N_max * j)) check for `rule_shift_addFold_dyMag`. -/
def checkAddFoldDyMag (ftz : Bool) (N_max j : Nat) (mR outMag : MagDyEst) (outDy : DyEst) : Bool :=
  let T := N_max * j
  let u := Dy.nearestUnit .fp32
  let eta := Dy.flushEta .fp32 ftz
  let fl := addFlushInDy ftz
  let g := Dy.one.add u
  let gPow := dyPowUpFuel 20 g T
  let aIn := (mR.abs.add fl).add fl
  let Astep := (g.mul aIn).add eta
  let finalMag := (gPow.mul (Dy.one.add mR.mag)).sub Dy.one
  let finalAbs := ((Dy.ofInt T).mul gPow).mul Astep
  let finalHi := (Dy.ofInt T).mul mR.magHi
  let finalEst : MagDyEst := ⟨finalMag, finalAbs, finalHi⟩
  decide (T < 2 ^ 20) && mR.valid &&
  (finalHi.add ((finalMag.mul finalHi).add finalAbs)).le (Dy.maxFinite .fp32) &&
  finalEst.leWeaken outMag &&
  checkDyOfMag outMag outDy

/-- Single-step fp32 `add.{ftz}.f32 c r` lemma for magnitude-scaled error. -/
theorem add_mag_step {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ftz : Bool} {c r : SymTerm} {mR : MagDyEst}
    (hr : ShiftMagHolds sites mR unspecified envS envHw M0 .fp32 r)
    {cMag cAbs cHi : 𝕜} (hcMag0 : 0 ≤ cMag) (hcAbs0 : 0 ≤ cAbs)
    (hMax : (cHi + mR.magHi.toField) * (1 + max cMag mR.mag.toField) +
      (cAbs + mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) ≤ FloatFormat.fp32.maxFinite)
    (hc : ∀ vc : Val 𝕜, shiftVal sites unspecified envS envHw M0 c = some vc →
      ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), c.hwVal unspecified envHw M0 = some vcHw ∧
        FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
        |cEx| ≤ Mc ∧ Mc ≤ cHi ∧ |cHw - cEx| ≤ cMag * Mc + cAbs) :
    ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .add { ftz := ftz } .f32) c r) = some vE →
      ∃ (exSum rHw Mnext : 𝕜) (vH : Val 𝕜),
        (SymTerm.app2 (.fbin .add { ftz := ftz } .f32) c r).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (exSum : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vH = some (rHw : ExtReal 𝕜) ∧
        |exSum| ≤ Mnext ∧ Mnext ≤ cHi + mR.magHi.toField ∧
        |rHw - exSum| ≤
          ((1 + (Dy.nearestUnit .fp32).toField) * max cMag mR.mag.toField + (Dy.nearestUnit .fp32).toField) * Mnext +
          ((1 + (Dy.nearestUnit .fp32).toField) *
            (cAbs + mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) +
            (Dy.flushEta .fp32 ftz).toField) := by
  intro vE hvE
  have hnm : readsMath (.app2 (.fbin .add { ftz := ftz } .f32) c r) = false := rfl
  obtain ⟨vc, vr, hvc, hvr, hf⟩ := shiftVal_app2_some hnm hvE
  obtain ⟨cEx, cHw, Mc, vcHw, hcHw, hcOfE, hcOfH, hcM, hcMhi, hcErr⟩ := hc vc hvc
  obtain ⟨rEx, rHw0, Mr, vrHw, hrHw0, hrOfE, hrOfH, hrM, hrMhi, hrErr⟩ := hr.2.2.2 vr hvr
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg cEx) hcM
  have hMr0 : 0 ≤ Mr := le_trans (abs_nonneg rEx) hrM
  have hflLe : ∀ x : 𝕜, |flushVal .fp32 ftz x - x| ≤ (addFlushInDy ftz).toField := by
    intro x; cases ftz
    · simp [flushVal, addFlushInDy, Dy.zero, Dy.toField]
    · simp only [addFlushInDy, ↓reduceIte, Dy.toField_pow2]
      unfold flushVal; split_ifs with h
      · rw [zero_sub, abs_neg]; exact h.2.le
      · rw [sub_self, abs_zero]; exact (zpow_pos (by norm_num) _).le
  have hfcErr : |flushVal .fp32 ftz cHw - cEx| ≤ cMag * Mc + (cAbs + (addFlushInDy ftz).toField) := by
    have := abs_sub_le (flushVal .fp32 ftz cHw) cHw cEx
    linarith [hflLe cHw]
  have hfrErr : |flushVal .fp32 ftz rHw0 - rEx| ≤ mR.mag.toField * Mr + (mR.abs.toField + (addFlushInDy ftz).toField) := by
    have := abs_sub_le (flushVal .fp32 ftz rHw0) rHw0 rEx
    linarith [hflLe rHw0]
  set z : 𝕜 := cEx + rEx
  set zHw : 𝕜 := flushVal .fp32 ftz cHw + flushVal .fp32 ftz rHw0
  set Mnext : 𝕜 := Mc + Mr
  have hzM : |z| ≤ Mnext := (abs_add_le cEx rEx).trans (add_le_add hcM hrM)
  have hMnextHi : Mnext ≤ cHi + mR.magHi.toField := add_le_add hcMhi hrMhi
  have hcar : |zHw - z| ≤ max cMag mR.mag.toField * Mnext +
      (cAbs + mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) := by
    have htri := abs_add_sub_add_le cEx rEx (flushVal .fp32 ftz cHw) (flushVal .fp32 ftz rHw0)
    have h1 := mul_le_mul_of_nonneg_right (le_max_left cMag (mR.mag.toField : 𝕜)) hMc0
    have h2 := mul_le_mul_of_nonneg_right (le_max_right cMag (mR.mag.toField : 𝕜)) hMr0
    simp only [zHw, z, Mnext]; linarith
  have hM0 : 0 ≤ max cMag (mR.mag.toField : 𝕜) := le_max_of_le_left hcMag0
  have hzHwLe : |zHw| ≤ (1 + max cMag mR.mag.toField) * Mnext +
      (cAbs + mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) := by
    have := abs_sub_abs_le_abs_sub zHw z; linarith
  have hzHwMax : |zHw| ≤ FloatFormat.fp32.maxFinite := by
    have h1 := mul_le_mul_of_nonneg_right hMnextHi (by linarith : (0 : 𝕜) ≤ 1 + max cMag mR.mag.toField)
    linarith
  obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 ftz hzHwMax
  have hround := abs_hwFit_sub_le .f32 { ftz := ftz } hrHw hzHwMax
  have hunit : roundUnit FloatFormat.fp32 none = ((Dy.nearestUnit .fp32).toField : 𝕜) := by
    simp [roundUnit, Dy.nearestUnit_toField]
  have hu : (0 : 𝕜) ≤ (Dy.nearestUnit .fp32).toField := by rw [Dy.nearestUnit_toField]; positivity
  have hetaH : fitEta FloatFormat.fp32 { ftz := ftz } ≤ ((Dy.flushEta .fp32 ftz).toField : 𝕜) := by
    rw [Dy.flushEta_toField]
    have hsub : (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ) + 1) =
        2 * (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ)) := by
      rw [zpow_add_one₀ two_ne_zero, mul_comm]
    have hpos : (0 : 𝕜) < (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ)) := zpow_pos (by norm_num) _
    simp only [fitEta, roundEta]; linarith
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hunit] at hround
  have huSz := mul_le_mul_of_nonneg_left hzHwLe hu
  have htri := abs_sub_le rHw zHw z
  rw [evalVal_fbin_exact envS M0 .add { ftz := ftz } rfl .f32 vc vr, exactLanes_scalar _ _ rfl,
    elem_of_ofVal (ty := .f32) rfl hcOfE, elem_of_ofVal (ty := .f32) rfl hrOfE] at hf
  simp only [Option.bind_some, FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  refine ⟨z, rHw, Mnext, .num .fp32 rHw, ?_, by simp [z, FTy.fmt, FP.ofVal], by simp [FP.ofVal], hzM, hMnextHi, ?_⟩
  · simp only [SymTerm.hwVal, hcHw, hrHw0, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 { ftz := ftz } _ rfl,
      elem_of_ofVal (ty := .f32) rfl hcOfH, elem_of_ofVal (ty := .f32) rfl hrOfH,
      Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some, flushIn_coe,
      FP.bin, FP.add, Bool.false_eq_true, ↓reduceIte, hwFit_eq_ftz_nearest .f32 (m := { ftz := ftz }) (Or.inl rfl),
      FTy.fmt]
    simpa [zHw] using congrArg (Option.map (Val.num FloatFormat.fp32)) hrHw
  · linarith

/-- Chain induction over a list of uniform fp32 addends (`mkAddChain ftz initTerm ls`). -/
theorem addChain_mag_ind {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ftz : Bool} {T : Nat} {mR : MagDyEst}
    (hu0 : (0 : 𝕜) ≤ (Dy.nearestUnit .fp32).toField)
    (hmR0 : (0 : 𝕜) ≤ mR.mag.toField)
    (hAstep0 : (0 : 𝕜) ≤ (1 + (Dy.nearestUnit .fp32).toField) *
      (mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) + (Dy.flushEta .fp32 ftz).toField)
    (hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      ((r : 𝕜) * mR.magHi.toField + mR.magHi.toField) *
        (1 + max ((1 + (Dy.nearestUnit .fp32).toField) ^ r * (1 + mR.mag.toField) - 1) mR.mag.toField) +
      ((r : 𝕜) * (1 + (Dy.nearestUnit .fp32).toField) ^ r *
        ((1 + (Dy.nearestUnit .fp32).toField) *
          (mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) + (Dy.flushEta .fp32 ftz).toField) +
        mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) ≤ FloatFormat.fp32.maxFinite) :
    ∀ (ls : List SymTerm) (initTerm : SymTerm) (r : ℕ),
      r + ls.length ≤ T →
      (∀ t ∈ ls, ShiftMagHolds sites mR unspecified envS envHw M0 .fp32 t) →
      (∀ vc : Val 𝕜, shiftVal sites unspecified envS envHw M0 initTerm = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), initTerm.hwVal unspecified envHw M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ (r : 𝕜) * mR.magHi.toField ∧
          |cHw - cEx| ≤ ((1 + (Dy.nearestUnit .fp32).toField) ^ r * (1 + mR.mag.toField) - 1) * Mc +
            (r : 𝕜) * (1 + (Dy.nearestUnit .fp32).toField) ^ r *
              ((1 + (Dy.nearestUnit .fp32).toField) *
                (mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) + (Dy.flushEta .fp32 ftz).toField)) →
      ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 (mkAddChain ftz initTerm ls) = some vE →
        ∃ (ex hw M : 𝕜) (vH : Val 𝕜), (mkAddChain ftz initTerm ls).hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
          |ex| ≤ M ∧ M ≤ ((r + ls.length : ℕ) : 𝕜) * mR.magHi.toField ∧
          |hw - ex| ≤ ((1 + (Dy.nearestUnit .fp32).toField) ^ (r + ls.length) * (1 + mR.mag.toField) - 1) * M +
            ((r + ls.length : ℕ) : 𝕜) * (1 + (Dy.nearestUnit .fp32).toField) ^ (r + ls.length) *
              ((1 + (Dy.nearestUnit .fp32).toField) *
                (mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) + (Dy.flushEta .fp32 ftz).toField) := by
  set u : 𝕜 := (Dy.nearestUnit .fp32).toField
  set eta : 𝕜 := (Dy.flushEta .fp32 ftz).toField
  set fl : 𝕜 := (addFlushInDy ftz).toField
  set g : 𝕜 := 1 + u
  set aIn : 𝕜 := mR.abs.toField + fl + fl
  set Astep : 𝕜 := g * aIn + eta
  have hg1 : (1 : 𝕜) ≤ g := by linarith
  intro ls
  induction ls with
  | nil =>
    intro initTerm r _ _ hInit vE hvE
    simpa [mkAddChain] using hInit vE hvE
  | cons t rest ih =>
    intro initTerm r hLen hTs hInit vE hvE
    have hr1 : r + 1 ≤ T := by simp only [List.length_cons] at hLen; omega
    have hCmag0 : 0 ≤ g ^ r * (1 + mR.mag.toField) - 1 := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mR.mag.toField)
      linarith
    have hCabs0 : 0 ≤ (r : 𝕜) * g ^ r * Astep :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by linarith) r)) hAstep0
    have hStep := add_mag_step (hTs t (List.mem_cons_self ..)) hCmag0 hCabs0 (hStepMonotone r hr1) hInit
    have hNextInit : ∀ vc : Val 𝕜,
        shiftVal sites unspecified envS envHw M0 (.app2 (.fbin .add { ftz := ftz } .f32) initTerm t) = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜),
          (SymTerm.app2 (.fbin .add { ftz := ftz } .f32) initTerm t).hwVal unspecified envHw M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ ((r + 1 : ℕ) : 𝕜) * mR.magHi.toField ∧
          |cHw - cEx| ≤ (g ^ (r + 1) * (1 + mR.mag.toField) - 1) * Mc + ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
      intro vc hvc
      obtain ⟨ex1, hw1, M1, vH1, hhw1, hofE1, hofH1, hexM1, hMhi1, herr1⟩ := hStep vc hvc
      have hMaxEq : max (g ^ r * (1 + mR.mag.toField) - 1) mR.mag.toField = g ^ r * (1 + mR.mag.toField) - 1 := by
        apply max_eq_left
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mR.mag.toField)
        linarith
      have hMagEq : g * (g ^ r * (1 + mR.mag.toField) - 1) + u = g ^ (r + 1) * (1 + mR.mag.toField) - 1 := by
        rw [pow_succ']; simp only [g]; ring
      have hAbsLe : g * ((r : 𝕜) * g ^ r * Astep + mR.abs.toField + fl + fl) + eta ≤
          ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
        have hgR1 : (1 : 𝕜) ≤ g ^ (r + 1) := one_le_pow₀ hg1
        have heq : g * ((r : 𝕜) * g ^ r * Astep + mR.abs.toField + fl + fl) + eta =
            (r : 𝕜) * g ^ (r + 1) * Astep + Astep := by rw [pow_succ']; simp only [Astep, aIn]; ring
        have hA1 : Astep ≤ g ^ (r + 1) * Astep := by simpa using mul_le_mul_of_nonneg_right hgR1 hAstep0
        rw [heq, Nat.cast_add, Nat.cast_one]; linarith
      refine ⟨ex1, hw1, M1, vH1, hhw1, hofE1, hofH1, hexM1, by push_cast; linarith, ?_⟩
      rw [hMaxEq, hMagEq] at herr1
      linarith
    have hRes := ih (.app2 (.fbin .add { ftz := ftz } .f32) initTerm t) (r + 1)
      (by simp only [List.length_cons] at hLen; omega)
      (fun t' ht' => hTs t' (List.mem_cons_of_mem _ ht'))
      hNextInit vE hvE
    have hLenEq : r + 1 + rest.length = r + (t :: rest).length := by simp; omega
    rw [mkAddChain, ← hLenEq]
    exact hRes

/-- Rule: closed-form fp32 addition accumulation fold (`init = 0`, `update = mkAddChain ftz self rs`,
`0 ≤ kv ≤ N_max`) producing BOTH `ShiftDyHolds outDy` and `ShiftMagHolds outMag` in O(log(N_max · j)). -/
theorem rule_shift_addFold_dyMag {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {f : FoldSummary} (hf : f ∈ S.folds)
    (hth : f.thread = .var .tid)
    (hinit : f.init = .const 0)
    {ftz : Bool} {rs : List SymTerm}
    (hupd : f.update = mkAddChain ftz (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) rs)
    {N_max : Nat} {mR outMag : MagDyEst} {outDy : DyEst}
    {tArg kInner : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kInner.noRounding = true) (hkNe : noExactCallVars kInner = true)
    (hkLe : ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m)
    (hchk : checkAddFoldDyMag ftz N_max rs.length mR outMag outDy = true)
    (hrs : ∀ tv : ℤ, ∀ q : ℕ, q < N_max → ∀ t ∈ rs,
      ShiftMagHolds S.shiftSites mR unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 .fp32 t)
    (hOuterH : ∀ i < f.depth, envHw (.iter i) = envHw0 (.iter i) := by intro _ h; exact absurd h (Nat.not_lt_zero _))
    (hOuterS : ∀ i < f.depth, envS0 (.iter i) = envHw0 (.iter i) := by intro _ h; exact absurd h (Nat.not_lt_zero _)) :
    ShiftDyHolds S.shiftSites outDy unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) ∧
    ShiftMagHolds S.shiftSites outMag unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
  unfold checkAddFoldDyMag at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hTlt, hmRval⟩, hMaxB⟩, hWeak⟩, hDyChk⟩ := hchk
  simp only [MagDyEst.valid, Bool.and_eq_true] at hmRval
  have hmRM0 : (0 : 𝕜) ≤ mR.mag.toField := Dy.nonneg_sound hmRval.1.1
  have hmRA0 : (0 : 𝕜) ≤ mR.abs.toField := Dy.nonneg_sound hmRval.1.2
  have hmRH0 : (0 : 𝕜) ≤ mR.magHi.toField := Dy.nonneg_sound hmRval.2
  set T := N_max * rs.length
  set u : 𝕜 := (Dy.nearestUnit .fp32).toField
  set eta : 𝕜 := (Dy.flushEta .fp32 ftz).toField
  set fl : 𝕜 := (addFlushInDy ftz).toField
  set g : 𝕜 := 1 + u
  set aIn : 𝕜 := mR.abs.toField + fl + fl
  set Astep : 𝕜 := g * aIn + eta
  have hu0 : 0 ≤ u := by simp only [u]; rw [Dy.nearestUnit_toField]; positivity
  have heta0 : 0 ≤ eta := by
    simp only [eta]; rw [Dy.flushEta_toField]
    have : (0 : 𝕜) ≤ if ftz = true then (2 : 𝕜) ^ FloatFormat.fp32.emin else 0 := by split_ifs <;> positivity
    positivity
  have hfl0 : 0 ≤ fl := by
    cases ftz
    · simp [fl, addFlushInDy, Dy.zero, Dy.toField]
    · simp only [fl, addFlushInDy, ↓reduceIte, Dy.toField_pow2]; positivity
  have hg1 : (1 : 𝕜) ≤ g := by linarith
  have haIn0 : 0 ≤ aIn := by simp only [aIn]; linarith
  have hAstep0 : 0 ≤ Astep := by simp only [Astep]; positivity
  have hgPowLe : g ^ T ≤ (dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField := by
    have := dyPowUpFuel_sound (𝕜 := 𝕜) (base := Dy.one.add (Dy.nearestUnit .fp32))
      (by simp only [Dy.toField_add, Dy.toField_one]; linarith) 20 T hTlt
    simpa only [g, u, Dy.toField_add, Dy.toField_one] using this
  have hMaxFinal :
      (T : 𝕜) * mR.magHi.toField +
      ((dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField * (1 + mR.mag.toField) - 1) * ((T : 𝕜) * mR.magHi.toField) +
      ((T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField * Astep) ≤ FloatFormat.fp32.maxFinite := by
    have h := Dy.le_sound (𝕜 := 𝕜) hMaxB
    simp only [Dy.toField_add, Dy.toField_sub, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt,
      Dy.maxFinite_toField, Int.cast_natCast] at h
    simpa [g, u, eta, fl, aIn, Astep, add_assoc] using h
  have hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      ((r : 𝕜) * mR.magHi.toField + mR.magHi.toField) *
        (1 + max (g ^ r * (1 + mR.mag.toField) - 1) mR.mag.toField) +
      ((r : 𝕜) * g ^ r * Astep + mR.abs.toField + fl + fl) ≤ FloatFormat.fp32.maxFinite := by
    intro r hr
    have hgR1 : (1 : 𝕜) ≤ g ^ r := one_le_pow₀ hg1
    have hMaxEq : max (g ^ r * (1 + mR.mag.toField) - 1) mR.mag.toField = g ^ r * (1 + mR.mag.toField) - 1 :=
      max_eq_left (by nlinarith)
    have hrT : ((r + 1 : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hr
    have hgRT : g ^ r ≤ (dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField :=
      (pow_le_pow_right₀ hg1 (by omega)).trans hgPowLe
    have hgR1T : g ^ (r + 1) ≤ (dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField :=
      (pow_le_pow_right₀ hg1 hr).trans hgPowLe
    have hHiEq : (r : 𝕜) * mR.magHi.toField + mR.magHi.toField = ((r + 1 : ℕ) : 𝕜) * mR.magHi.toField := by push_cast; ring
    have hHiLe : ((r + 1 : ℕ) : 𝕜) * mR.magHi.toField ≤ (T : 𝕜) * mR.magHi.toField :=
      mul_le_mul_of_nonneg_right hrT hmRH0
    have hF1 : ((r + 1 : ℕ) : 𝕜) * mR.magHi.toField * (g ^ r * (1 + mR.mag.toField)) ≤
        (T : 𝕜) * mR.magHi.toField * ((dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField * (1 + mR.mag.toField)) :=
      mul_le_mul hHiLe (mul_le_mul_of_nonneg_right hgRT (by linarith)) (by positivity) (by positivity)
    have haInLeA : aIn ≤ Astep := by
      have : aIn ≤ g * aIn := by nlinarith
      linarith
    have hAbsLe : (r : 𝕜) * g ^ r * Astep + aIn ≤ (T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField * Astep := by
      have h1 : (r : 𝕜) * g ^ r * Astep + aIn ≤ ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
        have hgr : g ^ r ≤ g ^ (r + 1) := pow_le_pow_right₀ hg1 (Nat.le_succ r)
        have h1' : (r : 𝕜) * g ^ r ≤ (r : 𝕜) * g ^ (r + 1) := mul_le_mul_of_nonneg_left hgr (Nat.cast_nonneg r)
        have h2' : 1 ≤ g ^ (r + 1) := one_le_pow₀ hg1
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith
      have h2 : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) ≤ (T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField :=
        mul_le_mul hrT hgR1T (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hAstep0)
    rw [hMaxEq, hHiEq]
    have hAlg : ((r + 1 : ℕ) : 𝕜) * mR.magHi.toField * (1 + (g ^ r * (1 + mR.mag.toField) - 1)) =
        ((r + 1 : ℕ) : 𝕜) * mR.magHi.toField * (g ^ r * (1 + mR.mag.toField)) := by ring
    have hAlg2 : (T : 𝕜) * mR.magHi.toField +
        ((dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField * (1 + mR.mag.toField) - 1) * ((T : 𝕜) * mR.magHi.toField) =
        (T : 𝕜) * mR.magHi.toField * ((dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T).toField * (1 + mR.mag.toField)) := by ring
    have haEq : (r : 𝕜) * g ^ r * Astep + mR.abs.toField + fl + fl = (r : 𝕜) * g ^ r * Astep + aIn := by
      simp only [aIn]; ring
    rw [hAlg, haEq]; linarith
  have hkPackNoR : (iterPack kInner f.depth).noRounding = true := iterPack_noRounding hkNoR
  have hkPackNe : noExactCallVars (iterPack kInner f.depth) = true := iterPack_noExactCallVars hkNe
  generalize hgpEq : dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T = gPowDy at hgPowLe hMaxFinal hStepMonotone hWeak
  have hMagOut : ShiftMagHolds S.shiftSites
      ⟨(gPowDy.mul (Dy.one.add mR.mag)).sub Dy.one,
       (((Dy.ofInt T).mul gPowDy).mul
         (((Dy.one.add (Dy.nearestUnit .fp32)).mul ((mR.abs.add (addFlushInDy ftz)).add (addFlushInDy ftz))).add (Dy.flushEta .fp32 ftz))),
       (Dy.ofInt T).mul mR.magHi⟩
      unspecified envS envHw M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
    have hgPowGe1 : (1 : 𝕜) ≤ gPowDy.toField := (one_le_pow₀ hg1).trans hgPowLe
    refine ⟨by
              simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
              have := mul_le_mul_of_nonneg_right hgPowGe1 (by linarith only [hmRM0] : (0 : 𝕜) ≤ 1 + mR.mag.toField)
              linarith only [this, hmRM0],
            by
              simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
              change 0 ≤ (T : 𝕜) * gPowDy.toField * Astep
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (zero_le_one.trans hgPowGe1)) hAstep0,
            by
              simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]
              exact mul_nonneg (Nat.cast_nonneg T) hmRH0,
            fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkPackNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkPackNoR hkPackNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : (iterPack kInner f.depth).evalVal envHw M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hvE
        cases vt <;> try (simp [Fn2.evalVal] at hvE)
        cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kvPack
        obtain ⟨kv, hkiE, hpackEq, houtH⟩ := evalVal_iterPack hkE
        have hkvPackEq : kvPack = foldKey envHw0 f.depth kv :=
          hpackEq.trans (foldKey_congr kv fun i hi => hOuterH i hi)
        subst hkvPackEq
        obtain ⟨hkv0, hkvLe, hTripsOk⟩ := hkLe kv hkiE
        set kNat : ℕ := kv.toNat
        have hkNatEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
        have hkNatLe : kNat ≤ N_max := by omega
        have hFoldInd : ∀ (q : ℕ), q ≤ kNat →
            ∀ vq : Val 𝕜, envS0 (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) = some vq →
              ∃ (ex hw M : 𝕜) (vH : Val 𝕜),
                envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) = some vH ∧
                FP.ofVal .fp32 vq = some (ex : ExtReal 𝕜) ∧
                FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
                |ex| ≤ M ∧ M ≤ ((q * rs.length : ℕ) : 𝕜) * mR.magHi.toField ∧
                |hw - ex| ≤ (g ^ (q * rs.length) * (1 + mR.mag.toField) - 1) * M +
                  ((q * rs.length : ℕ) : 𝕜) * g ^ (q * rs.length) * Astep := by
          intro q
          induction q with
          | zero =>
            intro _ vq hvq
            have h0S := (hshRuns.2.2.2 f hf hth tv).1
            have h0H := (hruns.2.2.1 f hf hth tv).2.1
            rw [Nat.cast_zero, h0S, hinit] at hvq
            simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvq; subst hvq
            rw [Nat.cast_zero, h0H, hinit]
            have h0of : FP.ofVal .fp32 (Val.int 0 : Val 𝕜) = some ((0 : 𝕜) : ExtReal 𝕜) := by
              simp [FP.ofVal, FP.ofBits, FloatBits.decode, FloatFormat.fp32, FloatBits.width,
                FP.negInf, FP.posInf, FloatFormat.mbits]
            refine ⟨0, 0, 0, .int 0, rfl, h0of, h0of, by simp, by simp, by simp⟩
          | succ q ih =>
            intro hqLe vq hvq
            have hqLt : (q : ℤ) < kv := by omega
            have hqLtN : q < N_max := by omega
            have hTr : ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m :=
              hTripsOk tv htE q hqLt
            have hStepS := (hshRuns.2.2.2 f hf hth tv).2 (q : ℤ) (Int.natCast_nonneg q) hTr
            have hStepH := (hruns.2.2.1 f hf hth tv).2.2 (q : ℤ) (Int.natCast_nonneg q) hTr
            rw [show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by omega, hStepS, hupd] at hvq
            rw [show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by omega, hStepH.2, hupd]
            have hSelf : ∀ vc : Val 𝕜,
                shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
                  (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) = some vc →
                ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜),
                  (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)).hwVal
                    unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
                  FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
                  FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
                  |cEx| ≤ Mc ∧ Mc ≤ ((q * rs.length : ℕ) : 𝕜) * mR.magHi.toField ∧
                  |cHw - cEx| ≤ (g ^ (q * rs.length) * (1 + mR.mag.toField) - 1) * Mc +
                    ((q * rs.length : ℕ) : 𝕜) * g ^ (q * rs.length) * Astep := by
              intro vc hvc
              have hrCar : readExpShift S.shiftSites
                  (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) =
                  .app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth) := by
                rw [readExpShift_of_readsMath_false rfl rfl, readExpShiftChildren,
                  readExpShift_eq_self_of_noRounding (t := .var .tid) rfl,
                  readExpShift_eq_self_of_noRounding (iterPack_noRounding rfl)]
              have hTidShift : shiftEvalVal S.shiftSites unspecified
                  (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 (.var .tid) = some (.int tv) := by
                simp [shiftEvalVal, envAt]
              have hPackShift : shiftEvalVal S.shiftSites unspecified
                  (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 (iterPack (.var (.iter f.depth)) f.depth) =
                  some (.int (foldKey envHw0 f.depth q)) := by
                have h1 := shiftEvalVal_iterPack_of (sites := S.shiftSites) (unspecified := unspecified)
                  (envS := envAt envS0 f.depth tv q) (envHw := envAt envHw0 f.depth tv q) (M0 := M0)
                  (base := .var (.iter f.depth)) (d := f.depth) (kb := (q : ℤ))
                  (by simp [shiftEvalVal, envAt])
                  (fun i hi => by
                    obtain ⟨zi, hzi⟩ := houtH i hi
                    refine ⟨zi, ?_⟩
                    simp only [envAt, beq_iff_eq, show (Var.iter i = .tid) ↔ False by simp,
                      show (Var.iter i = .iter f.depth) ↔ False by simp [Nat.ne_of_lt hi], ↓reduceIte]
                    rw [hOuterS i hi, ← hOuterH i hi, hzi])
                rw [h1]; congr 2
                exact foldKey_congr (q : ℤ) fun i hi => by
                  simp only [envAt, beq_iff_eq, show (Var.iter i = .tid) ↔ False by simp,
                    show (Var.iter i = .iter f.depth) ↔ False by simp [Nat.ne_of_lt hi], ↓reduceIte]
                  exact hOuterS i hi
              rw [shiftVal, hrCar, shiftEvalVal, hTidShift, hPackShift] at hvc
              simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal] at hvc
              have hCarS : envAt envS0 f.depth tv q (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) =
                  envS0 (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) := by
                simp [envAt]
              rw [hCarS] at hvc
              obtain ⟨cEx, cHw, Mc, vcHw, hHwC, rest⟩ := ih (by omega) vc hvc
              refine ⟨cEx, cHw, Mc, vcHw, ?_, rest⟩
              have hPackNoR : (iterPack (.var (.iter f.depth)) f.depth).noRounding = true := iterPack_noRounding rfl
              have hPackHw : (iterPack (.var (.iter f.depth)) f.depth).hwVal unspecified (envAt envHw0 f.depth tv q) M0 =
                  some (.int (foldKey envHw0 f.depth q)) := by
                rw [hwVal_eq_evalVal _ _ _ _ hPackNoR]
                have h1 := evalVal_iterPack_of (env := envAt envHw0 f.depth tv q) (M0 := M0)
                  (base := .var (.iter f.depth)) (d := f.depth) (kb := (q : ℤ))
                  (by simp [SymTerm.evalVal, envAt])
                  (fun i hi => by
                    obtain ⟨zi, hzi⟩ := houtH i hi
                    refine ⟨zi, ?_⟩
                    simp only [envAt, beq_iff_eq, show (Var.iter i = .tid) ↔ False by simp,
                      show (Var.iter i = .iter f.depth) ↔ False by simp [Nat.ne_of_lt hi], ↓reduceIte]
                    rw [← hOuterH i hi, hzi])
                rw [h1]; congr 2
                exact foldKey_congr (q : ℤ) fun i hi => by
                  simp only [envAt, beq_iff_eq, show (Var.iter i = .tid) ↔ False by simp,
                    show (Var.iter i = .iter f.depth) ↔ False by simp [Nat.ne_of_lt hi], ↓reduceIte]
              have hTidEnv : envAt envHw0 f.depth tv q .tid = some (.int tv) := by simp [envAt]
              have hCarH : envAt envHw0 f.depth tv q (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) =
                  envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) := by
                simp [envAt]
              simp only [SymTerm.hwVal, hPackHw, hTidEnv, Option.bind_eq_bind, Option.bind_some,
                Fn2.hwEvalWithInf, Fn2.hwEval, hCarH, hHwC]
            have hLenR : q * rs.length + rs.length ≤ T := by
              have h1 : (q + 1) * rs.length ≤ N_max * rs.length := Nat.mul_le_mul_right _ (by omega)
              simpa [Nat.succ_mul] using h1
            have hStepRes :=
              addChain_mag_ind hu0 hmRM0 hAstep0 hStepMonotone rs _ (q * rs.length) hLenR (hrs tv q hqLtN) hSelf vq hvq
            have hMulEq : q * rs.length + rs.length = (q + 1) * rs.length := by ring
            simpa only [hMulEq] using hStepRes
        rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kv)) rfl, ← hkNatEq] at hvE
        obtain ⟨ex, hw, M, vH, hHwV, hofE, hofH, hexM, hMhi, herr⟩ := hFoldInd kNat le_rfl vE hvE
        have hHwCall : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)).hwVal unspecified envHw M0 = some vH := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkPackNoR, hkE, Option.bind_eq_bind, Option.bind_some,
            Fn2.hwEvalWithInf, Fn2.hwEval]
          rw [hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kv)) rfl, ← hkNatEq, hHwV]
        have hkStepLe : kNat * rs.length ≤ T := Nat.mul_le_mul_right _ hkNatLe
        have hkStepCast : ((kNat * rs.length : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hkStepLe
        have hgLe : g ^ (kNat * rs.length) ≤ gPowDy.toField := (pow_le_pow_right₀ hg1 hkStepLe).trans hgPowLe
        have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hexM
        have hMhiFinal : M ≤ ((Dy.ofInt T).mul mR.magHi).toField := by
          simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]
          exact hMhi.trans (mul_le_mul_of_nonneg_right hkStepCast hmRH0)
        have hErrFinal : |hw - ex| ≤
            ((gPowDy.mul (Dy.one.add mR.mag)).sub Dy.one).toField * M +
            ((((Dy.ofInt T).mul gPowDy).mul
              (((Dy.one.add (Dy.nearestUnit .fp32)).mul ((mR.abs.add (addFlushInDy ftz)).add (addFlushInDy ftz))).add
                (Dy.flushEta .fp32 ftz)))).toField := by
          simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
          have h1 : (g ^ (kNat * rs.length) * (1 + mR.mag.toField) - 1) * M ≤ (gPowDy.toField * (1 + mR.mag.toField) - 1) * M :=
            mul_le_mul_of_nonneg_right (by nlinarith) hM0
          have h2 : ((kNat * rs.length : ℕ) : 𝕜) * g ^ (kNat * rs.length) ≤ (T : 𝕜) * gPowDy.toField :=
            mul_le_mul hkStepCast hgLe (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
          have h3 : ((kNat * rs.length : ℕ) : 𝕜) * g ^ (kNat * rs.length) * Astep ≤ (T : 𝕜) * gPowDy.toField * Astep :=
            mul_le_mul_of_nonneg_right h2 hAstep0
          have hAeq : (1 + (Dy.nearestUnit .fp32).toField) *
              (mR.abs.toField + (addFlushInDy ftz).toField + (addFlushInDy ftz).toField) +
              (Dy.flushEta .fp32 ftz).toField = Astep := rfl
          rw [hAeq]; linarith
        exact ⟨ex, hw, M, vH, hHwCall, hofE, hofH, hexM, hMhiFinal, hErrFinal⟩
  have hMag := rule_shift_magWeaken hWeak hMagOut
  exact ⟨rule_shift_dyOfMag hDyChk hMag, hMag⟩

/-- Rule: 1-step evaluation of a loop-carried call `carried(f, tArg, iterPack kInner f.depth)` at
`kInner = kv ≥ 1` (`kv - 1 < trips`) directly from `f.update` at `kv - 1` via `FoldRuns`, without
touching `f.init` (handles epilogue/delayed output folds whose `init` is `?`). -/
theorem rule_shift_carried_step_dyMag {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {f : FoldSummary} (hf : f ∈ S.folds) (hth : f.thread = .var .tid)
    {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kInner : SymTerm} {kPrev : ℤ}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kInner.noRounding = true) (hkNe : noExactCallVars kInner = true)
    (hkStep : kInner.evalVal envHw M0 = some (.int (kPrev + 1)))
    (hkPrev0 : 0 ≤ kPrev)
    (hTrips : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
      ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv kPrev) M0) = some (.int n) → kPrev < n)
    (hUpd : ∀ tv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified
        (envAt envS0 f.depth tv kPrev) (envAt envHw0 f.depth tv kPrev) M0 F f.update ∧
      ShiftMagHolds S.shiftSites m unspecified
        (envAt envS0 f.depth tv kPrev) (envAt envHw0 f.depth tv kPrev) M0 F f.update)
    (hOuterH : ∀ i < f.depth, envHw (.iter i) = envHw0 (.iter i) := by intro _ h; exact absurd h (Nat.not_lt_zero _)) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) ∧
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
  have h0 := hUpd 0
  have hkPackNoR : (iterPack kInner f.depth).noRounding = true := iterPack_noRounding hkNoR
  have hkPackNe : noExactCallVars (iterPack kInner f.depth) = true := iterPack_noExactCallVars hkNe
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) = some vE →
      ∃ tv : ℤ,
        shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv kPrev) (envAt envHw0 f.depth tv kPrev) M0 f.update = some vE ∧
        (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)).hwVal unspecified envHw M0 =
          f.update.hwVal unspecified (envAt envHw0 f.depth tv kPrev) M0 := by
    intro vE hvE
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkPackNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkPackNoR hkPackNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : (iterPack kInner f.depth).evalVal envHw M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hvE
        cases vt <;> try (simp [Fn2.evalVal] at hvE)
        cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kvPack
        obtain ⟨kv, hkiE, hpackEq, _⟩ := evalVal_iterPack hkE
        rw [hkStep] at hkiE
        injection hkiE with hkiE'; injection hkiE' with hkvEq
        have hkvPackEq : kvPack = foldKey envHw0 f.depth (kPrev + 1) := by
          rw [hpackEq, ← hkvEq]; exact foldKey_congr (kPrev + 1) fun i hi => hOuterH i hi
        subst hkvPackEq
        have hStepS := (hshRuns.2.2.2 f hf hth tv).2 kPrev hkPrev0 (hTrips tv htE)
        have hStepH := (hruns.2.2.1 f hf hth tv).2.2 kPrev hkPrev0 (hTrips tv htE)
        rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth (kPrev + 1))) rfl, hStepS] at hvE
        obtain ⟨_, _, vH, hhw, _⟩ := (hUpd tv).1.2.2 vE hvE
        refine ⟨tv, hvE, ?_⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkPackNoR, hkE, Option.bind_eq_bind, Option.bind_some,
          Fn2.hwEvalWithInf, Fn2.hwEval]
        rw [hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth (kPrev + 1))) rfl, hStepH.2, hhw]
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, hvU, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hUpd tv).1.2.2 vE hvU
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, hvU, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hUpd tv).2.2.2.2 vE hvU
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Constant-bound helper when `kInner = .var (.iter d)` and `envHw (.iter d) = some (.int kPrev)`
with `0 ≤ kPrev ≤ N` and `f.trips = some (.const N)`. -/
theorem hkLe_iter_const {envHw0 envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {f : FoldSummary} {d N : Nat} {kPrev : ℤ}
    (htrips : f.trips = some (.const (N : ℤ)))
    (hkVal : envHw (.iter d) = some (.int kPrev))
    (hk0 : 0 ≤ kPrev) (hkLeN : kPrev ≤ (N : ℤ)) :
    ∀ kv : ℤ, (SymTerm.var (.iter d)).evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N : ℤ) ∧
      ∀ tv : ℤ, (SymTerm.var .tid).evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m := by
  intro kv hkv
  simp only [SymTerm.evalVal, hkVal, Option.some.injEq, Val.int.injEq] at hkv
  subst hkv
  refine ⟨hk0, hkLeN, fun tv _ q hq m hm => ?_⟩
  rw [htrips] at hm
  simp only [Option.bind_some, SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hm
  omega

/-- Constant-trips helper for `rule_shift_mmaAccFold_dyMag` / `rule_shift_addFold_dyMag` at any
thread term `tArg` when `kInner = .const K` (`0 ≤ K ≤ N`) and `f.trips = some (.const N)`. -/
theorem hkLe_const_trips_any {envHw0 envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {f : FoldSummary} {K N : Nat} {tArg : SymTerm}
    (htrips : f.trips = some (.const (N : ℤ))) (hKN : K ≤ N) :
    ∀ kv : ℤ, (SymTerm.const (K : ℤ)).evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m := by
  intro kv hkv
  simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hkv
  subst hkv
  refine ⟨Int.natCast_nonneg K, Int.ofNat_le.mpr hKN, fun tv _ q hq m hm => ?_⟩
  rw [htrips] at hm
  simp only [Option.bind_some, SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hm
  omega

end AddFoldRules


/-! ## 6. Zero Constant & Constant-Trips Fold Helpers for GEMM Replay -/

section GemmHelpers

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Rule: constant `0` satisfies `ShiftDyHolds ⟨0,0,0,0⟩` and `ShiftMagHolds ⟨0,0,0⟩` for fp32/bf16/fp16. -/
theorem rule_shift_zero_dyMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat}
    (hF : F = .fp32 ∨ F = .bf16 ∨ F = .fp16) :
    ShiftDyHolds sites ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩ unspecified envS envHw M0 F (.const 0) ∧
    ShiftMagHolds sites ⟨Dy.zero, Dy.zero, Dy.zero⟩ unspecified envS envHw M0 F (.const 0) := by
  have hof : FP.ofVal F (Val.int 0 : Val 𝕜) = some ((0 : 𝕜) : ExtReal 𝕜) := by
    rcases hF with rfl | rfl | rfl <;>
      simp [FP.ofVal, FP.ofBits, FloatBits.decode, FloatFormat.fp32, FloatFormat.bf16, FloatFormat.fp16,
        FloatBits.width, FP.negInf, FP.posInf, FloatFormat.ebits, FloatFormat.mbits] <;>
      norm_num
  constructor
  · refine ⟨by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField], fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE; subst hvE
    exact ⟨0, 0, .int 0, rfl, hof, hof, by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField]⟩
  · refine ⟨by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField], fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE; subst hvE
    exact ⟨0, 0, 0, .int 0, rfl, hof, hof, by simp, by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField]⟩

/-- Constant-trips helper for `rule_shift_mmaAccFold_dyMag` when `kArg = .const N` and `f.trips = some (.const N)`. -/
theorem hkLe_const_trips {envHw0 envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {f : FoldSummary} {N : Nat}
    (htrips : f.trips = some (.const (N : ℤ))) :
    ∀ kv : ℤ, (SymTerm.const (N : ℤ)).evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N : ℤ) ∧
      ∀ tv : ℤ, (SymTerm.var .tid).evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m := by
  intro kv hkv
  simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hkv
  subst hkv
  refine ⟨Int.natCast_nonneg N, le_rfl, fun tv _ q hq m hm => ?_⟩
  rw [htrips] at hm
  simp only [Option.bind_some, SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hm
  omega

/- When `sites = []`, `readExpShift []` equals `SymTerm.readExp`, and `log2eMultipleShift []` equals `SymTerm.log2eMultiple`. -/
theorem readExpShift_nil_and_log2e (t : SymTerm) :
    readExpShift [] t = t.readExp ∧ log2eMultipleShift [] t = t.log2eMultiple := by
  have ihR : ∀ u : SymTerm, sizeOf u < sizeOf t → readExpShift [] u = u.readExp :=
    fun u _ => (readExpShift_nil_and_log2e u).1
  have ihL : ∀ u : SymTerm, sizeOf u < sizeOf t → log2eMultipleShift [] u = u.log2eMultiple :=
    fun u _ => (readExpShift_nil_and_log2e u).2
  constructor
  · cases t with
    | const _ | var _ | unknown => rfl
    | app1 g a =>
      have hRa := ihR a (by simp_wf; try omega)
      have hLa := ihL a (by simp_wf; try omega)
      cases g with
      | assumed s =>
        rw [readExpShift.eq_def, SymTerm.readExp.eq_def]
        dsimp only
        rw [List.contains_nil, if_neg Bool.false_ne_true, hRa]
      | fun1 op m ty =>
        cases op <;> cases ty
        all_goals try (rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa]; done)
        -- only `ex2 .f32` remains
        cases a with
        | app2 g2 x y =>
          cases g2 with
          | fbin bop m' ty' =>
            cases bop <;> cases ty'
            all_goals try (rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hLa, hRa]; rfl)
            have hRx := ihR x (by simp_wf; try omega)
            have hRy := ihR y (by simp_wf; try omega)
            cases y with
            | const c =>
              rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRx]
            | _ =>
              cases x with
              | const c =>
                rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRy]
              | _ =>
                rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hLa, hRa]; rfl
          | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hLa, hRa]; rfl
        | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hLa, hRa]; rfl
      | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa]
    | app2 g a b =>
      have hRa := ihR a (by simp_wf; try omega)
      have hRb := ihR b (by simp_wf; try omega)
      cases g with
      | fbin op m ty =>
        cases op <;> cases ty
        all_goals try (rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]; done)
        -- only `mul .f32` remains
        cases a with
        | app1 g1 x =>
          cases g1 with
          | fun1 u1 m' ty' =>
            cases u1 <;> cases ty'
            all_goals try (rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]; done)
            cases b with
            | const c =>
              have hRx := ihR x (by simp_wf; try omega)
              rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRx]
            | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]
          | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]
        | const c =>
          cases b with
          | app1 g1 x =>
            cases g1 with
            | fun1 u1 m' ty' =>
              cases u1 <;> cases ty'
              all_goals try (rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]; done)
              have hRx := ihR x (by simp_wf; try omega)
              rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRx]
            | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]
          | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]
        | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]
      | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb]
    | app3 g a b c =>
      have hRa := ihR a (by simp_wf; try omega)
      have hRb := ihR b (by simp_wf; try omega)
      have hRc := ihR c (by simp_wf; try omega)
      cases g with
      | ffma m ty =>
        cases ty
        all_goals try (rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]; done)
        cases a with
        | app1 g1 x =>
          cases g1 with
          | fun1 u1 m' ty' =>
            cases u1 <;> cases ty'
            all_goals try (rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]; done)
            cases b with
            | const k =>
              have hRx := ihR x (by simp_wf; try omega)
              rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRx, hRc]
            | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]
          | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]
        | const k =>
          cases b with
          | app1 g1 x =>
            cases g1 with
            | fun1 u1 m' ty' =>
              cases u1 <;> cases ty'
              all_goals try (rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]; done)
              have hRx := ihR x (by simp_wf; try omega)
              rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRx, hRc]
            | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]
          | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]
        | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]
      | _ => rw [readExpShift.eq_def, SymTerm.readExp.eq_def]; dsimp only; rw [hRa, hRb, hRc]
  · cases t with
    | const c => cases c with | ofNat n => cases n <;> rfl | negSucc _ => rfl
    | var _ | unknown | app1 _ _ => rfl
    | app2 g a b =>
      have hRa := ihR a (by simp_wf; try omega)
      have hRb := ihR b (by simp_wf; try omega)
      have hLa := ihL a (by simp_wf; try omega)
      have hLb := ihL b (by simp_wf; try omega)
      cases g with
      | fbin op m ty =>
        cases op <;> cases ty
        all_goals try rfl
        · -- add .f32
          rw [log2eMultipleShift.eq_def, SymTerm.log2eMultiple.eq_def]; dsimp only; rw [hLa, hLb]; rfl
        · -- sub .f32
          rw [log2eMultipleShift.eq_def, SymTerm.log2eMultiple.eq_def]; dsimp only; rw [hLa, hLb]; rfl
        · -- mul .f32
          cases b with
          | const c =>
            rw [log2eMultipleShift.eq_def, SymTerm.log2eMultiple.eq_def]; dsimp only; rw [hRa]
          | _ =>
            cases a with
            | const c =>
              rw [log2eMultipleShift.eq_def, SymTerm.log2eMultiple.eq_def]; dsimp only; rw [hRb]
            | _ => rfl
      | _ => rfl
    | app3 g a b c =>
      cases g with
      | selp =>
        have hRa := ihR a (by simp_wf; try omega)
        have hLb := ihL b (by simp_wf; try omega)
        have hLc := ihL c (by simp_wf; try omega)
        rw [log2eMultipleShift.eq_def, SymTerm.log2eMultiple.eq_def]; dsimp only; rw [hRa, hLb, hLc]; rfl
      | _ => rfl
termination_by sizeOf t

theorem readExpShift_nil (t : SymTerm) : readExpShift [] t = t.readExp :=
  (readExpShift_nil_and_log2e t).1

/-- When `sites = []`, `shiftEvalVal [] unspecified env env M0 t = t.evalVal env M0`. -/
theorem shiftEvalVal_nil (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) :
    ∀ t : SymTerm, shiftEvalVal [] unspecified env env M0 t = t.evalVal env M0
  | .const _ => rfl
  | .var _ => rfl
  | .unknown => rfl
  | .app1 f a => by
    cases f with
    | assumed s =>
      simp only [shiftEvalVal, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
        SymTerm.evalVal, shiftEvalVal_nil unspecified env M0 a]
      cases a.evalVal env M0 <;> rfl
    | _ => simp only [shiftEvalVal, SymTerm.evalVal, shiftEvalVal_nil unspecified env M0 a]
  | .app2 f a b => by
    simp only [shiftEvalVal, SymTerm.evalVal,
      shiftEvalVal_nil unspecified env M0 a, shiftEvalVal_nil unspecified env M0 b]
  | .app3 f a b c => by
    cases f with
    | selp =>
      simp only [shiftEvalVal, SymTerm.evalVal,
        shiftEvalVal_nil unspecified env M0 a,
        shiftEvalVal_nil unspecified env M0 b,
        shiftEvalVal_nil unspecified env M0 c]
    | wgElemOf g s w =>
      simp only [shiftEvalVal, SymTerm.evalVal,
        shiftEvalVal_nil unspecified env M0 a,
        shiftEvalVal_nil unspecified env M0 b,
        shiftEvalVal_nil unspecified env M0 c]
      rfl
    | familyReadOf g s p =>
      simp only [shiftEvalVal, SymTerm.evalVal,
        shiftEvalVal_nil unspecified env M0 a,
        shiftEvalVal_nil unspecified env M0 b]
      rfl
    | reduce op k =>
      cases op with
      | msum | radd =>
        have ihc : ∀ x : ℤ,
            shiftEvalVal [] unspecified
              (fun v => if v == .bound k then some (.int x) else env v)
              (fun v => if v == .bound k then some (.int x) else env v) M0 c =
            c.evalVal (fun v => if v == .bound k then some (.int x) else env v) M0 :=
          fun x => shiftEvalVal_nil unspecified _ M0 c
        simp only [shiftEvalVal, SymTerm.evalVal,
          shiftEvalVal_nil unspecified env M0 a,
          shiftEvalVal_nil unspecified env M0 b, ihc]
        rfl
      | _ =>
        simp only [shiftEvalVal, SymTerm.evalVal,
          shiftEvalVal_nil unspecified env M0 a,
          shiftEvalVal_nil unspecified env M0 b,
          shiftEvalVal_nil unspecified env M0 c]
    | _ =>
      simp only [shiftEvalVal, SymTerm.evalVal,
        shiftEvalVal_nil unspecified env M0 a,
        shiftEvalVal_nil unspecified env M0 b,
        shiftEvalVal_nil unspecified env M0 c]

/-- When `sites = []`, `shiftVal [] unspecified env env M0 t = exactVal env M0 t`. -/
theorem shiftVal_nil (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : SymTerm) :
    shiftVal [] unspecified env env M0 t = exactVal env M0 t := by
  simp only [shiftVal, exactVal, readExpShift_nil t, shiftEvalVal_nil]

/-- When `S.shiftSites = []`, `S.DefsRunShift unspecified env env M0` holds directly from `S.DefsRun`. -/
theorem defsRunShift_of_nil {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hnil : S.shiftSites = []) (hruns : S.DefsRun unspecified env M0) :
    S.DefsRunShift unspecified env env M0 := by
  refine ⟨fun d hd t k => ?_, fun d hd t k is his => ?_, fun d hd t k n => ?_, fun f hf hth t => ?_⟩
  · rw [hnil, shiftVal_nil]; exact (hruns.1 d hd t k).1
  · rw [hnil, shiftVal_nil]; exact (hruns.2.1 d hd t k is his).1
  · rw [hnil, shiftVal_nil]; exact (hruns.2.2.2.1 d hd t k n).1
  · refine ⟨?_, fun k hk hlt => ?_⟩
    · rw [hnil, shiftVal_nil]; exact (hruns.2.2.1 f hf hth t).1
    · rw [hnil, shiftVal_nil]; exact ((hruns.2.2.1 f hf hth t).2.2 k hk hlt).1

/-- When `S.shiftSites = []`, `ShiftWriteHolds [] ... env env M0 est t` directly gives `est.Holds unspecified env M0 t`. -/
theorem shiftWrite_nil_to_writeDyEst {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {est : WriteDyEst} {t : SymTerm}
    (hnil : S.shiftSites = [])
    (h : ShiftWriteHolds S.shiftSites unspecified env env M0 est t) :
    est.Holds unspecified env M0 t := by
  rw [hnil] at h
  exact shiftWrite_to_writeDyEst (shiftVal_nil unspecified env M0 t) h

/-- If `vs` contains no `.iter _` variables and `env (.iter d) = some (.int kv)`, then
`envAtIndices env d tv kv vs is` agrees with `env` on every loop iteration variable `.iter i`. -/
theorem envAtIndices_iter_eq_of_eq {env : Var → Option (Val 𝕜)} {d : ℕ} {tv kv : ℤ}
    {vs : List Var} {is : List ℤ}
    (hnoIter : vs.all (fun v => match v with | .iter _ => false | _ => true) = true)
    (hkv : env (.iter d) = some (.int kv)) (i : ℕ) :
    envAtIndices env d tv kv vs is (.iter i) = env (.iter i) := by
  have hlookup : (vs.zip is).lookup (.iter i) = none := by
    induction vs generalizing is with
    | nil => rfl
    | cons v vs' ih =>
      cases is with
      | nil => rfl
      | cons z is' =>
        simp only [List.all_cons, Bool.and_eq_true] at hnoIter
        have hne : (Var.iter i == v) = false := by
          cases hba : (Var.iter i == v) with
          | false => rfl
          | true =>
            have heq : Var.iter i = v := beq_iff_eq.mp hba
            subst heq; simp at hnoIter
        simp only [List.zip_cons_cons, List.lookup, hne]
        exact ih hnoIter.2
  simp only [envAtIndices, hlookup, envAt, reduceCtorEq, ↓reduceIte]
  split_ifs with h
  · cases h; exact hkv.symm
  · rfl

/-- Rule: paired `(ShiftDyHolds, ShiftMagHolds)` for calling a `familyDef` whose iteration argument
is `.var (.iter d.depth)` in an environment agreeing with `envHw0` on `.iter d.depth`, threading
`envHw0 (.iter d.depth) = some (.int kv)` into `hbody` (needed when `d.body` calls inner folds of
depth `> d.depth`). -/
theorem rule_shift_familyCall_dyMag_iter {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (heNN : (e.rel.nonneg && e.abs.nonneg) = true)
    (hmVal : m.valid = true)
    (hiterH : envHw (.iter d.depth) = envHw0 (.iter d.depth))
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      envHw0 (.iter d.depth) = some (.int kv) →
      ShiftDyHolds S.shiftSites e unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) ∧
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) := by
  simp only [Bool.and_eq_true] at heNN
  simp only [MagDyEst.valid, Bool.and_eq_true] at hmVal
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) = some vE →
      ∃ tv kv : ℤ, ∃ isv : List ℤ, isv.length = d.indices.length ∧
        envHw0 (.iter d.depth) = some (.int kv) ∧
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg).hwVal
          unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hvE
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh
      (t := .var (.iter d.depth)) rfl rfl
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : envHw (.iter d.depth) with
      | none => simp [htE, SymTerm.evalVal, hkE] at hvE
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [htE, SymTerm.evalVal, hkE, hiE] at hvE
        | some isv =>
          simp only [htE, SymTerm.evalVal, hkE, hiE, Option.bind_some] at hvE
          cases vt <;> try (simp [Fn2.evalVal] at hvE)
          cases vk <;> try (simp [Fn2.evalVal] at hvE)
          rename_i tv kv
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, isv, hlen, hiterH.symm.trans hkE, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE, hkE, hiH,
            Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  refine ⟨⟨Dy.nonneg_sound heNN.1, Dy.nonneg_sound heNN.2, fun vE hvE => ?_⟩,
          ⟨Dy.nonneg_sound hmVal.1.1, Dy.nonneg_sound hmVal.1.2, Dy.nonneg_sound hmVal.2, fun vE hvE => ?_⟩⟩
  · obtain ⟨tv, kv, isv, hlen, hkv, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv isv hlen hkv).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · obtain ⟨tv, kv, isv, hlen, hkv, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv isv hlen hkv).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

end GemmHelpers

/-! ## 7. FP8 `decodeFloat` & Hopper `QGMMA` (`FDA(13)` + `RZ-E8M13`) Replay Rules -/

section Fp8MmaRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Constant `0` satisfies `ShiftDyHolds ⟨0,0,0,0⟩` and `ShiftMagHolds ⟨0,0,0⟩` for FP8 formats (`e4m3fn`/`e5m2`). -/
theorem rule_shift_zero_dyMag_fp8 {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat}
    (hF : F = .e4m3fn ∨ F = .e5m2) :
    ShiftDyHolds sites ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩ unspecified envS envHw M0 F (.const 0) ∧
    ShiftMagHolds sites ⟨Dy.zero, Dy.zero, Dy.zero⟩ unspecified envS envHw M0 F (.const 0) := by
  have hof : FP.ofVal F (Val.int 0 : Val 𝕜) = some ((0 : 𝕜) : ExtReal 𝕜) := by
    rcases hF with rfl | rfl <;>
      simp [FP.ofVal, FP.ofBits, FloatBits.decode, FloatFormat.e4m3fn, FloatFormat.e5m2,
        FloatBits.width, FP.negInf, FP.posInf, FloatFormat.ebits, FloatFormat.mbits] <;>
      norm_num
  constructor
  · refine ⟨by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField], fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE; subst hvE
    exact ⟨0, 0, .int 0, rfl, hof, hof, by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField]⟩
  · refine ⟨by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField], fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE; subst hvE
    exact ⟨0, 0, 0, .int 0, rfl, hof, hof, by simp, by simp [Dy.zero, Dy.toField], by simp [Dy.zero, Dy.toField]⟩

/-- Exact decoding `.app1 (.decodeFloat F) a` widens `F` (`e4m3fn`/`e5m2`) to `fp32` with zero rounding error,
preserving both `ShiftDyHolds` and `ShiftMagHolds` identically. -/
theorem rule_shift_decodeFloat_dyMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {a : SymTerm}
    {e : DyEst} {m : MagDyEst}
    (ha : ShiftDyHolds sites e unspecified envS envHw M0 F a ∧
          ShiftMagHolds sites m unspecified envS envHw M0 F a) :
    ShiftDyHolds sites e unspecified envS envHw M0 .fp32 (.app1 (.decodeFloat F) a) ∧
    ShiftMagHolds sites m unspecified envS envHw M0 .fp32 (.app1 (.decodeFloat F) a) := by
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal sites unspecified envS envHw M0 (.app1 (.decodeFloat F) a) = some vE →
      ∃ va : Val 𝕜, shiftVal sites unspecified envS envHw M0 a = some va ∧
        (FP.ofVal (𝕜 := 𝕜) F va).map (.num .fp32) = some vE := by
    intro vE hvE
    have hr : readExpShift sites (.app1 (.decodeFloat F) a) = .app1 (.decodeFloat F) (readExpShift sites a) := by
      rw [readExpShift_of_readsMath_false rfl rfl]; rfl
    rw [shiftVal, hr] at hvE
    simp only [shiftEvalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvE
    obtain ⟨va, hva, hfn⟩ := hvE
    exact ⟨va, hva, by simpa [Fn1.evalVal] using hfn⟩
  have hHwOf : ∀ {vaH : Val 𝕜} {hw : 𝕜},
      a.hwVal unspecified envHw M0 = some vaH →
      FP.ofVal F vaH = some (hw : ExtReal 𝕜) →
      (SymTerm.app1 (.decodeFloat F) a).hwVal unspecified envHw M0 = some (.num .fp32 (hw : ExtReal 𝕜)) := by
    intro vaH hw haHw hofH
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    apply fn1_hwEvalWithInf_of_some
    simp only [Fn1.hwEval, Fn1.evalVal, hofH, Option.map_some]
  constructor
  · refine ⟨ha.1.1, ha.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨va, hva, hdec⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vaH, haHw, hofE, hofH, hlo, hhi, herr⟩ := ha.1.2.2 va hva
    rw [hofE, Option.map_some, Option.some.injEq] at hdec; subst hdec
    exact ⟨ex, hw, .num .fp32 hw, hHwOf haHw hofH, by simp [FP.ofVal], by simp [FP.ofVal], hlo, hhi, herr⟩
  · refine ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨va, hva, hdec⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vaH, haHw, hofE, hofH, hexM, hMhi, herr⟩ := ha.2.2.2.2 va hva
    rw [hofE, Option.map_some, Option.some.injEq] at hdec; subst hdec
    exact ⟨ex, hw, M, .num .fp32 hw, hHwOf haHw hofH, by simp [FP.ofVal], by simp [FP.ofVal], hexM, hMhi, herr⟩

/-- Unified FP8 TensorCore (`QGMMA`) dot-product predicate carrying BOTH `DyEst` bounds (`eA, eB`) and
magnitude-scaled `MagDyEst` bounds (`mA, mB`) across all `n` factor pairs, with `hwProducts = none`
and `hwProductsFp8 = some (fmt, psHw)`. -/
def UniformDotDyMagHoldsFp8 (sites : List Nat) (fmt : FloatFormat) (n : Nat)
    (eA eB : DyEst) (mA mB : MagDyEst)
    (unspecified : Unspecified 𝕜) (envS envHw : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (d : SymTerm) : Prop :=
  (fmt = .e4m3fn ∨ fmt = .e5m2) ∧
  (0 : 𝕜) ≤ eA.rel.toField ∧ (0 : 𝕜) ≤ eA.abs.toField ∧
  (0 : 𝕜) ≤ eB.rel.toField ∧ (0 : 𝕜) ≤ eB.abs.toField ∧
  (0 : 𝕜) ≤ mA.mag.toField ∧ (0 : 𝕜) ≤ mA.abs.toField ∧ (0 : 𝕜) ≤ mA.magHi.toField ∧
  (0 : 𝕜) ≤ mB.mag.toField ∧ (0 : 𝕜) ≤ mB.abs.toField ∧ (0 : 𝕜) ≤ mB.magHi.toField ∧
  ∀ vD : Val 𝕜, shiftVal sites unspecified envS envHw M0 d = some vD →
    ∃ (psEx psHw ms : List (𝕜 × 𝕜))
      (hEx : psEx.length = n) (hHw : psHw.length = n) (hMs : ms.length = n),
      d.hwProducts unspecified envHw M0 = none ∧
      d.hwProductsFp8 unspecified envHw M0 = some (fmt, psHw) ∧
      FP.ofVal .fp32 vD = some (((psEx.map fun p => p.1 * p.2).sum : 𝕜) : ExtReal 𝕜) ∧
      ∀ j (hj : j < n),
        eA.lo.toField ≤ (psEx[j]'(by omega)).1 ∧ (psEx[j]'(by omega)).1 ≤ eA.hi.toField ∧
        |(psHw[j]'(by omega)).1 - (psEx[j]'(by omega)).1| ≤
          eA.rel.toField * |(psEx[j]'(by omega)).1| + eA.abs.toField ∧
        |(psEx[j]'(by omega)).1| ≤ (ms[j]'(by omega)).1 ∧ (ms[j]'(by omega)).1 ≤ mA.magHi.toField ∧
        |(psHw[j]'(by omega)).1 - (psEx[j]'(by omega)).1| ≤
          mA.mag.toField * (ms[j]'(by omega)).1 + mA.abs.toField ∧
        eB.lo.toField ≤ (psEx[j]'(by omega)).2 ∧ (psEx[j]'(by omega)).2 ≤ eB.hi.toField ∧
        |(psHw[j]'(by omega)).2 - (psEx[j]'(by omega)).2| ≤
          eB.rel.toField * |(psEx[j]'(by omega)).2| + eB.abs.toField ∧
        |(psEx[j]'(by omega)).2| ≤ (ms[j]'(by omega)).2 ∧ (ms[j]'(by omega)).2 ≤ mB.magHi.toField ∧
        |(psHw[j]'(by omega)).2 - (psEx[j]'(by omega)).2| ≤
          mB.mag.toField * (ms[j]'(by omega)).2 + mB.abs.toField

/-- Decidable check for `rule_shift_familyDot_reduceMsum_dyMag_fp8`. -/
def checkReduceMsumDotFp8 (S : KernelNumericsSummary) (d : ReadDefSummary) (k : Nat) (lo hi : ℤ)
    (fmt : FloatFormat) (x y : SymTerm) : Bool :=
  let n := (hi - lo).toNat
  let allowed := dotAllowedVars S d k
  decide (0 < n) &&
  decide (lo + (n : ℤ) = hi) &&
  (fmt == .e4m3fn || fmt == .e5m2) &&
  d.indices.all isLocalVar &&
  symTermEq d.body (.app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y)) &&
  (widenedFp8Elem? x == some fmt) &&
  (widenedFp8Elem? y == some fmt) &&
  !readsMath x && !readsMath y &&
  isSubstSafe allowed x && isSubstSafe allowed y

/-- Rule: calling an FP8 `.reduce .msum` `familyDef` yields `UniformDotDyMagHoldsFp8`. -/
theorem rule_shift_familyDot_reduceMsum_dyMag_fp8 {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin envHw0 M0)
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {k : Nat} {lo hi : ℤ} {fmt : FloatFormat} {x y : SymTerm}
    {eA eB : DyEst} {mA mB : MagDyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hchk : checkReduceMsumDotFp8 S d k lo hi fmt x y = true)
    (hx : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x ∧
      ShiftMagHolds S.shiftSites mA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x)
    (hy : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eB unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 y ∧
      ShiftMagHolds S.shiftSites mB unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 y) :
    UniformDotDyMagHoldsFp8 S.shiftSites fmt (hi - lo).toNat eA eB mA mB unspecified envS envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  unfold checkReduceMsumDotFp8 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnPos, hloHi⟩, hfmtOr⟩, hloc⟩, hbodyEq⟩, hwx⟩, hwy⟩, hnmX⟩, hnmY⟩, hsafeX⟩, hsafeY⟩ := hchk
  have hbody : d.body = .app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y) :=
    symTermEq_eq hbodyEq
  have h0x := hx 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
  have h0y := hy 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
  set n := (hi - lo).toNat
  have hdp : dotPairsFp8 d.body = some (fmt, (List.range n).map fun (i : ℕ) =>
      (x.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none,
       y.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none)) := by
    rw [hbody]
    simp only [dotPairsFp8, guard, Pure.pure, Bind.bind, hwx, hwy, ↓reduceIte,
      Option.bind_some, List.map_cons, List.map_nil, n]
    congr 1; congr 1
    induction (List.range (hi - lo).toNat) with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  refine ⟨hfmtOr, h0x.1.1, h0x.1.2.1, h0y.1.1, h0y.1.2.1,
    h0x.2.1, h0x.2.2.1, h0x.2.2.2.1, h0y.2.1, h0y.2.2.1, h0y.2.2.2.1, fun vD hvD => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvD
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvD
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvD
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvD
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hvD
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hvD
        cases vt <;> try (simp at hvD)
        cases vk <;> try (simp at hvD)
        rename_i tv kv
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen, hbody] at hvD
        simp only [shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind, Option.bind_some] at hvD
        have hRng : (do let a ← List.range (hi - lo).toNat; pure (a : ℤ)) =
            (List.range n).map (fun a : ℕ => (a : ℤ)) := by
          simp only [Bind.bind, Pure.pure, List.bind_eq_flatMap, List.pure_def, n]
          induction (List.range (hi - lo).toNat) with
          | nil => rfl
          | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
        rw [hRng, List.map_map] at hvD
        set bodyTerm : SymTerm := .app2 (.fbin .mul {} .f32) (readExpShift S.shiftSites x) (readExpShift S.shiftSites y)
        have hnmMul : readsMath (.app2 (.fbin .mul {} .f32) x y) = false := by
          cases x with
          | app1 f _ => cases f <;> simp [widenedFp8Elem?] at hwx <;> rfl
          | _ => simp [widenedFp8Elem?] at hwx
        have hShiftBody : readExpShift S.shiftSites (.app2 (.fbin .mul {} .f32) x y) = bodyTerm := by
          rw [readExpShift_of_readsMath_false hnmMul rfl]; rfl
        set termVals : List (Option (Val 𝕜)) := (List.range n).map fun (j : ℕ) =>
          shiftEvalVal S.shiftSites unspecified
            (fun v => if v == .bound k then some (.int (lo + (j : ℤ))) else envAtIndices envS0 d.depth tv kv d.indices isv v)
            (fun v => if v == .bound k then some (.int (lo + (j : ℤ))) else envAtIndices envHw0 d.depth tv kv d.indices isv v)
            M0 bodyTerm
        have hMsumE : msumOf (fun a b => Fn2.mmaSum.evalVal (envAtIndices envS0 d.depth tv kv d.indices isv) M0 a b)
            termVals = some vD := by
          simpa [termVals, hShiftBody, Function.comp_def] using hvD
        have hAllFin : ∀ v ∈ termVals, ∀ val, v = some val → ∃ r : 𝕜, FP.ofVal .fp32 val = some (r : ExtReal 𝕜) := by
          intro v hv val hEq
          simp only [termVals, List.mem_map, List.mem_range] at hv
          obtain ⟨j, hj, rfl⟩ := hv
          simp only [bodyTerm, shiftEvalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hEq
          obtain ⟨va, hva, vb, hvb, hmul⟩ := hEq
          have hxi := (hx tv kv isv hlen (lo + (j : ℤ)) (by omega) (by omega)).1
          have hyi := (hy tv kv isv hlen (lo + (j : ℤ)) (by omega) (by omega)).1
          obtain ⟨exA, _, _, _, hofA, _⟩ := hxi.2.2 va hva
          obtain ⟨exB, _, _, _, hofB, _⟩ := hyi.2.2 vb hvb
          rw [evalVal_fbin_exact _ M0 .mul {} rfl .f32 va vb, exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hofA, elem_of_ofVal (ty := .f32) rfl hofB] at hmul
          simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
          subst hmul; exact ⟨exA * exB, by simp [FP.ofVal, FTy.fmt]⟩
        obtain ⟨rs, hLenRs, hOfSum, hEachRs⟩ := msumOf_fadd_exact hMsumE hAllFin
        rw [List.length_map, List.length_range] at hLenRs
        obtain ⟨hNoCell, hIntEnv⟩ := dotAllowedVars_noCell_int hparams hloc tv kv isv hlen
        have hPerIdx : ∀ (j : ℕ) (hj : j < n),
            ∃ (aEx bEx aHw bHw mAj mBj : 𝕜) (vHa vHb : Val 𝕜),
              rs[j]'(by omega) = aEx * bEx ∧
              (x.replace fun v => if v == .bound k then some (.const (lo + (j : ℤ))) else none).hwVal
                unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 = some vHa ∧
              FP.ofVal .fp32 vHa = some (aHw : ExtReal 𝕜) ∧
              (y.replace fun v => if v == .bound k then some (.const (lo + (j : ℤ))) else none).hwVal
                unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 = some vHb ∧
              FP.ofVal .fp32 vHb = some (bHw : ExtReal 𝕜) ∧
              eA.lo.toField ≤ aEx ∧ aEx ≤ eA.hi.toField ∧ |aHw - aEx| ≤ eA.rel.toField * |aEx| + eA.abs.toField ∧
              |aEx| ≤ mAj ∧ mAj ≤ mA.magHi.toField ∧ |aHw - aEx| ≤ mA.mag.toField * mAj + mA.abs.toField ∧
              eB.lo.toField ≤ bEx ∧ bEx ≤ eB.hi.toField ∧ |bHw - bEx| ≤ eB.rel.toField * |bEx| + eB.abs.toField ∧
              |bEx| ≤ mBj ∧ mBj ≤ mB.magHi.toField ∧ |bHw - bEx| ≤ mB.mag.toField * mBj + mB.abs.toField := by
          intro j hj
          have hStep := hEachRs j (by omega)
          simp only [termVals, List.getElem_map, List.getElem_range] at hStep
          obtain ⟨vp, hvP, hofP⟩ := hStep
          set eS' := fun v => if v == .bound k then some (.int (lo + (j : ℤ))) else envAtIndices envS0 d.depth tv kv d.indices isv v
          set eH' := fun v => if v == .bound k then some (.int (lo + (j : ℤ))) else envAtIndices envHw0 d.depth tv kv d.indices isv v
          simp only [bodyTerm, shiftEvalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvP
          obtain ⟨va, hva, vb, hvb, hmul⟩ := hvP
          have hxa := hx tv kv isv hlen (lo + (j : ℤ)) (by omega) (by omega)
          have hyb := hy tv kv isv hlen (lo + (j : ℤ)) (by omega) (by omega)
          obtain ⟨aEx, aHw, vHa, haHw, hofAE, hofAH, hALo, hAHi, hAErr⟩ := hxa.1.2.2 va hva
          obtain ⟨aEx2, aHw2, mAj, vHa2, haHw2, hofAE2, hofAH2, hAM, hAMhi, hAMErr⟩ := hxa.2.2.2.2 va hva
          rw [haHw] at haHw2; injection haHw2 with hEqA; subst hEqA
          rw [hofAE] at hofAE2; have := ExtReal.coe_injective (Option.some.inj hofAE2); subst this
          rw [hofAH] at hofAH2; have := ExtReal.coe_injective (Option.some.inj hofAH2); subst this
          obtain ⟨bEx, bHw, vHb, hbHw, hofBE, hofBH, hBLo, hBHi, hBErr⟩ := hyb.1.2.2 vb hvb
          obtain ⟨bEx2, bHw2, mBj, vHb2, hbHw2, hofBE2, hofBH2, hBM, hBMhi, hBMErr⟩ := hyb.2.2.2.2 vb hvb
          rw [hbHw] at hbHw2; injection hbHw2 with hEqB; subst hEqB
          rw [hofBE] at hofBE2; have := ExtReal.coe_injective (Option.some.inj hofBE2); subst this
          rw [hofBH] at hofBH2; have := ExtReal.coe_injective (Option.some.inj hofBH2); subst this
          rw [evalVal_fbin_exact eS' M0 .mul {} rfl .f32 va vb, exactLanes_scalar _ _ rfl,
              elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofBE] at hmul
          simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
          subst hmul
          simp only [FTy.fmt, FP.ofVal, ↓reduceIte, Option.some.injEq] at hofP
          have hrsEq : rs[j]'(by omega) = aEx * bEx := (WithTop.coe_inj.mp (WithBot.coe_inj.mp hofP)).symm
          have haSubHw := hwVal_substBound_eq (M0 := M0) hNoCell hIntEnv hsafeX haHw
          have hbSubHw := hwVal_substBound_eq (M0 := M0) hNoCell hIntEnv hsafeY hbHw
          have haRepHw : (x.replace fun v => if v == .bound k then some (.const (lo + (j : ℤ))) else none).hwVal
              unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 = some vHa := by
            rw [replace_eq_substBound_of_isSubstSafe hsafeX]; exact haSubHw
          have hbRepHw : (y.replace fun v => if v == .bound k then some (.const (lo + (j : ℤ))) else none).hwVal
              unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 = some vHb := by
            rw [replace_eq_substBound_of_isSubstSafe hsafeY]; exact hbSubHw
          exact ⟨aEx, bEx, aHw, bHw, mAj, mBj, vHa, vHb, hrsEq, haRepHw, hofAH, hbRepHw, hofBH,
            hALo, hAHi, hAErr, hAM, hAMhi, hAMErr, hBLo, hBHi, hBErr, hBM, hBMhi, hBMErr⟩
        choose fAEx fBEx fAHw fBHw fMA fMB fVHa fVHb hAll using hPerIdx
        let psEx : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fAEx j.1 j.2, fBEx j.1 j.2)
        let psHw : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fAHw j.1 j.2, fBHw j.1 j.2)
        let ms : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fMA j.1 j.2, fMB j.1 j.2)
        have hExLen : psEx.length = n := by simp [psEx]
        have hHwLen : psHw.length = n := by simp [psHw]
        have hMsLen : ms.length = n := by simp [ms]
        have hSumEq : (psEx.map fun p => p.1 * p.2).sum = rs.sum := by
          congr 1
          apply List.ext_getElem (by simp [psEx, hLenRs])
          intro j hj1 hj2
          simp only [psEx, List.getElem_map, List.getElem_finRange]
          exact (hAll j (by simpa [psEx] using hj1)).1.symm
        obtain ⟨⟨code, hcode, htyEnv⟩, hlenEnv, hfacEnv⟩ := (hruns.2.2.2.2.2.2.1 d hd).2 fmt _ hdp
        have hHwProdsNone : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwProducts
            unspecified envHw M0 = none := by
          simp only [SymTerm.hwProducts, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyDotTyAt d.group d.site d.part) rfl, htyEnv]
          simp only [Option.bind_some]
          rcases hfmtOr with rfl | rfl
          · change some (3 : ℤ) = some code at hcode; injection hcode with hcode; subst hcode; simp
          · change some (4 : ℤ) = some code at hcode; injection hcode with hcode; subst hcode; simp
        have hHwProdsFp8 : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwProductsFp8
            unspecified envHw M0 = some (fmt, psHw) := by
          simp only [SymTerm.hwProductsFp8, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyDotTyAt d.group d.site d.part) rfl, htyEnv]
          simp only [Option.bind_some]
          rw [hagH (.familyDotLenAt d.group d.site d.part) rfl, hlenEnv]
          simp only [List.length_map, List.length_range, Int.toNat_natCast, Option.bind_some]
          set stepM : ℕ → Option (𝕜 × 𝕜) := fun j =>
            (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun vf =>
            (FP.ofVal .fp32 vf).bind fun ef =>
            match ef.toReal? with
            | some x =>
              (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vt =>
              (FP.ofVal .fp32 vt).bind fun et =>
              match et.toReal? with
              | some y => some (x, y)
              | none => none
            | none => none
          have hMapM : (List.range n).mapM stepM = some psHw := by
            have hEachM : ∀ j (hj : j < n), stepM j = some (psHw[j]'(by omega)) := by
              intro j hj
              have hfac := hfacEnv tv kv isv hlen j (by simp [hj])
              simp only [List.getElem_map, List.getElem_range] at hfac
              have hSpec := hAll j hj
              simp only [stepM]
              rw [hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) rfl, hfac.1, hSpec.2.1,
                  hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) rfl, hfac.2, hSpec.2.2.2.1]
              simp [hSpec.2.2.1, hSpec.2.2.2.2.1, psHw]
            have hGen : ∀ (m : ℕ) (hm : m ≤ n), (List.range m).mapM stepM = some (psHw.take m) := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ m ih =>
                intro hm
                have hmLen : m < psHw.length := by rw [hHwLen]; omega
                rw [List.range_succ, List.mapM_append, ih (by omega)]
                simp only [List.mapM_cons, List.mapM_nil, hEachM m (by omega),
                  Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.take_succ_eq_append_getElem hmLen]
            simpa [List.take_of_length_le (by omega : psHw.length ≤ n)] using hGen n le_rfl
          have hFunEq : (fun j =>
              (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false)).bind fun vf =>
              (FP.ofVal .fp32 vf).bind fun ef =>
              match ef.toReal? with
              | some x =>
                (envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true)).bind fun vt =>
                (FP.ofVal .fp32 vt).bind fun et =>
                match et.toReal? with
                | some y => pure (x, y)
                | _ => none
              | _ => none) = stepM := by
            funext j; simp only [stepM]
            cases envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) with
            | none => rfl
            | some vf =>
              simp only [Option.bind_some]
              cases FP.ofVal .fp32 vf with
              | none => rfl
              | some ef =>
                simp only [Option.bind_some]
                cases ef.toReal? with
                | none => rfl
                | some x =>
                  cases envHw (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) with
                  | none => rfl
                  | some vt =>
                    simp only [Option.bind_some]
                    cases FP.ofVal .fp32 vt with
                    | none => rfl
                    | some et =>
                      simp only [Option.bind_some]
                      cases et.toReal? <;> rfl
          rcases hfmtOr with rfl | rfl
          · change some (3 : ℤ) = some code at hcode; injection hcode with hcode; subst hcode
            simp only [↓reduceIte]
            convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FloatFormat.e4m3fn, ps)) = some (FloatFormat.e4m3fn, psHw) by
              rw [hMapM]; rfl) using 2
            exact congrArg (fun f => (List.range n).mapM f) hFunEq
          · change some (4 : ℤ) = some code at hcode; injection hcode with hcode; subst hcode
            simp only [show ((4 : ℤ) = 3) ↔ False by decide, ↓reduceIte]
            convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FloatFormat.e5m2, ps)) = some (FloatFormat.e5m2, psHw) by
              rw [hMapM]; rfl) using 2
            exact congrArg (fun f => (List.range n).mapM f) hFunEq
        refine ⟨psEx, psHw, ms, hExLen, hHwLen, hMsLen, hHwProdsNone, hHwProdsFp8, ?_, fun j hj => ?_⟩
        · rw [hSumEq]; exact hOfSum
        · have hSpec := hAll j hj
          simp only [psEx, psHw, ms, List.getElem_map, List.getElem_finRange]
          exact hSpec.2.2.2.2.2

/-- Rule: `readOf` whose body is a `.reduce .msum` FP8 dot product (`e4m3fn`/`e5m2`) satisfies
`UniformDotDyMagHoldsFp8`. -/
theorem rule_shift_readDot_reduceMsum_dyMag_fp8 {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin envHw0 M0)
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) (hdIdx : d.indices = [])
    {k : Nat} {lo hi : ℤ} {fmt : FloatFormat} {x y : SymTerm}
    {eA eB : DyEst} {mA mB : MagDyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hchk : checkReduceMsumDotFp8 S d k lo hi fmt x y = true)
    (hx : ∀ tv kv : ℤ, ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eA unspecified
        (fun v => if v == .bound k then some (.int j) else envAt envS0 d.depth tv kv v)
        (fun v => if v == .bound k then some (.int j) else envAt envHw0 d.depth tv kv v) M0 .fp32 x ∧
      ShiftMagHolds S.shiftSites mA unspecified
        (fun v => if v == .bound k then some (.int j) else envAt envS0 d.depth tv kv v)
        (fun v => if v == .bound k then some (.int j) else envAt envHw0 d.depth tv kv v) M0 .fp32 x)
    (hy : ∀ tv kv : ℤ, ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eB unspecified
        (fun v => if v == .bound k then some (.int j) else envAt envS0 d.depth tv kv v)
        (fun v => if v == .bound k then some (.int j) else envAt envHw0 d.depth tv kv v) M0 .fp32 y ∧
      ShiftMagHolds S.shiftSites mB unspecified
        (fun v => if v == .bound k then some (.int j) else envAt envS0 d.depth tv kv v)
        (fun v => if v == .bound k then some (.int j) else envAt envHw0 d.depth tv kv v) M0 .fp32 y) :
    UniformDotDyMagHoldsFp8 S.shiftSites fmt (hi - lo).toNat eA eB mA mB unspecified envS envHw M0
      (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  unfold checkReduceMsumDotFp8 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnPos, hloHi⟩, hfmtOr⟩, hloc⟩, hbodyEq⟩, hwx⟩, hwy⟩, hnmX⟩, hnmY⟩, hsafeX⟩, hsafeY⟩ := hchk
  have hbody : d.body = .app3 (.reduce .msum k) (.const lo) (.const hi) (.app2 (.fbin .mul {} .f32) x y) :=
    symTermEq_eq hbodyEq
  have h0x := hx 0 0 lo le_rfl (by omega)
  have h0y := hy 0 0 lo le_rfl (by omega)
  set n := (hi - lo).toNat
  have hdp : dotPairsFp8 d.body = some (fmt, (List.range n).map fun (i : ℕ) =>
      (x.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none,
       y.replace fun v => if v == .bound k then some (.const (lo + (i : ℤ))) else none)) := by
    rw [hbody]
    simp only [dotPairsFp8, guard, Pure.pure, Bind.bind, hwx, hwy, ↓reduceIte,
      Option.bind_some, List.map_cons, List.map_nil, n]
    congr 1; congr 1
    induction (List.range (hi - lo).toNat) with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  refine ⟨hfmtOr, h0x.1.1, h0x.1.2.1, h0y.1.1, h0y.1.2.1,
    h0x.2.1, h0x.2.2.1, h0x.2.2.2.1, h0y.2.1, h0y.2.2.1, h0y.2.2.2.1, fun vD hvD => ?_⟩
  obtain ⟨vt, vk, htE, hkE, hvF⟩ := shiftVal_app2_some rfl hvD
  rw [shiftVal_of_noRounding hsh htNoR htNe] at htE
  rw [shiftVal_of_noRounding hsh hkNoR hkNe] at hkE
  cases vt <;> try (simp [Fn2.evalVal] at hvF)
  cases vk <;> try (simp [Fn2.evalVal] at hvF)
  rename_i tv kv
  simp only [Fn2.evalVal, hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv, hbody] at hvF
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind, Option.bind_some] at hvF
  have hRng : (do let a ← List.range (hi - lo).toNat; pure (a : ℤ)) =
      (List.range n).map (fun a : ℕ => (a : ℤ)) := by
    simp only [Bind.bind, Pure.pure, List.bind_eq_flatMap, List.pure_def, n]
    induction (List.range (hi - lo).toNat) with
    | nil => rfl
    | cons a as ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  rw [hRng, List.map_map] at hvF
  set bodyTerm : SymTerm := .app2 (.fbin .mul {} .f32) (readExpShift S.shiftSites x) (readExpShift S.shiftSites y)
  have hnmMul : readsMath (.app2 (.fbin .mul {} .f32) x y) = false := by
    cases x with
    | app1 f _ => cases f <;> simp [widenedFp8Elem?] at hwx <;> rfl
    | _ => simp [widenedFp8Elem?] at hwx
  have hShiftBody : readExpShift S.shiftSites (.app2 (.fbin .mul {} .f32) x y) = bodyTerm := by
    rw [readExpShift_of_readsMath_false hnmMul rfl]; rfl
  set termVals : List (Option (Val 𝕜)) := (List.range n).map fun (j : ℕ) =>
    shiftEvalVal S.shiftSites unspecified
      (fun v => if v == .bound k then some (.int (lo + (j : ℤ))) else envAt envS0 d.depth tv kv v)
      (fun v => if v == .bound k then some (.int (lo + (j : ℤ))) else envAt envHw0 d.depth tv kv v)
      M0 bodyTerm
  have hMsumE : msumOf (fun a b => Fn2.mmaSum.evalVal (envAt envS0 d.depth tv kv) M0 a b)
      termVals = some vD := by
    simpa [termVals, hShiftBody, Function.comp_def] using hvF
  have hAllFin : ∀ v ∈ termVals, ∀ val, v = some val → ∃ r : 𝕜, FP.ofVal .fp32 val = some (r : ExtReal 𝕜) := by
    intro v hv val hEq
    simp only [termVals, List.mem_map, List.mem_range] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    simp only [bodyTerm, shiftEvalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hEq
    obtain ⟨va, hva, vb, hvb, hmul⟩ := hEq
    have hxi := (hx tv kv (lo + (j : ℤ)) (by omega) (by omega)).1
    have hyi := (hy tv kv (lo + (j : ℤ)) (by omega) (by omega)).1
    obtain ⟨exA, _, _, _, hofA, _⟩ := hxi.2.2 va hva
    obtain ⟨exB, _, _, _, hofB, _⟩ := hyi.2.2 vb hvb
    rw [evalVal_fbin_exact _ M0 .mul {} rfl .f32 va vb, exactLanes_scalar _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofA, elem_of_ofVal (ty := .f32) rfl hofB] at hmul
    simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
    subst hmul; exact ⟨exA * exB, by simp [FP.ofVal, FTy.fmt]⟩
  obtain ⟨rs, hLenRs, hOfSum, hEachRs⟩ := msumOf_fadd_exact hMsumE hAllFin
  rw [List.length_map, List.length_range] at hLenRs
  have hIdxLen0 : ([] : List ℤ).length = d.indices.length := by simp [hdIdx]
  obtain ⟨hNoCell, hIntEnv0⟩ := dotAllowedVars_noCell_int hparams hloc tv kv [] hIdxLen0
  have hIntEnv : ∀ v ∈ dotAllowedVars S d k, v ≠ .bound k → ∀ val,
      envAt envHw0 d.depth tv kv v = some val → ∃ z : ℤ, val = .int z := by
    intro v hv hne val hval
    exact hIntEnv0 v hv hne val (by simpa [envAtIndices, hdIdx] using hval)
  have hPerIdx : ∀ (j : ℕ) (hj : j < n),
      ∃ (aEx bEx aHw bHw mAj mBj : 𝕜) (vHa vHb : Val 𝕜),
        rs[j]'(by omega) = aEx * bEx ∧
        (x.replace fun v => if v == .bound k then some (.const (lo + (j : ℤ))) else none).hwVal
          unspecified (envAt envHw0 d.depth tv kv) M0 = some vHa ∧
        FP.ofVal .fp32 vHa = some (aHw : ExtReal 𝕜) ∧
        (y.replace fun v => if v == .bound k then some (.const (lo + (j : ℤ))) else none).hwVal
          unspecified (envAt envHw0 d.depth tv kv) M0 = some vHb ∧
        FP.ofVal .fp32 vHb = some (bHw : ExtReal 𝕜) ∧
        eA.lo.toField ≤ aEx ∧ aEx ≤ eA.hi.toField ∧ |aHw - aEx| ≤ eA.rel.toField * |aEx| + eA.abs.toField ∧
        |aEx| ≤ mAj ∧ mAj ≤ mA.magHi.toField ∧ |aHw - aEx| ≤ mA.mag.toField * mAj + mA.abs.toField ∧
        eB.lo.toField ≤ bEx ∧ bEx ≤ eB.hi.toField ∧ |bHw - bEx| ≤ eB.rel.toField * |bEx| + eB.abs.toField ∧
        |bEx| ≤ mBj ∧ mBj ≤ mB.magHi.toField ∧ |bHw - bEx| ≤ mB.mag.toField * mBj + mB.abs.toField := by
    intro j hj
    have hStep := hEachRs j (by omega)
    simp only [termVals, List.getElem_map, List.getElem_range] at hStep
    obtain ⟨vp, hvP, hofP⟩ := hStep
    set eS' := fun v => if v == .bound k then some (.int (lo + (j : ℤ))) else envAt envS0 d.depth tv kv v
    simp only [bodyTerm, shiftEvalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvP
    obtain ⟨va, hva, vb, hvb, hmul⟩ := hvP
    have hxa := hx tv kv (lo + (j : ℤ)) (by omega) (by omega)
    have hyb := hy tv kv (lo + (j : ℤ)) (by omega) (by omega)
    obtain ⟨aEx, aHw, vHa, haHw, hofAE, hofAH, hALo, hAHi, hAErr⟩ := hxa.1.2.2 va hva
    obtain ⟨aEx2, aHw2, mAj, vHa2, haHw2, hofAE2, hofAH2, hAM, hAMhi, hAMErr⟩ := hxa.2.2.2.2 va hva
    rw [haHw] at haHw2; injection haHw2 with hEqA; subst hEqA
    rw [hofAE] at hofAE2; have := ExtReal.coe_injective (Option.some.inj hofAE2); subst this
    rw [hofAH] at hofAH2; have := ExtReal.coe_injective (Option.some.inj hofAH2); subst this
    obtain ⟨bEx, bHw, vHb, hbHw, hofBE, hofBH, hBLo, hBHi, hBErr⟩ := hyb.1.2.2 vb hvb
    obtain ⟨bEx2, bHw2, mBj, vHb2, hbHw2, hofBE2, hofBH2, hBM, hBMhi, hBMErr⟩ := hyb.2.2.2.2 vb hvb
    rw [hbHw] at hbHw2; injection hbHw2 with hEqB; subst hEqB
    rw [hofBE] at hofBE2; have := ExtReal.coe_injective (Option.some.inj hofBE2); subst this
    rw [hofBH] at hofBH2; have := ExtReal.coe_injective (Option.some.inj hofBH2); subst this
    rw [evalVal_fbin_exact eS' M0 .mul {} rfl .f32 va vb, exactLanes_scalar _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofAE, elem_of_ofVal (ty := .f32) rfl hofBE] at hmul
    simp only [Option.bind_some, FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hmul
    subst hmul
    simp only [FTy.fmt, FP.ofVal, ↓reduceIte, Option.some.injEq] at hofP
    have hrsEq : rs[j]'(by omega) = aEx * bEx := (WithTop.coe_inj.mp (WithBot.coe_inj.mp hofP)).symm
    have haSubHw := hwVal_substBound_eq (M0 := M0) hNoCell hIntEnv hsafeX haHw
    have hbSubHw := hwVal_substBound_eq (M0 := M0) hNoCell hIntEnv hsafeY hbHw
    have haRepHw : (x.replace fun v => if v == .bound k then some (.const (lo + (j : ℤ))) else none).hwVal
        unspecified (envAt envHw0 d.depth tv kv) M0 = some vHa := by
      rw [replace_eq_substBound_of_isSubstSafe hsafeX]; exact haSubHw
    have hbRepHw : (y.replace fun v => if v == .bound k then some (.const (lo + (j : ℤ))) else none).hwVal
        unspecified (envAt envHw0 d.depth tv kv) M0 = some vHb := by
      rw [replace_eq_substBound_of_isSubstSafe hsafeY]; exact hbSubHw
    exact ⟨aEx, bEx, aHw, bHw, mAj, mBj, vHa, vHb, hrsEq, haRepHw, hofAH, hbRepHw, hofBH,
      hALo, hAHi, hAErr, hAM, hAMhi, hAMErr, hBLo, hBHi, hBErr, hBM, hBMhi, hBMErr⟩
  choose fAEx fBEx fAHw fBHw fMA fMB fVHa fVHb hAll using hPerIdx
  let psEx : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fAEx j.1 j.2, fBEx j.1 j.2)
  let psHw : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fAHw j.1 j.2, fBHw j.1 j.2)
  let ms : List (𝕜 × 𝕜) := (List.finRange n).map fun j => (fMA j.1 j.2, fMB j.1 j.2)
  have hExLen : psEx.length = n := by simp [psEx]
  have hHwLen : psHw.length = n := by simp [psHw]
  have hMsLen : ms.length = n := by simp [ms]
  have hSumEq : (psEx.map fun p => p.1 * p.2).sum = rs.sum := by
    congr 1
    apply List.ext_getElem (by simp [psEx, hLenRs])
    intro j hj1 hj2
    simp only [psEx, List.getElem_map, List.getElem_finRange]
    exact (hAll j (by simpa [psEx] using hj1)).1.symm
  obtain ⟨⟨code, hcode, htyEnv⟩, hlenEnv, hfacEnv⟩ := (hruns.2.2.2.2.2.1 d hd).2 fmt _ hdp
  have hHwProdsNone : (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwProducts
      unspecified envHw M0 = none := by
    simp only [SymTerm.hwProducts, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
      hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, Option.bind_eq_bind, Option.bind_some]
    rw [hagH (.dotTyAt d.group d.site d.part) rfl, htyEnv]
    simp only [Option.bind_some]
    rcases hfmtOr with rfl | rfl
    · change some (3 : ℤ) = some code at hcode; injection hcode with hcode; subst hcode; simp
    · change some (4 : ℤ) = some code at hcode; injection hcode with hcode; subst hcode; simp
  have hHwProdsFp8 : (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwProductsFp8
      unspecified envHw M0 = some (fmt, psHw) := by
    simp only [SymTerm.hwProductsFp8, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
      hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, Option.bind_eq_bind, Option.bind_some]
    rw [hagH (.dotTyAt d.group d.site d.part) rfl, htyEnv]
    simp only [Option.bind_some]
    rw [hagH (.dotLenAt d.group d.site d.part) rfl, hlenEnv]
    simp only [List.length_map, List.length_range, Int.toNat_natCast, Option.bind_some]
    set stepM : ℕ → Option (𝕜 × 𝕜) := fun j =>
      (envHw (.dotFactorHwAt d.group d.site d.part tv kv j false)).bind fun vf =>
      (FP.ofVal .fp32 vf).bind fun ef =>
      match ef.toReal? with
      | some x =>
        (envHw (.dotFactorHwAt d.group d.site d.part tv kv j true)).bind fun vt =>
        (FP.ofVal .fp32 vt).bind fun et =>
        match et.toReal? with
        | some y => pure (x, y)
        | none => none
      | none => none
    have hMapM : (List.range n).mapM stepM = some psHw := by
      have hStep : ∀ j (hj : j < n), stepM j = some (fAHw j hj, fBHw j hj) := by
        intro j hj
        have hspec := hAll j hj
        have hf := hfacEnv tv kv j (by simp [hj])
        simp only [List.getElem_map, List.getElem_range] at hf
        simp only [stepM, hagH (.dotFactorHwAt d.group d.site d.part tv kv j false) rfl,
          hagH (.dotFactorHwAt d.group d.site d.part tv kv j true) rfl,
          hf.1, hf.2, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1,
          Option.bind_some, ExtReal.toReal?_coe, Pure.pure]
      have hGo : ∀ (m : ℕ) (hm : m ≤ n),
          (List.range m).mapM stepM = some ((List.finRange m).map fun j => (fAHw j.1 (by omega), fBHw j.1 (by omega))) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [List.range_succ, List.mapM_append, ih (by omega), List.mapM_cons, List.mapM_nil,
            hStep m (by omega)]
          simp [List.finRange_succ_last]
      exact hGo n le_rfl
    have hFunEq : (fun j : ℕ =>
        (envHw (.dotFactorHwAt d.group d.site d.part tv kv j false)).bind fun vf =>
        (FP.ofVal .fp32 vf).bind fun ef =>
        match ef.toReal? with
        | some x =>
          (envHw (.dotFactorHwAt d.group d.site d.part tv kv j true)).bind fun vt =>
          (FP.ofVal .fp32 vt).bind fun et =>
          match et.toReal? with
          | some y => pure (x, y)
          | _ => none
        | _ => none) = stepM := by
      funext j; simp only [stepM]
      cases envHw (.dotFactorHwAt d.group d.site d.part tv kv j false) with
      | none => rfl
      | some vf =>
        simp only [Option.bind_some]
        cases FP.ofVal .fp32 vf with
        | none => rfl
        | some ef =>
          simp only [Option.bind_some]
          cases ef.toReal? with
          | none => rfl
          | some x =>
            cases envHw (.dotFactorHwAt d.group d.site d.part tv kv j true) with
            | none => rfl
            | some vt =>
              simp only [Option.bind_some]
              cases FP.ofVal .fp32 vt with
              | none => rfl
              | some et =>
                simp only [Option.bind_some]
                cases et.toReal? <;> rfl
    rcases hfmtOr with rfl | rfl
    · change some (3 : ℤ) = some code at hcode; injection hcode with hcode; subst hcode
      simp only [↓reduceIte]
      convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FloatFormat.e4m3fn, ps)) = some (FloatFormat.e4m3fn, psHw) by
        rw [hMapM]; rfl) using 2
      exact congrArg (fun f => (List.range n).mapM f) hFunEq
    · change some (4 : ℤ) = some code at hcode; injection hcode with hcode; subst hcode
      simp only [show ((4 : ℤ) = 3) ↔ False by decide, ↓reduceIte]
      convert (show ((List.range n).mapM stepM).bind (fun ps => pure (FloatFormat.e5m2, ps)) = some (FloatFormat.e5m2, psHw) by
        rw [hMapM]; rfl) using 2
      exact congrArg (fun f => (List.range n).mapM f) hFunEq
  refine ⟨psEx, psHw, ms, hExLen, hHwLen, hMsLen, hHwProdsNone, hHwProdsFp8, ?_, fun j hj => ?_⟩
  · rw [hSumEq]; exact hOfSum
  · have hSpec := hAll j hj
    simp only [psEx, psHw, ms, List.getElem_map, List.getElem_finRange]
    exact hSpec.2.2.2.2.2

/-- Relative error per Hopper FP8 `QGMMA` (`FDA(13)` + `RZ-E8M13`, `p_out = 14`) step with `n` products. -/
def mmaStepRelDyFp8 (n : Nat) : Dy :=
  let r13 := Dy.pow2 (-13)
  (((Dy.ofInt (n + 1)).mul r13).mul (Dy.one.add r13)).add r13

/-- Absolute error per Hopper FP8 `QGMMA` (`FDA(13)` + `RZ-E8M13`, `p_out = 14`, plus `FP.fit .f32 {}`) step. -/
def mmaStepAbsDyFp8 (fmt : FloatFormat) (n : Nat) (eA eB : DyEst) : Dy :=
  let r13 := Dy.pow2 (-13)
  let hwSzA := eA.size.add ((eA.rel.mul eA.size).add eA.abs)
  let hwSzB := eB.size.add ((eB.rel.mul eB.size).add eB.abs)
  let eminF := Dy.pow2 fmt.emin
  let pad := (Dy.pow2 FloatFormat.fp32.emin).max ((eminF.mul (hwSzA.add hwSzB)).add (eminF.mul eminF))
  ((((Dy.ofInt (n + 1)).mul r13).mul (Dy.one.add r13)).mul pad).add ((Dy.pow2 (-139)).add (Dy.pow2 (-149)))

/-- Single-step Hopper FP8 `QGMMA` (`FDA(13)` + `RZ-E8M13`) magnitude-error theorem. -/
theorem mmaAcc_mag_step_fp8 {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {fmt : FloatFormat} {n : Nat} {c d : SymTerm}
    {eA eB : DyEst} {mA mB : MagDyEst}
    (hd : UniformDotDyMagHoldsFp8 sites fmt n eA eB mA mB unspecified envS envHw M0 d)
    {cMag cAbs cHi : 𝕜} (hcMag0 : 0 ≤ cMag) (hcAbs0 : 0 ≤ cAbs)
    (hMax : cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) +
      ((1 + (mmaStepRelDyFp8 n).toField) * max cMag (mmaProdMagDy mA mB).toField + (mmaStepRelDyFp8 n).toField) *
        (cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
      ((1 + (mmaStepRelDyFp8 n).toField) * (cAbs + (n : 𝕜) * (mmaProdAbsDy mA mB).toField) +
        (mmaStepAbsDyFp8 fmt n eA eB).toField) ≤ FloatFormat.fp32.maxFinite)
    (hc : ∀ vc : Val 𝕜, shiftVal sites unspecified envS envHw M0 c = some vc →
      ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), c.hwVal unspecified envHw M0 = some vcHw ∧
        FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
        |cEx| ≤ Mc ∧ Mc ≤ cHi ∧ |cHw - cEx| ≤ cMag * Mc + cAbs) :
    ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 (.app2 .mmaAcc c d) = some vE →
      ∃ (exSum rHw Mnext : 𝕜) (vH : Val 𝕜), (SymTerm.app2 .mmaAcc c d).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (exSum : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vH = some (rHw : ExtReal 𝕜) ∧
        |exSum| ≤ Mnext ∧
        Mnext ≤ cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
        |rHw - exSum| ≤
          ((1 + (mmaStepRelDyFp8 n).toField) * max cMag (mmaProdMagDy mA mB).toField + (mmaStepRelDyFp8 n).toField) * Mnext +
          ((1 + (mmaStepRelDyFp8 n).toField) * (cAbs + (n : 𝕜) * (mmaProdAbsDy mA mB).toField) +
            (mmaStepAbsDyFp8 fmt n eA eB).toField) := by
  intro vE hvE
  obtain ⟨vc, vd, hvc, hvd, hf⟩ := shiftVal_app2_some rfl hvE
  obtain ⟨cEx, cHw, Mc, vcHw, hcHw, hcOfE, hcOfH, hcM, hcMhi, hcErr⟩ := hc vc hvc
  obtain ⟨psEx, psHw, ms, hLE, hLH, hLM, hdNone, hdHw, hdOfE, hItem⟩ := hd.2.2.2.2.2.2.2.2.2.2.2 vd hvd
  rw [evalVal_mmaAcc_eq_fadd, evalVal_fbin_exact envS M0 .add {} rfl .f32 vc vd,
    exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hcOfE, elem_of_ofVal (ty := .f32) rfl hdOfE,
    Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  have hmAM0 := hd.2.2.2.2.2.1; have hmAA0 := hd.2.2.2.2.2.2.1; have hmAH0 := hd.2.2.2.2.2.2.2.1
  have hmBM0 := hd.2.2.2.2.2.2.2.2.1; have hmBA0 := hd.2.2.2.2.2.2.2.2.2.1; have hmBH0 := hd.2.2.2.2.2.2.2.2.2.2.1
  have heAR0 := hd.2.1; have heAA0 := hd.2.2.1; have heBR0 := hd.2.2.2.1; have heBA0 := hd.2.2.2.2.1
  set mProd : 𝕜 := (mmaProdMagDy mA mB).toField
  set aProd : 𝕜 := (mmaProdAbsDy mA mB).toField
  set hwSzA : 𝕜 := eA.size.toField + (eA.rel.toField * eA.size.toField + eA.abs.toField)
  set hwSzB : 𝕜 := eB.size.toField + (eB.rel.toField * eB.size.toField + eB.abs.toField)
  have hPerSum :
      (∀ p ∈ psHw, |p.1| ≤ hwSzA ∧ |p.2| ≤ hwSzB) ∧
      |(psEx.map fun p => p.1 * p.2).sum| ≤ (ms.map fun p => p.1 * p.2).sum ∧
      (ms.map fun p => p.1 * p.2).sum ≤ (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
      0 ≤ (ms.map fun p => p.1 * p.2).sum ∧
      |(psHw.map fun p => p.1 * p.2).sum - (psEx.map fun p => p.1 * p.2).sum| ≤
        mProd * (ms.map fun p => p.1 * p.2).sum + (n : 𝕜) * aProd ∧
      (psHw.map fun p => |p.1 * p.2|).sum ≤
        (1 + mProd) * (ms.map fun p => p.1 * p.2).sum + (n : 𝕜) * aProd := by
    have hEach : ∀ j (hj : j < n),
        |(psHw[j]'(by omega)).1| ≤ hwSzA ∧ |(psHw[j]'(by omega)).2| ≤ hwSzB ∧
        |(psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2| ≤ (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ∧
        (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ≤ mA.magHi.toField * mB.magHi.toField ∧
        0 ≤ (ms[j]'(by omega)).1 * (ms[j]'(by omega)).2 ∧
        |(psHw[j]'(by omega)).1 * (psHw[j]'(by omega)).2 - (psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2| ≤
          mProd * ((ms[j]'(by omega)).1 * (ms[j]'(by omega)).2) + aProd := by
      intro j hj
      obtain ⟨hALo, hAHi, hAE, hAM, hAMhi, hAME, hBLo, hBHi, hBE, hBM, hBMhi, hBME⟩ := hItem j hj
      set ax := (psEx[j]'(by omega)).1; set bx := (psEx[j]'(by omega)).2
      set ah := (psHw[j]'(by omega)).1; set bh := (psHw[j]'(by omega)).2
      set ma := (ms[j]'(by omega)).1; set mb := (ms[j]'(by omega)).2
      have hma0 : 0 ≤ ma := le_trans (abs_nonneg ax) hAM
      have hmb0 : 0 ≤ mb := le_trans (abs_nonneg bx) hBM
      have haxSz : |ax| ≤ eA.size.toField := by
        simp only [DyEst.size, Dy.toField_max, Dy.toField_abs]
        exact abs_le.mpr ⟨by linarith [neg_le_abs (eA.lo.toField : 𝕜), le_max_left |(eA.lo.toField : 𝕜)| |(eA.hi.toField : 𝕜)|],
                          by linarith [le_abs_self (eA.hi.toField : 𝕜), le_max_right |(eA.lo.toField : 𝕜)| |(eA.hi.toField : 𝕜)|]⟩
      have hbxSz : |bx| ≤ eB.size.toField := by
        simp only [DyEst.size, Dy.toField_max, Dy.toField_abs]
        exact abs_le.mpr ⟨by linarith [neg_le_abs (eB.lo.toField : 𝕜), le_max_left |(eB.lo.toField : 𝕜)| |(eB.hi.toField : 𝕜)|],
                          by linarith [le_abs_self (eB.hi.toField : 𝕜), le_max_right |(eB.lo.toField : 𝕜)| |(eB.hi.toField : 𝕜)|]⟩
      have hahSz : |ah| ≤ hwSzA := by
        have htri := abs_sub_abs_le_abs_sub ah ax
        have hmul := mul_le_mul_of_nonneg_left haxSz heAR0
        linarith
      have hbhSz : |bh| ≤ hwSzB := by
        have htri := abs_sub_abs_le_abs_sub bh bx
        have hmul := mul_le_mul_of_nonneg_left hbxSz heBR0
        linarith
      have hProdM : |ax * bx| ≤ ma * mb := by rw [abs_mul]; exact mul_le_mul hAM hBM (abs_nonneg bx) hma0
      have hProdHi : ma * mb ≤ mA.magHi.toField * mB.magHi.toField := mul_le_mul hAMhi hBMhi hmb0 hmAH0
      have hMulErr : |ah * bh - ax * bx| ≤ mProd * (ma * mb) + aProd := by
        simp only [mProd, aProd, mmaProdMagDy, mmaProdAbsDy, Dy.toField_add, Dy.toField_mul]
        have hbase := abs_mul_sub_mul_le ax bx ah bh
        have h1 : |bx| * |ah - ax| ≤ mb * (mA.mag.toField * ma + mA.abs.toField) := mul_le_mul hBM hAME (abs_nonneg _) hmb0
        have h2 : |ax| * |bh - bx| ≤ ma * (mB.mag.toField * mb + mB.abs.toField) := mul_le_mul hAM hBME (abs_nonneg _) hma0
        have h3 : |ah - ax| * |bh - bx| ≤ (mA.mag.toField * ma + mA.abs.toField) * (mB.mag.toField * mb + mB.abs.toField) :=
          mul_le_mul hAME hBME (abs_nonneg _) (by positivity)
        have h4 : mA.abs.toField * mb ≤ mA.abs.toField * mB.magHi.toField := mul_le_mul_of_nonneg_left hBMhi hmAA0
        have h5 : mB.abs.toField * ma ≤ mB.abs.toField * mA.magHi.toField := mul_le_mul_of_nonneg_left hAMhi hmBA0
        have h6 : mA.mag.toField * mB.abs.toField * ma ≤ mA.mag.toField * mB.abs.toField * mA.magHi.toField :=
          mul_le_mul_of_nonneg_left hAMhi (mul_nonneg hmAM0 hmBA0)
        have h7 : mB.mag.toField * mA.abs.toField * mb ≤ mB.mag.toField * mA.abs.toField * mB.magHi.toField :=
          mul_le_mul_of_nonneg_left hBMhi (mul_nonneg hmBM0 hmAA0)
        have hexp :
            mb * (mA.mag.toField * ma + mA.abs.toField) +
            ma * (mB.mag.toField * mb + mB.abs.toField) +
            (mA.mag.toField * ma + mA.abs.toField) * (mB.mag.toField * mb + mB.abs.toField) =
            (mA.mag.toField + (mB.mag.toField + mA.mag.toField * mB.mag.toField)) * (ma * mb) +
            mA.abs.toField * mb + mB.abs.toField * ma +
            mA.mag.toField * mB.abs.toField * ma + mB.mag.toField * mA.abs.toField * mb +
            mA.abs.toField * mB.abs.toField := by ring
        linarith only [hbase, h1, h2, h3, h4, h5, h6, h7, hexp]
      exact ⟨hahSz, hbhSz, hProdM, hProdHi, mul_nonneg hma0 hmb0, hMulErr⟩
    have hInd : ∀ (k : Nat) (hk : k ≤ n),
        |((psEx.take k).map fun p => p.1 * p.2).sum| ≤ ((ms.take k).map fun p => p.1 * p.2).sum ∧
        ((ms.take k).map fun p => p.1 * p.2).sum ≤ (k : 𝕜) * (mA.magHi.toField * mB.magHi.toField) ∧
        0 ≤ ((ms.take k).map fun p => p.1 * p.2).sum ∧
        |((psHw.take k).map fun p => p.1 * p.2).sum - ((psEx.take k).map fun p => p.1 * p.2).sum| ≤
          mProd * ((ms.take k).map fun p => p.1 * p.2).sum + (k : 𝕜) * aProd ∧
        ((psHw.take k).map fun p => |p.1 * p.2|).sum ≤
          (1 + mProd) * ((ms.take k).map fun p => p.1 * p.2).sum + (k : 𝕜) * aProd := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih (by omega)
        obtain ⟨_, _, e3, e4, e5, e6⟩ := hEach k (by omega)
        rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
            List.take_succ_eq_append_getElem (by omega)]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
          add_zero, Nat.cast_add, Nat.cast_one]
        have hHwAbsK : |(psHw[k]'(by omega)).1 * (psHw[k]'(by omega)).2| ≤
            (1 + mProd) * ((ms[k]'(by omega)).1 * (ms[k]'(by omega)).2) + aProd := by
          have := abs_sub_abs_le_abs_sub ((psHw[k]'(by omega)).1 * (psHw[k]'(by omega)).2)
            ((psEx[k]'(by omega)).1 * (psEx[k]'(by omega)).2)
          linarith
        refine ⟨(abs_add_le _ _).trans (by linarith), by linarith, by linarith, ?_, by linarith⟩
        have htri := abs_add_sub_add_le ((psEx.take k).map fun p => p.1 * p.2).sum
          ((psEx[k]'(by omega)).1 * (psEx[k]'(by omega)).2)
          ((psHw.take k).map fun p => p.1 * p.2).sum
          ((psHw[k]'(by omega)).1 * (psHw[k]'(by omega)).2)
        linarith
    have hFull := hInd n le_rfl
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hFull
    refine ⟨fun p hp => ?_, hFull⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨(hEach j (by omega)).1, (hEach j (by omega)).2.1⟩
  obtain ⟨hHwAB, hExSumM, hMsHi, hMs0, hOpDiff, hHwAbsSum⟩ := hPerSum
  set Ms : 𝕜 := (ms.map fun p => p.1 * p.2).sum
  set Mnext : 𝕜 := Mc + Ms
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg cEx) hcM
  have hMnext0 : 0 ≤ Mnext := add_nonneg hMc0 hMs0
  set pad : 𝕜 := max ((2 : 𝕜) ^ FloatFormat.fp32.emin)
    ((2 : 𝕜) ^ fmt.emin * (hwSzA + hwSzB) + (2 : 𝕜) ^ fmt.emin * (2 : 𝕜) ^ fmt.emin)
  have hFda := abs_fusedDotAddWith_sub_le 13 14 fmt cHw psHw hwSzA hwSzB pad
    (fun p hp => (hHwAB p hp).1) (fun p hp => (hHwAB p hp).2) (le_max_left _ _) (le_max_right _ _)
  rw [hLH] at hFda
  have hFp32Emin : FloatFormat.fp32.emin = -126 := by decide
  rw [hFp32Emin] at hFda
  set sRel : 𝕜 := (mmaStepRelDyFp8 n).toField
  set sAbs : 𝕜 := (mmaStepAbsDyFp8 fmt n eA eB).toField
  have hsRelEq : sRel = ((n : 𝕜) + 1) * (2 : 𝕜) ^ (-13 : ℤ) * (1 + (2 : 𝕜) ^ (-13 : ℤ)) + (2 : 𝕜) ^ (-13 : ℤ) := by
    simp only [sRel, mmaStepRelDyFp8, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsAbsEq : sAbs = ((n : 𝕜) + 1) * (2 : 𝕜) ^ (-13 : ℤ) * (1 + (2 : 𝕜) ^ (-13 : ℤ)) * pad +
      ((2 : 𝕜) ^ (-139 : ℤ) + (2 : 𝕜) ^ (-149 : ℤ)) := by
    simp only [sAbs, mmaStepAbsDyFp8, pad, hwSzA, hwSzB, Dy.toField_add, Dy.toField_mul, Dy.toField_one,
      Dy.toField_pow2, Dy.toField_ofInt, Dy.toField_max, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hsRel0 : 0 ≤ sRel := by rw [hsRelEq]; positivity
  set fdaVal : 𝕜 := fusedDotAddWith 13 14 fmt cHw psHw
  set exSum : 𝕜 := cEx + (psEx.map fun p => p.1 * p.2).sum
  set hwSum : 𝕜 := cHw + (psHw.map fun p => p.1 * p.2).sum
  have hcHwAbs : |cHw| ≤ (1 + cMag) * Mc + cAbs := by
    have := abs_sub_abs_le_abs_sub cHw cEx; linarith
  have hFdaDiff : |fdaVal - exSum| + (2 : 𝕜) ^ (-149 : ℤ) ≤
      ((1 + sRel) * max cMag mProd + sRel) * Mnext +
      ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by
    have hTri1 : |fdaVal - exSum| ≤ |fdaVal - hwSum| + |hwSum - exSum| := by
      have := abs_add_le (fdaVal - hwSum) (hwSum - exSum); rwa [sub_add_sub_cancel] at this
    have hOp : |hwSum - exSum| ≤ cMag * Mc + mProd * Ms + (cAbs + (n : 𝕜) * aProd) := by
      have heq : hwSum - exSum = (cHw - cEx) + ((psHw.map fun p => p.1 * p.2).sum - (psEx.map fun p => p.1 * p.2).sum) := by
        simp [hwSum, exSum]; ring
      rw [heq]; exact (abs_add_le _ _).trans (by linarith)
    have hSizeLe : |cHw| + (psHw.map fun p => |p.1 * p.2|).sum ≤
        (1 + cMag) * Mc + (1 + mProd) * Ms + (cAbs + (n : 𝕜) * aProd) := by linarith
    have hMul := mul_le_mul_of_nonneg_left hSizeLe hsRel0
    have h1 : cMag * Mc ≤ max cMag mProd * Mc := mul_le_mul_of_nonneg_right (le_max_left _ _) hMc0
    have h2 : mProd * Ms ≤ max cMag mProd * Ms := mul_le_mul_of_nonneg_right (le_max_right _ _) hMs0
    have hFda' : |fdaVal - hwSum| + (2 : 𝕜) ^ (-149 : ℤ) ≤
        sRel * (|cHw| + (psHw.map fun p => |p.1 * p.2|).sum) + sAbs := by
      rw [hsRelEq, hsAbsEq]; norm_num at hFda ⊢; linarith [hFda]
    have hExp : (1 + sRel) * (cMag * Mc + mProd * Ms) ≤ (1 + sRel) * (max cMag mProd * Mnext) := by
      have : cMag * Mc + mProd * Ms ≤ max cMag mProd * Mnext := by simp only [Mnext]; linarith only [h1, h2]
      exact mul_le_mul_of_nonneg_left this (by linarith only [hsRel0])
    have hAlg :
        sRel * ((1 + cMag) * Mc + (1 + mProd) * Ms + (cAbs + (n : 𝕜) * aProd)) + sAbs +
        (cMag * Mc + mProd * Ms + (cAbs + (n : 𝕜) * aProd)) =
        (1 + sRel) * (cMag * Mc + mProd * Ms) + sRel * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by simp only [Mnext]; ring
    have hAlg2 :
        (1 + sRel) * (max cMag mProd * Mnext) + sRel * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) =
        ((1 + sRel) * max cMag mProd + sRel) * Mnext +
        ((1 + sRel) * (cAbs + (n : 𝕜) * aProd) + sAbs) := by ring
    linarith only [hTri1, hOp, hFda', hMul, hExp, hAlg, hAlg2]
  have hExM : |exSum| ≤ Mnext := (abs_add_le _ _).trans (by linarith)
  have hMnextHi : Mnext ≤ cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) := by linarith
  have hFdaMax : |fdaVal| ≤ FloatFormat.fp32.maxFinite := by
    have htri := abs_sub_abs_le_abs_sub fdaVal exSum
    have hCoef0 : 0 ≤ (1 + sRel) * max cMag mProd + sRel := by
      have : 0 ≤ max cMag mProd := le_max_of_le_left hcMag0
      positivity
    have hMulHi := mul_le_mul_of_nonneg_left hMnextHi hCoef0
    have h2pos : (0 : 𝕜) ≤ (2 : 𝕜) ^ (-149 : ℤ) := by positivity
    linarith
  obtain ⟨rHw, hrHw⟩ := fit_some_of_abs_le .f32 false hFdaMax
  have hFitErr := fit_exact_le .f32 false hFdaMax hrHw
  have hSubEq : ((Dy.flushEta .fp32 false).toField : 𝕜) = (2 : 𝕜) ^ (-149 : ℤ) := by
    rw [Dy.flushEta_toField]; simp [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hSubEq] at hFitErr
  have hHwAcc : (SymTerm.app2 .mmaAcc c d).hwVal unspecified envHw M0 = some (.num .fp32 rHw) := by
    have hrHw' : FP.fit .f32 {} ((fusedDotAddWith 13 14 fmt cHw psHw : 𝕜) : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) := by
      simpa [fdaVal, show ({ ftz := false } : FMods) = {} from rfl] using hrHw
    simp only [SymTerm.hwVal, hcHw, hcOfH, ExtReal.toReal?_coe, hdNone, hdHw, htc.2 fmt cHw psHw hd.1,
      Option.bind_eq_bind, Option.bind_some, hrHw', Option.map_some]
  refine ⟨exSum, rHw, Mnext, .num .fp32 rHw, hHwAcc, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
    hExM, hMnextHi, ?_⟩
  have htri := abs_sub_le rHw fdaVal exSum
  linarith

/-- Decidable check for single-step `rule_shift_mmaAcc_dyMag_fp8`. -/
def checkMmaAccDyMagFp8 (fmt : FloatFormat) (n : Nat) (eA eB : DyEst) (mc mA mB outMag : MagDyEst) (outDy : DyEst) : Bool :=
  let sRel := mmaStepRelDyFp8 n
  let sAbs := mmaStepAbsDyFp8 fmt n eA eB
  let g := Dy.one.add sRel
  let mProd := mmaProdMagDy mA mB
  let aProd := mmaProdAbsDy mA mB
  let nextMag := (g.mul (mc.mag.max mProd)).add sRel
  let nextAbs := (g.mul (mc.abs.add ((Dy.ofInt n).mul aProd))).add sAbs
  let nextHi := mc.magHi.add ((Dy.ofInt n).mul (mA.magHi.mul mB.magHi))
  let nextEst : MagDyEst := ⟨nextMag, nextAbs, nextHi⟩
  (fmt == .e4m3fn || fmt == .e5m2) && eA.valid && eB.valid && mc.valid && mA.valid && mB.valid &&
  (nextHi.add ((nextMag.mul nextHi).add nextAbs)).le (Dy.maxFinite .fp32) &&
  nextEst.leWeaken outMag &&
  checkDyOfMag outMag outDy

/-- Rule: single-step FP8 `mma.acc c d` yields `(ShiftDyHolds outDy, ShiftMagHolds outMag)`. -/
theorem rule_shift_mmaAcc_dyMag_fp8 {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {fmt : FloatFormat} {n : Nat} {c d : SymTerm}
    {eA eB : DyEst} {mc mA mB outMag : MagDyEst} {outDy : DyEst}
    (hchk : checkMmaAccDyMagFp8 fmt n eA eB mc mA mB outMag outDy = true)
    (hc : ShiftMagHolds sites mc unspecified envS envHw M0 .fp32 c)
    (hd : UniformDotDyMagHoldsFp8 sites fmt n eA eB mA mB unspecified envS envHw M0 d) :
    ShiftDyHolds sites outDy unspecified envS envHw M0 .fp32 (.app2 .mmaAcc c d) ∧
    ShiftMagHolds sites outMag unspecified envS envHw M0 .fp32 (.app2 .mmaAcc c d) := by
  unfold checkMmaAccDyMagFp8 at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hMaxB⟩, hWeak⟩, hDyChk⟩ := hchk
  have hMaxF : mc.magHi.toField + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField) +
      ((1 + (mmaStepRelDyFp8 n).toField) * max mc.mag.toField (mmaProdMagDy mA mB).toField + (mmaStepRelDyFp8 n).toField) *
        (mc.magHi.toField + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
      ((1 + (mmaStepRelDyFp8 n).toField) * (mc.abs.toField + (n : 𝕜) * (mmaProdAbsDy mA mB).toField) +
        (mmaStepAbsDyFp8 fmt n eA eB).toField) ≤ FloatFormat.fp32.maxFinite := by
    have hLe := Dy.le_sound (𝕜 := 𝕜) hMaxB
    rw [Dy.maxFinite_toField] at hLe
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_max, Dy.toField_ofInt,
      Int.cast_natCast] at hLe
    linarith
  have hStep := mmaAcc_mag_step_fp8 htc hd hc.1 hc.2.1 hMaxF hc.2.2.2
  have hNextValid :
      (0 : 𝕜) ≤ (((Dy.one.add (mmaStepRelDyFp8 n)).mul (mc.mag.max (mmaProdMagDy mA mB))).add (mmaStepRelDyFp8 n)).toField ∧
      (0 : 𝕜) ≤ (((Dy.one.add (mmaStepRelDyFp8 n)).mul (mc.abs.add ((Dy.ofInt n).mul (mmaProdAbsDy mA mB)))).add (mmaStepAbsDyFp8 fmt n eA eB)).toField ∧
      (0 : 𝕜) ≤ (mc.magHi.add ((Dy.ofInt n).mul (mA.magHi.mul mB.magHi))).toField := by
    have hsR : (0 : 𝕜) ≤ (mmaStepRelDyFp8 n).toField := by
      simp only [mmaStepRelDyFp8, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
        Dy.toField_ofInt, Int.cast_add, Int.cast_natCast, Int.cast_one]; positivity
    have hsA : (0 : 𝕜) ≤ (mmaStepAbsDyFp8 fmt n eA eB).toField := by
      simp only [mmaStepAbsDyFp8, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
        Dy.toField_ofInt, Dy.toField_max, Int.cast_add, Int.cast_natCast, Int.cast_one]
      have hpad0 : (0 : 𝕜) ≤ max ((2 : 𝕜) ^ FloatFormat.fp32.emin)
          ((2 : 𝕜) ^ fmt.emin *
            (eA.size.toField + (eA.rel.toField * eA.size.toField + eA.abs.toField) +
             (eB.size.toField + (eB.rel.toField * eB.size.toField + eB.abs.toField))) +
           (2 : 𝕜) ^ fmt.emin * (2 : 𝕜) ^ fmt.emin) := le_max_of_le_left (by positivity)
      positivity
    have hmP : (0 : 𝕜) ≤ (mmaProdMagDy mA mB).toField := by
      simp only [mmaProdMagDy, Dy.toField_add, Dy.toField_mul]
      have := hd.2.2.2.2.2.1; have := hd.2.2.2.2.2.2.2.2.1; positivity
    have haP : (0 : 𝕜) ≤ (mmaProdAbsDy mA mB).toField := by
      simp only [mmaProdAbsDy, Dy.toField_add, Dy.toField_mul]
      have := hd.2.2.2.2.2.1; have := hd.2.2.2.2.2.2.1; have := hd.2.2.2.2.2.2.2.1
      have := hd.2.2.2.2.2.2.2.2.1; have := hd.2.2.2.2.2.2.2.2.2.1; have := hd.2.2.2.2.2.2.2.2.2.2.1; positivity
    have hmax0 : (0 : 𝕜) ≤ max mc.mag.toField (mmaProdMagDy mA mB).toField := le_max_of_le_left hc.1
    refine ⟨?_, ?_, ?_⟩
    · simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_max]; positivity
    · simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
      have := hc.2.1; positivity
    · simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]
      have := hc.2.2.1; have := hd.2.2.2.2.2.2.2.1; have := hd.2.2.2.2.2.2.2.2.2.2.1; positivity
  have hRawMag : ShiftMagHolds sites
      ⟨((Dy.one.add (mmaStepRelDyFp8 n)).mul (mc.mag.max (mmaProdMagDy mA mB))).add (mmaStepRelDyFp8 n),
       ((Dy.one.add (mmaStepRelDyFp8 n)).mul (mc.abs.add ((Dy.ofInt n).mul (mmaProdAbsDy mA mB)))).add (mmaStepAbsDyFp8 fmt n eA eB),
       mc.magHi.add ((Dy.ofInt n).mul (mA.magHi.mul mB.magHi))⟩
      unspecified envS envHw M0 .fp32 (.app2 .mmaAcc c d) := by
    refine ⟨hNextValid.1, hNextValid.2.1, hNextValid.2.2, fun vE hvE => ?_⟩
    obtain ⟨ex, hw, M, vH, hHw, hofE, hofH, hexM, hMhi, herr⟩ := hStep vE hvE
    refine ⟨ex, hw, M, vH, hHw, hofE, hofH, hexM, ?_, ?_⟩
    · simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]; exact hMhi
    · simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_max, Dy.toField_ofInt, Int.cast_natCast]
      exact herr
  have hMag := rule_shift_magWeaken hWeak hRawMag
  exact ⟨rule_shift_dyOfMag hDyChk hMag, hMag⟩

end Fp8MmaRules

/-! ## 8. FP32 `fma.rn{.ftz}.f32` Loop-Carried Fold Rules (Block-Scaled FP8 GEMM Promotion) -/

section FmaFoldRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Build an `fma.rn{.ftz}.f32` accumulation chain from `acc` and a list of `(a, b)` factor pairs:
`mkFmaChain ftz acc [(a0, b0), (a1, b1)] = fma(a1, b1, fma(a0, b0, acc))`. -/
def mkFmaChain (ftz : Bool) (acc : SymTerm) : List (SymTerm × SymTerm) → SymTerm
  | [] => acc
  | (a, b) :: rest => mkFmaChain ftz (.app3 (.ffma { ftz := ftz } .f32) a b acc) rest

/-- Decidable check for `rule_shift_fmaFold_dyMag`: validates a loop-carried `fma.rn{.ftz}.f32` fold
starting at `0`, running at most `N_max` iterations of `j` uniform `(a, b)` FMA pairs each. -/
def checkFmaFoldDyMag (ftz : Bool) (N_max j : Nat) (mA mB outMag : MagDyEst) (outDy : DyEst) : Bool :=
  let T := N_max * j
  let u := Dy.nearestUnit .fp32
  let eta := Dy.flushEta .fp32 ftz
  let fl := addFlushInDy ftz
  let g := Dy.one.add u
  let gPow := dyPowUpFuel 20 g T
  let mAf := mA.flush .fp32 ftz
  let mBf := mB.flush .fp32 ftz
  let mP := mmaProdMagDy mAf mBf
  let aP := mmaProdAbsDy mAf mBf
  let hiP := mAf.magHi.mul mBf.magHi
  let Astep := (g.mul (aP.add fl)).add eta
  let finalMag := (gPow.mul (Dy.one.add mP)).sub Dy.one
  let finalAbs := ((Dy.ofInt T).mul gPow).mul Astep
  let finalHi := (Dy.ofInt T).mul hiP
  let finalEst : MagDyEst := ⟨finalMag, finalAbs, finalHi⟩
  let maxStepSum := (finalHi.mul (Dy.one.add (finalMag.max mP))).add ((finalAbs.add aP).add fl)
  decide (0 < j) &&
  decide (T < 2 ^ 20) &&
  mA.valid && mB.valid &&
  maxStepSum.le (Dy.maxFinite .fp32) &&
  finalEst.leWeaken outMag &&
  checkDyOfMag outMag outDy

/-- Single-step `fma.rn{.ftz}.f32(a, b, c)` magnitude-error theorem for loop-carried FMA folds. -/
theorem fma_mag_step {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ftz : Bool} {a b c : SymTerm} {mA mB : MagDyEst}
    (hnm : readsMath (.app3 (.ffma { ftz := ftz } .f32) a b c) = false)
    (ha : ShiftMagHolds sites mA unspecified envS envHw M0 .fp32 a)
    (hb : ShiftMagHolds sites mB unspecified envS envHw M0 .fp32 b)
    {cMag cAbs cHi : 𝕜} (hcMag0 : 0 ≤ cMag) (hcAbs0 : 0 ≤ cAbs)
    (hMax : (cHi + ((mA.flush .fp32 ftz).magHi.mul (mB.flush .fp32 ftz).magHi).toField) *
        (1 + max cMag (mmaProdMagDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField) +
      (cAbs + (mmaProdAbsDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField + (addFlushInDy ftz).toField) ≤
        FloatFormat.fp32.maxFinite)
    (hc : ∀ vc : Val 𝕜, shiftVal sites unspecified envS envHw M0 c = some vc →
      ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), c.hwVal unspecified envHw M0 = some vcHw ∧
        FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
        |cEx| ≤ Mc ∧ Mc ≤ cHi ∧ |cHw - cEx| ≤ cMag * Mc + cAbs) :
    ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 (.app3 (.ffma { ftz := ftz } .f32) a b c) = some vE →
      ∃ (exSum rHw Mnext : 𝕜) (vH : Val 𝕜),
        (SymTerm.app3 (.ffma { ftz := ftz } .f32) a b c).hwVal unspecified envHw M0 = some vH ∧
        FP.ofVal .fp32 vE = some (exSum : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vH = some (rHw : ExtReal 𝕜) ∧
        |exSum| ≤ Mnext ∧
        Mnext ≤ cHi + ((mA.flush .fp32 ftz).magHi.mul (mB.flush .fp32 ftz).magHi).toField ∧
        |rHw - exSum| ≤
          ((1 + (Dy.nearestUnit .fp32).toField) *
            max cMag (mmaProdMagDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField +
            (Dy.nearestUnit .fp32).toField) * Mnext +
          ((1 + (Dy.nearestUnit .fp32).toField) *
            (cAbs + (mmaProdAbsDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField + (addFlushInDy ftz).toField) +
            (Dy.flushEta .fp32 ftz).toField) := by
  intro vE hvE
  obtain ⟨va, vb, vc, hva, hvb, hvc, hf⟩ := shiftVal_ffma_some hnm hvE
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hb.2.2.2 vb hvb
  obtain ⟨cEx, cHw, Mc, vcHw, hcHw, hcOfE, hcOfH, hcM, hcMhi, hcErr⟩ := hc vc hvc
  obtain ⟨hfxM, hfxA, hMxHi', hfxE⟩ := magFlush_sound .fp32 ftz ha.1 ha.2.1 hMxHi hxE
  obtain ⟨hfyM, hfyA, hMyHi', hfyE⟩ := magFlush_sound .fp32 ftz hb.1 hb.2.1 hMyHi hyE
  have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg x) hxM
  have hMy0 : 0 ≤ My := le_trans (abs_nonneg y) hyM
  have hMc0 : 0 ≤ Mc := le_trans (abs_nonneg cEx) hcM
  set af := mA.flush .fp32 ftz
  set bf := mB.flush .fp32 ftz
  set mP : 𝕜 := (mmaProdMagDy af bf).toField
  set aP : 𝕜 := (mmaProdAbsDy af bf).toField
  have hflLe : ∀ t : 𝕜, |flushVal .fp32 ftz t - t| ≤ (addFlushInDy ftz).toField := by
    intro t; cases ftz
    · simp [flushVal, addFlushInDy, Dy.zero, Dy.toField]
    · simp only [addFlushInDy, ↓reduceIte, Dy.toField_pow2]
      unfold flushVal; split_ifs with h
      · rw [zero_sub, abs_neg]; exact h.2.le
      · rw [sub_self, abs_zero]; exact (zpow_pos (by norm_num) _).le
  have hfcErr : |flushVal .fp32 ftz cHw - cEx| ≤ cMag * Mc + (cAbs + (addFlushInDy ftz).toField) := by
    have := abs_sub_le (flushVal .fp32 ftz cHw) cHw cEx
    linarith [hflLe cHw]
  have hmulCar : |(flushVal .fp32 ftz xHw * flushVal .fp32 ftz yHw) - (x * y)| ≤ mP * (Mx * My) + aP := by
    simp only [mP, aP, mmaProdMagDy, mmaProdAbsDy, Dy.toField_add, Dy.toField_mul]
    have hbase := abs_mul_sub_mul_le x y (flushVal .fp32 ftz xHw) (flushVal .fp32 ftz yHw)
    have h1 : |y| * |flushVal .fp32 ftz xHw - x| ≤ My * (af.mag.toField * Mx + af.abs.toField) :=
      mul_le_mul hyM hfxE (abs_nonneg _) hMy0
    have h2 : |x| * |flushVal .fp32 ftz yHw - y| ≤ Mx * (bf.mag.toField * My + bf.abs.toField) :=
      mul_le_mul hxM hfyE (abs_nonneg _) hMx0
    have h3 : |flushVal .fp32 ftz xHw - x| * |flushVal .fp32 ftz yHw - y| ≤
        (af.mag.toField * Mx + af.abs.toField) * (bf.mag.toField * My + bf.abs.toField) :=
      mul_le_mul hfxE hfyE (abs_nonneg _) (by positivity)
    have h4 : af.abs.toField * My ≤ af.abs.toField * bf.magHi.toField := mul_le_mul_of_nonneg_left hMyHi' hfxA
    have h5 : bf.abs.toField * Mx ≤ bf.abs.toField * af.magHi.toField := mul_le_mul_of_nonneg_left hMxHi' hfyA
    have h6 : af.mag.toField * bf.abs.toField * Mx ≤ af.mag.toField * bf.abs.toField * af.magHi.toField :=
      mul_le_mul_of_nonneg_left hMxHi' (mul_nonneg hfxM hfyA)
    have h7 : bf.mag.toField * af.abs.toField * My ≤ bf.mag.toField * af.abs.toField * bf.magHi.toField :=
      mul_le_mul_of_nonneg_left hMyHi' (mul_nonneg hfyM hfxA)
    have hexp :
        My * (af.mag.toField * Mx + af.abs.toField) +
        Mx * (bf.mag.toField * My + bf.abs.toField) +
        (af.mag.toField * Mx + af.abs.toField) * (bf.mag.toField * My + bf.abs.toField) =
        (af.mag.toField + (bf.mag.toField + af.mag.toField * bf.mag.toField)) * (Mx * My) +
        af.abs.toField * My + bf.abs.toField * Mx +
        af.mag.toField * bf.abs.toField * Mx + bf.mag.toField * af.abs.toField * My +
        af.abs.toField * bf.abs.toField := by ring
    linarith only [hbase, h1, h2, h3, h4, h5, h6, h7, hexp]
  set z : 𝕜 := x * y + cEx
  set zHw : 𝕜 := flushVal .fp32 ftz xHw * flushVal .fp32 ftz yHw + flushVal .fp32 ftz cHw
  set Mnext : 𝕜 := Mc + Mx * My
  have hzM : |z| ≤ Mnext := by
    have hxy : |x * y| ≤ Mx * My := by rw [abs_mul]; exact mul_le_mul hxM hyM (abs_nonneg y) hMx0
    have := abs_add_le (x * y) cEx
    linarith
  have hMnextHi : Mnext ≤ cHi + (af.magHi.mul bf.magHi).toField := by
    rw [Dy.toField_mul]
    have := mul_le_mul hMxHi' hMyHi' hMy0 (hMx0.trans hMxHi')
    linarith
  have hcar : |zHw - z| ≤ max cMag mP * Mnext + (cAbs + aP + (addFlushInDy ftz).toField) := by
    have htri : |zHw - z| ≤
        |flushVal .fp32 ftz xHw * flushVal .fp32 ftz yHw - x * y| + |flushVal .fp32 ftz cHw - cEx| := by
      rw [show zHw - z = (flushVal .fp32 ftz xHw * flushVal .fp32 ftz yHw - x * y) +
          (flushVal .fp32 ftz cHw - cEx) by simp [zHw, z]; ring]
      exact abs_add_le _ _
    have h1 := mul_le_mul_of_nonneg_right (le_max_left cMag mP) hMc0
    have h2 := mul_le_mul_of_nonneg_right (le_max_right cMag mP) (mul_nonneg hMx0 hMy0)
    simp only [Mnext]; linarith
  have hM0 : 0 ≤ max cMag mP := le_max_of_le_left hcMag0
  have hzHwLe : |zHw| ≤ (1 + max cMag mP) * Mnext + (cAbs + aP + (addFlushInDy ftz).toField) := by
    have := abs_sub_abs_le_abs_sub zHw z; linarith
  have hzHwMax : |zHw| ≤ FloatFormat.fp32.maxFinite := by
    have h1 := mul_le_mul_of_nonneg_right hMnextHi (by linarith : (0 : 𝕜) ≤ 1 + max cMag mP)
    linarith
  obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 ftz hzHwMax
  have hround := abs_hwFit_sub_le .f32 { ftz := ftz } hrHw hzHwMax
  have hunit : roundUnit FloatFormat.fp32 none = ((Dy.nearestUnit .fp32).toField : 𝕜) := by
    simp [roundUnit, Dy.nearestUnit_toField]
  have hu : (0 : 𝕜) ≤ (Dy.nearestUnit .fp32).toField := by rw [Dy.nearestUnit_toField]; positivity
  have hetaH : fitEta FloatFormat.fp32 { ftz := ftz } ≤ ((Dy.flushEta .fp32 ftz).toField : 𝕜) := by
    rw [Dy.flushEta_toField]
    have hsub : (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ) + 1) =
        2 * (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ)) := by
      rw [zpow_add_one₀ two_ne_zero, mul_comm]
    have hpos : (0 : 𝕜) < (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ)) := zpow_pos (by norm_num) _
    simp only [fitEta, roundEta]; linarith
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hunit] at hround
  have huSz := mul_le_mul_of_nonneg_left hzHwLe hu
  have htri := abs_sub_le rHw zHw z
  rw [evalVal_ffma_exact { ftz := ftz } rfl .f32 va vb vc, exactLanes_scalar _ _ rfl,
    elem_of_ofVal (ty := .f32) rfl hxv, elem_of_ofVal (ty := .f32) rfl hyv,
    elem_of_ofVal (ty := .f32) rfl hcOfE] at hf
  simp only [Option.bind_some, FP.fma, FP.mul, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  refine ⟨z, rHw, Mnext, .num .fp32 rHw, ?_, by simp [z, FTy.fmt, FP.ofVal], by simp [FP.ofVal], hzM, hMnextHi, ?_⟩
  · simp only [SymTerm.hwVal, haHw, hbHw, hcHw, Option.bind_eq_bind, Option.bind_some]
    apply fn3_hwEvalWithInf_of_some
    simp only [Fn3.hwEval, hwLanes_scalar .f32 { ftz := ftz } _ rfl,
      elem_of_ofVal (ty := .f32) rfl hxvHw, elem_of_ofVal (ty := .f32) rfl hyvHw,
      elem_of_ofVal (ty := .f32) rfl hcOfH,
      Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some, flushIn_coe,
      FP.fma, FP.mul, FP.add, Bool.false_eq_true, ↓reduceIte,
      hwFit_eq_ftz_nearest .f32 (m := { ftz := ftz }) (Or.inl rfl), FTy.fmt]
    simpa [zHw] using congrArg (Option.map (Val.num FloatFormat.fp32)) hrHw
  · linarith

/-- Chain induction over a list of uniform `(a, b)` FMA factor pairs (`mkFmaChain ftz initTerm ls`). -/
theorem fmaChain_mag_ind {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ftz : Bool} {T : Nat} {mA mB : MagDyEst}
    (hu0 : (0 : 𝕜) ≤ (Dy.nearestUnit .fp32).toField)
    (hmP0 : (0 : 𝕜) ≤ (mmaProdMagDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField)
    (hAstep0 : (0 : 𝕜) ≤ (1 + (Dy.nearestUnit .fp32).toField) *
      ((mmaProdAbsDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField + (addFlushInDy ftz).toField) +
      (Dy.flushEta .fp32 ftz).toField)
    (hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      ((r : 𝕜) * ((mA.flush .fp32 ftz).magHi.mul (mB.flush .fp32 ftz).magHi).toField +
        ((mA.flush .fp32 ftz).magHi.mul (mB.flush .fp32 ftz).magHi).toField) *
        (1 + max ((1 + (Dy.nearestUnit .fp32).toField) ^ r *
          (1 + (mmaProdMagDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField) - 1)
          (mmaProdMagDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField) +
      ((r : 𝕜) * (1 + (Dy.nearestUnit .fp32).toField) ^ r *
        ((1 + (Dy.nearestUnit .fp32).toField) *
          ((mmaProdAbsDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField + (addFlushInDy ftz).toField) +
          (Dy.flushEta .fp32 ftz).toField) +
        (mmaProdAbsDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField + (addFlushInDy ftz).toField) ≤
        FloatFormat.fp32.maxFinite) :
    ∀ (ls : List (SymTerm × SymTerm)) (initTerm : SymTerm) (r : ℕ),
      r + ls.length ≤ T →
      (∀ p ∈ ls, ∀ c : SymTerm, readsMath (.app3 (.ffma { ftz := ftz } .f32) p.1 p.2 c) = false) →
      (∀ p ∈ ls,
        ShiftMagHolds sites mA unspecified envS envHw M0 .fp32 p.1 ∧
        ShiftMagHolds sites mB unspecified envS envHw M0 .fp32 p.2) →
      (∀ vc : Val 𝕜, shiftVal sites unspecified envS envHw M0 initTerm = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), initTerm.hwVal unspecified envHw M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ (r : 𝕜) * ((mA.flush .fp32 ftz).magHi.mul (mB.flush .fp32 ftz).magHi).toField ∧
          |cHw - cEx| ≤ ((1 + (Dy.nearestUnit .fp32).toField) ^ r *
            (1 + (mmaProdMagDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField) - 1) * Mc +
            (r : 𝕜) * (1 + (Dy.nearestUnit .fp32).toField) ^ r *
              ((1 + (Dy.nearestUnit .fp32).toField) *
                ((mmaProdAbsDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField + (addFlushInDy ftz).toField) +
                (Dy.flushEta .fp32 ftz).toField)) →
      ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 (mkFmaChain ftz initTerm ls) = some vE →
        ∃ (ex hw M : 𝕜) (vH : Val 𝕜), (mkFmaChain ftz initTerm ls).hwVal unspecified envHw M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
          |ex| ≤ M ∧ M ≤ ((r + ls.length : ℕ) : 𝕜) * ((mA.flush .fp32 ftz).magHi.mul (mB.flush .fp32 ftz).magHi).toField ∧
          |hw - ex| ≤ ((1 + (Dy.nearestUnit .fp32).toField) ^ (r + ls.length) *
            (1 + (mmaProdMagDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField) - 1) * M +
            ((r + ls.length : ℕ) : 𝕜) * (1 + (Dy.nearestUnit .fp32).toField) ^ (r + ls.length) *
              ((1 + (Dy.nearestUnit .fp32).toField) *
                ((mmaProdAbsDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField + (addFlushInDy ftz).toField) +
                (Dy.flushEta .fp32 ftz).toField) := by
  set u : 𝕜 := (Dy.nearestUnit .fp32).toField
  set eta : 𝕜 := (Dy.flushEta .fp32 ftz).toField
  set fl : 𝕜 := (addFlushInDy ftz).toField
  set g : 𝕜 := 1 + u
  set mP : 𝕜 := (mmaProdMagDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField
  set aP : 𝕜 := (mmaProdAbsDy (mA.flush .fp32 ftz) (mB.flush .fp32 ftz)).toField
  set hiP : 𝕜 := ((mA.flush .fp32 ftz).magHi.mul (mB.flush .fp32 ftz).magHi).toField
  set Astep : 𝕜 := g * (aP + fl) + eta
  have hg1 : (1 : 𝕜) ≤ g := by linarith
  intro ls
  induction ls with
  | nil =>
    intro initTerm r _ _ _ hInit vE hvE
    simpa [mkFmaChain] using hInit vE hvE
  | cons p rest ih =>
    intro initTerm r hLen hNms hPs hInit vE hvE
    have hr1 : r + 1 ≤ T := by simp only [List.length_cons] at hLen; omega
    have hCmag0 : 0 ≤ g ^ r * (1 + mP) - 1 := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mP)
      linarith
    have hCabs0 : 0 ≤ (r : 𝕜) * g ^ r * Astep :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by linarith) r)) hAstep0
    have hp := hPs p (List.mem_cons_self ..)
    have hStep := fma_mag_step (hNms p (List.mem_cons_self ..) initTerm) hp.1 hp.2 hCmag0 hCabs0 (hStepMonotone r hr1) hInit
    have hNextInit : ∀ vc : Val 𝕜,
        shiftVal sites unspecified envS envHw M0 (.app3 (.ffma { ftz := ftz } .f32) p.1 p.2 initTerm) = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜),
          (SymTerm.app3 (.ffma { ftz := ftz } .f32) p.1 p.2 initTerm).hwVal unspecified envHw M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ ((r + 1 : ℕ) : 𝕜) * hiP ∧
          |cHw - cEx| ≤ (g ^ (r + 1) * (1 + mP) - 1) * Mc + ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
      intro vc hvc
      obtain ⟨ex1, hw1, M1, vH1, hhw1, hofE1, hofH1, hexM1, hMhi1, herr1⟩ := hStep vc hvc
      have hM10 : 0 ≤ M1 := le_trans (abs_nonneg ex1) hexM1
      have hMaxEq : max (g ^ r * (1 + mP) - 1) mP = g ^ r * (1 + mP) - 1 := by
        apply max_eq_left
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mP)
        linarith
      have hRelEq : g * max (g ^ r * (1 + mP) - 1) mP + u = g ^ (r + 1) * (1 + mP) - 1 := by
        rw [hMaxEq, pow_succ']; simp only [g]; ring
      have hAbsLe : g * ((r : 𝕜) * g ^ r * Astep + aP + fl) + eta ≤ ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
        have h1 : g * ((r : 𝕜) * g ^ r * Astep + aP + fl) + eta = (r : 𝕜) * g ^ (r + 1) * Astep + Astep := by
          rw [pow_succ']; simp only [Astep]; ring
        have h2 : Astep ≤ g ^ (r + 1) * Astep := by
          have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r + 1)) hAstep0; linarith
        rw [h1, Nat.cast_add, Nat.cast_one]; nlinarith
      refine ⟨ex1, hw1, M1, vH1, hhw1, hofE1, hofH1, hexM1, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one]; linarith
      · have hE : g * max (g ^ r * (1 + mP) - 1) mP + u = g ^ (r + 1) * (1 + mP) - 1 := hRelEq
        have hS : g * ((r : 𝕜) * g ^ r * Astep + aP + fl) + eta ≤ ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := hAbsLe
        have hStep' : |hw1 - ex1| ≤ (g * max (g ^ r * (1 + mP) - 1) mP + u) * M1 +
            (g * ((r : 𝕜) * g ^ r * Astep + aP + fl) + eta) := by
          simpa [g, u, mP, aP, fl, eta, Astep, add_assoc] using herr1
        rw [hE] at hStep'; linarith
    have hRes := ih (.app3 (.ffma { ftz := ftz } .f32) p.1 p.2 initTerm) (r + 1)
      (by simp only [List.length_cons] at hLen; omega) (fun q hq => hNms q (List.mem_cons_of_mem _ hq))
      (fun q hq => hPs q (List.mem_cons_of_mem _ hq)) hNextInit vE hvE
    simpa [mkFmaChain, Nat.add_assoc, Nat.add_comm 1 rest.length] using hRes

/-- Whether an `(a, b)` FMA factor pair never triggers `readsMath` regardless of accumulator `c`. -/
def fmaPairNoMath (a b : SymTerm) : Bool :=
  match a, b with
  | .app1 (.fun1 .lg2 _ .f32) _, .const c => c != fp32Ln2
  | .const c, .app1 (.fun1 .lg2 _ .f32) _ => c != fp32Ln2
  | _, _ => true

theorem readsMath_ffma_of_fmaPairNoMath {ftz : Bool} {a b c : SymTerm}
    (h : fmaPairNoMath a b = true) :
    readsMath (.app3 (.ffma { ftz := ftz } .f32) a b c) = false := by
  cases a <;> cases b <;> try rfl
  all_goals (
    simp only [fmaPairNoMath, readsMath, bne_iff_ne, ne_eq, decide_eq_true_eq] at h ⊢
    try (split at h <;> simp_all [readsMath])
    try (cases ‹Fn1› <;> simp_all [fmaPairNoMath, readsMath])
  )

/-- Rule: loop-carried `fma.rn{.ftz}.f32` fold (`init = 0`, `update = mkFmaChain ftz self ps`, `0 ≤ kv ≤ N_max`)
yields `(ShiftDyHolds outDy, ShiftMagHolds outMag)`. -/
theorem rule_shift_fmaFold_dyMag {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {f : FoldSummary} (hf : f ∈ S.folds)
    (hth : f.thread = .var .tid) (hinit : f.init = .const 0)
    {ftz : Bool} {N_max : Nat} {ps : List (SymTerm × SymTerm)}
    (hupd : f.update = mkFmaChain ftz (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) ps)
    (hnmPs : ps.all (fun p => fmaPairNoMath p.1 p.2) = true)
    {mA mB outMag : MagDyEst} {outDy : DyEst}
    (hchk : checkFmaFoldDyMag ftz N_max ps.length mA mB outMag outDy = true)
    (hps : ∀ tv : ℤ, ∀ q : ℕ, (q : ℤ) < (N_max : ℤ) → ∀ p ∈ ps,
      ShiftMagHolds S.shiftSites mA unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 .fp32 p.1 ∧
      ShiftMagHolds S.shiftSites mB unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 .fp32 p.2)
    {tArg kInner : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kInner.noRounding = true) (hkNe : noExactCallVars kInner = true)
    (hkLe : ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m)
    (hOuterH : ∀ i < f.depth, envHw (.iter i) = envHw0 (.iter i) := by intro _ h; exact absurd h (Nat.not_lt_zero _))
    (hOuterS : ∀ i < f.depth, envS0 (.iter i) = envHw0 (.iter i) := by intro _ h; exact absurd h (Nat.not_lt_zero _)) :
    ShiftDyHolds S.shiftSites outDy unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) ∧
    ShiftMagHolds S.shiftSites outMag unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
  unfold checkFmaFoldDyMag at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hjPos, hTBound⟩, hmAVal⟩, hmBVal⟩, hMaxB⟩, hWeak⟩, hDyChk⟩ := hchk
  simp only [MagDyEst.valid, Bool.and_eq_true] at hmAVal hmBVal
  set T : ℕ := N_max * ps.length
  set u : 𝕜 := (Dy.nearestUnit .fp32).toField
  set eta : 𝕜 := (Dy.flushEta .fp32 ftz).toField
  set fl : 𝕜 := (addFlushInDy ftz).toField
  set g : 𝕜 := 1 + u
  set gPowDy : Dy := dyPowUpFuel 20 (Dy.one.add (Dy.nearestUnit .fp32)) T
  set mAf := mA.flush .fp32 ftz
  set mBf := mB.flush .fp32 ftz
  set mP : 𝕜 := (mmaProdMagDy mAf mBf).toField
  set aP : 𝕜 := (mmaProdAbsDy mAf mBf).toField
  set hiP : 𝕜 := (mAf.magHi.mul mBf.magHi).toField
  set Astep : 𝕜 := g * (aP + fl) + eta
  have hu0 : 0 ≤ u := by simp only [u, Dy.nearestUnit_toField]; positivity
  have hg1 : 1 ≤ g := by linarith
  have heta0 : 0 ≤ eta := by simp only [eta, Dy.flushEta_toField]; cases ftz <;> positivity
  have hfl0 : 0 ≤ fl := by
    simp only [fl, addFlushInDy]; cases ftz
    · simp [Dy.zero, Dy.toField]
    · simp only [↓reduceIte, Dy.toField_pow2]; positivity
  have hFlushNN : ∀ (m : MagDyEst), (0 : 𝕜) ≤ m.mag.toField → (0 : 𝕜) ≤ m.abs.toField → (0 : 𝕜) ≤ m.magHi.toField →
      (0 : 𝕜) ≤ (m.flush .fp32 ftz).mag.toField ∧ (0 : 𝕜) ≤ (m.flush .fp32 ftz).abs.toField ∧ (0 : 𝕜) ≤ (m.flush .fp32 ftz).magHi.toField := by
    intro m h1 h2 h3
    unfold MagDyEst.flush; cases ftz
    · exact ⟨h1, h2, h3⟩
    · simp only [↓reduceIte, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]
      exact ⟨h1, by positivity, h3⟩
  obtain ⟨hmAfM0, hmAfA0, hmAfH0⟩ := hFlushNN mA (Dy.nonneg_sound hmAVal.1.1) (Dy.nonneg_sound hmAVal.1.2) (Dy.nonneg_sound hmAVal.2)
  obtain ⟨hmBfM0, hmBfA0, hmBfH0⟩ := hFlushNN mB (Dy.nonneg_sound hmBVal.1.1) (Dy.nonneg_sound hmBVal.1.2) (Dy.nonneg_sound hmBVal.2)
  have hmP0 : 0 ≤ mP := by simp only [mP, mmaProdMagDy, Dy.toField_add, Dy.toField_mul]; positivity
  have haP0 : 0 ≤ aP := by simp only [aP, mmaProdAbsDy, Dy.toField_add, Dy.toField_mul]; positivity
  have hhiP0 : 0 ≤ hiP := by simp only [hiP, Dy.toField_mul]; positivity
  have hAstep0 : 0 ≤ Astep := by positivity
  have hgPowLe : g ^ T ≤ gPowDy.toField := by
    have h1 := dyPowUpFuel_sound (𝕜 := 𝕜) (fuel := 20) (base := Dy.one.add (Dy.nearestUnit .fp32))
      (by rw [Dy.toField_add, Dy.toField_one]; linarith) T hTBound
    simpa [gPowDy, g, u, Dy.toField_add, Dy.toField_one] using h1
  have hMaxF : ((T : 𝕜) * hiP) * (1 + max (gPowDy.toField * (1 + mP) - 1) mP) +
      ((T : 𝕜) * gPowDy.toField * Astep + aP + fl) ≤ FloatFormat.fp32.maxFinite := by
    have hLe := Dy.le_sound (𝕜 := 𝕜) hMaxB
    rw [Dy.maxFinite_toField] at hLe
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_sub, Dy.toField_one, Dy.toField_max,
      Dy.toField_ofInt, Int.cast_natCast] at hLe
    simp only [T, u, eta, fl, g, gPowDy, mAf, mBf, mP, aP, hiP, Astep, Nat.cast_mul, Dy.toField_mul] at hLe ⊢
    linarith
  have hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      ((r : 𝕜) * hiP + hiP) * (1 + max (g ^ r * (1 + mP) - 1) mP) +
      ((r : 𝕜) * g ^ r * Astep + aP + fl) ≤ FloatFormat.fp32.maxFinite := by
    intro r hr1
    have hrCast : (r : 𝕜) + 1 ≤ (T : 𝕜) := by exact_mod_cast hr1
    have h1 : (r : 𝕜) * hiP + hiP ≤ (T : 𝕜) * hiP := by nlinarith
    have hgPowR : g ^ r ≤ gPowDy.toField := (pow_le_pow_right₀ hg1 (by omega)).trans hgPowLe
    have h2 : max (g ^ r * (1 + mP) - 1) mP ≤ max (gPowDy.toField * (1 + mP) - 1) mP :=
      max_le_max (by nlinarith) le_rfl
    have h3 : (r : 𝕜) * g ^ r * Astep ≤ (T : 𝕜) * gPowDy.toField * Astep := by
      have hrg : (r : 𝕜) * g ^ r ≤ (T : 𝕜) * gPowDy.toField :=
        mul_le_mul (by linarith) hgPowR (pow_nonneg (by linarith) r) (Nat.cast_nonneg T)
      exact mul_le_mul_of_nonneg_right hrg hAstep0
    have hProdLe : ((r : 𝕜) * hiP + hiP) * (1 + max (g ^ r * (1 + mP) - 1) mP) ≤
        ((T : 𝕜) * hiP) * (1 + max (gPowDy.toField * (1 + mP) - 1) mP) :=
      mul_le_mul h1 (by linarith) (by have : 0 ≤ max (g ^ r * (1 + mP) - 1) mP := le_max_of_le_right hmP0; linarith) (by positivity)
    linarith
  have hFinalValid :
      (0 : 𝕜) ≤ ((gPowDy.mul (Dy.one.add (mmaProdMagDy mAf mBf))).sub Dy.one).toField ∧
      (0 : 𝕜) ≤ (((Dy.ofInt T).mul gPowDy).mul
        (((Dy.one.add (Dy.nearestUnit .fp32)).mul ((mmaProdAbsDy mAf mBf).add (addFlushInDy ftz))).add
          (Dy.flushEta .fp32 ftz))).toField ∧
      (0 : 𝕜) ≤ ((Dy.ofInt T).mul (mAf.magHi.mul mBf.magHi)).toField := by
    have hgPow1 : (1 : 𝕜) ≤ gPowDy.toField := (one_le_pow₀ hg1).trans hgPowLe
    have hgPow0 : (0 : 𝕜) ≤ gPowDy.toField := by linarith
    refine ⟨?_, ?_, ?_⟩
    · simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
      have : 1 * (1 + mP) ≤ gPowDy.toField * (1 + mP) := mul_le_mul_of_nonneg_right hgPow1 (by linarith)
      linarith
    · simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
      have hA : (1 + (Dy.nearestUnit .fp32).toField) *
          ((mmaProdAbsDy mAf mBf).toField + (addFlushInDy ftz).toField) + (Dy.flushEta .fp32 ftz).toField = Astep := rfl
      rw [hA]; positivity
    · simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]; positivity
  have hkPackNoR : (iterPack kInner f.depth).noRounding = true := iterPack_noRounding hkNoR
  have hkPackNe : noExactCallVars (iterPack kInner f.depth) = true := iterPack_noExactCallVars hkNe
  have hMagOut : ShiftMagHolds S.shiftSites
      ⟨(gPowDy.mul (Dy.one.add (mmaProdMagDy mAf mBf))).sub Dy.one,
       ((Dy.ofInt T).mul gPowDy).mul
         (((Dy.one.add (Dy.nearestUnit .fp32)).mul ((mmaProdAbsDy mAf mBf).add (addFlushInDy ftz))).add
           (Dy.flushEta .fp32 ftz)),
       (Dy.ofInt T).mul (mAf.magHi.mul mBf.magHi)⟩
      unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
    refine ⟨hFinalValid.1, hFinalValid.2.1, hFinalValid.2.2, fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkPackNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkPackNoR hkPackNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : (iterPack kInner f.depth).evalVal envHw M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hvE
        cases vt <;> try (simp [Fn2.evalVal] at hvE)
        cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kvPack
        obtain ⟨kv, hkiE, hpackEq, houtH⟩ := evalVal_iterPack hkE
        have hkvPackEq : kvPack = foldKey envHw0 f.depth kv := by
          rw [hpackEq]; exact foldKey_congr kv fun i hi => hOuterH i hi
        subst hkvPackEq
        obtain ⟨hkv0, hkvLe, hkvTrips⟩ := hkLe kv hkiE
        set kNat : ℕ := kv.toNat
        have hkNatEq : (kNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
        have hkNatLe : kNat ≤ N_max := by omega
        have hFoldInd : ∀ q : ℕ, q ≤ kNat →
            ∀ vq : Val 𝕜, envS0 (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) = some vq →
              ∃ (ex hw M : 𝕜) (vH : Val 𝕜),
                envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) = some vH ∧
                FP.ofVal .fp32 vq = some (ex : ExtReal 𝕜) ∧
                FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
                |ex| ≤ M ∧ M ≤ ((q * ps.length : ℕ) : 𝕜) * hiP ∧
                |hw - ex| ≤ (g ^ (q * ps.length) * (1 + mP) - 1) * M +
                  ((q * ps.length : ℕ) : 𝕜) * g ^ (q * ps.length) * Astep := by
          intro q
          induction q with
          | zero =>
            intro _ vq hvq
            have hInitS := (hshRuns.2.2.2 f hf hth tv).1
            have hInitH := (hruns.2.2.1 f hf hth tv).2.1
            rw [Nat.cast_zero, hInitS, hinit] at hvq
            simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvq
            subst hvq
            have hHw0 : envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth 0)) = some (.int 0) := by
              rw [hInitH, hinit]; rfl
            have hof0 : FP.ofVal .fp32 (Val.int 0 : Val 𝕜) = some ((0 : 𝕜) : ExtReal 𝕜) := by
              simp [FP.ofVal, FP.ofBits, FloatBits.decode, FloatFormat.fp32, FloatBits.width, FP.negInf, FP.posInf]
            exact ⟨0, 0, 0, .int 0, hHw0, hof0, hof0, by simp, by simp, by simp⟩
          | succ q ih =>
            intro hqLe vq hvq
            have hqLtK : (q : ℤ) < kv := by omega
            have hqLtN : (q : ℤ) < (N_max : ℤ) := by omega
            have hStepS := (hshRuns.2.2.2 f hf hth tv).2 (q : ℤ) (Int.natCast_nonneg q) (hkvTrips tv htE q hqLtK)
            have hStepH := (hruns.2.2.1 f hf hth tv).2.2 (q : ℤ) (Int.natCast_nonneg q) (hkvTrips tv htE q hqLtK)
            rw [show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by omega, hStepS, hupd] at hvq
            rw [show ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 by omega, hStepH.2, hupd]
            have hSelf : ∀ vc : Val 𝕜,
                shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
                  (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) = some vc →
                ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜),
                  (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)).hwVal
                    unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
                  FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
                  FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
                  |cEx| ≤ Mc ∧ Mc ≤ ((q * ps.length : ℕ) : 𝕜) * hiP ∧
                  |cHw - cEx| ≤ (g ^ (q * ps.length) * (1 + mP) - 1) * Mc +
                    ((q * ps.length : ℕ) : 𝕜) * g ^ (q * ps.length) * Astep := by
              intro vc hvc
              have hrCar : readExpShift S.shiftSites
                  (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth)) =
                  .app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (iterPack (.var (.iter f.depth)) f.depth) := by
                rw [readExpShift_of_readsMath_false rfl rfl, readExpShiftChildren,
                  readExpShift_eq_self_of_noRounding (t := .var .tid) rfl,
                  readExpShift_eq_self_of_noRounding (iterPack_noRounding rfl)]
              have hTidShift : shiftEvalVal S.shiftSites unspecified
                  (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 (.var .tid) = some (.int tv) := by
                simp [shiftEvalVal, envAt]
              have hPackShift : shiftEvalVal S.shiftSites unspecified
                  (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 (iterPack (.var (.iter f.depth)) f.depth) =
                  some (.int (foldKey envHw0 f.depth q)) := by
                have h1 := shiftEvalVal_iterPack_of (sites := S.shiftSites) (unspecified := unspecified)
                  (envS := envAt envS0 f.depth tv q) (envHw := envAt envHw0 f.depth tv q) (M0 := M0)
                  (base := .var (.iter f.depth)) (d := f.depth) (kb := (q : ℤ))
                  (by simp [shiftEvalVal, envAt])
                  (fun i hi => by
                    obtain ⟨zi, hzi⟩ := houtH i hi
                    refine ⟨zi, ?_⟩
                    simp only [envAt, beq_iff_eq, show (Var.iter i = .tid) ↔ False by simp,
                      show (Var.iter i = .iter f.depth) ↔ False by simp [Nat.ne_of_lt hi], ↓reduceIte]
                    rw [hOuterS i hi, ← hOuterH i hi, hzi])
                rw [h1]; congr 2
                exact foldKey_congr (q : ℤ) fun i hi => by
                  simp only [envAt, beq_iff_eq, show (Var.iter i = .tid) ↔ False by simp,
                    show (Var.iter i = .iter f.depth) ↔ False by simp [Nat.ne_of_lt hi], ↓reduceIte]
                  exact hOuterS i hi
              rw [shiftVal, hrCar, shiftEvalVal, hTidShift, hPackShift] at hvc
              simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal] at hvc
              have hCarS : envAt envS0 f.depth tv q (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) =
                  envS0 (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) := by
                simp [envAt]
              rw [hCarS] at hvc
              obtain ⟨cEx, cHw, Mc, vcHw, hHwC, rest⟩ := ih (by omega) vc hvc
              refine ⟨cEx, cHw, Mc, vcHw, ?_, rest⟩
              have hPackNoR : (iterPack (.var (.iter f.depth)) f.depth).noRounding = true := iterPack_noRounding rfl
              have hPackHw : (iterPack (.var (.iter f.depth)) f.depth).hwVal unspecified (envAt envHw0 f.depth tv q) M0 =
                  some (.int (foldKey envHw0 f.depth q)) := by
                rw [hwVal_eq_evalVal _ _ _ _ hPackNoR]
                have h1 := evalVal_iterPack_of (env := envAt envHw0 f.depth tv q) (M0 := M0)
                  (base := .var (.iter f.depth)) (d := f.depth) (kb := (q : ℤ))
                  (by simp [SymTerm.evalVal, envAt])
                  (fun i hi => by
                    obtain ⟨zi, hzi⟩ := houtH i hi
                    refine ⟨zi, ?_⟩
                    simp only [envAt, beq_iff_eq, show (Var.iter i = .tid) ↔ False by simp,
                      show (Var.iter i = .iter f.depth) ↔ False by simp [Nat.ne_of_lt hi], ↓reduceIte]
                    rw [← hOuterH i hi, hzi])
                rw [h1]; congr 2
                exact foldKey_congr (q : ℤ) fun i hi => by
                  simp only [envAt, beq_iff_eq, show (Var.iter i = .tid) ↔ False by simp,
                    show (Var.iter i = .iter f.depth) ↔ False by simp [Nat.ne_of_lt hi], ↓reduceIte]
              have hTidEnv : envAt envHw0 f.depth tv q .tid = some (.int tv) := by simp [envAt]
              have hCarH : envAt envHw0 f.depth tv q (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) =
                  envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth q)) := by
                simp [envAt]
              simp only [SymTerm.hwVal, hPackHw, hTidEnv, Option.bind_eq_bind, Option.bind_some,
                Fn2.hwEvalWithInf, Fn2.hwEval, hCarH, hHwC]
            have hLenR : q * ps.length + ps.length ≤ T := by
              have h1 : (q + 1) * ps.length ≤ N_max * ps.length := Nat.mul_le_mul_right _ (by omega)
              simpa [Nat.succ_mul] using h1
            have hNms' : ∀ p ∈ ps, ∀ c : SymTerm, readsMath (.app3 (.ffma { ftz := ftz } .f32) p.1 p.2 c) = false :=
              fun p hp _ => readsMath_ffma_of_fmaPairNoMath (List.all_eq_true.mp hnmPs p hp)
            have hStepRes :=
              fmaChain_mag_ind hu0 hmP0 hAstep0 hStepMonotone ps _ (q * ps.length) hLenR hNms' (hps tv q hqLtN) hSelf vq hvq
            have hMulEq : q * ps.length + ps.length = (q + 1) * ps.length := by ring
            simpa only [hMulEq] using hStepRes
        rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kv)) rfl, ← hkNatEq] at hvE
        obtain ⟨ex, hw, M, vH, hHwV, hofE, hofH, hexM, hMhi, herr⟩ := hFoldInd kNat le_rfl vE hvE
        have hHwCall : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)).hwVal unspecified envHw M0 = some vH := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkPackNoR, hkE, Option.bind_eq_bind, Option.bind_some,
            Fn2.hwEvalWithInf, Fn2.hwEval]
          rw [hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv (foldKey envHw0 f.depth kv)) rfl, ← hkNatEq, hHwV]
        have hkStepLe : kNat * ps.length ≤ T := Nat.mul_le_mul_right _ hkNatLe
        have hkStepCast : ((kNat * ps.length : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hkStepLe
        have hgLe : g ^ (kNat * ps.length) ≤ gPowDy.toField := (pow_le_pow_right₀ hg1 hkStepLe).trans hgPowLe
        have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hexM
        have hMhiFinal : M ≤ ((Dy.ofInt T).mul (mAf.magHi.mul mBf.magHi)).toField := by
          simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]
          have hStepHi : ((kNat * ps.length : ℕ) : 𝕜) * hiP ≤ (T : 𝕜) * hiP := mul_le_mul_of_nonneg_right hkStepCast hhiP0
          have hhiEq : (mAf.magHi.toField : 𝕜) * mBf.magHi.toField = hiP := (Dy.toField_mul mAf.magHi mBf.magHi).symm
          rw [hhiEq]; exact hMhi.trans hStepHi
        have hErrFinal : |hw - ex| ≤
            ((gPowDy.mul (Dy.one.add (mmaProdMagDy mAf mBf))).sub Dy.one).toField * M +
            ((((Dy.ofInt T).mul gPowDy).mul
              (((Dy.one.add (Dy.nearestUnit .fp32)).mul ((mmaProdAbsDy mAf mBf).add (addFlushInDy ftz))).add
                (Dy.flushEta .fp32 ftz)))).toField := by
          simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
          have h1 : (g ^ (kNat * ps.length) * (1 + mP) - 1) * M ≤ (gPowDy.toField * (1 + mP) - 1) * M :=
            mul_le_mul_of_nonneg_right (by nlinarith) hM0
          have h2 : ((kNat * ps.length : ℕ) : 𝕜) * g ^ (kNat * ps.length) ≤ (T : 𝕜) * gPowDy.toField :=
            mul_le_mul hkStepCast hgLe (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
          have h3 : ((kNat * ps.length : ℕ) : 𝕜) * g ^ (kNat * ps.length) * Astep ≤ (T : 𝕜) * gPowDy.toField * Astep :=
            mul_le_mul_of_nonneg_right h2 hAstep0
          have hAeq : (1 + (Dy.nearestUnit .fp32).toField) *
              ((mmaProdAbsDy mAf mBf).toField + (addFlushInDy ftz).toField) +
              (Dy.flushEta .fp32 ftz).toField = Astep := rfl
          rw [hAeq]; linarith
        exact ⟨ex, hw, M, vH, hHwCall, hofE, hofH, hexM, hMhiFinal, hErrFinal⟩
  have hMag := rule_shift_magWeaken hWeak hMagOut
  exact ⟨rule_shift_dyOfMag hDyChk hMag, hMag⟩

end FmaFoldRules

/-! ## 9. Exact 64-bit Modular & Mathematical Integer Constant Cancellation (`evalModConst64`) -/

section ModConst64

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private abbrev SymLin := List (SymTerm × ℤ) × ℤ

private def mergeSymLin (acc : List (SymTerm × ℤ)) (t : SymTerm) (c : ℤ) : List (SymTerm × ℤ) :=
  match acc with
  | [] => if c == 0 then [] else [(t, c)]
  | (a, c') :: rest =>
    if symTermEq a t then
      if c + c' == 0 then rest else (a, c + c') :: rest
    else (a, c') :: mergeSymLin rest t c

private def addSymLin (p q : SymLin) : SymLin :=
  (q.1.foldl (init := p.1) fun acc (t, c) => mergeSymLin acc t c, p.2 + q.2)

private def scaleSymLin (k : ℤ) (p : SymLin) : SymLin :=
  (p.1.filterMap fun (t, c) => if k * c == 0 then none else some (t, k * c), k * p.2)

/-- Whether `t` is a pure 64-bit modular/exact arithmetic tree whose only variable is `.iter 0`. -/
def isModArith64 : SymTerm → Bool
  | .const _ => true
  | .var v => v == .iter 0
  | .app1 (.iun .neg ⟨_, .w64⟩) a => isModArith64 a
  | .app2 (.ibin .add ⟨_, .w64⟩) a b => isModArith64 a && isModArith64 b
  | .app2 (.ibin .sub ⟨_, .w64⟩) a b => isModArith64 a && isModArith64 b
  | .app2 (.ibin .mulLo ⟨_, .w64⟩) a b => isModArith64 a && isModArith64 b
  | .app2 (.ibin .div ⟨_, .w64⟩) a b => isModArith64 a && isModArith64 b
  | .app2 (.zbin .add .int) a b => isModArith64 a && isModArith64 b
  | .app2 (.zbin .sub .int) a b => isModArith64 a && isModArith64 b
  | .app2 (.zbin .mul .int) a b => isModArith64 a && isModArith64 b
  | _ => false

/-- Whether `t` is a pure 64-bit arithmetic tree whose outermost operator guarantees `0 ≤ v < 2^64`. -/
def isRange64Head (t : SymTerm) : Bool :=
  isModArith64 t &&
  match t with
  | .const z => decide (0 ≤ z ∧ z < (2 ^ 64 : ℤ))
  | .app2 (.ibin _ ⟨_, .w64⟩) _ _ => true
  | _ => false

/-- Linear-form decomposition over 64-bit modular `IBin` (`.add`, `.sub`, `.mulLo`, `.neg`) and exact
`ZBin` (`.add`, `.sub`, `.mul`), collapsing differences of identical symbolic offsets like
`((32 + (k * 32)) - ((k * 32) + 4)) / 4 + 1` to the exact constant `8` modulo `2^64` (unconditionally,
for every integer `k`). -/
def modLinForm64 : SymTerm → SymLin
  | .const z => ([], z)
  | .app2 (.ibin .add ⟨_, .w64⟩) a b => addSymLin (modLinForm64 a) (modLinForm64 b)
  | .app2 (.ibin .sub ⟨_, .w64⟩) a b => addSymLin (modLinForm64 a) (scaleSymLin (-1) (modLinForm64 b))
  | .app2 (.ibin .mulLo ⟨_, .w64⟩) a (.const c) => scaleSymLin c (modLinForm64 a)
  | .app2 (.ibin .mulLo ⟨_, .w64⟩) (.const c) a => scaleSymLin c (modLinForm64 a)
  | .app1 (.iun .neg ⟨_, .w64⟩) a => scaleSymLin (-1) (modLinForm64 a)
  | .app2 (.zbin .add .int) a b => addSymLin (modLinForm64 a) (modLinForm64 b)
  | .app2 (.zbin .sub .int) a b => addSymLin (modLinForm64 a) (scaleSymLin (-1) (modLinForm64 b))
  | .app2 (.zbin .mul .int) a (.const c) => scaleSymLin c (modLinForm64 a)
  | .app2 (.zbin .mul .int) (.const c) a => scaleSymLin c (modLinForm64 a)
  | x@(.app2 (.ibin .div t@⟨_, .w64⟩) a (.const d)) =>
    let la := modLinForm64 a
    if la.1.isEmpty && isRange64Head a then
      match IBin.eval .div t (t.read (la.2 % (2 ^ 64 : ℤ))) (t.read d) with
      | some q => ([], q % (2 ^ 64 : ℤ))
      | none => ([(x, 1)], 0)
    else ([(x, 1)], 0)
  | x => ([(x, 1)], 0)

/-- Evaluate a `SymTerm` to an exact constant modulo `2^64` (returning `c ∈ [0, 2^64)` when all
symbolic atoms cancel, e.g. `(((32 + k*32) - (k*32 + 4)) / 4) + 1 = 8`). -/
def evalModConst64 (t : SymTerm) : Option ℤ :=
  let l := modLinForm64 t
  if l.1.isEmpty then some (l.2 % (2 ^ 64 : ℤ)) else none

private def evalSymLinGo (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : List (SymTerm × ℤ) → Option ℤ
  | [] => some 0
  | (t, c) :: rest =>
    match t.evalVal env M0 with
    | some (.int v) => (evalSymLinGo env M0 rest).map fun r => c * v + r
    | _ => none

private def evalSymLin (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (l : SymLin) : Option ℤ :=
  (evalSymLinGo env M0 l.1).map (· + l.2)

private theorem evalSymLinGo_cons_some {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {t : SymTerm} {c : ℤ} {rest : List (SymTerm × ℤ)} {s : ℤ}
    (h : evalSymLinGo env M0 ((t, c) :: rest) = some s) :
    ∃ (v sR : ℤ), t.evalVal env M0 = some (.int v) ∧ evalSymLinGo env M0 rest = some sR ∧ s = c * v + sR := by
  unfold evalSymLinGo at h
  cases ht : t.evalVal env M0 with
  | none => simp [ht] at h
  | some vt =>
    cases vt with
    | int v =>
      simp only [ht, Option.map_eq_some_iff] at h
      obtain ⟨sR, hsR, rfl⟩ := h
      exact ⟨v, sR, rfl, hsR, rfl⟩
    | num _ _ => simp [ht] at h
    | pair _ _ => simp [ht] at h

private theorem mergeSymLin_sound {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (acc : List (SymTerm × ℤ)) (t : SymTerm) (c : ℤ) {vt sAcc : ℤ}
    (ht : t.evalVal env M0 = some (.int vt))
    (hAcc : evalSymLinGo env M0 acc = some sAcc) :
    ∃ s', evalSymLinGo env M0 (mergeSymLin acc t c) = some s' ∧ s' = sAcc + c * vt := by
  induction acc generalizing sAcc with
  | nil =>
    simp only [evalSymLinGo, Option.some.injEq] at hAcc; subst hAcc
    simp only [mergeSymLin]
    split_ifs with hc
    · simp only [beq_iff_eq] at hc; subst hc; exact ⟨0, rfl, by ring⟩
    · simp only [evalSymLinGo, ht, Option.map_some]
      exact ⟨c * vt + 0, rfl, by ring⟩
  | cons hd rest ih =>
    rcases hd with ⟨a, c'⟩
    obtain ⟨za, sRest, hva, hsRest, hsum⟩ := evalSymLinGo_cons_some hAcc
    subst hsum
    simp only [mergeSymLin]
    split_ifs with heq hzero
    · have hta : a = t := symTermEq_eq heq; subst hta
      rw [hva] at ht; injection ht with ht'; injection ht' with hza; subst hza
      simp only [beq_iff_eq] at hzero
      refine ⟨sRest, hsRest, ?_⟩
      have : c' * za + c * za = (c + c') * za := by ring
      rw [hzero, zero_mul] at this; linarith
    · have hta : a = t := symTermEq_eq heq; subst hta
      rw [hva] at ht; injection ht with ht'; injection ht' with hza; subst hza
      simp only [evalSymLinGo, hva, hsRest, Option.map_some]
      exact ⟨(c + c') * za + sRest, rfl, by ring⟩
    · obtain ⟨s', hs', hsEq⟩ := ih hsRest
      simp only [evalSymLinGo, hva, hs', Option.map_some]
      exact ⟨c' * za + s', rfl, by linarith⟩

private theorem addSymLin_sound {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (p q : SymLin) {vp vq : ℤ}
    (hp : evalSymLin env M0 p = some vp) (hq : evalSymLin env M0 q = some vq) :
    ∃ v, evalSymLin env M0 (addSymLin p q) = some v ∧ v = vp + vq := by
  simp only [evalSymLin, Option.map_eq_some_iff] at hp hq ⊢
  obtain ⟨sp, hsp, rfl⟩ := hp
  obtain ⟨sq, hsq, rfl⟩ := hq
  have hFold : ∀ (qs : List (SymTerm × ℤ)) (acc : List (SymTerm × ℤ)) (sAcc sQ : ℤ),
      evalSymLinGo env M0 acc = some sAcc →
      evalSymLinGo env M0 qs = some sQ →
      ∃ s', evalSymLinGo env M0 (qs.foldl (init := acc) fun a (t, c) => mergeSymLin a t c) = some s' ∧
        s' = sAcc + sQ := by
    intro qs
    induction qs with
    | nil =>
      intro acc sAcc sQ hA hQ
      simp only [evalSymLinGo, Option.some.injEq] at hQ; subst hQ
      exact ⟨sAcc, hA, by ring⟩
    | cons hd rest ih =>
      intro acc sAcc sQ hA hQ
      rcases hd with ⟨t, c⟩
      obtain ⟨zt, sR, hvt, hsR, hEq⟩ := evalSymLinGo_cons_some hQ
      subst hEq
      obtain ⟨s1, hs1, hs1Eq⟩ := mergeSymLin_sound acc t c hvt hA
      obtain ⟨s2, hs2, hs2Eq⟩ := ih (mergeSymLin acc t c) s1 sR hs1 hsR
      exact ⟨s2, hs2, by linarith⟩
  obtain ⟨s', hs', hsEq⟩ := hFold q.1 p.1 sp sq hsp hsq
  exact ⟨s' + (p.2 + q.2), ⟨s', hs', rfl⟩, by linarith⟩

private theorem scaleSymLin_sound {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (k : ℤ) (p : SymLin) {vp : ℤ}
    (hp : evalSymLin env M0 p = some vp) :
    ∃ v, evalSymLin env M0 (scaleSymLin k p) = some v ∧ v = k * vp := by
  simp only [evalSymLin, Option.map_eq_some_iff] at hp ⊢
  obtain ⟨sp, hsp, rfl⟩ := hp
  have hMap : ∀ (ps : List (SymTerm × ℤ)) (sP : ℤ),
      evalSymLinGo env M0 ps = some sP →
      ∃ s', evalSymLinGo env M0 (ps.filterMap fun (t, c) => if k * c == 0 then none else some (t, k * c)) = some s' ∧
        s' = k * sP := by
    intro ps
    induction ps with
    | nil =>
      intro sP hP; simp only [evalSymLinGo, Option.some.injEq] at hP; subst hP
      exact ⟨0, rfl, by ring⟩
    | cons hd rest ih =>
      intro sP hP
      rcases hd with ⟨t, c⟩
      obtain ⟨zt, sR, hvt, hsR, hEq⟩ := evalSymLinGo_cons_some hP
      subst hEq
      obtain ⟨s', hs', hsEq⟩ := ih sR hsR
      simp only [List.filterMap_cons]
      split_ifs with hz
      · simp only [beq_iff_eq] at hz
        refine ⟨s', hs', ?_⟩
        have : k * (c * zt + sR) = (k * c) * zt + k * sR := by ring
        rw [hz, zero_mul, zero_add] at this; linarith
      · simp only [evalSymLinGo, hvt, hs', Option.map_some]
        exact ⟨k * c * zt + s', rfl, by linarith⟩
  obtain ⟨s', hs', hsEq⟩ := hMap p.1 sp hsp
  exact ⟨s' + k * p.2, ⟨s', hs', rfl⟩, by linarith⟩

private theorem ity_read_mod_eq (t : ITy) (z : ℤ) :
    t.read z % (2 ^ t.width.bits : ℤ) = z % (2 ^ t.width.bits : ℤ) := by
  unfold ITy.read
  split_ifs
  · unfold toSigned
    split_ifs <;> simp [Int.sub_emod, Int.emod_emod]
  · simp [Int.emod_emod]

private theorem ity_read64_mod_eq (bs : Basic) (x : ℤ) :
    (ITy.read ⟨bs, .w64⟩ x) % (2 ^ 64 : ℤ) = x % (2 ^ 64 : ℤ) :=
  ity_read_mod_eq ⟨bs, .w64⟩ x

private theorem evalVal_isModArith64_int {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {kv0 : ℤ}
    (hkv : env (.iter 0) = some (.int kv0)) :
    ∀ {t : SymTerm} {val : Val 𝕜}, isModArith64 t = true → t.evalVal env M0 = some val →
      ∃ z : ℤ, val = .int z := by
  intro t
  induction t with
  | const c =>
    intro val _ hv
    simp only [SymTerm.evalVal, Option.some.injEq] at hv; exact ⟨c, hv.symm⟩
  | var v =>
    intro val ha hv
    simp only [isModArith64, beq_iff_eq] at ha; subst ha
    simp only [SymTerm.evalVal] at hv
    rw [hkv] at hv; injection hv with hv; exact ⟨kv0, hv.symm⟩
  | unknown =>
    intro val ha _; simp [isModArith64] at ha
  | app1 f a iha =>
    intro val ha hv
    cases f with
    | iun op ty =>
      cases op with
      | neg =>
        rcases ty with ⟨bs, w⟩
        cases w with
        | w64 =>
          simp only [isModArith64] at ha
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, hva, hfn⟩ := hv
          obtain ⟨za, rfl⟩ := iha ha hva
          simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Option.map_some, Option.some.injEq] at hfn
          exact ⟨_, hfn.symm⟩
        | _ => simp [isModArith64] at ha
      | _ => simp [isModArith64] at ha
    | _ => simp [isModArith64] at ha
  | app2 f a b iha ihb =>
    intro val ha hv
    cases f with
    | ibin op ty =>
      rcases ty with ⟨bs, w⟩
      cases w with
      | w64 =>
        cases op <;> try (simp [isModArith64] at ha; done)
        all_goals
          simp only [isModArith64, Bool.and_eq_true] at ha
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
          obtain ⟨za, rfl⟩ := iha ha.1 hva
          obtain ⟨zb, rfl⟩ := ihb ha.2 hvb
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_eq_some_iff] at hfn
          obtain ⟨w, _, rfl⟩ := hfn
          exact ⟨w, rfl⟩
      | _ => simp [isModArith64] at ha
    | zbin op zt =>
      cases zt with
      | int =>
        cases op <;> try (simp [isModArith64] at ha; done)
        all_goals
          simp only [isModArith64, Bool.and_eq_true] at ha
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
          obtain ⟨za, rfl⟩ := iha ha.1 hva
          obtain ⟨zb, rfl⟩ := ihb ha.2 hvb
          simp only [Fn2.evalVal, Option.map_eq_some_iff] at hfn
          obtain ⟨w, _, rfl⟩ := hfn
          exact ⟨w, rfl⟩
      | _ => simp [isModArith64] at ha
    | _ => simp [isModArith64] at ha
  | app3 _ _ _ _ _ _ _ =>
    intro val ha _; simp [isModArith64] at ha

private theorem evalVal_isRange64Head {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {kv0 : ℤ}
    (hkv : env (.iter 0) = some (.int kv0))
    {t : SymTerm} {v : ℤ} (h : isRange64Head t = true)
    (hv : t.evalVal env M0 = some (.int v)) : 0 ≤ v ∧ v < (2 ^ 64 : ℤ) := by
  unfold isRange64Head at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hArith, hHead⟩ := h
  cases t with
  | const z =>
    simp only [decide_eq_true_eq] at hHead
    simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hv; subst hv; exact hHead
  | app2 f a b =>
    cases f with
    | ibin op ty =>
      rcases ty with ⟨bs, w⟩
      cases w with
      | w64 =>
        have hpos : (0 : ℤ) < 2 ^ 64 := by norm_num
        cases op <;> try (simp [isModArith64] at hArith; done)
        all_goals
          simp only [isModArith64, Bool.and_eq_true] at hArith
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hArith.1 hva
          obtain ⟨zb, rfl⟩ := evalVal_isModArith64_int hkv hArith.2 hvb
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_eq_some_iff, Val.int.injEq] at hfn
          obtain ⟨w, ⟨r, _, rfl⟩, rfl⟩ := hfn
          exact ⟨Int.emod_nonneg r (ne_of_gt hpos), Int.emod_lt_of_pos r hpos⟩
      | _ => simp at hHead
    | _ => simp at hHead
  | _ => simp at hHead

private theorem modLinForm64_sound {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {kv0 : ℤ}
    (hkv : env (.iter 0) = some (.int kv0)) :
    ∀ {t : SymTerm} {z : ℤ},
      isModArith64 t = true →
      t.evalVal env M0 = some (.int z) →
      ∃ v, evalSymLin env M0 (modLinForm64 t) = some v ∧
        z % (2 ^ 64 : ℤ) = v % (2 ^ 64 : ℤ) := by
  intro t
  induction t with
  | const c =>
    intro z _ hz
    simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hz; subst hz
    exact ⟨c, by simp [modLinForm64, evalSymLin, evalSymLinGo], rfl⟩
  | var v =>
    intro z _ hz
    exact ⟨z, by simp [modLinForm64, evalSymLin, evalSymLinGo, hz], rfl⟩
  | unknown =>
    intro z hA _; simp [isModArith64] at hA
  | app1 f a iha =>
    intro z hA hz
    cases f with
    | iun op ty =>
      cases op with
      | neg =>
        rcases ty with ⟨bs, w⟩
        cases w with
        | w64 =>
          simp only [isModArith64] at hA
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨va, hva, hfn⟩ := hz
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hA hva
          simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
          subst hfn
          obtain ⟨vaL, hvaL, hmodA⟩ := iha hA hva
          obtain ⟨v, hv, hvEq⟩ := scaleSymLin_sound (-1) (modLinForm64 a) hvaL
          refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
          rw [hvEq, show Width.w64.bits = 64 from rfl, Int.emod_emod,
            show (-za) = -1 * za by ring, Int.mul_emod, hmodA, ← Int.mul_emod]
        | _ => simp [isModArith64] at hA
      | _ => simp [isModArith64] at hA
    | _ => simp [isModArith64] at hA
  | app2 f a b iha ihb =>
    intro z hA hz
    have hAtom : ∃ v, evalSymLin env M0 ([(SymTerm.app2 f a b, 1)], 0) = some v ∧
        z % (2 ^ 64 : ℤ) = v % (2 ^ 64 : ℤ) :=
      ⟨z, by simp [evalSymLin, evalSymLinGo, hz], rfl⟩
    cases f with
    | ibin op ty =>
      rcases ty with ⟨bs, w⟩
      cases w with
      | w64 =>
        cases op with
        | add =>
          simp only [isModArith64, Bool.and_eq_true] at hA
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hz
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hA.1 hva
          obtain ⟨zb, rfl⟩ := evalVal_isModArith64_int hkv hA.2 hvb
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
          subst hfn
          obtain ⟨vA, hvA, hmA⟩ := iha hA.1 hva
          obtain ⟨vB, hvB, hmB⟩ := ihb hA.2 hvb
          obtain ⟨v, hv, hvEq⟩ := addSymLin_sound (modLinForm64 a) (modLinForm64 b) hvA hvB
          refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
          rw [hvEq, show Width.w64.bits = 64 from rfl, Int.emod_emod, Int.add_emod,
            ity_read64_mod_eq bs za, ity_read64_mod_eq bs zb, hmA, hmB, ← Int.add_emod]
        | sub =>
          simp only [isModArith64, Bool.and_eq_true] at hA
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hz
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hA.1 hva
          obtain ⟨zb, rfl⟩ := evalVal_isModArith64_int hkv hA.2 hvb
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
          subst hfn
          obtain ⟨vA, hvA, hmA⟩ := iha hA.1 hva
          obtain ⟨vB, hvB, hmB⟩ := ihb hA.2 hvb
          obtain ⟨vB', hvB', hvB'Eq⟩ := scaleSymLin_sound (-1) (modLinForm64 b) hvB
          obtain ⟨v, hv, hvEq⟩ := addSymLin_sound (modLinForm64 a) (scaleSymLin (-1) (modLinForm64 b)) hvA hvB'
          refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
          rw [hvEq, hvB'Eq, show Width.w64.bits = 64 from rfl, Int.emod_emod, Int.sub_emod,
            ity_read64_mod_eq bs za, ity_read64_mod_eq bs zb, hmA, hmB, ← Int.sub_emod]
          congr 1; ring
        | mulLo =>
          simp only [isModArith64, Bool.and_eq_true] at hA
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hz
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hA.1 hva
          obtain ⟨zb, rfl⟩ := evalVal_isModArith64_int hkv hA.2 hvb
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
          subst hfn
          cases b with
          | const c =>
            simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hvb; subst hvb
            obtain ⟨vA, hvA, hmA⟩ := iha hA.1 hva
            obtain ⟨v, hv, hvEq⟩ := scaleSymLin_sound c (modLinForm64 a) hvA
            refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
            rw [hvEq, show Width.w64.bits = 64 from rfl, Int.emod_emod, Int.mul_emod,
              ity_read64_mod_eq bs za, ity_read64_mod_eq bs c, hmA, ← Int.mul_emod, mul_comm]
          | _ =>
            cases a with
            | const c =>
              simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hva; subst hva
              obtain ⟨vB, hvB, hmB⟩ := ihb hA.2 hvb
              obtain ⟨v, hv, hvEq⟩ := scaleSymLin_sound c (modLinForm64 _) hvB
              refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
              rw [hvEq, show Width.w64.bits = 64 from rfl, Int.emod_emod, Int.mul_emod,
                ity_read64_mod_eq bs c, ity_read64_mod_eq bs zb, hmB, ← Int.mul_emod]
            | _ =>
              simpa [modLinForm64] using hAtom
        | div =>
          simp only [isModArith64, Bool.and_eq_true] at hA
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hz
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hA.1 hva
          obtain ⟨zb, rfl⟩ := evalVal_isModArith64_int hkv hA.2 hvb
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_eq_some_iff, Val.int.injEq] at hfn
          obtain ⟨w, ⟨r, hr, rfl⟩, rfl⟩ := hfn
          cases b with
          | const d =>
            simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hvb; subst hvb
            simp only [modLinForm64]
            split_ifs with hCond
            · simp only [Bool.and_eq_true] at hCond
              obtain ⟨hEmp, hRngA⟩ := hCond
              obtain ⟨vA, hvA, hmA⟩ := iha hA.1 hva
              have hNil : (modLinForm64 a).1 = [] := List.isEmpty_iff.mp hEmp
              have hvAEq : vA = (modLinForm64 a).2 := by
                simp [evalSymLin, hNil, evalSymLinGo] at hvA; omega
              subst hvAEq
              have hZaRng := evalVal_isRange64Head hkv hRngA hva
              have hZaEq : za = (modLinForm64 a).2 % (2 ^ 64 : ℤ) := by
                rw [← hmA, Int.emod_eq_of_lt hZaRng.1 hZaRng.2]
              rw [← hZaEq, hr]
              exact ⟨r % (2 ^ 64 : ℤ), by simp [evalSymLin, evalSymLinGo],
                by rw [show Width.w64.bits = 64 from rfl, Int.emod_emod]⟩
            · exact hAtom
          | _ => simpa [modLinForm64] using hAtom
        | _ => simp [isModArith64] at hA
      | _ => simp [isModArith64] at hA
    | zbin op zt =>
      cases zt with
      | int =>
        cases op with
        | add =>
          simp only [isModArith64, Bool.and_eq_true] at hA
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hz
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hA.1 hva
          obtain ⟨zb, rfl⟩ := evalVal_isModArith64_int hkv hA.2 hvb
          simp only [Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
          subst hfn
          obtain ⟨vA, hvA, hmA⟩ := iha hA.1 hva
          obtain ⟨vB, hvB, hmB⟩ := ihb hA.2 hvb
          obtain ⟨v, hv, hvEq⟩ := addSymLin_sound (modLinForm64 a) (modLinForm64 b) hvA hvB
          refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
          rw [hvEq, Int.add_emod, hmA, hmB, ← Int.add_emod]
        | sub =>
          simp only [isModArith64, Bool.and_eq_true] at hA
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hz
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hA.1 hva
          obtain ⟨zb, rfl⟩ := evalVal_isModArith64_int hkv hA.2 hvb
          simp only [Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
          subst hfn
          obtain ⟨vA, hvA, hmA⟩ := iha hA.1 hva
          obtain ⟨vB, hvB, hmB⟩ := ihb hA.2 hvb
          obtain ⟨vB', hvB', hvB'Eq⟩ := scaleSymLin_sound (-1) (modLinForm64 b) hvB
          obtain ⟨v, hv, hvEq⟩ := addSymLin_sound (modLinForm64 a) (scaleSymLin (-1) (modLinForm64 b)) hvA hvB'
          refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
          rw [hvEq, hvB'Eq, Int.sub_emod, hmA, hmB, ← Int.sub_emod]; congr 1; ring
        | mul =>
          simp only [isModArith64, Bool.and_eq_true] at hA
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hz
          obtain ⟨za, rfl⟩ := evalVal_isModArith64_int hkv hA.1 hva
          obtain ⟨zb, rfl⟩ := evalVal_isModArith64_int hkv hA.2 hvb
          simp only [Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
          subst hfn
          cases b with
          | const c =>
            simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hvb; subst hvb
            obtain ⟨vA, hvA, hmA⟩ := iha hA.1 hva
            obtain ⟨v, hv, hvEq⟩ := scaleSymLin_sound c (modLinForm64 a) hvA
            refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
            rw [hvEq, Int.mul_emod, hmA, ← Int.mul_emod, mul_comm]
          | _ =>
            cases a with
            | const c =>
              simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hva; subst hva
              obtain ⟨vB, hvB, hmB⟩ := ihb hA.2 hvb
              obtain ⟨v, hv, hvEq⟩ := scaleSymLin_sound c (modLinForm64 _) hvB
              refine ⟨v, by simpa [modLinForm64] using hv, ?_⟩
              rw [hvEq, Int.mul_emod, hmB, ← Int.mul_emod]
            | _ => simpa [modLinForm64] using hAtom
        | _ => simp [isModArith64] at hA
      | _ => simp [isModArith64] at hA
    | _ => simp [isModArith64] at hA
  | app3 _ _ _ _ _ _ _ =>
    intro z hA _; simp [isModArith64] at hA

/-- When `evalModConst64 t = some c` and `isRange64Head t = true`,
any `t.evalVal env M0 = some (.int v)` (with `env (.iter 0) = some (.int kv0)`) satisfies `v = c`. -/
theorem evalModConst64_sound {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {kv0 : ℤ}
    (hkv : env (.iter 0) = some (.int kv0))
    {t : SymTerm} {c v : ℤ}
    (hRange : isRange64Head t = true)
    (hc : evalModConst64 t = some c)
    (hv : t.evalVal env M0 = some (.int v)) : v = c := by
  have hArith : isModArith64 t = true := (Bool.and_eq_true _ _ |>.mp hRange).1
  have hRng := evalVal_isRange64Head hkv hRange hv
  dsimp only [evalModConst64] at hc
  split at hc
  · rename_i hEmp
    injection hc with hc; subst hc
    obtain ⟨u, hu, hmod⟩ := modLinForm64_sound hkv hArith hv
    have hNil : (modLinForm64 t).1 = [] := List.isEmpty_iff.mp hEmp
    have huEq : u = (modLinForm64 t).2 := by simp [evalSymLin, hNil, evalSymLinGo] at hu; omega
    subst huEq
    rw [Int.emod_eq_of_lt hRng.1 hRng.2] at hmod
    exact hmod
  · cases hc

/-- Modular-constant-trips helper for `rule_shift_mmaAccFold_dyMag` / `rule_shift_addFold_dyMag` /
`rule_shift_fmaFold_dyMag` when `kInner` and `f.trips = some tr` collapse via `evalModConst64` to
constants `0 ≤ K ≤ N < 2^64` (handles e.g. `trips = (((32 + k*32) - (k*32 + 4)) / 4) + 1 = 8`). -/
theorem hkLe_modconst_trips {envHw0 envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {f : FoldSummary} {K N : Nat} {tArg kInner tr : SymTerm}
    (htrips : f.trips = some tr)
    (hkHead : isRange64Head kInner = true)
    (htrHead : isRange64Head tr = true)
    (hkConst : evalModConst64 kInner = some (K : ℤ))
    (htrConst : evalModConst64 tr = some (N : ℤ))
    (hKN : K ≤ N)
    (hfDepth : 0 < f.depth)
    (hkv0 : ∃ kv0 : ℤ, envHw0 (.iter 0) = some (.int kv0))
    (hOuterH : ∀ i < f.depth, envHw (.iter i) = envHw0 (.iter i)) :
    ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m := by
  obtain ⟨kv0, hkv0⟩ := hkv0
  have hkvHw : envHw (.iter 0) = some (.int kv0) := by rw [hOuterH 0 hfDepth]; exact hkv0
  intro kv hkv
  have hkvEq : kv = (K : ℤ) := evalModConst64_sound hkvHw hkHead hkConst hkv
  subst hkvEq
  refine ⟨Int.natCast_nonneg K, Int.ofNat_le.mpr hKN, fun tv _ q hq m hm => ?_⟩
  rw [htrips] at hm
  simp only [Option.bind_some] at hm
  have hkvAt : envAt envHw0 f.depth tv q (.iter 0) = some (.int kv0) := by
    have hne : f.depth ≠ 0 := Nat.ne_of_gt hfDepth
    simp [envAt, hne.symm, hkv0]
  have hmEq : m = (N : ℤ) := evalModConst64_sound hkvAt htrHead htrConst hm
  omega

/-- Rule: calling a `familyDef` at `kArg = .var (.iter d.depth)` where `envHw (.iter d.depth) = envHw0 (.iter d.depth)`,
exposing `hkvEq : envHw0 (.iter d.depth) = some (.int kv)` to the body proof so nested `depth = d.depth + 1` folds
inside `d.body` satisfy `hOuterH` without requiring `FoldRuns` at arbitrary outer iterations. -/
theorem rule_shift_familyCall_sameIter {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hSameIter : envHw (.iter d.depth) = envHw0 (.iter d.depth))
    {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    (heNn : (e.rel.nonneg && e.abs.nonneg) = true)
    (hmVal : m.valid = true)
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      envHw0 (.iter d.depth) = some (.int kv) →
      ShiftDyHolds S.shiftSites e unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) ∧
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) := by
  simp only [Bool.and_eq_true, MagDyEst.valid] at heNn hmVal
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) = some vE →
      ∃ (tv kv : ℤ) (isv : List ℤ) (hlen : isv.length = d.indices.length)
        (hkv0 : envHw0 (.iter d.depth) = some (.int kv)),
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg).hwVal
          unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hv
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) (t := .var (.iter d.depth)) hsh rfl rfl
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hv
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hv
    | some vt =>
      cases hkE : (SymTerm.var (.iter d.depth)).evalVal envHw M0 with
      | none => simp [htE, hkE] at hv
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [htE, hkE, hiE] at hv
        | some isv =>
          simp only [htE, hkE, hiE, Option.bind_some] at hv
          cases vt <;> try (simp at hv)
          cases vk <;> try (simp at hv)
          rename_i tv kv
          have hlen : isv.length = d.indices.length := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          have hkvHw : envHw (.iter d.depth) = some (.int kv) := by
            simpa [SymTerm.evalVal] using hkE
          have hkv0 : envHw0 (.iter d.depth) = some (.int kv) := by
            rwa [← hSameIter]
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hv
          refine ⟨tv, kv, isv, hlen, hkv0, hv, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hkvHw, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  constructor
  · refine ⟨Dy.nonneg_sound heNn.1, Dy.nonneg_sound heNn.2, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, isv, hlen, hkv0, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv isv hlen hkv0).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨Dy.nonneg_sound hmVal.1.1, Dy.nonneg_sound hmVal.1.2, Dy.nonneg_sound hmVal.2, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, isv, hlen, hkv0, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv isv hlen hkv0).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Helper: inside `envAtIndices envHw0 0 tv kv vs isv`, when `envHw0 (.iter 0) = some (.int kv)`
and every `v ∈ vs` is not `.iter 0` (e.g. `.partIndex _ _`), `env (.iter i) = envHw0 (.iter i)` for `i < 1`. -/
theorem outerH_of_familyDepth0 {envHw0 : Var → Option (Val 𝕜)} {tv kv : ℤ} {vs : List Var} {isv : List ℤ}
    (hvs : vs.all (fun v => v != .iter 0) = true)
    (hkv0 : envHw0 (.iter 0) = some (.int kv)) :
    ∀ i < 1, envAtIndices envHw0 0 tv kv vs isv (.iter i) = envHw0 (.iter i) := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  unfold envAtIndices
  have hlook : (vs.zip isv).lookup (.iter 0) = none := by
    induction vs generalizing isv with
    | nil => rfl
    | cons a as ih =>
      cases isv with
      | nil => rfl
      | cons z zs =>
        simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hvs
        have hne : (Var.iter 0 == a) = false := Bool.eq_false_iff.mpr (fun h => hvs.1 (beq_iff_eq.mp h).symm)
        simp only [List.zip_cons_cons, List.lookup, hne]
        exact ih hvs.2 (isv := zs)
  rw [hlook]
  simp only [envAt, reduceCtorEq, ↓reduceIte, hkv0]

end ModConst64

/-! ## Reflected Table-Driven GEMM/TensorCore DAG Evaluator (`evalGemmTerm`)

For large unrolled scalar writes (e.g. `sm90_fp8_mqa_logits` with 1,500+ DAG nodes per write),
emitting 1,500 `have` tactics causes quadratic Lean frontend elaboration. Instead, we pack the
small set of distinct `DyEst`/`MagDyEst` estimates and transitions into a compact `GemmEvalTable`,
verify the table's numeric rules once via `by decide`, verify each table leaf/def entry once via
the existing `rule_shift_*` lemmas, and replay arbitrary subtrees in O(1) elaboration via
`evalGemmTerm_sound ... (by decide)`. -/

section ReflectedGemmEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Compact rule table for zero-certificate, reflected GEMM/TensorCore replay (`evalGemmTerm`). -/
structure GemmEvalTable where
  dys : List DyEst
  mags : List MagDyEst
  zeroDy : Nat
  zeroMag : Nat
  leafRules : List (Nat × FloatFormat × Numerics.InputRange × Dy × Dy × Nat × Nat)
  rdRules : List (Nat × Nat × Nat × FloatFormat × Nat × Nat)
  famRules : List (Nat × Nat × Nat × Nat × FloatFormat × Nat × Nat)
  fdotFp8Rules : List (Nat × Nat × Nat × Nat × FloatFormat × Nat × Nat × Nat × Nat × Nat)
  mmaFp8Rules : List (FloatFormat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  fbinRules : List (FloatFormat × FBin × Bool × Nat × Nat × Nat × Nat × Nat × Nat)
  ffmaRules : List (FloatFormat × Bool × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat)
  selpRules : List (Nat × Nat × Nat × Nat × Nat × Nat)
  cvtRules : List (FloatFormat × FloatFormat × Nat × Nat × Nat × Nat)

def GemmEvalTable.dyAt (tbl : GemmEvalTable) (i : Nat) : DyEst :=
  tbl.dys.getD i ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩

def GemmEvalTable.magAt (tbl : GemmEvalTable) (i : Nat) : MagDyEst :=
  tbl.mags.getD i ⟨Dy.zero, Dy.zero, Dy.zero⟩

def GemmEvalTable.rulesValid (tbl : GemmEvalTable) : Bool :=
  (tbl.dyAt tbl.zeroDy == ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩) &&
  (tbl.magAt tbl.zeroMag == ⟨Dy.zero, Dy.zero, Dy.zero⟩) &&
  tbl.leafRules.all (fun (_, _, ρ, lo, hi, oD, oM) =>
    (!ρ.negInf && lo.leRat ρ.lo && Dy.ratLe ρ.hi hi) &&
    (tbl.dyAt oD == ⟨Dy.zero, Dy.zero, lo, hi⟩) &&
    checkMagOfDyEst (tbl.dyAt oD) (tbl.magAt oM)) &&
  tbl.mmaFp8Rules.all (fun (fmt, n, eA, eB, mc, mA, mB, oD, oM) =>
    checkMmaAccDyMagFp8 fmt n (tbl.dyAt eA) (tbl.dyAt eB) (tbl.magAt mc) (tbl.magAt mA) (tbl.magAt mB) (tbl.magAt oM) (tbl.dyAt oD)) &&
  tbl.fbinRules.all (fun (F, op, ftz, aD, aM, bD, bM, oD, oM) =>
    checkFbinArith F op ftz false (tbl.dyAt aD) (tbl.dyAt bD) (tbl.dyAt oD) &&
    checkMagFbin F op ftz (tbl.magAt aM) (tbl.magAt bM) (tbl.magAt oM)) &&
  tbl.ffmaRules.all (fun (F, ftz, aD, aM, bD, bM, cD, cM, oD, oM) =>
    checkFfma F ftz false (tbl.dyAt aD) (tbl.dyAt bD) (tbl.dyAt cD) (tbl.dyAt oD) &&
    checkMagFfma F ftz (tbl.magAt aM) (tbl.magAt bM) (tbl.magAt cM) (tbl.magAt oM)) &&
  tbl.selpRules.all (fun (aD, aM, bD, bM, oD, oM) =>
    checkSelpHull (tbl.dyAt aD) (tbl.dyAt bD) (tbl.dyAt oD) &&
    checkMagSelpHull (tbl.magAt aM) (tbl.magAt bM) (tbl.magAt oM)) &&
  tbl.cvtRules.all (fun (dstF, _, aD, aM, oD, oM) =>
    checkCvtFloat dstF (tbl.dyAt aD) (tbl.dyAt oD) &&
    checkMagCvt dstF (tbl.magAt aM) (tbl.magAt oM))

/-- Pure structural evaluator over `SymTerm` returning `(dyIdx, magIdx)` in `tbl`. -/
def evalGemmTerm (tbl : GemmEvalTable) (reads : List ReadSummary) (F : FloatFormat) :
    SymTerm → Option (Nat × Nat)
  | .unknown => some (tbl.zeroDy, tbl.zeroMag)
  | .const 0 =>
    if F == .fp32 || F == .bf16 || F == .fp16 || F == .e4m3fn || F == .e5m2 then
      some (tbl.zeroDy, tbl.zeroMag)
    else none
  | .app1 (.initShared _) _ => some (tbl.zeroDy, tbl.zeroMag)
  | .app1 (.decodeFloat srcF) a =>
    if F == .fp32 && (srcF == .e4m3fn || srcF == .e5m2) then
      evalGemmTerm tbl reads srcF a
    else none
  | .app1 (.cvtData none m (.flt dst) (.flt src) dw sw) a =>
    if dst.fmt == F && !dst.packed && !src.packed && dw == dst.width && sw == src.width &&
       (m == {} || m == { rnd := some .rn }) then
      match evalGemmTerm tbl reads src.fmt a with
      | some (aD, aM) =>
        match tbl.cvtRules.find? (fun (dF, sF, aD', aM', _, _) =>
            dF == F && sF == src.fmt && aD' == aD && aM' == aM) with
        | some (_, _, _, _, oD, oM) => some (oD, oM)
        | none => none
      | none => none
    else none
  | .app3 .selp c a b =>
    if c.noRounding && noExactCallVars c then
      match evalGemmTerm tbl reads F a, evalGemmTerm tbl reads F b with
      | some (aD, aM), some (bD, bM) =>
        match tbl.selpRules.find? (fun (aD', aM', bD', bM', _, _) =>
            aD' == aD && aM' == aM && bD' == bD && bM' == bM) with
        | some (_, _, _, _, oD, oM) => some (oD, oM)
        | none => none
      | _, _ => none
    else none
  | .app2 (.fbin op m ty) a b =>
    if ty.fmt == F && !ty.packed && m.rnd == none && !m.sat &&
       !readsMath (.app2 (.fbin op m ty) a b) then
      match evalGemmTerm tbl reads F a, evalGemmTerm tbl reads F b with
      | some (aD, aM), some (bD, bM) =>
        match tbl.fbinRules.find? (fun (F', op', ftz', aD', aM', bD', bM', _, _) =>
            F' == F && op' == op && ftz' == m.ftz && aD' == aD && aM' == aM && bD' == bD && bM' == bM) with
        | some (_, _, _, _, _, _, _, oD, oM) => some (oD, oM)
        | none => none
      | _, _ => none
    else none
  | .app3 (.ffma m ty) a b c =>
    if ty.fmt == F && !ty.packed && m.rnd == none && !m.sat &&
       !readsMath (.app3 (.ffma m ty) a b c) then
      match evalGemmTerm tbl reads F a, evalGemmTerm tbl reads F b, evalGemmTerm tbl reads F c with
      | some (aD, aM), some (bD, bM), some (cD, cM) =>
        match tbl.ffmaRules.find? (fun (F', ftz', aD', aM', bD', bM', cD', cM', _, _) =>
            F' == F && ftz' == m.ftz && aD' == aD && aM' == aM && bD' == bD && bM' == bM && cD' == cD && cM' == cM) with
        | some (_, _, _, _, _, _, _, _, oD, oM) => some (oD, oM)
        | none => none
      | _, _, _ => none
    else none
  | .app2 (.readOf g s p) tArg kArg =>
    if tArg.noRounding && noExactCallVars tArg && kArg.noRounding && noExactCallVars kArg then
      match tbl.rdRules.find? (fun (g', s', p', F', _, _) =>
          g' == g && s' == s && p' == p && F' == F) with
      | some (_, _, _, _, oD, oM) => some (oD, oM)
      | none => none
    else none
  | .app3 (.familyReadOf g s p) tArg kArg iArg =>
    if tArg.noRounding && noExactCallVars tArg && kArg.noRounding && noExactCallVars kArg &&
       iArg.noRounding && noExactCallVars iArg then
      match idxListLen iArg with
      | some len =>
        match tbl.famRules.find? (fun (g', s', p', len', F', _, _) =>
            g' == g && s' == s && p' == p && len' == len && F' == F) with
        | some (_, _, _, _, _, oD, oM) => some (oD, oM)
        | none => none
      | none => none
    else none
  | .app2 .mmaAcc c (.app3 (.familyReadOf g s p) tArg kArg iArg) =>
    if F == .fp32 && tArg.noRounding && noExactCallVars tArg &&
       kArg.noRounding && noExactCallVars kArg &&
       iArg.noRounding && noExactCallVars iArg then
      match evalGemmTerm tbl reads .fp32 c, idxListLen iArg with
      | some (_, cM), some len =>
        match tbl.fdotFp8Rules.find? (fun (g', s', p', len', _, _, _, _, _, _) =>
            g' == g && s' == s && p' == p && len' == len) with
        | some (_, _, _, _, fmt, n, eA, eB, mA, mB) =>
          match tbl.mmaFp8Rules.find? (fun (fmt', n', eA', eB', mc', mA', mB', _, _) =>
              fmt' == fmt && n' == n && eA' == eA && eB' == eB && mc' == cM && mA' == mA && mB' == mB) with
          | some (_, _, _, _, _, _, _, oD, oM) => some (oD, oM)
          | none => none
        | none => none
      | _, _ => none
    else none
  | t =>
    if t.noRounding && noExactCallVars t then
      match reads.find? (fun r => (readElements r).any (symTermEq · t)) with
      | some r =>
        match tbl.leafRules.find? (fun (v, F', _, _, _, _, _) => v == r.view && F' == F) with
        | some (_, _, _, _, _, oD, oM) => some (oD, oM)
        | none => none
      | none => none
    else none

/-- Every `leafRules` entry in `tbl` agrees with `S.inputRange`. -/
def GemmEvalLeafOk (S : KernelNumericsSummary) (tbl : GemmEvalTable) : Prop :=
  ∀ e ∈ tbl.leafRules, S.inputRange e.2.1 e.1 = some e.2.2.1

/-- Every `rdRules` entry in `tbl` holds for all exact call arguments. -/
def GemmEvalRdOk (S : KernelNumericsSummary) (tbl : GemmEvalTable)
    (unspecified : Unspecified 𝕜) (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  ∀ e ∈ tbl.rdRules, ∀ tArg kArg : SymTerm,
    tArg.noRounding = true → noExactCallVars tArg = true →
    kArg.noRounding = true → noExactCallVars kArg = true →
    ShiftDyHolds S.shiftSites (tbl.dyAt e.2.2.2.2.1) unspecified envS envHw M0 e.2.2.2.1
      (.app2 (.readOf e.1 e.2.1 e.2.2.1) tArg kArg) ∧
    ShiftMagHolds S.shiftSites (tbl.magAt e.2.2.2.2.2) unspecified envS envHw M0 e.2.2.2.1
      (.app2 (.readOf e.1 e.2.1 e.2.2.1) tArg kArg)

/-- Every `famRules` entry in `tbl` holds for all exact call arguments. -/
def GemmEvalFamOk (S : KernelNumericsSummary) (tbl : GemmEvalTable)
    (unspecified : Unspecified 𝕜) (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  ∀ e ∈ tbl.famRules, ∀ tArg kArg iArg : SymTerm,
    tArg.noRounding = true → noExactCallVars tArg = true →
    kArg.noRounding = true → noExactCallVars kArg = true →
    iArg.noRounding = true → noExactCallVars iArg = true →
    idxListLen iArg = some e.2.2.2.1 →
    ShiftDyHolds S.shiftSites (tbl.dyAt e.2.2.2.2.2.1) unspecified envS envHw M0 e.2.2.2.2.1
      (.app3 (.familyReadOf e.1 e.2.1 e.2.2.1) tArg kArg iArg) ∧
    ShiftMagHolds S.shiftSites (tbl.magAt e.2.2.2.2.2.2) unspecified envS envHw M0 e.2.2.2.2.1
      (.app3 (.familyReadOf e.1 e.2.1 e.2.2.1) tArg kArg iArg)

/-- Every `fdotFp8Rules` entry in `tbl` satisfies `UniformDotDyMagHoldsFp8`. -/
def GemmEvalDotFp8Ok (S : KernelNumericsSummary) (tbl : GemmEvalTable)
    (unspecified : Unspecified 𝕜) (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  ∀ e ∈ tbl.fdotFp8Rules, ∀ tArg kArg iArg : SymTerm,
    tArg.noRounding = true → noExactCallVars tArg = true →
    kArg.noRounding = true → noExactCallVars kArg = true →
    iArg.noRounding = true → noExactCallVars iArg = true →
    idxListLen iArg = some e.2.2.2.1 →
    UniformDotDyMagHoldsFp8 S.shiftSites e.2.2.2.2.1 e.2.2.2.2.2.1
      (tbl.dyAt e.2.2.2.2.2.2.1) (tbl.dyAt e.2.2.2.2.2.2.2.1)
      (tbl.magAt e.2.2.2.2.2.2.2.2.1) (tbl.magAt e.2.2.2.2.2.2.2.2.2)
      unspecified envS envHw M0 (.app3 (.familyReadOf e.1 e.2.1 e.2.2.1) tArg kArg iArg)

theorem listAll_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => nomatch h

theorem listAll_cons {α : Type} {P : α → Prop} {a : α} {as : List α}
    (ha : P a) (has : ∀ x ∈ as, P x) : ∀ x ∈ a :: as, P x :=
  fun _ h => match List.mem_cons.mp h with | Or.inl rfl => ha | Or.inr h' => has _ h'

private theorem evalGemmLeaf_sound {S : KernelNumericsSummary} {tbl : GemmEvalTable}
    {reads : List ReadSummary} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0)
    (hsh : EnvShiftAgree envS envHw)
    (hLeafOk : GemmEvalLeafOk S tbl)
    (hLeafVal : tbl.leafRules.all (fun (_, _, ρ, lo, hi, oD, oM) =>
      (!ρ.negInf && lo.leRat ρ.lo && Dy.ratLe ρ.hi hi) &&
      (tbl.dyAt oD == ⟨Dy.zero, Dy.zero, lo, hi⟩) &&
      checkMagOfDyEst (tbl.dyAt oD) (tbl.magAt oM)) = true)
    {F : FloatFormat} {t : SymTerm} {dIdx mIdx : Nat}
    (hleaf : (if t.noRounding && noExactCallVars t then
      match reads.find? (fun r => (readElements r).any (symTermEq · t)) with
      | some r =>
        match tbl.leafRules.find? (fun (v, F', _, _, _, _, _) => v == r.view && F' == F) with
        | some (_, _, _, _, _, oD, oM) => some (oD, oM)
        | none => none
      | none => none
    else none) = some (dIdx, mIdx)) :
    ShiftDyHolds S.shiftSites (tbl.dyAt dIdx) unspecified envS envHw M0 F t ∧
    ShiftMagHolds S.shiftSites (tbl.magAt mIdx) unspecified envS envHw M0 F t := by
  split at hleaf
  · rename_i hse
    simp only [Bool.and_eq_true] at hse
    cases hrf : reads.find? (fun r => (readElements r).any (symTermEq · t)) with
    | none => simp [hrf] at hleaf
    | some r =>
      simp only [hrf] at hleaf
      have hrMem : r ∈ reads := List.mem_of_find?_eq_some hrf
      have hrPred := List.find?_some hrf
      rw [List.any_eq_true] at hrPred
      obtain ⟨t', ht'Mem, ht'Eq⟩ := hrPred
      have htEq : t' = t := symTermEq_eq ht'Eq
      subst htEq
      cases hlf : tbl.leafRules.find? (fun (v, F', _, _, _, _, _) => v == r.view && F' == F) with
      | none => simp [hlf] at hleaf
      | some entry =>
        obtain ⟨v, F', ρ, lo, hi, oD, oM⟩ := entry
        simp only [hlf, Option.some.injEq, Prod.mk.injEq] at hleaf
        obtain ⟨rfl, rfl⟩ := hleaf
        have heMem : (v, F', ρ, lo, hi, oD, oM) ∈ tbl.leafRules := List.mem_of_find?_eq_some hlf
        have hePred := List.find?_some hlf
        simp only [Bool.and_eq_true, beq_iff_eq] at hePred
        obtain ⟨hvEq, hFEq⟩ := hePred
        have hρ : S.inputRange F' r.view = some ρ := by rw [← hvEq]; exact hLeafOk _ heMem
        have hv := List.all_eq_true.mp hLeafVal _ heMem
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨⟨hrng, hdyEq⟩, hmagChk⟩ := hv
        have hdy : ShiftDyHolds S.shiftSites (tbl.dyAt oD) unspecified envS envHw M0 F t' := by
          rw [hdyEq, ← hFEq]
          exact rule_shift_readLeaf hreads hsh hrMem ht'Mem hρ ⟨hse.1, hse.2⟩ (by simp [hrng])
        exact ⟨hdy, rule_shift_magOfDy hmagChk hdy⟩
  · cases hleaf

/-- Soundness of the reflected table-driven GEMM/TensorCore evaluator (`evalGemmTerm`). -/
theorem evalGemmTerm_sound {S : KernelNumericsSummary} {tbl : GemmEvalTable}
    {reads : List ReadSummary} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (htc : unspecified.TensorCoreModel)
    (hreads : S.ReadsWithinList reads envHw M0)
    (hsh : EnvShiftAgree envS envHw)
    (hValid : tbl.rulesValid = true)
    (hLeafOk : GemmEvalLeafOk S tbl)
    (hRdOk : GemmEvalRdOk S tbl unspecified envS envHw M0)
    (hFamOk : GemmEvalFamOk S tbl unspecified envS envHw M0)
    (hDotOk : GemmEvalDotFp8Ok S tbl unspecified envS envHw M0)
    {F : FloatFormat} {t : SymTerm} {dIdx mIdx : Nat}
    (heval : evalGemmTerm tbl reads F t = some (dIdx, mIdx)) :
    ShiftDyHolds S.shiftSites (tbl.dyAt dIdx) unspecified envS envHw M0 F t ∧
    ShiftMagHolds S.shiftSites (tbl.magAt mIdx) unspecified envS envHw M0 F t := by
  unfold GemmEvalTable.rulesValid at hValid
  simp only [Bool.and_eq_true, beq_iff_eq] at hValid
  obtain ⟨⟨⟨⟨⟨⟨⟨hZeroDy, hZeroMag⟩, hLeafVal⟩, hMmaVal⟩, hFbinVal⟩, hFfmaVal⟩, hSelpVal⟩, hCvtVal⟩ := hValid
  induction t generalizing F dIdx mIdx with
  | unknown =>
    simp only [evalGemmTerm, Option.some.injEq, Prod.mk.injEq] at heval
    obtain ⟨rfl, rfl⟩ := heval
    rw [hZeroDy, hZeroMag]
    exact ⟨rule_shift_opaque rfl (by decide), rule_shift_magOpaque rfl (by decide)⟩
  | var v =>
    unfold evalGemmTerm at heval
    exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
  | const z =>
    cases z with
    | ofNat n =>
      cases n with
      | zero =>
        change evalGemmTerm tbl reads F (.const 0) = some (dIdx, mIdx) at heval
        simp only [evalGemmTerm] at heval
        split at heval
        · rename_i hF
          simp only [Option.some.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          rw [hZeroDy, hZeroMag]
          simp only [Bool.or_eq_true, beq_iff_eq] at hF
          rcases hF with (((rfl | rfl) | rfl) | rfl) | rfl
          · exact rule_shift_zero_dyMag (Or.inl rfl)
          · exact rule_shift_zero_dyMag (Or.inr (Or.inl rfl))
          · exact rule_shift_zero_dyMag (Or.inr (Or.inr rfl))
          · exact rule_shift_zero_dyMag_fp8 (Or.inl rfl)
          · exact rule_shift_zero_dyMag_fp8 (Or.inr rfl)
        · cases heval
      | succ k =>
        unfold evalGemmTerm at heval
        exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
    | negSucc k =>
      unfold evalGemmTerm at heval
      exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
  | app1 fn a iha =>
    cases fn with
    | initShared w =>
      simp only [evalGemmTerm, Option.some.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      rw [hZeroDy, hZeroMag]
      exact ⟨rule_shift_opaque rfl (by decide), rule_shift_magOpaque rfl (by decide)⟩
    | decodeFloat srcF =>
      simp only [evalGemmTerm] at heval
      split at heval
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, _⟩ := hcond
        exact rule_shift_decodeFloat_dyMag (iha heval)
      · cases heval
    | cvtData sat m dstT srcT dw sw =>
      cases sat with
      | some _ =>
        unfold evalGemmTerm at heval
        exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
      | none =>
        cases dstT with
        | int _ =>
          unfold evalGemmTerm at heval
          exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
        | flt dst =>
          cases srcT with
          | int _ =>
            unfold evalGemmTerm at heval
            exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
          | flt src =>
            simp only [evalGemmTerm] at heval
            split at heval
            · rename_i hcond
              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
              obtain ⟨⟨⟨⟨⟨rfl, hdp⟩, hsp⟩, rfl⟩, rfl⟩, hm⟩ := hcond
              cases haE : evalGemmTerm tbl reads src.fmt a with
              | none => simp [haE] at heval
              | some pa =>
                obtain ⟨aD, aM⟩ := pa
                simp only [haE] at heval
                have haH := iha haE
                cases hcf : tbl.cvtRules.find? (fun x =>
                    x.1 == dst.fmt && x.2.1 == src.fmt && x.2.2.1 == aD && x.2.2.2.1 == aM) with
                | none => simp [hcf] at heval
                | some entry =>
                  obtain ⟨dF, sF, aD', aM', oD, oM⟩ := entry
                  simp only [hcf, Option.some.injEq, Prod.mk.injEq] at heval
                  obtain ⟨rfl, rfl⟩ := heval
                  have heMem := List.mem_of_find?_eq_some hcf
                  have hePred := List.find?_some hcf
                  simp only [Bool.and_eq_true, beq_iff_eq] at hePred
                  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hePred
                  have hchk := List.all_eq_true.mp hCvtVal _ heMem
                  simp only [Bool.and_eq_true] at hchk
                  exact ⟨rule_shift_cvtFloat hdp hsp hm hchk.1 haH.1,
                         rule_shift_magCvt hdp hsp hm rfl rfl hchk.2 haH.2⟩
            · cases heval
    | _ =>
      unfold evalGemmTerm at heval
      exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
  | app2 fn a b iha ihb =>
    cases fn with
    | fbin op m ty =>
      simp only [evalGemmTerm] at heval
      split at heval
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨rfl, htp⟩, hrnd⟩, hsat⟩, hnm⟩ := hcond
        cases haE : evalGemmTerm tbl reads ty.fmt a with
        | none => simp [haE] at heval
        | some pa =>
          cases hbE : evalGemmTerm tbl reads ty.fmt b with
          | none => simp [haE, hbE] at heval
          | some pb =>
            obtain ⟨aD, aM⟩ := pa; obtain ⟨bD, bM⟩ := pb
            simp only [haE, hbE] at heval
            have haH := iha haE; have hbH := ihb hbE
            cases hff : tbl.fbinRules.find? (fun x =>
                x.1 == ty.fmt && x.2.1 == op && x.2.2.1 == m.ftz && x.2.2.2.1 == aD && x.2.2.2.2.1 == aM && x.2.2.2.2.2.1 == bD && x.2.2.2.2.2.2.1 == bM) with
            | none => simp [hff] at heval
            | some entry =>
              obtain ⟨F', op', ftz', aD', aM', bD', bM', oD, oM⟩ := entry
              simp only [hff, Option.some.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              have heMem := List.mem_of_find?_eq_some hff
              have hePred := List.find?_some hff
              simp only [Bool.and_eq_true, beq_iff_eq] at hePred
              obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hePred
              have hchk := List.all_eq_true.mp hFbinVal _ heMem
              simp only [Bool.and_eq_true] at hchk
              exact ⟨rule_shift_fbinArith htp hrnd hsat hnm (fun h => absurd h Bool.false_ne_true) hchk.1 haH.1 hbH.1,
                     rule_shift_magFbin htp hsat (Or.inl hrnd) hnm hchk.2 haH.2 hbH.2⟩
      · cases heval
    | readOf g s p =>
      simp only [evalGemmTerm] at heval
      split at heval
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨htNoR, htNe⟩, hkNoR⟩, hkNe⟩ := hcond
        cases hrf : tbl.rdRules.find? (fun x =>
            x.1 == g && x.2.1 == s && x.2.2.1 == p && x.2.2.2.1 == F) with
        | none => simp [hrf] at heval
        | some entry =>
          obtain ⟨g', s', p', F', oD, oM⟩ := entry
          simp only [hrf, Option.some.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          have heMem := List.mem_of_find?_eq_some hrf
          have hePred := List.find?_some hrf
          simp only [Bool.and_eq_true, beq_iff_eq] at hePred
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hePred
          exact hRdOk _ heMem a b htNoR htNe hkNoR hkNe
      · cases heval
    | mmaAcc =>
      cases b with
      | app3 fn3 tArg kArg iArg =>
        cases fn3 with
        | familyReadOf g s p =>
          simp only [evalGemmTerm] at heval
          split at heval
          · rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨⟨⟨rfl, htNoR⟩, htNe⟩, hkNoR⟩, hkNe⟩, hiNoR⟩, hiNe⟩ := hcond
            cases hcE : evalGemmTerm tbl reads .fp32 a with
            | none => simp [hcE] at heval
            | some pc =>
              cases hiL : idxListLen iArg with
              | none => simp [hcE, hiL] at heval
              | some len =>
                obtain ⟨cD, cM⟩ := pc
                simp only [hcE, hiL] at heval
                have hcH := iha hcE
                cases hdf : tbl.fdotFp8Rules.find? (fun x =>
                    x.1 == g && x.2.1 == s && x.2.2.1 == p && x.2.2.2.1 == len) with
                | none => simp [hdf] at heval
                | some dEntry =>
                  obtain ⟨g', s', p', len', fmt, n, eA, eB, mA, mB⟩ := dEntry
                  simp only [hdf] at heval
                  have hdMem := List.mem_of_find?_eq_some hdf
                  have hdPred := List.find?_some hdf
                  simp only [Bool.and_eq_true, beq_iff_eq] at hdPred
                  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hdPred
                  cases hmf : tbl.mmaFp8Rules.find? (fun x =>
                      x.1 == fmt && x.2.1 == n && x.2.2.1 == eA && x.2.2.2.1 == eB && x.2.2.2.2.1 == cM && x.2.2.2.2.2.1 == mA && x.2.2.2.2.2.2.1 == mB) with
                  | none => simp [hmf] at heval
                  | some mEntry =>
                    obtain ⟨fmt', n', eA', eB', mc', mA', mB', oD, oM⟩ := mEntry
                    simp only [hmf, Option.some.injEq, Prod.mk.injEq] at heval
                    obtain ⟨rfl, rfl⟩ := heval
                    have hmMem := List.mem_of_find?_eq_some hmf
                    have hmPred := List.find?_some hmf
                    simp only [Bool.and_eq_true, beq_iff_eq] at hmPred
                    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hmPred
                    have hchk := List.all_eq_true.mp hMmaVal _ hmMem
                    have hdot := hDotOk _ hdMem tArg kArg iArg htNoR htNe hkNoR hkNe hiNoR hiNe hiL
                    exact rule_shift_mmaAcc_dyMag_fp8 htc hchk hcH.2 hdot
          · cases heval
        | _ =>
          unfold evalGemmTerm at heval
          exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
      | _ =>
        unfold evalGemmTerm at heval
        exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
    | _ =>
      unfold evalGemmTerm at heval
      exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval
  | app3 fn a b c iha ihb ihc =>
    cases fn with
    | selp =>
      simp only [evalGemmTerm] at heval
      split at heval
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨hcNoR, hcNe⟩ := hcond
        cases hbE : evalGemmTerm tbl reads F b with
        | none => simp [hbE] at heval
        | some pb =>
          cases hcE : evalGemmTerm tbl reads F c with
          | none => simp [hbE, hcE] at heval
          | some pc =>
            obtain ⟨bD, bM⟩ := pb; obtain ⟨cD, cM⟩ := pc
            simp only [hbE, hcE] at heval
            have hbH := ihb hbE; have hcH := ihc hcE
            cases hsf : tbl.selpRules.find? (fun x =>
                x.1 == bD && x.2.1 == bM && x.2.2.1 == cD && x.2.2.2.1 == cM) with
            | none => simp [hsf] at heval
            | some entry =>
              obtain ⟨aD', aM', bD', bM', oD, oM⟩ := entry
              simp only [hsf, Option.some.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              have heMem := List.mem_of_find?_eq_some hsf
              have hePred := List.find?_some hsf
              simp only [Bool.and_eq_true, beq_iff_eq] at hePred
              obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hePred
              have hchk := List.all_eq_true.mp hSelpVal _ heMem
              simp only [Bool.and_eq_true] at hchk
              exact ⟨rule_shift_selpExact hsh hcNoR hcNe hchk.1 hbH.1 hcH.1,
                     rule_shift_magSelp hsh hcNoR hcNe hchk.2 hbH.2 hcH.2⟩
      · cases heval
    | ffma m ty =>
      simp only [evalGemmTerm] at heval
      split at heval
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨rfl, htp⟩, hrnd⟩, hsat⟩, hnm⟩ := hcond
        cases haE : evalGemmTerm tbl reads ty.fmt a with
        | none => simp [haE] at heval
        | some pa =>
          cases hbE : evalGemmTerm tbl reads ty.fmt b with
          | none => simp [haE, hbE] at heval
          | some pb =>
            cases hcE : evalGemmTerm tbl reads ty.fmt c with
            | none => simp [haE, hbE, hcE] at heval
            | some pc =>
              obtain ⟨aD, aM⟩ := pa; obtain ⟨bD, bM⟩ := pb; obtain ⟨cD, cM⟩ := pc
              simp only [haE, hbE, hcE] at heval
              have haH := iha haE; have hbH := ihb hbE; have hcH := ihc hcE
              cases hff : tbl.ffmaRules.find? (fun x =>
                  x.1 == ty.fmt && x.2.1 == m.ftz && x.2.2.1 == aD && x.2.2.2.1 == aM && x.2.2.2.2.1 == bD && x.2.2.2.2.2.1 == bM && x.2.2.2.2.2.2.1 == cD && x.2.2.2.2.2.2.2.1 == cM) with
              | none => simp [hff] at heval
              | some entry =>
                obtain ⟨F', ftz', aD', aM', bD', bM', cD', cM', oD, oM⟩ := entry
                simp only [hff, Option.some.injEq, Prod.mk.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                have heMem := List.mem_of_find?_eq_some hff
                have hePred := List.find?_some hff
                simp only [Bool.and_eq_true, beq_iff_eq] at hePred
                obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hePred
                have hchk := List.all_eq_true.mp hFfmaVal _ heMem
                simp only [Bool.and_eq_true] at hchk
                exact ⟨rule_shift_ffma htp hrnd hsat hnm (fun h => absurd h Bool.false_ne_true) hchk.1 haH.1 hbH.1 hcH.1,
                       rule_shift_magFfma htp hsat (Or.inl hrnd) hnm hchk.2 haH.2 hbH.2 hcH.2⟩
      · cases heval
    | familyReadOf g s p =>
      simp only [evalGemmTerm] at heval
      split at heval
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨⟨⟨htNoR, htNe⟩, hkNoR⟩, hkNe⟩, hiNoR⟩, hiNe⟩ := hcond
        cases hiL : idxListLen c with
        | none => simp [hiL] at heval
        | some len =>
          simp only [hiL] at heval
          cases hff : tbl.famRules.find? (fun x =>
              x.1 == g && x.2.1 == s && x.2.2.1 == p && x.2.2.2.1 == len && x.2.2.2.2.1 == F) with
          | none => simp [hff] at heval
          | some entry =>
            obtain ⟨g', s', p', len', F', oD, oM⟩ := entry
            simp only [hff, Option.some.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have heMem := List.mem_of_find?_eq_some hff
            have hePred := List.find?_some hff
            simp only [Bool.and_eq_true, beq_iff_eq] at hePred
            obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hePred
            exact hFamOk _ heMem a b c htNoR htNe hkNoR hkNe hiNoR hiNe hiL
      · cases heval
    | _ =>
      unfold evalGemmTerm at heval
      exact evalGemmLeaf_sound hreads hsh hLeafOk hLeafVal heval

end ReflectedGemmEval

end PtxSem.Symbolic.Reconstruct.Numerics.Gemm
