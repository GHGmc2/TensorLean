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

namespace PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound

/-! ## 1. `ShiftMagHolds` Algebra & Structural Rules -/

section ShiftMagRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Rule: weaken a `ShiftDyHolds` estimate (`DyEst.leWeaken`). -/
theorem rule_shift_dyWeaken {sites : List Nat} {src dst : DyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (hchk : src.leWeaken dst = true)
    (h : ShiftDyHolds sites src unspecified envS envHw M0 F t) :
    ShiftDyHolds sites dst unspecified envS envHw M0 F t := by
  simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hr0, ha0⟩, hrLe⟩, haLe⟩, hloLe⟩, hhiLe⟩ := hchk
  refine ⟨Dy.nonneg_sound hr0, Dy.nonneg_sound ha0, fun vE hvE => ?_⟩
  obtain ⟨ex, hw, vH, hhw, hofE, hofH, hlo, hhi, herr⟩ := h.2.2 vE hvE
  have h1 := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hrLe) (abs_nonneg ex)
  have h2 := Dy.le_sound (𝕜 := 𝕜) haLe
  exact ⟨ex, hw, vH, hhw, hofE, hofH, (Dy.le_sound hloLe).trans hlo, hhi.trans (Dy.le_sound hhiLe), by linarith⟩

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
    (hty : ty.packed = false) (hrnd : m.rnd = none) (hsat : m.sat = false)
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
      ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]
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
      ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]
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
      ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]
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
      ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]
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
      ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]

/-- Rule: `fma.rn{.ftz}` for `ShiftMagHolds`. -/
theorem rule_shift_magFfma {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {ty : FTy} {a b c : SymTerm} {ma mb mc out : MagDyEst}
    (hty : ty.packed = false) (hrnd : m.rnd = none) (hsat : m.sat = false)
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
    FP.fma, FP.mul, FP.add, hsat, Bool.false_eq_true, ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]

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
        cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hvE)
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
        cases vt <;> try (simp at hvE)
        cases vk <;> try (simp at hvE)
        cases vn <;> try (simp at hvE)
        rename_i tv kv nv
        rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl, hshRuns.2.2.1 d hd tv kv nv] at hvE
        obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv nv).2.2.2 vE hvE
        refine ⟨ex, hw, M, vH, ?_, rest⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
          Option.bind_eq_bind, Option.bind_some]
        rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl, (hruns.2.2.2.1 d hd tv kv nv).2, hhw]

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

/-- Decidable check that every finite exact and hardware value within `e` is a positive normal
FP32 number (`≥ 2^-126`), so multiplying `-∞` by it yields `-∞` in both exact and hardware readings. -/
def checkPosNormal (e : DyEst) : Bool :=
  e.valid && (Dy.pow2 (-126)).le e.lo &&
  (((e.rel.mul e.size).add e.abs).add (Dy.pow2 (-126))).le e.lo

private theorem posNormal_bounds {e : DyEst} {xE xH : ℝ}
    (hchk : checkPosNormal e = true)
    (hLo : (e.lo.toField : ℝ) ≤ xE) (hHi : xE ≤ e.hi.toField)
    (hErr : |xH - xE| ≤ e.rel.toField * |xE| + e.abs.toField) :
    (2 : ℝ) ^ (-126 : ℤ) ≤ xE ∧ (2 : ℝ) ^ (-126 : ℤ) ≤ xH := by
  simp only [checkPosNormal, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hRel0, _⟩, _⟩, hLoGe⟩, hMarg⟩ := hchk
  have hRel0' : (0 : ℝ) ≤ e.rel.toField := Dy.nonneg_sound hRel0
  have hLoGe' : (2 : ℝ) ^ (-126 : ℤ) ≤ e.lo.toField := by
    simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hLoGe
  have hxE : (2 : ℝ) ^ (-126 : ℤ) ≤ xE := hLoGe'.trans hLo
  have hxAbs : |xE| ≤ e.size.toField := by
    simp only [DyEst.size, Dy.toField_max, Dy.toField_abs]
    rw [abs_le]
    constructor
    · have := neg_le_abs (e.lo.toField : ℝ); linarith [le_max_left |(e.lo.toField : ℝ)| |(e.hi.toField : ℝ)|]
    · have := le_abs_self (e.hi.toField : ℝ); linarith [le_max_right |(e.lo.toField : ℝ)| |(e.hi.toField : ℝ)|]
  have hMarg' : e.rel.toField * e.size.toField + e.abs.toField + (2 : ℝ) ^ (-126 : ℤ) ≤ e.lo.toField := by
    simpa [Dy.toField_add, Dy.toField_mul, Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hMarg
  have hDiff : |xH - xE| ≤ e.rel.toField * e.size.toField + e.abs.toField := by
    have hm := mul_le_mul_of_nonneg_left hxAbs hRel0'
    linarith
  have hNeg : -(xH - xE) ≤ |xH - xE| := neg_le_abs _
  exact ⟨hxE, by linarith⟩

private theorem checkFbinArith_out_nonneg {op : FBin} {ftz : Bool} {eA eB eOut : DyEst}
    (hchk : checkFbinArith .fp32 op ftz false eA eB eOut = true) :
    (0 : ℝ) ≤ eOut.rel.toField ∧ (0 : ℝ) ≤ eOut.abs.toField := by
  unfold checkFbinArith at hchk; dsimp only at hchk
  cases hp : propagateArithDy op false (eA.flush .fp32 ftz) (eB.flush .fp32 ftz) with
  | none => simp [hp] at hchk
  | some q =>
    obtain ⟨rel, abs, lo, hi⟩ := q; rw [hp] at hchk
    unfold checkFit at hchk; dsimp only at hchk
    split_ifs at hchk <;> simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk <;>
      exact ⟨Dy.nonneg_sound (by tauto), Dy.nonneg_sound (by tauto)⟩

private theorem flushIn_posNormal (ftz : Bool) {x : ℝ} (hx : (2 : ℝ) ^ (-126 : ℤ) ≤ x) :
    FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } (x : ExtReal ℝ) = (x : ExtReal ℝ) := by
  rw [flushIn_coe]; congr 1; unfold flushVal
  cases ftz with
  | false => rfl
  | true =>
    have hpos : (0 : ℝ) < x := lt_of_lt_of_le (zpow_pos (by norm_num) _) hx
    have hge : (2 : ℝ) ^ FloatFormat.fp32.emin ≤ |x| := by rw [abs_of_pos hpos]; exact hx
    simp [FTy.fmt, not_lt.mpr hge]

private theorem hwEvalWithInf_mul_posTop {unspecified : Unspecified ℝ}
    {env : Var → Option (Val ℝ)} {M0 : Mem ℝ} {ftz : Bool}
    {vFin vTop : Val ℝ} {x : ℝ}
    (hxGe : (2 : ℝ) ^ (-126 : ℤ) ≤ x)
    (hofFin : FP.ofVal .fp32 vFin = some (x : ExtReal ℝ))
    (hofTop : FP.ofVal .fp32 vTop = some ⊤) :
    (Fn2.fbin .mul { ftz := ftz } .f32).hwEvalWithInf unspecified env M0 vFin vTop = some (.int 2139095040) ∧
    (Fn2.fbin .mul { ftz := ftz } .f32).hwEvalWithInf unspecified env M0 vTop vFin = some (.int 2139095040) := by
  have hxPos : (0 : ℝ) < x := lt_of_lt_of_le (zpow_pos (by norm_num) _) hxGe
  have hflTop : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊤ = ⊤ := by cases ftz <;> rfl
  have hMulTopL : FP.bin .mul (x : ExtReal ℝ) ⊤ = some ⊤ := by
    simp [FP.bin, FP.mul, hxPos.ne', hxPos, FP.inf]
  have hMulTopR : FP.bin .mul ⊤ (x : ExtReal ℝ) = some ⊤ := by
    simp [FP.bin, FP.mul, hxPos.ne', hxPos, FP.inf]
  have hFitTop : hwFit (𝕜 := ℝ) .f32 { ftz := ftz } ⊤ = none := by
    simp [hwFit, FP.fit, FTy.fmt]
  have hPosCode : posInfCode .fp32 = some 2139095040 := by decide
  have hNotPosInf : isPosInf .fp32 vFin = false := by
    cases hpi : isPosInf .fp32 vFin with
    | false => rfl
    | true =>
      cases vFin with
      | int z =>
        simp only [isPosInf, hPosCode, beq_iff_eq, Option.some.injEq] at hpi
        have hTop' : FP.ofVal (𝕜 := ℝ) .fp32 (.int z) = some ⊤ := by
          have hPosNeNeg : FP.posInf .fp32 ≠ FP.negInf .fp32 := by decide
          have hPosEq : (2139095040 : ℤ) = ↑(FP.posInf .fp32) := by decide
          have hIeee : FloatFormat.fp32.nonFinite = NonFinite.ieee := rfl
          simp [FP.ofVal, FP.ofBits, ← hpi, hPosEq, hPosNeNeg, hIeee]
        rw [hTop'] at hofFin; cases hofFin
      | _ => simp [isPosInf] at hpi
  have hScFin : hwScalar (𝕜 := ℝ) .f32 { ftz := ftz } vFin = some (.val (x : ExtReal ℝ)) := by
    simp [hwScalar, FTy.packed, FTy.fmt, hNotPosInf, FP.scalar, hofFin, flushIn_posNormal ftz hxGe]
  have hScTop : hwScalar (𝕜 := ℝ) .f32 { ftz := ftz } vTop = some .posInf ∨
      hwScalar (𝕜 := ℝ) .f32 { ftz := ftz } vTop = some (.val ⊤) := by
    cases hpi : isPosInf .fp32 vTop with
    | true => exact Or.inl (by simp [hwScalar, FTy.packed, FTy.fmt, hpi])
    | false => exact Or.inr (by simp [hwScalar, FTy.packed, FTy.fmt, hpi, FP.scalar, hofTop, hflTop])
  have hResTop : hwResult (𝕜 := ℝ) .f32 { ftz := ftz } .posInf = some (.int 2139095040) := by
    simp [hwResult, FTy.fmt, hPosCode]
  have hResValTop : hwResult (𝕜 := ℝ) .f32 { ftz := ftz } (.val ⊤) = some (.int 2139095040) := by
    simp [hwResult, FP.fit, FTy.fmt, hPosCode]
  have hHwNoneL : (Fn2.fbin .mul { ftz := ftz } .f32).hwEval unspecified env M0 vFin vTop = none := by
    simp only [Fn2.hwEval, FBin.fixed, Bool.false_eq_true, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofFin, elem_of_ofVal (ty := .f32) rfl hofTop,
      Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
      flushIn_posNormal ftz hxGe, hflTop, hMulTopL, hFitTop, Option.map_none]
  have hHwNoneR : (Fn2.fbin .mul { ftz := ftz } .f32).hwEval unspecified env M0 vTop vFin = none := by
    simp only [Fn2.hwEval, FBin.fixed, Bool.false_eq_true, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofFin, elem_of_ofVal (ty := .f32) rfl hofTop,
      Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
      flushIn_posNormal ftz hxGe, hflTop, hMulTopR, hFitTop, Option.map_none]
  constructor
  · simp only [Fn2.hwEvalWithInf, hHwNoneL, Option.orElse_none, Fn2.hwBeyond, FTy.packed,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, hScFin, Option.bind_some]
    rcases hScTop with hT | hT <;> rw [hT]
    · simp [HwFloat.bin, hxPos, FBin.fixed, hResTop]
    · simp [hMulTopL, FBin.fixed, hResValTop]
  · simp only [Fn2.hwEvalWithInf, hHwNoneR, Option.orElse_none, Fn2.hwBeyond, FTy.packed,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, hScFin, Option.bind_some]
    rcases hScTop with hT | hT <;> rw [hT]
    · simp [HwFloat.bin, hxPos, FBin.fixed, hResTop]
    · simp [hMulTopR, FBin.fixed, hResValTop]

/-- Rule: `mul{.ftz}.f32` of a positive normal finite left operand (`ShiftDyHolds`) and a
`±∞`-or-finite right operand (`ShiftInfHolds`). -/
theorem rule_shift_infFbinMulPosLeft {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {ftz : Bool} {a b : SymTerm} {eA eB eOut : DyEst} {negInf posInf : Bool}
    (hnm : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) a b) = false)
    (hpos : checkPosNormal eA = true)
    (hchk : checkFbinArith .fp32 .mul ftz false eA eB eOut = true)
    (ha : ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 a)
    (hb : ShiftInfHolds sites ⟨some eB, negInf, posInf⟩ unspecified envS envHw M0 .fp32 b) :
    ShiftInfHolds sites ⟨some eOut, negInf, posInf⟩ unspecified envS envHw M0 .fp32
      (.app2 (.fbin .mul { ftz := ftz } .f32) a b) := by
  have hOutNn := checkFbinArith_out_nonneg hchk
  refine ⟨fun e' he' => by injection he' with h; subst h; exact hOutNn, fun vE hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some hnm hv
  obtain ⟨xE, xH, vaH, haHw, hofAE, hofAH, hxLo, hxHi, hxErr⟩ := ha.2.2 va hva
  obtain ⟨vbH, hbHw, hcase⟩ := hb.2 vb hvb
  have ⟨hxEGe, hxHGe⟩ := posNormal_bounds hpos hxLo hxHi hxErr
  have hxEPos : (0 : ℝ) < xE := lt_of_lt_of_le (zpow_pos (by norm_num) _) hxEGe
  have hxHPos : (0 : ℝ) < xH := lt_of_lt_of_le (zpow_pos (by norm_num) _) hxHGe
  rcases hcase with ⟨hneg, hofBE, hofBH⟩ | ⟨hposF, hofBE, hofBH⟩ | ⟨e', he', yE, yH, hofBE, hofBH, hyLo, hyHi, hyErr⟩
  · -- `x * (-∞) = -∞` in both readings
    have hft : (false == true) = false := rfl
    have hbotEq : FP.inf (𝕜 := ℝ) false = ⊥ := rfl
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vb,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAE,
        elem_of_ofVal (ty := .f32) rfl hofBE] at hf
    simp only [Option.bind_some, FP.bin, FP.mul, hxEPos.ne', hxEPos, ↓reduceIte, decide_true,
      hft, Option.map_some, Option.some.injEq] at hf
    rw [hbotEq] at hf; subst hf
    refine ⟨.num .fp32 ⊥, ?_, Or.inl ⟨hneg, by simp [FP.ofVal, FTy.fmt], by simp [FP.ofVal]⟩⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    have hflBot : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ := by cases ftz <;> rfl
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofBH,
      Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
      flushIn_posNormal ftz hxHGe, hflBot]
    simp only [FP.bin, FP.mul, hxHPos.ne', hxHPos, ↓reduceIte, decide_true, hft, Option.bind_some]
    rw [hbotEq]; simp [hwFit, FP.fit, FTy.fmt]
  · -- `x * (+∞) = +∞` in both readings
    have hMulTop : ∀ c : ℝ, 0 < c → FP.bin .mul (c : ExtReal ℝ) ⊤ = some ⊤ := fun c hc => by
      simp [FP.bin, FP.mul, hc.ne', hc, FP.inf]
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vb,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAE,
        elem_of_ofVal (ty := .f32) rfl hofBE, Option.bind_some, Option.bind_some,
        hMulTop xE hxEPos, Option.map_some, Option.some.injEq] at hf
    subst hf
    refine ⟨.int 2139095040, ?_, Or.inr (Or.inl ⟨hposF, by simp [FP.ofVal, FTy.fmt], ofVal_fp32_posInf⟩)⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    exact (hwEvalWithInf_mul_posTop hxHGe hofAH hofBH).1
  · injection he' with heq; subst heq
    have hbNn := hb.1 eB rfl
    have hbDy : ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 b :=
      ⟨hbNn.1, hbNn.2, fun v' hv' => by
        rw [hvb] at hv'; injection hv' with h; subst h
        exact ⟨yE, yH, vbH, hbHw, hofBE, hofBH, hyLo, hyHi, hyErr⟩⟩
    obtain ⟨z, rHw, vH, hHw, hofE, hofH, hoLo, hoHi, hoE⟩ :=
      (rule_shift_fbinArith (ty := .f32) rfl rfl rfl hnm (fun h => by cases h) hchk ha hbDy).2.2 vE hv
    exact ⟨vH, hHw, Or.inr (Or.inr ⟨eOut, rfl, z, rHw, hofE, hofH, hoLo, hoHi, hoE⟩)⟩

/-- Rule: `mul{.ftz}.f32` of a `±∞`-or-finite left operand (`ShiftInfHolds`)
and a positive normal finite right operand (`ShiftDyHolds`). -/
theorem rule_shift_infFbinMulPosRight {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {ftz : Bool} {a b : SymTerm} {eA eB eOut : DyEst} {negInf posInf : Bool}
    (hnm : readsMath (.app2 (.fbin .mul { ftz := ftz } .f32) a b) = false)
    (hpos : checkPosNormal eB = true)
    (hchk : checkFbinArith .fp32 .mul ftz false eA eB eOut = true)
    (ha : ShiftInfHolds sites ⟨some eA, negInf, posInf⟩ unspecified envS envHw M0 .fp32 a)
    (hb : ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 b) :
    ShiftInfHolds sites ⟨some eOut, negInf, posInf⟩ unspecified envS envHw M0 .fp32
      (.app2 (.fbin .mul { ftz := ftz } .f32) a b) := by
  have hOutNn := checkFbinArith_out_nonneg hchk
  refine ⟨fun e' he' => by injection he' with h; subst h; exact hOutNn, fun vE hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some hnm hv
  obtain ⟨vaH, haHw, hcase⟩ := ha.2 va hva
  obtain ⟨yE, yH, vbH, hbHw, hofBE, hofBH, hyLo, hyHi, hyErr⟩ := hb.2.2 vb hvb
  have ⟨hyEGe, hyHGe⟩ := posNormal_bounds hpos hyLo hyHi hyErr
  have hyEPos : (0 : ℝ) < yE := lt_of_lt_of_le (zpow_pos (by norm_num) _) hyEGe
  have hyHPos : (0 : ℝ) < yH := lt_of_lt_of_le (zpow_pos (by norm_num) _) hyHGe
  rcases hcase with ⟨hneg, hofAE, hofAH⟩ | ⟨hposF, hofAE, hofAH⟩ | ⟨e', he', xE, xH, hofAE, hofAH, hxLo, hxHi, hxErr⟩
  · have hft : (false == true) = false := rfl
    have hbotEq : FP.inf (𝕜 := ℝ) false = ⊥ := rfl
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vb,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAE,
        elem_of_ofVal (ty := .f32) rfl hofBE] at hf
    simp only [Option.bind_some, FP.bin, FP.mul, hyEPos.ne', hyEPos, ↓reduceIte, decide_true,
      hft, Option.map_some, Option.some.injEq] at hf
    rw [hbotEq] at hf; subst hf
    refine ⟨.num .fp32 ⊥, ?_, Or.inl ⟨hneg, by simp [FP.ofVal, FTy.fmt], by simp [FP.ofVal]⟩⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    have hflBot : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ := by cases ftz <;> rfl
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofBH,
      Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
      flushIn_posNormal ftz hyHGe, hflBot]
    simp only [FP.bin, FP.mul, hyHPos.ne', hyHPos, ↓reduceIte, decide_true, hft, Option.bind_some]
    rw [hbotEq]; simp [hwFit, FP.fit, FTy.fmt]
  · have hMulTop : ∀ c : ℝ, 0 < c → FP.bin .mul ⊤ (c : ExtReal ℝ) = some ⊤ := fun c hc => by
      simp [FP.bin, FP.mul, hc.ne', hc, FP.inf]
    rw [evalVal_fbin_exact envS M0 .mul { ftz := ftz } rfl .f32 va vb,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAE,
        elem_of_ofVal (ty := .f32) rfl hofBE, Option.bind_some, Option.bind_some,
        hMulTop yE hyEPos, Option.map_some, Option.some.injEq] at hf
    subst hf
    refine ⟨.int 2139095040, ?_, Or.inr (Or.inl ⟨hposF, by simp [FP.ofVal, FTy.fmt], ofVal_fp32_posInf⟩)⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    exact (hwEvalWithInf_mul_posTop hyHGe hofBH hofAH).2
  · injection he' with heq; subst heq
    have haNn := ha.1 eA rfl
    have haDy : ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 a :=
      ⟨haNn.1, haNn.2, fun v' hv' => by
        rw [hva] at hv'; injection hv' with h; subst h
        exact ⟨xE, xH, vaH, haHw, hofAE, hofAH, hxLo, hxHi, hxErr⟩⟩
    obtain ⟨z, rHw, vH, hHw, hofE, hofH, hoLo, hoHi, hoE⟩ :=
      (rule_shift_fbinArith (ty := .f32) rfl rfl rfl hnm (fun h => by cases h) hchk haDy hb).2.2 vE hv
    exact ⟨vH, hHw, Or.inr (Or.inr ⟨eOut, rfl, z, rHw, hofE, hofH, hoLo, hoHi, hoE⟩)⟩

/-- Rule: `add`/`sub` (`{.ftz}.f32`) of a `-∞`-or-finite left operand (`ShiftInfHolds` with
`posInf = false`) and a finite right operand (`ShiftDyHolds`). -/
theorem rule_shift_infFbinAddSubLeft {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {op : FBin} {ftz : Bool} {a b : SymTerm} {eA eB eOut : DyEst} {negInf : Bool}
    (hop : op = .add ∨ op = .sub)
    (hnm : readsMath (.app2 (.fbin op { ftz := ftz } .f32) a b) = false)
    (hchk : checkFbinArith .fp32 op ftz false eA eB eOut = true)
    (ha : ShiftInfHolds sites ⟨some eA, negInf, false⟩ unspecified envS envHw M0 .fp32 a)
    (hb : ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 b) :
    ShiftInfHolds sites ⟨some eOut, negInf, false⟩ unspecified envS envHw M0 .fp32
      (.app2 (.fbin op { ftz := ftz } .f32) a b) := by
  have hFixed : op.fixed { ftz := ftz } = true := by rcases hop with rfl | rfl <;> rfl
  have hOutNn := checkFbinArith_out_nonneg hchk
  refine ⟨fun e' he' => by injection he' with h; subst h; exact hOutNn, fun vE hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some hnm hv
  obtain ⟨vaH, haHw, hcase⟩ := ha.2 va hva
  obtain ⟨yE, yH, vbH, hbHw, hofBE, hofBH, hyLo, hyHi, hyErr⟩ := hb.2.2 vb hvb
  rcases hcase with ⟨hneg, hofAE, hofAH⟩ | ⟨hposF, _, _⟩ | ⟨e', he', xE, xH, hofAE, hofAH, hxLo, hxHi, hxErr⟩
  · have hBinBot : ∀ y : ℝ, FP.bin op ⊥ (y : ExtReal ℝ) = some ⊥ := fun y => by
      rcases hop with rfl | rfl <;> rfl
    rw [evalVal_fbin_exact envS M0 op { ftz := ftz } rfl .f32 va vb,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAE,
        elem_of_ofVal (ty := .f32) rfl hofBE, Option.bind_some, Option.bind_some,
        hBinBot yE, Option.map_some, Option.some.injEq] at hf
    subst hf
    refine ⟨.num .fp32 ⊥, ?_, Or.inl ⟨hneg, by simp [FP.ofVal, FTy.fmt], by simp [FP.ofVal]⟩⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    have hflBot : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ := by cases ftz <;> rfl
    simp only [Fn2.hwEval, hFixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
      elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofBH,
      Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
      flushIn_coe, hflBot, hBinBot]
    simp [hwFit, FP.fit, FTy.fmt]
  · cases hposF
  · injection he' with heq; subst heq
    have haNn := ha.1 eA rfl
    have haDy : ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 a :=
      ⟨haNn.1, haNn.2, fun v' hv' => by
        rw [hva] at hv'; injection hv' with h; subst h
        exact ⟨xE, xH, vaH, haHw, hofAE, hofAH, hxLo, hxHi, hxErr⟩⟩
    obtain ⟨z, rHw, vH, hHw, hofE, hofH, hoLo, hoHi, hoE⟩ :=
      (rule_shift_fbinArith (ty := .f32) rfl rfl rfl hnm (fun h => by cases h) hchk haDy hb).2.2 vE hv
    exact ⟨vH, hHw, Or.inr (Or.inr ⟨eOut, rfl, z, rHw, hofE, hofH, hoLo, hoHi, hoE⟩)⟩

/-- Rule: `sub{.ftz}.f32` of a `-∞`-or-finite left operand (`ShiftInfHolds` with `posInf = false`)
and a `+∞`-or-finite right operand (`ShiftInfHolds` with `negInf = false`). Since
`(-∞) - y = -∞`, `x - (+∞) = -∞`, and `(-∞) - (+∞) = -∞` in both exact and hardware readings,
the result is `-∞`-or-finite (`negInf := aNegInf || bPosInf`, `posInf := false`). -/
theorem rule_shift_infFbinSubInf {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    {ftz : Bool} {a b : SymTerm} {eA eB eOut : DyEst} {aNegInf bPosInf : Bool}
    (hnm : readsMath (.app2 (.fbin .sub { ftz := ftz } .f32) a b) = false)
    (hchk : checkFbinArith .fp32 .sub ftz false eA eB eOut = true)
    (ha : ShiftInfHolds sites ⟨some eA, aNegInf, false⟩ unspecified envS envHw M0 .fp32 a)
    (hb : ShiftInfHolds sites ⟨some eB, false, bPosInf⟩ unspecified envS envHw M0 .fp32 b) :
    ShiftInfHolds sites ⟨some eOut, aNegInf || bPosInf, false⟩ unspecified envS envHw M0 .fp32
      (.app2 (.fbin .sub { ftz := ftz } .f32) a b) := by
  have hOutNn := checkFbinArith_out_nonneg hchk
  refine ⟨fun e' he' => by injection he' with h; subst h; exact hOutNn, fun vE hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some hnm hv
  obtain ⟨vaH, haHw, hcaseA⟩ := ha.2 va hva
  obtain ⟨vbH, hbHw, hcaseB⟩ := hb.2 vb hvb
  have hflBot : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊥ = ⊥ := by cases ftz <;> rfl
  have hflTop : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz } ⊤ = ⊤ := by cases ftz <;> rfl
  have hSubBotFin : ∀ y : ℝ, FP.bin .sub ⊥ (y : ExtReal ℝ) = some ⊥ := fun _ => rfl
  have hSubFinTop : ∀ x : ℝ, FP.bin .sub (x : ExtReal ℝ) ⊤ = some ⊥ := fun _ => rfl
  have hSubBotTop : FP.bin (𝕜 := ℝ) .sub ⊥ ⊤ = some ⊥ := rfl
  rcases hcaseA with ⟨hnegA, hofAE, hofAH⟩ | ⟨hposF, _, _⟩ | ⟨eA', heA', xE, xH, hofAE, hofAH, hxLo, hxHi, hxErr⟩
  · -- `a = -∞`
    dsimp only at hnegA
    have hOutNeg : (aNegInf || bPosInf) = true := by simp [hnegA]
    rcases hcaseB with ⟨hnegF, _, _⟩ | ⟨_, hofBE, hofBH⟩ | ⟨_, _, yE, yH, hofBE, hofBH, _, _, _⟩
    · cases hnegF
    · -- `(-∞) - (+∞) = -∞`
      rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 va vb,
          exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAE,
          elem_of_ofVal (ty := .f32) rfl hofBE, Option.bind_some, Option.bind_some,
          hSubBotTop, Option.map_some, Option.some.injEq] at hf
      subst hf
      refine ⟨.num .fp32 ⊥, ?_, Or.inl ⟨hOutNeg, by simp [FP.ofVal, FTy.fmt], by simp [FP.ofVal]⟩⟩
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofBH,
        Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
        hflBot, hflTop, hSubBotTop]
      simp [hwFit, FP.fit, FTy.fmt]
    · -- `(-∞) - finite = -∞`
      rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 va vb,
          exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAE,
          elem_of_ofVal (ty := .f32) rfl hofBE, Option.bind_some, Option.bind_some,
          hSubBotFin yE, Option.map_some, Option.some.injEq] at hf
      subst hf
      refine ⟨.num .fp32 ⊥, ?_, Or.inl ⟨hOutNeg, by simp [FP.ofVal, FTy.fmt], by simp [FP.ofVal]⟩⟩
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofBH,
        Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
        flushIn_coe, hflBot, hSubBotFin]
      simp [hwFit, FP.fit, FTy.fmt]
  · cases hposF
  · injection heA' with heqA; subst heqA
    rcases hcaseB with ⟨hnegF, _, _⟩ | ⟨hposB, hofBE, hofBH⟩ | ⟨eB', heB', yE, yH, hofBE, hofBH, hyLo, hyHi, hyErr⟩
    · cases hnegF
    · -- `finite - (+∞) = -∞`
      dsimp only at hposB
      have hOutNeg : (aNegInf || bPosInf) = true := by simp [hposB]
      rw [evalVal_fbin_exact envS M0 .sub { ftz := ftz } rfl .f32 va vb,
          exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofAE,
          elem_of_ofVal (ty := .f32) rfl hofBE, Option.bind_some, Option.bind_some,
          hSubFinTop xE, Option.map_some, Option.some.injEq] at hf
      subst hf
      refine ⟨.num .fp32 ⊥, ?_, Or.inl ⟨hOutNeg, by simp [FP.ofVal, FTy.fmt], by simp [FP.ofVal]⟩⟩
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 _ _ rfl,
        elem_of_ofVal (ty := .f32) rfl hofAH, elem_of_ofVal (ty := .f32) rfl hofBH,
        Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some,
        flushIn_coe, hflTop, hSubFinTop]
      simp [hwFit, FP.fit, FTy.fmt]
    · -- `finite - finite`
      injection heB' with heqB; subst heqB
      have haNn := ha.1 eA rfl
      have hbNn := hb.1 eB rfl
      have haDy : ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 a :=
        ⟨haNn.1, haNn.2, fun v' hv' => by
          rw [hva] at hv'; injection hv' with h; subst h
          exact ⟨xE, xH, vaH, haHw, hofAE, hofAH, hxLo, hxHi, hxErr⟩⟩
      have hbDy : ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 b :=
        ⟨hbNn.1, hbNn.2, fun v' hv' => by
          rw [hvb] at hv'; injection hv' with h; subst h
          exact ⟨yE, yH, vbH, hbHw, hofBE, hofBH, hyLo, hyHi, hyErr⟩⟩
      obtain ⟨z, rHw, vH, hHw, hofE, hofH, hoLo, hoHi, hoE⟩ :=
        (rule_shift_fbinArith (ty := .f32) rfl rfl rfl hnm (fun h => by cases h) hchk haDy hbDy).2.2 vE hv
      exact ⟨vH, hHw, Or.inr (Or.inr ⟨eOut, rfl, z, rHw, hofE, hofH, hoLo, hoHi, hoE⟩)⟩

/-- Decidable check for `rule_shift_assumedEx2_inf` (when `negInf = true`, `0` must lie in `[out.lo, out.hi]`). -/
def checkAssumedEx2Inf (negInf : Bool) (aLo aHi : ℚ) (eArg out : DyEst) : Bool :=
  checkAssumedEx2 aLo aHi eArg out && (!negInf || (out.lo.le Dy.zero && Dy.zero.le out.hi))

/-- Rule: `assumed s (ex2.approx{.ftz}.f32 arg)` where `arg` is `-∞`-or-finite (`ShiftInfHolds`
with `posInf = false`). When `arg = -∞`, both exact and hardware `ex2` evaluate to `0`; when `arg`
is finite, `AssumedFloatRangesHold` bounds `2^xE ∈ [aLo, aHi] ⊆ [0, 2]` identically to
`rule_shift_assumedEx2`. -/
theorem rule_shift_assumedEx2_inf {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hFR : S.AssumedFloatRangesHold unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw) (hth : ThreadIn S.ntid envHw)
    {s : Nat} {ftz negInf : Bool} {aLo aHi : ℚ} {arg : SymTerm} {eArg out : DyEst}
    (hsNotShift : S.shiftSites.contains s = false)
    (hmem : (s, .fp32, aLo, aHi, .app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) ∈ S.assumedFloatRanges)
    (hnm : readsMath (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) = false)
    (hchk : checkAssumedEx2Inf negInf aLo aHi eArg out = true)
    (harg : ShiftInfHolds S.shiftSites ⟨some eArg, negInf, false⟩ unspecified envS envHw M0 .fp32 arg) :
    ShiftDyHolds S.shiftSites out unspecified envS envHw M0 .fp32
      (.app1 (.assumed s) (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg)) := by
  simp only [checkAssumedEx2Inf, Bool.and_eq_true] at hchk
  obtain ⟨hchk0, hZeroChk⟩ := hchk
  have hchkCopy := hchk0
  unfold checkAssumedEx2 at hchk0; dsimp only at hchk0
  simp only [Bool.and_eq_true, DyEst.valid] at hchk0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hERel0, hEAbs0⟩, _⟩, ⟨⟨hORel0, hOAbs0⟩, _⟩⟩, _⟩, haHi2⟩,
    hLoLe⟩, hHiLe⟩, hERel16⟩, hEAbs4⟩, hδLe⟩, hrExp0⟩, hrExpMax⟩, hExpChk⟩, hAbsLe⟩ := hchk0
  have hORel0' : (0 : ℝ) ≤ out.rel.toField := Dy.nonneg_sound hORel0
  have hOAbs0' : (0 : ℝ) ≤ out.abs.toField := Dy.nonneg_sound hOAbs0
  refine ⟨hORel0', hOAbs0', fun vE hvE => ?_⟩
  have hShEq : shiftVal S.shiftSites unspecified envS envHw M0
      (.app1 (.assumed s) (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg)) =
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) := by
    simp only [shiftVal, readExpShift_assumed_notMem hsNotShift, shiftEvalVal, hsNotShift,
      Bool.false_eq_true, ↓reduceIte]
  have hvE' := hvE
  rw [hShEq] at hvE'
  obtain ⟨va, hva, hf⟩ := shiftVal_app1_some hnm rfl hvE'
  obtain ⟨vaH, haHw, hcase⟩ := harg.2 va hva
  rcases hcase with ⟨hneg, hofE, hofH⟩ | ⟨hposF, _, _⟩ | ⟨e', he', xE, xH, hofE, hofH, hxLo, hxHi, hxErr⟩
  · -- `-∞` case: `ex2(-∞) = 0` in both exact and hardware readings!
    dsimp only at hneg; rw [hneg] at hZeroChk
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hZeroChk
    have hLo0 : (out.lo.toField : ℝ) ≤ 0 := by
      simpa [Dy.toField_zero] using Dy.le_sound (𝕜 := ℝ) hZeroChk.1
    have hHi0 : (0 : ℝ) ≤ out.hi.toField := by
      simpa [Dy.toField_zero] using Dy.le_sound (𝕜 := ℝ) hZeroChk.2
    rw [evalVal_fun1_exact M0 .ex2 { ftz := ftz, approx := true } .f32 va,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofE, Option.bind_some] at hf
    simp only [FP.un, Option.map_some, Option.some.injEq] at hf; subst hf
    have hHw : (SymTerm.app1 (.assumed s) (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg)).hwVal
        unspecified envHw M0 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
      simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
      have hflBot : FP.flushIn (𝕜 := ℝ) .f32 { ftz := ftz, approx := true } ⊥ = ⊥ := by cases ftz <;> rfl
      have hInner : Fn1.hwEvalWithInf unspecified M0 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) vaH =
          some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
        apply fn1_hwEvalWithInf_of_some
        simp only [Fn1.hwEval, FUn.fixed, Bool.false_eq_true, ↓reduceIte, FP.lanes, FTy.packed,
          elem_of_ofVal (ty := .f32) rfl hofH, Option.bind_eq_bind, Option.bind_some, hflBot,
          show FTy.f32.fmt = FloatFormat.fp32 from rfl, FP.un, Option.pure_def, approxLane,
          ExtReal.toReal?]
        have htr : ExtReal.toReal? (0 : ExtReal ℝ) = some (0 : ℝ) := rfl
        have hhs : (0 : ℝ) ≤ FP.halfSubnormal .fp32 := by simp [FP.halfSubnormal]; positivity
        simp [FP.fit, FTy.fmt, htr, hhs]
      rw [hInner]; rfl
    refine ⟨0, 0, .num .fp32 ((0 : ℝ) : ExtReal ℝ), hHw, by simp [FP.ofVal, FTy.fmt], by simp [FP.ofVal], hLo0, hHi0, ?_⟩
    simpa using hOAbs0'
  · cases hposF
  · -- Finite case: delegate directly to `rule_shift_assumedEx2` via a point `ShiftDyHolds`!
    injection he' with heq; subst heq
    have hArgDy : ShiftDyHolds S.shiftSites eArg unspecified envS envHw M0 .fp32 arg := by
      refine ⟨Dy.nonneg_sound hERel0, Dy.nonneg_sound hEAbs0, fun v' hv' => ?_⟩
      rw [hva] at hv'; injection hv' with hvEq; subst hvEq
      exact ⟨xE, xH, vaH, haHw, hofE, hofH, hxLo, hxHi, hxErr⟩
    exact (rule_shift_assumedEx2 hisa hFR hagS hagH hsh hth hsNotShift hmem hnm hchkCopy hArgDy).2.2 vE hvE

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

private def intEnvNoCell (env : Var → Option (Val 𝕜)) : Var → Option ℤ :=
  fun v => match v with
    | .initCell _ _ => none
    | _ => match env v with | some (.int z) => some z | _ => none

private theorem evalVal_eq_map_eval_of_pureIntOver {allowed : List Var}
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

private theorem eval_substBound_pureInt {allowed : List Var} {env : Var → Option ℤ}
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
of a direct call, or a direct call itself). -/
def isSubstSafe (allowed : List Var) : SymTerm → Bool
  | .app1 (.cvtData none m (.flt .f32) (.flt ty) dw sw) a =>
    (m == {}) && (ty == .bf16 || ty == .f16) && dw == FTy.f32.width && sw == ty.width && isSubstCall allowed a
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
      .app1 (.cvtData none {} (.flt .f32) (.flt srcTy) dw sw) (substBound k c t)) := by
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
              refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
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
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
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
            refine ⟨?_, fun _ _ _ => by simp only [substBound, hmk]; rfl⟩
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
              obtain ⟨hva', hmk⟩ := hwVal_substBound_call hNoCell hInt hcall hva
              simp only [substBound, hmk srcTy dw sw, SymTerm.hwVal, hva', Option.bind_eq_bind,
                Option.bind_some, hfn]
            | _ => simp [isSubstSafe, isSubstCall] at ht
          | _ => simp [isSubstSafe, isSubstCall] at ht
        | _ => simp [isSubstSafe, isSubstCall] at ht
    | _ => simp [isSubstSafe, isSubstCall] at ht
  | app2 f a b => exact (hwVal_substBound_call hNoCell hInt ht hhw).1
  | app3 f a b d => exact (hwVal_substBound_call hNoCell hInt ht hhw).1
  | _ => simp [isSubstSafe, isSubstCall] at ht

private theorem isPureIntOver_hasReduce_false {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntOver allowed t = true → t.hasReduce = false := by
  intro t
  induction t with
  | const _ | var _ | unknown => intro _; rfl
  | app1 _ a iha =>
    intro h; simp only [isPureIntOver, Bool.and_eq_true] at h
    exact iha h.2
  | app2 f a b iha ihb =>
    intro h
    cases f <;> try (simp [isPureIntOver] at h; done)
    all_goals
      simp only [isPureIntOver, Bool.and_eq_true] at h
      simp [SymTerm.hasReduce, iha h.1.2, ihb h.2]
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f <;> try (simp [isPureIntOver] at h; done)
    all_goals
      simp only [isPureIntOver, Bool.and_eq_true] at h
      simp [SymTerm.hasReduce, iha h.1.1.2, ihb h.1.2, ihc h.2]

private theorem isPureIntIdxList_hasReduce_false {allowed : List Var} :
    ∀ {t : SymTerm}, isPureIntIdxList allowed t = true → t.hasReduce = false := by
  intro t
  induction t with
  | const _ | var _ | unknown => intro _; rfl
  | app2 f a b _ ihb =>
    intro h
    cases f <;> try (simp [isPureIntIdxList] at h; done)
    simp only [isPureIntIdxList, Bool.and_eq_true] at h
    simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false h.1, ihb h.2]
  | _ => intro h; simp [isPureIntIdxList] at h

private theorem isSubstSafe_hasReduce_false {allowed : List Var} {t : SymTerm}
    (ht : isSubstSafe allowed t = true) : t.hasReduce = false := by
  have hCall : ∀ {u : SymTerm}, isSubstCall allowed u = true → u.hasReduce = false := by
    intro u hu
    cases u with
    | app2 f a b =>
      cases f <;> try (simp [isSubstCall] at hu; done)
      simp only [isSubstCall, Bool.and_eq_true] at hu
      simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false hu.1, isPureIntOver_hasReduce_false hu.2]
    | app3 f a b c =>
      cases f <;> try (simp [isSubstCall] at hu; done)
      · simp only [isSubstCall, Bool.and_eq_true] at hu
        simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false hu.1.1,
          isPureIntOver_hasReduce_false hu.1.2, isPureIntOver_hasReduce_false hu.2]
      · simp only [isSubstCall, Bool.and_eq_true] at hu
        simp [SymTerm.hasReduce, isPureIntOver_hasReduce_false hu.1.1,
          isPureIntOver_hasReduce_false hu.1.2, isPureIntIdxList_hasReduce_false hu.2]
    | _ => simp [isSubstCall] at hu
  cases t with
  | app1 f a =>
    cases f <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    rename_i ir m dt st dw sw
    cases ir <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    cases dt <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    rename_i dft; cases dft <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    cases st <;> try (simp [isSubstSafe, isSubstCall] at ht; done)
    simp only [isSubstSafe, Bool.and_eq_true] at ht
    simp only [SymTerm.hasReduce]
    exact hCall ht.2
  | _ => exact hCall ht

/-- On any binder-free term (`hasReduce t = false`), `SymTerm.replace (bound k ↦ const c)` equals `substBound k c`. -/
theorem replace_eq_substBound_of_not_hasReduce {k : Nat} {c : ℤ} :
    ∀ {t : SymTerm}, t.hasReduce = false →
      (t.replace fun v => if v == .bound k then some (.const c) else none) = substBound k c t := by
  intro t
  induction t with
  | const _ | unknown => intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]; rfl
  | var v =>
    intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]
    simp only [substBound]
    cases (v == .bound k) <;> rfl
  | app1 g a iha =>
    intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]
    simp only [SymTerm.hasReduce] at h
    simp only [substBound, iha h]
  | app2 g a b iha ihb =>
    intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]
    simp only [SymTerm.hasReduce, Bool.or_eq_false_iff] at h
    simp only [substBound, iha h.1, ihb h.2]
  | app3 g a b c iha ihb ihc =>
    intro h; rw [SymTerm.replace_eq_of_not_hasReduce h]
    cases g <;> try (simp [SymTerm.hasReduce] at h; done)
    all_goals
      simp only [SymTerm.hasReduce, Bool.or_eq_false_iff] at h
      simp only [substBound, iha h.1.1, ihb h.1.2, ihc h.2]

/-- Unified TensorCore dot-product predicate carrying BOTH `DyEst` bounds (`eA, eB`) and
magnitude-scaled `MagDyEst` bounds (`mA, mB`) across all `n` factor pairs. -/
def UniformDotDyMagHolds (sites : List Nat) (ty : FTy) (n : Nat)
    (eA eB : DyEst) (mA mB : MagDyEst)
    (unspecified : Unspecified 𝕜) (envS envHw : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (d : SymTerm) : Prop :=
  (ty = .bf16 ∨ ty = .f16) ∧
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
  (ty == .bf16 || ty == .f16) &&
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
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hchk : checkReduceMsumDot S d k lo hi ty x y = true)
    (hx : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
      ShiftDyHolds S.shiftSites eA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x ∧
      ShiftMagHolds S.shiftSites mA unspecified
        (fun v => if v == .bound k then some (.int j) else envAtIndices envS0 d.depth tv kv d.indices isv v)
        (fun v => if v == .bound k then some (.int j) else envAtIndices envHw0 d.depth tv kv d.indices isv v) M0 .fp32 x)
    (hy : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length → ∀ j : ℤ, lo ≤ j → j < hi →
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
  have h0x := hx 0 0 hP0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
  have h0y := hy 0 0 hP0 (List.replicate d.indices.length 0) (List.length_replicate ..) lo le_rfl (by omega)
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
  refine ⟨htyOr, h0x.1.1, h0x.1.2.1, h0y.1.1, h0y.1.2.1,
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
            | app3 _ _ _ _ => rfl
            | _ => simp [widenedElem?] at hwx
          rw [readExpShift_of_readsMath_false hnmMul rfl, readExpShiftChildren, hrxEq, hryEq] at heq
          simp only [shiftEvalVal, Bind.bind] at heq
          rw [Option.bind_eq_some_iff] at heq
          obtain ⟨vx, hvx, heq⟩ := heq
          rw [Option.bind_eq_some_iff] at heq
          obtain ⟨vy, hvy, hmul⟩ := heq
          have htvB := htIn tv htE
          have hxi := (hx tv kv htvB isv hlen (lo + (i : ℤ)) (by omega) (by omega)).1
          have hyi := (hy tv kv htvB isv hlen (lo + (i : ℤ)) (by omega) (by omega)).1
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
            | app3 _ _ _ _ => rfl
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
          have htvB := htIn tv htE
          have hxi := hx tv kv htvB isv hlen (lo + i) (by omega) (by omega)
          have hyi := hy tv kv htvB isv hlen (lo + i) (by omega) (by omega)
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
            rw [replace_eq_substBound_of_not_hasReduce (isSubstSafe_hasReduce_false hsafeX)]
            exact hwVal_substBound_eq hNoCell hIntH hsafeX haHw
          have hbRepHw : (y.replace fun v => if v == .bound k then some (.const (lo + i)) else none).hwVal unspecified envH' M0 = some vHb := by
            rw [replace_eq_substBound_of_not_hasReduce (isSubstSafe_hasReduce_false hsafeY)]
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
          rcases htyOr with rfl | rfl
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
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal (fun v => if v == .bound k then some (.int j) else envHw v) M0 = some (.int tv) → P tv)
    (hbody : ∀ tv kv nv : ℤ, P tv →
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
  have hsh' : EnvShiftAgree envS' envH' := hsh.setBound k j
  have h0 := hbody 0 0 0 hP0
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS' envH' M0 (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) = some vE →
      ∃ tv kv nv : ℤ, P tv ∧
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
          have htvB := htIn tv htE
          have hneS : (Var.wgElemAt d.group d.site d.part tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          have hneH : (Var.wgElemHwAt d.group d.site d.part tv kv nv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          simp only [envS', hneS, Bool.false_eq_true, ↓reduceIte] at hvE
          rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl, hshRuns.2.2.1 d hd tv kv nv] at hvE
          refine ⟨tv, kv, nv, htvB, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
            Option.bind_eq_bind, Option.bind_some, envH', hneH, Bool.false_eq_true, ↓reduceIte]
          rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl, (hruns.2.2.2.1 d hd tv kv nv).2]
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, nv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv nv htvP).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, nv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv nv htvP).2.2.2.2 vE hvB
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
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal (fun v => if v == .bound k then some (.int j) else envHw v) M0 = some (.int tv) → P tv)
    (hbody : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length →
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
  have hsh' : EnvShiftAgree envS' envH' := hsh.setBound k j
  have h0 := hbody 0 0 hP0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS' envH' M0 (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) = some vE →
      ∃ tv kv : ℤ, P tv ∧ ∃ isv : List ℤ, isv.length = d.indices.length ∧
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
          have htvB := htIn tv htE
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envH' = some isv := by rwa [← indexInts_of_shiftAgree hsh' hiNe]
          have hneS : (Var.familyAt d.group d.site d.part tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          have hneH : (Var.familyHwAt d.group d.site d.part tv kv isv == .bound k) = false := Bool.eq_false_iff.mpr (by simp)
          simp only [envS', hneS, Bool.false_eq_true, ↓reduceIte] at hvE
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, htvB, isv, hlen, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH,
            Option.bind_eq_bind, Option.bind_some, envH', hneH, Bool.false_eq_true, ↓reduceIte]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv htvP isv hlen).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv htvP isv hlen).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Rule: paired `(ShiftDyHolds, ShiftMagHolds)` for `readOf` (`d ∈ S.readDefs`) with optional thread-ID bound `P tv`. -/
theorem rule_shift_readCall_tid {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hbody : ∀ tv kv : ℤ, P tv →
      ShiftDyHolds S.shiftSites e unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F (.app2 (.readOf d.group d.site d.part) tArg kArg) ∧
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  have h0 := hbody 0 0 hP0
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0 (.app2 (.readOf d.group d.site d.part) tArg kArg) = some vE →
      ∃ tv kv : ℤ, P tv ∧
        shiftVal S.shiftSites unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 d.body = some vE ∧
        (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 := by
    intro vE hvE
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.readOf d.group d.site d.part) tArg kArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hvE
        cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kv
        have htvB := htIn tv htE
        change envS (.readAt d.group d.site d.part tv kv) = some vE at hvE
        rw [hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv] at hvE
        refine ⟨tv, kv, htvB, hvE, ?_⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE,
          Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval]
        rw [hagH (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2]
        cases d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 <;> rfl
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv htvP).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv htvP).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Rule: paired `(ShiftDyHolds, ShiftMagHolds)` for `readOf` under a `.bound k ↦ j` extension. -/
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
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal (fun v => if v == .bound k then some (.int j) else envHw v) M0 = some (.int tv) → P tv)
    (hbody : ∀ tv kv : ℤ, P tv →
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
  have hsh' : EnvShiftAgree envS' envH' := hsh.setBound k j
  have h0 := hbody 0 0 hP0
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS' envH' M0 (.app2 (.readOf d.group d.site d.part) tArg kArg) = some vE →
      ∃ tv kv : ℤ, P tv ∧
        shiftVal S.shiftSites unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 d.body = some vE ∧
        (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwVal unspecified envH' M0 =
          d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 := by
    intro vE hvE
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.readOf d.group d.site d.part) tArg kArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh' hkNoR hkNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envH' M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : kArg.evalVal envH' M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hvE
        cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kv
        have htvB := htIn tv htE
        have hneR : (Var.readAt d.group d.site d.part tv kv == .bound k) = false :=
          Bool.eq_false_iff.mpr fun h => by cases (beq_iff_eq.mp h)
        have hneH : (Var.readHwAt d.group d.site d.part tv kv == .bound k) = false :=
          Bool.eq_false_iff.mpr fun h => by cases (beq_iff_eq.mp h)
        change envS' (.readAt d.group d.site d.part tv kv) = some vE at hvE
        simp only [envS', hneR, Bool.false_eq_true, ↓reduceIte] at hvE
        rw [hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv] at hvE
        refine ⟨tv, kv, htvB, hvE, ?_⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE,
          Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval,
          envH', hneH, Bool.false_eq_true, ↓reduceIte]
        rw [hagH (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2]
        cases d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 <;> rfl
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv htvP).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv htvP).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Rule: paired `(ShiftLaneHolds, ShiftMagLaneHolds)` for packed 2-lane `readOf` (`d ∈ S.readDefs`). -/
theorem rule_shift_lane_readCall_tid {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs) {ty : FTy} {el eh : DyEst} {ml mh : MagDyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hbody : ∀ tv kv : ℤ, P tv →
      ShiftLaneHolds S.shiftSites (el, eh) unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 ty d.body ∧
      ShiftMagLaneHolds S.shiftSites ml mh unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 ty d.body) :
    ShiftLaneHolds S.shiftSites (el, eh) unspecified envS envHw M0 ty (.app2 (.readOf d.group d.site d.part) tArg kArg) ∧
    ShiftMagLaneHolds S.shiftSites ml mh unspecified envS envHw M0 ty (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  have h0 := hbody 0 0 hP0
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0 (.app2 (.readOf d.group d.site d.part) tArg kArg) = some vE →
      ∃ tv kv : ℤ, P tv ∧
        shiftVal S.shiftSites unspecified (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 d.body = some vE ∧
        (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 := by
    intro vE hvE
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.readOf d.group d.site d.part) tArg kArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hvE
        cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kv
        have htvB := htIn tv htE
        change envS (.readAt d.group d.site d.part tv kv) = some vE at hvE
        rw [hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv] at hvE
        refine ⟨tv, kv, htvB, hvE, ?_⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
          hwVal_eq_evalVal _ _ _ _ hkNoR, hkE,
          Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval]
        rw [hagH (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2]
        cases d.body.hwVal unspecified (envAt envHw0 d.depth tv kv) M0 <;> rfl
  constructor
  · refine ⟨h0.1.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hhw, rest⟩ := (hbody tv kv htvP).1.2 vE hvB
    exact ⟨vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hhw, rest⟩ := (hbody tv kv htvP).2.2.2.2.2.2.2 vE hvB
    exact ⟨vH, hHwEq.trans hhw, rest⟩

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
      ((1 + (mmaStepRelDy n).toField) * max cMag (mmaProdMagDy mA mB).toField + (mmaStepRelDy n).toField) *
        (cHi + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
      ((1 + (mmaStepRelDy n).toField) * (cAbs + (n : 𝕜) * (mmaProdAbsDy mA mB).toField) +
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
          ((1 + (mmaStepRelDy n).toField) * max cMag (mmaProdMagDy mA mB).toField + (mmaStepRelDy n).toField) * Mnext +
          ((1 + (mmaStepRelDy n).toField) * (cAbs + (n : 𝕜) * (mmaProdAbsDy mA mB).toField) +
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
  -- Per-element sums over `j < n`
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
      have haSz : |ax| ≤ eA.size.toField := DyEst.abs_le_size hALo hAHi
      have hbSz : |bx| ≤ eB.size.toField := DyEst.abs_le_size hBLo hBHi
      have hahSz : |ah| ≤ hwSzA := by
        have := abs_sub_abs_le_abs_sub ah ax
        have := mul_le_mul_of_nonneg_left haSz heAR0
        linarith
      have hbhSz : |bh| ≤ hwSzB := by
        have := abs_sub_abs_le_abs_sub bh bx
        have := mul_le_mul_of_nonneg_left hbSz heBR0
        linarith
      have hProdM : |ax * bx| ≤ ma * mb := by rw [abs_mul]; exact mul_le_mul hAM hBM (abs_nonneg _) hma0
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
    -- Sum induction over `k ≤ n`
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
    ((2 : 𝕜) ^ ty.fmt.emin * (hwSzA + hwSzB) + (2 : 𝕜) ^ ty.fmt.emin * (2 : 𝕜) ^ ty.fmt.emin)
  have hFda := abs_fusedDotAdd_sub_le 25 ty cHw psHw hwSzA hwSzB pad
    (fun p hp => (hHwAB p hp).1) (fun p hp => (hHwAB p hp).2) (le_max_left _ _) (le_max_right _ _)
  rw [hLH] at hFda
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
  set fdaVal : 𝕜 := fusedDotAdd 25 ty cHw psHw
  set exSum : 𝕜 := cEx + (psEx.map fun p => p.1 * p.2).sum
  set hwSum : 𝕜 := cHw + (psHw.map fun p => p.1 * p.2).sum
  have hcHwAbs : |cHw| ≤ (1 + cMag) * Mc + cAbs := by
    have := abs_sub_abs_le_abs_sub cHw cEx; linarith
  have hSub2 : (2 : 𝕜) ^ (-149 : ℤ) + (2 : 𝕜) ^ (-149 : ℤ) = (2 : 𝕜) ^ (-148 : ℤ) := by norm_num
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
    have hrHw' : FP.fit .f32 {} ((fusedDotAdd 25 ty cHw psHw : 𝕜) : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) := by
      simpa [fdaVal, show ({ ftz := false } : FMods) = {} from rfl] using hrHw
    simp only [SymTerm.hwVal, hcHw, hcOfH, ExtReal.toReal?_coe, hdHw, htc.ofHalf ty cHw psHw hd.1,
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
  let mProd := mmaProdMagDy mA mB
  let aProd := mmaProdAbsDy mA mB
  let nextMag := (g.mul (mc.mag.max mProd)).add sRel
  let nextAbs := (g.mul (mc.abs.add ((Dy.ofInt n).mul aProd))).add sAbs
  let nextHi := mc.magHi.add ((Dy.ofInt n).mul (mA.magHi.mul mB.magHi))
  let nextEst : MagDyEst := ⟨nextMag, nextAbs, nextHi⟩
  (ty == .bf16 || ty == .f16) && eA.valid && eB.valid && mc.valid && mA.valid && mB.valid &&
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
      ((1 + (mmaStepRelDy n).toField) * max mc.mag.toField (mmaProdMagDy mA mB).toField + (mmaStepRelDy n).toField) *
        (mc.magHi.toField + (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)) +
      ((1 + (mmaStepRelDy n).toField) * (mc.abs.toField + (n : 𝕜) * (mmaProdAbsDy mA mB).toField) +
        (mmaStepAbsDy ty n eA eB).toField) ≤ FloatFormat.fp32.maxFinite := by
    have h := Dy.le_sound (𝕜 := 𝕜) hMaxB
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_ofInt, Dy.toField_max,
      Dy.maxFinite_toField, Int.cast_natCast] at h
    linarith
  have hStep := mmaAcc_mag_step htc hd hc.1 hc.2.1 hMax hc.2.2.2
  have hNextMag : ShiftMagHolds sites
      ⟨((Dy.one.add (mmaStepRelDy n)).mul (mc.mag.max (mmaProdMagDy mA mB))).add (mmaStepRelDy n),
       ((Dy.one.add (mmaStepRelDy n)).mul (mc.abs.add ((Dy.ofInt n).mul (mmaProdAbsDy mA mB)))).add (mmaStepAbsDy ty n eA eB),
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
    have hProdA0 : (0 : 𝕜) ≤ (mmaProdAbsDy mA mB).toField := by
      simp only [mmaProdAbsDy, Dy.toField_add, Dy.toField_mul]
      positivity [hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
        hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1]
    have hM0 : (0 : 𝕜) ≤ max mc.mag.toField (mmaProdMagDy mA mB).toField := le_max_of_le_left hc.1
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
  let mProd := mmaProdMagDy mA mB
  let aProd := mmaProdAbsDy mA mB
  let Astep := (g.mul ((Dy.ofInt n).mul aProd)).add sAbs
  let finalMag := (gPow.mul (Dy.one.add mProd)).sub Dy.one
  let finalAbs := ((Dy.ofInt T).mul gPow).mul Astep
  let finalHi := (Dy.ofInt (T * n)).mul (mA.magHi.mul mB.magHi)
  let finalEst : MagDyEst := ⟨finalMag, finalAbs, finalHi⟩
  (ty == .bf16 || ty == .f16) && decide (T < 2 ^ 20) &&
  eA.valid && eB.valid && mA.valid && mB.valid &&
  (finalHi.add ((finalMag.mul finalHi).add finalAbs)).le (Dy.maxFinite .fp32) &&
  finalEst.leWeaken outMag &&
  checkDyOfMag outMag outDy

set_option maxHeartbeats 800000 in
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
    (hupd : f.update = mkMmaAccChain (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) ds)
    {ty : FTy} {n N_max : Nat} {eA eB outDy : DyEst} {mA mB outMag : MagDyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    {P : ℤ → Prop}
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hkLe : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m)
    (hchk : checkMmaAccFoldDyMag ty n N_max ds.length eA eB mA mB outMag outDy = true)
    (hds : ∀ tv : ℤ, P tv → ∀ q : ℕ, q < N_max → ∀ d ∈ ds,
      UniformDotDyMagHolds S.shiftSites ty n eA eB mA mB unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 d)
    (hfDepth : f.depth = 0 := by rfl) :
    ShiftDyHolds S.shiftSites outDy unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) ∧
    ShiftMagHolds S.shiftSites outMag unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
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
  set mProd : 𝕜 := (mmaProdMagDy mA mB).toField
  set aProd : 𝕜 := (mmaProdAbsDy mA mB).toField
  set Astep : 𝕜 := g * ((n : 𝕜) * aProd) + sAbs
  set stepHi : 𝕜 := (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)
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
  -- `cMag(r) = g^r * (1 + mProd) - 1`, `cAbs(r) = r * g^r * Astep`, `cHi(r) = r * stepHi`
  have hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      (r : 𝕜) * stepHi + stepHi +
      (g * max (g ^ r * (1 + mProd) - 1) mProd + sRel) * ((r : 𝕜) * stepHi + stepHi) +
      (g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs) ≤ FloatFormat.fp32.maxFinite := by
    intro r hr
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
    have hgRFinal : g ^ (r + 1) ≤ (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField := hgRT.trans hgPowLe
    have hMagLe : g ^ (r + 1) * (1 + mProd) - 1 ≤
        (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * (1 + mProd) - 1 := by nlinarith
    have hHiLe : ((r + 1 : ℕ) : 𝕜) * stepHi ≤ (T : 𝕜) * stepHi := mul_le_mul_of_nonneg_right hrT hStepHi0
    have hMag0 : 0 ≤ g ^ (r + 1) * (1 + mProd) - 1 := by have : 1 ≤ g ^ (r + 1) := one_le_pow₀ hg1; nlinarith
    have hProdLe : (g ^ (r + 1) * (1 + mProd) - 1) * (((r + 1 : ℕ) : 𝕜) * stepHi) ≤
        ((dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * (1 + mProd) - 1) * ((T : 𝕜) * stepHi) :=
      mul_le_mul hMagLe hHiLe (mul_nonneg (Nat.cast_nonneg _) hStepHi0) (le_trans hMag0 hMagLe)
    have hAbsLe : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep ≤
        (T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * Astep := by
      have h1 : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) ≤ (T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField :=
        mul_le_mul hrT hgRFinal (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 hAstep0
    have hHiEq : (r : 𝕜) * stepHi + stepHi = ((r + 1 : ℕ) : 𝕜) * stepHi := by push_cast; ring
    rw [hMaxEq, hMagStep, hHiEq]
    linarith
  -- Chain lemma: stepping across any sublist `ls` from step `r` to `r + ls.length`
  have hChain : ∀ (ls : List SymTerm) (tv : ℤ) (q : ℕ) (initTerm : SymTerm) (r : ℕ),
      r + ls.length ≤ T →
      (∀ d ∈ ls, UniformDotDyMagHolds S.shiftSites ty n eA eB mA mB unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 d) →
      (∀ vc : Val 𝕜, shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 initTerm = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), initTerm.hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ (r : 𝕜) * stepHi ∧
          |cHw - cEx| ≤ (g ^ r * (1 + mProd) - 1) * Mc + (r : 𝕜) * g ^ r * Astep) →
      ∀ vE : Val 𝕜, shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
          (mkMmaAccChain initTerm ls) = some vE →
        ∃ (ex hw M : 𝕜) (vH : Val 𝕜), (mkMmaAccChain initTerm ls).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
          |ex| ≤ M ∧ M ≤ ((r + ls.length : ℕ) : 𝕜) * stepHi ∧
          |hw - ex| ≤ (g ^ (r + ls.length) * (1 + mProd) - 1) * M + ((r + ls.length : ℕ) : 𝕜) * g ^ (r + ls.length) * Astep := by
    intro ls
    induction ls with
    | nil =>
      intro tv q initTerm r _ _ hInit vE hvE
      simpa [mkMmaAccChain] using hInit vE hvE
    | cons d rest ih =>
      intro tv q initTerm r hLen hDots hInit vE hvE
      have hr1 : r + 1 ≤ T := by simp only [List.length_cons] at hLen; omega
      have hCmag0 : 0 ≤ g ^ r * (1 + mProd) - 1 := by
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mProd)
        linarith
      have hCabs0 : 0 ≤ (r : 𝕜) * g ^ r * Astep :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by linarith) r)) hAstep0
      have hStep := mmaAcc_mag_step htc (hDots d (List.mem_cons_self ..)) hCmag0 hCabs0 (hStepMonotone r hr1) hInit
      have hNextInit : ∀ vc : Val 𝕜,
          shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 (.app2 .mmaAcc initTerm d) = some vc →
          ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), (SymTerm.app2 .mmaAcc initTerm d).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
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
      have hRes := ih tv q (.app2 .mmaAcc initTerm d) (r + 1)
        (by simp only [List.length_cons] at hLen; omega)
        (fun d' hd' => hDots d' (List.mem_cons_of_mem _ hd'))
        hNextInit vE hvE
      have hLenEq : r + 1 + rest.length = r + (d :: rest).length := by simp; omega
      rw [mkMmaAccChain, ← hLenEq]
      exact hRes
  -- Outer induction on fold iteration `k : ℕ`
  generalize hgpEq : dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T = gPowDy at hgPowLe hMaxFinal hStepMonotone hWeak
  have hMagOut : ShiftMagHolds S.shiftSites
      ⟨(gPowDy.mul (Dy.one.add (mmaProdMagDy mA mB))).sub Dy.one,
       (((Dy.ofInt T).mul gPowDy).mul
         (((Dy.one.add (mmaStepRelDy n)).mul ((Dy.ofInt n).mul (mmaProdAbsDy mA mB))).add (mmaStepAbsDy ty n eA eB))),
       (Dy.ofInt (T * n)).mul (mA.magHi.mul mB.magHi)⟩
      unspecified envS envHw M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
    have hgPowGe1 : (1 : 𝕜) ≤ gPowDy.toField :=
      (one_le_pow₀ hg1).trans hgPowLe
    refine ⟨by
              simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
              have := mul_le_mul_of_nonneg_right hgPowGe1 (by linarith only [hmProd0] : (0 : 𝕜) ≤ 1 + mProd)
              linarith only [this, hmProd0],
            by
              simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (zero_le_one.trans hgPowGe1)) hAstep0,
            by
              simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_mul, Int.cast_natCast]
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg n)) (mul_nonneg hmAH0 hmBH0),
            fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hvE
        cases vt <;> try (simp [Fn2.evalVal] at hvE)
        cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kv
        obtain ⟨hkv0, hkvN, htrips⟩ := hkLe kv hkE
        have hkvEq : (kv.toNat : ℤ) = kv := Int.toNat_of_nonneg hkv0
        have hkvNat : kv.toNat ≤ N_max := by omega
        -- Induction on `q ≤ kv.toNat`
        have hInd : ∀ (q : ℕ), q ≤ kv.toNat →
            ∀ vq : Val 𝕜, envS0 (.carriedAt f.site f.reg.1 f.reg.2 tv q) = some vq →
              ∃ (ex hw M : 𝕜) (vH : Val 𝕜), envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv q) = some vH ∧
                FP.ofVal .fp32 vq = some (ex : ExtReal 𝕜) ∧
                FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
                |ex| ≤ M ∧ M ≤ ((q * ds.length : ℕ) : 𝕜) * stepHi ∧
                |hw - ex| ≤ (g ^ (q * ds.length) * (1 + mProd) - 1) * M +
                  ((q * ds.length : ℕ) : 𝕜) * g ^ (q * ds.length) * Astep := by
          intro q
          induction q with
          | zero =>
            intro _ vq hvq
            have hfk : ∀ (e : Var → Option (Val 𝕜)) (m : ℤ), foldKey e f.depth m = m := fun _ _ => by rw [hfDepth]; rfl
            obtain ⟨hinitS, _⟩ := hshRuns.2.2.2 f hf hth tv
            obtain ⟨_, hinitH, _⟩ := hruns.2.2.1 f hf hth tv
            simp only [hfk] at hinitS hinitH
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
            have hfk : ∀ (e : Var → Option (Val 𝕜)) (m : ℤ), foldKey e f.depth m = m := fun _ _ => by rw [hfDepth]; rfl
            have hqLtKv : (q : ℤ) < kv := by omega
            have hqLtN : q < N_max := by omega
            have hTripQ := htrips tv htE q hqLtKv
            obtain ⟨_, hstepS⟩ := hshRuns.2.2.2 f hf hth tv
            obtain ⟨_, _, hstepH⟩ := hruns.2.2.1 f hf hth tv
            simp only [hfk] at hstepS hstepH
            have hCast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
            rw [hCast, hstepS (q : ℤ) (Int.natCast_nonneg q) hTripQ, hupd] at hvq
            have hSelf : ∀ vc : Val 𝕜,
                shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
                  (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) = some vc →
                ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜),
                  (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))).hwVal unspecified
                    (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
                  FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
                  FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
                  |cEx| ≤ Mc ∧ Mc ≤ ((q * ds.length : ℕ) : 𝕜) * stepHi ∧
                  |cHw - cEx| ≤ (g ^ (q * ds.length) * (1 + mProd) - 1) * Mc +
                    ((q * ds.length : ℕ) : 𝕜) * g ^ (q * ds.length) * Astep := by
              intro vc hvc
              have hneIt : Var.iter f.depth ≠ .tid := by intro h; cases h
              have hneC1 : Var.carriedAt f.site f.reg.1 f.reg.2 tv q ≠ .tid := by intro h; cases h
              have hneC2 : Var.carriedAt f.site f.reg.1 f.reg.2 tv q ≠ .iter f.depth := by intro h; cases h
              have hneH1 : Var.carriedHwAt f.site f.reg.1 f.reg.2 tv q ≠ .tid := by intro h; cases h
              have hneH2 : Var.carriedHwAt f.site f.reg.1 f.reg.2 tv q ≠ .iter f.depth := by intro h; cases h
              simp only [shiftVal, readExpShift, shiftEvalVal, envAt, hneIt, hneC1, hneC2, ↓reduceIte,
                Option.bind_eq_bind, Option.bind_some, Fn2.evalVal] at hvc
              obtain ⟨ex, hw, M, vH, hH, rest⟩ := ih (by omega) vc hvc
              refine ⟨ex, hw, M, vH, ?_, rest⟩
              simp only [SymTerm.hwVal, envAt, hneIt, hneH1, hneH2, ↓reduceIte,
                Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval, hH]
            have hLenR : q * ds.length + ds.length ≤ T := by
              simpa [T, Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right ds.length (by omega : q + 1 ≤ N_max)
            have htvB := htIn tv htE
            obtain ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, hMhi, herr⟩ :=
              hChain ds tv q _ (q * ds.length) hLenR (hds tv htvB q hqLtN) hSelf vq hvq
            have hMulEq : q * ds.length + ds.length = (q + 1) * ds.length := by ring
            rw [hCast, (hstepH (q : ℤ) (Int.natCast_nonneg q) hTripQ).2, hupd]
            exact ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, by simpa [hMulEq] using hMhi, by simpa [hMulEq] using herr⟩
        rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kv) rfl, ← hkvEq] at hvE
        obtain ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, hMhi, herr⟩ := hInd kv.toNat le_rfl vE hvE
        have hrLeT : kv.toNat * ds.length ≤ T := Nat.mul_le_mul_right _ hkvNat
        have hrCast : ((kv.toNat * ds.length : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hrLeT
        have hgLeFinal : g ^ (kv.toNat * ds.length) ≤ gPowDy.toField :=
          (pow_le_pow_right₀ hg1 hrLeT).trans hgPowLe
        have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hexM
        refine ⟨ex, hw, M, vH, ?_, hofE, hofH, hexM, ?_, ?_⟩
        · simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, Option.bind_eq_bind, Option.bind_some,
            Fn2.hwEvalWithInf, Fn2.hwEval]
          rw [hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kv) rfl, ← hkvEq, hH]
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

/-- Evaluate a closed integer `SymTerm` at `Var.iter d ↦ 0` (returns `none` if it reads any other var or data op). -/
def evalAtIter0 (d : Nat) : SymTerm → Option ℤ
  | .const z => some z
  | .var (.iter d') => if d' == d then some 0 else none
  | .app1 f a =>
    if f.isData then none
    else match f with
      | .assumed _ => evalAtIter0 d a
      | _ => (evalAtIter0 d a).bind f.eval
  | .app2 f a b =>
    if f.isData then none
    else match evalAtIter0 d a, evalAtIter0 d b with
      | some x, some y => f.eval x y
      | _, _ => none
  | .app3 .selp c a b =>
    match evalAtIter0 d c with
    | some cv => if cv == 1 then evalAtIter0 d a else evalAtIter0 d b
    | none => none
  | _ => none

/-- Decidable check that a closed integer `SymTerm` evaluates to `≠ 1` at `Var.iter d ↦ 0`. -/
def checkAtIter0False (d : Nat) (c : SymTerm) : Bool :=
  match evalAtIter0 d c with
  | some z => z != 1
  | none => false

private theorem fn1_evalVal_of_eval {M0 : Mem 𝕜} {f : Fn1} {x r : ℤ}
    (hnd : f.isData = false) (hev : f.eval x = some r) :
    f.evalVal M0 (.int x) = some (.int r) := by
  cases f <;> simp [Fn1.eval] at hev <;>
    simp [Fn1.evalVal, hnd, Fn1.eval, hev]

private theorem fn2_evalVal_of_eval {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn2} {x y r : ℤ}
    (hnd : f.isData = false) (hev : f.eval x y = some r) :
    f.evalVal env M0 (.int x) (.int y) = some (.int r) := by
  cases f <;> simp [Fn2.eval] at hev <;>
    simp [Fn2.evalVal, hnd, Fn2.eval, hev]

theorem evalAtIter0_sound {d : Nat} {envHw0 : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {tv : ℤ} :
    ∀ {t : SymTerm} {z : ℤ}, evalAtIter0 d t = some z →
      t.evalVal (envAt envHw0 d tv 0) M0 = some (.int z) := by
  intro t
  induction t with
  | const c =>
    intro z h; simp only [evalAtIter0, Option.some.injEq] at h; subst h; rfl
  | unknown =>
    intro z h; simp [evalAtIter0] at h
  | var v =>
    intro z h
    cases v with
    | iter d' =>
      simp only [evalAtIter0] at h
      split_ifs at h with hd
      simp only [Option.some.injEq] at h; subst h
      have hd' : d' = d := beq_iff_eq.mp hd
      rw [hd']
      have hne : Var.iter d ≠ .tid := by intro heq; cases heq
      simp [SymTerm.evalVal, envAt, hne]
    | _ => simp [evalAtIter0] at h
  | app1 f a iha =>
    intro z h
    simp only [evalAtIter0] at h
    split_ifs at h with hnd
    have hndF : f.isData = false := Bool.eq_false_iff.mpr hnd
    cases f with
    | assumed s =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, iha h, Option.bind_some, Fn1.evalVal]
    | _ =>
      cases ha : evalAtIter0 d a with
      | none => simp [ha] at h
      | some x =>
        rw [ha, Option.bind_some] at h
        simp only [SymTerm.evalVal, Option.bind_eq_bind, iha ha, Option.bind_some]
        exact fn1_evalVal_of_eval hndF h
  | app2 f a b iha ihb =>
    intro z h
    simp only [evalAtIter0] at h
    split_ifs at h with hnd
    have hndF : f.isData = false := Bool.eq_false_iff.mpr hnd
    cases ha : evalAtIter0 d a with
    | none => simp [ha] at h
    | some x =>
      cases hb : evalAtIter0 d b with
      | none => simp [ha, hb] at h
      | some y =>
        rw [ha, hb] at h
        simp only [SymTerm.evalVal, Option.bind_eq_bind, iha ha, ihb hb, Option.bind_some]
        exact fn2_evalVal_of_eval hndF h
  | app3 f c a b ihc iha ihb =>
    intro z h
    cases f with
    | selp =>
      simp only [evalAtIter0] at h
      cases hc : evalAtIter0 d c with
      | none => simp [hc] at h
      | some cv =>
        rw [hc] at h; dsimp only at h
        simp only [SymTerm.evalVal, Option.bind_eq_bind, ihc hc, Option.bind_some]
        split_ifs at h with h1
        · have hcv1 : cv = 1 := beq_iff_eq.mp h1
          subst hcv1; simp only [↓reduceIte]; exact iha h
        · have hcvNe : Val.int (𝕜 := 𝕜) cv ≠ .int 1 := fun heq => by
            injection heq with hz; exact h1 (beq_iff_eq.mpr hz)
          simp only [hcvNe, ↓reduceIte]; exact ihb h
    | _ => simp [evalAtIter0] at h

theorem checkAtIter0False_sound {d : Nat} {envHw0 : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {tv : ℤ}
    {c : SymTerm} (hchk : checkAtIter0False d c = true) :
    ∀ cv, c.evalVal (envAt envHw0 d tv 0) M0 = some cv → cv ≠ .int 1 := by
  unfold checkAtIter0False at hchk
  cases hev : evalAtIter0 d c with
  | none => simp [hev] at hchk
  | some z =>
    rw [hev] at hchk
    have hzNe : z ≠ 1 := bne_iff_ne.mp hchk
    intro cv hcv
    rw [evalAtIter0_sound hev, Option.some.injEq] at hcv
    subst hcv; intro heq; injection heq with hz; exact hzNe hz

set_option maxHeartbeats 800000 in
/-- Rule: closed-form TensorCore accumulation fold where the first iteration zeroes the accumulator
(`scale_d = 0` at `iter = 0`, so `f.init` is unused and `1 ≤ kv ≤ N_max`), producing BOTH
`ShiftDyHolds outDy` and `ShiftMagHolds outMag` in O(log(N_max · j)). -/
theorem rule_shift_mmaAccFold_dyMag_zeroFirst {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {f : FoldSummary} (hf : f ∈ S.folds)
    (hth : f.thread = .var .tid)
    {cFirst d0 : SymTerm} {dsRest : List SymTerm}
    (hupd : f.update = mkMmaAccChain
      (.app3 .selp cFirst
        (.app2 .mmaAcc (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) d0)
        (.app2 .mmaAcc (.const 0) d0))
      dsRest)
    (hcNoR : cFirst.noRounding = true) (hcNe : noExactCallVars cFirst = true)
    (hcZero : checkAtIter0False f.depth cFirst = true)
    {ty : FTy} {n N_max : Nat} {eA eB outDy : DyEst} {mA mB outMag : MagDyEst}
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    {P : ℤ → Prop}
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hkLe : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      1 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m)
    (hchk : checkMmaAccFoldDyMag ty n N_max (d0 :: dsRest).length eA eB mA mB outMag outDy = true)
    (hds : ∀ tv : ℤ, P tv → ∀ q : ℕ, q < N_max → ∀ d ∈ (d0 :: dsRest),
      UniformDotDyMagHolds S.shiftSites ty n eA eB mA mB unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 d)
    (hfDepth : f.depth = 0 := by rfl) :
    ShiftDyHolds S.shiftSites outDy unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) ∧
    ShiftMagHolds S.shiftSites outMag unspecified envS envHw M0 .fp32
      (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
  let ds : List SymTerm := d0 :: dsRest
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
  set mProd : 𝕜 := (mmaProdMagDy mA mB).toField
  set aProd : 𝕜 := (mmaProdAbsDy mA mB).toField
  set Astep : 𝕜 := g * ((n : 𝕜) * aProd) + sAbs
  set stepHi : 𝕜 := (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)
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
  have hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      (r : 𝕜) * stepHi + stepHi +
      (g * max (g ^ r * (1 + mProd) - 1) mProd + sRel) * ((r : 𝕜) * stepHi + stepHi) +
      (g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs) ≤ FloatFormat.fp32.maxFinite := by
    intro r hr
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
    have hgRFinal : g ^ (r + 1) ≤ (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField := hgRT.trans hgPowLe
    have hMagLe : g ^ (r + 1) * (1 + mProd) - 1 ≤
        (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * (1 + mProd) - 1 := by nlinarith
    have hHiLe : ((r + 1 : ℕ) : 𝕜) * stepHi ≤ (T : 𝕜) * stepHi := mul_le_mul_of_nonneg_right hrT hStepHi0
    have hMag0 : 0 ≤ g ^ (r + 1) * (1 + mProd) - 1 := by have : 1 ≤ g ^ (r + 1) := one_le_pow₀ hg1; nlinarith
    have hProdLe : (g ^ (r + 1) * (1 + mProd) - 1) * (((r + 1 : ℕ) : 𝕜) * stepHi) ≤
        ((dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * (1 + mProd) - 1) * ((T : 𝕜) * stepHi) :=
      mul_le_mul hMagLe hHiLe (mul_nonneg (Nat.cast_nonneg _) hStepHi0) (le_trans hMag0 hMagLe)
    have hAbsLe : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep ≤
        (T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * Astep := by
      have h1 : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) ≤ (T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField :=
        mul_le_mul hrT hgRFinal (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 hAstep0
    have hHiEq : (r : 𝕜) * stepHi + stepHi = ((r + 1 : ℕ) : 𝕜) * stepHi := by push_cast; ring
    rw [hMaxEq, hMagStep, hHiEq]
    linarith
  have hChain : ∀ (ls : List SymTerm) (tv : ℤ) (q : ℕ) (initTerm : SymTerm) (r : ℕ),
      r + ls.length ≤ T →
      (∀ d ∈ ls, UniformDotDyMagHolds S.shiftSites ty n eA eB mA mB unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 d) →
      (∀ vc : Val 𝕜, shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 initTerm = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), initTerm.hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ (r : 𝕜) * stepHi ∧
          |cHw - cEx| ≤ (g ^ r * (1 + mProd) - 1) * Mc + (r : 𝕜) * g ^ r * Astep) →
      ∀ vE : Val 𝕜, shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
          (mkMmaAccChain initTerm ls) = some vE →
        ∃ (ex hw M : 𝕜) (vH : Val 𝕜), (mkMmaAccChain initTerm ls).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
          |ex| ≤ M ∧ M ≤ ((r + ls.length : ℕ) : 𝕜) * stepHi ∧
          |hw - ex| ≤ (g ^ (r + ls.length) * (1 + mProd) - 1) * M + ((r + ls.length : ℕ) : 𝕜) * g ^ (r + ls.length) * Astep := by
    intro ls
    induction ls with
    | nil =>
      intro tv q initTerm r _ _ hInit vE hvE
      simpa [mkMmaAccChain] using hInit vE hvE
    | cons d rest ih =>
      intro tv q initTerm r hLen hDots hInit vE hvE
      have hr1 : r + 1 ≤ T := by simp only [List.length_cons] at hLen; omega
      have hCmag0 : 0 ≤ g ^ r * (1 + mProd) - 1 := by
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mProd)
        linarith
      have hCabs0 : 0 ≤ (r : 𝕜) * g ^ r * Astep :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by linarith) r)) hAstep0
      have hStep := mmaAcc_mag_step htc (hDots d (List.mem_cons_self ..)) hCmag0 hCabs0 (hStepMonotone r hr1) hInit
      have hNextInit : ∀ vc : Val 𝕜,
          shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 (.app2 .mmaAcc initTerm d) = some vc →
          ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), (SymTerm.app2 .mmaAcc initTerm d).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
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
      have hRes := ih tv q (.app2 .mmaAcc initTerm d) (r + 1)
        (by simp only [List.length_cons] at hLen; omega)
        (fun d' hd' => hDots d' (List.mem_cons_of_mem _ hd'))
        hNextInit vE hvE
      have hLenEq : r + 1 + rest.length = r + (d :: rest).length := by simp; omega
      rw [mkMmaAccChain, ← hLenEq]
      exact hRes
  generalize hgpEq : dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T = gPowDy at hgPowLe hMaxFinal hStepMonotone hWeak
  have hMagOut : ShiftMagHolds S.shiftSites
      ⟨(gPowDy.mul (Dy.one.add (mmaProdMagDy mA mB))).sub Dy.one,
       (((Dy.ofInt T).mul gPowDy).mul
         (((Dy.one.add (mmaStepRelDy n)).mul ((Dy.ofInt n).mul (mmaProdAbsDy mA mB))).add (mmaStepAbsDy ty n eA eB))),
       (Dy.ofInt (T * n)).mul (mA.magHi.mul mB.magHi)⟩
      unspecified envS envHw M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
    have hgPowGe1 : (1 : 𝕜) ≤ gPowDy.toField := (one_le_pow₀ hg1).trans hgPowLe
    refine ⟨by
              simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
              have := mul_le_mul_of_nonneg_right hgPowGe1 (by linarith only [hmProd0] : (0 : 𝕜) ≤ 1 + mProd)
              linarith only [this, hmProd0],
            by
              simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (zero_le_one.trans hgPowGe1)) hAstep0,
            by
              simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_mul, Int.cast_natCast]
              exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (Nat.cast_nonneg n)) (mul_nonneg hmAH0 hmBH0),
            fun vE hvE => ?_⟩
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have hrt := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) htNoR
    have hrk := readExpShift_eq_self_of_noRounding (sites := S.shiftSites) hkNoR
    rw [hrt, hrk] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
    simp only [shiftVal, hrt, hrk] at htEq hkEq
    rw [htEq, hkEq] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hvE
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hvE
        cases vt <;> try (simp [Fn2.evalVal] at hvE)
        cases vk <;> try (simp [Fn2.evalVal] at hvE)
        rename_i tv kv
        obtain ⟨hkv1, hkvN, htrips⟩ := hkLe kv hkE
        have hkvEq : (kv.toNat : ℤ) = kv := Int.toNat_of_nonneg (by omega)
        have hkvNat : kv.toNat ≤ N_max := by omega
        have hkvPos : 1 ≤ kv.toNat := by omega
        -- Induction on `q` with `1 ≤ q ≤ kv.toNat` (never reads `f.init`!)
        have hInd : ∀ (q : ℕ), 1 ≤ q → q ≤ kv.toNat →
            ∀ vq : Val 𝕜, envS0 (.carriedAt f.site f.reg.1 f.reg.2 tv q) = some vq →
              ∃ (ex hw M : 𝕜) (vH : Val 𝕜), envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv q) = some vH ∧
                FP.ofVal .fp32 vq = some (ex : ExtReal 𝕜) ∧
                FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
                |ex| ≤ M ∧ M ≤ ((q * ds.length : ℕ) : 𝕜) * stepHi ∧
                |hw - ex| ≤ (g ^ (q * ds.length) * (1 + mProd) - 1) * M +
                  ((q * ds.length : ℕ) : 𝕜) * g ^ (q * ds.length) * Astep := by
          intro q
          induction q with
          | zero => intro h1; omega
          | succ q ih =>
            intro _ hqLe vq hvq
            have hfk : ∀ (e : Var → Option (Val 𝕜)) (m : ℤ), foldKey e f.depth m = m := fun _ _ => by rw [hfDepth]; rfl
            have hqLtKv : (q : ℤ) < kv := by omega
            have hqLtN : q < N_max := by omega
            have hTripQ := htrips tv htE q hqLtKv
            obtain ⟨_, hstepS⟩ := hshRuns.2.2.2 f hf hth tv
            obtain ⟨_, _, hstepH⟩ := hruns.2.2.1 f hf hth tv
            simp only [hfk] at hstepS hstepH
            have hCast : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
            rw [hCast, hstepS (q : ℤ) (Int.natCast_nonneg q) hTripQ, hupd] at hvq
            have htvB := htIn tv htE
            have hshQ : EnvShiftAgree (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) :=
              hsh0.envAt f.depth tv q
            have hZeroInit : ∀ vc : Val 𝕜,
                shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 (.const 0) = some vc →
                ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), (SymTerm.const 0).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
                  FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
                  FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
                  |cEx| ≤ Mc ∧ Mc ≤ ((q * ds.length : ℕ) : 𝕜) * stepHi ∧
                  |cHw - cEx| ≤ (g ^ (q * ds.length) * (1 + mProd) - 1) * Mc +
                    ((q * ds.length : ℕ) : 𝕜) * g ^ (q * ds.length) * Astep := by
              intro vc hvc
              simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvc; subst hvc
              have hdec0 : FP.ofVal (𝕜 := 𝕜) .fp32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
                have h := decodeDy_sound (𝕜 := 𝕜) (F := .fp32) (z := 0) (d := ⟨0, -149⟩) (by decide)
                simpa [Dy.toField] using h
              have hA0 : (0 : 𝕜) ≤ ((q * ds.length : ℕ) : 𝕜) * g ^ (q * ds.length) * Astep :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) hAstep0
              exact ⟨0, 0, 0, .int 0, rfl, hdec0, hdec0, by simp,
                mul_nonneg (Nat.cast_nonneg _) hStepHi0, by simpa using hA0⟩
            have hBase : ∀ vc : Val 𝕜,
                shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
                  (.app3 .selp cFirst
                    (.app2 .mmaAcc (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) d0)
                    (.app2 .mmaAcc (.const 0) d0)) = some vc →
                ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜),
                  (SymTerm.app3 .selp cFirst
                    (.app2 .mmaAcc (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) d0)
                    (.app2 .mmaAcc (.const 0) d0)).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
                  FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
                  FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
                  |cEx| ≤ Mc ∧ Mc ≤ ((q * ds.length + 1 : ℕ) : 𝕜) * stepHi ∧
                  |cHw - cEx| ≤ (g ^ (q * ds.length + 1) * (1 + mProd) - 1) * Mc +
                    ((q * ds.length + 1 : ℕ) : 𝕜) * g ^ (q * ds.length + 1) * Astep := by
              intro vc hvc
              obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvc
              rw [shiftVal_of_noRounding hshQ hcNoR hcNe] at hcv
              have hcvHw : cFirst.hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some cv := by
                rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
              have hLen1 : q * ds.length + [d0].length ≤ T := by
                have h1 : q * ds.length + 1 ≤ (q + 1) * ds.length := by
                  simp only [ds, List.length_cons]; nlinarith
                have h2 : (q + 1) * ds.length ≤ T := by
                  simpa [T] using Nat.mul_le_mul_right ds.length (by omega : q + 1 ≤ N_max)
                simpa using h1.trans h2
              have hDot0 : ∀ d ∈ [d0], UniformDotDyMagHolds S.shiftSites ty n eA eB mA mB unspecified
                  (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 d := by
                intro d hd; simp only [List.mem_singleton] at hd; rw [hd]
                exact hds tv htvB q hqLtN d0 (List.mem_cons_self ..)
              split_ifs at hbr with h1
              · cases q with
                | zero =>
                  exfalso
                  exact checkAtIter0False_sound (𝕜 := 𝕜) hcZero cv (by simpa using hcv) h1
                | succ q' =>
                  have hSelf : ∀ vs : Val 𝕜,
                      shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv (q' + 1)) (envAt envHw0 f.depth tv (q' + 1)) M0
                        (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) = some vs →
                      ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜),
                        (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))).hwVal unspecified
                          (envAt envHw0 f.depth tv (q' + 1)) M0 = some vcHw ∧
                        FP.ofVal .fp32 vs = some (cEx : ExtReal 𝕜) ∧
                        FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
                        |cEx| ≤ Mc ∧ Mc ≤ (((q' + 1) * ds.length : ℕ) : 𝕜) * stepHi ∧
                        |cHw - cEx| ≤ (g ^ ((q' + 1) * ds.length) * (1 + mProd) - 1) * Mc +
                          (((q' + 1) * ds.length : ℕ) : 𝕜) * g ^ ((q' + 1) * ds.length) * Astep := by
                    intro vs hvs
                    have hneIt : Var.iter f.depth ≠ .tid := by intro h; cases h
                    have hneC1 : Var.carriedAt f.site f.reg.1 f.reg.2 tv (q' + 1) ≠ .tid := by intro h; cases h
                    have hneC2 : Var.carriedAt f.site f.reg.1 f.reg.2 tv (q' + 1) ≠ .iter f.depth := by intro h; cases h
                    have hneH1 : Var.carriedHwAt f.site f.reg.1 f.reg.2 tv (q' + 1) ≠ .tid := by intro h; cases h
                    have hneH2 : Var.carriedHwAt f.site f.reg.1 f.reg.2 tv (q' + 1) ≠ .iter f.depth := by intro h; cases h
                    simp only [shiftVal, readExpShift, shiftEvalVal, envAt, hneIt, hneC1, hneC2, ↓reduceIte,
                      Option.bind_eq_bind, Option.bind_some, Fn2.evalVal] at hvs
                    obtain ⟨ex, hw, M, vH, hH, rest⟩ := ih (by omega) (by omega) vs (by simpa using hvs)
                    have hH' : envHw0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv ((q' : ℤ) + 1)) = some vH := by
                      simpa using hH
                    refine ⟨ex, hw, M, vH, ?_, rest⟩
                    simp only [SymTerm.hwVal, envAt, hneIt, hneH1, hneH2, ↓reduceIte,
                      Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwEval, hH']
                  obtain ⟨ex, hw, M, vH, hH, rest⟩ :=
                    hChain [d0] tv (q' + 1) _ ((q' + 1) * ds.length) hLen1 hDot0 hSelf vc (by simpa [mkMmaAccChain] using hbr)
                  refine ⟨ex, hw, M, vH, ?_, rest⟩
                  conv_lhs => unfold SymTerm.hwVal
                  simp only [Option.bind_eq_bind, hcvHw, h1, ↓reduceIte, Option.bind_some]
                  simpa [mkMmaAccChain] using hH
              · obtain ⟨ex, hw, M, vH, hH, rest⟩ :=
                  hChain [d0] tv q (.const 0) (q * ds.length) hLen1 hDot0 hZeroInit vc (by simpa [mkMmaAccChain] using hbr)
                refine ⟨ex, hw, M, vH, ?_, rest⟩
                conv_lhs => unfold SymTerm.hwVal
                simp only [Option.bind_eq_bind, hcvHw, h1, ↓reduceIte, Option.bind_some]
                simpa [mkMmaAccChain] using hH
            have hLenR : (q * ds.length + 1) + dsRest.length ≤ T := by
              have heq : (q * ds.length + 1) + dsRest.length = (q + 1) * ds.length := by
                simp only [ds, List.length_cons]; ring
              rw [heq]
              simpa [T] using Nat.mul_le_mul_right ds.length (by omega : q + 1 ≤ N_max)
            obtain ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, hMhi, herr⟩ :=
              hChain dsRest tv q _ (q * ds.length + 1) hLenR
                (fun d hd => hds tv htvB q hqLtN d (List.mem_cons_of_mem _ hd)) hBase vq hvq
            have hMulEq : (q * ds.length + 1) + dsRest.length = (q + 1) * ds.length := by
              simp only [ds, List.length_cons]; ring
            rw [hCast, (hstepH (q : ℤ) (Int.natCast_nonneg q) hTripQ).2, hupd]
            exact ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, by simpa [hMulEq] using hMhi, by simpa [hMulEq] using herr⟩
        rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kv) rfl, ← hkvEq] at hvE
        obtain ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, hMhi, herr⟩ := hInd kv.toNat hkvPos le_rfl vE hvE
        have hrLeT : kv.toNat * ds.length ≤ T := Nat.mul_le_mul_right _ hkvNat
        have hrCast : ((kv.toNat * ds.length : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hrLeT
        have hgLeFinal : g ^ (kv.toNat * ds.length) ≤ gPowDy.toField :=
          (pow_le_pow_right₀ hg1 hrLeT).trans hgPowLe
        have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hexM
        refine ⟨ex, hw, M, vH, ?_, hofE, hofH, hexM, ?_, ?_⟩
        · simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, Option.bind_eq_bind, Option.bind_some,
            Fn2.hwEvalWithInf, Fn2.hwEval]
          rw [hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kv) rfl, ← hkvEq, hH]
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

/-! ## 6. Mathematical Integer (`Fn2.zbin`) Interval Evaluator for Loop Trip Counts -/

section ZIntInterval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Meet of all `S.cutValueRanges` intervals for cut site `cs`. -/
def cutValueIv (S : KernelNumericsSummary) (cs : Nat) : Option (ℤ × ℤ) :=
  match S.cutValueRanges.filter (fun (s, _, _) => s == cs) with
  | [] => none
  | (_, lo0, hi0) :: rest =>
    let (lo, hi) := rest.foldl (fun (a, b) (_, c, d) => (max a c, min b d)) (lo0, hi0)
    if lo ≤ hi then some (lo, hi) else none

private def zcmpIv (op : Cmp) (la ha lb hb : ℤ) : ℤ × ℤ :=
  let r? : Option Bool := match op with
    | .lt => if ha < lb then some true else if hb ≤ la then some false else none
    | .le => if ha ≤ lb then some true else if hb < la then some false else none
    | .gt => if hb < la then some true else if ha ≤ lb then some false else none
    | .ge => if hb ≤ la then some true else if ha < lb then some false else none
    | .eq => if la == ha && lb == hb && la == lb then some true
             else if ha < lb || hb < la then some false else none
    | .ne => if ha < lb || hb < la then some true
             else if la == ha && lb == hb && la == lb then some false else none
    | .num => some true
    | .nan => some false
  match r? with
  | some true => (1, 1)
  | some false => (0, 0)
  | none => (0, 1)

private def pbinIv (op : PBin) (la ha lb hb : ℤ) : ℤ × ℤ :=
  let aT := la == 1 && ha == 1; let aF := ha < 1 || 1 < la
  let bT := lb == 1 && hb == 1; let bF := hb < 1 || 1 < lb
  match op with
  | .and => if aT && bT then (1, 1) else if aF || bF then (0, 0) else (0, 1)
  | .or  => if aT || bT then (1, 1) else if aF && bF then (0, 0) else (0, 1)
  | .xor => if (aT && bF) || (aF && bT) then (1, 1) else if (aT && bT) || (aF && bF) then (0, 0) else (0, 1)

private theorem pbinIv_sound (op : PBin) {la ha lb hb x y : ℤ}
    (hx1 : la ≤ x) (hx2 : x ≤ ha) (hy1 : lb ≤ y) (hy2 : y ≤ hb) :
    (pbinIv op la ha lb hb).1 ≤ (if (match op with
      | .and => (x == 1) && (y == 1)
      | .or => (x == 1) || (y == 1)
      | .xor => (x == 1) != (y == 1)) then (1 : ℤ) else 0) ∧
    (if (match op with
      | .and => (x == 1) && (y == 1)
      | .or => (x == 1) || (y == 1)
      | .xor => (x == 1) != (y == 1)) then (1 : ℤ) else 0) ≤ (pbinIv op la ha lb hb).2 := by
  unfold pbinIv
  have h1 : (la == 1 && ha == 1) = true → x = 1 := fun h => by
    simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
  have h2 : (ha < 1 || 1 < la) = true → x ≠ 1 := fun h => by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
  have h3 : (lb == 1 && hb == 1) = true → y = 1 := fun h => by
    simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
  have h4 : (hb < 1 || 1 < lb) = true → y ≠ 1 := fun h => by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
  cases hx : (x == 1) <;> cases hy : (y == 1)
  all_goals
    have hxv : (if (x == 1) then x = 1 else x ≠ 1) := by
      cases h : (x == 1)
      · exact beq_eq_false_iff_ne.mp h
      · exact beq_iff_eq.mp h
    have hyv : (if (y == 1) then y = 1 else y ≠ 1) := by
      cases h : (y == 1)
      · exact beq_eq_false_iff_ne.mp h
      · exact beq_iff_eq.mp h
    rw [hx] at hxv; rw [hy] at hyv; simp only [Bool.false_eq_true, ↓reduceIte] at hxv hyv
    cases op <;> dsimp only <;>
      simp only [Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
        Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
        bne_self_eq_false, Bool.true_bne, Bool.false_bne, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;>
      simp_all only [Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte] <;>
      first | decide | (exfalso; grind)

/-- Pure kernel-reducible interval evaluator for mathematical integer expressions (`Fn2.zbin` over
`ZTy.int`, `Fn2.zcmp`, `Fn2.cutValue`, widening non-negative `Fn1.cvt`, non-wrapping `Fn2.ibin`,
`param`, `sreg`, `const`, `assumed`, `selp`, plus fallback to `evalIntIv` on pure `w64` PTX integer
subterms). Returns `(lo, hi, s64Wrapped)` where:
- `s64Wrapped = false`: raw `z` lies in `[lo, hi]`;
- `s64Wrapped = true`: `0 ≤ z < 2^64` and `toSigned .w64 z` lies in `[lo, hi]` (with `-2^63 ≤ lo` and `hi < 2^63`). -/
def evalZIntIv (S : KernelNumericsSummary) : SymTerm → Option (ℤ × ℤ × Bool)
  | .const z => some (z, z, false)
  | .var (.param off pw) => (S.intParamRange off pw).map fun (lo, hi) => (lo, hi, false)
  | .var (.sreg r) => (S.sregRanges.find? fun (r', _, _) => r' == r).map fun (_, lo, hi) => (lo, hi, false)
  | .app1 (.assumed _) a => evalZIntIv S a
  | .app1 .pnot a => do
    let (lo, hi, false) ← evalZIntIv S a | none
    some (1 - hi, 1 - lo, false)
  | .app1 (.cvt _ st _ dt dw) a => do
    if st.bits ≤ dt.bits && dt == dw then
      let (lo, hi, false) ← evalZIntIv S a | none
      if 0 ≤ lo && hi < 2 ^ (st.bits - 1) then some (lo, hi, false) else none
    else none
  | .app2 (.cutValue cs _) a b =>
    if ((evalZIntIv S a).isSome || isPureIntW S .w64 a) &&
       ((evalZIntIv S b).isSome || isPureIntW S .w64 b) then
      (cutValueIv S cs).map fun (lo, hi) => (lo, hi, false)
    else none
  | .app2 (.zcmp op) a b => do
    let (la, ha, false) ← evalZIntIv S a | none
    let (lb, hb, false) ← evalZIntIv S b | none
    let (lo, hi) := zcmpIv op la ha lb hb
    some (lo, hi, false)
  | .app2 (.setp op ⟨bk, w'⟩) a b => do
    let s' := bk == .s
    let (la, ha, wa) ← evalZIntIv S a
    let (lb, hb, wb) ← evalZIntIv S b
    if (wa || wb) && !(s' && w' == .w64) then none
    else if s' then
      let lim := fullIv w' true
      if lim.1 ≤ la && ha ≤ lim.2 && lim.1 ≤ lb && hb ≤ lim.2 then
        let (lo, hi) := zcmpIv op la ha lb hb
        some (lo, hi, false)
      else none
    else
      let (lo, hi) := zcmpIv op la ha lb hb
      some (lo, hi, false)
  | .app2 (.pbin op) a b => do
    let (la, ha, false) ← evalZIntIv S a | none
    let (lb, hb, false) ← evalZIntIv S b | none
    let (lo, hi) := pbinIv op la ha lb hb
    some (lo, hi, false)
  | .app2 (.zbin op .int) a b => do
    let (la, ha, false) ← evalZIntIv S a | none
    let (lb, hb, false) ← evalZIntIv S b | none
    match op with
    | .add => some (la + lb, ha + hb, false)
    | .sub => some (la - hb, ha - lb, false)
    | .mul =>
      let p1 := la * lb; let p2 := la * hb; let p3 := ha * lb; let p4 := ha * hb
      some (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4), false)
    | .ediv => if 1 ≤ lb && lb == hb then some (la / lb, ha / lb, false) else none
    | .max => some (max la lb, max ha hb, false)
    | .min => some (min la lb, min ha hb, false)
    | _ => none
  | .app2 (.ibin op ⟨bk, w'⟩) a c => do
    let s' := bk == .s
    let (la, ha, wa) ← evalZIntIv S a
    let (lc, hc, wc) ← evalZIntIv S c
    if (wa || wc) && !(s' && w' == .w64) then none
    else
      let lim := fullIv w' s'
      if lim.1 ≤ la && ha ≤ lim.2 && lim.1 ≤ lc && hc ≤ lim.2 then
        let (lo, hi) ← match op with
          | .add => some (la + lc, ha + hc)
          | .sub => some (la - hc, ha - lc)
          | .max => some (max la lc, max ha hc)
          | .min => some (min la lc, min ha hc)
          | .mulLo =>
            let p1 := la * lc; let p2 := la * hc; let p3 := ha * lc; let p4 := ha * hc
            some (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))
          | _ => none
        if 0 ≤ lo && hi < 2 ^ w'.bits then some (lo, hi, false)
        else if s' && w' == .w64 && lim.1 ≤ lo && hi ≤ lim.2 then some (lo, hi, true)
        else none
      else none
  | .app3 .selp c a b =>
    match evalZIntIv S c with
    | some (lc, hc, false) =>
      if lc == 1 && hc == 1 then evalZIntIv S a
      else if hc < 1 || 1 < lc then evalZIntIv S b
      else do
        let (la, ha, wa) ← evalZIntIv S a
        let (lb, hb, wb) ← evalZIntIv S b
        if wa == wb then some (min la lb, max ha hb, wa) else none
    | _ => do
      let (la, ha, wa) ← evalZIntIv S a
      let (lb, hb, wb) ← evalZIntIv S b
      if wa == wb then some (min la lb, max ha hb, wa) else none
  | t =>
    if isPureIntW S .w64 t then
      let r := evalIntIv S .w64 true t
      if 0 ≤ r.1 && r.2 < 2 ^ 63 then some (r.1, r.2, false) else none
    else none

private theorem mul_mem_corners {la ha lb hb x y : ℤ}
    (hxa : la ≤ x) (hxb : x ≤ ha) (hya : lb ≤ y) (hyb : y ≤ hb) :
    min (min (la * lb) (la * hb)) (min (ha * lb) (ha * hb)) ≤ x * y ∧
    x * y ≤ max (max (la * lb) (la * hb)) (max (ha * lb) (ha * hb)) := by
  have hx1 : min (la * y) (ha * y) ≤ x * y ∧ x * y ≤ max (la * y) (ha * y) := by
    by_cases hy0 : 0 ≤ y
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hxa hy0),
             le_max_of_le_right (mul_le_mul_of_nonneg_right hxb hy0)⟩
    · have hy' : y ≤ 0 := le_of_not_ge hy0
      exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hxb hy'),
             le_max_of_le_left (mul_le_mul_of_nonpos_right hxa hy')⟩
  have hla : min (la * lb) (la * hb) ≤ la * y ∧ la * y ≤ max (la * lb) (la * hb) := by
    by_cases h0 : 0 ≤ la
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hya h0),
             le_max_of_le_right (mul_le_mul_of_nonneg_left hyb h0)⟩
    · have h' : la ≤ 0 := le_of_not_ge h0
      exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hyb h'),
             le_max_of_le_left (mul_le_mul_of_nonpos_left hya h')⟩
  have hha : min (ha * lb) (ha * hb) ≤ ha * y ∧ ha * y ≤ max (ha * lb) (ha * hb) := by
    by_cases h0 : 0 ≤ ha
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hya h0),
             le_max_of_le_right (mul_le_mul_of_nonneg_left hyb h0)⟩
    · have h' : ha ≤ 0 := le_of_not_ge h0
      exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hyb h'),
             le_max_of_le_left (mul_le_mul_of_nonpos_left hya h')⟩
  omega

private theorem two_pow_bits_ge_pos (w : Width) : (0 : ℤ) < 2 ^ (w.bits - 1) ∧ 2 ^ w.bits = 2 * (2 : ℤ) ^ (w.bits - 1) := by
  cases w <;> decide

private theorem pow2_le_of_bits_le {w1 w2 : Width} (h : w1.bits ≤ w2.bits) :
    (2 : ℤ) ^ (w1.bits - 1) ≤ (2 : ℤ) ^ (w2.bits - 1) := by
  cases w1 <;> cases w2 <;> simp [Width.bits] at h ⊢ <;> decide

private theorem ity_read_of_mem_full (t : ITy) {x : ℤ}
    (h1 : (fullIv t.width (t.basic == .s)).1 ≤ x) (h2 : x ≤ (fullIv t.width (t.basic == .s)).2) :
    t.read x = x := by
  have hw := two_pow_bits_ge_pos t.width
  cases hb : t.basic with
  | s =>
    simp only [hb, beq_self_eq_true, fullIv, ↓reduceIte] at h1 h2
    simp only [ITy.read, hb, ↓reduceIte, toSigned]
    split_ifs <;> omega
  | u | b | f =>
    simp only [ITy.read, hb, reduceCtorEq, ↓reduceIte]

/-- Interpretation of an `evalZIntIv` result `(lo, hi, s64)` on an integer value `z`. -/
def ZIntIn (lo hi : ℤ) (s64 : Bool) (z : ℤ) : Prop :=
  if s64 then 0 ≤ z ∧ z < 2 ^ 64 ∧ lo ≤ toSigned .w64 z ∧ toSigned .w64 z ≤ hi
  else lo ≤ z ∧ z ≤ hi

private theorem zIntIn_read_ibin {bk : Basic} {w' : Width} {la ha z : ℤ} {wa : Bool}
    (hwa : wa = true → bk = .s ∧ w' = .w64)
    (h1 : (fullIv w' (bk == .s)).1 ≤ la) (h2 : ha ≤ (fullIv w' (bk == .s)).2)
    (hz : ZIntIn la ha wa z) :
    la ≤ (ITy.mk bk w').read z ∧ (ITy.mk bk w').read z ≤ ha := by
  cases wa with
  | false =>
    simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hz
    rw [ity_read_of_mem_full ⟨bk, w'⟩ (h1.trans hz.1) (hz.2.trans h2)]
    exact hz
  | true =>
    obtain ⟨rfl, rfl⟩ := hwa rfl
    simp only [ZIntIn, ↓reduceIte] at hz
    simpa [ITy.read] using ⟨hz.2.2.1, hz.2.2.2⟩

private theorem zIntIn_of_s64_mod {lo hi r : ℤ}
    (hlim1 : -(2 : ℤ) ^ 63 ≤ lo) (hlim2 : hi ≤ 2 ^ 63 - 1)
    (hr1 : lo ≤ r) (hr2 : r ≤ hi) :
    ZIntIn lo hi true (r % (2 : ℤ) ^ Width.w64.bits) := by
  have hbits : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := by decide
  have hm0 : 0 ≤ r % (2 : ℤ) ^ 64 := Int.emod_nonneg r (by decide)
  have hm1 : r % (2 : ℤ) ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos r (by decide)
  rw [hbits]
  simp only [ZIntIn, ↓reduceIte]
  refine ⟨hm0, hm1, ?_, ?_⟩
  · have hto : toSigned .w64 (r % (2 : ℤ) ^ 64) = r := by
      unfold toSigned
      by_cases hr0 : 0 ≤ r
      · have heq : r % (2 : ℤ) ^ 64 = r := Int.emod_eq_of_lt hr0 (by omega)
        rw [heq]; split_ifs <;> simp [Width.bits] at * <;> omega
      · have heq : r % (2 : ℤ) ^ 64 = r + 2 ^ 64 := by
          rw [← Int.add_emod_right r (2 ^ 64), Int.emod_eq_of_lt (by omega) (by omega)]
        rw [heq]; split_ifs <;> simp [Width.bits] at * <;> omega
    rw [hto]; exact hr1
  · have hto : toSigned .w64 (r % (2 : ℤ) ^ 64) = r := by
      unfold toSigned
      by_cases hr0 : 0 ≤ r
      · have heq : r % (2 : ℤ) ^ 64 = r := Int.emod_eq_of_lt hr0 (by omega)
        rw [heq]; split_ifs <;> simp [Width.bits] at * <;> omega
      · have heq : r % (2 : ℤ) ^ 64 = r + 2 ^ 64 := by
          rw [← Int.add_emod_right r (2 ^ 64), Int.emod_eq_of_lt (by omega) (by omega)]
        rw [heq]; split_ifs <;> simp [Width.bits] at * <;> omega
    rw [hto]; exact hr2

private theorem evalIntIvFallback_sound {S : KernelNumericsSummary} {envHw0 envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) {t : SymTerm} {lo hi : ℤ} {s64 : Bool}
    (hev : (if isPureIntW S .w64 t then
              let r := evalIntIv S .w64 true t
              if 0 ≤ r.1 && r.2 < 2 ^ 63 then some (r.1, r.2, false) else none
            else none) = some (lo, hi, s64))
    {v : Val ℝ} (hv : t.evalVal envHw M0 = some v) :
    ∃ z : ℤ, v = .int z ∧ ZIntIn lo hi s64 z := by
  dsimp only at hev
  split_ifs at hev with hp hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hev
    obtain ⟨hlo, hhi, rfl⟩ := hev
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨z, rfl, _, _⟩ := isPureIntW_sound hparams hint hagH hp hv
    have h1 := evalIntIv_nonneg64_sound hparams hint hagH hp
      (lo := (evalIntIv S .w64 true t).1) (hi := (evalIntIv S .w64 true t).2)
      (by simp only [decide_eq_true_eq]; exact ⟨le_refl _, le_refl _, hr.1, hr.2⟩) hv
    exact ⟨z, rfl, by simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte]; omega⟩

private theorem cutValueIv_sound {S : KernelNumericsSummary} {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hagH : EnvGlobalAgree envHw0 envHw)
    {cs : Nat} {lo hi za zb : ℤ} {v : Val ℝ}
    (hcut : cutValueIv S cs = some (lo, hi))
    (hv : envHw (.cutAt cs za zb) = some v) :
    ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  have hfold : ∀ (l : List (Nat × ℤ × ℤ)) (a b : ℤ),
      (∀ p ∈ l, p.1 = cs ∧ p ∈ S.cutValueRanges) →
      (∃ z : ℤ, v = .int z ∧ a ≤ z ∧ z ≤ b) →
      let (lo', hi') := l.foldl (fun (x, y) (_, c, d) => (max x c, min y d)) (a, b)
      ∃ z : ℤ, v = .int z ∧ lo' ≤ z ∧ z ≤ hi' := by
    intro l
    induction l with
    | nil => intro a b _ h; exact h
    | cons p ps ih =>
      intro a b hp ⟨z, hz, ha, hb⟩
      rcases p with ⟨s, c, d⟩
      have h0 := hp (s, c, d) (by simp)
      dsimp only at h0
      rcases h0 with ⟨rfl, hmem⟩
      obtain ⟨z', hz', hc, hd⟩ := (hparams.of_agree hagH).2.2.2.1 s c d hmem za zb v hv
      rw [hz] at hz'; injection hz' with hzEq; subst hzEq
      exact ih (max a c) (min b d) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        ⟨z, hz, max_le ha hc, le_min hb hd⟩
  unfold cutValueIv at hcut
  cases hfilt : S.cutValueRanges.filter (fun (s, _, _) => s == cs) with
  | nil => simp [hfilt] at hcut
  | cons p0 rest =>
    rcases p0 with ⟨s0, lo0, hi0⟩
    rw [hfilt] at hcut
    dsimp only at hcut
    split_ifs at hcut with hle
    simp only [Option.some.injEq] at hcut
    have hp0 : (s0, lo0, hi0) ∈ S.cutValueRanges.filter (fun (s, _, _) => s == cs) := by
      rw [hfilt]; simp
    rw [List.mem_filter] at hp0
    have hs0 : s0 = cs := by simpa using hp0.2
    subst hs0
    have hbase := (hparams.of_agree hagH).2.2.2.1 s0 lo0 hi0 hp0.1 za zb v hv
    have hrest : ∀ q ∈ rest, q.1 = s0 ∧ q ∈ S.cutValueRanges := by
      intro q hq
      have hqm : q ∈ S.cutValueRanges.filter (fun (s, _, _) => s == s0) := by
        rw [hfilt]; exact List.mem_cons_of_mem _ hq
      rw [List.mem_filter] at hqm
      exact ⟨by simpa using hqm.2, hqm.1⟩
    have hres := hfold rest lo0 hi0 hrest hbase
    have hlo : (rest.foldl (fun (x, y) (_, c, d) => (max x c, min y d)) (lo0, hi0)).1 = lo :=
      congrArg Prod.fst hcut
    have hhi : (rest.foldl (fun (x, y) (_, c, d) => (max x c, min y d)) (lo0, hi0)).2 = hi :=
      congrArg Prod.snd hcut
    simpa only [hlo, hhi] using hres

private theorem zcmpIv_sound (op : Cmp) {la ha lb hb za zb : ℤ}
    (hza1 : la ≤ za) (hza2 : za ≤ ha) (hzb1 : lb ≤ zb) (hzb2 : zb ≤ hb) :
    (zcmpIv op la ha lb hb).1 ≤ (if op.eval za zb then (1 : ℤ) else 0) ∧
    (if op.eval za zb then (1 : ℤ) else 0) ≤ (zcmpIv op la ha lb hb).2 := by
  cases op <;> simp only [zcmpIv, Cmp.eval]
  · -- eq
    by_cases h1 : (la == ha && lb == hb && la == lb) = true
    · simp only [h1, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have : za = zb := by omega
      simp [this]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (ha < lb || hb < la) = true
      · simp only [h2, ↓reduceIte]; simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
        have : za ≠ zb := by omega
        simp [this]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · -- ne
    by_cases h1 : (ha < lb || hb < la) = true
    · simp only [h1, ↓reduceIte]; simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
      have : za ≠ zb := by omega
      simp [this]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (la == ha && lb == hb && la == lb) = true
      · simp only [h2, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at h2
        have : za = zb := by omega
        simp [this]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · -- lt
    split_ifs <;> simp_all <;> omega
  · -- le
    split_ifs <;> simp_all <;> omega
  · -- gt
    split_ifs <;> simp_all <;> omega
  · -- ge
    split_ifs <;> simp_all <;> omega
  · -- num
    simp
  · -- nan
    simp

set_option maxHeartbeats 800000 in
/-- Soundness of `evalZIntIv`: any value produced by `t.evalVal envHw M0` is an integer satisfying `ZIntIn`. -/
theorem evalZIntIv_sound {S : KernelNumericsSummary} {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) :
    ∀ {t : SymTerm} {lo hi : ℤ} {s64 : Bool}, evalZIntIv S t = some (lo, hi, s64) →
      ∀ {v : Val ℝ}, t.evalVal envHw M0 = some v → ∃ z : ℤ, v = .int z ∧ ZIntIn lo hi s64 z := by
  intro t
  induction t with
  | const c =>
    intro lo hi s64 hev v hv
    simp only [evalZIntIv, Option.some.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, rfl, rfl⟩ := hev
    simp only [SymTerm.evalVal, Option.some.injEq] at hv
    exact ⟨c, hv.symm, by simp [ZIntIn]⟩
  | unknown =>
    intro lo hi s64 hev
    simp [evalZIntIv, isPureIntW] at hev
  | var v =>
    intro lo hi s64 hev val hv
    cases v with
    | param off pw =>
      simp only [evalZIntIv, Option.map_eq_some_iff] at hev
      obtain ⟨⟨lo', hi'⟩, hfind, hmk⟩ := hev
      injection hmk with hloEq hrest; injection hrest with hhiEq hs64
      subst hloEq; subst hhiEq; subst hs64
      obtain ⟨z, rfl, h1, h2⟩ := (hparams.of_agree hagH).2.1 off pw lo' hi' hfind val hv
      exact ⟨z, rfl, by simp [ZIntIn, h1, h2]⟩
    | sreg r =>
      simp only [evalZIntIv, Option.map_eq_some_iff] at hev
      obtain ⟨⟨r', lo', hi'⟩, hfind, hmk⟩ := hev
      injection hmk with hloEq hrest; injection hrest with hhiEq hs64
      subst hloEq; subst hhiEq; subst hs64
      have hmem := List.mem_of_find?_eq_some hfind
      have hrEq : r' = r := by simpa using List.find?_some hfind
      rw [hrEq] at hmem
      obtain ⟨z, rfl, h1, h2⟩ := (hparams.of_agree hagH).2.2.1 r lo' hi' hmem val hv
      exact ⟨z, rfl, by simp [ZIntIn, h1, h2]⟩
    | _ => simp [evalZIntIv, isPureIntW] at hev
  | app1 f a iha =>
    intro lo hi s64 hev val hv
    cases f with
    | assumed s =>
      simp only [evalZIntIv] at hev
      simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
      cases ha : a.evalVal envHw M0 with
      | none => simp [ha] at hv
      | some va =>
        rw [ha, Option.bind_some] at hv
        simp only [Fn1.evalVal, Option.some.injEq] at hv; subst hv
        exact iha hev ha
    | pnot =>
      simp only [evalZIntIv, Option.bind_eq_bind] at hev
      cases hra : evalZIntIv S a with
      | none => simp [hra] at hev
      | some r =>
        obtain ⟨r1, r2, rw⟩ := r
        cases rw with
        | true => simp [hra] at hev
        | false =>
          rw [hra, Option.bind_some] at hev
          dsimp only at hev
          simp only [Option.some.injEq, Prod.mk.injEq] at hev
          obtain ⟨rfl, rfl, rfl⟩ := hev
          simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
          cases hva : a.evalVal envHw M0 with
          | none => simp [hva] at hv
          | some va =>
            rw [hva, Option.bind_some] at hv
            obtain ⟨za, rfl, hza⟩ := iha hra hva
            simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hza
            simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
              Option.map_some, Option.some.injEq] at hv
            exact ⟨1 - za, hv.symm, by simp [ZIntIn]; omega⟩
    | cvt ss st sd dt dw =>
      simp only [evalZIntIv, Option.bind_eq_bind] at hev
      split_ifs at hev with hbits
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbits
        cases hra : evalZIntIv S a with
        | none => simp [hra] at hev
        | some r =>
          obtain ⟨r1, r2, rw⟩ := r
          cases rw with
          | true => simp [hra] at hev
          | false =>
            rw [hra, Option.bind_some] at hev
            dsimp only at hev
            split_ifs at hev with hrng
            · simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl, rfl⟩ := hev
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
              simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
              cases hva : a.evalVal envHw M0 with
              | none => simp [hva] at hv
              | some va =>
                rw [hva, Option.bind_some] at hv
                obtain ⟨za, rfl, hza⟩ := iha hra hva
                simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hza
                have hst := two_pow_bits_ge_pos st
                have hdt := two_pow_bits_ge_pos dt
                have hpowLe := pow2_le_of_bits_le hbits.1
                have hdwEq : dw = dt := hbits.2.symm
                rw [hdwEq] at hv
                simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
                  Option.map_some, Option.some.injEq] at hv
                have hmodSt : za % (2 : ℤ) ^ st.bits = za := Int.emod_eq_of_lt (by omega) (by omega)
                have htoS : toSigned st za = za := by unfold toSigned; split_ifs <;> omega
                have hmodDt : za % (2 : ℤ) ^ dt.bits = za := Int.emod_eq_of_lt (by omega) (by omega)
                rw [hmodSt] at hv
                cases ss <;> simp only [htoS, hmodDt, Bool.false_eq_true, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hv
                · exact ⟨za, hv.symm, by simp [ZIntIn, hza.1, hza.2]⟩
                · exact ⟨za, hv.symm, by simp [ZIntIn, hza.1, hza.2]⟩
    | _ =>
      simp only [evalZIntIv] at hev
      exact evalIntIvFallback_sound hparams hint hagH hev hv
  | app2 f a b iha ihb =>
    intro lo hi s64 hev val hv
    cases f with
    | cutValue cs cw =>
      simp only [evalZIntIv] at hev
      split_ifs at hev with hargs
      simp only [Option.map_eq_some_iff] at hev
      obtain ⟨⟨lo', hi'⟩, hcut, hmk⟩ := hev
      injection hmk with hloEq hrest; injection hrest with hhiEq hs64
      subst hloEq; subst hhiEq; subst hs64
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists] at hargs
      simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
      cases hva : a.evalVal envHw M0 with
      | none => simp [hva] at hv
      | some va =>
        rw [hva, Option.bind_some] at hv
        cases hvb : b.evalVal envHw M0 with
        | none => simp [hvb] at hv
        | some vb =>
          rw [hvb, Option.bind_some] at hv
          have hza : ∃ za : ℤ, va = .int za := by
            rcases hargs.1 with ⟨⟨la, ha, wa⟩, hra⟩ | hp
            · obtain ⟨za, hEq, _⟩ := iha hra hva; exact ⟨za, hEq⟩
            · obtain ⟨za, hEq, _, _⟩ := isPureIntW_sound hparams hint hagH hp hva; exact ⟨za, hEq⟩
          have hzb : ∃ zb : ℤ, vb = .int zb := by
            rcases hargs.2 with ⟨⟨lb, hb, wb⟩, hrb⟩ | hp
            · obtain ⟨zb, hEq, _⟩ := ihb hrb hvb; exact ⟨zb, hEq⟩
            · obtain ⟨zb, hEq, _, _⟩ := isPureIntW_sound hparams hint hagH hp hvb; exact ⟨zb, hEq⟩
          obtain ⟨za, rfl⟩ := hza
          obtain ⟨zb, rfl⟩ := hzb
          simp only [Fn2.evalVal] at hv
          obtain ⟨z, rfl, h1, h2⟩ := cutValueIv_sound hparams hagH hcut hv
          exact ⟨z, rfl, by simp [ZIntIn, h1, h2]⟩
    | zcmp op =>
      simp only [evalZIntIv, Option.bind_eq_bind] at hev
      cases hra : evalZIntIv S a with
      | none => simp [hra] at hev
      | some ra =>
        obtain ⟨ra1, ra2, rwa⟩ := ra
        cases rwa with
        | true => simp [hra] at hev
        | false =>
          rw [hra, Option.bind_some] at hev
          dsimp only at hev
          cases hrb : evalZIntIv S b with
          | none => simp [hrb] at hev
          | some rb =>
            obtain ⟨rb1, rb2, rwb⟩ := rb
            cases rwb with
            | true => simp [hrb] at hev
            | false =>
              rw [hrb, Option.bind_some] at hev
              dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl, rfl⟩ := hev
              simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
              cases hva : a.evalVal envHw M0 with
              | none => simp [hva] at hv
              | some va =>
                rw [hva, Option.bind_some] at hv
                cases hvb : b.evalVal envHw M0 with
                | none => simp [hvb] at hv
                | some vb =>
                  rw [hvb, Option.bind_some] at hv
                  obtain ⟨za, rfl, hza⟩ := iha hra hva
                  obtain ⟨zb, rfl, hzb⟩ := ihb hrb hvb
                  simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hza hzb
                  simp only [Fn2.evalVal, Option.some.injEq] at hv
                  have hzc := zcmpIv_sound op hza.1 hza.2 hzb.1 hzb.2
                  exact ⟨if op.eval za zb then 1 else 0, hv.symm, by
                    simpa only [ZIntIn, Bool.false_eq_true, ↓reduceIte] using hzc⟩
    | setp op t =>
      rcases t with ⟨bk, w'⟩
      simp only [evalZIntIv, Option.bind_eq_bind] at hev
      cases hra : evalZIntIv S a with
      | none => simp [hra] at hev
      | some ra =>
        obtain ⟨ra1, ra2, wa⟩ := ra
        rw [hra, Option.bind_some] at hev
        cases hrb : evalZIntIv S b with
        | none => simp [hrb] at hev
        | some rb =>
          obtain ⟨rb1, rb2, wb⟩ := rb
          rw [hrb, Option.bind_some] at hev
          dsimp only at hev
          split_ifs at hev with hwrap hs' hlim
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
            have hbk : bk = .s := beq_iff_eq.mp hs'
            subst hbk
            have hwa : wa = true → Basic.s = .s ∧ w' = .w64 := fun h => by
              rw [h, Bool.true_or, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hwrap
              simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq] at hwrap; exact ⟨rfl, hwrap⟩
            have hwb : wb = true → Basic.s = .s ∧ w' = .w64 := fun h => by
              rw [h, Bool.or_true, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hwrap
              simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq] at hwrap; exact ⟨rfl, hwrap⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            obtain ⟨rfl, rfl, rfl⟩ := hev
            simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
            cases hva : a.evalVal envHw M0 with
            | none => simp [hva] at hv
            | some va =>
              rw [hva, Option.bind_some] at hv
              cases hvb : b.evalVal envHw M0 with
              | none => simp [hvb] at hv
              | some vb =>
                rw [hvb, Option.bind_some] at hv
                obtain ⟨za, rfl, hza⟩ := iha hra hva
                obtain ⟨zb, rfl, hzb⟩ := ihb hrb hvb
                have hreadA := zIntIn_read_ibin hwa hlim.1.1.1 hlim.1.1.2 hza
                have hreadB := zIntIn_read_ibin hwb hlim.1.2 hlim.2 hzb
                simp only [ITy.read, ↓reduceIte] at hreadA hreadB
                simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                  ↓reduceIte, Option.map_some, Option.some.injEq] at hv
                have hzc := zcmpIv_sound op hreadA.1 hreadA.2 hreadB.1 hreadB.2
                exact ⟨if op.eval (toSigned w' za) (toSigned w' zb) then 1 else 0, hv.symm, by
                  simpa only [ZIntIn, Bool.false_eq_true, ↓reduceIte] using hzc⟩
          · simp only [Option.some.injEq, Prod.mk.injEq] at hev
            obtain ⟨rfl, rfl, rfl⟩ := hev
            have hbkNe : bk ≠ .s := fun h => hs' (beq_iff_eq.mpr h)
            have hwaF : wa = false := by
              cases wa
              · rfl
              · simp [hs'] at hwrap
            have hwbF : wb = false := by
              cases wb
              · rfl
              · simp [hs'] at hwrap
            subst hwaF; subst hwbF
            simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
            cases hva : a.evalVal envHw M0 with
            | none => simp [hva] at hv
            | some va =>
              rw [hva, Option.bind_some] at hv
              cases hvb : b.evalVal envHw M0 with
              | none => simp [hvb] at hv
              | some vb =>
                rw [hvb, Option.bind_some] at hv
                obtain ⟨za, rfl, hza⟩ := iha hra hva
                obtain ⟨zb, rfl, hzb⟩ := ihb hrb hvb
                simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hza hzb
                simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                  hbkNe, ↓reduceIte, Option.map_some, Option.some.injEq] at hv
                have hzc := zcmpIv_sound op hza.1 hza.2 hzb.1 hzb.2
                exact ⟨if op.eval za zb then 1 else 0, hv.symm, by
                  simpa only [ZIntIn, Bool.false_eq_true, ↓reduceIte] using hzc⟩
    | pbin op =>
      simp only [evalZIntIv, Option.bind_eq_bind] at hev
      cases hra : evalZIntIv S a with
      | none => simp [hra] at hev
      | some ra =>
        obtain ⟨ra1, ra2, rwa⟩ := ra
        cases rwa with
        | true => simp [hra] at hev
        | false =>
          rw [hra, Option.bind_some] at hev
          dsimp only at hev
          cases hrb : evalZIntIv S b with
          | none => simp [hrb] at hev
          | some rb =>
            obtain ⟨rb1, rb2, rwb⟩ := rb
            cases rwb with
            | true => simp [hrb] at hev
            | false =>
              rw [hrb, Option.bind_some] at hev
              dsimp only at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              obtain ⟨rfl, rfl, rfl⟩ := hev
              simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
              cases hva : a.evalVal envHw M0 with
              | none => simp [hva] at hv
              | some va =>
                rw [hva, Option.bind_some] at hv
                cases hvb : b.evalVal envHw M0 with
                | none => simp [hvb] at hv
                | some vb =>
                  rw [hvb, Option.bind_some] at hv
                  obtain ⟨za, rfl, hza⟩ := iha hra hva
                  obtain ⟨zb, rfl, hzb⟩ := ihb hrb hvb
                  simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hza hzb
                  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                    Option.map_some, Option.some.injEq] at hv
                  have hpb := pbinIv_sound op hza.1 hza.2 hzb.1 hzb.2
                  exact ⟨_, hv.symm, by simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte]; cases op <;> exact hpb⟩
    | zbin op zty =>
      cases zty with
      | nat =>
        simp only [evalZIntIv] at hev
        exact evalIntIvFallback_sound hparams hint hagH hev hv
      | int =>
        simp only [evalZIntIv, Option.bind_eq_bind] at hev
        cases hra : evalZIntIv S a with
        | none => simp [hra] at hev
        | some ra =>
          obtain ⟨ra1, ra2, rwa⟩ := ra
          cases rwa with
          | true => simp [hra] at hev
          | false =>
            rw [hra, Option.bind_some] at hev
            dsimp only at hev
            cases hrb : evalZIntIv S b with
            | none => simp [hrb] at hev
            | some rb =>
              obtain ⟨rb1, rb2, rwb⟩ := rb
              cases rwb with
              | true => simp [hrb] at hev
              | false =>
                rw [hrb, Option.bind_some] at hev
                dsimp only at hev
                simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
                cases hva : a.evalVal envHw M0 with
                | none => simp [hva] at hv
                | some va =>
                  rw [hva, Option.bind_some] at hv
                  cases hvb : b.evalVal envHw M0 with
                  | none => simp [hvb] at hv
                  | some vb =>
                    rw [hvb, Option.bind_some] at hv
                    obtain ⟨za, rfl, hza⟩ := iha hra hva
                    obtain ⟨zb, rfl, hzb⟩ := ihb hrb hvb
                    simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hza hzb
                    simp only [Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte] at hv
                    cases op with
                    | add =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      obtain ⟨rfl, rfl, rfl⟩ := hev
                      simp only [Option.map_some, Option.some.injEq] at hv
                      exact ⟨za + zb, hv.symm, by simp [ZIntIn]; omega⟩
                    | sub =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      obtain ⟨rfl, rfl, rfl⟩ := hev
                      simp only [Option.map_some, Option.some.injEq] at hv
                      exact ⟨za - zb, hv.symm, by simp [ZIntIn]; omega⟩
                    | mul =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      obtain ⟨rfl, rfl, rfl⟩ := hev
                      simp only [Option.map_some, Option.some.injEq] at hv
                      have hm := mul_mem_corners hza.1 hza.2 hzb.1 hzb.2
                      exact ⟨za * zb, hv.symm, by simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte]; exact hm⟩
                    | ediv =>
                      split_ifs at hev with hdiv
                      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev
                        obtain ⟨rfl, rfl, rfl⟩ := hev
                        simp only [Option.map_some, Option.some.injEq] at hv
                        have hzbEq : zb = rb1 := by omega
                        rw [hzbEq] at hv
                        exact ⟨za / rb1, hv.symm, by
                          simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte]
                          exact ⟨Int.ediv_le_ediv (by omega) hza.1, Int.ediv_le_ediv (by omega) hza.2⟩⟩
                    | max =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      obtain ⟨rfl, rfl, rfl⟩ := hev
                      simp only [Option.map_some, Option.some.injEq] at hv
                      exact ⟨max za zb, hv.symm, by simp [ZIntIn]; omega⟩
                    | min =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev
                      obtain ⟨rfl, rfl, rfl⟩ := hev
                      simp only [Option.map_some, Option.some.injEq] at hv
                      exact ⟨min za zb, hv.symm, by simp [ZIntIn]; omega⟩
                    | _ => cases hev
    | ibin op t =>
      rcases t with ⟨bk, w'⟩
      simp only [evalZIntIv, Option.bind_eq_bind] at hev
      cases hra : evalZIntIv S a with
      | none => simp [hra] at hev
      | some ra =>
        obtain ⟨ra1, ra2, wa⟩ := ra
        rw [hra, Option.bind_some] at hev
        cases hrb : evalZIntIv S b with
        | none => simp [hrb] at hev
        | some rb =>
          obtain ⟨rb1, rb2, wb⟩ := rb
          rw [hrb, Option.bind_some] at hev
          dsimp only at hev
          split_ifs at hev with hwrap hlim
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
            have hs64Of : ∀ x : Bool, (x = true → ¬((x || false) && !(bk == .s && w' == .w64)) = true) → True := fun _ _ => trivial
            have hwa : wa = true → bk = .s ∧ w' = .w64 := fun h => by
              rw [h, Bool.true_or, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hwrap
              simp only [Bool.and_eq_true, beq_iff_eq] at hwrap; exact hwrap
            have hwb : wb = true → bk = .s ∧ w' = .w64 := fun h => by
              rw [h, Bool.or_true, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hwrap
              simp only [Bool.and_eq_true, beq_iff_eq] at hwrap; exact hwrap
            simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
            cases hva : a.evalVal envHw M0 with
            | none => simp [hva] at hv
            | some va =>
              rw [hva, Option.bind_some] at hv
              cases hvb : b.evalVal envHw M0 with
              | none => simp [hvb] at hv
              | some vb =>
                rw [hvb, Option.bind_some] at hv
                obtain ⟨za, rfl, hza⟩ := iha hra hva
                obtain ⟨zb, rfl, hzb⟩ := ihb hrb hvb
                have hreadA := zIntIn_read_ibin hwa hlim.1.1.1 hlim.1.1.2 hza
                have hreadB := zIntIn_read_ibin hwb hlim.1.2 hlim.2 hzb
                set xa := (ITy.mk bk w').read za
                set xb := (ITy.mk bk w').read zb
                simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval] at hv
                have finish : ∀ r lo' hi' : ℤ,
                    lo' ≤ r → r ≤ hi' →
                    (if 0 ≤ lo' && hi' < 2 ^ w'.bits then some (lo', hi', false)
                     else if (bk == .s) && (w' == .w64) && (fullIv w' (bk == .s)).1 ≤ lo' && hi' ≤ (fullIv w' (bk == .s)).2
                       then some (lo', hi', true) else none) = some (lo, hi, s64) →
                    Val.int (r % 2 ^ w'.bits) = val →
                    ∃ z : ℤ, val = .int z ∧ ZIntIn lo hi s64 z := by
                  intro r lo' hi' hr1 hr2 hif hveq
                  split_ifs at hif with hrng hs64c
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
                    simp only [Option.some.injEq, Prod.mk.injEq] at hif
                    obtain ⟨rfl, rfl, rfl⟩ := hif
                    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hveq
                    exact ⟨r, hveq.symm, by simp [ZIntIn, hr1, hr2]⟩
                  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs64c
                    simp only [Option.some.injEq, Prod.mk.injEq] at hif
                    obtain ⟨rfl, rfl, rfl⟩ := hif
                    obtain ⟨⟨⟨rfl, rfl⟩, hfl1⟩, hfl2⟩ := hs64c
                    simp only [fullIv, beq_self_eq_true, ↓reduceIte, Width.bits] at hfl1 hfl2
                    exact ⟨r % 2 ^ Width.w64.bits, hveq.symm, zIntIn_of_s64_mod hfl1 hfl2 hr1 hr2⟩
                cases op with
                | add =>
                  simp only [Option.bind_some] at hev
                  simp only [IBin.eval, Option.map_some, Option.some.injEq] at hv
                  exact finish (xa + xb) (ra1 + rb1) (ra2 + rb2) (by omega) (by omega) hev hv
                | sub =>
                  simp only [Option.bind_some] at hev
                  simp only [IBin.eval, Option.map_some, Option.some.injEq] at hv
                  exact finish (xa - xb) (ra1 - rb2) (ra2 - rb1) (by omega) (by omega) hev hv
                | max =>
                  simp only [Option.bind_some] at hev
                  simp only [IBin.eval, Option.map_some, Option.some.injEq] at hv
                  exact finish (max xa xb) (max ra1 rb1) (max ra2 rb2) (by omega) (by omega) hev hv
                | min =>
                  simp only [Option.bind_some] at hev
                  simp only [IBin.eval, Option.map_some, Option.some.injEq] at hv
                  exact finish (min xa xb) (min ra1 rb1) (min ra2 rb2) (by omega) (by omega) hev hv
                | mulLo =>
                  simp only [Option.bind_some] at hev
                  simp only [IBin.eval, Option.map_some, Option.some.injEq] at hv
                  have hm := mul_mem_corners hreadA.1 hreadA.2 hreadB.1 hreadB.2
                  exact finish (xa * xb) _ _ hm.1 hm.2 hev hv
                | _ => simp at hev
    | _ =>
      simp only [evalZIntIv] at hev
      exact evalIntIvFallback_sound hparams hint hagH hev hv
  | app3 f c a b ihc iha ihb =>
    intro lo hi s64 hev val hv
    cases f with
    | selp =>
      have hBoth : (do
          let (la, ha, wa) ← evalZIntIv S a
          let (lb, hb, wb) ← evalZIntIv S b
          if wa == wb then some (min la lb, max ha hb, wa) else none) = some (lo, hi, s64) →
          ∃ z : ℤ, val = .int z ∧ ZIntIn lo hi s64 z := by
        intro hB
        simp only [Option.bind_eq_bind] at hB
        cases hra : evalZIntIv S a with
        | none => simp [hra] at hB
        | some ra =>
          obtain ⟨ra1, ra2, wa⟩ := ra
          rw [hra, Option.bind_some] at hB
          cases hrb : evalZIntIv S b with
          | none => simp [hrb] at hB
          | some rb =>
            obtain ⟨rb1, rb2, wb⟩ := rb
            rw [hrb, Option.bind_some] at hB
            dsimp only at hB
            split_ifs at hB with heqw
            · simp only [beq_iff_eq] at heqw; subst heqw
              simp only [Option.some.injEq, Prod.mk.injEq] at hB
              obtain ⟨rfl, rfl, rfl⟩ := hB
              simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
              cases hc : c.evalVal envHw M0 with
              | none => simp [hc] at hv
              | some vc =>
                rw [hc, Option.bind_some] at hv
                split_ifs at hv
                · obtain ⟨z, rfl, h1⟩ := iha hra hv
                  exact ⟨z, rfl, by cases wa <;> simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega⟩
                · obtain ⟨z, rfl, h1⟩ := ihb hrb hv
                  exact ⟨z, rfl, by cases wa <;> simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> omega⟩
      simp only [evalZIntIv] at hev
      cases hrc : evalZIntIv S c with
      | none => rw [hrc] at hev; exact hBoth hev
      | some rc =>
        obtain ⟨lc, hc, wc⟩ := rc
        cases wc with
        | true => rw [hrc] at hev; exact hBoth hev
        | false =>
          rw [hrc] at hev
          dsimp only at hev
          split_ifs at hev with h1 h2
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
            cases hvc : c.evalVal envHw M0 with
            | none => simp [hvc] at hv
            | some vc =>
              rw [hvc, Option.bind_some] at hv
              obtain ⟨zc, rfl, hzc⟩ := ihc hrc hvc
              simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzc
              have hzc1 : zc = 1 := by omega
              subst hzc1
              simp only [↓reduceIte] at hv
              exact iha hev hv
          · simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
            simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
            cases hvc : c.evalVal envHw M0 with
            | none => simp [hvc] at hv
            | some vc =>
              rw [hvc, Option.bind_some] at hv
              obtain ⟨zc, rfl, hzc⟩ := ihc hrc hvc
              simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzc
              have hzcNe : Val.int (𝕜 := ℝ) zc ≠ .int 1 := by
                intro heq; injection heq with hzi; omega
              simp only [hzcNe, ↓reduceIte] at hv
              exact ihb hev hv
          · exact hBoth hev
    | _ =>
      simp only [evalZIntIv] at hev
      exact evalIntIvFallback_sound hparams hint hagH hev hv

/-- `evalZIntIv` with fallback to pure 64-bit signed `evalIntIv` (handles arbitrary 32-bit signed
negatives and `cvt.u64.s32` sign-extensions clamped by `max.s64 0`). -/
def evalZIntIvOrPure (S : KernelNumericsSummary) (t : SymTerm) : Option (ℤ × ℤ × Bool) :=
  match evalZIntIv S t with
  | some r => some r
  | none =>
    if isPureIntW S .w64 t then
      let r := evalIntIv S .w64 true t
      if 0 ≤ r.1 && r.2 < 2 ^ 63 then some (r.1, r.2, false) else none
    else none

theorem evalZIntIvOrPure_sound {S : KernelNumericsSummary} {envHw0 envHw : Var → Option (Val ℝ)}
    {M0 : Mem ℝ} (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) {t : SymTerm} {lo hi : ℤ} {s64 : Bool}
    (hev : evalZIntIvOrPure S t = some (lo, hi, s64))
    {v : Val ℝ} (hv : t.evalVal envHw M0 = some v) :
    ∃ z : ℤ, v = .int z ∧ ZIntIn lo hi s64 z := by
  unfold evalZIntIvOrPure at hev
  cases h : evalZIntIv S t with
  | some r =>
    rw [h] at hev; injection hev with hEq; subst hEq
    exact evalZIntIv_sound hparams hint hagH h hv
  | none =>
    rw [h] at hev
    exact evalIntIvFallback_sound hparams hint hagH hev hv

/-- Decidable check that `evalZIntIvOrPure S t` bounds `t` exactly inside `[0, N_max]` (`s64Wrapped = false`). -/
def checkZIntIvLe (S : KernelNumericsSummary) (t : SymTerm) (N_max : ℕ) : Bool :=
  match evalZIntIvOrPure S t with
  | some (lo, hi, false) => decide (0 ≤ lo ∧ hi ≤ (N_max : ℤ))
  | _ => false

/-- General fold trip-count bound bridge via `evalZIntIvOrPure` (supports mixed `Fn2.ibin` + `Fn2.zbin`
trip counts such as `FlashAttnBwdSm90`'s `(max(0, ((seqlen_q + 80 - 1) / 80) - 1)) + 1`). -/
theorem foldCall_hkLe_of_zTrips {S : KernelNumericsSummary} {N_max : ℕ}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm}
    (htrips : f.trips = some kArg)
    (hnoLoc : noLocalVars kArg = true)
    (hchk : checkZIntIvLe S kArg N_max = true) :
    ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n := by
  unfold checkZIntIvLe at hchk
  cases hev : evalZIntIvOrPure S kArg with
  | none => simp [hev] at hchk
  | some r =>
    obtain ⟨lo, hi, sw⟩ := r
    cases sw with
    | true => simp [hev] at hchk
    | false =>
      rw [hev] at hchk
      simp only [decide_eq_true_eq] at hchk
      intro kv hkv
      obtain ⟨z, hzEq, hzn⟩ := evalZIntIvOrPure_sound hparams hint hagH hev hkv
      injection hzEq with hz; subst hz
      simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzn
      refine ⟨hchk.1.trans hzn.1, hzn.2.trans hchk.2, fun tv _ j hj n hn => ?_⟩
      rw [htrips, Option.bind_some] at hn
      rw [evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl envHw0).envAt f.depth tv j) hnoLoc] at hn
      rw [evalVal_eq_of_noLocalVars hagH hnoLoc] at hkv
      rw [hkv, Option.some.injEq, Val.int.injEq] at hn
      omega

/-- Decidable check that `evalZIntIvOrPure S t` bounds `t` inside `[N_min, N_max]` (`s64Wrapped = false`). -/
def checkZIntIvRange (S : KernelNumericsSummary) (t : SymTerm) (N_min N_max : ℕ) : Bool :=
  match evalZIntIvOrPure S t with
  | some (lo, hi, false) => decide ((N_min : ℤ) ≤ lo ∧ hi ≤ (N_max : ℤ))
  | _ => false

theorem foldCall_hkRange_of_zTrips {S : KernelNumericsSummary} {N_min N_max : ℕ}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kArg : SymTerm}
    (htrips : f.trips = some kArg)
    (hnoLoc : noLocalVars kArg = true)
    (hchk : checkZIntIvRange S kArg N_min N_max = true) :
    ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) →
      (N_min : ℤ) ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n := by
  unfold checkZIntIvRange at hchk
  cases hev : evalZIntIvOrPure S kArg with
  | none => simp [hev] at hchk
  | some r =>
    obtain ⟨lo, hi, sw⟩ := r
    cases sw with
    | true => simp [hev] at hchk
    | false =>
      rw [hev] at hchk
      simp only [decide_eq_true_eq] at hchk
      intro kv hkv
      obtain ⟨z, hzEq, hzn⟩ := evalZIntIvOrPure_sound hparams hint hagH hev hkv
      injection hzEq with hz; subst hz
      simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzn
      refine ⟨hchk.1.trans hzn.1, hzn.2.trans hchk.2, fun tv _ j hj n hn => ?_⟩
      rw [htrips, Option.bind_some] at hn
      rw [evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl envHw0).envAt f.depth tv j) hnoLoc] at hn
      rw [evalVal_eq_of_noLocalVars hagH hnoLoc] at hkv
      rw [hkv, Option.some.injEq, Val.int.injEq] at hn
      omega

/-- Decidable check that `evalZIntIv S c` proves `c` never equals `1` (`selp c a b` always takes `b`). -/
def checkZIntIvFalse (S : KernelNumericsSummary) (c : SymTerm) : Bool :=
  match evalZIntIv S c with
  | some (lo, hi, false) => decide (hi < 1 ∨ 1 < lo)
  | _ => false

/-- Decidable check that `evalZIntIv S c` proves `c` always equals `1` (`selp c a b` always takes `a`). -/
def checkZIntIvTrue (S : KernelNumericsSummary) (c : SymTerm) : Bool :=
  match evalZIntIv S c with
  | some (lo, hi, false) => decide (lo = 1 ∧ hi = 1)
  | _ => false

theorem checkZIntIvFalse_sound {S : KernelNumericsSummary}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) {c : SymTerm}
    (hchk : checkZIntIvFalse S c = true) :
    ∀ cv, c.evalVal envHw M0 = some cv → cv ≠ .int 1 := by
  unfold checkZIntIvFalse at hchk
  cases hev : evalZIntIv S c with
  | none => simp [hev] at hchk
  | some r =>
    obtain ⟨lo, hi, sw⟩ := r
    cases sw with
    | true => simp [hev] at hchk
    | false =>
      rw [hev] at hchk; simp only [decide_eq_true_eq] at hchk
      intro cv hcv
      obtain ⟨z, rfl, hzn⟩ := evalZIntIv_sound hparams hint hagH hev hcv
      simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzn
      intro heq; injection heq with hz; omega

theorem checkZIntIvTrue_sound {S : KernelNumericsSummary}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) {c : SymTerm}
    (hchk : checkZIntIvTrue S c = true) :
    ∀ cv, c.evalVal envHw M0 = some cv → cv = .int 1 := by
  unfold checkZIntIvTrue at hchk
  cases hev : evalZIntIv S c with
  | none => simp [hev] at hchk
  | some r =>
    obtain ⟨lo, hi, sw⟩ := r
    cases sw with
    | true => simp [hev] at hchk
    | false =>
      rw [hev] at hchk; simp only [decide_eq_true_eq] at hchk
      intro cv hcv
      obtain ⟨z, rfl, hzn⟩ := evalZIntIv_sound hparams hint hagH hev hcv
      simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzn
      congr 1; omega

private theorem shiftVal_selp_deadThen {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw) {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hcF : ∀ cv, c.evalVal envHw M0 = some cv → cv ≠ .int 1) :
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app3 .selp c a b) = some vE →
      shiftVal sites unspecified envS envHw M0 b = some vE ∧
      (SymTerm.app3 .selp c a b).hwVal unspecified envHw M0 = b.hwVal unspecified envHw M0 := by
  intro vE hv
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
  have hne := hcF cv hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
  simp only [hne, ↓reduceIte] at hbr
  exact ⟨hbr, by simp [SymTerm.hwVal, hcvHw, hne]⟩

private theorem shiftVal_selp_deadElse {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh : EnvShiftAgree envS envHw) {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hcT : ∀ cv, c.evalVal envHw M0 = some cv → cv = .int 1) :
    ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 (.app3 .selp c a b) = some vE →
      shiftVal sites unspecified envS envHw M0 a = some vE ∧
      (SymTerm.app3 .selp c a b).hwVal unspecified envHw M0 = a.hwVal unspecified envHw M0 := by
  intro vE hv
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
  have heq := hcT cv hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
  simp only [heq, ↓reduceIte] at hbr
  exact ⟨hbr, by simp [SymTerm.hwVal, hcvHw, heq]⟩

private theorem shiftWrite_of_equiv {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} {est : WriteDyEst} {u u1 : SymTerm}
    (heq : ∀ vE : Val ℝ, shiftVal sites unspecified envS envHw M0 u = some vE →
      shiftVal sites unspecified envS envHw M0 u1 = some vE ∧
      u.hwVal unspecified envHw M0 = u1.hwVal unspecified envHw M0)
    (h1 : ShiftWriteHolds sites unspecified envS envHw M0 est u1) :
    ShiftWriteHolds sites unspecified envS envHw M0 est u := by
  induction est generalizing u u1 with
  | exact =>
    intro v hv; obtain ⟨hA, hB⟩ := heq v hv; rw [hB]; exact h1 v hA
  | one F e m? =>
    refine ⟨⟨h1.1.1, h1.1.2.1, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨hA, hB⟩ := heq v hv
      obtain ⟨ex, hw, vH, hhw, rest⟩ := h1.1.2.2 v hA
      exact ⟨ex, hw, vH, hB.trans hhw, rest⟩
    · cases m? with
      | none => trivial
      | some m =>
        refine ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, fun v hv => ?_⟩
        obtain ⟨hA, hB⟩ := heq v hv
        obtain ⟨ex, hw, M, vH, hhw, rest⟩ := h1.2.2.2.2 v hA
        exact ⟨ex, hw, M, vH, hB.trans hhw, rest⟩
  | pair ty lanes m? =>
    refine ⟨⟨h1.1.1, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨hA, hB⟩ := heq v hv
      obtain ⟨vH, hhw, rest⟩ := h1.1.2 v hA
      exact ⟨vH, hB.trans hhw, rest⟩
    · cases m? with
      | none => trivial
      | some pq =>
        obtain ⟨ml, mh⟩ := pq
        refine ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, fun v hv => ?_⟩
        obtain ⟨hA, hB⟩ := heq v hv
        obtain ⟨vH, hhw, rest⟩ := h1.2.2.2.2.2.2.2 v hA
        exact ⟨vH, hB.trans hhw, rest⟩
  | halves p' lo' hi' ihL ihH =>
    have hSub (b' : Bool) : ∀ vE,
        shiftVal sites unspecified envS envHw M0 (.app1 (if b' then .hi p' else .lo p') u) = some vE →
        shiftVal sites unspecified envS envHw M0 (.app1 (if b' then .hi p' else .lo p') u1) = some vE ∧
        (SymTerm.app1 (if b' then .hi p' else .lo p') u).hwVal unspecified envHw M0 =
        (SymTerm.app1 (if b' then .hi p' else .lo p') u1).hwVal unspecified envHw M0 := by
      intro vE hv
      have hnm : readsMath (.app1 (if b' then .hi p' else .lo p') u) = false := by cases b' <;> rfl
      have hns : isShiftSiteNode sites (.app1 (if b' then .hi p' else .lo p') u) = false := by cases b' <;> rfl
      obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
      obtain ⟨hA, hB⟩ := heq vp hvp
      refine ⟨?_, by (conv_lhs => unfold SymTerm.hwVal); (conv_rhs => unfold SymTerm.hwVal); rw [hB]⟩
      have hnm1 : readsMath (.app1 (if b' then .hi p' else .lo p') u1) = false := by cases b' <;> rfl
      have hns1 : isShiftSiteNode sites (.app1 (if b' then .hi p' else .lo p') u1) = false := by cases b' <;> rfl
      simp only [shiftVal, readExpShift_of_readsMath_false hnm1 hns1, readExpShiftChildren]
      cases b' <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
         change (shiftVal sites unspecified envS envHw M0 u1).bind _ = some vE; simp [hA, hfe])
    exact ⟨ihL (hSub false) h1.1, ihH (hSub true) h1.2⟩
  | inf F ie =>
    refine ⟨h1.1, fun v hv => ?_⟩
    obtain ⟨hA, hB⟩ := heq v hv
    obtain ⟨vH, hhw, rest⟩ := h1.2 v hA
    exact ⟨vH, hB.trans hhw, rest⟩
  | orExactFp F w ihW =>
    cases hu : shiftVal sites unspecified envS envHw M0 u with
    | none => exact Or.inl fun v hv => by rw [hu] at hv; cases hv
    | some v0 =>
      obtain ⟨hA, hB⟩ := heq v0 hu
      rcases h1 with hEx | hW
      · exact Or.inl fun v hv => by
          rw [hu, Option.some.injEq] at hv; subst hv
          rw [hB]; exact hEx v0 hA
      · exact Or.inr (ihW (fun v hv => by
          rw [hu, Option.some.injEq] at hv; subst hv; exact ⟨hA, hB⟩) hW)

theorem rule_shift_selp_deadThen {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {F : FloatFormat} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvFalse S c = true) {e : DyEst}
    (hb : ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F b) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F (.app3 .selp c a b) := by
  have heq := shiftVal_selp_deadThen (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
    hsh hcNoR hcNe (checkZIntIvFalse_sound hparams hint hagH hchk)
  refine ⟨hb.1, hb.2.1, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := heq v hv
  obtain ⟨ex, hw, vH, hhw, rest⟩ := hb.2.2 v hA
  exact ⟨ex, hw, vH, hB.trans hhw, rest⟩

theorem rule_shift_magSelp_deadThen {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {F : FloatFormat} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvFalse S c = true) {m : MagDyEst}
    (hb : ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F b) :
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F (.app3 .selp c a b) := by
  have heq := shiftVal_selp_deadThen (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
    hsh hcNoR hcNe (checkZIntIvFalse_sound hparams hint hagH hchk)
  refine ⟨hb.1, hb.2.1, hb.2.2.1, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := heq v hv
  obtain ⟨ex, hw, M, vH, hhw, rest⟩ := hb.2.2.2 v hA
  exact ⟨ex, hw, M, vH, hB.trans hhw, rest⟩

theorem rule_shift_selp_deadElse {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {F : FloatFormat} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvTrue S c = true) {e : DyEst}
    (ha : ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F a) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F (.app3 .selp c a b) := by
  have heq := shiftVal_selp_deadElse (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
    hsh hcNoR hcNe (checkZIntIvTrue_sound hparams hint hagH hchk)
  refine ⟨ha.1, ha.2.1, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := heq v hv
  obtain ⟨ex, hw, vH, hhw, rest⟩ := ha.2.2 v hA
  exact ⟨ex, hw, vH, hB.trans hhw, rest⟩

theorem rule_shift_magSelp_deadElse {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {F : FloatFormat} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvTrue S c = true) {m : MagDyEst}
    (ha : ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F a) :
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F (.app3 .selp c a b) := by
  have heq := shiftVal_selp_deadElse (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
    hsh hcNoR hcNe (checkZIntIvTrue_sound hparams hint hagH hchk)
  refine ⟨ha.1, ha.2.1, ha.2.2.1, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := heq v hv
  obtain ⟨ex, hw, M, vH, hhw, rest⟩ := ha.2.2.2 v hA
  exact ⟨ex, hw, M, vH, hB.trans hhw, rest⟩

theorem rule_shift_lane_selp_deadThen {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {ty : FTy} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvFalse S c = true) {lb hb' : DyEst}
    (hb : ShiftLaneHolds S.shiftSites (lb, hb') unspecified envS envHw M0 ty b) :
    ShiftLaneHolds S.shiftSites (lb, hb') unspecified envS envHw M0 ty (.app3 .selp c a b) := by
  have heq := shiftVal_selp_deadThen (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
    hsh hcNoR hcNe (checkZIntIvFalse_sound hparams hint hagH hchk)
  refine ⟨hb.1, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := heq v hv
  obtain ⟨vH, hhw, rest⟩ := hb.2 v hA
  exact ⟨vH, hB.trans hhw, rest⟩

theorem rule_shift_magLane_selp_deadThen {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {ty : FTy} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvFalse S c = true) {mlb mhb : MagDyEst}
    (hb : ShiftMagLaneHolds S.shiftSites mlb mhb unspecified envS envHw M0 ty b) :
    ShiftMagLaneHolds S.shiftSites mlb mhb unspecified envS envHw M0 ty (.app3 .selp c a b) := by
  have heq := shiftVal_selp_deadThen (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
    hsh hcNoR hcNe (checkZIntIvFalse_sound hparams hint hagH hchk)
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := heq v hv
  obtain ⟨vH, hhw, rest⟩ := hb.2.2.2.2.2.2 v hA
  exact ⟨vH, hB.trans hhw, rest⟩

theorem rule_shift_lane_selp_deadElse {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {ty : FTy} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvTrue S c = true) {la ha' : DyEst}
    (ha : ShiftLaneHolds S.shiftSites (la, ha') unspecified envS envHw M0 ty a) :
    ShiftLaneHolds S.shiftSites (la, ha') unspecified envS envHw M0 ty (.app3 .selp c a b) := by
  have heq := shiftVal_selp_deadElse (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
    hsh hcNoR hcNe (checkZIntIvTrue_sound hparams hint hagH hchk)
  refine ⟨ha.1, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := heq v hv
  obtain ⟨vH, hhw, rest⟩ := ha.2 v hA
  exact ⟨vH, hB.trans hhw, rest⟩

theorem rule_shift_magLane_selp_deadElse {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {ty : FTy} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvTrue S c = true) {mla mha : MagDyEst}
    (ha : ShiftMagLaneHolds S.shiftSites mla mha unspecified envS envHw M0 ty a) :
    ShiftMagLaneHolds S.shiftSites mla mha unspecified envS envHw M0 ty (.app3 .selp c a b) := by
  have heq := shiftVal_selp_deadElse (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
    hsh hcNoR hcNe (checkZIntIvTrue_sound hparams hint hagH hchk)
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := heq v hv
  obtain ⟨vH, hhw, rest⟩ := ha.2.2.2.2.2.2 v hA
  exact ⟨vH, hB.trans hhw, rest⟩

theorem rule_shift_writeSelp_deadThen {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {c a b : SymTerm} (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvFalse S c = true) {est : WriteDyEst}
    (hb : ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est b) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est (.app3 .selp c a b) :=
  shiftWrite_of_equiv
    (shiftVal_selp_deadThen (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
      hsh hcNoR hcNe (checkZIntIvFalse_sound hparams hint hagH hchk))
    hb

theorem rule_shift_writeSelp_deadElse {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw)
    {c a b : SymTerm} (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (hchk : checkZIntIvTrue S c = true) {est : WriteDyEst}
    (ha : ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est a) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est (.app3 .selp c a b) :=
  shiftWrite_of_equiv
    (shiftVal_selp_deadElse (sites := S.shiftSites) (unspecified := unspecified) (a := a) (b := b)
      hsh hcNoR hcNe (checkZIntIvTrue_sound hparams hint hagH hchk))
    ha

end ZIntInterval

/-! ## 7. `ThreadIn` Propagation & O(1) Bitmask Thread-ID Bounds -/

section ThreadInPropagation

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem threadIn_envAt {ntid : ℕ} (env : Var → Option (Val 𝕜)) (d : ℕ) {tv : ℤ} (kv : ℤ)
    (h0 : 0 ≤ tv) (hlt : tv < ntid) : ThreadIn ntid (envAt env d tv kv) :=
  ⟨tv, by simp [envAt], h0, hlt⟩

theorem threadIn_envAtElem {ntid : ℕ} (env : Var → Option (Val 𝕜)) (d : ℕ) {tv : ℤ} (kv nv : ℤ)
    (h0 : 0 ≤ tv) (hlt : tv < ntid) : ThreadIn ntid (envAtElem env d tv kv nv) :=
  ⟨tv, by simp [envAtElem, envAt], h0, hlt⟩

private theorem lookup_zip_eq_none_of_not_mem {α β : Type} [BEq α] [LawfulBEq α]
    (x : α) : ∀ (ls : List α) (ys : List β), x ∉ ls → (ls.zip ys).lookup x = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, b :: bs, hmem => by
    have hne : (x == a) = false :=
      Bool.eq_false_iff.mpr fun h => hmem (beq_iff_eq.mp h ▸ List.mem_cons_self)
    simp only [List.zip_cons_cons, List.lookup, hne]
    exact lookup_zip_eq_none_of_not_mem x as bs (fun h => hmem (List.mem_cons_of_mem _ h))

theorem threadIn_envAtIndices {ntid : ℕ} (env : Var → Option (Val 𝕜)) (d : ℕ) {tv : ℤ} (kv : ℤ)
    {vs : List Var} (hnoTid : vs.contains .tid = false) (isv : List ℤ)
    (h0 : 0 ≤ tv) (hlt : tv < ntid) : ThreadIn ntid (envAtIndices env d tv kv vs isv) := by
  have hnotMem : Var.tid ∉ vs := fun h => by
    rw [List.contains_iff_mem.mpr h] at hnoTid; cases hnoTid
  refine ⟨tv, ?_, h0, hlt⟩
  simp [envAtIndices, lookup_zip_eq_none_of_not_mem Var.tid vs isv hnotMem, envAt]

theorem tidBound_of_var_tid {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {ntid : ℕ}
    (hth : ThreadIn ntid envHw) :
    ∀ tv : ℤ, (SymTerm.var .tid).evalVal envHw M0 = some (.int tv) → 0 ≤ tv ∧ tv < ntid := by
  obtain ⟨t, ht, h0, hlt⟩ := hth
  intro tv htv
  simp only [SymTerm.evalVal, ht, Option.some.injEq, Val.int.injEq] at htv
  subst htv; exact ⟨h0, hlt⟩

theorem tidBound_of_var_tid_setBound {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {ntid : ℕ}
    (hth : ThreadIn ntid envHw) (k : Nat) (j : ℤ) :
    ∀ tv : ℤ, (SymTerm.var .tid).evalVal (fun v => if v == .bound k then some (.int j) else envHw v) M0 = some (.int tv) →
      0 ≤ tv ∧ tv < ntid := by
  obtain ⟨t, ht, h0, hlt⟩ := hth
  intro tv htv
  have hne : (Var.tid == .bound k) = false := Bool.eq_false_iff.mpr (by intro h; cases h)
  simp only [SymTerm.evalVal, hne, Bool.false_eq_true, ↓reduceIte, ht, Option.some.injEq, Val.int.injEq] at htv
  subst htv; exact ⟨h0, hlt⟩

/-- `laneBin .add` ALWAYS returns `none` when its right operand is `.int base`. -/
private theorem laneBin_add_int_none (w : Width) (u : Val 𝕜) (base : ℤ) :
    laneBin .add w u (.int base) = none := by
  unfold laneBin
  simp only [Bind.bind]
  cases hlw : laneWidth? u (.int base) with
  | none => rfl
  | some g =>
    simp only [Option.bind_some]
    cases hls : u.lanes g w with
    | none => rfl
    | some ls =>
      simp only [Option.bind_some]
      cases hms : (Val.int base : Val 𝕜).lanes g w with
      | none => rfl
      | some ms =>
        simp only [Option.bind_some]
        have hfw : u.floatWidth? = some g := by
          unfold laneWidth? at hlw
          simp only [Val.floatWidth?] at hlw
          cases huw : u.floatWidth? with
          | none => simp [huw, Option.orElse] at hlw
          | some a => simp [huw, Option.orElse] at hlw; exact congrArg some hlw
        have hmsInt : ∀ m ∈ ms, ∃ z : ℤ, m = .int z := by
          unfold Val.lanes at hms
          by_cases hwg : w = g
          · simp only [hwg, ↓reduceIte, Option.some.injEq] at hms; subst hms
            intro m hm; simp only [List.mem_singleton] at hm; exact ⟨base, hm⟩
          · simp only [hwg, ↓reduceIte] at hms
            split_ifs at hms
            · injection hms with hms; subst hms; intro m hm
              rw [List.mem_map] at hm; obtain ⟨i, _, rfl⟩ := hm; exact ⟨_, rfl⟩
        have hlsHasNonInt : ∃ a ∈ ls, ∀ z : ℤ, a ≠ .int z := by
          have hgo : ∀ (w' : Width) (u' : Val 𝕜) (l' : List (Val 𝕜)),
              u'.floatWidth? ≠ none → u'.lanes g w' = some l' → ∃ a ∈ l', ∀ z : ℤ, a ≠ .int z := by
            intro w' u'
            induction u' generalizing w' with
            | int _ => intro _ h _; simp [Val.floatWidth?] at h
            | num f x =>
              intro l' _ hl'
              unfold Val.lanes at hl'
              by_cases hwg : w' = g
              · simp only [hwg, ↓reduceIte, Option.some.injEq] at hl'; subst hl'
                exact ⟨.num f x, List.mem_cons_self .., fun _ h => by cases h⟩
              · simp [hwg] at hl'
            | pair lo hi ihlo ihhi =>
              intro l' hne hl'
              unfold Val.lanes at hl'
              by_cases hwg : w' = g
              · simp only [hwg, ↓reduceIte, Option.some.injEq] at hl'; subst hl'
                exact ⟨.pair lo hi, List.mem_cons_self .., fun _ h => by cases h⟩
              · simp only [hwg, ↓reduceIte, Bind.bind, Option.bind_eq_some_iff, Option.pure_def,
                  Option.some.injEq] at hl'
                obtain ⟨h, _, l1, hl1, l2, hl2, rfl⟩ := hl'
                have hlor : lo.floatWidth? ≠ none ∨ hi.floatWidth? ≠ none := by
                  by_contra hb; push Not at hb; simp [Val.floatWidth?, hb.1, hb.2] at hne
                rcases hlor with h1 | h2
                · obtain ⟨a, ha, hni⟩ := ihlo h l1 h1 hl1; exact ⟨a, List.mem_append_left _ ha, hni⟩
                · obtain ⟨a, ha, hni⟩ := ihhi h l2 h2 hl2; exact ⟨a, List.mem_append_right _ ha, hni⟩
          exact hgo w u ls (by rw [hfw]; simp) hls
        have hlenEq : ls.length = ms.length := by
          have hlenOf : ∀ (w' : Width) (u' : Val 𝕜) (l' : List (Val 𝕜)),
              u'.lanes g w' = some l' → l'.length = w'.bits / g.bits ∧ g.bits ≤ w'.bits := by
            intro w' u'
            induction u' generalizing w' with
            | int z =>
              intro l' hl'; unfold Val.lanes at hl'
              by_cases hwg : w' = g
              · subst hwg; simp only [↓reduceIte, Option.some.injEq] at hl'; subst hl'
                exact ⟨by simp [Nat.div_self (by cases w' <;> decide : 0 < w'.bits)], le_rfl⟩
              · simp only [hwg, ↓reduceIte] at hl'
                split_ifs at hl' with hle
                injection hl' with hl'; subst hl'; simp [hle]
            | num f x =>
              intro l' hl'; unfold Val.lanes at hl'
              by_cases hwg : w' = g
              · subst hwg; simp only [↓reduceIte, Option.some.injEq] at hl'; subst hl'
                exact ⟨by simp [Nat.div_self (by cases w' <;> decide : 0 < w'.bits)], le_rfl⟩
              · simp [hwg] at hl'
            | pair lo hi ihlo ihhi =>
              intro l' hl'; unfold Val.lanes at hl'
              by_cases hwg : w' = g
              · subst hwg; simp only [↓reduceIte, Option.some.injEq] at hl'; subst hl'
                exact ⟨by simp [Nat.div_self (by cases w' <;> decide : 0 < w'.bits)], le_rfl⟩
              · simp only [hwg, ↓reduceIte, Bind.bind, Option.bind_eq_some_iff, Option.pure_def,
                  Option.some.injEq] at hl'
                obtain ⟨h, hh, l1, hl1, l2, hl2, rfl⟩ := hl'
                obtain ⟨hl1Len, hle1⟩ := ihlo h l1 hl1
                obtain ⟨hl2Len, _⟩ := ihhi h l2 hl2
                cases w' <;> cases h <;> simp [Width.half?] at hh <;>
                  cases g <;> simp [Width.bits] at hle1 hl1Len hl2Len ⊢ <;> omega
          rw [(hlenOf w u ls hls).1, (hlenOf w (.int base) ms hms).1]
        have hmapNone : (ls.zip ms).mapM (fun (a, b) => laneLogic .add g a b) = none := by
          obtain ⟨a, ha, hni⟩ := hlsHasNonInt
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          have hiM : i < ms.length := by omega
          obtain ⟨zm, hzm⟩ := hmsInt ms[i] (List.getElem_mem hiM)
          have hmemZ : (ls[i], ms[i]) ∈ ls.zip ms := by
            rw [List.mem_iff_getElem]
            refine ⟨i, by simp [hi, hiM], by simp⟩
          cases hmap : (ls.zip ms).mapM (fun (a, b) => laneLogic .add g a b) with
          | none => rfl
          | some rs =>
            have hex : ∀ p ∈ ls.zip ms, ∃ r, laneLogic .add g p.1 p.2 = some r := by
              intro p hp
              have hgo : ∀ (ps : List (Val 𝕜 × Val 𝕜)) (out : List (Val 𝕜)),
                  ps.mapM (fun (a, b) => laneLogic .add g a b) = some out →
                  ∀ q ∈ ps, ∃ r, laneLogic .add g q.1 q.2 = some r := by
                intro ps
                induction ps with
                | nil => intro _ _ _ hq; cases hq
                | cons x xs ih =>
                  intro out hm q hq
                  simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff] at hm
                  obtain ⟨r0, hr0, rs', hrs', _⟩ := hm
                  rcases List.mem_cons.mp hq with rfl | htl
                  · exact ⟨r0, hr0⟩
                  · exact ih rs' hrs' q htl
              exact hgo (ls.zip ms) rs hmap p hp
            obtain ⟨r, hr⟩ := hex _ hmemZ
            rw [hzm] at hr
            cases hlsc : ls[i] with
            | int z => exact absurd hlsc (hni z)
            | num f x => simp [hlsc, laneLogic, floatMask] at hr
            | pair p q => simp [hlsc, laneLogic] at hr
        rw [hmapNone]; rfl

private theorem ofLanes_all_zeros (g : Width) :
    ∀ (fuel : ℕ) (w : Width) (n : ℕ) (v : Val 𝕜),
      Val.ofLanes g fuel w (List.replicate n (.int 0)) = some v → v = .int 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro w n v h
    cases n with
    | zero => cases h
    | succ n' =>
      cases n' with
      | zero =>
        change (if w = g then some (Val.int 0) else none) = some v at h
        split_ifs at h; injection h with h; exact h.symm
      | succ _ => cases h
  | succ fuel ih =>
    intro w n v h
    cases n with
    | zero =>
      simp only [List.replicate_zero, Val.ofLanes, Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨h', _, lo, hlo, hi, hhi, hv⟩ := h
      have hlo0 := ih h' 0 lo (by simpa using hlo)
      have hhi0 := ih h' 0 hi (by simpa using hhi)
      subst hlo0; subst hhi0
      simp only [Option.pure_def, Option.some.injEq, Int.zero_emod, zero_mul, add_zero] at hv
      exact hv.symm
    | succ n' =>
      cases n' with
      | zero =>
        change (if w = g then some (Val.int 0) else none) = some v at h
        split_ifs at h; injection h with h; exact h.symm
      | succ n'' =>
        simp only [List.replicate_succ, Val.ofLanes, Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨h', _, lo, hlo, hi, hhi, hv⟩ := h
        have htk : (Val.int 0 :: Val.int 0 :: List.replicate n'' (Val.int 0 : Val 𝕜)).take ((n'' + 2) / 2) =
            List.replicate (min ((n'' + 2) / 2) (n'' + 2)) (.int 0) := by
          simpa [List.replicate_succ] using List.take_replicate (i := (n'' + 2) / 2) (n := n'' + 2) (a := (Val.int 0 : Val 𝕜))
        have hdr : (Val.int 0 :: Val.int 0 :: List.replicate n'' (Val.int 0 : Val 𝕜)).drop ((n'' + 2) / 2) =
            List.replicate (n'' + 2 - (n'' + 2) / 2) (.int 0) := by
          simpa [List.replicate_succ] using List.drop_replicate (i := (n'' + 2) / 2) (n := n'' + 2) (a := (Val.int 0 : Val 𝕜))
        simp only [List.length_cons, List.length_replicate] at hlo hhi
        rw [show n'' + 1 + 1 = n'' + 2 from rfl, htk] at hlo
        rw [show n'' + 1 + 1 = n'' + 2 from rfl, hdr] at hhi
        have hlo0 := ih h' _ lo hlo
        have hhi0 := ih h' _ hi hhi
        subst hlo0; subst hhi0
        simp only [Option.pure_def, Option.some.injEq, Int.zero_emod, zero_mul, add_zero] at hv
        exact hv.symm

private theorem ofLanes_head_zeros_bits (g : Width) :
    ∀ (fuel : ℕ) (w : Width) (r0 : Val 𝕜) (n : ℕ) (vl : Val 𝕜) (xl : ℤ),
      Val.ofLanes g fuel w (r0 :: List.replicate n (.int 0)) = some vl →
      vl.bits? w = some xl →
      ∃ b : ℤ, r0.bits? g = some b ∧ xl % 2 ^ w.bits = b % 2 ^ g.bits ∧ g.bits ≤ w.bits := by
  intro fuel
  induction fuel with
  | zero =>
    intro w r0 n vl xl hof hbits
    cases n with
    | zero =>
      simp only [List.replicate_zero, Val.ofLanes] at hof
      split_ifs at hof with hwg
      · subst hwg; injection hof with hof; subst hof
        exact ⟨xl, hbits, rfl, le_rfl⟩
    | succ _ => cases hof
  | succ fuel ih =>
    intro w r0 n vl xl hof hbits
    cases n with
    | zero =>
      simp only [List.replicate_zero, Val.ofLanes] at hof
      split_ifs at hof with hwg
      · subst hwg; injection hof with hof; subst hof
        exact ⟨xl, hbits, rfl, le_rfl⟩
    | succ n' =>
      simp only [List.replicate_succ, Val.ofLanes, Bind.bind, Option.bind_eq_some_iff] at hof
      obtain ⟨h', hh', lo, hlo, hi, hhi, hv⟩ := hof
      simp only [List.length_cons, List.length_replicate] at hlo hhi
      set m := (n' + 1 + 1) / 2
      have hmPos : 1 ≤ m := by omega
      have htk : (r0 :: Val.int 0 :: List.replicate n' (Val.int 0 : Val 𝕜)).take m =
          r0 :: List.replicate (min (m - 1) (n' + 1)) (.int 0) := by
        cases hm : m with
        | zero => omega
        | succ m' =>
          simp only [List.take_succ_cons, Nat.add_sub_cancel]
          simpa [List.replicate_succ] using List.take_replicate (i := m') (n := n' + 1) (a := (Val.int 0 : Val 𝕜))
      have hdr : (r0 :: Val.int 0 :: List.replicate n' (Val.int 0 : Val 𝕜)).drop m =
          List.replicate (n' + 1 + 1 - m) (.int 0) := by
        cases hm : m with
        | zero => omega
        | succ m' =>
          simp only [List.drop_succ_cons]
          have heq : n' + 1 + 1 - (m' + 1) = n' + 1 - m' := by omega
          rw [heq]
          simpa [List.replicate_succ] using List.drop_replicate (i := m') (n := n' + 1) (a := (Val.int 0 : Val 𝕜))
      rw [htk] at hlo
      rw [hdr] at hhi
      have hhi0 := ofLanes_all_zeros g fuel h' _ hi hhi
      subst hhi0
      have hwh : w.bits = 2 * h'.bits ∧ h'.bits ≤ w.bits := by
        cases w <;> cases h' <;> simp [Width.half?] at hh' <;> decide
      have hpowLt : (2 : ℤ) ^ h'.bits ≤ (2 : ℤ) ^ w.bits :=
        pow_le_pow_right₀ (by norm_num) hwh.2
      cases lo with
      | int z =>
        simp only [Option.pure_def, Option.some.injEq, Int.zero_emod, zero_mul, add_zero] at hv
        subst hv
        simp only [Val.bits?, Option.some.injEq] at hbits; subst hbits
        obtain ⟨b, hb, hmod, hle⟩ := ih h' r0 _ (.int z) z hlo rfl
        have hz0 : 0 ≤ z % (2 : ℤ) ^ h'.bits := Int.emod_nonneg _ (by positivity)
        have hzLt : z % (2 : ℤ) ^ h'.bits < (2 : ℤ) ^ h'.bits := Int.emod_lt_of_pos _ (by positivity)
        rw [Int.emod_eq_of_lt hz0 (lt_of_lt_of_le hzLt hpowLt), hmod]
        exact ⟨b, hb, rfl, le_trans hle hwh.2⟩
      | num f x =>
        simp only [Option.pure_def, Option.some.injEq] at hv; subst hv
        unfold Val.bits? at hbits
        simp only [hh', Bind.bind, Option.bind_some, Option.pure_def] at hbits
        cases hloB : Val.bits? h' (Val.num f x) with
        | none => simp [hloB] at hbits
        | some z =>
          rw [hloB] at hbits
          simp only [Val.bits?, Option.bind_some, Int.zero_emod, zero_mul, add_zero, Option.some.injEq] at hbits
          subst hbits
          obtain ⟨b, hb, hmod, hle⟩ := ih h' r0 _ (.num f x) z hlo hloB
          have hz0 : 0 ≤ z % (2 : ℤ) ^ h'.bits := Int.emod_nonneg _ (by positivity)
          have hzLt : z % (2 : ℤ) ^ h'.bits < (2 : ℤ) ^ h'.bits := Int.emod_lt_of_pos _ (by positivity)
          rw [Int.emod_eq_of_lt hz0 (lt_of_lt_of_le hzLt hpowLt), hmod]
          exact ⟨b, hb, rfl, le_trans hle hwh.2⟩
      | pair p q =>
        simp only [Option.pure_def, Option.some.injEq] at hv; subst hv
        unfold Val.bits? at hbits
        simp only [hh', Bind.bind, Option.bind_some, Option.pure_def] at hbits
        cases hloB : Val.bits? h' (Val.pair p q) with
        | none => simp [hloB] at hbits
        | some z =>
          rw [hloB] at hbits
          simp only [Val.bits?, Option.bind_some, Int.zero_emod, zero_mul, add_zero, Option.some.injEq] at hbits
          subst hbits
          obtain ⟨b, hb, hmod, hle⟩ := ih h' r0 _ (.pair p q) z hlo hloB
          have hz0 : 0 ≤ z % (2 : ℤ) ^ h'.bits := Int.emod_nonneg _ (by positivity)
          have hzLt : z % (2 : ℤ) ^ h'.bits < (2 : ℤ) ^ h'.bits := Int.emod_lt_of_pos _ (by positivity)
          rw [Int.emod_eq_of_lt hz0 (lt_of_lt_of_le hzLt hpowLt), hmod]
          exact ⟨b, hb, rfl, le_trans hle hwh.2⟩

private theorem toBits_abs_w8_le_127 {f : Spec.Numerics.FloatFormat} {x y : ExtReal 𝕜} {b : ℤ}
    (hw8 : f.regWidth? = some .w8)
    (habs : FP.un .abs x = some y)
    (hb : FP.toBits f y = some b) :
    0 ≤ b ∧ b ≤ 127 := by
  have hwidth8 : FloatBits.width f = 8 := by
    unfold Spec.Numerics.FloatFormat.regWidth? at hw8
    split at hw8 <;> simp at hw8
    unfold FloatBits.width; omega
  have hebmb : f.ebits + f.mbits = 7 := by unfold FloatBits.width at hwidth8; omega
  cases x with
  | none =>
    simp only [FP.un, Option.some.injEq] at habs; subst habs
    simp only [FP.toBits] at hb
    split_ifs at hb with hieee
    · injection hb with hb; subst hb
      simp only [FP.posInf]
      have h1 : (2 ^ f.ebits - 1) * 2 ^ f.mbits < 2 ^ f.ebits * 2 ^ f.mbits := by
        have hpos : 0 < 2 ^ f.ebits := Nat.two_pow_pos _
        have hpos2 : 0 < 2 ^ f.mbits := Nat.two_pow_pos _
        nlinarith [Nat.sub_add_cancel hpos]
      have h2 : 2 ^ f.ebits * 2 ^ f.mbits = 2 ^ (f.ebits + f.mbits) := (Nat.pow_add 2 f.ebits f.mbits).symm
      rw [h2, hebmb] at h1
      omega
  | some ox =>
    cases ox with
    | top =>
      simp only [FP.un, Option.some.injEq] at habs; subst habs
      simp only [FP.toBits] at hb
      split_ifs at hb with hieee
      · injection hb with hb; subst hb
        simp only [FP.posInf]
        have h1 : (2 ^ f.ebits - 1) * 2 ^ f.mbits < 2 ^ f.ebits * 2 ^ f.mbits := by
          have hpos : 0 < 2 ^ f.ebits := Nat.two_pow_pos _
          have hpos2 : 0 < 2 ^ f.mbits := Nat.two_pow_pos _
          nlinarith [Nat.sub_add_cancel hpos]
        have h2 : 2 ^ f.ebits * 2 ^ f.mbits = 2 ^ (f.ebits + f.mbits) := (Nat.pow_add 2 f.ebits f.mbits).symm
        rw [h2, hebmb] at h1
        omega
    | coe r =>
      simp only [FP.un, Option.some.injEq] at habs; subst habs
      simp only [FP.toBits] at hb
      split_ifs at hb with hdec
      · injection hb with hb; subst hb
        set c := FloatBits.encode (α := 𝕜) f |r|
        have hlt256 : c.toNat < 256 := lt_of_lt_of_eq c.isLt (by rw [hwidth8])
        by_cases hr0 : |r| = 0
        · have hc0 : c.toNat = 0 := by
            simp only [c, hr0, FloatBits.encode, abs_zero, lt_self_iff_false, ↓reduceIte]
            have hpos : (0 : 𝕜) < (2 : 𝕜) ^ f.emin := zpow_pos (by norm_num) _
            simp [hpos]
          omega
        · have hrPos : (0 : 𝕜) < |r| := lt_of_le_of_ne (abs_nonneg r) (Ne.symm hr0)
          have hnotNeg : c.toNat / 2 ^ (f.mbits + f.ebits) ≠ 1 := by
            intro hneg
            unfold FloatBits.decode at hdec
            have hnegDec : decide (c.toNat / 2 ^ (f.mbits + f.ebits) = 1) = true := decide_eq_true hneg
            simp only [hnegDec, ↓reduceIte] at hdec
            split_ifs at hdec with hnf he0
            · injection hdec with hval
              have hm0 : (0 : 𝕜) ≤ (c.toNat % 2 ^ f.mbits : ℕ) := Nat.cast_nonneg _
              have hp0 : (0 : 𝕜) ≤ (2 : 𝕜) ^ (f.emin - (f.mbits : ℤ)) := zpow_nonneg (by norm_num) _
              have hle0 : (-1 : 𝕜) * (c.toNat % 2 ^ f.mbits : ℕ) * (2 : 𝕜) ^ (f.emin - (f.mbits : ℤ)) ≤ 0 := by nlinarith
              linarith
            · injection hdec with hval
              have hm0 : (0 : 𝕜) ≤ (2 : 𝕜) ^ f.mbits + (c.toNat % 2 ^ f.mbits : ℕ) := by positivity
              have hp0 : (0 : 𝕜) ≤ (2 : 𝕜) ^ (((c.toNat / 2 ^ f.mbits % 2 ^ f.ebits : ℕ) : ℤ) - f.bias - f.mbits) :=
                zpow_nonneg (by norm_num) _
              have hle0 : (-1 : 𝕜) * ((2 : 𝕜) ^ f.mbits + (c.toNat % 2 ^ f.mbits : ℕ)) *
                  (2 : 𝕜) ^ (((c.toNat / 2 ^ f.mbits % 2 ^ f.ebits : ℕ) : ℤ) - f.bias - f.mbits) ≤ 0 := by nlinarith
              linarith
          have hpow128 : 2 ^ (f.mbits + f.ebits) = 128 := by rw [Nat.add_comm, hebmb]; rfl
          rw [hpow128] at hnotNeg
          omega

private theorem ofLanes_nil_none (g : Width) :
    ∀ (fuel : ℕ) (w : Width), Val.ofLanes (𝕜 := 𝕜) g fuel w [] = none
  | 0, _ => rfl
  | fuel + 1, w => by
    unfold Val.ofLanes
    cases hw : w.half? with
    | none => rfl
    | some h => simp [hw, ofLanes_nil_none g fuel h]

private theorem ofLanes_int_head_zeros (g : Width) :
    ∀ (fuel : ℕ) (w : Width) (r0z : ℤ) (n : ℕ) (vl : Val 𝕜),
      0 ≤ r0z → r0z < 2 ^ g.bits →
      Val.ofLanes (𝕜 := 𝕜) g fuel w (.int r0z :: List.replicate n (.int 0)) = some vl →
      vl = .int r0z ∧ g.bits ≤ w.bits := by
  intro fuel
  induction fuel with
  | zero =>
    intro w r0z n vl _ _ hof
    cases n with
    | zero =>
      simp only [List.replicate_zero, Val.ofLanes] at hof
      split_ifs at hof with hwg
      · subst hwg; injection hof with hof; exact ⟨hof.symm, le_rfl⟩
    | succ _ => cases hof
  | succ fuel ih =>
    intro w r0z n vl h0 hlt hof
    cases n with
    | zero =>
      simp only [List.replicate_zero, Val.ofLanes] at hof
      split_ifs at hof with hwg
      · subst hwg; injection hof with hof; exact ⟨hof.symm, le_rfl⟩
    | succ n' =>
      simp only [List.replicate_succ, Val.ofLanes, Bind.bind, Option.bind_eq_some_iff] at hof
      obtain ⟨h', hh', lo, hlo, hi, hhi, hv⟩ := hof
      simp only [List.length_cons, List.length_replicate] at hlo hhi
      set m := (n' + 1 + 1) / 2
      have hmPos : 1 ≤ m := by omega
      have htk : (Val.int r0z :: Val.int 0 :: List.replicate n' (Val.int 0 : Val 𝕜)).take m =
          .int r0z :: List.replicate (min (m - 1) (n' + 1)) (.int 0) := by
        cases hm : m with
        | zero => omega
        | succ m' =>
          simp only [List.take_succ_cons, Nat.add_sub_cancel]
          simpa [List.replicate_succ] using List.take_replicate (i := m') (n := n' + 1) (a := (Val.int 0 : Val 𝕜))
      have hdr : (Val.int r0z :: Val.int 0 :: List.replicate n' (Val.int 0 : Val 𝕜)).drop m =
          List.replicate (n' + 1 + 1 - m) (.int 0) := by
        cases hm : m with
        | zero => omega
        | succ m' =>
          simp only [List.drop_succ_cons]
          have heq : n' + 1 + 1 - (m' + 1) = n' + 1 - m' := by omega
          rw [heq]
          simpa [List.replicate_succ] using List.drop_replicate (i := m') (n := n' + 1) (a := (Val.int 0 : Val 𝕜))
      rw [htk] at hlo
      rw [hdr] at hhi
      have hhi0 := ofLanes_all_zeros g fuel h' _ hi hhi
      obtain ⟨hloEq, hgle⟩ := ih h' r0z _ lo h0 hlt hlo
      subst hhi0; subst hloEq
      have hwh : h'.bits ≤ w.bits := by cases w <;> cases h' <;> simp [Width.half?] at hh' <;> decide
      have hpowG : (2 : ℤ) ^ g.bits ≤ (2 : ℤ) ^ h'.bits := pow_le_pow_right₀ (by norm_num) hgle
      simp only [Option.pure_def, Option.some.injEq, Int.zero_emod, zero_mul, add_zero] at hv
      rw [Int.emod_eq_of_lt h0 (lt_of_lt_of_le hlt hpowG)] at hv
      exact ⟨hv.symm, le_trans hgle hwh⟩

/-- Unfold `Fn2.evalVal` for `.ibin op ⟨.u, w⟩` on any left operand `u` and `.int c`. -/
private theorem evalVal_ibin_u_scratch {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {w : Width} {op : IBin} (hneOr : op ≠ .or) {u v : Val 𝕜} {c : ℤ}
    (h : Fn2.evalVal envHw M0 (.ibin op ⟨.u, w⟩) u (.int c) = some v) :
    (∃ xa : ℤ, u.bits? w = some xa ∧
      ∃ r : ℤ, op.eval ⟨.u, w⟩ xa c = some r ∧ v = .int (r % 2 ^ w.bits)) ∨
    (u.bits? w = none ∧ laneBin op w u (.int c) = some v) := by
  have h10 : (1 : ℕ) ≠ 0 := by decide
  have h20 : (2 : ℕ) ≠ 0 := by decide
  cases u with
  | int xa =>
    left
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      ITy.read, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := h
    exact ⟨xa, rfl, r, hr, rfl⟩
  | num f x =>
    cases w <;>
      (simp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
        Thread.eval, RegFile.get, withIntOr, withSome, h10, h20, Nat.reduceSub, Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hneOr, ↓reduceIte] at h
       cases hvb : Val.bits? _ (Val.num f x) with
       | some xa =>
         left; rw [hvb] at h
         simp only [Val.bits?, ITy.read, reduceCtorEq, ↓reduceIte] at h
         cases hop : op.eval ⟨.u, _⟩ xa c with
         | none => rw [hop] at h; simp at h
         | some r =>
           rw [hop] at h
           simp only [Thread.setInt, Thread.set, RegFile.set, Thread.next, upd,
             ↓reduceIte, Option.some.injEq] at h
           exact ⟨xa, rfl, r, hop, h.symm⟩
       | none =>
         right; rw [hvb] at h
         cases hlb : laneBin op _ (Val.num f x) (.int c) with
         | none => rw [hlb] at h; simp at h
         | some vr =>
           rw [hlb] at h
           simp only [Thread.set, RegFile.set, Thread.next, upd, ↓reduceIte, Option.some.injEq] at h
           subst h; exact ⟨rfl, rfl⟩)
  | pair lo hi =>
    cases w <;>
      (simp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
        Thread.eval, RegFile.get, withIntOr, withSome, h10, h20, Nat.reduceSub, Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hneOr, ↓reduceIte] at h
       cases hvb : Val.bits? _ (Val.pair lo hi) with
       | some xa =>
         left; rw [hvb] at h
         simp only [Val.bits?, ITy.read, reduceCtorEq, ↓reduceIte] at h
         cases hop : op.eval ⟨.u, _⟩ xa c with
         | none => rw [hop] at h; simp at h
         | some r =>
           rw [hop] at h
           simp only [Thread.setInt, Thread.set, RegFile.set, Thread.next, upd,
             ↓reduceIte, Option.some.injEq] at h
           exact ⟨xa, rfl, r, hop, h.symm⟩
       | none =>
         right; rw [hvb] at h
         cases hlb : laneBin op _ (Val.pair lo hi) (.int c) with
         | none => rw [hlb] at h; simp at h
         | some vr =>
           rw [hlb] at h
           simp only [Thread.set, RegFile.set, Thread.next, upd, ↓reduceIte, Option.some.injEq] at h
           subst h; exact ⟨rfl, rfl⟩)

/-- Unfold `Fn2.evalVal` for `.ibin op ⟨.u, .w64⟩` on any left operand `u` and `.int c`. -/
private theorem evalVal_ibin_u64_scratch {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : IBin} (hneOr : op ≠ .or) {u v : Val 𝕜} {c : ℤ}
    (h : Fn2.evalVal envHw M0 (.ibin op ⟨.u, .w64⟩) u (.int c) = some v) :
    (∃ xa : ℤ, u.bits? .w64 = some xa ∧
      ∃ r : ℤ, op.eval ⟨.u, .w64⟩ xa c = some r ∧ v = .int (r % 2 ^ 64)) ∨
    (u.bits? .w64 = none ∧ laneBin op .w64 u (.int c) = some v) :=
  evalVal_ibin_u_scratch hneOr h

private theorem and_u64_const_bits_le {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {va vl : Val 𝕜} {mask xl : ℤ}
    (hmask0 : 0 ≤ mask) (hmaskLt : mask < 256)
    (hand : Fn2.evalVal envHw M0 (.ibin .and ⟨.u, .w64⟩) va (.int mask) = some vl)
    (hbits : vl.bits? .w64 = some xl) :
    0 ≤ xl % 2 ^ 64 ∧ xl % 2 ^ 64 ≤ mask := by
  have hmaskMod64 : mask % 2 ^ 64 = mask := Int.emod_eq_of_lt hmask0 (by omega)
  rcases evalVal_ibin_u64_scratch (by decide) hand with ⟨xa, _, r, hr, rfl⟩ | ⟨_, hlb⟩
  · simp only [IBin.eval, bitsOf, Width.bits, Option.some.injEq] at hr; subst hr
    simp only [Val.bits?, Option.some.injEq] at hbits; subst hbits
    have hle : (xa % 2 ^ 64).toNat &&& (mask % 2 ^ 64).toNat ≤ (mask % 2 ^ 64).toNat := Nat.and_le_right
    have hmNat : (mask % 2 ^ 64).toNat = mask.toNat := by rw [hmaskMod64]
    have hleZ : (((xa % 2 ^ 64).toNat &&& (mask % 2 ^ 64).toNat : ℕ) : ℤ) ≤ mask := by omega
    have hmod1 : (((xa % 2 ^ 64).toNat &&& (mask % 2 ^ 64).toNat : ℕ) : ℤ) % 2 ^ 64 =
        ((xa % 2 ^ 64).toNat &&& (mask % 2 ^ 64).toNat : ℕ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    rw [hmod1, hmod1]; exact ⟨Nat.cast_nonneg _, hleZ⟩
  · unfold laneBin at hlb
    simp only [Bind.bind, Option.bind_eq_some_iff] at hlb
    obtain ⟨g, _, ls, hls, ms, hms, rs, hrs, hof⟩ := hlb
    have hgBits : 8 ≤ g.bits := by cases g <;> decide
    have hpowG : (2 : ℤ) ^ g.bits ≥ 256 := by
      have := pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) hgBits; omega
    have hmaskModG : mask % 2 ^ g.bits = mask := Int.emod_eq_of_lt hmask0 (by omega)
    have hmsForm : ∃ k : ℕ, ms = .int mask :: List.replicate k (.int 0) := by
      unfold Val.lanes at hms
      by_cases hwg : Width.w64 = g
      · simp only [hwg, ↓reduceIte, Option.some.injEq] at hms; exact ⟨0, hms.symm⟩
      · simp only [hwg, ↓reduceIte] at hms
        split_ifs at hms with hle
        injection hms with hms; subst hms
        have hdivPos : 1 ≤ Width.w64.bits / g.bits := by
          cases g <;> simp [Width.bits] at hle ⊢
        refine ⟨Width.w64.bits / g.bits - 1, ?_⟩
        cases hd : Width.w64.bits / g.bits with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [List.range_eq_range', List.range'_succ, List.map_cons]
          have h0 : mask / 2 ^ (0 * g.bits) % 2 ^ g.bits = mask := by simpa using hmaskModG
          rw [h0]
          congr 1
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range', List.getElem_replicate, Val.int.injEq]
          have hpow : (2 : ℤ) ^ ((1 + j) * g.bits) ≥ 256 := by
            have hge8 : 8 ≤ (1 + j) * g.bits := by nlinarith
            have := pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) hge8
            omega
          have hdiv0 : mask / (2 : ℤ) ^ ((1 + j) * g.bits) = 0 := Int.ediv_eq_zero_of_lt hmask0 (by omega)
          simp [hdiv0]
    obtain ⟨k, rfl⟩ := hmsForm
    cases ls with
    | nil =>
      simp only [List.zip_nil_left, List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
      subst hrs
      rw [ofLanes_nil_none] at hof; cases hof
    | cons a0 as =>
      simp only [List.zip_cons_cons, List.mapM_cons, Bind.bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hrs
      obtain ⟨r0, hr0, rs', hrs', rfl⟩ := hrs
      have hrs'Zero : rs' = List.replicate rs'.length (.int 0) := by
        have hgo : ∀ (xs : List (Val 𝕜)) (m : ℕ) (out : List (Val 𝕜)),
            (xs.zip (List.replicate m (.int 0))).mapM (fun (a, b) => laneLogic .and g a b) = some out →
            out = List.replicate out.length (.int 0) := by
          intro xs
          induction xs with
          | nil => intro m out hm; simp at hm; subst hm; rfl
          | cons x xs' ih =>
            intro m out hm
            cases m with
            | zero => simp at hm; subst hm; rfl
            | succ m' =>
              simp only [List.replicate_succ, List.zip_cons_cons, List.mapM_cons, Bind.bind,
                Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
              obtain ⟨u0, hu0, us, hus, rfl⟩ := hm
              have hu0Eq : u0 = .int 0 := by
                cases x with
                | int z =>
                  simp only [laneLogic, IBin.eval, bitsOf, Int.zero_emod, Int.toNat_zero,
                    Nat.and_zero, Nat.cast_zero, Option.map_some, Option.some.injEq] at hu0
                  exact hu0.symm
                | num f x =>
                  simp only [laneLogic, floatMask, Int.zero_emod] at hu0
                  have hne1 : (0 : ℤ) ≠ 2 ^ g.bits - 1 := by omega
                  simp only [hne1, ↓reduceIte, Option.some.injEq] at hu0
                  exact hu0.symm
                | pair _ _ => simp [laneLogic] at hu0
              subst hu0Eq
              simp only [List.length_cons, List.replicate_succ]
              exact congrArg (Val.int 0 :: ·) (ih m' us hus)
        exact hgo as k rs' hrs'
      rw [hrs'Zero] at hof
      obtain ⟨b, hb, hmodEq, _⟩ := ofLanes_head_zeros_bits g 4 .w64 r0 rs'.length vl xl hof hbits
      change xl % 2 ^ 64 = b % 2 ^ g.bits at hmodEq
      rw [hmodEq]
      cases a0 with
      | int z =>
        simp only [laneLogic, IBin.eval, bitsOf, Option.map_some, Option.some.injEq] at hr0; subst hr0
        simp only [Val.bits?, Option.some.injEq] at hb; subst hb
        have hle : (z % 2 ^ g.bits).toNat &&& (mask % 2 ^ g.bits).toNat ≤ (mask % 2 ^ g.bits).toNat :=
          Nat.and_le_right
        rw [hmaskModG] at hle ⊢
        have hmodB : (((z % 2 ^ g.bits).toNat &&& mask.toNat : ℕ) : ℤ) % 2 ^ g.bits =
            ((z % 2 ^ g.bits).toNat &&& mask.toNat : ℕ) :=
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
        rw [hmodB, hmodB]; exact ⟨Nat.cast_nonneg _, by omega⟩
      | num f x =>
        simp only [laneLogic, floatMask, hmaskModG] at hr0
        by_cases h1 : mask = 2 ^ g.bits - 1
        · have hb0 : 0 ≤ b % 2 ^ g.bits := Int.emod_nonneg _ (by positivity)
          have hbLt : b % 2 ^ g.bits < 2 ^ g.bits := Int.emod_lt_of_pos _ (by positivity)
          omega
        · simp only [h1, ↓reduceIte] at hr0
          by_cases h2 : mask = 0
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hr0; subst hr0
            simp only [Val.bits?, Option.some.injEq] at hb; subst hb
            simp [h2]
          · simp only [h2, ↓reduceIte] at hr0
            by_cases h3 : mask = signMask g
            · simp only [h3, ↓reduceIte, Option.some.injEq] at hr0; subst hr0
              simp only [Val.bits?, Option.some.injEq] at hb; subst hb
              split_ifs
              · rw [← h3, hmaskModG]; exact ⟨hmask0, le_rfl⟩
              · simp [hmask0]
            · simp only [h3, ↓reduceIte] at hr0
              by_cases h4 : mask = signMask g - 1
              · simp only [h4, ↓reduceIte] at hr0
                have hg8 : g = .w8 := by cases g <;> simp [signMask, Width.bits] at h4 <;> first | rfl | omega
                subst hg8
                simp only [Option.map_eq_some_iff] at hr0
                obtain ⟨y, hy, rfl⟩ := hr0
                simp only [Val.bits?] at hb
                split_ifs at hb with hw8
                obtain ⟨hb0, hb127⟩ := toBits_abs_w8_le_127 hw8 hy hb
                simp only [signMask, Width.bits] at h4 ⊢
                rw [Int.emod_eq_of_lt hb0 (by omega)]
                omega
              · simp only [h4, ↓reduceIte] at hr0
                by_cases h5 : mask % 2 ^ f.mbits = 0
                · simp only [h5, ↓reduceIte] at hr0
                  cases htr : x.toReal? with
                  | none => simp [htr] at hr0
                  | some y =>
                    simp only [htr, Option.map_some, Option.some.injEq] at hr0; subst hr0
                    simp only [Val.bits?, Option.some.injEq] at hb; subst hb
                    have hle : signExpBits f y &&& mask.toNat ≤ mask.toNat := Nat.and_le_right
                    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)]
                    exact ⟨Nat.cast_nonneg _, by omega⟩
                · simp [h5] at hr0
      | pair _ _ => simp [laneLogic] at hr0

/-- Sound unsigned bitmask bound for `SymTerm` (`evalBitMask t = some mask`):
guarantees that for ANY `envHw, M0, v`, if `t.evalVal envHw M0 = some v`, then
`∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z.toNat &&& mask = z.toNat ∧ mask < 2 ^ 64` (hence `0 ≤ z ≤ mask`).
Supports constants, `u32`/`u64` bitmasking `(a & m)` (with `0 ≤ m < 127`, NOT inspecting `a`!),
left shifts `(a << k)`, bitwise `xor`, and bitwise `or`. -/
def evalBitMask : SymTerm → Option ℕ
  | .const c => if 0 ≤ c ∧ c < 2 ^ 64 then some c.toNat else none
  | .app2 (.ibin .and ⟨.u, w⟩) _ (.const m) =>
    if (w == .w32 || w == .w64) && decide (0 ≤ m ∧ m < 127) then some m.toNat else none
  | .app2 (.shl ⟨.u, w⟩) a (.const k) =>
    if (w == .w32 || w == .w64) && decide (0 ≤ k ∧ k < (w.bits : ℤ)) then
      match evalBitMask a with
      | some ma =>
        let r := ma <<< k.toNat
        if r < 2 ^ w.bits then some r else none
      | none => none
    else none
  | .app2 (.ibin .xor ⟨.u, w⟩) a b =>
    if w == .w32 || w == .w64 then
      match evalBitMask a, evalBitMask b with
      | some ma, some mb =>
        let r := ma ||| mb
        if r < 2 ^ w.bits then some r else none
      | _, _ => none
    else none
  | .app2 (.ibin .or ⟨.u, w⟩) a b =>
    if w == .w32 || w == .w64 then
      match evalBitMask a, evalBitMask b with
      | some ma, some mb =>
        let r := ma ||| mb
        if r < 2 ^ w.bits then some r else none
      | _, _ => none
    else none
  | _ => none

private theorem and_uW_const_int_mask {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {w : Width} (hw : w = .w32 ∨ w = .w64) {va vl : Val 𝕜} {mask : ℤ}
    (hmask0 : 0 ≤ mask) (hmaskLt : mask < 127)
    (hand : Fn2.evalVal envHw M0 (.ibin .and ⟨.u, w⟩) va (.int mask) = some vl) :
    ∃ z : ℤ, vl = .int z ∧ 0 ≤ z ∧ z.toNat &&& mask.toNat = z.toNat := by
  have hwBits : 32 ≤ w.bits := by rcases hw with rfl | rfl <;> decide
  have hpowW : (2 : ℤ) ^ w.bits ≥ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) hwBits
  have hmaskModW : mask % 2 ^ w.bits = mask := Int.emod_eq_of_lt hmask0 (by omega)
  rcases evalVal_ibin_u_scratch (by decide) hand with ⟨xa, _, r, hr, rfl⟩ | ⟨_, hlb⟩
  · simp only [IBin.eval, bitsOf, Option.some.injEq] at hr; subst hr
    have hmNat : (mask % 2 ^ w.bits).toNat = mask.toNat := by rw [hmaskModW]
    have hle : (xa % 2 ^ w.bits).toNat &&& (mask % 2 ^ w.bits).toNat ≤ mask.toNat := by
      rw [hmNat]; exact Nat.and_le_right
    have hmod : (((xa % 2 ^ w.bits).toNat &&& (mask % 2 ^ w.bits).toNat : ℕ) : ℤ) % 2 ^ w.bits =
        ((xa % 2 ^ w.bits).toNat &&& (mask % 2 ^ w.bits).toNat : ℕ) :=
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
    rw [hmod]
    refine ⟨_, rfl, Nat.cast_nonneg _, ?_⟩
    rw [Int.toNat_natCast, hmNat]
    apply Nat.eq_of_testBit_eq
    intro i; simp [Nat.testBit_and]
  · unfold laneBin at hlb
    simp only [Bind.bind, Option.bind_eq_some_iff] at hlb
    obtain ⟨g, _, ls, _, ms, hms, rs, hrs, hof⟩ := hlb
    have hgBits : 8 ≤ g.bits := by cases g <;> decide
    have hpowG : (2 : ℤ) ^ g.bits ≥ 256 := by
      have := pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) hgBits; omega
    have hmaskModG : mask % 2 ^ g.bits = mask := Int.emod_eq_of_lt hmask0 (by omega)
    have hmsForm : ∃ k : ℕ, ms = .int mask :: List.replicate k (.int 0) := by
      unfold Val.lanes at hms
      by_cases hwg : w = g
      · simp only [hwg, ↓reduceIte, Option.some.injEq] at hms; exact ⟨0, hms.symm⟩
      · simp only [hwg, ↓reduceIte] at hms
        split_ifs at hms with hle
        injection hms with hms; subst hms
        have hdivPos : 1 ≤ w.bits / g.bits := by
          rcases hw with rfl | rfl <;> cases g <;> simp [Width.bits] at hle ⊢
        refine ⟨w.bits / g.bits - 1, ?_⟩
        cases hd : w.bits / g.bits with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [List.range_eq_range', List.range'_succ, List.map_cons]
          have h0 : mask / 2 ^ (0 * g.bits) % 2 ^ g.bits = mask := by simpa using hmaskModG
          rw [h0]
          congr 1
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range', List.getElem_replicate, Val.int.injEq]
          have hpow : (2 : ℤ) ^ ((1 + j) * g.bits) ≥ 256 := by
            have hge8 : 8 ≤ (1 + j) * g.bits := by nlinarith
            have := pow_le_pow_right₀ (a := (2 : ℤ)) (by norm_num) hge8; omega
          have hdiv0 : mask / (2 : ℤ) ^ ((1 + j) * g.bits) = 0 := Int.ediv_eq_zero_of_lt hmask0 (by omega)
          simp [hdiv0]
    obtain ⟨k, rfl⟩ := hmsForm
    cases ls with
    | nil =>
      simp only [List.zip_nil_left, List.mapM_nil, Option.pure_def, Option.some.injEq] at hrs
      subst hrs; rw [ofLanes_nil_none] at hof; cases hof
    | cons a0 as =>
      simp only [List.zip_cons_cons, List.mapM_cons, Bind.bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hrs
      obtain ⟨r0, hr0, rs', hrs', rfl⟩ := hrs
      have hrs'Zero : rs' = List.replicate rs'.length (.int 0) := by
        have hgo : ∀ (xs : List (Val 𝕜)) (m : ℕ) (out : List (Val 𝕜)),
            (xs.zip (List.replicate m (.int 0))).mapM (fun (a, b) => laneLogic .and g a b) = some out →
            out = List.replicate out.length (.int 0) := by
          intro xs
          induction xs with
          | nil => intro m out hm; simp at hm; subst hm; rfl
          | cons x xs' ih =>
            intro m out hm
            cases m with
            | zero => simp at hm; subst hm; rfl
            | succ m' =>
              simp only [List.replicate_succ, List.zip_cons_cons, List.mapM_cons, Bind.bind,
                Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
              obtain ⟨u0, hu0, us, hus, rfl⟩ := hm
              have hu0Eq : u0 = .int 0 := by
                cases x with
                | int z =>
                  simp only [laneLogic, IBin.eval, bitsOf, Int.zero_emod, Int.toNat_zero,
                    Nat.and_zero, Nat.cast_zero, Option.map_some, Option.some.injEq] at hu0
                  exact hu0.symm
                | num f x =>
                  simp only [laneLogic, floatMask, Int.zero_emod] at hu0
                  have hne1 : (0 : ℤ) ≠ 2 ^ g.bits - 1 := by omega
                  simp only [hne1, ↓reduceIte, Option.some.injEq] at hu0
                  exact hu0.symm
                | pair _ _ => simp [laneLogic] at hu0
              subst hu0Eq
              simp only [List.length_cons, List.replicate_succ]
              exact congrArg (Val.int 0 :: ·) (ih m' us hus)
        exact hgo as k rs' hrs'
      have hr0Int : ∃ r0z : ℤ, r0 = .int r0z ∧ 0 ≤ r0z ∧ r0z.toNat &&& mask.toNat = r0z.toNat := by
        cases a0 with
        | int z =>
          simp only [laneLogic, IBin.eval, bitsOf, hmaskModG, Option.map_some, Option.some.injEq] at hr0
          subst hr0
          have hle : (z % 2 ^ g.bits).toNat &&& mask.toNat ≤ mask.toNat := Nat.and_le_right
          have hmodB : (((z % 2 ^ g.bits).toNat &&& mask.toNat : ℕ) : ℤ) % 2 ^ g.bits =
              ((z % 2 ^ g.bits).toNat &&& mask.toNat : ℕ) :=
            Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega)
          rw [hmodB]
          refine ⟨_, rfl, Nat.cast_nonneg _, ?_⟩
          rw [Int.toNat_natCast]
          apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]
        | num f x =>
          simp only [laneLogic, floatMask, hmaskModG] at hr0
          have hsm : 128 ≤ signMask g := by cases g <;> decide
          have hne1 : mask ≠ 2 ^ g.bits - 1 := by omega
          have hne3 : mask ≠ signMask g := by omega
          have hne4 : mask ≠ signMask g - 1 := by omega
          simp only [hne1, hne3, hne4, ↓reduceIte] at hr0
          by_cases h2 : mask = 0
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hr0; subst hr0
            exact ⟨0, rfl, le_rfl, by simp⟩
          · simp only [h2, ↓reduceIte] at hr0
            by_cases h5 : mask % 2 ^ f.mbits = 0
            · simp only [h5, ↓reduceIte, Option.map_eq_some_iff] at hr0
              obtain ⟨y, _, rfl⟩ := hr0
              refine ⟨_, rfl, Nat.cast_nonneg _, ?_⟩
              rw [Int.toNat_natCast]
              apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]
            · simp [h5] at hr0
        | pair _ _ => simp [laneLogic] at hr0
      obtain ⟨r0z, rfl, hr0z0, hr0zMask⟩ := hr0Int
      have hr0zLe : r0z.toNat ≤ mask.toNat := hr0zMask ▸ Nat.and_le_right
      rw [hrs'Zero] at hof
      obtain ⟨hvlEq, _⟩ := ofLanes_int_head_zeros g 4 w r0z rs'.length vl hr0z0 (by omega) hof
      exact ⟨r0z, hvlEq, hr0z0, hr0zMask⟩

private theorem evalBitMask_sound {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {t : SymTerm} {mask : ℕ} {v : Val 𝕜},
      evalBitMask t = some mask →
      t.evalVal envHw M0 = some v →
      ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z.toNat &&& mask = z.toNat ∧ mask < 2 ^ 64 := by
  intro t
  induction t with
  | const c =>
    intro mask v hm hv
    simp only [evalBitMask] at hm
    split_ifs at hm with hc
    injection hm with hm; subst hm
    simp only [SymTerm.evalVal, Option.some.injEq] at hv; subst hv
    exact ⟨c, rfl, hc.1, Nat.and_self _, by omega⟩
  | var _ | unknown =>
    intro _ _ hm _; simp [evalBitMask] at hm
  | app1 _ _ _ | app3 _ _ _ _ _ _ _ =>
    intro _ _ hm _; simp [evalBitMask] at hm
  | app2 f a b iha ihb =>
    intro mask v hm hv
    cases f with
    | ibin op ity =>
      rcases ity with ⟨bk, w⟩
      cases op <;> cases bk <;> try (simp [evalBitMask] at hm; done)
      · -- `and ⟨.u, w⟩`
        cases b <;> try (simp [evalBitMask] at hm; done)
        rename_i m
        simp only [evalBitMask, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
        split_ifs at hm with hcond
        injection hm with hm; subst hm
        obtain ⟨hw, hm0, hmLt⟩ := hcond
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, _, _, hmEq, hand⟩ := hv
        injection hmEq with hmEq; subst hmEq
        obtain ⟨z, rfl, hz0, hzMask⟩ := and_uW_const_int_mask hw hm0 hmLt hand
        exact ⟨z, rfl, hz0, hzMask, by omega⟩
      · -- `or ⟨.u, w⟩`
        simp only [evalBitMask] at hm
        split_ifs at hm with hw
        simp only [Bool.or_eq_true, beq_iff_eq] at hw
        cases hma : evalBitMask a with
        | none => simp [hma] at hm
        | some ma =>
          cases hmb : evalBitMask b with
          | none => simp [hma, hmb] at hm
          | some mb =>
            simp only [hma, hmb] at hm
            split_ifs at hm with hlt
            injection hm with hm; subst hm
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨va, hva, vb, hvb, hop⟩ := hv
            obtain ⟨za, rfl, hza0, hzaMask, _⟩ := iha hma hva
            obtain ⟨zb, rfl, hzb0, hzbMask, _⟩ := ihb hmb hvb
            have hpowLe : 2 ^ w.bits ≤ 2 ^ 64 := by rcases hw with rfl | rfl <;> decide
            have h2pow : ((2 ^ w.bits : ℕ) : ℤ) = (2 : ℤ) ^ w.bits := by push_cast; rfl
            have hmaLe : ma ≤ ma ||| mb := by
              have h1 : ma &&& (ma ||| mb) = ma := by
                apply Nat.eq_of_testBit_eq; intro i
                cases h : ma.testBit i <;> simp [Nat.testBit_and, Nat.testBit_or, h]
              calc ma = ma &&& (ma ||| mb) := h1.symm
                _ ≤ ma ||| mb := Nat.and_le_right
            have hmbLe : mb ≤ ma ||| mb := by
              have h1 : mb &&& (ma ||| mb) = mb := by
                apply Nat.eq_of_testBit_eq; intro i
                cases h : mb.testBit i <;> simp [Nat.testBit_and, Nat.testBit_or, h]
              calc mb = mb &&& (ma ||| mb) := h1.symm
                _ ≤ ma ||| mb := Nat.and_le_right
            have hzaLe : za.toNat ≤ ma := hzaMask ▸ Nat.and_le_right
            have hzbLe : zb.toNat ≤ mb := hzbMask ▸ Nat.and_le_right
            have hbitsA : bitsOf w za = za.toNat := by
              rw [bitsOf, Int.emod_eq_of_lt hza0 (by omega : za < (2 : ℤ) ^ w.bits)]
            have hbitsB : bitsOf w zb = zb.toNat := by
              rw [bitsOf, Int.emod_eq_of_lt hzb0 (by omega : zb < (2 : ℤ) ^ w.bits)]
            have hmaskRes : (za.toNat ||| zb.toNat) &&& (ma ||| mb) = za.toNat ||| zb.toNat := by
              apply Nat.eq_of_testBit_eq; intro i
              have ha := congrArg (·.testBit i) hzaMask
              have hb := congrArg (·.testBit i) hzbMask
              simp only [Nat.testBit_and, Nat.testBit_or] at ha hb ⊢
              cases h1 : za.toNat.testBit i <;> cases h2 : zb.toNat.testBit i <;>
                cases h3 : ma.testBit i <;> cases h4 : mb.testBit i <;> simp_all
            have hresLe : za.toNat ||| zb.toNat ≤ ma ||| mb := hmaskRes ▸ Nat.and_le_right
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
              IBin.eval, ITy.read, reduceCtorEq, hbitsA, hbitsB, Option.map_some, Option.some.injEq] at hop
            subst hop
            rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega : ((za.toNat ||| zb.toNat : ℕ) : ℤ) < (2 : ℤ) ^ w.bits)]
            exact ⟨_, rfl, Nat.cast_nonneg _, by rw [Int.toNat_natCast]; exact hmaskRes, by omega⟩
      · -- `xor ⟨.u, w⟩`
        simp only [evalBitMask] at hm
        split_ifs at hm with hw
        simp only [Bool.or_eq_true, beq_iff_eq] at hw
        cases hma : evalBitMask a with
        | none => simp [hma] at hm
        | some ma =>
          cases hmb : evalBitMask b with
          | none => simp [hma, hmb] at hm
          | some mb =>
            simp only [hma, hmb] at hm
            split_ifs at hm with hlt
            injection hm with hm; subst hm
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨va, hva, vb, hvb, hop⟩ := hv
            obtain ⟨za, rfl, hza0, hzaMask, _⟩ := iha hma hva
            obtain ⟨zb, rfl, hzb0, hzbMask, _⟩ := ihb hmb hvb
            have hpowLe : 2 ^ w.bits ≤ 2 ^ 64 := by rcases hw with rfl | rfl <;> decide
            have h2pow : ((2 ^ w.bits : ℕ) : ℤ) = (2 : ℤ) ^ w.bits := by push_cast; rfl
            have hmaLe : ma ≤ ma ||| mb := by
              have h1 : ma &&& (ma ||| mb) = ma := by
                apply Nat.eq_of_testBit_eq; intro i
                cases h : ma.testBit i <;> simp [Nat.testBit_and, Nat.testBit_or, h]
              calc ma = ma &&& (ma ||| mb) := h1.symm
                _ ≤ ma ||| mb := Nat.and_le_right
            have hmbLe : mb ≤ ma ||| mb := by
              have h1 : mb &&& (ma ||| mb) = mb := by
                apply Nat.eq_of_testBit_eq; intro i
                cases h : mb.testBit i <;> simp [Nat.testBit_and, Nat.testBit_or, h]
              calc mb = mb &&& (ma ||| mb) := h1.symm
                _ ≤ ma ||| mb := Nat.and_le_right
            have hzaLe : za.toNat ≤ ma := hzaMask ▸ Nat.and_le_right
            have hzbLe : zb.toNat ≤ mb := hzbMask ▸ Nat.and_le_right
            have hbitsA : bitsOf w za = za.toNat := by
              rw [bitsOf, Int.emod_eq_of_lt hza0 (by omega : za < (2 : ℤ) ^ w.bits)]
            have hbitsB : bitsOf w zb = zb.toNat := by
              rw [bitsOf, Int.emod_eq_of_lt hzb0 (by omega : zb < (2 : ℤ) ^ w.bits)]
            have hmaskRes : (za.toNat ^^^ zb.toNat) &&& (ma ||| mb) = za.toNat ^^^ zb.toNat := by
              apply Nat.eq_of_testBit_eq; intro i
              have ha := congrArg (·.testBit i) hzaMask
              have hb := congrArg (·.testBit i) hzbMask
              simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or] at ha hb ⊢
              cases h1 : za.toNat.testBit i <;> cases h2 : zb.toNat.testBit i <;>
                cases h3 : ma.testBit i <;> cases h4 : mb.testBit i <;> simp_all
            have hresLe : za.toNat ^^^ zb.toNat ≤ ma ||| mb := hmaskRes ▸ Nat.and_le_right
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
              IBin.eval, ITy.read, reduceCtorEq, hbitsA, hbitsB, Option.map_some, Option.some.injEq] at hop
            subst hop
            rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega : ((za.toNat ^^^ zb.toNat : ℕ) : ℤ) < (2 : ℤ) ^ w.bits)]
            exact ⟨_, rfl, Nat.cast_nonneg _, by rw [Int.toNat_natCast]; exact hmaskRes, by omega⟩
    | shl ity =>
      rcases ity with ⟨bk, w⟩
      cases bk <;> try (simp [evalBitMask] at hm; done)
      cases b <;> try (simp [evalBitMask] at hm; done)
      rename_i k
      simp only [evalBitMask, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      split_ifs at hm with hcond
      obtain ⟨hw, hk0, hkLt⟩ := hcond
      cases hma : evalBitMask a with
      | none => simp [hma] at hm
      | some ma =>
        simp only [hma] at hm
        split_ifs at hm with hlt
        injection hm with hm; subst hm
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, _, hkEq, hop⟩ := hv
        injection hkEq with hkEq; subst hkEq
        obtain ⟨za, rfl, hza0, hzaMask, _⟩ := iha hma hva
        have hpowLe : 2 ^ w.bits ≤ 2 ^ 64 := by rcases hw with rfl | rfl <;> decide
        have h2pow : ((2 ^ w.bits : ℕ) : ℤ) = (2 : ℤ) ^ w.bits := by push_cast; rfl
        have hzaLe : za.toNat ≤ ma := hzaMask ▸ Nat.and_le_right
        have hminK : min k.toNat w.bits = k.toNat := Nat.min_eq_left (by omega)
        have hmaskRes : (za.toNat <<< k.toNat) &&& (ma <<< k.toNat) = za.toNat <<< k.toNat := by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_and, Nat.testBit_shiftLeft]
          by_cases hge : i ≥ k.toNat
          · simp only [hge, decide_true, Bool.true_and]
            have ha := congrArg (·.testBit (i - k.toNat)) hzaMask
            simpa [Nat.testBit_and] using ha
          · simp [hge]
        have hresLe : za.toNat <<< k.toNat ≤ ma <<< k.toNat := hmaskRes ▸ Nat.and_le_right
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
          hminK, Option.map_some, Option.some.injEq] at hop
        subst hop
        have hmulEq : za * (2 : ℤ) ^ k.toNat = ((za.toNat <<< k.toNat : ℕ) : ℤ) := by
          rw [Nat.shiftLeft_eq]; push_cast; rw [Int.toNat_of_nonneg hza0]
        rw [hmulEq, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by omega : ((za.toNat <<< k.toNat : ℕ) : ℤ) < (2 : ℤ) ^ w.bits)]
        exact ⟨_, rfl, Nat.cast_nonneg _, by rw [Int.toNat_natCast]; exact hmaskRes, by omega⟩
    | _ => simp [evalBitMask] at hm

/-- Decidable O(1) direct single-mask bound on thread-index arguments `tArg`:
- `((a & mask) + base)` in `_u64` with `0 ≤ mask < 256`, `0 ≤ base`, `base + mask < ntid`; or
- `(a & mask)` in `_u64` with `0 ≤ mask < 256`, `mask < ntid`.
Does NOT inspect `a` at all! -/
def checkTidDirectMask (ntid : ℕ) : SymTerm → Bool
  | .app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) _ (.const mask)) (.const base) =>
    decide (0 ≤ mask ∧ mask < 256 ∧ 0 ≤ base ∧ base + mask < (ntid : ℤ) ∧ base + mask < 2 ^ 64)
  | .app2 (.ibin .and ⟨.u, .w64⟩) _ (.const mask) =>
    decide (0 ≤ mask ∧ mask < 256 ∧ mask < (ntid : ℤ))
  | _ => false

/-- Decidable bitmask bound on thread-index arguments `tArg`:
accepts either `checkTidDirectMask`, or any expression whose unsigned bitmask (`evalBitMask`,
handling `and`/`shl`/`xor`/`or` bit-reconstructions) plus an optional `u64` base lies in `[0, ntid)`.
Does NOT inspect masked inner operands `a` of `(a & m)`! -/
def checkTidMaskBound (ntid : ℕ) (t : SymTerm) : Bool :=
  if checkTidDirectMask ntid t then true
  else match t with
    | .app2 (.ibin .add ⟨.u, .w64⟩) lhs (.const base) =>
      match evalBitMask lhs with
      | some m => decide (0 ≤ base ∧ base + (m : ℤ) < (ntid : ℤ) ∧ base + (m : ℤ) < 2 ^ 64)
      | none => false
    | _ =>
      match evalBitMask t with
      | some m => decide ((m : ℤ) < (ntid : ℤ))
      | none => false

private theorem ofLanes_int_range (g : Width) :
    ∀ (fuel : ℕ) (w : Width) (ls : List (Val 𝕜)) (z : ℤ),
      Val.ofLanes g fuel w ls = some (.int z) →
      (∀ x ∈ ls, ∀ y, x = .int y → 0 ≤ y ∧ y < 2 ^ g.bits) →
      0 ≤ z ∧ z < 2 ^ w.bits := by
  intro fuel
  induction fuel with
  | zero =>
    intro w ls z hof hall
    cases ls with
    | nil => cases hof
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [Val.ofLanes] at hof
        split_ifs at hof with hwg; subst hwg
        injection hof with hof; subst hof
        exact hall _ (List.mem_cons_self ..) z rfl
      | cons _ _ => cases hof
  | succ fuel ih =>
    intro w ls z hof hall
    cases ls with
    | nil => rw [ofLanes_nil_none] at hof; cases hof
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [Val.ofLanes] at hof
        split_ifs at hof with hwg; subst hwg
        injection hof with hof; subst hof
        exact hall _ (List.mem_cons_self ..) z rfl
      | cons _ _ =>
        simp only [Val.ofLanes, Bind.bind, Option.bind_eq_some_iff] at hof
        obtain ⟨h', hh', lo, _, hi, _, hv⟩ := hof
        cases lo with
        | int z1 =>
          cases hi with
          | int z2 =>
            simp only [Option.pure_def, Option.some.injEq, Val.int.injEq] at hv
            subst hv
            have hwh : w.bits = 2 * h'.bits := by cases w <;> cases h' <;> simp [Width.half?] at hh' <;> decide
            have h1 := Int.emod_nonneg z1 (b := (2 : ℤ) ^ h'.bits) (by positivity)
            have h2 := Int.emod_lt_of_pos z1 (b := (2 : ℤ) ^ h'.bits) (by positivity)
            have h3 := Int.emod_nonneg z2 (b := (2 : ℤ) ^ h'.bits) (by positivity)
            have h4 := Int.emod_lt_of_pos z2 (b := (2 : ℤ) ^ h'.bits) (by positivity)
            constructor
            · positivity
            · rw [hwh, two_mul, pow_add]; nlinarith
          | _ => simp at hv
        | _ => simp at hv

private theorem laneLogic_and_int_range (g : Width) (a b : Val 𝕜) (y : ℤ)
    (hl : laneLogic .and g a b = some (.int y)) :
    0 ≤ y ∧ y < 2 ^ g.bits := by
  have hpg : 0 < (2 : ℤ) ^ g.bits := by positivity
  have hfm : ∀ (f : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜) (m : ℤ),
      floatMask .and g f x m = some (.int y) → 0 ≤ y ∧ y < 2 ^ g.bits := by
    intro f x m hf
    unfold floatMask at hf; dsimp only at hf
    by_cases h1 : m % 2 ^ g.bits = 2 ^ g.bits - 1
    · simp [h1] at hf
    · simp only [h1, ↓reduceIte] at hf
      by_cases h2 : m % 2 ^ g.bits = 0
      · simp only [h2, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hf; subst hf; exact ⟨le_rfl, hpg⟩
      · simp only [h2, ↓reduceIte] at hf
        by_cases h3 : m % 2 ^ g.bits = signMask g
        · simp only [h3, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hf; subst hf
          split_ifs
          · have hs1 : 0 ≤ signMask g := by cases g <;> decide
            have hs2 : signMask g < 2 ^ g.bits := by cases g <;> decide
            exact ⟨hs1, hs2⟩
          · exact ⟨le_rfl, hpg⟩
        · simp only [h3, ↓reduceIte] at hf
          by_cases h4 : m % 2 ^ g.bits = signMask g - 1
          · simp only [h4, ↓reduceIte, Option.map_eq_some_iff] at hf
            obtain ⟨_, _, hne⟩ := hf; cases hne
          · simp only [h4, ↓reduceIte] at hf
            by_cases h5 : m % 2 ^ g.bits % 2 ^ f.mbits = 0
            · simp only [h5, ↓reduceIte, Option.map_eq_some_iff, Val.int.injEq] at hf
              obtain ⟨r, _, rfl⟩ := hf
              have hm0 := Int.emod_nonneg m hpg.ne'
              have hmLt := Int.emod_lt_of_pos m hpg
              have hle : signExpBits f r &&& (m % 2 ^ g.bits).toNat ≤ (m % 2 ^ g.bits).toNat := Nat.and_le_right
              have hleZ : ((signExpBits f r &&& (m % 2 ^ g.bits).toNat : ℕ) : ℤ) ≤ m % 2 ^ g.bits := by omega
              exact ⟨Nat.cast_nonneg _, lt_of_le_of_lt hleZ hmLt⟩
            · simp [h5] at hf
  cases a with
  | int za =>
    cases b with
    | int zb =>
      simp only [laneLogic, Option.map_eq_some_iff, Val.int.injEq] at hl
      obtain ⟨r, _, rfl⟩ := hl
      exact ⟨Int.emod_nonneg _ hpg.ne', Int.emod_lt_of_pos _ hpg⟩
    | num f x => exact hfm f x za hl
    | pair _ _ => cases hl
  | num f x =>
    cases b with
    | int zb => exact hfm f x zb hl
    | _ => cases hl
  | pair _ _ => cases hl

/-- Soundness of `checkTidDirectMask` for ANY `envHw` (including `setBound` environments). -/
private theorem tidBound_of_directMask {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {ntid : ℕ} {t : SymTerm}
    (hchk : checkTidDirectMask ntid t = true) :
    ∀ tv : ℤ, t.evalVal envHw M0 = some (.int tv) → 0 ≤ tv ∧ tv < ntid := by
  intro tv hv
  cases t with
  | app2 f lhs rhs =>
    cases f with
    | ibin op ity =>
      rcases ity with ⟨bk, w⟩
      cases op <;> cases bk <;> cases w <;> try (simp [checkTidDirectMask] at hchk; done)
      · -- `add ⟨.u, .w64⟩`
        cases lhs with
        | app2 f2 a m =>
          cases f2 with
          | ibin op2 ity2 =>
            rcases ity2 with ⟨bk2, w2⟩
            cases op2 <;> cases bk2 <;> cases w2 <;> try (simp [checkTidDirectMask] at hchk; done)
            cases m <;> try (simp [checkTidDirectMask] at hchk; done)
            cases rhs <;> try (simp [checkTidDirectMask] at hchk; done)
            rename_i mask base
            simp only [checkTidDirectMask, decide_eq_true_eq] at hchk
            obtain ⟨hm0, hmLt, hb0, hsumNtid, hsum64⟩ := hchk
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨vl, hvl, _, hbaseEq, hadd⟩ := hv
            injection hbaseEq with hbaseEq; subst hbaseEq
            obtain ⟨va, _, _, hmEq, hand⟩ := hvl
            injection hmEq with hmEq; subst hmEq
            rcases evalVal_ibin_u64_scratch (by decide) hadd with ⟨xl, hxlBits, r, hr, htvEq⟩ | ⟨_, hlb⟩
            · simp only [IBin.eval, Option.some.injEq] at hr; subst hr
              injection htvEq with htvEq; subst htvEq
              obtain ⟨hxl0, hxlLe⟩ := and_u64_const_bits_le hm0 hmLt hand hxlBits
              have hmod : (xl + base) % 2 ^ 64 = (xl % 2 ^ 64 + base % 2 ^ 64) % 2 ^ 64 := Int.add_emod xl base _
              have hbMod : base % 2 ^ 64 = base := Int.emod_eq_of_lt hb0 (by omega)
              rw [hmod, hbMod, Int.emod_eq_of_lt (by omega) (by omega)]
              omega
            · rw [laneBin_add_int_none] at hlb; cases hlb
          | _ => simp [checkTidDirectMask] at hchk
        | _ => simp [checkTidDirectMask] at hchk
      · -- `and ⟨.u, .w64⟩`
        cases rhs <;> try (simp [checkTidDirectMask] at hchk; done)
        rename_i mask
        simp only [checkTidDirectMask, decide_eq_true_eq] at hchk
        obtain ⟨hm0, hmLt, hmNtid⟩ := hchk
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, _, _, hmEq, hand⟩ := hv
        injection hmEq with hmEq; subst hmEq
        obtain ⟨h0, hle⟩ := and_u64_const_bits_le hm0 hmLt hand (vl := .int tv) (xl := tv) rfl
        have htvRange : 0 ≤ tv ∧ tv < 2 ^ 64 := by
          rcases evalVal_ibin_u64_scratch (by decide) hand with ⟨xa, _, r, _, htvEq⟩ | ⟨_, hlb⟩
          · injection htvEq with htvEq; subst htvEq
            exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
          · unfold laneBin at hlb
            simp only [Bind.bind, Option.bind_eq_some_iff] at hlb
            obtain ⟨g, _, ls, _, ms, _, rs, hrs, hof⟩ := hlb
            refine ofLanes_int_range g 4 .w64 rs tv hof (fun x hx y hxy => ?_)
            subst hxy
            have hmem : ∃ p ∈ ls.zip ms, laneLogic .and g p.1 p.2 = some (.int y) := by
              have hgo : ∀ (ps : List (Val 𝕜 × Val 𝕜)) (out : List (Val 𝕜)),
                  ps.mapM (fun (a, b) => laneLogic .and g a b) = some out →
                  ∀ v ∈ out, ∃ p ∈ ps, laneLogic .and g p.1 p.2 = some v := by
                intro ps
                induction ps with
                | nil => intro out hm v hv; simp at hm; subst hm; cases hv
                | cons p ps' ih =>
                  intro out hm v hv
                  simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, Option.pure_def,
                    Option.some.injEq] at hm
                  obtain ⟨u, hu, us, hus, rfl⟩ := hm
                  rcases List.mem_cons.mp hv with rfl | htl
                  · exact ⟨p, List.mem_cons_self .., hu⟩
                  · obtain ⟨q, hq, hqu⟩ := ih us hus v htl
                    exact ⟨q, List.mem_cons_of_mem _ hq, hqu⟩
              exact hgo (ls.zip ms) rs hrs (.int y) hx
            obtain ⟨⟨a', b'⟩, _, hl⟩ := hmem
            exact laneLogic_and_int_range g a' b' y hl
        rw [Int.emod_eq_of_lt htvRange.1 htvRange.2] at h0 hle
        omega
    | _ => simp [checkTidDirectMask] at hchk
  | _ => simp [checkTidDirectMask] at hchk

/-- Soundness of `checkTidMaskBound` for ANY `envHw` (including `setBound` environments). -/
theorem tidBound_of_maskCheck {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {ntid : ℕ} {t : SymTerm}
    (hchk : checkTidMaskBound ntid t = true) :
    ∀ tv : ℤ, t.evalVal envHw M0 = some (.int tv) → 0 ≤ tv ∧ tv < ntid := by
  intro tv hv
  unfold checkTidMaskBound at hchk
  by_cases hd : checkTidDirectMask ntid t = true
  · exact tidBound_of_directMask hd tv hv
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hchk
    have hfallback : ∀ (hbm : (match evalBitMask t with | some m => decide ((m : ℤ) < ntid) | none => false) = true),
        0 ≤ tv ∧ tv < ntid := by
      intro hbm
      cases hm : evalBitMask t with
      | none => simp [hm] at hbm
      | some m =>
        simp only [hm, decide_eq_true_eq] at hbm
        obtain ⟨z, hzEq, hz0, hzMask, _⟩ := evalBitMask_sound hm hv
        injection hzEq with hzEq; subst hzEq
        have htvLe : tv.toNat ≤ m := hzMask ▸ Nat.and_le_right
        omega
    match t with
    | .app2 (.ibin .add ⟨.u, .w64⟩) lhs (.const base) =>
      cases hm : evalBitMask lhs with
      | none => simp [hm] at hchk
      | some m =>
        simp only [hm, decide_eq_true_eq] at hchk
        obtain ⟨hb0, hsumNtid, hsum64⟩ := hchk
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨vl, hvl, _, hbaseEq, hadd⟩ := hv
        injection hbaseEq with hbaseEq; subst hbaseEq
        obtain ⟨xl, rfl, hxl0, hxlMask, _⟩ := evalBitMask_sound hm hvl
        have hxlLe : xl.toNat ≤ m := hxlMask ▸ Nat.and_le_right
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
          IBin.eval, ITy.read, reduceCtorEq, Width.bits, Option.map_some, Option.some.injEq,
          Val.int.injEq] at hadd
        subst hadd
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    | .const _ | .var _ | .unknown | .app1 _ _ | .app3 _ _ _ _ => exact hfallback hchk
    | .app2 (.ibin .add ⟨.u, .w64⟩) _ (.var _) | .app2 (.ibin .add ⟨.u, .w64⟩) _ (.app1 _ _)
    | .app2 (.ibin .add ⟨.u, .w64⟩) _ (.app2 _ _ _) | .app2 (.ibin .add ⟨.u, .w64⟩) _ (.app3 _ _ _ _)
    | .app2 (.ibin .add ⟨.u, .w64⟩) _ .unknown => exact hfallback hchk
    | .app2 (.ibin .add ⟨.u, .w8⟩) _ _ | .app2 (.ibin .add ⟨.u, .w16⟩) _ _
    | .app2 (.ibin .add ⟨.u, .w32⟩) _ _ | .app2 (.ibin .add ⟨.u, .w128⟩) _ _
    | .app2 (.ibin .add ⟨.s, _⟩) _ _ | .app2 (.ibin .add ⟨.b, _⟩) _ _ => exact hfallback hchk
    | .app2 (.ibin .sub _) _ _ | .app2 (.ibin .mulLo _) _ _ | .app2 (.ibin .mulHi _) _ _
    | .app2 (.ibin .div _) _ _ | .app2 (.ibin .rem _) _ _ | .app2 (.ibin .min _) _ _
    | .app2 (.ibin .max _) _ _ | .app2 (.ibin .maxRelu _) _ _
    | .app2 (.ibin .and _) _ _ | .app2 (.ibin .or _) _ _ | .app2 (.ibin .xor _) _ _ => exact hfallback hchk
    | .app2 (.shl _) _ _ | .app2 (.shr _) _ _ | .app2 (.mulWide _) _ _ | .app2 (.setp _ _) _ _
    | .app2 (.pbin _) _ _ | .app2 (.pack _) _ _ | .app2 (.fbin _ _ _) _ _ | .app2 (.fsetp _ _ _ _) _ _
    | .app2 (.cvtPack _) _ _ | .app2 (.cvtToF8x2 _) _ _ | .app2 .mmaAcc _ _ | .app2 .mmaSum _ _
    | .app2 (.addx2 _) _ _ | .app2 (.initElem _ _) _ _ | .app2 (.readOf _ _ _) _ _
    | .app2 (.readIn _ _) _ _ | .app2 (.carried _ _ _) _ _ | .app2 (.real _) _ _
    | .app2 (.realCmp _) _ _ | .app2 .idxCons _ _ | .app2 (.zbin _ _) _ _ | .app2 (.zcmp _) _ _
    | .app2 (.tripsOf _) _ _ | .app2 (.cutValue _ _) _ _ => exact hfallback hchk

/-- Whether `t` contains no `.var (.bound _)` and no call/env-reading constructors (`initElem`, `carried`,
`cutValue`, `readOf`, `wgElemOf`, `familyReadOf`, `reduce`, `substHoles`). -/
def noBoundVars : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.bound _) => false
  | .var _ => true
  | .app1 _ a => noBoundVars a
  | .app2 (.initElem ..) _ _ | .app2 (.carried ..) _ _ | .app2 (.cutValue ..) _ _ | .app2 (.readOf ..) _ _ => false
  | .app2 _ a b => noBoundVars a && noBoundVars b
  | .app3 (.wgElemOf ..) _ _ _ | .app3 (.familyReadOf ..) _ _ _ | .app3 (.reduce ..) _ _ _ | .app3 (.substHoles ..) _ _ _ => false
  | .app3 _ a b c => noBoundVars a && noBoundVars b && noBoundVars c

theorem evalVal_setBound_of_noBoundVars {envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {k : Nat} {j : ℤ} :
    ∀ {t : SymTerm}, noBoundVars t = true →
      t.evalVal (fun v => if v == .bound k then some (.int j) else envHw v) M0 = t.evalVal envHw M0 := by
  intro t
  induction t with
  | const _ | unknown => intro _; rfl
  | var v =>
    intro h
    cases v with
    | bound _ => simp [noBoundVars] at h
    | _ => simp [SymTerm.evalVal]
  | app1 _ a iha =>
    intro h; simp only [noBoundVars] at h; simp only [SymTerm.evalVal, iha h]
  | app2 f a b iha ihb =>
    intro h
    cases f <;> try (simp [noBoundVars] at h; done)
    all_goals
      simp only [noBoundVars, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1, ihb h.2]
      cases a.evalVal envHw M0 with
      | none => rfl
      | some u =>
        cases b.evalVal envHw M0 with
        | none => rfl
        | some v => cases u <;> cases v <;> rfl
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f <;> try (simp [noBoundVars] at h; done)
    all_goals
      simp only [noBoundVars, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]

/-- Decidable check via `evalZIntIv` that `t` lies in `[0, S.ntid)` and has no `.bound _` vars. -/
def checkTidZIntBound (S : KernelNumericsSummary) (t : SymTerm) : Bool :=
  if !noBoundVars t then false
  else match evalZIntIv S t with
  | some (lo, hi, false) => decide (0 ≤ lo ∧ hi < (S.ntid : ℤ))
  | _ => false

theorem tidBound_of_zIntCheck {S : KernelNumericsSummary}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) {t : SymTerm}
    (hchk : checkTidZIntBound S t = true) :
    ∀ tv : ℤ, t.evalVal envHw M0 = some (.int tv) → 0 ≤ tv ∧ tv < S.ntid := by
  unfold checkTidZIntBound at hchk
  cases hnb : noBoundVars t with
  | false => simp [hnb] at hchk
  | true =>
    simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    cases hev : evalZIntIv S t with
    | none => simp [hev] at hchk
    | some r =>
      obtain ⟨lo, hi, sw⟩ := r
      cases sw with
      | true => simp [hev] at hchk
      | false =>
        rw [hev] at hchk
        simp only [decide_eq_true_eq] at hchk
        intro tv htv
        obtain ⟨z, hzEq, hzn⟩ := evalZIntIv_sound hparams hint hagH hev htv
        injection hzEq with hz; subst hz
        simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzn
        omega

theorem tidBound_of_zIntCheck_setBound {S : KernelNumericsSummary}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw) (k : Nat) (j : ℤ) {t : SymTerm}
    (hchk : checkTidZIntBound S t = true) :
    ∀ tv : ℤ, t.evalVal (fun v => if v == .bound k then some (.int j) else envHw v) M0 = some (.int tv) →
      0 ≤ tv ∧ tv < S.ntid := by
  have hnb : noBoundVars t = true := by
    unfold checkTidZIntBound at hchk
    cases h : noBoundVars t <;> simp_all
  intro tv htv
  rw [evalVal_setBound_of_noBoundVars hnb] at htv
  exact tidBound_of_zIntCheck hparams hint hagH hchk tv htv

/-- Rule: paired `(ShiftDyHolds, ShiftMagHolds)` for `wgElemOf` propagating arbitrary `P tv`. -/
theorem rule_shift_wgCall_tid {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hbody : ∀ tv kv nv : ℤ, P tv →
      ShiftDyHolds S.shiftSites e unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) ∧
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  have h0 := hbody 0 0 0 hP0
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0 (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) = some vE →
      ∃ tv kv nv : ℤ, P tv ∧
        shiftVal S.shiftSites unspecified (envAtElem envS0 d.depth tv kv nv) (envAtElem envHw0 d.depth tv kv nv) M0 d.body = some vE ∧
        (SymTerm.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg).hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtElem envHw0 d.depth tv kv nv) M0 := by
    intro vE hvE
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
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          cases vn <;> try (simp at hvE)
          rename_i tv kv nv
          have htvB := htIn tv htE
          rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl, hshRuns.2.2.1 d hd tv kv nv] at hvE
          refine ⟨tv, kv, nv, htvB, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
            Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl, (hruns.2.2.2.1 d hd tv kv nv).2]
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, nv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv nv htvP).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, nv, htvP, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv nv htvP).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Rule: paired `(ShiftDyHolds, ShiftMagHolds)` for `familyReadOf` propagating arbitrary `P tv`. -/
theorem rule_shift_familyCall_tid {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hbody : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftDyHolds S.shiftSites e unspecified (envAtIndices envS0 d.depth tv kv d.indices isv) (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body ∧
      ShiftMagHolds S.shiftSites m unspecified (envAtIndices envS0 d.depth tv kv d.indices isv) (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) ∧
    ShiftMagHolds S.shiftSites m unspecified envS envHw M0 F (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have h0 := hbody 0 0 hP0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0 (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) = some vE →
      ∃ tv kv : ℤ, P tv ∧ ∃ isv : List ℤ, isv.length = d.indices.length ∧
        shiftVal S.shiftSites unspecified (envAtIndices envS0 d.depth tv kv d.indices isv) (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hvE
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
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          rename_i tv kv
          have htvB := htIn tv htE
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, htvB, isv, hlen, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH,
            Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  constructor
  · refine ⟨h0.1.1, h0.1.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv htvP isv hlen).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv htvP isv hlen).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩
end ThreadInPropagation

/-! ## 8. Non-Shifted `assumedEx2` Bridge (`S.shiftSites = []`) -/

section NonShiftedAssumedEx2

private theorem readExpShift_nil_and_log2e_bwd (t : SymTerm) :
    readExpShift [] t = t.readExp ∧ log2eMultipleShift [] t = t.log2eMultiple := by
  have ihR : ∀ u : SymTerm, sizeOf u < sizeOf t → readExpShift [] u = u.readExp :=
    fun u _ => (readExpShift_nil_and_log2e_bwd u).1
  have ihL : ∀ u : SymTerm, sizeOf u < sizeOf t → log2eMultipleShift [] u = u.log2eMultiple :=
    fun u _ => (readExpShift_nil_and_log2e_bwd u).2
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
        · rw [log2eMultipleShift.eq_def, SymTerm.log2eMultiple.eq_def]; dsimp only; rw [hLa, hLb]; rfl
        · rw [log2eMultipleShift.eq_def, SymTerm.log2eMultiple.eq_def]; dsimp only; rw [hLa, hLb]; rfl
        · cases b with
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

private theorem readExpShift_nil_bwd (t : SymTerm) : readExpShift [] t = t.readExp :=
  (readExpShift_nil_and_log2e_bwd t).1

private theorem shiftEvalVal_nil_bwd (unspecified : Unspecified ℝ) (env : Var → Option (Val ℝ)) (M0 : Mem ℝ) :
    ∀ t : SymTerm, shiftEvalVal [] unspecified env env M0 t = t.evalVal env M0
  | .const _ | .var _ | .unknown => rfl
  | .app1 f a => by
    cases f with
    | assumed s =>
      simp only [shiftEvalVal, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
        SymTerm.evalVal, shiftEvalVal_nil_bwd unspecified env M0 a]
      cases a.evalVal env M0 <;> rfl
    | _ =>
      simp only [shiftEvalVal, SymTerm.evalVal, shiftEvalVal_nil_bwd unspecified env M0 a]
  | .app2 f a b => by
    simp only [shiftEvalVal, SymTerm.evalVal,
      shiftEvalVal_nil_bwd unspecified env M0 a, shiftEvalVal_nil_bwd unspecified env M0 b]
  | .app3 f a b c => by
    cases f with
    | selp =>
      simp only [shiftEvalVal, SymTerm.evalVal,
        shiftEvalVal_nil_bwd unspecified env M0 a,
        shiftEvalVal_nil_bwd unspecified env M0 b,
        shiftEvalVal_nil_bwd unspecified env M0 c]
    | wgElemOf g s w =>
      simp only [shiftEvalVal, SymTerm.evalVal,
        shiftEvalVal_nil_bwd unspecified env M0 a,
        shiftEvalVal_nil_bwd unspecified env M0 b,
        shiftEvalVal_nil_bwd unspecified env M0 c]
      rfl
    | familyReadOf g s p =>
      simp only [shiftEvalVal, SymTerm.evalVal,
        shiftEvalVal_nil_bwd unspecified env M0 a,
        shiftEvalVal_nil_bwd unspecified env M0 b]
      rfl
    | reduce op k =>
      cases op with
      | msum | radd =>
        have ihc : ∀ x : ℤ,
            shiftEvalVal [] unspecified
              (fun v => if v == .bound k then some (.int x) else env v)
              (fun v => if v == .bound k then some (.int x) else env v) M0 c =
            c.evalVal (fun v => if v == .bound k then some (.int x) else env v) M0 :=
          fun x => shiftEvalVal_nil_bwd unspecified _ M0 c
        simp only [shiftEvalVal, SymTerm.evalVal,
          shiftEvalVal_nil_bwd unspecified env M0 a,
          shiftEvalVal_nil_bwd unspecified env M0 b, ihc]
        rfl
      | _ =>
        simp only [shiftEvalVal, SymTerm.evalVal,
          shiftEvalVal_nil_bwd unspecified env M0 a,
          shiftEvalVal_nil_bwd unspecified env M0 b,
          shiftEvalVal_nil_bwd unspecified env M0 c]
    | _ =>
      simp only [shiftEvalVal, SymTerm.evalVal,
        shiftEvalVal_nil_bwd unspecified env M0 a,
        shiftEvalVal_nil_bwd unspecified env M0 b,
        shiftEvalVal_nil_bwd unspecified env M0 c]

private theorem shiftVal_nil_bwd (unspecified : Unspecified ℝ) (env : Var → Option (Val ℝ)) (M0 : Mem ℝ) (t : SymTerm) :
    shiftVal [] unspecified env env M0 t = exactVal env M0 t := by
  simp only [shiftVal, exactVal, readExpShift_nil_bwd t, shiftEvalVal_nil_bwd]

/-- Extract `AssumedFloatRangesHold unspecified env env M0` from `S.DefsRun` when `S.shiftSites = []`
and `S.assumedFloatRanges ≠ []`. -/
theorem assumedFloatRangesHold_of_defsRun {S : KernelNumericsSummary} {unspecified : Unspecified ℝ}
    {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hsh : S.shiftSites = []) (hne : S.assumedFloatRanges ≠ [])
    (hruns : S.DefsRun unspecified env M0) :
    S.AssumedFloatRangesHold unspecified env env M0 := by
  obtain ⟨envS, _, _, hEq, _, _, _, hFR, _, _⟩ := hruns.2.2.2.2.2.2.2.2 (Or.inr (Or.inr (Or.inr hne)))
  rw [hEq hsh] at hFR
  exact hFR

/-- Non-shifted `DyEst` wrapper around `rule_shift_assumedEx2` for kernels with `S.shiftSites = []`
and `exactRange` asserts on `ex2.approx` (when `readsMath = false`). -/
theorem rule_dy_assumedEx2 {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hshNil : S.shiftSites = [])
    (hFR : S.AssumedFloatRangesHold unspecified env0 env0 M0)
    (hagree : EnvGlobalAgree env0 env) (hth : ThreadIn S.ntid env)
    {s : Nat} {ftz : Bool} {aLo aHi : ℚ} {arg : SymTerm} {eArg out : DyEst}
    (hmem : (s, .fp32, aLo, aHi, .app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) ∈ S.assumedFloatRanges)
    (hnm : readsMath (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg) = false)
    (hchk : checkAssumedEx2 aLo aHi eArg out = true)
    (harg : eArg.Holds unspecified env M0 .fp32 arg) :
    out.Holds unspecified env M0 .fp32
      (.app1 (.assumed s) (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) arg)) := by
  have hArgSh : ShiftDyHolds S.shiftSites eArg unspecified env env M0 .fp32 arg := by
    refine ⟨harg.1, harg.2.1, fun v hv => ?_⟩
    rw [hshNil, shiftVal_nil_bwd] at hv
    exact harg.2.2 v hv
  have hRes := rule_shift_assumedEx2 (S := S) hisa hFR hagree hagree (EnvShiftAgree.refl env) hth
    (by rw [hshNil]; rfl) hmem hnm hchk hArgSh
  refine ⟨hRes.1, hRes.2.1, fun v hv => ?_⟩
  apply hRes.2.2 v
  rw [hshNil, shiftVal_nil_bwd]
  exact hv

/-- Decidable check for `rule_dy_assumedEx2_log2e`: verifies `0 ≤ aLo ≤ aHi ≤ 2` and bounds the
`ex2.approx(mul u fp32Log2e)` error against `exp(u) = 2^(u / ln 2)`, accounting for the
`|fp32(log2 e) · ln 2 - 1| ≤ 2^-26` approximation error in `rEff = eArg.rel * (1 + 2^-26) + 2^-26`
and `|u / ln 2| ≤ 2 * |u * fp32(log2 e)| ≤ 2 * eArg.size`. -/
def checkAssumedEx2Log2e (aLo aHi : ℚ) (eArg out : DyEst) : Bool :=
  let rEff := (eArg.rel.mul (Dy.one.add (Dy.pow2 (-26)))).add (Dy.pow2 (-26))
  let szCap := ((Dy.ofInt 2).mul eArg.size).min (Dy.ofInt 130)
  let δ := (rEff.mul szCap).add eArg.abs
  let rExp := out.rel.sub ((Dy.ofInt 23).mul (Dy.pow2 (-26)))
  let tHi := (δ.add (Dy.pow2 (-126))).mul dyLn2HiTight
  eArg.valid && out.valid &&
  Dy.zero.leRat aLo && Dy.ratLe aHi (Dy.ofInt 2) &&
  out.lo.leRat aLo && Dy.ratLe aHi out.hi &&
  rEff.le (Dy.pow2 (-16)) && eArg.abs.le (Dy.pow2 (-4)) &&
  δ.le (Dy.pow2 (-4)) && rExp.nonneg && rExp.le (Dy.pow2 (-4)) &&
  (tHi.mul (Dy.one.add rExp)).le rExp &&
  (Dy.pow2 (-124)).le out.abs

private theorem readExp_ex2_mul_log2e (mEx mMul : FMods) (u : SymTerm) (constRight : Bool)
    (hNotConst : (constRight || match u with | .const _ => false | _ => true) = true) :
    let mulTerm := if constRight
      then SymTerm.app2 (.fbin .mul mMul .f32) u (.const fp32Log2e)
      else SymTerm.app2 (.fbin .mul mMul .f32) (.const fp32Log2e) u
    (SymTerm.app1 (.fun1 .ex2 mEx .f32) mulTerm).readExp =
      .app1 (.fun1 .exp mEx .f32) u.readExp ∧
    mulTerm.readExp = (if constRight
      then SymTerm.app2 (.fbin .mul mMul .f32) u.readExp (.const fp32Log2e)
      else SymTerm.app2 (.fbin .mul mMul .f32) (.const fp32Log2e) u.readExp) := by
  have _ : (fp32Log2e : ℤ) ≠ fp32Ln2 := by decide
  cases constRight with
  | true =>
    dsimp only
    constructor
    · rw [SymTerm.readExp.eq_def]; simp
    · cases u with
      | app1 g x =>
        cases g with
        | fun1 op m' ty' => cases op <;> cases ty' <;> rfl
        | _ => rfl
      | _ => rfl
  | false =>
    dsimp only at hNotConst ⊢
    cases u with
    | const _ => simp at hNotConst
    | app1 g x =>
      constructor
      · rw [SymTerm.readExp.eq_def]; simp
      · cases g with
        | fun1 op m' ty' => cases op <;> cases ty' <;> rfl
        | _ => rfl
    | _ =>
      constructor
      · rw [SymTerm.readExp.eq_def]; simp
      · rfl

/-- Non-shifted `DyEst` rule for `assumed s (ex2.approx{.ftz}.f32 (mul u fp32Log2e))` (or commuted)
when `S.shiftSites = []` and `AssumedFloatRangesHold` asserts the exact value `exp(u) ∈ [aLo, aHi] ⊆ [0, 2]`
(e.g., `DSinkReduceKernel`'s `exp(sink - lse) ∈ [0, 1]`). -/
theorem rule_dy_assumedEx2_log2e {S : KernelNumericsSummary}
    {unspecified : Unspecified ℝ} (hisa : unspecified.WithinIsa)
    {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hshNil : S.shiftSites = [])
    (hFR : S.AssumedFloatRangesHold unspecified env0 env0 M0)
    (hagree : EnvGlobalAgree env0 env) (hth : ThreadIn S.ntid env)
    {s : Nat} {ftz : Bool} {mMul : FMods} (hmSat : mMul.sat = false)
    {aLo aHi : ℚ} {u : SymTerm} {constRight : Bool} {eArg out : DyEst}
    (hNotConst : (constRight || match u with | .const _ => false | _ => true) = true)
    (hmem : (s, .fp32, aLo, aHi, .app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32)
      (if constRight then SymTerm.app2 (.fbin .mul mMul .f32) u (.const fp32Log2e)
       else SymTerm.app2 (.fbin .mul mMul .f32) (.const fp32Log2e) u)) ∈ S.assumedFloatRanges)
    (hchk : checkAssumedEx2Log2e aLo aHi eArg out = true)
    (harg : eArg.Holds unspecified env M0 .fp32
      (if constRight then SymTerm.app2 (.fbin .mul mMul .f32) u (.const fp32Log2e)
       else SymTerm.app2 (.fbin .mul mMul .f32) (.const fp32Log2e) u)) :
    out.Holds unspecified env M0 .fp32
      (.app1 (.assumed s) (.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32)
        (if constRight then SymTerm.app2 (.fbin .mul mMul .f32) u (.const fp32Log2e)
         else SymTerm.app2 (.fbin .mul mMul .f32) (.const fp32Log2e) u))) := by
  set mulTerm := if constRight
    then SymTerm.app2 (.fbin .mul mMul .f32) u (.const fp32Log2e)
    else SymTerm.app2 (.fbin .mul mMul .f32) (.const fp32Log2e) u
  set ex2Term := SymTerm.app1 (.fun1 .ex2 { ftz := ftz, approx := true } .f32) mulTerm
  unfold checkAssumedEx2Log2e at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, DyEst.valid] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hERel0, hEAbs0⟩, _⟩, ⟨⟨hORel0, hOAbs0⟩, _⟩⟩, _⟩, haHi2⟩,
    hLoLe⟩, hHiLe⟩, hREff16⟩, hEAbs4⟩, hδLe⟩, hrExp0⟩, hrExpMax⟩, hExpChk⟩, hAbsLe⟩ := hchk
  have hORel0' : (0 : ℝ) ≤ out.rel.toField := Dy.nonneg_sound hORel0
  have hOAbs0' : (0 : ℝ) ≤ out.abs.toField := Dy.nonneg_sound hOAbs0
  have hERel0' : (0 : ℝ) ≤ eArg.rel.toField := Dy.nonneg_sound hERel0
  have hEAbs0' : (0 : ℝ) ≤ eArg.abs.toField := Dy.nonneg_sound hEAbs0
  set rEffDy := (eArg.rel.mul (Dy.one.add (Dy.pow2 (-26)))).add (Dy.pow2 (-26))
  have hREff0' : (0 : ℝ) ≤ rEffDy.toField := by
    simp only [rEffDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]
    positivity
  have hREff16' : (rEffDy.toField : ℝ) ≤ (2 : ℝ) ^ (-16 : ℤ) := by
    simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hREff16
  have hEAbs4' : (eArg.abs.toField : ℝ) ≤ 1 / 16 := by
    have := Dy.le_sound (𝕜 := ℝ) hEAbs4; norm_num [Dy.toField_pow2] at this ⊢; linarith
  have hAbsBnd : (2 : ℝ) ^ (-124 : ℤ) ≤ out.abs.toField := by
    simpa [Dy.toField_pow2] using Dy.le_sound (𝕜 := ℝ) hAbsLe
  refine ⟨hORel0', hOAbs0', fun vE hvE => ?_⟩
  have hvESh : shiftVal S.shiftSites unspecified env env M0 (.app1 (.assumed s) ex2Term) = some vE := by
    rw [hshNil, shiftVal_nil_bwd]; exact hvE
  obtain ⟨yR, hofR, hyLoR, hyHiR⟩ := hFR s .fp32 aLo aHi ex2Term hmem env env hagree hagree
    (EnvShiftAgree.refl env) hth vE hvESh
  obtain ⟨hReadEx2, hReadMul⟩ := readExp_ex2_mul_log2e { ftz := ftz, approx := true } mMul u constRight hNotConst
  have hExactEx2 : exactVal env M0 (.app1 (.assumed s) ex2Term) =
      (exactVal env M0 u).bind (Fn1.evalVal M0 (.fun1 .exp { ftz := ftz, approx := true } .f32)) := by
    have hR : (SymTerm.app1 (.assumed s) ex2Term).readExp =
        .app1 (.assumed s) (.app1 (.fun1 .exp { ftz := ftz, approx := true } .f32) u.readExp) := by
      rw [SymTerm.readExp.eq_def]; dsimp only [ex2Term, mulTerm]; rw [hReadEx2]
    simp only [exactVal, hR, SymTerm.evalVal, Option.bind_eq_bind]
    cases (u.readExp).evalVal env M0 with
    | none => rfl
    | some vu =>
      simp only [Option.bind_some]
      cases Fn1.evalVal M0 (.fun1 .exp { ftz := ftz, approx := true } .f32) vu <;> rfl
  rw [hExactEx2] at hvE
  cases hvu : exactVal env M0 u with
  | none => simp [hvu] at hvE
  | some vu =>
    rw [hvu, Option.bind_some, evalVal_fun1_exact M0 .exp _ .f32 vu, exactLanes_scalar _ _ rfl] at hvE
    cases hofU : FP.ofVal (𝕜 := ℝ) .fp32 vu with
    | none =>
      simp [FP.elem, FTy.packed, FTy.fmt, hofU] at hvE
    | some uExt =>
      have hElemU : FP.elem (𝕜 := ℝ) .f32 false vu = some uExt := elem_of_ofVal rfl hofU
      rw [hElemU, Option.bind_some] at hvE
      set c : ℝ := (12102203 : ℝ) * (2 : ℝ) ^ (-23 : ℤ)
      have hcPos : 0 < c := by positivity
      have hEvalMul : ∀ (z : ExtReal ℝ), FP.mul uExt (c : ExtReal ℝ) = some z →
          exactVal env M0 mulTerm = some (.num .fp32 z) := by
        intro z hz
        have hMulVal : exactVal env M0 mulTerm =
            if constRight then Fn2.evalVal env M0 (.fbin .mul mMul .f32) vu (.int fp32Log2e)
            else Fn2.evalVal env M0 (.fbin .mul mMul .f32) (.int fp32Log2e) vu := by
          simp only [exactVal, mulTerm, hReadMul]
          cases constRight <;>
            simp only [Bool.false_eq_true, ↓reduceIte, SymTerm.evalVal, Option.bind_eq_bind,
              show (u.readExp).evalVal env M0 = some vu from hvu, Option.bind_some]
        rw [hMulVal]
        have hElemC : FP.elem (𝕜 := ℝ) .f32 false (.int fp32Log2e) = some (c : ExtReal ℝ) :=
          elem_of_ofVal rfl fp32Log2e_decode
        cases constRight with
        | true =>
          simp only [↓reduceIte, evalVal_fbin_exact env M0 .mul mMul hmSat .f32,
            exactLanes_scalar .f32 _ rfl, hElemU, hElemC, Option.bind_some, FP.bin, hz, Option.map_some, FTy.fmt]
        | false =>
          have hzComm : FP.mul (c : ExtReal ℝ) uExt = some z := by
            cases uExt with
            | none => simpa [FP.mul, hcPos.ne', hcPos] using hz
            | some a =>
              cases a with
              | top => simpa [FP.mul, hcPos.ne', hcPos] using hz
              | coe r =>
                simp only [FP.mul, Option.some.injEq] at hz ⊢
                rw [mul_comm]; exact hz
          simp only [Bool.false_eq_true, ↓reduceIte, evalVal_fbin_exact env M0 .mul mMul hmSat .f32,
            exactLanes_scalar .f32 _ rfl, hElemU, hElemC, Option.bind_some, FP.bin, hzComm, Option.map_some, FTy.fmt]
      -- Rule out `uExt = ⊥` or `uExt = ⊤` via `harg` (which forces `mulTerm` to be finite)
      cases uExt with
      | none =>
        have hmBot : FP.mul (⊥ : ExtReal ℝ) (c : ExtReal ℝ) = some ⊥ := by
          simp [FP.mul, hcPos.ne', hcPos, FP.inf]
        obtain ⟨xE', _, _, _, hofBot, _⟩ := harg.2.2 _ (hEvalMul ⊥ hmBot)
        simp [FP.ofVal] at hofBot
      | some uTop =>
        cases uTop with
        | top =>
          have hmTop : FP.mul (⊤ : ExtReal ℝ) (c : ExtReal ℝ) = some ⊤ := by
            simp [FP.mul, hcPos.ne', hcPos, FP.inf]
          obtain ⟨xE', _, _, _, hofTop, _⟩ := harg.2.2 _ (hEvalMul ⊤ hmTop)
          simp [FP.ofVal] at hofTop
        | coe uE =>
          simp only [FP.un, Option.map_some, Option.some.injEq] at hvE
          subst hvE
          have hmFin : FP.mul (uE : ExtReal ℝ) (c : ExtReal ℝ) = some ((uE * c : ℝ) : ExtReal ℝ) := rfl
          obtain ⟨xMulE, xH, vaH, haHw, hofMulE, hofH, hxMulLo, hxMulHi, hxMulErr⟩ :=
            harg.2.2 _ (hEvalMul _ hmFin)
          have hxMulEq : xMulE = uE * c := by
            simp only [FP.ofVal, ↓reduceIte, Option.some.injEq] at hofMulE
            exact (WithTop.coe_inj.mp (WithBot.coe_inj.mp hofMulE)).symm
          subst hxMulEq
          have hyEq : Real.exp uE = yR := by
            simp only [FTy.fmt, FP.ofVal, ↓reduceIte, Option.some.injEq] at hofR
            exact WithTop.coe_inj.mp (WithBot.coe_inj.mp hofR)
          have hlog2Pos : 0 < Real.log 2 := by have := ln2_gt; linarith
          set xE : ℝ := uE / Real.log 2
          have hxE_mul : xE * Real.log 2 = uE := div_mul_cancel₀ uE hlog2Pos.ne'
          set yEx : ℝ := Real.exp uE
          have hyExEq : Real.exp (xE * Real.log 2) = yEx := by rw [hxE_mul]
          have hyExPos : 0 < yEx := Real.exp_pos _
          have hyLe2 : yEx ≤ 2 := by
            have h2 : (aHi : ℝ) ≤ 2 := by simpa [Dy.toField_ofInt] using Dy.ratLe_sound (𝕜 := ℝ) haHi2
            rw [hyEq]; exact hyHiR.trans h2
          have hxLe1 : xE ≤ 1 := by
            have hexp1 : Real.exp (1 * Real.log 2) = 2 := by rw [one_mul, Real.exp_log (by norm_num)]
            have hmul : xE * Real.log 2 ≤ 1 * Real.log 2 :=
              Real.exp_le_exp.mp ((hyExEq.trans_le hyLe2).trans_eq hexp1.symm)
            exact le_of_mul_le_mul_right hmul hlog2Pos
          -- Relate `uE * c` to `xE = uE / ln 2` using `|c * ln 2 - 1| ≤ 2^-26`
          have hcLn : |c * Real.log 2 - 1| ≤ (2 : ℝ) ^ (-26 : ℤ) := fp32Log2e_mul_log2_sub_one
          have hDiffMul : uE * c - xE = xE * (c * Real.log 2 - 1) := by
            have h1 : uE * c = xE * (c * Real.log 2) := by
              rw [← hxE_mul]; ring
            rw [h1]; ring
          have hAbsDiffMul : |uE * c - xE| ≤ (2 : ℝ) ^ (-26 : ℤ) * |xE| := by
            rw [hDiffMul, abs_mul, mul_comm |xE|]
            exact mul_le_mul_of_nonneg_right hcLn (abs_nonneg _)
          have hAbsMulLe : |uE * c| ≤ (1 + (2 : ℝ) ^ (-26 : ℤ)) * |xE| := by
            have htri : |uE * c| ≤ |xE| + |uE * c - xE| := by
              have h := abs_add_le xE (uE * c - xE)
              simpa [add_sub_cancel] using h
            linarith only [htri, hAbsDiffMul]
          have hxAbsLe2Mul : |xE| ≤ 2 * |uE * c| := by
            have htri : |xE| ≤ |uE * c| + |uE * c - xE| := by
              have h := abs_add_le (uE * c) (xE - uE * c)
              rw [abs_sub_comm] at h
              simpa [add_sub_cancel] using h
            have h26 : 2 * |uE * c - xE| ≤ |xE| := by
              have h1 := mul_le_mul_of_nonneg_left hAbsDiffMul (by norm_num : (0 : ℝ) ≤ 2)
              have h2 : (2 : ℝ) * ((2 : ℝ) ^ (-26 : ℤ) * |xE|) ≤ 1 * |xE| := by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
              simpa [one_mul] using h1.trans h2
            linarith only [htri, h26]
          have hxErrEff : |xH - xE| ≤ rEffDy.toField * |xE| + eArg.abs.toField := by
            have htri : |xH - xE| ≤ |xH - uE * c| + |uE * c - xE| := by
              have h := abs_add_le (xH - uE * c) (uE * c - xE)
              simpa [sub_add_sub_cancel] using h
            have hm1 : eArg.rel.toField * |uE * c| ≤ eArg.rel.toField * ((1 + (2 : ℝ) ^ (-26 : ℤ)) * |xE|) :=
              mul_le_mul_of_nonneg_left hAbsMulLe hERel0'
            have hEqR : rEffDy.toField * |xE| =
                eArg.rel.toField * ((1 + (2 : ℝ) ^ (-26 : ℤ)) * |xE|) + (2 : ℝ) ^ (-26 : ℤ) * |xE| := by
              simp only [rEffDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2]
              ring
            linarith only [htri, hxMulErr, hAbsDiffMul, hm1, hEqR]
          have hMain : ∃ rHw : ℝ,
              FP.fit .f32 { ftz := ftz, approx := true }
                ((unspecified.approx1 .ex2 { ftz := ftz, approx := true } .f32 (flushVal .fp32 ftz xH) : ℝ) : ExtReal ℝ) =
                some (rHw : ExtReal ℝ) ∧
              |rHw - yEx| ≤ out.rel.toField * |yEx| + out.abs.toField := by
            by_cases hTail : xE < -130
            · obtain ⟨rHw, hrHw, herr⟩ := bwd_ex2_approx_hw_tail hisa ftz hREff0' hREff16' hEAbs4' hTail hxErrEff
              rw [hyExEq] at herr
              refine ⟨rHw, hrHw, ?_⟩
              have hnonneg : 0 ≤ out.rel.toField * |yEx| := mul_nonneg hORel0' (abs_nonneg _)
              linarith only [herr, hAbsBnd, hnonneg]
            · push Not at hTail
              have hxAbs130 : |xE| ≤ 130 := abs_le.mpr ⟨by linarith, by linarith⟩
              have hxAbsSz : |xE| ≤ 2 * eArg.size.toField := by
                have hSz := DyEst.abs_le_size hxMulLo hxMulHi
                linarith only [hxAbsLe2Mul, hSz]
              set szCapDy := ((Dy.ofInt 2).mul eArg.size).min (Dy.ofInt 130)
              set δDy := (rEffDy.mul szCapDy).add eArg.abs
              set rExpDy := out.rel.sub ((Dy.ofInt 23).mul (Dy.pow2 (-26)))
              have hxAbsCap : |xE| ≤ szCapDy.toField := by
                simp only [szCapDy, Dy.toField_min, Dy.toField_mul, Dy.toField_ofInt]
                exact le_min (by exact_mod_cast hxAbsSz) (by exact_mod_cast hxAbs130)
              have hxDiffδ : |xH - xE| ≤ δDy.toField := by
                simp only [δDy, Dy.toField_add, Dy.toField_mul]
                have := mul_le_mul_of_nonneg_left hxAbsCap hREff0'
                linarith only [hxErrEff, this]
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
              rw [hyExEq] at herr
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
          have hHw : (SymTerm.app1 (.assumed s) ex2Term).hwVal unspecified env M0 =
              some (.num .fp32 (rHw : ExtReal ℝ)) := by
            simp only [SymTerm.hwVal, ex2Term, haHw, Option.bind_eq_bind, Option.bind_some]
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

end NonShiftedAssumedEx2

/-! ## General SM80/SM90 `dotTree` (`mmaSum`/`selp`), Packed-Lane Family & Write-Family Rules -/

section DotTreeAndFamilyRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Rule: weaken a `UniformDotDyMagHolds` bound via `DyEst.leWeaken` and `MagDyEst.leWeaken`. -/
theorem rule_shift_dotWeaken_dyMag {sites : List Nat} {ty : FTy} {n : Nat}
    {eA eB eA' eB' : DyEst} {mA mB mA' mB' : MagDyEst}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {d : SymTerm}
    (hEA : DyEst.leWeaken eA eA' = true) (hEB : DyEst.leWeaken eB eB' = true)
    (hMA : MagDyEst.leWeaken mA mA' = true) (hMB : MagDyEst.leWeaken mB mB' = true)
    (hd : UniformDotDyMagHolds sites ty n eA eB mA mB unspecified envS envHw M0 d) :
    UniformDotDyMagHolds sites ty n eA' eB' mA' mB' unspecified envS envHw M0 d := by
  simp only [DyEst.leWeaken, MagDyEst.leWeaken, Bool.and_eq_true] at hEA hEB hMA hMB
  obtain ⟨hty, hrA0, haA0, hrB0, haB0, hmA0, hmaA0, hmhA0, hmB0, hmaB0, hmhB0, hbody⟩ := hd
  refine ⟨hty,
    hrA0.trans (Dy.le_sound hEA.1.1.1.2), haA0.trans (Dy.le_sound hEA.1.1.2),
    hrB0.trans (Dy.le_sound hEB.1.1.1.2), haB0.trans (Dy.le_sound hEB.1.1.2),
    hmA0.trans (Dy.le_sound hMA.1.1.2), hmaA0.trans (Dy.le_sound hMA.1.2), hmhA0.trans (Dy.le_sound hMA.2),
    hmB0.trans (Dy.le_sound hMB.1.1.2), hmaB0.trans (Dy.le_sound hMB.1.2), hmhB0.trans (Dy.le_sound hMB.2),
    fun vD hvD => ?_⟩
  obtain ⟨psEx, psHw, ms, hEx, hHw, hMs, hProds, hofD, hItem⟩ := hbody vD hvD
  refine ⟨psEx, psHw, ms, hEx, hHw, hMs, hProds, hofD, fun j hj => ?_⟩
  obtain ⟨haLo, haHi, haErr, hma1, hma2, hmaErr, hbLo, hbHi, hbErr, hmb1, hmb2, hmbErr⟩ := hItem j hj
  have hM1nn : (0 : 𝕜) ≤ (ms[j]'(by omega)).1 := le_trans (abs_nonneg _) hma1
  have hM2nn : (0 : 𝕜) ≤ (ms[j]'(by omega)).2 := le_trans (abs_nonneg _) hmb1
  refine ⟨(Dy.le_sound hEA.1.2).trans haLo, haHi.trans (Dy.le_sound hEA.2),
    haErr.trans (add_le_add (mul_le_mul_of_nonneg_right (Dy.le_sound hEA.1.1.1.2) (abs_nonneg _)) (Dy.le_sound hEA.1.1.2)),
    hma1, hma2.trans (Dy.le_sound hMA.2),
    hmaErr.trans (add_le_add (mul_le_mul_of_nonneg_right (Dy.le_sound hMA.1.1.2) hM1nn) (Dy.le_sound hMA.1.2)),
    (Dy.le_sound hEB.1.2).trans hbLo, hbHi.trans (Dy.le_sound hEB.2),
    hbErr.trans (add_le_add (mul_le_mul_of_nonneg_right (Dy.le_sound hEB.1.1.1.2) (abs_nonneg _)) (Dy.le_sound hEB.1.1.2)),
    hmb1, hmb2.trans (Dy.le_sound hMB.2),
    hmbErr.trans (add_le_add (mul_le_mul_of_nonneg_right (Dy.le_sound hMB.1.1.2) hM2nn) (Dy.le_sound hMB.1.2))⟩

private theorem shiftVal_dotTree_eval_dyMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} (hsh : EnvShiftAgree envS envHw)
    {eA eB : DyEst} {mA mB : MagDyEst} :
    ∀ {body : SymTerm} {ty : FTy} {ps : List (SymTerm × SymTerm)},
      checkDotTree body = true →
      dotPairs body = some (ty, ps) →
      (∀ p ∈ ps,
        (ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 p.1 ∧
         ShiftMagHolds sites mA unspecified envS envHw M0 .fp32 p.1) ∧
        (ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 p.2 ∧
         ShiftMagHolds sites mB unspecified envS envHw M0 .fp32 p.2)) →
      ∀ vD : Val 𝕜, shiftVal sites unspecified envS envHw M0 body = some vD →
        ∃ (psEx psHw ms : List (𝕜 × 𝕜))
          (hEx : psEx.length = ps.length) (hHw : psHw.length = ps.length) (hMs : ms.length = ps.length),
          FP.ofVal .fp32 vD = some (((psEx.map fun p => p.1 * p.2).sum : 𝕜) : ExtReal 𝕜) ∧
          ∀ j (hj : j < ps.length),
            (∃ vHa, (ps[j]'hj).1.hwVal unspecified envHw M0 = some vHa ∧
              FP.ofVal .fp32 vHa = some ((psHw[j]'(by omega)).1 : ExtReal 𝕜)) ∧
            (∃ vHb, (ps[j]'hj).2.hwVal unspecified envHw M0 = some vHb ∧
              FP.ofVal .fp32 vHb = some ((psHw[j]'(by omega)).2 : ExtReal 𝕜)) ∧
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
              mB.mag.toField * (ms[j]'(by omega)).2 + mB.abs.toField := by
  intro body
  induction body with
  | app2 f a b iha ihb =>
    intro ty ps hchk hdp hps vD hvD
    cases f with
    | mmaSum =>
      simp only [checkDotTree, Bool.and_eq_true] at hchk
      simp only [dotPairs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hdp
      obtain ⟨⟨ty1, l⟩, hdpA, ⟨ty2, r⟩, hdpB, hif⟩ := hdp
      split_ifs at hif with htyEq; subst htyEq
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hif
      obtain ⟨rfl, rfl⟩ := hif
      obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some rfl hvD
      have hpsL := fun p hp => hps p (List.mem_append_left r hp)
      have hpsR := fun p hp => hps p (List.mem_append_right l hp)
      obtain ⟨exL, hwL, msL, hLenExL, hLenHwL, hLenMsL, hofL, hItemL⟩ := iha hchk.1 hdpA hpsL va hva
      obtain ⟨exR, hwR, msR, hLenExR, hLenHwR, hLenMsR, hofR, hItemR⟩ := ihb hchk.2 hdpB hpsR vb hvb
      rw [evalVal_mmaSum_eq_fadd, evalVal_fbin_exact envS M0 .add {} rfl .f32 va vb,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofL, elem_of_ofVal (ty := .f32) rfl hofR,
        Option.bind_some, Option.bind_some] at hf
      simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
      refine ⟨exL ++ exR, hwL ++ hwR, msL ++ msR,
        by simp [hLenExL, hLenExR], by simp [hLenHwL, hLenHwR], by simp [hLenMsL, hLenMsR], ?_, ?_⟩
      · simp [FTy.fmt, FP.ofVal, List.map_append, List.sum_append]
      · intro j hj
        simp only [List.length_append] at hj
        by_cases hjl : j < l.length
        · have hjEx : j < exL.length := by omega
          have hjHw : j < hwL.length := by omega
          have hjMs : j < msL.length := by omega
          simpa [List.getElem_append_left hjl, List.getElem_append_left hjEx,
            List.getElem_append_left hjHw, List.getElem_append_left hjMs] using hItemL j hjl
        · have hjr : j - l.length < r.length := by omega
          have hjEx : ¬(j < exL.length) := by omega
          have hjHw : ¬(j < hwL.length) := by omega
          have hjMs : ¬(j < msL.length) := by omega
          have hSubEx : j - exL.length = j - l.length := by omega
          have hSubHw : j - hwL.length = j - l.length := by omega
          have hSubMs : j - msL.length = j - l.length := by omega
          simpa [List.getElem_append_right (Nat.le_of_not_lt hjl),
            List.getElem_append_right (Nat.le_of_not_lt hjEx),
            List.getElem_append_right (Nat.le_of_not_lt hjHw),
            List.getElem_append_right (Nat.le_of_not_lt hjMs), hSubEx, hSubHw, hSubMs] using hItemR (j - l.length) hjr
    | fbin op m fty =>
      cases op with
      | mul =>
        cases fty with
        | f32 =>
          simp only [checkDotTree, Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨⟨⟨rfl, _⟩, _⟩, hnm⟩ := hchk
          simp only [dotPairs, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure] at hdp
          obtain ⟨_, _, w, hwa, _, hguard, heq⟩ := hdp
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some hnm hvD
          have hpair := hps (a, b) (List.mem_cons_self ..)
          obtain ⟨xa, xaHw, vaHw, haHw, hxaE, hxaH, hxaLo, hxaHi, hxaErr⟩ := hpair.1.1.2.2 va hva
          obtain ⟨xa', xaHw', Ma, vaHw', haHw', hxaE', hxaH', hMa1, hMa2, hMaErr⟩ := hpair.1.2.2.2.2 va hva
          have hxaEq : xa' = xa := by
            have h2 := congrArg (Option.bind · ExtReal.toReal?) (hxaE'.symm.trans hxaE)
            simp only [Option.bind_some, ExtReal.toReal?_coe, Option.some.injEq] at h2; exact h2
          have hxaHwEq : xaHw' = xaHw := by
            rw [haHw] at haHw'; injection haHw' with hvv; subst hvv
            have h2 := congrArg (Option.bind · ExtReal.toReal?) (hxaH'.symm.trans hxaH)
            simp only [Option.bind_some, ExtReal.toReal?_coe, Option.some.injEq] at h2; exact h2
          subst hxaEq; subst hxaHwEq
          obtain ⟨xb, xbHw, vbHw, hbHw, hxbE, hxbH, hxbLo, hxbHi, hxbErr⟩ := hpair.2.1.2.2 vb hvb
          obtain ⟨xb', xbHw', Mb, vbHw', hbHw', hxbE', hxbH', hMb1, hMb2, hMbErr⟩ := hpair.2.2.2.2.2 vb hvb
          have hxbEq : xb' = xb := by
            have h2 := congrArg (Option.bind · ExtReal.toReal?) (hxbE'.symm.trans hxbE)
            simp only [Option.bind_some, ExtReal.toReal?_coe, Option.some.injEq] at h2; exact h2
          have hxbHwEq : xbHw' = xbHw := by
            rw [hbHw] at hbHw'; injection hbHw' with hvv; subst hvv
            have h2 := congrArg (Option.bind · ExtReal.toReal?) (hxbH'.symm.trans hxbH)
            simp only [Option.bind_some, ExtReal.toReal?_coe, Option.some.injEq] at h2; exact h2
          subst hxbEq; subst hxbHwEq
          rw [evalVal_fbin_exact envS M0 .mul {} rfl .f32 va vb, exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hxaE, elem_of_ofVal (ty := .f32) rfl hxbE, Option.bind_some, Option.bind_some] at hf
          simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
          refine ⟨[(xa', xb')], [(xaHw', xbHw')], [(Ma, Mb)], rfl, rfl, rfl, by simp [FTy.fmt, FP.ofVal], ?_⟩
          intro j hj
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          exact ⟨⟨vaHw, haHw, hxaH⟩, ⟨vbHw, hbHw, hxbH⟩,
            hxaLo, hxaHi, hxaErr, hMa1, hMa2, hMaErr,
            hxbLo, hxbHi, hxbErr, hMb1, hMb2, hMbErr⟩
        | _ => simp [checkDotTree] at hchk
      | _ => simp [checkDotTree] at hchk
    | _ => simp [checkDotTree] at hchk
  | app3 f c a b _ iha ihb =>
    intro ty ps hchk hdp hps vD hvD
    cases f <;> try (simp [checkDotTree] at hchk; done)
    simp only [checkDotTree, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hcNoR, hcNe⟩, hchkA⟩, hchkB⟩ := hchk
    simp only [dotPairs, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure] at hdp
    obtain ⟨⟨ty1, l⟩, hdpA, ⟨ty2, r⟩, hdpB, _, hguard, heq⟩ := hdp
    dsimp only at hguard heq
    split_ifs at hguard with hEqs
    obtain ⟨rfl, hlenEq⟩ := hEqs
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvD
    have hcShift : shiftEvalVal sites unspecified envS envHw M0 c = some cv := by
      have h := hcv
      simp only [shiftVal, readExpShift_eq_self_of_noRounding hcNoR] at h
      exact h
    rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
    have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
    have hLenZip : ((l.zip r).map fun ((x, y), (x', y')) =>
        (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y')).length = l.length := by
      simp [hlenEq]
    split_ifs at hbr with h1
    · have hpsA : ∀ p ∈ l,
          (ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 p.1 ∧
           ShiftMagHolds sites mA unspecified envS envHw M0 .fp32 p.1) ∧
          (ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 p.2 ∧
           ShiftMagHolds sites mB unspecified envS envHw M0 .fp32 p.2) := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjZ : j < ((l.zip r).map fun ((x, y), (x', y')) =>
            (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y')).length := by omega
        have hmemZ := hps _ (List.getElem_mem hjZ)
        have hgetZ : ((l.zip r).map fun ((x, y), (x', y')) =>
            (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y'))[j]'hjZ =
            (.app3 .selp c (l[j]'hj).1 (r[j]'(by omega)).1, .app3 .selp c (l[j]'hj).2 (r[j]'(by omega)).2) := by
          simp
        rw [hgetZ] at hmemZ
        have hUnpackDy : ∀ {e x x'}, ShiftDyHolds sites e unspecified envS envHw M0 .fp32 (.app3 .selp c x x') →
            ShiftDyHolds sites e unspecified envS envHw M0 .fp32 x := fun {e x x'} hSel =>
          ⟨hSel.1, hSel.2.1, fun v hv => by
            have hSv : shiftVal sites unspecified envS envHw M0 (.app3 .selp c x x') = some v := by
              simp only [shiftVal, readExpShift, readExpShift_eq_self_of_noRounding hcNoR,
                shiftEvalVal, Option.bind_eq_bind, hcShift, Option.bind_some, h1, ↓reduceIte]
              exact hv
            obtain ⟨ex, hw, vH, hhw, rest⟩ := hSel.2.2 v hSv
            simp [SymTerm.hwVal, hcvHw, h1] at hhw
            exact ⟨ex, hw, vH, hhw, rest⟩⟩
        have hUnpackMag : ∀ {m x x'}, ShiftMagHolds sites m unspecified envS envHw M0 .fp32 (.app3 .selp c x x') →
            ShiftMagHolds sites m unspecified envS envHw M0 .fp32 x := fun {m x x'} hSel =>
          ⟨hSel.1, hSel.2.1, hSel.2.2.1, fun v hv => by
            have hSv : shiftVal sites unspecified envS envHw M0 (.app3 .selp c x x') = some v := by
              simp only [shiftVal, readExpShift, readExpShift_eq_self_of_noRounding hcNoR,
                shiftEvalVal, Option.bind_eq_bind, hcShift, Option.bind_some, h1, ↓reduceIte]
              exact hv
            obtain ⟨ex, hw, M, vH, hhw, rest⟩ := hSel.2.2.2 v hSv
            simp [SymTerm.hwVal, hcvHw, h1] at hhw
            exact ⟨ex, hw, M, vH, hhw, rest⟩⟩
        exact ⟨⟨hUnpackDy hmemZ.1.1, hUnpackMag hmemZ.1.2⟩, ⟨hUnpackDy hmemZ.2.1, hUnpackMag hmemZ.2.2⟩⟩
      obtain ⟨psEx, psHw, ms, hEx, hHw, hMs, hofD, hItem⟩ := iha hchkA hdpA hpsA vD hbr
      refine ⟨psEx, psHw, ms, by rw [hLenZip]; exact hEx, by rw [hLenZip]; exact hHw, by rw [hLenZip]; exact hMs, hofD, fun j hj => ?_⟩
      have hjl : j < l.length := by rw [← hLenZip]; exact hj
      obtain ⟨⟨vHa, hHa, hofHa⟩, ⟨vHb, hHb, hofHb⟩, rest⟩ := hItem j hjl
      have hgetZ : ((l.zip r).map fun ((x, y), (x', y')) =>
          (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y'))[j]'hj =
          (.app3 .selp c (l[j]'hjl).1 (r[j]'(by omega)).1, .app3 .selp c (l[j]'hjl).2 (r[j]'(by omega)).2) := by
        simp
      rw [hgetZ]
      refine ⟨⟨vHa, by simp [SymTerm.hwVal, hcvHw, h1, hHa], hofHa⟩,
              ⟨vHb, by simp [SymTerm.hwVal, hcvHw, h1, hHb], hofHb⟩, rest⟩
    · have hpsB : ∀ p ∈ r,
          (ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 p.1 ∧
           ShiftMagHolds sites mA unspecified envS envHw M0 .fp32 p.1) ∧
          (ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 p.2 ∧
           ShiftMagHolds sites mB unspecified envS envHw M0 .fp32 p.2) := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjZ : j < ((l.zip r).map fun ((x, y), (x', y')) =>
            (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y')).length := by omega
        have hmemZ := hps _ (List.getElem_mem hjZ)
        have hgetZ : ((l.zip r).map fun ((x, y), (x', y')) =>
            (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y'))[j]'hjZ =
            (.app3 .selp c (l[j]'(by omega)).1 (r[j]'hj).1, .app3 .selp c (l[j]'(by omega)).2 (r[j]'hj).2) := by
          simp
        rw [hgetZ] at hmemZ
        have hUnpackDy : ∀ {e x x'}, ShiftDyHolds sites e unspecified envS envHw M0 .fp32 (.app3 .selp c x x') →
            ShiftDyHolds sites e unspecified envS envHw M0 .fp32 x' := fun {e x x'} hSel =>
          ⟨hSel.1, hSel.2.1, fun v hv => by
            have hSv : shiftVal sites unspecified envS envHw M0 (.app3 .selp c x x') = some v := by
              simp only [shiftVal, readExpShift, readExpShift_eq_self_of_noRounding hcNoR,
                shiftEvalVal, Option.bind_eq_bind, hcShift, Option.bind_some, h1, ↓reduceIte]
              exact hv
            obtain ⟨ex, hw, vH, hhw, rest⟩ := hSel.2.2 v hSv
            simp [SymTerm.hwVal, hcvHw, h1] at hhw
            exact ⟨ex, hw, vH, hhw, rest⟩⟩
        have hUnpackMag : ∀ {m x x'}, ShiftMagHolds sites m unspecified envS envHw M0 .fp32 (.app3 .selp c x x') →
            ShiftMagHolds sites m unspecified envS envHw M0 .fp32 x' := fun {m x x'} hSel =>
          ⟨hSel.1, hSel.2.1, hSel.2.2.1, fun v hv => by
            have hSv : shiftVal sites unspecified envS envHw M0 (.app3 .selp c x x') = some v := by
              simp only [shiftVal, readExpShift, readExpShift_eq_self_of_noRounding hcNoR,
                shiftEvalVal, Option.bind_eq_bind, hcShift, Option.bind_some, h1, ↓reduceIte]
              exact hv
            obtain ⟨ex, hw, M, vH, hhw, rest⟩ := hSel.2.2.2 v hSv
            simp [SymTerm.hwVal, hcvHw, h1] at hhw
            exact ⟨ex, hw, M, vH, hhw, rest⟩⟩
        exact ⟨⟨hUnpackDy hmemZ.1.1, hUnpackMag hmemZ.1.2⟩, ⟨hUnpackDy hmemZ.2.1, hUnpackMag hmemZ.2.2⟩⟩
      obtain ⟨psEx, psHw, ms, hEx, hHw, hMs, hofD, hItem⟩ := ihb hchkB hdpB hpsB vD hbr
      refine ⟨psEx, psHw, ms, by rw [hLenZip, hlenEq]; exact hEx, by rw [hLenZip, hlenEq]; exact hHw, by rw [hLenZip, hlenEq]; exact hMs, hofD, fun j hj => ?_⟩
      have hjr : j < r.length := by rw [← hlenEq, ← hLenZip]; exact hj
      obtain ⟨⟨vHa, hHa, hofHa⟩, ⟨vHb, hHb, hofHb⟩, rest⟩ := hItem j hjr
      have hgetZ : ((l.zip r).map fun ((x, y), (x', y')) =>
          (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y'))[j]'hj =
          (.app3 .selp c (l[j]'(by omega)).1 (r[j]'hjr).1, .app3 .selp c (l[j]'(by omega)).2 (r[j]'hjr).2) := by
        simp
      rw [hgetZ]
      refine ⟨⟨vHa, by simp [SymTerm.hwVal, hcvHw, h1, hHa], hofHa⟩,
              ⟨vHb, by simp [SymTerm.hwVal, hcvHw, h1, hHb], hofHb⟩, rest⟩
  | _ => intro _ _ hchk; simp [checkDotTree] at hchk

/-- Rule: calling a `checkDotTree` (`mmaSum`/`selp`/`mul`) `familyDef` yields `UniformDotDyMagHolds`. -/
theorem rule_shift_familyDot_dotTree_dyMag {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {ty : FTy} {ps : List (SymTerm × SymTerm)}
    (hty : ty = .bf16 ∨ ty = .f16)
    (hchk : checkDotTree d.body = true)
    (hdp : dotPairs d.body = some (ty, ps))
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {P : ℤ → Prop} (_hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    {eA eB : DyEst} {mA mB : MagDyEst}
    (hA0 : (eA.rel.nonneg && eA.abs.nonneg) = true)
    (hB0 : (eB.rel.nonneg && eB.abs.nonneg) = true)
    (hmA0 : mA.valid = true)
    (hmB0 : mB.valid = true)
    (hpairs : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length →
      ∀ p ∈ ps,
        (ShiftDyHolds S.shiftSites eA unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 .fp32 p.1 ∧
         ShiftMagHolds S.shiftSites mA unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 .fp32 p.1) ∧
        (ShiftDyHolds S.shiftSites eB unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 .fp32 p.2 ∧
         ShiftMagHolds S.shiftSites mB unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 .fp32 p.2)) :
    UniformDotDyMagHolds S.shiftSites ty ps.length eA eB mA mB unspecified envS envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  simp only [MagDyEst.valid, Bool.and_eq_true] at hA0 hB0 hmA0 hmB0
  refine ⟨hty, Dy.nonneg_sound hA0.1, Dy.nonneg_sound hA0.2,
    Dy.nonneg_sound hB0.1, Dy.nonneg_sound hB0.2,
    Dy.nonneg_sound hmA0.1.1, Dy.nonneg_sound hmA0.1.2, Dy.nonneg_sound hmA0.2,
    Dy.nonneg_sound hmB0.1.1, Dy.nonneg_sound hmB0.1.2, Dy.nonneg_sound hmB0.2, fun vD hvD => ?_⟩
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
        have htvP := htIn tv htE
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
            hshRuns.2.1 d hd tv kv isv hlen] at hvD
        obtain ⟨psEx, psHw, ms, hLE, hLH, hLM, hofD, hItem⟩ :=
          shiftVal_dotTree_eval_dyMag (hsh0.envAtIndices d.depth tv kv d.indices isv) hchk hdp
            (hpairs tv kv htvP isv hlen) vD hvD
        obtain ⟨⟨code, hcode, htyAt⟩, hlenAt, hfacAt⟩ := (hruns.2.2.2.2.2.2.1 d hd).1 ty ps hdp
        have hHwProds : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwProducts
            unspecified envHw M0 = some (ty, psHw) := by
          have hMapM : ∀ {α : Type} (f : ℕ → Option α) (l : List α),
              (∀ j (hj : j < l.length), f j = some (l[j]'hj)) → (List.range l.length).mapM f = some l := by
            intro α f l
            induction l using List.reverseRecOn generalizing f with
            | nil => intro _; rfl
            | append_singleton l a ih =>
              intro h
              rw [List.length_append, List.length_singleton, List.range_succ, List.mapM_append,
                List.mapM_cons, List.mapM_nil]
              have ih' := ih f (fun j hj => by
                have h1 := h j (by simp; omega)
                rwa [List.getElem_append_left hj] at h1)
              have hLast := h l.length (by simp)
              simp only [List.getElem_append_right (Nat.le_refl l.length), Nat.sub_self,
                List.getElem_cons_zero] at hLast
              simp [ih', hLast]
          have hToNat : Int.toNat (ps.length : ℤ) = ps.length := rfl
          rcases hty with rfl | rfl <;> simp [dotTyCode] at hcode <;> subst hcode <;>
            (simp only [SymTerm.hwProducts, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
              hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH,
              hagH (.familyDotTyAt d.group d.site d.part) rfl, htyAt,
              hagH (.familyDotLenAt d.group d.site d.part) rfl, hlenAt,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def, hToNat,
              ↓reduceIte, show (1 : ℤ) ≠ 0 by omega];
             rw [show (List.range ps.length).mapM _ = some psHw from by
               rw [← hLH]
               apply hMapM
               intro j hj
               have hjp : j < ps.length := by omega
               obtain ⟨⟨vHa, hHa, hofHa⟩, ⟨vHb, hHb, hofHb⟩, _⟩ := hItem j hjp
               have hf := hfacAt tv kv isv hlen j hjp
               rw [hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) rfl, hf.1, hHa,
                   hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) rfl, hf.2, hHb]
               simp [hofHa, hofHb]]; rfl)
        exact ⟨psEx, psHw, ms, hLE, hLH, hLM, hHwProds, hofD, fun j hj => (hItem j hj).2.2⟩

/-- Rule: paired `(ShiftLaneHolds, ShiftMagLaneHolds)` for packed 2-lane `familyReadOf` (`d ∈ S.familyDefs`). -/
theorem rule_shift_lane_familyCall_tid {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {ty : FTy} {el eh : DyEst} {ml mh : MagDyEst}
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hbody : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftLaneHolds S.shiftSites (el, eh) unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 ty d.body ∧
      ShiftMagLaneHolds S.shiftSites ml mh unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 ty d.body) :
    ShiftLaneHolds S.shiftSites (el, eh) unspecified envS envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) ∧
    ShiftMagLaneHolds S.shiftSites ml mh unspecified envS envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have h0 := hbody 0 0 hP0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0 (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) = some vE →
      ∃ tv kv : ℤ, P tv ∧ ∃ isv : List ℤ, isv.length = d.indices.length ∧
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hvE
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
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          rename_i tv kv
          have htvB := htIn tv htE
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, htvB, isv, hlen, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  constructor
  · refine ⟨h0.1.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hhw, rest⟩ := (hbody tv kv htvP isv hlen).1.2 vE hvB
    exact ⟨vH, hHwEq.trans hhw, rest⟩
  · refine ⟨h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, htvP, isv, hlen, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hhw, rest⟩ := (hbody tv kv htvP isv hlen).2.2.2.2.2.2.2 vE hvB
    exact ⟨vH, hHwEq.trans hhw, rest⟩

/-- Rule: paired `(ShiftLaneHolds, ShiftMagLaneHolds)` for `pack .b32 lo hi` of two scalar halves. -/
theorem rule_shift_lane_pack32_dyMag {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2)
    {el eh : DyEst} {ml mh : MagDyEst} {lo hi : SymTerm}
    (hlo : ShiftDyHolds sites el unspecified envS envHw M0 ty.fmt lo ∧
           ShiftMagHolds sites ml unspecified envS envHw M0 ty.fmt lo)
    (hhi : ShiftDyHolds sites eh unspecified envS envHw M0 ty.fmt hi ∧
           ShiftMagHolds sites mh unspecified envS envHw M0 ty.fmt hi) :
    ShiftLaneHolds sites (el, eh) unspecified envS envHw M0 ty (.app2 (.pack .b32) lo hi) ∧
    ShiftMagLaneHolds sites ml mh unspecified envS envHw M0 ty (.app2 (.pack .b32) lo hi) := by
  refine ⟨rule_shift_lane_pack32 hty hlo.1 hhi.1,
    hlo.2.1, hlo.2.2.1, hlo.2.2.2.1, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1, fun vE hvE => ?_⟩
  obtain ⟨vLo, vHi, hLo, hHi, hpackE⟩ := shiftVal_app2_some rfl hvE
  obtain ⟨exL, hwL, ML, vLoH, hLoH, hofLE, hofLH, hML1, hML2, hMLErr⟩ := hlo.2.2.2.2 vLo hLo
  obtain ⟨exH, hwH, MH, vHiH, hHiH, hofHE, hofHH, hMH1, hMH2, hMHErr⟩ := hhi.2.2.2.2 vHi hHi
  obtain ⟨wE, hwE, hElemE⟩ := evalVal_pack_elem envS M0 ty hty vLo vHi
  rw [hwE, Option.some.injEq] at hpackE; subst hpackE
  obtain ⟨wH, hPackEvH, hElemH⟩ := evalVal_pack_elem envHw M0 ty hty vLoH vHiH
  have hPackHw : (SymTerm.app2 (.pack .b32) lo hi).hwVal unspecified envHw M0 = some wH := by
    simp only [SymTerm.hwVal, hLoH, hHiH, Option.bind_eq_bind, Option.bind_some]
    rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b32) rfl, hPackEvH]
  refine ⟨wH, hPackHw, fun hi' => ?_⟩
  cases hi' with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨exL, hwL, ML, (hElemE false).trans hofLE, (hElemH false).trans hofLH, hML1, hML2, hMLErr⟩
  | true =>
    simp only [↓reduceIte]
    exact ⟨exH, hwH, MH, (hElemE true).trans hofHE, (hElemH true).trans hofHH, hMH1, hMH2, hMHErr⟩

/-- Rule: paired `(ShiftLaneHolds, ShiftMagLaneHolds)` for packed `.bf16x2` constant `0`. -/
theorem rule_shift_lane_constZero_dyMag {sites : List Nat} {unspecified : Unspecified ℝ}
    {envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ} :
    ShiftLaneHolds sites (⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩)
      unspecified envS envHw M0 .bf16x2 (.const 0) ∧
    ShiftMagLaneHolds sites ⟨Dy.zero, Dy.zero, Dy.zero⟩ ⟨Dy.zero, Dy.zero, Dy.zero⟩
      unspecified envS envHw M0 .bf16x2 (.const 0) := by
  refine ⟨rule_shift_lane_constZero (Or.inr rfl) (by decide),
    by simp, by simp, by simp, by simp, by simp, by simp, fun vE hvE => ?_⟩
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvE; subst hvE
  have hdec0 : FP.ofVal (𝕜 := ℝ) .bf16 (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
    have h := decodeDy_sound (𝕜 := ℝ) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
    simpa [Dy.toField] using h
  refine ⟨.int 0, rfl, fun hi' => ?_⟩
  have hElem : FP.elem .bf16x2 hi' (.int 0) = some ((0 : ℝ) : ExtReal ℝ) := by
    cases hi' <;> simpa [FP.elem, Val.half, Width.bits, FTy.fmt] using hdec0
  cases hi' <;> exact ⟨0, 0, 0, hElem, hElem, by simp, by simp, by simp⟩

/-- Rule: paired `(ShiftLaneHolds, ShiftMagLaneHolds)` for a 4-byte `bf16x2` global read word. -/
theorem rule_shift_lane_readWord_dyMag {S : KernelNumericsSummary} {reads : List ReadSummary}
    {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {r : ReadSummary} (hr : r ∈ reads) {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hfin : ρ.negInf = false) (hnoR : x.noRounding = true) (hne : noExactCallVars x = true)
    {dLo dHi dMagHi : Dy}
    (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true)
    (hmag : (dLo.abs.max dHi.abs).le dMagHi = true) :
    ShiftLaneHolds sites (⟨Dy.zero, Dy.zero, dLo, dHi⟩, ⟨Dy.zero, Dy.zero, dLo, dHi⟩)
      unspecified envS envHw M0 .bf16x2 x ∧
    ShiftMagLaneHolds sites ⟨Dy.zero, Dy.zero, dMagHi⟩ ⟨Dy.zero, Dy.zero, dMagHi⟩
      unspecified envS envHw M0 .bf16x2 x := by
  have h := rule_shift_writePair_readWord (sites := sites) (unspecified := unspecified) hreads hsh hr hx hρ hfin hnoR hne hchk hmag
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, fun vE hv => ?_⟩
  obtain ⟨vH, hhw, hL, hH⟩ := h.2.2.2.2.2.2.2 vE hv
  refine ⟨vH, hhw, fun hi' => ?_⟩
  cases hi'
  · simpa using hL
  · simpa using hH

/-- Rule: calling a write-level `familyDef` (`ShiftWriteHolds`) with arbitrary thread predicate `P`. -/
theorem rule_shift_writeFamilyCall_P {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {P : ℤ → Prop} (hP0 : P 0)
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    {est : WriteDyEst}
    (hbody : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftWriteHolds S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 est d.body) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  set call := SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg
  have hCallBridge : ∀ vE : Val 𝕜, shiftVal S.shiftSites unspecified envS envHw M0 call = some vE →
      ∃ tv kv : ℤ, ∃ isv : List ℤ, P tv ∧ isv.length = d.indices.length ∧
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        call.hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hvE
    simp only [call, shiftVal, readExpShift_of_readsMath_false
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
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          rename_i tv kv
          have htvB := htIn tv htE
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, isv, htvB, hlen, hvE, ?_⟩
          simp only [call, SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  have hGen : ∀ (e : WriteDyEst) (u : SymTerm) (b : SymTerm),
      (∀ vE, shiftVal S.shiftSites unspecified envS envHw M0 u = some vE →
        ∃ tv kv isv, P tv ∧ isv.length = d.indices.length ∧
          shiftVal S.shiftSites unspecified
            (envAtIndices envS0 d.depth tv kv d.indices isv)
            (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 b = some vE ∧
          u.hwVal unspecified envHw M0 =
            b.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0) →
      (∀ tv kv, P tv → ∀ isv, isv.length = d.indices.length →
        ShiftWriteHolds S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 e b) →
      ShiftWriteHolds S.shiftSites unspecified envS envHw M0 e u := by
    intro e
    induction e with
    | exact =>
      intro u b hBr hB vE hv
      obtain ⟨tv, kv, isv, hP, hlen, hbE, hHwEq⟩ := hBr vE hv
      rw [hHwEq]; exact hB tv kv hP isv hlen vE hbE
    | one F e m? =>
      intro u b hBr hB
      have hW0 := hB 0 0 hP0 (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨⟨hW0.1.1, hW0.1.2.1, fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨tv, kv, isv, hP, hlen, hbE, hHwEq⟩ := hBr vE hv
        obtain ⟨ex, hw, vH, hhw, rest⟩ := (hB tv kv hP isv hlen).1.2.2 vE hbE
        exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
      · cases m? with
        | none => trivial
        | some m =>
          refine ⟨hW0.2.1, hW0.2.2.1, hW0.2.2.2.1, fun vE hv => ?_⟩
          obtain ⟨tv, kv, isv, hP, hlen, hbE, hHwEq⟩ := hBr vE hv
          obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hB tv kv hP isv hlen).2.2.2.2 vE hbE
          exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩
    | pair ty lanes m? =>
      intro u b hBr hB
      have hW0 := hB 0 0 hP0 (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨⟨hW0.1.1, fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨tv, kv, isv, hP, hlen, hbE, hHwEq⟩ := hBr vE hv
        obtain ⟨vH, hhw, rest⟩ := (hB tv kv hP isv hlen).1.2 vE hbE
        exact ⟨vH, hHwEq.trans hhw, rest⟩
      · cases m? with
        | none => trivial
        | some pq =>
          obtain ⟨ml, mh⟩ := pq
          refine ⟨hW0.2.1, hW0.2.2.1, hW0.2.2.2.1, hW0.2.2.2.2.1, hW0.2.2.2.2.2.1, hW0.2.2.2.2.2.2.1,
            fun vE hv => ?_⟩
          obtain ⟨tv, kv, isv, hP, hlen, hbE, hHwEq⟩ := hBr vE hv
          obtain ⟨vH, hhw, rest⟩ := (hB tv kv hP isv hlen).2.2.2.2.2.2.2 vE hbE
          exact ⟨vH, hHwEq.trans hhw, rest⟩
    | halves p lo hi ihLo ihHi =>
      intro u b hBr hB
      have hSub (isHi : Bool) : ∀ vE,
          shiftVal S.shiftSites unspecified envS envHw M0 (.app1 (if isHi then .hi p else .lo p) u) = some vE →
          ∃ tv kv isv, P tv ∧ isv.length = d.indices.length ∧
            shiftVal S.shiftSites unspecified
              (envAtIndices envS0 d.depth tv kv d.indices isv)
              (envAtIndices envHw0 d.depth tv kv d.indices isv) M0
              (.app1 (if isHi then .hi p else .lo p) b) = some vE ∧
            (SymTerm.app1 (if isHi then .hi p else .lo p) u).hwVal unspecified envHw M0 =
              (SymTerm.app1 (if isHi then .hi p else .lo p) b).hwVal unspecified
                (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
        intro vE hv
        have hnm : readsMath (.app1 (if isHi then .hi p else .lo p) u) = false := by cases isHi <;> rfl
        have hns : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi p else .lo p) u) = false := by cases isHi <;> rfl
        obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
        obtain ⟨tv, kv, isv, hP, hlen, hbE, hHwEq⟩ := hBr vp hvp
        refine ⟨tv, kv, isv, hP, hlen, ?_, by (conv_lhs => unfold SymTerm.hwVal); (conv_rhs => unfold SymTerm.hwVal); rw [hHwEq]⟩
        have hnmB : readsMath (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
        have hnsB : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
        simp only [shiftVal, readExpShift_of_readsMath_false hnmB hnsB, readExpShiftChildren]
        cases isHi <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
           change (shiftVal S.shiftSites unspecified _ _ M0 b).bind _ = some vE; simp [hbE, hfe])
      exact ⟨ihLo _ _ (hSub false) (fun tv kv hP isv hl => (hB tv kv hP isv hl).1),
             ihHi _ _ (hSub true) (fun tv kv hP isv hl => (hB tv kv hP isv hl).2)⟩
    | inf F ie =>
      intro u b hBr hB
      have hW0 := hB 0 0 hP0 (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨hW0.1, fun vE hv => ?_⟩
      obtain ⟨tv, kv, isv, hP, hlen, hbE, hHwEq⟩ := hBr vE hv
      obtain ⟨vH, hhw, rest⟩ := (hB tv kv hP isv hlen).2 vE hbE
      exact ⟨vH, hHwEq.trans hhw, rest⟩
    | orExactFp F w _ =>
      intro u b hBr hB
      cases hu : shiftVal S.shiftSites unspecified envS envHw M0 u with
      | none => exact Or.inl fun v hv => by rw [hu] at hv; cases hv
      | some v0 =>
        obtain ⟨tv, kv, isv, hP, hlen, hbE, hHwEq⟩ := hBr v0 hu
        rcases hB tv kv hP isv hlen with hEx | hW
        · exact Or.inl fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv
            rw [hHwEq]; exact hEx v0 hbE
        · exact Or.inr (shiftWrite_lift_pointwise (fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv; exact ⟨hbE, hHwEq⟩) hW)
  exact hGen est call d.body hCallBridge hbody

/-! ### Nested-Loop (`depth > 0`) `iterPack` Fold & `sameIter` Family Rules -/

private theorem bwd_iterPack_noExactCallVars {base : SymTerm} {d : ℕ} (h : noExactCallVars base = true) :
    noExactCallVars (iterPack base d) = true := by
  induction d with
  | zero => exact h
  | succ d ih => simp [iterPack, noExactCallVars, isExactCallVar, ih]

private theorem bwd_shiftEvalVal_iterPack_of {sites : List Nat} {unspecified : Unspecified 𝕜}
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

/-- Helper: inside `envAtIndices envHw0 0 tv kv vs isv`, when `envHw0 (.iter 0) = some (.int kv)`
and every `v ∈ vs` is not `.iter 0`, `env (.iter i) = envHw0 (.iter i)` for all `i < 1`. -/
theorem bwd_outerH_of_familyDepth0 {envHw0 : Var → Option (Val 𝕜)} {tv kv : ℤ} {vs : List Var} {isv : List ℤ}
    (hvs : vs.all (fun v => v != .iter 0) = true)
    (hkv0 : envHw0 (.iter 0) = some (.int kv)) :
    ∀ i < 1, envAtIndices envHw0 0 tv kv vs isv (.iter i) = envHw0 (.iter i) := by
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  unfold envAtIndices
  have hlook : (vs.zip isv).lookup (.iter 0) = none := by
    have hgo : ∀ (l : List Var) (r : List ℤ), l.all (fun v => v != .iter 0) = true →
        (l.zip r).lookup (.iter 0) = none := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a as ih =>
        intro r hall
        cases r with
        | nil => rfl
        | cons z zs =>
          simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hall
          simp only [List.zip_cons_cons, List.lookup_cons]
          have hne : (Var.iter 0 == a) = false := by
            cases h : (Var.iter 0 == a) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp h).symm hall.1
          rw [hne]
          exact ih zs hall.2
    exact hgo vs isv hvs
  rw [hlook]
  have hne : Var.iter 0 ≠ .tid := by intro h; cases h
  simp [envAt, hne, hkv0]

/-- Whether `t` mentions no inner-local variables (`tid`, `iter j` for `j ≥ d`, `partIndex`, `boxElem`)
and no `familyReadOf`/`wgElemOf`/`reduce`/`substHoles` calls. Outer `iter i` (`i < d`) are allowed. -/
def bwd_noInnerVars (d : Nat) : SymTerm → Bool
  | .const _ | .unknown => true
  | .var (.iter i) => decide (i < d)
  | .var v => !isLocalVar v
  | .app1 _ a => bwd_noInnerVars d a
  | .app2 _ a b => bwd_noInnerVars d a && bwd_noInnerVars d b
  | .app3 (.familyReadOf ..) _ _ _ | .app3 (.wgElemOf ..) _ _ _
  | .app3 (.reduce ..) _ _ _ | .app3 (.substHoles ..) _ _ _ => false
  | .app3 _ a b c => bwd_noInnerVars d a && bwd_noInnerVars d b && bwd_noInnerVars d c

theorem evalVal_eq_of_bwd_noInnerVars {env0 env : Var → Option (Val 𝕜)} {d : ℕ}
    (hagree : EnvGlobalAgree env0 env)
    (houter : ∀ i < d, env (.iter i) = env0 (.iter i)) :
    ∀ {t : SymTerm} {M0 : Mem 𝕜}, bwd_noInnerVars d t = true → t.evalVal env M0 = t.evalVal env0 M0 := by
  intro t
  induction t with
  | const _ | unknown => intro _ _; rfl
  | var v =>
    intro _ h
    cases v with
    | iter i =>
      simp only [bwd_noInnerVars, decide_eq_true_eq] at h
      exact houter i h
    | _ =>
      simp only [bwd_noInnerVars, Bool.not_eq_true'] at h
      exact hagree _ h
  | app1 f a iha =>
    intro M0 h
    simp only [bwd_noInnerVars] at h
    simp only [SymTerm.evalVal, iha h]
  | app2 f a b iha ihb =>
    intro M0 h
    simp only [bwd_noInnerVars, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal, iha h.1, ihb h.2]
    cases a.evalVal env0 M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
    cases b.evalVal env0 M0 <;> simp only [Option.bind_none, Option.bind_some]
    exact fn2_evalVal_eq_of_agree hagree f _ _
  | app3 f a b c iha ihb ihc =>
    intro M0 h
    cases f with
    | familyReadOf _ _ _ | wgElemOf _ _ _ | reduce _ _ | substHoles _ => simp [bwd_noInnerVars] at h
    | selp | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [bwd_noInnerVars, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]

theorem foldCall_hkLe_of_zTrips_nested {S : KernelNumericsSummary} {N_max : ℕ}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kInner : SymTerm}
    (htrips : f.trips = some kInner)
    (hnoIn : bwd_noInnerVars f.depth kInner = true)
    (hOuterH : ∀ i < f.depth, envHw (.iter i) = envHw0 (.iter i))
    (hchk : checkZIntIvLe S kInner N_max = true) :
    ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n := by
  unfold checkZIntIvLe at hchk
  cases hev : evalZIntIvOrPure S kInner with
  | none => simp [hev] at hchk
  | some r =>
    obtain ⟨lo, hi, sw⟩ := r
    cases sw with
    | true => simp [hev] at hchk
    | false =>
      rw [hev] at hchk
      simp only [decide_eq_true_eq] at hchk
      intro kv hkv
      obtain ⟨z, hzEq, hzn⟩ := evalZIntIvOrPure_sound hparams hint hagH hev hkv
      injection hzEq with hz; subst hz
      simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzn
      refine ⟨hchk.1.trans hzn.1, hzn.2.trans hchk.2, fun tv _ j hj n hn => ?_⟩
      rw [htrips, Option.bind_some] at hn
      have hOuterAt : ∀ i < f.depth, envAt envHw0 f.depth tv j (.iter i) = envHw0 (.iter i) := fun i hi => by
        have h1 : Var.iter i ≠ .tid := by intro h; cases h
        have h2 : Var.iter i ≠ .iter f.depth := by intro h; cases h; omega
        simp [envAt, h1, h2]
      rw [evalVal_eq_of_bwd_noInnerVars ((EnvGlobalAgree.refl envHw0).envAt f.depth tv j) hOuterAt hnoIn] at hn
      rw [evalVal_eq_of_bwd_noInnerVars hagH hOuterH hnoIn] at hkv
      rw [hkv, Option.some.injEq, Val.int.injEq] at hn
      omega

theorem foldCall_hkLe_of_zTrips_nested_equiv {S : KernelNumericsSummary} {N_max : ℕ}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tr tArg kInner : SymTerm}
    (htrips : f.trips = some tr)
    (hnoInTr : bwd_noInnerVars f.depth tr = true)
    (hnoInK : bwd_noInnerVars f.depth kInner = true)
    (heq : pathEquiv 64 [] tr kInner = true)
    (hOuterH : ∀ i < f.depth, envHw (.iter i) = envHw0 (.iter i))
    (hchk : checkZIntIvLe S kInner N_max = true) :
    ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n := by
  unfold checkZIntIvLe at hchk
  cases hev : evalZIntIvOrPure S kInner with
  | none => simp [hev] at hchk
  | some r =>
    obtain ⟨lo, hi, sw⟩ := r
    cases sw with
    | true => simp [hev] at hchk
    | false =>
      rw [hev] at hchk
      simp only [decide_eq_true_eq] at hchk
      intro kv hkv
      obtain ⟨z, hzEq, hzn⟩ := evalZIntIvOrPure_sound hparams hint hagH hev hkv
      injection hzEq with hz; subst hz
      simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzn
      refine ⟨hchk.1.trans hzn.1, hzn.2.trans hchk.2, fun tv _ j hj n hn => ?_⟩
      rw [htrips, Option.bind_some] at hn
      have hOuterAt : ∀ i < f.depth, envAt envHw0 f.depth tv j (.iter i) = envHw0 (.iter i) := fun i hi => by
        have h1 : Var.iter i ≠ .tid := by intro h; cases h
        have h2 : Var.iter i ≠ .iter f.depth := by intro h; cases h; omega
        simp [envAt, h1, h2]
      rw [evalVal_eq_of_bwd_noInnerVars ((EnvGlobalAgree.refl envHw0).envAt f.depth tv j) hOuterAt hnoInTr] at hn
      rw [evalVal_eq_of_pathEquiv hparams hint (EnvGlobalAgree.refl envHw0) 64 [] tr kInner (fun _ h => by cases h) heq] at hn
      rw [← evalVal_eq_of_bwd_noInnerVars hagH hOuterH hnoInK, hkv, Option.some.injEq, Val.int.injEq] at hn
      omega

theorem foldCall_hkLe_of_zTrips_none {S : KernelNumericsSummary} {N_max : ℕ}
    {envHw0 envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : S.ParamsWithin envHw0 M0) (hint : S.AssumedIntRangesHold envHw0 M0)
    (hagH : EnvGlobalAgree envHw0 envHw)
    {f : FoldSummary} {tArg kInner : SymTerm}
    (htrips : f.trips = none)
    (hchk : checkZIntIvLe S kInner N_max = true) :
    ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ j : ℕ, (j : ℤ) < kv →
          ∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv j) M0) = some (.int n) → (j : ℤ) < n := by
  unfold checkZIntIvLe at hchk
  cases hev : evalZIntIvOrPure S kInner with
  | none => simp [hev] at hchk
  | some r =>
    obtain ⟨lo, hi, sw⟩ := r
    cases sw with
    | true => simp [hev] at hchk
    | false =>
      rw [hev] at hchk
      simp only [decide_eq_true_eq] at hchk
      intro kv hkv
      obtain ⟨z, hzEq, hzn⟩ := evalZIntIvOrPure_sound hparams hint hagH hev hkv
      injection hzEq with hz; subst hz
      simp only [ZIntIn, Bool.false_eq_true, ↓reduceIte] at hzn
      refine ⟨hchk.1.trans hzn.1, hzn.2.trans hchk.2, fun _ _ _ _ _ hn => ?_⟩
      simp [htrips] at hn

set_option maxHeartbeats 800000 in
/-- Rule: closed-form TensorCore accumulation fold at arbitrary nesting depth `f.depth`
(`init = 0`, `update = mkMmaAccChain (self at iterPack) ds`, `0 ≤ kv ≤ N_max`). -/
theorem rule_shift_mmaAccFold_dyMag_nested {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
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
    {P : ℤ → Prop}
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (hkLe : ∀ kv : ℤ, kInner.evalVal envHw M0 = some (.int kv) →
      0 ≤ kv ∧ kv ≤ (N_max : ℤ) ∧
      ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) →
        ∀ q : ℕ, (q : ℤ) < kv →
          ∀ m, (f.trips.bind fun c => c.evalVal (envAt envHw0 f.depth tv q) M0) = some (.int m) → (q : ℤ) < m)
    (hchk : checkMmaAccFoldDyMag ty n N_max ds.length eA eB mA mB outMag outDy = true)
    (hds : ∀ tv : ℤ, P tv → ∀ q : ℕ, q < N_max → ∀ d ∈ ds,
      UniformDotDyMagHolds S.shiftSites ty n eA eB mA mB unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 d)
    (hOuterH : ∀ i < f.depth, envHw (.iter i) = envHw0 (.iter i))
    (hOuterS : ∀ i < f.depth, envS0 (.iter i) = envHw0 (.iter i)) :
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
  set mProd : 𝕜 := (mmaProdMagDy mA mB).toField
  set aProd : 𝕜 := (mmaProdAbsDy mA mB).toField
  set Astep : 𝕜 := g * ((n : 𝕜) * aProd) + sAbs
  set stepHi : 𝕜 := (n : 𝕜) * (mA.magHi.toField * mB.magHi.toField)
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
  have hStepMonotone : ∀ (r : ℕ), r + 1 ≤ T →
      (r : 𝕜) * stepHi + stepHi +
      (g * max (g ^ r * (1 + mProd) - 1) mProd + sRel) * ((r : 𝕜) * stepHi + stepHi) +
      (g * ((r : 𝕜) * g ^ r * Astep + (n : 𝕜) * aProd) + sAbs) ≤ FloatFormat.fp32.maxFinite := by
    intro r hr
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
      rw [heq, Nat.cast_add, Nat.cast_one]; nlinarith
    have hrT : ((r + 1 : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hr
    have hgRT : g ^ (r + 1) ≤ g ^ T := pow_le_pow_right₀ hg1 hr
    have hgRFinal : g ^ (r + 1) ≤ (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField := hgRT.trans hgPowLe
    have hMagLe : g ^ (r + 1) * (1 + mProd) - 1 ≤
        (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * (1 + mProd) - 1 := by nlinarith
    have hHiLe : ((r + 1 : ℕ) : 𝕜) * stepHi ≤ (T : 𝕜) * stepHi := mul_le_mul_of_nonneg_right hrT hStepHi0
    have hMag0 : 0 ≤ g ^ (r + 1) * (1 + mProd) - 1 := by have : 1 ≤ g ^ (r + 1) := one_le_pow₀ hg1; nlinarith
    have hProdLe : (g ^ (r + 1) * (1 + mProd) - 1) * (((r + 1 : ℕ) : 𝕜) * stepHi) ≤
        ((dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * (1 + mProd) - 1) * ((T : 𝕜) * stepHi) :=
      mul_le_mul hMagLe hHiLe (mul_nonneg (Nat.cast_nonneg _) hStepHi0) (le_trans hMag0 hMagLe)
    have hAbsLe : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep ≤
        (T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField * Astep := by
      have h1 : ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) ≤ (T : 𝕜) * (dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T).toField :=
        mul_le_mul hrT hgRFinal (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 hAstep0
    have hHiEq : (r : 𝕜) * stepHi + stepHi = ((r + 1 : ℕ) : 𝕜) * stepHi := by push_cast; ring
    rw [hMaxEq, hMagStep, hHiEq]; linarith
  have hChain : ∀ (ls : List SymTerm) (tv : ℤ) (q : ℕ) (initTerm : SymTerm) (r : ℕ),
      r + ls.length ≤ T →
      (∀ d ∈ ls, UniformDotDyMagHolds S.shiftSites ty n eA eB mA mB unspecified
        (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 d) →
      (∀ vc : Val 𝕜, shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 initTerm = some vc →
        ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), initTerm.hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
          FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
          |cEx| ≤ Mc ∧ Mc ≤ (r : 𝕜) * stepHi ∧
          |cHw - cEx| ≤ (g ^ r * (1 + mProd) - 1) * Mc + (r : 𝕜) * g ^ r * Astep) →
      ∀ vE : Val 𝕜, shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0
          (mkMmaAccChain initTerm ls) = some vE →
        ∃ (ex hw M : 𝕜) (vH : Val 𝕜), (mkMmaAccChain initTerm ls).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vH ∧
          FP.ofVal .fp32 vE = some (ex : ExtReal 𝕜) ∧
          FP.ofVal .fp32 vH = some (hw : ExtReal 𝕜) ∧
          |ex| ≤ M ∧ M ≤ ((r + ls.length : ℕ) : 𝕜) * stepHi ∧
          |hw - ex| ≤ (g ^ (r + ls.length) * (1 + mProd) - 1) * M + ((r + ls.length : ℕ) : 𝕜) * g ^ (r + ls.length) * Astep := by
    intro ls
    induction ls with
    | nil => intro tv q initTerm r _ _ hInit vE hvE; simpa [mkMmaAccChain] using hInit vE hvE
    | cons d rest ih =>
      intro tv q initTerm r hLen hDots hInit vE hvE
      have hr1 : r + 1 ≤ T := by simp only [List.length_cons] at hLen; omega
      have hCmag0 : 0 ≤ g ^ r * (1 + mProd) - 1 := by
        have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mProd); linarith
      have hCabs0 : 0 ≤ (r : 𝕜) * g ^ r * Astep :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (by linarith) r)) hAstep0
      have hStep := mmaAcc_mag_step htc (hDots d (List.mem_cons_self ..)) hCmag0 hCabs0 (hStepMonotone r hr1) hInit
      have hNextInit : ∀ vc : Val 𝕜,
          shiftVal S.shiftSites unspecified (envAt envS0 f.depth tv q) (envAt envHw0 f.depth tv q) M0 (.app2 .mmaAcc initTerm d) = some vc →
          ∃ (cEx cHw Mc : 𝕜) (vcHw : Val 𝕜), (SymTerm.app2 .mmaAcc initTerm d).hwVal unspecified (envAt envHw0 f.depth tv q) M0 = some vcHw ∧
            FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
            FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
            |cEx| ≤ Mc ∧ Mc ≤ ((r + 1 : ℕ) : 𝕜) * stepHi ∧
            |cHw - cEx| ≤ (g ^ (r + 1) * (1 + mProd) - 1) * Mc + ((r + 1 : ℕ) : 𝕜) * g ^ (r + 1) * Astep := by
        intro vc hvc
        obtain ⟨ex1, hw1, M1, vH1, hhw1, hofE1, hofH1, hexM1, hMhi1, herr1⟩ := hStep vc hvc
        have hMaxEq : max (g ^ r * (1 + mProd) - 1) mProd = g ^ r * (1 + mProd) - 1 := by
          apply max_eq_left
          have := mul_le_mul_of_nonneg_right (one_le_pow₀ hg1 (n := r)) (by linarith : (0 : 𝕜) ≤ 1 + mProd); linarith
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
        rw [hMaxEq, hMagEq] at herr1; linarith
      have hRes := ih tv q (.app2 .mmaAcc initTerm d) (r + 1)
        (by simp only [List.length_cons] at hLen; omega)
        (fun d' hd' => hDots d' (List.mem_cons_of_mem _ hd'))
        hNextInit vE hvE
      have hLenEq : r + 1 + rest.length = r + (d :: rest).length := by simp; omega
      rw [mkMmaAccChain, ← hLenEq]; exact hRes
  have hkPackNoR : (iterPack kInner f.depth).noRounding = true := iterPack_noRounding hkNoR
  have hkPackNe : noExactCallVars (iterPack kInner f.depth) = true := bwd_iterPack_noExactCallVars hkNe
  generalize hgpEq : dyPowUpFuel 20 (Dy.one.add (mmaStepRelDy n)) T = gPowDy at hgPowLe hMaxFinal hStepMonotone hWeak
  have hMagOut : ShiftMagHolds S.shiftSites
      ⟨(gPowDy.mul (Dy.one.add (mmaProdMagDy mA mB))).sub Dy.one,
       (((Dy.ofInt T).mul gPowDy).mul
         (((Dy.one.add (mmaStepRelDy n)).mul ((Dy.ofInt n).mul (mmaProdAbsDy mA mB))).add (mmaStepAbsDy ty n eA eB))),
       (Dy.ofInt (T * n)).mul (mA.magHi.mul mB.magHi)⟩
      unspecified envS envHw M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)) := by
    have hgPowGe1 : (1 : 𝕜) ≤ gPowDy.toField := (one_le_pow₀ hg1).trans hgPowLe
    refine ⟨by
              simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
              have := mul_le_mul_of_nonneg_right hgPowGe1 (by linarith only [hmProd0] : (0 : 𝕜) ≤ 1 + mProd)
              linarith only [this, hmProd0],
            by
              simp only [Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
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
                exact bwd_shiftEvalVal_iterPack_of (by simp [shiftEvalVal, envAt, hneIt]) houtAtS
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
            have htvB := htIn tv htE
            obtain ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, hMhi, herr⟩ :=
              hChain ds tv q _ (q * ds.length) hLenR (hds tv htvB q hqLtN) hSelf vq hvq
            have hMulEq : q * ds.length + ds.length = (q + 1) * ds.length := by ring
            rw [hCast, (hstepH (q : ℤ) (Int.natCast_nonneg q) hTripQ).2, hupd]
            exact ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, by rwa [← hMulEq], by rwa [← hMulEq]⟩
        change envS (.carriedAt f.site f.reg.1 f.reg.2 tv kvTot) = some vE at hvE
        rw [hagS (.carriedAt f.site f.reg.1 f.reg.2 tv kvTot) rfl, hkvTot0, ← hkvEq] at hvE
        obtain ⟨ex, hw, M, vH, hH, hofE, hofH, hexM, hMhi, herr⟩ := hInd kv.toNat le_rfl vE hvE
        have hHwCall : (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg (iterPack kInner f.depth)).hwVal unspecified envHw M0 = some vH := by
          have htH := hwVal_eq_evalVal unspecified envHw M0 tArg htNoR
          have hkH := hwVal_eq_evalVal unspecified envHw M0 (iterPack kInner f.depth) hkPackNoR
          rw [SymTerm.hwVal]
          · simp only [htH, htE, hkH, hkPackE, Option.bind_eq_bind, Option.bind_some, Fn2.hwEvalWithInf,
              Fn2.hwBeyond, Fn2.hwEval]
            rw [hagH (.carriedHwAt f.site f.reg.1 f.reg.2 tv kvTot) rfl, hkvTot0, ← hkvEq, hH]
          · intro h; cases h
        have hqLeT : kv.toNat * ds.length ≤ T := Nat.mul_le_mul_right ds.length hkvNat
        have hqCast : ((kv.toNat * ds.length : ℕ) : 𝕜) ≤ (T : 𝕜) := Nat.cast_le.mpr hqLeT
        have hgQLe : g ^ (kv.toNat * ds.length) ≤ gPowDy.toField :=
          (pow_le_pow_right₀ hg1 hqLeT).trans hgPowLe
        have hM0 : (0 : 𝕜) ≤ M := le_trans (abs_nonneg ex) hexM
        refine ⟨ex, hw, M, vH, hHwCall, hofE, hofH, hexM, ?_, ?_⟩
        · have h1 := hMhi.trans (mul_le_mul_of_nonneg_right hqCast hStepHi0)
          simp only [Dy.toField_mul, Dy.toField_ofInt, Int.cast_mul, Int.cast_natCast]
          have heq : (T : 𝕜) * stepHi = ((T : 𝕜) * (n : 𝕜)) * (mA.magHi.toField * mB.magHi.toField) := by simp [stepHi]; ring
          linarith
        · simp only [Dy.toField_sub, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.toField_ofInt, Int.cast_natCast]
          have h1 : g ^ (kv.toNat * ds.length) * (1 + mProd) - 1 ≤ gPowDy.toField * (1 + mProd) - 1 := by
            have := mul_le_mul_of_nonneg_right hgQLe (by linarith only [hmProd0] : (0 : 𝕜) ≤ 1 + mProd)
            linarith
          have h2 : (g ^ (kv.toNat * ds.length) * (1 + mProd) - 1) * M ≤ (gPowDy.toField * (1 + mProd) - 1) * M :=
            mul_le_mul_of_nonneg_right h1 hM0
          have h3 : ((kv.toNat * ds.length : ℕ) : 𝕜) * g ^ (kv.toNat * ds.length) ≤ (T : 𝕜) * gPowDy.toField :=
            mul_le_mul hqCast hgQLe (pow_nonneg (by linarith) _) (Nat.cast_nonneg T)
          have h4 := mul_le_mul_of_nonneg_right h3 hAstep0
          linarith
  have hMagFinal := rule_shift_magWeaken hWeak hMagOut
  exact ⟨rule_shift_dyOfMag hDyChk hMagFinal, hMagFinal⟩

/-- Rule: calling a write-level `familyDef` at `kArg = .var (.iter d.depth)` where
`envHw (.iter d.depth) = envHw0 (.iter d.depth)`, exposing `hkv0 : envHw0 (.iter d.depth) = some (.int kv)`
so nested `depth = d.depth + 1` folds inside `d.body` satisfy `hOuterH`. -/
theorem rule_shift_writeFamilyCall_sameIter {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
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
    {P : ℤ → Prop}
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    {est : WriteDyEst}
    (hnn : checkWriteNonneg est = true)
    (hbody : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length →
      envHw0 (.iter d.depth) = some (.int kv) →
      ShiftWriteHolds S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 est d.body) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est
      (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) := by
  set call := SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg
  have hCallBridge : ∀ vE : Val 𝕜, shiftVal S.shiftSites unspecified envS envHw M0 call = some vE →
      ∃ tv kv : ℤ, ∃ isv : List ℤ, P tv ∧ isv.length = d.indices.length ∧
        envHw0 (.iter d.depth) = some (.int kv) ∧
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        call.hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hvE
    simp only [call, shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvE
    have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
    have hkNoR : (SymTerm.var (.iter d.depth)).noRounding = true := rfl
    have hkNe : noExactCallVars (.var (.iter d.depth)) = true := rfl
    have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvE
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hvE
    | some vt =>
      cases hkE : envHw (.iter d.depth) with
      | none => simp [SymTerm.evalVal, htE, hkE] at hvE
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [SymTerm.evalVal, htE, hkE, hiE] at hvE
        | some isv =>
          simp only [SymTerm.evalVal, htE, hkE, hiE, Option.bind_some] at hvE
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          rename_i tv kv
          have htvB := htIn tv htE
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          have hkv0 : envHw0 (.iter d.depth) = some (.int kv) := hSameIter.symm.trans hkE
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, isv, htvB, hlen, hkv0, hvE, ?_⟩
          simp only [call, SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE, hkE, hiH,
            Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  have hGen : ∀ (e : WriteDyEst) (u : SymTerm) (b : SymTerm),
      checkWriteNonneg e = true →
      (∀ vE, shiftVal S.shiftSites unspecified envS envHw M0 u = some vE →
        ∃ tv kv isv, P tv ∧ isv.length = d.indices.length ∧
          envHw0 (.iter d.depth) = some (.int kv) ∧
          shiftVal S.shiftSites unspecified
            (envAtIndices envS0 d.depth tv kv d.indices isv)
            (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 b = some vE ∧
          u.hwVal unspecified envHw M0 =
            b.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0) →
      (∀ tv kv, P tv → ∀ isv, isv.length = d.indices.length →
        envHw0 (.iter d.depth) = some (.int kv) →
        ShiftWriteHolds S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 e b) →
      ShiftWriteHolds S.shiftSites unspecified envS envHw M0 e u := by
    intro e
    induction e with
    | exact =>
      intro u b _ hBr hB vE hv
      obtain ⟨tv, kv, isv, hP, hlen, hkv0, hbE, hHwEq⟩ := hBr vE hv
      rw [hHwEq]; exact hB tv kv hP isv hlen hkv0 vE hbE
    | one F e m? =>
      intro u b hn hBr hB
      simp only [checkWriteNonneg, Bool.and_eq_true] at hn
      refine ⟨⟨Dy.nonneg_sound hn.1.1, Dy.nonneg_sound hn.1.2, fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨tv, kv, isv, hP, hlen, hkv0, hbE, hHwEq⟩ := hBr vE hv
        obtain ⟨ex, hw, vH, hhw, rest⟩ := (hB tv kv hP isv hlen hkv0).1.2.2 vE hbE
        exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
      · cases m? with
        | none => trivial
        | some m =>
          simp only [Option.all_some, Bool.and_eq_true] at hn
          refine ⟨Dy.nonneg_sound hn.2.1.1, Dy.nonneg_sound hn.2.1.2, Dy.nonneg_sound hn.2.2, fun vE hv => ?_⟩
          obtain ⟨tv, kv, isv, hP, hlen, hkv0, hbE, hHwEq⟩ := hBr vE hv
          obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hB tv kv hP isv hlen hkv0).2.2.2.2 vE hbE
          exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩
    | pair ty lanes m? =>
      intro u b hn hBr hB
      obtain ⟨el, eh⟩ := lanes
      simp only [checkWriteNonneg, Bool.and_eq_true] at hn
      refine ⟨⟨fun hi => by
                  cases hi with
                  | false => exact ⟨Dy.nonneg_sound hn.1.1.1.1, Dy.nonneg_sound hn.1.1.1.2⟩
                  | true => exact ⟨Dy.nonneg_sound hn.1.1.2, Dy.nonneg_sound hn.1.2⟩,
               fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨tv, kv, isv, hP, hlen, hkv0, hbE, hHwEq⟩ := hBr vE hv
        obtain ⟨vH, hhw, rest⟩ := (hB tv kv hP isv hlen hkv0).1.2 vE hbE
        exact ⟨vH, hHwEq.trans hhw, rest⟩
      · cases m? with
        | none => trivial
        | some pq =>
          obtain ⟨ml, mh⟩ := pq
          simp only [Option.all_some, Bool.and_eq_true] at hn
          refine ⟨Dy.nonneg_sound hn.2.1.1.1.1.1, Dy.nonneg_sound hn.2.1.1.1.1.2, Dy.nonneg_sound hn.2.1.1.1.2,
                  Dy.nonneg_sound hn.2.1.1.2, Dy.nonneg_sound hn.2.1.2, Dy.nonneg_sound hn.2.2,
            fun vE hv => ?_⟩
          obtain ⟨tv, kv, isv, hP, hlen, hkv0, hbE, hHwEq⟩ := hBr vE hv
          obtain ⟨vH, hhw, rest⟩ := (hB tv kv hP isv hlen hkv0).2.2.2.2.2.2.2 vE hbE
          exact ⟨vH, hHwEq.trans hhw, rest⟩
    | halves p lo hi ihLo ihHi =>
      intro u b hn hBr hB
      simp only [checkWriteNonneg, Bool.and_eq_true] at hn
      have hSub (isHi : Bool) : ∀ vE,
          shiftVal S.shiftSites unspecified envS envHw M0 (.app1 (if isHi then .hi p else .lo p) u) = some vE →
          ∃ tv kv isv, P tv ∧ isv.length = d.indices.length ∧
            envHw0 (.iter d.depth) = some (.int kv) ∧
            shiftVal S.shiftSites unspecified
              (envAtIndices envS0 d.depth tv kv d.indices isv)
              (envAtIndices envHw0 d.depth tv kv d.indices isv) M0
              (.app1 (if isHi then .hi p else .lo p) b) = some vE ∧
            (SymTerm.app1 (if isHi then .hi p else .lo p) u).hwVal unspecified envHw M0 =
              (SymTerm.app1 (if isHi then .hi p else .lo p) b).hwVal unspecified
                (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
        intro vE hv
        have hnm : readsMath (.app1 (if isHi then .hi p else .lo p) u) = false := by cases isHi <;> rfl
        have hns : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi p else .lo p) u) = false := by cases isHi <;> rfl
        obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
        obtain ⟨tv, kv, isv, hP, hlen, hkv0, hbE, hHwEq⟩ := hBr vp hvp
        refine ⟨tv, kv, isv, hP, hlen, hkv0, ?_, by (conv_lhs => unfold SymTerm.hwVal); (conv_rhs => unfold SymTerm.hwVal); rw [hHwEq]⟩
        have hnmB : readsMath (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
        have hnsB : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
        simp only [shiftVal, readExpShift_of_readsMath_false hnmB hnsB, readExpShiftChildren]
        cases isHi <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
           change (shiftVal S.shiftSites unspecified _ _ M0 b).bind _ = some vE; simp [hbE, hfe])
      exact ⟨ihLo _ _ hn.1 (hSub false) (fun tv kv hP isv hl hkv0 => (hB tv kv hP isv hl hkv0).1),
             ihHi _ _ hn.2 (hSub true) (fun tv kv hP isv hl hkv0 => (hB tv kv hP isv hl hkv0).2)⟩
    | inf F ie =>
      intro u b hn hBr hB
      have hFin : ∀ e, ie.fin = some e → (0 : 𝕜) ≤ e.rel.toField ∧ (0 : 𝕜) ≤ e.abs.toField := by
        intro e he
        simp only [checkWriteNonneg, InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hn
        exact ⟨Dy.nonneg_sound hn.1, Dy.nonneg_sound hn.2⟩
      refine ⟨hFin, fun vE hv => ?_⟩
      obtain ⟨tv, kv, isv, hP, hlen, hkv0, hbE, hHwEq⟩ := hBr vE hv
      obtain ⟨vH, hhw, rest⟩ := (hB tv kv hP isv hlen hkv0).2 vE hbE
      exact ⟨vH, hHwEq.trans hhw, rest⟩
    | orExactFp F w _ =>
      intro u b _ hBr hB
      cases hu : shiftVal S.shiftSites unspecified envS envHw M0 u with
      | none => exact Or.inl fun v hv => by rw [hu] at hv; cases hv
      | some v0 =>
        obtain ⟨tv, kv, isv, hP, hlen, hkv0, hbE, hHwEq⟩ := hBr v0 hu
        rcases hB tv kv hP isv hlen hkv0 with hEx | hW
        · exact Or.inl fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv
            rw [hHwEq]; exact hEx v0 hbE
        · exact Or.inr (shiftWrite_lift_pointwise (fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv; exact ⟨hbE, hHwEq⟩) hW)
  exact hGen est call d.body hnn hCallBridge hbody

/-- Rule: calling a scalar `familyDef` at `kArg = .var (.iter d.depth)` where
`envHw (.iter d.depth) = envHw0 (.iter d.depth)`, exposing `hkv0 : envHw0 (.iter d.depth) = some (.int kv)`. -/
theorem rule_shift_familyCall_sameIter_bwd {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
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
    {P : ℤ → Prop}
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    {F : FloatFormat} {e : DyEst} {m : MagDyEst}
    (heNn : (e.rel.nonneg && e.abs.nonneg) = true)
    (hmVal : m.valid = true)
    (hbody : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length →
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
  simp only [MagDyEst.valid, Bool.and_eq_true] at heNn hmVal
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) = some vE →
      ∃ tv kv : ℤ, P tv ∧ ∃ isv : List ℤ, isv.length = d.indices.length ∧
        envHw0 (.iter d.depth) = some (.int kv) ∧
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg).hwVal unspecified envHw M0 =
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
      | none => simp [SymTerm.evalVal, htE, hkE] at hvE
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [SymTerm.evalVal, htE, hkE, hiE] at hvE
        | some isv =>
          simp only [SymTerm.evalVal, htE, hkE, hiE, Option.bind_some] at hvE
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          rename_i tv kv
          have htvB := htIn tv htE
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          have hkv0 : envHw0 (.iter d.depth) = some (.int kv) := hSameIter.symm.trans hkE
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, htvB, isv, hlen, hkv0, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE, hkE, hiH,
            Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  constructor
  · refine ⟨Dy.nonneg_sound heNn.1, Dy.nonneg_sound heNn.2, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, hP, isv, hlen, hkv0, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, vH, hhw, rest⟩ := (hbody tv kv hP isv hlen hkv0).1.2.2 vE hvB
    exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
  · refine ⟨Dy.nonneg_sound hmVal.1.1, Dy.nonneg_sound hmVal.1.2, Dy.nonneg_sound hmVal.2, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, hP, isv, hlen, hkv0, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hbody tv kv hP isv hlen hkv0).2.2.2.2 vE hvB
    exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩

/-- Rule: calling a packed 2-lane `familyDef` at `kArg = .var (.iter d.depth)` where
`envHw (.iter d.depth) = envHw0 (.iter d.depth)`, exposing `hkv0 : envHw0 (.iter d.depth) = some (.int kv)`. -/
theorem rule_shift_lane_familyCall_sameIter {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs) {ty : FTy} {el eh : DyEst} {ml mh : MagDyEst}
    {tArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hSameIter : envHw (.iter d.depth) = envHw0 (.iter d.depth))
    {P : ℤ → Prop}
    (htIn : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → P tv)
    (heNn : (el.rel.nonneg && el.abs.nonneg && eh.rel.nonneg && eh.abs.nonneg) = true)
    (hmlVal : ml.valid = true) (hmhVal : mh.valid = true)
    (hbody : ∀ tv kv : ℤ, P tv → ∀ isv : List ℤ, isv.length = d.indices.length →
      envHw0 (.iter d.depth) = some (.int kv) →
      ShiftLaneHolds S.shiftSites (el, eh) unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 ty d.body ∧
      ShiftMagLaneHolds S.shiftSites ml mh unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 ty d.body) :
    ShiftLaneHolds S.shiftSites (el, eh) unspecified envS envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) ∧
    ShiftMagLaneHolds S.shiftSites ml mh unspecified envS envHw M0 ty
      (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) := by
  simp only [MagDyEst.valid, Bool.and_eq_true] at heNn hmlVal hmhVal
  have hCommon : ∀ vE : Val 𝕜,
      shiftVal S.shiftSites unspecified envS envHw M0
        (.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg) = some vE →
      ∃ tv kv : ℤ, P tv ∧ ∃ isv : List ℤ, isv.length = d.indices.length ∧
        envHw0 (.iter d.depth) = some (.int kv) ∧
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg (.var (.iter d.depth)) iArg).hwVal unspecified envHw M0 =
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
      | none => simp [SymTerm.evalVal, htE, hkE] at hvE
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [SymTerm.evalVal, htE, hkE, hiE] at hvE
        | some isv =>
          simp only [SymTerm.evalVal, htE, hkE, hiE, Option.bind_some] at hvE
          cases vt <;> try (simp at hvE)
          cases vk <;> try (simp at hvE)
          rename_i tv kv
          have htvB := htIn tv htE
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          have hkv0 : envHw0 (.iter d.depth) = some (.int kv) := hSameIter.symm.trans hkE
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl, hshRuns.2.1 d hd tv kv isv hlen] at hvE
          refine ⟨tv, kv, htvB, isv, hlen, hkv0, hvE, ?_⟩
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE, hkE, hiH,
            Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl, (hruns.2.1 d hd tv kv isv hlen).2]
  constructor
  · refine ⟨fun hi => by
              cases hi with
              | false => exact ⟨Dy.nonneg_sound heNn.1.1.1, Dy.nonneg_sound heNn.1.1.2⟩
              | true => exact ⟨Dy.nonneg_sound heNn.1.2, Dy.nonneg_sound heNn.2⟩,
            fun vE hvE => ?_⟩
    obtain ⟨tv, kv, hP, isv, hlen, hkv0, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hhw, rest⟩ := (hbody tv kv hP isv hlen hkv0).1.2 vE hvB
    exact ⟨vH, hHwEq.trans hhw, rest⟩
  · refine ⟨Dy.nonneg_sound hmlVal.1.1, Dy.nonneg_sound hmlVal.1.2, Dy.nonneg_sound hmlVal.2,
            Dy.nonneg_sound hmhVal.1.1, Dy.nonneg_sound hmhVal.1.2, Dy.nonneg_sound hmhVal.2, fun vE hvE => ?_⟩
    obtain ⟨tv, kv, hP, isv, hlen, hkv0, hvB, hHwEq⟩ := hCommon vE hvE
    obtain ⟨vH, hhw, rest⟩ := (hbody tv kv hP isv hlen hkv0).2.2.2.2.2.2.2 vE hvB
    exact ⟨vH, hHwEq.trans hhw, rest⟩

end DotTreeAndFamilyRules

end PtxSem.Symbolic.Reconstruct.Numerics
