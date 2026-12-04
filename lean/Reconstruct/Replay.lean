import Reconstruct.Rules

/-! Uniform exact-float interpretation contract (`ExactFloatInterp`) and derived denotation lemmas
used by `Reconstruct.Tactic` and grounded in `PtxSem.Semantics.exec` by `Reconstruct.Bridge`. -/

namespace PtxSem.Symbolic.Reconstruct
open PtxSem.Semantics PtxSem.Symbolic SymValue

/-! ## 1. Symmetric Exact-Float Interpretation Contract -/

/-- A `SymValue` decodes as the finite real `r` in float format `F`: either directly as `.real (ofReal r)`
or as an integer bit pattern `.int z` whose IEEE decoding in `F` is `r`. -/
def _root_.PtxSem.Symbolic.SymValue.decodesAs (F : Spec.Numerics.FloatFormat) : SymValue → ℝ → Prop
  | .real x, r => x = ofReal r
  | .int z, r => FP.ofBits (𝕜 := ℝ) F z = some (ofReal r)
  | _, _ => False

theorem _root_.PtxSem.Symbolic.SymValue.decodesAs_real (F : Spec.Numerics.FloatFormat) (r : ℝ) :
    SymValue.decodesAs F (.real (ofReal r)) r := rfl

theorem _root_.PtxSem.Symbolic.SymValue.decodesAs_int {F : Spec.Numerics.FloatFormat} {z : ℤ} {r : ℝ}
    (h : FP.ofBits (𝕜 := ℝ) F z = some (ofReal r)) :
    SymValue.decodesAs F (.int z) r := h

/-- An interpretation `I` gives exact-real meanings to unsaturated scalar float instructions
(`fbin`, `fun1`, `ffma`, and float-to-float `cvtData`) symmetrically over both exact-real and
IEEE bit-pattern operands (`SymValue.decodesAs`). Discharged unconditionally from
`PtxSem.Semantics.exec` by `Reconstruct.Bridge.exactFloatInterp_ofExec`. -/
structure ExactFloatInterp (I : SymInterp) : Prop where
  fbin : ∀ (op : FBin) (m : FMods) (t : FTy) (u v : SymValue) (r₁ r₂ r : ℝ),
    m.sat = false → t.packed = false →
    u.decodesAs t.fmt r₁ → v.decodesAs t.fmt r₂ →
    FP.bin op (ofReal r₁) (ofReal r₂) = some (ofReal r) →
    I.app2 (.fbin op m t) u v = some (.real (ofReal r))
  fun1 : ∀ (op : FUn) (m : FMods) (t : FTy) (u : SymValue) (r₁ r : ℝ),
    m.sat = false → t.packed = false →
    u.decodesAs t.fmt r₁ →
    FP.un op (ofReal r₁) = some (ofReal r) →
    I.app1 (.fun1 op m t) u = some (.real (ofReal r))
  ffma : ∀ (m : FMods) (t : FTy) (u v w : SymValue) (r₁ r₂ r₃ : ℝ),
    m.sat = false → t.packed = false →
    u.decodesAs t.fmt r₁ → v.decodesAs t.fmt r₂ → w.decodesAs t.fmt r₃ →
    I.app3 (.ffma m t) u v w = some (.real (ofReal (r₁ * r₂ + r₃)))
  cvt_flt : ∀ (m : FMods) (dt st : FTy) (dw sw : Width) (u : SymValue) (r : ℝ),
    m.sat = false → dt.packed = false → st.packed = false →
    dw = dt.width → sw = st.width →
    u.decodesAs st.fmt r →
    I.app1 (.cvtData none m (.flt dt) (.flt st) dw sw) u = some (.real (ofReal r))

/-! ## 2. Derived Denotation Lemmas (Symmetric over Real and Bit-Pattern Operands) -/

theorem denote_fbin {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (op : FBin) (m : FMods) (t : FTy) {a b : SymTerm} {u v : SymValue} {r₁ r₂ r : ℝ}
    (hm : m.sat = false) (ht : t.packed = false)
    (ha : a.denote I s = some u) (hb : b.denote I s = some v)
    (hu : u.decodesAs t.fmt r₁) (hv : v.decodesAs t.fmt r₂)
    (hres : FP.bin op (ofReal r₁) (ofReal r₂) = some (ofReal r)) :
    (SymTerm.app2 (.fbin op m t) a b).denote I s = some (.real (ofReal r)) := by
  simp only [SymTerm.denote, ha, hb, app2, Option.bind_some]
  exact hI.fbin op m t u v r₁ r₂ r hm ht hu hv hres

theorem denote_fun1 {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (op : FUn) (m : FMods) (t : FTy) {a : SymTerm} {u : SymValue} {r₁ r : ℝ}
    (hm : m.sat = false) (ht : t.packed = false)
    (ha : a.denote I s = some u) (hu : u.decodesAs t.fmt r₁)
    (hres : FP.un op (ofReal r₁) = some (ofReal r)) :
    (SymTerm.app1 (.fun1 op m t) a).denote I s = some (.real (ofReal r)) := by
  simp only [SymTerm.denote, ha, app1, Option.bind_some]
  exact hI.fun1 op m t u r₁ r hm ht hu hres

theorem denote_ffma_gen {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (t : FTy) {a b c : SymTerm} {u v w : SymValue} {r₁ r₂ r₃ : ℝ}
    (hm : m.sat = false) (ht : t.packed = false)
    (ha : a.denote I s = some u) (hb : b.denote I s = some v) (hc : c.denote I s = some w)
    (hu : u.decodesAs t.fmt r₁) (hv : v.decodesAs t.fmt r₂) (hw : w.decodesAs t.fmt r₃) :
    (SymTerm.app3 (.ffma m t) a b c).denote I s = some (.real (ofReal (r₁ * r₂ + r₃))) := by
  simp only [SymTerm.denote, ha, hb, hc, app3, Option.bind_some]
  exact hI.ffma m t u v w r₁ r₂ r₃ hm ht hu hv hw

theorem denote_cvtData_flt {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (dt st : FTy) (dw sw : Width) {a : SymTerm} {u : SymValue} {r : ℝ}
    (hm : m.sat = false) (hdt : dt.packed = false) (hst : st.packed = false)
    (hdw : dw = dt.width) (hsw : sw = st.width)
    (ha : a.denote I s = some u) (hu : u.decodesAs st.fmt r) :
    (SymTerm.app1 (.cvtData none m (.flt dt) (.flt st) dw sw) a).denote I s = some (.real (ofReal r)) := by
  simp only [SymTerm.denote, ha, app1, Option.bind_some]
  exact hI.cvt_flt m dt st dw sw u r hm hdt hst hdw hsw hu

theorem fp_bin_mul_ofReal (r₁ r₂ : ℝ) : FP.bin .mul (ofReal r₁) (ofReal r₂) = some (ofReal (r₁ * r₂)) := rfl
theorem fp_bin_add_ofReal (r₁ r₂ : ℝ) : FP.bin .add (ofReal r₁) (ofReal r₂) = some (ofReal (r₁ + r₂)) := rfl
theorem fp_bin_sub_ofReal (r₁ r₂ : ℝ) : FP.bin .sub (ofReal r₁) (ofReal r₂) = some (ofReal (r₁ - r₂)) := rfl
theorem fp_bin_div_ofReal {r₁ r₂ : ℝ} (hne : r₂ ≠ 0) :
    FP.bin .div (ofReal r₁) (ofReal r₂) = some (ofReal (r₁ / r₂)) := by
  simp [FP.bin, FP.div, ofReal, hne]
theorem fp_bin_min_ofReal (r₁ r₂ : ℝ) :
    FP.bin .min (ofReal r₁) (ofReal r₂) = some (ofReal (min r₁ r₂)) := by
  simp [FP.bin, ofReal]
theorem fp_bin_max_ofReal (r₁ r₂ : ℝ) :
    FP.bin .max (ofReal r₁) (ofReal r₂) = some (ofReal (max r₁ r₂)) := by
  simp [FP.bin, ofReal]

theorem fp_un_neg_ofReal (r : ℝ) : FP.un .neg (ofReal r) = some (ofReal (-r)) := rfl
theorem fp_un_abs_ofReal (r : ℝ) : FP.un .abs (ofReal r) = some (ofReal |r|) := rfl
theorem fp_un_tanh_ofReal (r : ℝ) : FP.un .tanh (ofReal r) = some (ofReal (Real.tanh r)) := rfl
theorem fp_un_exp_ofReal (r : ℝ) : FP.un .exp (ofReal r) = some (ofReal (Real.exp r)) := rfl
theorem fp_un_ex2_ofReal (r : ℝ) : FP.un .ex2 (ofReal r) = some (ofReal (Real.exp (r * Real.log 2))) := rfl
theorem fp_un_rcp_ofReal {r : ℝ} (hne : r ≠ 0) :
    FP.un .rcp (ofReal r) = some (ofReal r⁻¹) := by
  simp [FP.un, ofReal, hne]
theorem fp_un_sqrt_ofReal {r : ℝ} (h0 : 0 ≤ r) :
    FP.un .sqrt (ofReal r) = some (ofReal (Real.sqrt r)) := by
  simp [FP.un, ofReal, h0]; rfl
theorem fp_un_rsqrt_ofReal {r : ℝ} (h0 : 0 < r) :
    FP.un .rsqrt (ofReal r) = some (ofReal (Real.sqrt r)⁻¹) := by
  simp [FP.un, ofReal, h0]; rfl
theorem fp_un_log_ofReal {r : ℝ} (h0 : 0 < r) :
    FP.un .log (ofReal r) = some (ofReal (Real.log r)) := by
  simp [FP.un, ofReal, h0]; rfl
theorem fp_un_lg2_ofReal {r : ℝ} (h0 : 0 < r) :
    FP.un .lg2 (ofReal r) = some (ofReal (Real.log r / Real.log 2)) := by
  simp [FP.un, ofReal, h0]; rfl

theorem denote_fbin_mul {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (t : FTy) {a b : SymTerm} {r₁ r₂ : ℝ}
    (hm : m.sat = false) (ht : t.packed = false)
    (ha : a.denote I s = some (.real (ofReal r₁)))
    (hb : b.denote I s = some (.real (ofReal r₂))) :
    (SymTerm.app2 (.fbin .mul m t) a b).denote I s = some (.real (ofReal (r₁ * r₂))) :=
  denote_fbin hI s .mul m t hm ht ha hb rfl rfl (fp_bin_mul_ofReal r₁ r₂)

theorem denote_fbin_add {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (t : FTy) {a b : SymTerm} {r₁ r₂ : ℝ}
    (hm : m.sat = false) (ht : t.packed = false)
    (ha : a.denote I s = some (.real (ofReal r₁)))
    (hb : b.denote I s = some (.real (ofReal r₂))) :
    (SymTerm.app2 (.fbin .add m t) a b).denote I s = some (.real (ofReal (r₁ + r₂))) :=
  denote_fbin hI s .add m t hm ht ha hb rfl rfl (fp_bin_add_ofReal r₁ r₂)

theorem denote_fbin_sub {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (t : FTy) {a b : SymTerm} {r₁ r₂ : ℝ}
    (hm : m.sat = false) (ht : t.packed = false)
    (ha : a.denote I s = some (.real (ofReal r₁)))
    (hb : b.denote I s = some (.real (ofReal r₂))) :
    (SymTerm.app2 (.fbin .sub m t) a b).denote I s = some (.real (ofReal (r₁ - r₂))) :=
  denote_fbin hI s .sub m t hm ht ha hb rfl rfl (fp_bin_sub_ofReal r₁ r₂)

theorem denote_fbin_div {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (t : FTy) {a b : SymTerm} {r₁ r₂ : ℝ}
    (hm : m.sat = false) (ht : t.packed = false)
    (ha : a.denote I s = some (.real (ofReal r₁)))
    (hb : b.denote I s = some (.real (ofReal r₂))) (hne : r₂ ≠ 0) :
    (SymTerm.app2 (.fbin .div m t) a b).denote I s = some (.real (ofReal (r₁ / r₂))) :=
  denote_fbin hI s .div m t hm ht ha hb rfl rfl (fp_bin_div_ofReal hne)

theorem denote_ffma {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (t : FTy) {a b c : SymTerm} {r₁ r₂ r₃ : ℝ}
    (hm : m.sat = false) (ht : t.packed = false)
    (ha : a.denote I s = some (.real (ofReal r₁)))
    (hb : b.denote I s = some (.real (ofReal r₂)))
    (hc : c.denote I s = some (.real (ofReal r₃))) :
    (SymTerm.app3 (.ffma m t) a b c).denote I s = some (.real (ofReal (r₁ * r₂ + r₃))) :=
  denote_ffma_gen hI s m t hm ht ha hb hc rfl rfl rfl

theorem denote_cvtData_flt_id {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (dt st : FTy) (dw sw : Width) {a : SymTerm} {r : ℝ}
    (hm : m.sat = false) (hdt : dt.packed = false) (hst : st.packed = false)
    (hdw : dw = dt.width) (hsw : sw = st.width)
    (ha : a.denote I s = some (.real (ofReal r))) :
    (SymTerm.app1 (.cvtData none m (.flt dt) (.flt st) dw sw) a).denote I s = some (.real (ofReal r)) :=
  denote_cvtData_flt hI s m dt st dw sw hm hdt hst hdw hsw ha rfl

theorem denote_cvtData_flt_bits {I : SymInterp} (hI : ExactFloatInterp I) (s : List ℤ)
    (m : FMods) (dt st : FTy) (dw sw : Width) {a : SymTerm} {z : ℤ} {r : ℝ}
    (hm : m.sat = false) (hdt : dt.packed = false) (hst : st.packed = false)
    (hdw : dw = dt.width) (hsw : sw = st.width)
    (ha : a.denote I s = some (.int z))
    (hdec : FP.ofBits (𝕜 := ℝ) st.fmt z = some (ofReal r)) :
    (SymTerm.app1 (.cvtData none m (.flt dt) (.flt st) dw sw) a).denote I s = some (.real (ofReal r)) :=
  denote_cvtData_flt hI s m dt st dw sw hm hdt hst hdw hsw ha hdec

/-! ## 3. General `lo` / `hi`, Memory Cell Lifting, and Reduction Helpers -/

/-- Low half of any integer-valued term. -/
theorem denote_lo_int (I : SymInterp) (s : List ℤ) (p : PackTy) {a : SymTerm} {z : ℤ}
    (ha : a.denote I s = some (.int z)) :
    (SymTerm.app1 (.lo p) a).denote I s = some (.int (z % 2 ^ p.part.bits)) := by
  simp [SymTerm.denote, ha, app1, asInt, Fn1.eval]

/-- High half of any integer-valued term. -/
theorem denote_hi_int (I : SymInterp) (s : List ℤ) (p : PackTy) {a : SymTerm} {z : ℤ}
    (ha : a.denote I s = some (.int z)) :
    (SymTerm.app1 (.hi p) a).denote I s = some (.int (z / 2 ^ p.part.bits % 2 ^ p.part.bits)) := by
  simp [SymTerm.denote, ha, app1, asInt, Fn1.eval]

/-- Low half of any packed pair value. -/
theorem denote_lo_pair (I : SymInterp) (s : List ℤ) (p : PackTy) {a : SymTerm} {lo hi : SymValue}
    (ha : a.denote I s = some (.pair lo hi)) :
    (SymTerm.app1 (.lo p) a).denote I s = some lo := by
  simp [SymTerm.denote, ha, app1]

/-- High half of any packed pair value. -/
theorem denote_hi_pair (I : SymInterp) (s : List ℤ) (p : PackTy) {a : SymTerm} {lo hi : SymValue}
    (ha : a.denote I s = some (.pair lo hi)) :
    (SymTerm.app1 (.hi p) a).denote I s = some hi := by
  simp [SymTerm.denote, ha, app1]

/-- `KernelToSpec.narrowCells` (low half, direct value): `lo(M0[a]) = some (.int zNarrow)`. -/
theorem denote_lo_initCell_val (I : SymInterp) (s : List ℤ) (p : PackTy) (wWide : Width)
    {a : SymTerm} {addr zWide zNarrow : ℤ}
    (ha : a.denote I s = some (.int addr))
    (hWide : I.var (.initCell addr wWide) = some (.int zWide))
    (hcompat : zWide % 2 ^ p.part.bits = zNarrow) :
    (SymTerm.app1 (.lo p) (.app1 (.initCell wWide) a)).denote I s = some (.int zNarrow) := by
  simp [SymTerm.denote, ha, app1, asInt, hWide, Fn1.eval, hcompat]

/-- `KernelToSpec.narrowCells` (high half, direct value): `hi(M0[a]) = some (.int zHi)`. -/
theorem denote_hi_initCell_val (I : SymInterp) (s : List ℤ) (p : PackTy) (wWide : Width)
    {a : SymTerm} {addr zWide zHi : ℤ}
    (ha : a.denote I s = some (.int addr))
    (hWide : I.var (.initCell addr wWide) = some (.int zWide))
    (hcompat : zWide / 2 ^ p.part.bits % 2 ^ p.part.bits = zHi) :
    (SymTerm.app1 (.hi p) (.app1 (.initCell wWide) a)).denote I s = some (.int zHi) := by
  simp [SymTerm.denote, ha, app1, asInt, hWide, Fn1.eval, hcompat]

/-- Decoding any integer-valued term via `FP.ofBits`. -/
theorem denote_decodeFloat_val (I : SymInterp) (s : List ℤ) (F : Spec.Numerics.FloatFormat)
    {a : SymTerm} {z : ℤ} {r : ℝ}
    (ha : a.denote I s = some (.int z))
    (hdec : FP.ofBits (𝕜 := ℝ) F z = some (ofReal r)) :
    (SymTerm.app1 (.decodeFloat F) a).denote I s = some (.real (ofReal r)) := by
  simp [SymTerm.denote, ha, app1, asInt, hdec]

/-- Decoding a memory cell at address `a` via `FP.ofBits`. -/
theorem denote_decodeFloat_initCell (I : SymInterp) (s : List ℤ) (F : Spec.Numerics.FloatFormat)
    (w : Width) {a : SymTerm} {addr z : ℤ} {r : ℝ}
    (ha : a.denote I s = some (.int addr))
    (hcell : I.var (.initCell addr w) = some (.int z))
    (hdec : FP.ofBits (𝕜 := ℝ) F z = some (ofReal r)) :
    (SymTerm.app1 (.decodeFloat F) (.app1 (.initCell w) a)).denote I s = some (.real (ofReal r)) := by
  simp [SymTerm.denote, ha, app1, asInt, hcell, hdec]

theorem denote_int_cast {I : SymInterp} {s : List ℤ} {t : SymTerm} {z₁ z₂ : ℤ}
    (h : t.denote I s = some (.int z₁)) (heq : z₁ = z₂) : t.denote I s = some (.int z₂) := by
  rwa [← heq]

theorem denote_idx_cast {I : SymInterp} {s : List ℤ} {t : SymTerm} {is₁ is₂ : List ℤ}
    (h : t.denote I s = some (.idx is₁)) (heq : is₁ = is₂) : t.denote I s = some (.idx is₂) := by
  rwa [← heq]

theorem denote_specElem_real (I : SymInterp) (s : List ℤ) (name : String) (ty : SpecElemTy)
    {a : SymTerm} {is : List ℤ} {r : ℝ}
    (ha : a.denote I s = some (.idx is))
    (helem : I.elem name ty is = .real (ofReal r)) :
    (SymTerm.app1 (.specElem name ty) a).denote I s = some (.real (ofReal r)) := by
  rw [denote_specElem I s name ty ha, helem]

theorem denote_specElem_nil_real (I : SymInterp) (s : List ℤ) (name : String) (ty : SpecElemTy)
    {r : ℝ} (helem : I.elem name ty [] = .real (ofReal r)) :
    (SymTerm.app1 (.specElem name ty) (.const 0)).denote I s = some (.real (ofReal r)) := by
  rw [denote_specElem_nil, helem]

theorem denote_var_of_interp (I : SymInterp) (s : List ℤ) {v : Var}
    (hnb : ∀ k, v ≠ .bound k) {val : SymValue} (h : I.var v = some val) :
    (SymTerm.var v).denote I s = some val := by
  cases v with
  | bound k => exact absurd rfl (hnb k)
  | _ => exact h

theorem rule_maskedPrefix_radd_val (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi cond body : SymTerm} {l h d : ℤ} (f : ℤ → ℝ)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hcond : ∀ j ∈ Finset.Ico l h, cond.denote I (j :: s) = some (.int (if j < d then 1 else 0)))
    (hbody : ∀ j ∈ Finset.Ico l (min h d), body.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app3 (.reduce .radd k) lo hi
        (.app3 .selp cond body (.app1 (.real .ofInt) (.const 0)))).denote I s =
      some (.real (ofReal (∑ j ∈ Finset.Ico l (min h d), f j))) := by
  rw [rule_maskedPrefix_radd I s k (D := .const d) f hlo hhi rfl hcond hbody]
  exact denote_reduce_radd_ofReal I s k f hlo (denote_zbin_min I s hhi (denote_const I s d)) hbody

theorem rule_maskedPrefix_rmax_val (I : SymInterp) (s : List ℤ) (k : Nat)
    {lo hi cond body negArg : SymTerm} {l h d : ℤ} (f : ℤ → ℝ)
    (hlh : l < min h d)
    (hlo : lo.denote I s = some (.int l))
    (hhi : hi.denote I s = some (.int h))
    (hcond : ∀ j ∈ Finset.Ico l h, cond.denote I (j :: s) = some (.int (if j < d then 1 else 0)))
    (hbody : ∀ j ∈ Finset.Ico l (min h d), body.denote I (j :: s) = some (.real (ofReal (f j)))) :
    (SymTerm.app3 (.reduce .rmax k) lo hi
        (.app3 .selp cond body (.app1 (.real .negInf) negArg))).denote I s =
      some (.real (ofReal ((Finset.Ico l (min h d)).sup' (Finset.nonempty_Ico.mpr hlh) f))) := by
  rw [rule_maskedPrefix_rmax I s k (D := .const d) (fun j => ofReal (f j)) hlo hhi rfl hcond hbody]
  exact denote_reduce_rmax_ofReal I s k f hlh hlo (denote_zbin_min I s hhi (denote_const I s d)) hbody

end PtxSem.Symbolic.Reconstruct
