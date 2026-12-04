import Reconstruct.Numerics.Core
import Reconstruct.Numerics.Fold

/-!
# Release-Clean Numerics Proof Replay Rules (`Reconstruct.Numerics.Replay`)

Pure, zero-`Check`, zero-`ErrorBound`, zero-SMT, zero-`sorryAx`, zero-`native_decide` step-by-step
verification rules for floating-point rounding error certificates over `SymTerm` DAGs.

Every rule takes ONE kernel-reducible `Bool` check over exact dyadics `Dy` (projected in O(log N)
from a single top-level `CheckTree` verified by `by decide`) plus child `DyEst.Holds` /
`MagDyEst.Holds` hypotheses, and produces the parent `DyEst.Holds` / `MagDyEst.Holds` in O(1)
typechecking time without unfolding shared `let`-bound `SymTerm` DAGs. -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound

/-! ## 1. Pure Kernel-Reducible Dyadic Arithmetic Checks -/

/-- Check `fit` (rounding once to nearest in `F` under `.ftz = ftz`) and outward dyadic widening
into `out : DyEst`. Zero `coarsen`, zero `Int.log`, zero `ℚ` GCD. -/
def checkFit (F : FloatFormat) (ftz : Bool) (rel abs lo hi : Dy) (out : DyEst) : Bool :=
  if lo.m == 0 && hi.m == 0 && abs.m == 0 then
    DyEst.leWeaken ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩ out
  else
    let sz := lo.abs.max hi.abs
    let u := Dy.nearestUnit F
    let eta := Dy.flushEta F ftz
    let rel' := rel.add (u.add (u.mul rel))
    let abs' := (abs.mul (Dy.one.add u)).add (eta.add (eta.mul (Dy.one.add rel')))
    let lo' := if eta.le lo then lo else lo.min Dy.zero
    let hi' := if hi.le eta.neg then hi else hi.max Dy.zero
    (sz.add ((rel.mul sz).add abs)).le (Dy.maxFinite F) &&
    rel.nonneg && abs.nonneg &&
    DyEst.leWeaken ⟨rel', abs', lo', hi'⟩ out

/-- Check `settle` (no extra rounding, only range/underflow fit under `ftz`) + widening into `out`. -/
def checkSettle (F : FloatFormat) (ftz : Bool) (rel abs lo hi : Dy) (out : DyEst) : Bool :=
  let sz := lo.abs.max hi.abs
  let eta := Dy.flushEta F ftz
  let abs' := abs.add (eta.mul ((Dy.ofInt 2).add rel))
  let lo' := if eta.le lo then lo else lo.min Dy.zero
  let hi' := if hi.le eta.neg then hi else hi.max Dy.zero
  (sz.add ((rel.mul sz).add abs)).le (Dy.maxFinite F) &&
  rel.nonneg && abs.nonneg &&
  DyEst.leWeaken ⟨rel, abs', lo', hi'⟩ out

/-- Pure dyadic sum error `(rel, abs)` for `left + right` (mirrors `ErrorBound.sumError`). -/
def sumErrorDy (left right : DyEst) : Dy × Dy :=
  if (Dy.zero.le left.lo && Dy.zero.le right.lo) || (left.hi.le Dy.zero && right.hi.le Dy.zero) then
    (left.rel.max right.rel, left.abs.add right.abs)
  else if right.lo.m == 0 && right.hi.m == 0 then
    (left.rel, left.abs.add right.abs)
  else if left.lo.m == 0 && left.hi.m == 0 then
    (right.rel, left.abs.add right.abs)
  else
    (Dy.zero, ((left.rel.mul left.size).add left.abs).add ((right.rel.mul right.size).add right.abs))

/-- Pure dyadic square range `[lo, hi]` of `x * x`. -/
def squareRangeDy (x : DyEst) : Dy × Dy :=
  if Dy.zero.le x.lo then (x.lo.mul x.lo, x.hi.mul x.hi)
  else if x.hi.le Dy.zero then (x.hi.mul x.hi, x.lo.mul x.lo)
  else (Dy.zero, (x.lo.mul x.lo).max (x.hi.mul x.hi))

/-- Pure dyadic propagation `(rel, abs, lo, hi)` for `add`/`sub`/`mul`/`min`/`max` (with optional `square`). -/
def propagateArithDy (op : FBin) (square : Bool) (left right : DyEst) : Option (Dy × Dy × Dy × Dy) :=
  match op with
  | .add =>
    let (r, a) := sumErrorDy left right
    some (r, a, left.lo.add right.lo, left.hi.add right.hi)
  | .sub =>
    let (r, a) := sumErrorDy left right.neg
    some (r, a, left.lo.sub right.hi, left.hi.sub right.lo)
  | .mul =>
    let rel := left.rel.add (right.rel.add (left.rel.mul right.rel))
    let abs :=
      ((left.abs.mul right.size).mul (Dy.one.add right.rel)).add
      (((right.abs.mul left.size).mul (Dy.one.add left.rel)).add (left.abs.mul right.abs))
    let (lo, hi) :=
      if square then squareRangeDy left
      else
        let p1 := left.lo.mul right.lo
        let p2 := left.lo.mul right.hi
        let p3 := left.hi.mul right.lo
        let p4 := left.hi.mul right.hi
        ((p1.min p2).min (p3.min p4), (p1.max p2).max (p3.max p4))
    some (rel, abs, lo, hi)
  | .min =>
    let abs := ((left.rel.mul left.size).add left.abs).max ((right.rel.mul right.size).add right.abs)
    some (Dy.zero, abs, left.lo.min right.lo, left.hi.min right.hi)
  | .max =>
    let abs := ((left.rel.mul left.size).add left.abs).max ((right.rel.mul right.size).add right.abs)
    some (Dy.zero, abs, left.lo.max right.lo, left.hi.max right.hi)
  | _ => none

/-- Check binary float op (`add`, `sub`, `mul`) with `.ftz` and outward dyadic output `out`. -/
def checkFbinArith (F : FloatFormat) (op : FBin) (ftz square : Bool) (left right out : DyEst) : Bool :=
  let lf := left.flush F ftz
  let rf := right.flush F ftz
  match propagateArithDy op square lf rf with
  | some (rel, abs, lo, hi) => checkFit F ftz rel abs lo hi out
  | none => false

/-- Check `fma.rn{.ftz}` with optional `square` and outward dyadic output `out`. -/
def checkFfma (F : FloatFormat) (ftz square : Bool) (a b c out : DyEst) : Bool :=
  let af := a.flush F ftz
  let bf := b.flush F ftz
  let cf := c.flush F ftz
  match propagateArithDy .mul square af bf with
  | some (relP, absP, loP, hiP) =>
    let prod : DyEst := ⟨relP, absP, loP, hiP⟩
    match propagateArithDy .add false prod cf with
    | some (rel, abs, lo, hi) => checkFit F ftz rel abs lo hi out
    | none => false
  | none => false

/-- Check unary `neg` / `abs` with `.ftz` and outward dyadic output `out`. -/
def checkFun1Basic (F : FloatFormat) (op : FUn) (ftz : Bool) (arg out : DyEst) : Bool :=
  let af := arg.flush F ftz
  match op with
  | .neg => checkFit F ftz af.rel af.abs af.hi.neg af.lo.neg out
  | .abs =>
    let lo := if af.lo.le Dy.zero && Dy.zero.le af.hi then Dy.zero else af.lo.abs.min af.hi.abs
    let hi := af.size
    checkFit F ftz af.rel af.abs lo hi out
  | _ => false

/-- Check float-to-float `cvt` (`src` → `dstF`, `.rn`, no `.ftz`) + widening into `out`. -/
def checkCvtFloat (dstF : FloatFormat) (src out : DyEst) : Bool :=
  checkFit dstF false src.rel src.abs src.lo src.hi out

/-- Check exact-condition `selp` hull into `out`. -/
def checkSelpHull (a b out : DyEst) : Bool :=
  DyEst.leWeaken ⟨a.rel.max b.rel, a.abs.max b.abs, a.lo.min b.lo, a.hi.max b.hi⟩ out

/-- Check leaf interval `[lo, hi]` (given as `ℚ` from spec) fits inside `out : DyEst`. -/
def checkLeafRange (lo hi : ℚ) (out : DyEst) : Bool :=
  out.valid && out.lo.leRat lo && Dy.ratLe hi out.hi

/-- Check dyadic interval `[lo, hi]` fits inside `out : DyEst`. -/
def checkLeafDy (lo hi : Dy) (out : DyEst) : Bool :=
  out.valid && out.lo.le lo && hi.le out.hi

/-- Check `[lo, hi]` (`ℚ` from spec) fits inside dyadic `[dLo, dHi]`. -/
def checkRangeDy (lo hi : ℚ) (dLo dHi : Dy) : Bool :=
  dLo.leRat lo && Dy.ratLe hi dHi

/-- Check `selp` hull of two dyadic word bounds `[loA, hiA]` and `[loB, hiB]` into `[lo, hi]`. -/
def checkWordHull (loA hiA loB hiB lo hi : Dy) : Bool :=
  lo.le loA && lo.le loB && hiA.le hi && hiB.le hi

/-- Check constant `z` decoded in format `F` fits inside `out : DyEst`. -/
def checkConst (F : FloatFormat) (z : ℤ) (out : DyEst) : Bool :=
  match decodeDy F z with
  | some d => DyEst.leWeaken ⟨Dy.zero, Dy.zero, d, d⟩ out
  | none => false

/-! ### Magnitude-Scaled (`MagDyEst`) Dyadic Checks -/

/-- Flush a `MagDyEst` under `.ftz`. -/
def MagDyEst.flush (F : FloatFormat) (ftz : Bool) (m : MagDyEst) : MagDyEst :=
  if ftz then { m with abs := m.abs.add ⟨1, F.emin⟩ } else m

/-- Check `MagDyEst.fit` (one rounding to nearest in `F` under `ftz`) into `out`. -/
def checkMagFit (F : FloatFormat) (ftz : Bool) (mOp aOp magHi : Dy) (out : MagDyEst) : Bool :=
  let u := Dy.nearestUnit F
  let eta := Dy.flushEta F ftz
  let m := u.add ((Dy.one.add u).mul mOp)
  let a := ((Dy.one.add u).mul aOp).add (eta.add (eta.mul (Dy.one.add m)))
  mOp.nonneg && aOp.nonneg && magHi.nonneg &&
  ((magHi.mul (Dy.one.add mOp)).add aOp).le (Dy.maxFinite F) &&
  MagDyEst.leWeaken ⟨m, a, magHi⟩ out

/-- Check `MagDyEst` binary op (`add`, `sub`, `mul`, `min`, `max`) under `ftz` into `out`. -/
def checkMagFbin (F : FloatFormat) (op : FBin) (ftz : Bool) (a b out : MagDyEst) : Bool :=
  let af := a.flush F ftz
  let bf := b.flush F ftz
  match op with
  | .add | .sub =>
    checkMagFit F ftz (af.mag.max bf.mag) (af.abs.add bf.abs) (af.magHi.add bf.magHi) out
  | .min | .max =>
    checkMagFit F ftz (af.mag.max bf.mag) (af.abs.max bf.abs) (af.magHi.max bf.magHi) out
  | .mul =>
    let mOp := af.mag.add (bf.mag.add (af.mag.mul bf.mag))
    let aOp :=
      (af.abs.mul bf.magHi).add
      ((bf.abs.mul af.magHi).add
      (((af.mag.mul bf.abs).mul af.magHi).add
      (((bf.mag.mul af.abs).mul bf.magHi).add (af.abs.mul bf.abs))))
    checkMagFit F ftz mOp aOp (af.magHi.mul bf.magHi) out
  | _ => false

/-- Check `MagDyEst` `fma.rn{.ftz}` into `out`. -/
def checkMagFfma (F : FloatFormat) (ftz : Bool) (a b c out : MagDyEst) : Bool :=
  let af := a.flush F ftz
  let bf := b.flush F ftz
  let cf := c.flush F ftz
  let m1 := af.mag.add (bf.mag.add (af.mag.mul bf.mag))
  let a1 :=
    (af.abs.mul bf.magHi).add
    ((bf.abs.mul af.magHi).add
    (((af.mag.mul bf.abs).mul af.magHi).add
    (((bf.mag.mul af.abs).mul bf.magHi).add (af.abs.mul bf.abs))))
  let h1 := af.magHi.mul bf.magHi
  checkMagFit F ftz (m1.max cf.mag) (a1.add cf.abs) (h1.add cf.magHi) out

/-- Check `MagDyEst` float conversion (`src` → `dstF`) into `out`. -/
def checkMagCvt (dstF : FloatFormat) (src out : MagDyEst) : Bool :=
  checkMagFit dstF false src.mag src.abs src.magHi out

/-- Check `MagDyEst` from a `DyEst` leaf (`M = |exact| ≤ e.size`). -/
def checkMagOfDyEst (e : DyEst) (out : MagDyEst) : Bool :=
  MagDyEst.leWeaken ⟨e.rel, e.abs, e.size⟩ out

/-- Check `MagDyEst` exact-condition `selp` hull into `out`. -/
def checkMagSelpHull (a b out : MagDyEst) : Bool :=
  MagDyEst.leWeaken ⟨a.mag.max b.mag, a.abs.max b.abs, a.magHi.max b.magHi⟩ out

/-! ## 2. Zero-`sorry` Soundness Theorems -/

section Soundness

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem abs_le_max_abs_abs {lo hi x : 𝕜} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    |x| ≤ max |lo| |hi| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -lo ≤ |lo| := neg_le_abs lo
    have h2 : |lo| ≤ max |lo| |hi| := le_max_left _ _
    linarith
  · have h1 : hi ≤ |hi| := le_abs_self hi
    have h2 : |hi| ≤ max |lo| |hi| := le_max_right _ _
    linarith

/-- Soundness of `checkFit`: exact result `z` and hardware result `hwFit ty {ftz} zHw` satisfy `out`. -/
theorem checkFit_sound (ty : FTy) {ftz : Bool} {rel abs lo hi : Dy} {out : DyEst}
    (hchk : checkFit ty.fmt ftz rel abs lo hi out = true)
    {z zHw : 𝕜} (hlo : lo.toField ≤ z) (hhi : z ≤ hi.toField)
    (hcarried : |zHw - z| ≤ rel.toField * |z| + abs.toField) :
    (0 : 𝕜) ≤ out.rel.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧
      ∃ rHw : 𝕜, hwFit ty { ftz := ftz } (zHw : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) ∧
        out.lo.toField ≤ z ∧ z ≤ out.hi.toField ∧
        |rHw - z| ≤ out.rel.toField * |z| + out.abs.toField := by
  unfold checkFit at hchk
  split_ifs at hchk with hzero
  · simp only [Bool.and_eq_true, beq_iff_eq] at hzero
    obtain ⟨⟨hlo0, hhi0⟩, habs0⟩ := hzero
    have hloF : (lo.toField : 𝕜) = 0 := by simp [Dy.toField, hlo0]
    have hhiF : (hi.toField : 𝕜) = 0 := by simp [Dy.toField, hhi0]
    have habsF : (abs.toField : 𝕜) = 0 := by simp [Dy.toField, habs0]
    have hz : z = 0 := le_antisymm (hhiF ▸ hhi) (hloF ▸ hlo)
    subst hz
    have hzHw : zHw = 0 := by
      rw [habsF] at hcarried
      simp only [abs_zero, mul_zero, add_zero, sub_zero] at hcarried
      exact abs_nonpos_iff.mp hcarried
    subst hzHw
    simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨hoR, hoA⟩, _⟩, _⟩, hLo⟩, hHi⟩ := hchk
    refine ⟨Dy.nonneg_sound hoR, Dy.nonneg_sound hoA, 0, hwFit_zero ty ftz,
      by simpa using Dy.le_sound (𝕜 := 𝕜) hLo, by simpa using Dy.le_sound (𝕜 := 𝕜) hHi, ?_⟩
    simp only [sub_self, abs_zero, mul_zero, zero_add]
    exact Dy.nonneg_sound hoA
  · dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hmargin, hrel⟩, habs⟩, hweak⟩ := hchk
    have hrelK : (0 : 𝕜) ≤ rel.toField := Dy.nonneg_sound hrel
    have habsK : (0 : 𝕜) ≤ abs.toField := Dy.nonneg_sound habs
    have hszF : ((lo.abs.max hi.abs).toField : 𝕜) = max |lo.toField| |hi.toField| := by
      rw [Dy.toField_max, Dy.toField_abs, Dy.toField_abs]
    have hz : |z| ≤ ((lo.abs.max hi.abs).toField : 𝕜) := by
      rw [hszF]; exact abs_le_max_abs_abs hlo hhi
    have hmarginK : ((lo.abs.max hi.abs).toField : 𝕜) + rel.toField * (lo.abs.max hi.abs).toField + abs.toField ≤
        ty.fmt.maxFinite := by
      have hm := Dy.le_sound (𝕜 := 𝕜) hmargin
      rw [Dy.toField_add, Dy.toField_add, Dy.toField_mul, Dy.maxFinite_toField] at hm
      linarith
    have hrelSz : rel.toField * |z| ≤ rel.toField * (lo.abs.max hi.abs).toField :=
      mul_le_mul_of_nonneg_left hz hrelK
    have hzHw : |zHw| ≤ ty.fmt.maxFinite := by
      have := abs_sub_abs_le_abs_sub zHw z
      linarith
    obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le ty ftz hzHw
    have hround := abs_hwFit_sub_le ty { ftz := ftz } hrHw hzHw
    have hunit : roundUnit ty.fmt none = ((Dy.nearestUnit ty.fmt).toField : 𝕜) := by
      simp [roundUnit, Dy.nearestUnit_toField]
    have hupos : (0 : 𝕜) ≤ ((Dy.nearestUnit ty.fmt).toField : 𝕜) := by
      rw [Dy.nearestUnit_toField]; positivity
    have hetaH : fitEta ty.fmt { ftz := ftz } ≤ ((Dy.flushEta ty.fmt ftz).toField : 𝕜) := by
      rw [Dy.flushEta_toField]
      have hsub : (2 : 𝕜) ^ (ty.fmt.emin - (ty.fmt.p : ℤ) + 1) = 2 * (2 : 𝕜) ^ (ty.fmt.emin - (ty.fmt.p : ℤ)) := by
        rw [zpow_add_one₀ two_ne_zero, mul_comm]
      have hpos : (0 : 𝕜) < (2 : 𝕜) ^ (ty.fmt.emin - (ty.fmt.p : ℤ)) := zpow_pos (by norm_num) _
      simp only [fitEta, roundEta]
      linarith
    have hetaPos : (0 : 𝕜) ≤ ((Dy.flushEta ty.fmt ftz).toField : 𝕜) := by
      rw [Dy.flushEta_toField]
      have : (0 : 𝕜) ≤ if ftz = true then (2 : 𝕜) ^ ty.fmt.emin else 0 := by split_ifs <;> positivity
      positivity
    rw [hunit] at hround
    have hrounded : |rHw - zHw| ≤ (Dy.nearestUnit ty.fmt).toField * |zHw| + (Dy.flushEta ty.fmt ftz).toField := by
      linarith
    have hstep := abs_sub_le_of_carried_rounded hupos hcarried hrounded
    simp only [DyEst.leWeaken, Bool.and_eq_true] at hweak
    obtain ⟨⟨⟨⟨⟨hoR, hoA⟩, hwR⟩, hwA⟩, hwLo⟩, hwHi⟩ := hweak
    have hRle := Dy.le_sound (𝕜 := 𝕜) hwR
    have hAle := Dy.le_sound (𝕜 := 𝕜) hwA
    have hLole := Dy.le_sound (𝕜 := 𝕜) hwLo
    have hHile := Dy.le_sound (𝕜 := 𝕜) hwHi
    rw [Dy.toField_add, Dy.toField_add, Dy.toField_mul] at hRle
    rw [Dy.toField_add, Dy.toField_mul, Dy.toField_add, Dy.toField_one,
        Dy.toField_add, Dy.toField_mul, Dy.toField_add, Dy.toField_one,
        Dy.toField_add, Dy.toField_add, Dy.toField_mul] at hAle
    refine ⟨Dy.nonneg_sound hoR, Dy.nonneg_sound hoA, rHw, hrHw, ?_, ?_, ?_⟩
    · split_ifs at hLole
      · exact hLole.trans hlo
      · rw [Dy.toField_min, Dy.toField_zero] at hLole; exact hLole.trans (min_le_of_left_le hlo)
    · split_ifs at hHile
      · exact hhi.trans hHile
      · rw [Dy.toField_max, Dy.toField_zero] at hHile; exact (le_max_of_le_left hhi).trans hHile
    · have hrel'nn : (0 : 𝕜) ≤ rel.toField + (Dy.nearestUnit ty.fmt).toField + (Dy.nearestUnit ty.fmt).toField * rel.toField := by
        positivity
      have hetaExtra : (0 : 𝕜) ≤ (Dy.flushEta ty.fmt ftz).toField *
          (1 + (rel.toField + (Dy.nearestUnit ty.fmt).toField + (Dy.nearestUnit ty.fmt).toField * rel.toField)) := by
        positivity
      have hm := mul_le_mul_of_nonneg_right hRle (abs_nonneg z)
      linarith

/-- Soundness of `checkSettle`: exact result `z` and hardware result `FP.fit ty {ftz} zHw` satisfy `out`. -/
theorem checkSettle_sound (ty : FTy) {ftz : Bool} {rel abs lo hi : Dy} {out : DyEst}
    (hchk : checkSettle ty.fmt ftz rel abs lo hi out = true)
    {z zHw : 𝕜} (hlo : lo.toField ≤ z) (hhi : z ≤ hi.toField)
    (hcarried : |zHw - z| ≤ rel.toField * |z| + abs.toField) :
    (0 : 𝕜) ≤ out.rel.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧
      ∃ rHw : 𝕜, FP.fit ty { ftz := ftz } (zHw : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) ∧
        out.lo.toField ≤ z ∧ z ≤ out.hi.toField ∧
        |rHw - z| ≤ out.rel.toField * |z| + out.abs.toField := by
  unfold checkSettle at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hmargin, hrel⟩, habs⟩, hweak⟩ := hchk
  have hrelK : (0 : 𝕜) ≤ rel.toField := Dy.nonneg_sound hrel
  have habsK : (0 : 𝕜) ≤ abs.toField := Dy.nonneg_sound habs
  have hszF : ((lo.abs.max hi.abs).toField : 𝕜) = max |lo.toField| |hi.toField| := by
    rw [Dy.toField_max, Dy.toField_abs, Dy.toField_abs]
  have hz : |z| ≤ ((lo.abs.max hi.abs).toField : 𝕜) := by
    rw [hszF]; exact abs_le_max_abs_abs hlo hhi
  have hmarginK : ((lo.abs.max hi.abs).toField : 𝕜) + rel.toField * (lo.abs.max hi.abs).toField + abs.toField ≤
      ty.fmt.maxFinite := by
    have hm := Dy.le_sound (𝕜 := 𝕜) hmargin
    rw [Dy.toField_add, Dy.toField_add, Dy.toField_mul, Dy.maxFinite_toField] at hm
    linarith
  have hrelSz : rel.toField * |z| ≤ rel.toField * (lo.abs.max hi.abs).toField :=
    mul_le_mul_of_nonneg_left hz hrelK
  have hzHw : |zHw| ≤ ty.fmt.maxFinite := by
    have := abs_sub_abs_le_abs_sub zHw z
    linarith
  obtain ⟨rHw, hrHw⟩ := fit_some_of_abs_le ty ftz hzHw
  have hfit := fit_exact_le ty ftz hzHw hrHw
  have htri : |rHw - z| ≤ |rHw - zHw| + |zHw - z| := abs_sub_le rHw zHw z
  have hetaPos : (0 : 𝕜) ≤ ((Dy.flushEta ty.fmt ftz).toField : 𝕜) := by
    rw [Dy.flushEta_toField]
    have : (0 : 𝕜) ≤ if ftz = true then (2 : 𝕜) ^ ty.fmt.emin else 0 := by split_ifs <;> positivity
    positivity
  simp only [DyEst.leWeaken, Bool.and_eq_true] at hweak
  obtain ⟨⟨⟨⟨⟨hoR, hoA⟩, hwR⟩, hwA⟩, hwLo⟩, hwHi⟩ := hweak
  have hRle := Dy.le_sound (𝕜 := 𝕜) hwR
  have hAle := Dy.le_sound (𝕜 := 𝕜) hwA
  have hLole := Dy.le_sound (𝕜 := 𝕜) hwLo
  have hHile := Dy.le_sound (𝕜 := 𝕜) hwHi
  rw [Dy.toField_add, Dy.toField_mul, Dy.toField_add, Dy.toField_ofInt] at hAle
  push_cast at hAle
  refine ⟨Dy.nonneg_sound hoR, Dy.nonneg_sound hoA, rHw, hrHw, ?_, ?_, ?_⟩
  · split_ifs at hLole
    · exact hLole.trans hlo
    · rw [Dy.toField_min, Dy.toField_zero] at hLole; exact hLole.trans (min_le_of_left_le hlo)
  · split_ifs at hHile
    · exact hhi.trans hHile
    · rw [Dy.toField_max, Dy.toField_zero] at hHile; exact (le_max_of_le_left hhi).trans hHile
  · have hm := mul_le_mul_of_nonneg_right hRle (abs_nonneg z)
    have hetaExtra : ((Dy.flushEta ty.fmt ftz).toField : 𝕜) ≤
        ((Dy.flushEta ty.fmt ftz).toField : 𝕜) * (2 + rel.toField) := by nlinarith
    linarith

theorem sumErrorDy_sound {left right : DyEst} {x y xHw yHw : 𝕜}
    (hlR : (0 : 𝕜) ≤ left.rel.toField) (_hlA : (0 : 𝕜) ≤ left.abs.toField)
    (hrR : (0 : 𝕜) ≤ right.rel.toField) (_hrA : (0 : 𝕜) ≤ right.abs.toField)
    (hxLo : left.lo.toField ≤ x) (hxHi : x ≤ left.hi.toField)
    (hyLo : right.lo.toField ≤ y) (hyHi : y ≤ right.hi.toField)
    (hxE : |xHw - x| ≤ left.rel.toField * |x| + left.abs.toField)
    (hyE : |yHw - y| ≤ right.rel.toField * |y| + right.abs.toField) :
    |(xHw + yHw) - (x + y)| ≤ (sumErrorDy left right).1.toField * |x + y| + (sumErrorDy left right).2.toField := by
  have hxs := DyEst.abs_le_size hxLo hxHi
  have hys := DyEst.abs_le_size hyLo hyHi
  have hbase := abs_add_sub_add_le x y xHw yHw
  unfold sumErrorDy
  split_ifs with hsign hzeroR hzeroL
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at hsign
    have hprod : 0 ≤ x * y := by
      rcases hsign with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact mul_nonneg (le_trans (by simpa using Dy.le_sound (𝕜 := 𝕜) hl) hxLo)
          (le_trans (by simpa using Dy.le_sound (𝕜 := 𝕜) hr) hyLo)
      · exact mul_nonneg_of_nonpos_of_nonpos (le_trans hxHi (by simpa using Dy.le_sound (𝕜 := 𝕜) hl))
          (le_trans hyHi (by simpa using Dy.le_sound (𝕜 := 𝕜) hr))
    rw [Dy.toField_max, Dy.toField_add]
    exact abs_add_sub_add_le_rel_of_sameSign hprod hxE hyE
  · simp only [Bool.and_eq_true, beq_iff_eq] at hzeroR
    have hy0 : y = 0 := le_antisymm (by simpa [Dy.toField, hzeroR.2] using hyHi)
      (by simpa [Dy.toField, hzeroR.1] using hyLo)
    subst hy0
    rw [Dy.toField_add]
    simp only [abs_zero, mul_zero, zero_add, add_zero, sub_zero] at hyE hbase ⊢
    linarith
  · simp only [Bool.and_eq_true, beq_iff_eq] at hzeroL
    have hx0 : x = 0 := le_antisymm (by simpa [Dy.toField, hzeroL.2] using hxHi)
      (by simpa [Dy.toField, hzeroL.1] using hxLo)
    subst hx0
    rw [Dy.toField_add]
    simp only [abs_zero, mul_zero, zero_add, sub_zero] at hxE hbase ⊢
    linarith
  · rw [Dy.toField_zero, zero_mul, zero_add, Dy.toField_add, Dy.toField_add, Dy.toField_add,
        Dy.toField_mul, Dy.toField_mul]
    have h1 := mul_le_mul_of_nonneg_left hxs hlR
    have h2 := mul_le_mul_of_nonneg_left hys hrR
    linarith

private theorem mul_mem_corners {a b c d x y : 𝕜} (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hline : ∀ k p q t : 𝕜, p ≤ t → t ≤ q → min (k * p) (k * q) ≤ k * t ∧ k * t ≤ max (k * p) (k * q) := by
    intro k p q t hp hq
    rcases le_total 0 k with hk | hk
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hp hk),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hq hk)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hq hk),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hp hk)⟩
  obtain ⟨h1, h2⟩ := hline y a b x hax hxb
  obtain ⟨h3, h4⟩ := hline a c d y hcy hyd
  obtain ⟨h5, h6⟩ := hline b c d y hcy hyd
  rw [mul_comm y a, mul_comm y b, mul_comm y x] at h1 h2
  exact ⟨(min_le_min h3 h5).trans h1, h2.trans (max_le_max h4 h6)⟩

theorem squareRangeDy_sound {e : DyEst} {x : 𝕜} (hlo : e.lo.toField ≤ x) (hhi : x ≤ e.hi.toField) :
    (squareRangeDy e).1.toField ≤ x * x ∧ x * x ≤ (squareRangeDy e).2.toField := by
  unfold squareRangeDy
  split_ifs with hpos hneg
  · have h0 : (0 : 𝕜) ≤ e.lo.toField := by simpa using Dy.le_sound (𝕜 := 𝕜) hpos
    rw [Dy.toField_mul, Dy.toField_mul]
    exact ⟨mul_le_mul hlo hlo h0 (h0.trans hlo), mul_le_mul hhi hhi (h0.trans hlo) (h0.trans (hlo.trans hhi))⟩
  · have h0 : (e.hi.toField : 𝕜) ≤ 0 := by simpa using Dy.le_sound (𝕜 := 𝕜) hneg
    rw [Dy.toField_mul, Dy.toField_mul]
    constructor
    · nlinarith
    · nlinarith
  · rw [Dy.toField_zero, Dy.toField_max, Dy.toField_mul, Dy.toField_mul]
    refine ⟨mul_self_nonneg x, ?_⟩
    rcases le_total 0 x with hx | hx
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

theorem abs_min_sub_min_le (x y x' y' : 𝕜) :
    |min x' y' - min x y| ≤ max |x' - x| |y' - y| := by
  rw [abs_le]
  have hx := abs_le.mp (le_max_left |x' - x| |y' - y|)
  have hy := abs_le.mp (le_max_right |x' - x| |y' - y|)
  constructor
  · have h1 : min x y - max |x' - x| |y' - y| ≤ x' := by have := min_le_left x y; linarith
    have h2 : min x y - max |x' - x| |y' - y| ≤ y' := by have := min_le_right x y; linarith
    have := le_min h1 h2; linarith
  · rcases le_total x y with h | h
    · rw [min_eq_left h]; have := min_le_left x' y'; linarith
    · rw [min_eq_right h]; have := min_le_right x' y'; linarith

theorem abs_max_sub_max_le (x y x' y' : 𝕜) :
    |max x' y' - max x y| ≤ max |x' - x| |y' - y| := by
  rw [abs_le]
  have hx := abs_le.mp (le_max_left |x' - x| |y' - y|)
  have hy := abs_le.mp (le_max_right |x' - x| |y' - y|)
  constructor
  · rcases le_total x y with h | h
    · rw [max_eq_right h]; have := le_max_right x' y'; linarith
    · rw [max_eq_left h]; have := le_max_left x' y'; linarith
  · have h1 : x' ≤ max x y + max |x' - x| |y' - y| := by have := le_max_left x y; linarith
    have h2 : y' ≤ max x y + max |x' - x| |y' - y| := by have := le_max_right x y; linarith
    have := max_le h1 h2; linarith

theorem extReal_min_coe (x y : 𝕜) :
    min (x : ExtReal 𝕜) (y : ExtReal 𝕜) = ((min x y : 𝕜) : ExtReal 𝕜) := by
  change min (WithTop.some (WithBot.some x)) (WithTop.some (WithBot.some y)) =
    WithTop.some (WithBot.some (min x y))
  rw [← WithTop.coe_min, ← WithBot.coe_min]

theorem extReal_max_coe (x y : 𝕜) :
    max (x : ExtReal 𝕜) (y : ExtReal 𝕜) = ((max x y : 𝕜) : ExtReal 𝕜) := by
  change max (WithTop.some (WithBot.some x)) (WithTop.some (WithBot.some y)) =
    WithTop.some (WithBot.some (max x y))
  rw [← WithTop.coe_max, ← WithBot.coe_max]

theorem propagateArithDy_sound {op : FBin} {square : Bool} {left right : DyEst} {rel abs lo hi : Dy}
    (hp : propagateArithDy op square left right = some (rel, abs, lo, hi))
    {x y xHw yHw : 𝕜}
    (hlR : (0 : 𝕜) ≤ left.rel.toField) (hlA : (0 : 𝕜) ≤ left.abs.toField)
    (hrR : (0 : 𝕜) ≤ right.rel.toField) (hrA : (0 : 𝕜) ≤ right.abs.toField)
    (hxLo : left.lo.toField ≤ x) (hxHi : x ≤ left.hi.toField)
    (hyLo : right.lo.toField ≤ y) (hyHi : y ≤ right.hi.toField)
    (hxE : |xHw - x| ≤ left.rel.toField * |x| + left.abs.toField)
    (hyE : |yHw - y| ≤ right.rel.toField * |y| + right.abs.toField)
    (hsq : square = true → left = right ∧ x = y) :
    ∃ z zHw : 𝕜, FP.bin op (x : ExtReal 𝕜) (y : ExtReal 𝕜) = some (z : ExtReal 𝕜) ∧
      FP.bin op (xHw : ExtReal 𝕜) (yHw : ExtReal 𝕜) = some (zHw : ExtReal 𝕜) ∧
      lo.toField ≤ z ∧ z ≤ hi.toField ∧ |zHw - z| ≤ rel.toField * |z| + abs.toField := by
  cases op <;> simp only [propagateArithDy, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hp
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    refine ⟨x + y, xHw + yHw, rfl, rfl,
      by rw [Dy.toField_add]; linarith, by rw [Dy.toField_add]; linarith,
      sumErrorDy_sound hlR hlA hrR hrA hxLo hxHi hyLo hyHi hxE hyE⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    have hnegE : |-yHw - -y| ≤ right.neg.rel.toField * |-y| + right.neg.abs.toField := by
      simp only [DyEst.neg]; rw [abs_neg_sub_neg, abs_neg]; exact hyE
    have hsum := sumErrorDy_sound (right := right.neg) (y := -y) (yHw := -yHw) hlR hlA hrR hrA
      hxLo hxHi (by simp [DyEst.neg, Dy.toField_neg]; linarith)
      (by simp [DyEst.neg, Dy.toField_neg]; linarith) hxE hnegE
    simp only [← sub_eq_add_neg] at hsum
    exact ⟨x - y, xHw - yHw, rfl, rfl,
      by rw [Dy.toField_sub]; linarith, by rw [Dy.toField_sub]; linarith, hsum⟩
  · obtain ⟨rfl, rfl, hloEq, hhiEq⟩ := hp
    have hx := DyEst.abs_le_size hxLo hxHi
    have hy := DyEst.abs_le_size hyLo hyHi
    have hrange : lo.toField ≤ x * y ∧ x * y ≤ hi.toField := by
      cases hs : square
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hloEq hhiEq
        subst hloEq hhiEq
        simp only [Dy.toField_min, Dy.toField_max, Dy.toField_mul]
        exact mul_mem_corners hxLo hxHi hyLo hyHi
      · simp only [hs, ↓reduceIte] at hloEq hhiEq
        subst hloEq hhiEq
        obtain ⟨rfl, rfl⟩ := hsq hs
        exact squareRangeDy_sound hxLo hxHi
    refine ⟨x * y, xHw * yHw, rfl, rfl, hrange.1, hrange.2, ?_⟩
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one]
    have hbase := abs_mul_sub_mul_le x y xHw yHw
    set ex := |xHw - x|
    set ey := |yHw - y|
    have hex : 0 ≤ ex := abs_nonneg _
    have hey : 0 ≤ ey := abs_nonneg _
    have hX := abs_nonneg x
    have hY := abs_nonneg y
    have h1 : |y| * ex ≤ |y| * (left.rel.toField * |x| + left.abs.toField) := mul_le_mul_of_nonneg_left hxE hY
    have h2 : |x| * ey ≤ |x| * (right.rel.toField * |y| + right.abs.toField) := mul_le_mul_of_nonneg_left hyE hX
    have h3 : ex * ey ≤ (left.rel.toField * |x| + left.abs.toField) * (right.rel.toField * |y| + right.abs.toField) :=
      mul_le_mul hxE hyE hey (by positivity)
    have h4 : left.abs.toField * |y| * (1 + right.rel.toField) ≤
        left.abs.toField * right.size.toField * (1 + right.rel.toField) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hlA) (by positivity)
    have h5 : right.abs.toField * |x| * (1 + left.rel.toField) ≤
        right.abs.toField * left.size.toField * (1 + left.rel.toField) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hrA) (by positivity)
    rw [abs_mul]
    nlinarith
  · -- min
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    have hx := DyEst.abs_le_size hxLo hxHi
    have hy := DyEst.abs_le_size hyLo hyHi
    refine ⟨min x y, min xHw yHw,
      by simp only [FP.bin, extReal_min_coe], by simp only [FP.bin, extReal_min_coe],
      by rw [Dy.toField_min]; exact le_min ((min_le_left _ _).trans hxLo) ((min_le_right _ _).trans hyLo),
      by rw [Dy.toField_min]; exact le_min ((min_le_left _ _).trans hxHi) ((min_le_right _ _).trans hyHi), ?_⟩
    simp only [Dy.toField_zero, zero_mul, zero_add, Dy.toField_max, Dy.toField_add, Dy.toField_mul]
    have h1 : |xHw - x| ≤ left.rel.toField * left.size.toField + left.abs.toField := by
      have := mul_le_mul_of_nonneg_left hx hlR; linarith
    have h2 : |yHw - y| ≤ right.rel.toField * right.size.toField + right.abs.toField := by
      have := mul_le_mul_of_nonneg_left hy hrR; linarith
    exact (abs_min_sub_min_le x y xHw yHw).trans (max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _)))
  · -- max
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    have hx := DyEst.abs_le_size hxLo hxHi
    have hy := DyEst.abs_le_size hyLo hyHi
    refine ⟨max x y, max xHw yHw,
      by simp only [FP.bin, extReal_max_coe], by simp only [FP.bin, extReal_max_coe],
      by rw [Dy.toField_max]; exact max_le (hxLo.trans (le_max_left _ _)) (hyLo.trans (le_max_right _ _)),
      by rw [Dy.toField_max]; exact max_le (hxHi.trans (le_max_left _ _)) (hyHi.trans (le_max_right _ _)), ?_⟩
    simp only [Dy.toField_zero, zero_mul, zero_add, Dy.toField_max, Dy.toField_add, Dy.toField_mul]
    have h1 : |xHw - x| ≤ left.rel.toField * left.size.toField + left.abs.toField := by
      have := mul_le_mul_of_nonneg_left hx hlR; linarith
    have h2 : |yHw - y| ≤ right.rel.toField * right.size.toField + right.abs.toField := by
      have := mul_le_mul_of_nonneg_left hy hrR; linarith
    exact (abs_max_sub_max_le x y xHw yHw).trans (max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _)))

/-! ## 3. Top-Level Replay Rules (O(1) Typechecking per DAG Node) -/

/-- Rule: constant `z` read in format `F`. -/
theorem rule_const {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {z : ℤ} {out : DyEst}
    (hchk : checkConst F z out = true) :
    out.Holds unspecified env M0 F (.const z) := by
  unfold checkConst at hchk
  cases hd : decodeDy F z with
  | none => simp [hd] at hchk
  | some d =>
    simp only [hd] at hchk
    apply DyEst.weaken_sound hchk
    refine ⟨by simp, by simp, fun vExact hv => ?_⟩
    simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hv
    subst hv
    exact ⟨d.toField, d.toField, .int z, rfl, decodeDy_sound hd, decodeDy_sound hd,
      le_rfl, le_rfl, by simp⟩

/-- Rule: leaf float read element `s ∈ readElements r` of `r ∈ reads`. -/
theorem rule_leafRead {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads env M0)
    {r : ReadSummary} (hr : r ∈ reads)
    {s : SymTerm} (hs : s ∈ readElements r)
    {F : FloatFormat} {ρ : InputRange} (hρ : S.inputRange F r.view = some ρ)
    (hfin : ρ.negInf = false) (hnoR : s.noRounding = true)
    {out : DyEst} (hchk : checkLeafRange ρ.lo ρ.hi out = true) :
    out.Holds unspecified env M0 F s := by
  simp only [checkLeafRange, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vExact hv => ?_⟩
  rw [exactVal_of_noRounding hnoR] at hv
  rcases hreads.1 r hr s hs F ρ hρ vExact hv with ⟨hinf, _⟩ | ⟨x, hof, hxLo, hxHi⟩
  · simp [hfin] at hinf
  · refine ⟨x, x, vExact, by rw [hwVal_eq_evalVal unspecified env M0 s hnoR, hv], hof, hof,
      (Dy.leRat_sound hLo).trans hxLo, hxHi.trans (Dy.ratLe_sound hHi), ?_⟩
    rw [sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg x)) (Dy.nonneg_sound hA)

/-- Rule: float `.param off wd` leaf from `ParamsWithin`. -/
theorem rule_leafParam {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env M0)
    {off : Nat} {wd : Width} {F : FloatFormat} {lo hi : ℚ}
    (hp : S.paramRange off wd F = some (lo, hi))
    {out : DyEst} (hchk : checkLeafRange lo hi out = true) :
    out.Holds unspecified env M0 F (.var (.param off wd)) := by
  simp only [checkLeafRange, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vExact hv => ?_⟩
  rw [exactVal_of_noRounding rfl] at hv
  obtain ⟨x, hof, hxLo, hxHi⟩ := hparams.1 off wd F lo hi hp vExact hv
  refine ⟨x, x, vExact, by simpa [SymTerm.hwVal, SymTerm.evalVal] using hv, hof, hof,
    (Dy.leRat_sound hLo).trans hxLo, hxHi.trans (Dy.ratLe_sound hHi), ?_⟩
  rw [sub_self, abs_zero]
  exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg x)) (Dy.nonneg_sound hA)

private theorem checkFit_out_nonneg {F : FloatFormat} {ftz : Bool} {rel abs lo hi : Dy} {out : DyEst}
    (hchk : checkFit F ftz rel abs lo hi out = true) :
    (0 : 𝕜) ≤ out.rel.toField ∧ (0 : 𝕜) ≤ out.abs.toField := by
  unfold checkFit at hchk
  split_ifs at hchk
  · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
    exact ⟨Dy.nonneg_sound hchk.1.1.1.1.1, Dy.nonneg_sound hchk.1.1.1.1.2⟩
  · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
    exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2⟩

private theorem checkMagFit_out_nonneg {F : FloatFormat} {ftz : Bool} {mOp aOp magHi : Dy} {out : MagDyEst}
    (hchk : checkMagFit F ftz mOp aOp magHi out = true) :
    (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField := by
  unfold checkMagFit at hchk
  simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
  exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2, Dy.nonneg_sound hchk.2.1.1.1.2⟩

private theorem mem_readElements_of_word {r : ReadSummary} {x : SymTerm} (hx : x ∈ readWords r) (hi : Bool) :
    SymTerm.app1 (if hi then .hi .b32 else .lo .b32) x ∈ readElements r := by
  have h1 : r.span ≠ 1 := by intro h; simp [readWords, h] at hx
  have h64 : ¬ (r.span = 2 ∧ r.width = .w64) := by rintro ⟨h2, hw⟩; simp [readWords, h2, hw] at hx
  simp only [readElements, h1, h64, ↓reduceIte, List.mem_flatMap]
  exact ⟨x, hx, by cases hi <;> simp⟩

/-- Rule: bf16 word low-half widening `x << 16` read as f32. -/
theorem rule_widenShl {S : KernelNumericsSummary} {w : WriteSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithin w env M0)
    {r : ReadSummary} (hr : r ∈ w.ptxReads)
    {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hfin : ρ.negInf = false) (hnoR : x.noRounding = true)
    (bas : Basic) {out : DyEst} (hchk : checkLeafRange ρ.lo ρ.hi out = true) :
    out.Holds unspecified env M0 .fp32 (.app2 (.shl ⟨bas, .w32⟩) x (.const 16)) := by
  simp only [checkLeafRange, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  have hnoRt : (SymTerm.app2 (.shl ⟨bas, .w32⟩) x (.const 16)).noRounding = true := by
    simp [SymTerm.noRounding, Fn2.rounds, hnoR]
  have hsMem : SymTerm.app1 (.lo .b32) x ∈ readElements r := mem_readElements_of_word hx false
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vExact hv => ?_⟩
  rw [exactVal_of_noRounding hnoRt] at hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
  obtain ⟨vx, hvx, _, rfl, hshl⟩ := hv
  have hword := hreads.2.2.1 r hr x hx .bf16 ρ hρ vx hvx
  obtain ⟨u, hu, hofEq⟩ := widen_shl env M0 bas hword hshl
  have hloEval : (SymTerm.app1 (.lo .b32) x).evalVal env M0 = some u := by
    simp [SymTerm.evalVal, hvx, hu]
  rcases hreads.1 r hr (.app1 (.lo .b32) x) hsMem .bf16 ρ hρ u hloEval with ⟨hinf, _⟩ | ⟨val, hof, hvLo, hvHi⟩
  · simp [hfin] at hinf
  · rw [hof] at hofEq
    refine ⟨val, val, vExact, ?_, hofEq, hofEq,
      (Dy.leRat_sound hLo).trans hvLo, hvHi.trans (Dy.ratLe_sound hHi), ?_⟩
    · rw [hwVal_eq_evalVal unspecified env M0 _ hnoRt]
      simp [SymTerm.evalVal, hvx, hshl]
    · rw [sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg val)) (Dy.nonneg_sound hA)

/-- Rule: bf16 word high-half widening `x & 0xFFFF0000` read as f32. -/
theorem rule_widenAnd {S : KernelNumericsSummary} {w : WriteSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithin w env M0)
    {r : ReadSummary} (hr : r ∈ w.ptxReads)
    {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hfin : ρ.negInf = false) (hnoR : x.noRounding = true)
    (bas : Basic) {out : DyEst} (hchk : checkLeafRange ρ.lo ρ.hi out = true) :
    out.Holds unspecified env M0 .fp32 (.app2 (.ibin .and ⟨bas, .w32⟩) x (.const 0xFFFF0000)) := by
  simp only [checkLeafRange, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  have hnoRt : (SymTerm.app2 (.ibin .and ⟨bas, .w32⟩) x (.const 0xFFFF0000)).noRounding = true := by
    simp [SymTerm.noRounding, Fn2.rounds, hnoR]
  have hsMem : SymTerm.app1 (.hi .b32) x ∈ readElements r := mem_readElements_of_word hx true
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vExact hv => ?_⟩
  rw [exactVal_of_noRounding hnoRt] at hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
  obtain ⟨vx, hvx, _, rfl, hand⟩ := hv
  have hword := hreads.2.2.1 r hr x hx .bf16 ρ hρ vx hvx
  obtain ⟨u, hu, hofEq⟩ := widen_and env M0 bas hword hand
  have hhiEval : (SymTerm.app1 (.hi .b32) x).evalVal env M0 = some u := by
    simp [SymTerm.evalVal, hvx, hu]
  rcases hreads.1 r hr (.app1 (.hi .b32) x) hsMem .bf16 ρ hρ u hhiEval with ⟨hinf, _⟩ | ⟨val, hof, hvLo, hvHi⟩
  · simp [hfin] at hinf
  · rw [hof] at hofEq
    refine ⟨val, val, vExact, ?_, hofEq, hofEq,
      (Dy.leRat_sound hLo).trans hvLo, hvHi.trans (Dy.ratLe_sound hHi), ?_⟩
    · rw [hwVal_eq_evalVal unspecified env M0 _ hnoRt]
      simp [SymTerm.evalVal, hvx, hand]
    · rw [sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg val)) (Dy.nonneg_sound hA)

/-- Rule: binary scalar float arithmetic (`add`, `sub`, `mul`, with `.ftz` and optional `square`). -/
theorem rule_fbinArith {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : FBin} {m : FMods} {ty : FTy} {a b : SymTerm} {ea eb out : DyEst}
    (hty : ty.packed = false) (hrnd : m.rnd = none) (hsat : m.sat = false)
    (_happrox : m.approx = false) (_hfull : m.full = false)
    (hnm : readsMath (.app2 (.fbin op m ty) a b) = false)
    {square : Bool} (hsq : square = true → ea = eb ∧ a = b)
    (hchk : checkFbinArith ty.fmt op m.ftz square ea eb out = true)
    (ha : ea.Holds unspecified env M0 ty.fmt a) (hb : eb.Holds unspecified env M0 ty.fmt b) :
    out.Holds unspecified env M0 ty.fmt (.app2 (.fbin op m ty) a b) := by
  unfold checkFbinArith at hchk
  cases hp : propagateArithDy op square (ea.flush ty.fmt m.ftz) (eb.flush ty.fmt m.ftz) with
  | none => simp [hp] at hchk
  | some q =>
    obtain ⟨rel, abs, lo, hi⟩ := q
    simp only [hp] at hchk
    have hfixed : op.fixed m = true := by
      cases op <;> simp [propagateArithDy] at hp <;> simp [FBin.fixed]
    have hCheckOut : (0 : 𝕜) ≤ out.rel.toField ∧ (0 : 𝕜) ≤ out.abs.toField := by
      unfold checkFit at hchk
      split_ifs at hchk
      · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
        exact ⟨Dy.nonneg_sound hchk.1.1.1.1.1, Dy.nonneg_sound hchk.1.1.1.1.2⟩
      · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
        exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2⟩
    refine ⟨hCheckOut.1, hCheckOut.2, fun vExact hv => ?_⟩
    obtain ⟨va, vb, hva, hvb, hf⟩ := exactVal_app2_some hnm hv
    obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
    obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
    obtain ⟨hfxR, hfxA, hfxLo, hfxHi, hfxE⟩ := DyEst.flush_sound ty.fmt m.ftz ha.1 ha.2.1 hxLo hxHi hxE
    obtain ⟨hfyR, hfyA, hfyLo, hfyHi, hfyE⟩ := DyEst.flush_sound ty.fmt m.ftz hb.1 hb.2.1 hyLo hyHi hyE
    have hsq' : square = true → ea.flush ty.fmt m.ftz = eb.flush ty.fmt m.ftz ∧ x = y := by
      intro hs
      obtain ⟨hE, hT⟩ := hsq hs
      subst hE hT
      have : va = vb := Option.some.inj (hva.symm.trans hvb)
      subst this
      have : (x : ExtReal 𝕜) = (y : ExtReal 𝕜) := Option.some.inj (hxv.symm.trans hyv)
      exact ⟨rfl, ExtReal.coe_injective this⟩
    obtain ⟨z, zHw, hz, hzHw, hzLo, hzHi, hzE⟩ :=
      propagateArithDy_sound hp hfxR hfxA hfyR hfyA hfxLo hfxHi hfyLo hfyHi hfxE hfyE hsq'
    obtain ⟨_, _, rHw, hrHw, hrLo, hrHi, hrE⟩ := checkFit_sound ty hchk hzLo hzHi hzE
    rw [evalVal_fbin_exact env M0 op m hsat ty va vb, exactLanes_scalar _ _ hty,
        elem_of_ofVal hty hxv, elem_of_ofVal hty hyv] at hf
    simp only [Option.bind_some, hz, Option.map_some, Option.some.injEq] at hf
    subst hf
    refine ⟨z, rHw, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hrLo, hrHi, hrE⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, hfixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, Option.bind_eq_bind, Option.pure_def,
      Option.map_some, Option.bind_some, flushIn_coe, hzHw, hsat, Bool.false_eq_true, ↓reduceIte,
      hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]

/-- Rule: fused multiply-add `fma.rn{.ftz}` (`app3 (.ffma m ty) a b c`). -/
theorem rule_ffma {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {ty : FTy} {a b c : SymTerm} {ea eb ec out : DyEst}
    (hty : ty.packed = false) (hrnd : m.rnd = none) (hsat : m.sat = false)
    (hnm : readsMath (.app3 (.ffma m ty) a b c) = false)
    {square : Bool} (hsq : square = true → ea = eb ∧ a = b)
    (hchk : checkFfma ty.fmt m.ftz square ea eb ec out = true)
    (ha : ea.Holds unspecified env M0 ty.fmt a) (hb : eb.Holds unspecified env M0 ty.fmt b)
    (hc : ec.Holds unspecified env M0 ty.fmt c) :
    out.Holds unspecified env M0 ty.fmt (.app3 (.ffma m ty) a b c) := by
  unfold checkFfma at hchk
  cases hp : propagateArithDy .mul square (ea.flush ty.fmt m.ftz) (eb.flush ty.fmt m.ftz) with
  | none => simp [hp] at hchk
  | some p =>
    obtain ⟨relP, absP, loP, hiP⟩ := p
    simp only [hp] at hchk
    cases hq : propagateArithDy .add false ⟨relP, absP, loP, hiP⟩ (ec.flush ty.fmt m.ftz) with
    | none => simp [hq] at hchk
    | some q =>
      obtain ⟨rel, abs, lo, hi⟩ := q
      simp only [hq] at hchk
      have hCheckOut : (0 : 𝕜) ≤ out.rel.toField ∧ (0 : 𝕜) ≤ out.abs.toField := by
        unfold checkFit at hchk
        split_ifs at hchk
        · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
          exact ⟨Dy.nonneg_sound hchk.1.1.1.1.1, Dy.nonneg_sound hchk.1.1.1.1.2⟩
        · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
          exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2⟩
      refine ⟨hCheckOut.1, hCheckOut.2, fun vExact hv => ?_⟩
      obtain ⟨va, vb, vc, hva, hvb, hvc, hf⟩ := exactVal_ffma_some hnm hv
      obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
      obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
      obtain ⟨w, wHw, vcHw, hcHw, hwv, hwvHw, hwLo, hwHi, hwE⟩ := hc.2.2 vc hvc
      obtain ⟨hfxR, hfxA, hfxLo, hfxHi, hfxE⟩ := DyEst.flush_sound ty.fmt m.ftz ha.1 ha.2.1 hxLo hxHi hxE
      obtain ⟨hfyR, hfyA, hfyLo, hfyHi, hfyE⟩ := DyEst.flush_sound ty.fmt m.ftz hb.1 hb.2.1 hyLo hyHi hyE
      obtain ⟨hfwR, hfwA, hfwLo, hfwHi, hfwE⟩ := DyEst.flush_sound ty.fmt m.ftz hc.1 hc.2.1 hwLo hwHi hwE
      have hsq' : square = true → ea.flush ty.fmt m.ftz = eb.flush ty.fmt m.ftz ∧ x = y := by
        intro hs
        obtain ⟨hE, hT⟩ := hsq hs
        subst hE hT
        have : va = vb := Option.some.inj (hva.symm.trans hvb)
        subst this
        have : (x : ExtReal 𝕜) = (y : ExtReal 𝕜) := Option.some.inj (hxv.symm.trans hyv)
        exact ⟨rfl, ExtReal.coe_injective this⟩
      obtain ⟨pv, pHw, hpv, hpvHw, hpLo, hpHi, hpE⟩ :=
        propagateArithDy_sound hp hfxR hfxA hfyR hfyA hfxLo hfxHi hfyLo hfyHi hfxE hfyE hsq'
      have hpNonneg : (0 : 𝕜) ≤ relP.toField ∧ (0 : 𝕜) ≤ absP.toField := by
        simp only [propagateArithDy, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl, _, _⟩ := hp
        have hls := le_trans (abs_nonneg x) (DyEst.abs_le_size hfxLo hfxHi)
        have hrs := le_trans (abs_nonneg y) (DyEst.abs_le_size hfyLo hfyHi)
        constructor <;> (simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one]; positivity)
      obtain ⟨z, zHw, hz, hzHw, hzLo, hzHi, hzE⟩ :=
        propagateArithDy_sound hq hpNonneg.1 hpNonneg.2 hfwR hfwA hpLo hpHi hfwLo hfwHi hpE hfwE (by simp)
      obtain ⟨_, _, rHw, hrHw, hrLo, hrHi, hrE⟩ := checkFit_sound ty hchk hzLo hzHi hzE
      have hfma : FP.fma (x : ExtReal 𝕜) y w = some (z : ExtReal 𝕜) := by
        change (FP.bin .mul (x : ExtReal 𝕜) y).bind (FP.bin .add · w) = _
        rw [hpv]; exact hz
      have hfmaHw : FP.fma ((flushVal ty.fmt m.ftz xHw : 𝕜) : ExtReal 𝕜) ((flushVal ty.fmt m.ftz yHw : 𝕜) : ExtReal 𝕜)
          ((flushVal ty.fmt m.ftz wHw : 𝕜) : ExtReal 𝕜) = some (zHw : ExtReal 𝕜) := by
        unfold FP.fma
        have hmul : FP.mul ((flushVal ty.fmt m.ftz xHw : 𝕜) : ExtReal 𝕜)
            ((flushVal ty.fmt m.ftz yHw : 𝕜) : ExtReal 𝕜) = some (pHw : ExtReal 𝕜) := hpvHw
        rw [hmul, Option.bind_some]
        exact hzHw
      rw [evalVal_ffma_exact m hsat ty va vb vc, exactLanes_scalar _ _ hty,
          elem_of_ofVal hty hxv, elem_of_ofVal hty hyv, elem_of_ofVal hty hwv] at hf
      simp only [Option.bind_some, hfma, Option.map_some, Option.some.injEq] at hf
      subst hf
      refine ⟨z, rHw, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hrLo, hrHi, hrE⟩
      simp only [SymTerm.hwVal, haHw, hbHw, hcHw, Option.bind_eq_bind, Option.bind_some]
      apply fn3_hwEvalWithInf_of_some
      simp only [Fn3.hwEval, hwLanes_scalar _ _ _ hty,
        elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, elem_of_ofVal hty hwvHw,
        Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some, flushIn_coe,
        hfmaHw, hsat, Bool.false_eq_true, ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]

/-- Rule: unary `neg` / `abs`. -/
theorem rule_fun1Basic {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : FUn} {m : FMods} {ty : FTy} {a : SymTerm} {ea out : DyEst}
    (hty : ty.packed = false) (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    (_happrox : m.approx = false)
    (hnm : readsMath (.app1 (.fun1 op m ty) a) = false)
    (hchk : checkFun1Basic ty.fmt op m.ftz ea out = true)
    (ha : ea.Holds unspecified env M0 ty.fmt a) :
    out.Holds unspecified env M0 ty.fmt (.app1 (.fun1 op m ty) a) := by
  unfold checkFun1Basic at hchk
  cases op <;> simp only [reduceCtorEq] at hchk
  · -- neg
    have hCheckOut := checkFit_out_nonneg (𝕜 := 𝕜) hchk
    refine ⟨hCheckOut.1, hCheckOut.2, fun vExact hv => ?_⟩
    obtain ⟨va, hva, hf⟩ := exactVal_app1_some hnm hv
    obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
    obtain ⟨_, _, hfxLo, hfxHi, hfxE⟩ := DyEst.flush_sound ty.fmt m.ftz ha.1 ha.2.1 hxLo hxHi hxE
    have hnegE : |(-flushVal ty.fmt m.ftz xHw) - (-x)| ≤
        (ea.flush ty.fmt m.ftz).rel.toField * |-x| + (ea.flush ty.fmt m.ftz).abs.toField := by
      rw [abs_neg_sub_neg, abs_neg]; exact hfxE
    obtain ⟨_, _, rHw, hrHw, hrLo, hrHi, hrE⟩ := checkFit_sound ty hchk
      (by rw [Dy.toField_neg]; linarith) (by rw [Dy.toField_neg]; linarith) hnegE
    rw [evalVal_fun1_exact M0 .neg m ty va, exactLanes_scalar _ _ hty, elem_of_ofVal hty hxv] at hf
    simp only [Option.bind_some, FP.un, FP.neg, Option.map_some, Option.some.injEq] at hf
    subst hf
    refine ⟨-x, rHw, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hrLo, hrHi, hrE⟩
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    apply fn1_hwEvalWithInf_of_some
    simp only [Fn1.hwEval, FUn.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, Option.bind_eq_bind, Option.bind_some,
      flushIn_coe, FP.un, FP.neg, hwFit_eq_ftz_nearest ty hrnd, hrHw, Option.map_some]
  · -- abs
    have hCheckOut := checkFit_out_nonneg (𝕜 := 𝕜) hchk
    refine ⟨hCheckOut.1, hCheckOut.2, fun vExact hv => ?_⟩
    obtain ⟨va, hva, hf⟩ := exactVal_app1_some hnm hv
    obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
    obtain ⟨_, _, hfxLo, hfxHi, hfxE⟩ := DyEst.flush_sound ty.fmt m.ftz ha.1 ha.2.1 hxLo hxHi hxE
    obtain ⟨hmagLo, hmagHi⟩ := DyEst.abs_mem_magBounds hfxLo hfxHi
    have habsE : |(|flushVal ty.fmt m.ftz xHw| - |x|)| ≤
        (ea.flush ty.fmt m.ftz).rel.toField * |(|x|)| + (ea.flush ty.fmt m.ftz).abs.toField := by
      rw [abs_abs]; exact (abs_abs_sub_abs_le' x _).trans hfxE
    obtain ⟨_, _, rHw, hrHw, hrLo, hrHi, hrE⟩ := checkFit_sound ty hchk hmagLo hmagHi habsE
    rw [evalVal_fun1_exact M0 .abs m ty va, exactLanes_scalar _ _ hty, elem_of_ofVal hty hxv] at hf
    simp only [Option.bind_some, FP.un, Option.map_some, Option.some.injEq] at hf
    subst hf
    refine ⟨|x|, rHw, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hrLo, hrHi, hrE⟩
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    apply fn1_hwEvalWithInf_of_some
    simp only [Fn1.hwEval, FUn.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, Option.bind_eq_bind, Option.bind_some,
      flushIn_coe, FP.un, hwFit_eq_ftz_nearest ty hrnd, hrHw, Option.map_some]

/-- Rule: scalar float-to-float `cvt`. -/
theorem rule_cvtFloat {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {ty src : FTy} {a : SymTerm} {ea out : DyEst}
    (hm : m = {} ∨ m = { rnd := some .rn }) (hty : ty.packed = false) (hsrc : src.packed = false)
    (hchk : checkCvtFloat ty.fmt ea out = true)
    (ha : ea.Holds unspecified env M0 src.fmt a) :
    out.Holds unspecified env M0 ty.fmt (.app1 (.cvtData none m (.flt ty) (.flt src) ty.width src.width) a) := by
  unfold checkCvtFloat at hchk
  have hCheckOut : (0 : 𝕜) ≤ out.rel.toField ∧ (0 : 𝕜) ≤ out.abs.toField := by
    unfold checkFit at hchk
    split_ifs at hchk
    · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
      exact ⟨Dy.nonneg_sound hchk.1.1.1.1.1, Dy.nonneg_sound hchk.1.1.1.1.2⟩
    · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
      exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2, fun vExact hv => ?_⟩
  obtain ⟨va, hva, hf⟩ := exactVal_app1_some rfl hv
  obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
  obtain ⟨_, _, rHw, hrHw, hrLo, hrHi, hrE⟩ := checkFit_sound ty hchk hxLo hxHi hxE
  have hExact : Fn1.evalVal M0 (.cvtData none m (.flt ty) (.flt src) ty.width src.width) va =
      some (.num ty.fmt (x : ExtReal 𝕜)) := by
    rcases hm with rfl | rfl
    · rw [PtxSem.Symbolic.Fn1.evalVal_cvtData_flt M0 {} rfl rfl rfl ty src hty hsrc rfl rfl va]
      simp [FP.scalar, hsrc, hxv]
    · rw [evalVal_cvtData_rn, PtxSem.Symbolic.Fn1.evalVal_cvtData_flt M0 {} rfl rfl rfl ty src hty hsrc rfl rfl va]
      simp [FP.scalar, hsrc, hxv]
  rw [hExact, Option.some.injEq] at hf; subst hf
  have hHw : hwCvtToFloat none m ty (.flt src) ty.width src.width vaHw =
      some (.num ty.fmt (rHw : ExtReal 𝕜)) := by
    rcases hm with rfl | rfl
    · rw [hwCvtToFloat_scalar ty src hty vaHw]; simp [FP.scalar, hsrc, hxvHw, hrHw]
    · rw [hwCvtToFloat_rn, hwCvtToFloat_scalar ty src hty vaHw]; simp [FP.scalar, hsrc, hxvHw, hrHw]
  refine ⟨x, rHw, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hrLo, hrHi, hrE⟩
  simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
  apply fn1_hwEvalWithInf_of_some
  simpa [Fn1.hwEval] using hHw

/-- Rule: exact-condition `selp c a b` hull. -/
theorem rule_selpExact {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c a b : SymTerm} {ea eb out : DyEst}
    (hcNoR : c.noRounding = true)
    (hchk : checkSelpHull ea eb out = true)
    (ha : ea.Holds unspecified env M0 F a) (hb : eb.Holds unspecified env M0 F b) :
    out.Holds unspecified env M0 F (.app3 .selp c a b) := by
  apply DyEst.weaken_sound hchk
  refine ⟨by rw [Dy.toField_max]; exact le_max_of_le_left ha.1,
          by rw [Dy.toField_max]; exact le_max_of_le_left ha.2.1, fun vExact hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvHw : c.hwVal unspecified env M0 = some cv := by
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, ← exactVal_of_noRounding hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 vExact hbr
    refine ⟨x, xHw, vaHw, by simp [SymTerm.hwVal, hcvHw, h1, haHw], hxv, hxvHw,
      by rw [Dy.toField_min]; exact min_le_of_left_le hxLo,
      by rw [Dy.toField_max]; exact le_max_of_le_left hxHi, ?_⟩
    rw [Dy.toField_max, Dy.toField_max]
    have := mul_le_mul_of_nonneg_right (le_max_left (ea.rel.toField : 𝕜) eb.rel.toField) (abs_nonneg x)
    linarith [le_max_left (ea.abs.toField : 𝕜) eb.abs.toField]
  · obtain ⟨x, xHw, vbHw, hbHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := hb.2.2 vExact hbr
    refine ⟨x, xHw, vbHw, by simp [SymTerm.hwVal, hcvHw, h1, hbHw], hxv, hxvHw,
      by rw [Dy.toField_min]; exact min_le_of_right_le hxLo,
      by rw [Dy.toField_max]; exact le_max_of_le_right hxHi, ?_⟩
    rw [Dy.toField_max, Dy.toField_max]
    have := mul_le_mul_of_nonneg_right (le_max_right (ea.rel.toField : 𝕜) eb.rel.toField) (abs_nonneg x)
    linarith [le_max_right (ea.abs.toField : 𝕜) eb.abs.toField]

/-- Rule: `lo .b32 (cvtPack pt a b)` (low lane `b` rounded to `pt.fmt`, zero `Assumed` axioms!).
Also checks `a` fits `pt.fmt` so `cvtPack`'s hardware evaluation is guaranteed defined. -/
theorem rule_loCvtPack {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm} {ea eb outA outB : DyEst}
    (hchkA : checkFit pt.fmt false ea.rel ea.abs ea.lo ea.hi outA = true)
    (hchkB : checkFit pt.fmt false eb.rel eb.abs eb.lo eb.hi outB = true)
    (ha : ea.Holds unspecified env M0 .fp32 a) (hb : eb.Holds unspecified env M0 .fp32 b) :
    outB.Holds unspecified env M0 pt.fmt (.app1 (.lo .b32) (.app2 (.cvtPack pt) a b)) := by
  have hCheckOut : (0 : 𝕜) ≤ outB.rel.toField ∧ (0 : 𝕜) ≤ outB.abs.toField := by
    unfold checkFit at hchkB
    split_ifs at hchkB
    · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchkB
      exact ⟨Dy.nonneg_sound hchkB.1.1.1.1.1, Dy.nonneg_sound hchkB.1.1.1.1.2⟩
    · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchkB
      exact ⟨Dy.nonneg_sound hchkB.2.1.1.1.1.1, Dy.nonneg_sound hchkB.2.1.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2, fun vExact hv => ?_⟩
  obtain ⟨vp, hvp, hloV⟩ := exactVal_app1_some rfl hv
  obtain ⟨va, vb, hva, hvb, hcvt⟩ := exactVal_app2_some rfl hvp
  obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
  obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
  obtain ⟨_, _, rHwA, hrHwA, _, _, _⟩ := checkFit_sound pt hchkA hxLo hxHi hxE
  obtain ⟨_, _, rHwB, hrHwB, hrLo, hrHi, hrE⟩ := checkFit_sound pt hchkB hyLo hyHi hyE
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack env M0 pt hp] at hcvt
  simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt
  subst hcvt
  rw [Fn1.evalVal_lo_b32_pair, Option.some.injEq] at hloV
  subst hloV
  have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0 =
      some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified env M0 pt hp]
    simp [hxvHw, hyvHw, hrHwB, hrHwA]
  refine ⟨y, rHwB, .num pt.fmt rHwB, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hrLo, hrHi, hrE⟩
  change ((SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0).bind
    (Fn1.hwEvalWithInf unspecified M0 (.lo .b32)) = _
  rw [hHwPack, Option.bind_some, fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b32) rfl,
      Fn1.evalVal_lo_b32_pair]

/-- Rule: `hi .b32 (cvtPack pt a b)` (high lane `a` rounded to `pt.fmt`, zero `Assumed` axioms!). -/
theorem rule_hiCvtPack {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm} {ea eb outA outB : DyEst}
    (hchkA : checkFit pt.fmt false ea.rel ea.abs ea.lo ea.hi outA = true)
    (hchkB : checkFit pt.fmt false eb.rel eb.abs eb.lo eb.hi outB = true)
    (ha : ea.Holds unspecified env M0 .fp32 a) (hb : eb.Holds unspecified env M0 .fp32 b) :
    outA.Holds unspecified env M0 pt.fmt (.app1 (.hi .b32) (.app2 (.cvtPack pt) a b)) := by
  have hCheckOut : (0 : 𝕜) ≤ outA.rel.toField ∧ (0 : 𝕜) ≤ outA.abs.toField := by
    unfold checkFit at hchkA
    split_ifs at hchkA
    · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchkA
      exact ⟨Dy.nonneg_sound hchkA.1.1.1.1.1, Dy.nonneg_sound hchkA.1.1.1.1.2⟩
    · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchkA
      exact ⟨Dy.nonneg_sound hchkA.2.1.1.1.1.1, Dy.nonneg_sound hchkA.2.1.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2, fun vExact hv => ?_⟩
  obtain ⟨vp, hvp, hhiV⟩ := exactVal_app1_some rfl hv
  obtain ⟨va, vb, hva, hvb, hcvt⟩ := exactVal_app2_some rfl hvp
  obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
  obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
  obtain ⟨_, _, rHwA, hrHwA, hrLo, hrHi, hrE⟩ := checkFit_sound pt hchkA hxLo hxHi hxE
  obtain ⟨_, _, rHwB, hrHwB, _, _, _⟩ := checkFit_sound pt hchkB hyLo hyHi hyE
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack env M0 pt hp] at hcvt
  simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt
  subst hcvt
  rw [Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hhiV
  subst hhiV
  have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0 =
      some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified env M0 pt hp]
    simp [hxvHw, hyvHw, hrHwB, hrHwA]
  refine ⟨x, rHwA, .num pt.fmt rHwA, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hrLo, hrHi, hrE⟩
  change ((SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0).bind
    (Fn1.hwEvalWithInf unspecified M0 (.hi .b32)) = _
  rw [hHwPack, Option.bind_some, fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b32) rfl,
      Fn1.evalVal_hi_b32_pair]

/-! ## 4. Magnitude-Scaled (`MagDyEst`) Replay Rules (Zero `sorry`) -/

/-- Soundness of `checkMagFit`: rounds once to nearest in `F` under `ftz`, preserving `MagDyEst`. -/
theorem checkMagFit_sound (ty : FTy) {ftz : Bool} {mOp aOp magHi : Dy} {out : MagDyEst}
    (hchk : checkMagFit ty.fmt ftz mOp aOp magHi out = true)
    {z zHw M : 𝕜} (hzM : |z| ≤ M) (hMhi : M ≤ magHi.toField)
    (hcarried : |zHw - z| ≤ mOp.toField * M + aOp.toField) :
    (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField ∧
      ∃ rHw : 𝕜, hwFit ty { ftz := ftz } (zHw : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) ∧
        |z| ≤ M ∧ M ≤ out.magHi.toField ∧
        |rHw - z| ≤ out.mag.toField * M + out.abs.toField := by
  unfold checkMagFit at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hm0, ha0⟩, hh0⟩, hmarg⟩, hweak⟩ := hchk
  have hmK : (0 : 𝕜) ≤ mOp.toField := Dy.nonneg_sound hm0
  have haK : (0 : 𝕜) ≤ aOp.toField := Dy.nonneg_sound ha0
  have hhK : (0 : 𝕜) ≤ magHi.toField := Dy.nonneg_sound hh0
  have hM0 : 0 ≤ M := le_trans (abs_nonneg z) hzM
  have hmargK : (magHi.toField : 𝕜) * (1 + mOp.toField) + aOp.toField ≤ ty.fmt.maxFinite := by
    have hm := Dy.le_sound (𝕜 := 𝕜) hmarg
    rw [Dy.toField_add, Dy.toField_mul, Dy.toField_add, Dy.toField_one, Dy.maxFinite_toField] at hm
    exact hm
  have hzHw : |zHw| ≤ ty.fmt.maxFinite := by
    have htri := abs_sub_abs_le_abs_sub zHw z
    have h1 : M * (1 + mOp.toField) ≤ magHi.toField * (1 + mOp.toField) :=
      mul_le_mul_of_nonneg_right hMhi (by linarith)
    linarith
  obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le ty ftz hzHw
  have hround := abs_hwFit_sub_le ty { ftz := ftz } hrHw hzHw
  have hunit : roundUnit ty.fmt none = ((Dy.nearestUnit ty.fmt).toField : 𝕜) := by
    simp [roundUnit, Dy.nearestUnit_toField]
  have hu : (0 : 𝕜) ≤ (Dy.nearestUnit ty.fmt).toField := by rw [Dy.nearestUnit_toField]; positivity
  have hetaH : fitEta ty.fmt { ftz := ftz } ≤ ((Dy.flushEta ty.fmt ftz).toField : 𝕜) := by
    rw [Dy.flushEta_toField]
    have hsub : (2 : 𝕜) ^ (ty.fmt.emin - (ty.fmt.p : ℤ) + 1) = 2 * (2 : 𝕜) ^ (ty.fmt.emin - (ty.fmt.p : ℤ)) := by
      rw [zpow_add_one₀ two_ne_zero, mul_comm]
    have hpos : (0 : 𝕜) < (2 : 𝕜) ^ (ty.fmt.emin - (ty.fmt.p : ℤ)) := zpow_pos (by norm_num) _
    simp only [fitEta, roundEta]
    linarith
  have heta0 : (0 : 𝕜) ≤ (Dy.flushEta ty.fmt ftz).toField := by
    rw [Dy.flushEta_toField]
    have : (0 : 𝕜) ≤ if ftz = true then (2 : 𝕜) ^ ty.fmt.emin else 0 := by split_ifs <;> positivity
    positivity
  rw [hunit] at hround
  have htri : |rHw - z| ≤ |rHw - zHw| + |zHw - z| := abs_sub_le _ _ _
  have hzHwLe : |zHw| ≤ (1 + mOp.toField) * M + aOp.toField := by
    have := abs_sub_abs_le_abs_sub zHw z; linarith
  have huSz : (Dy.nearestUnit ty.fmt).toField * |zHw| ≤
      (Dy.nearestUnit ty.fmt).toField * ((1 + mOp.toField) * M + aOp.toField) :=
    mul_le_mul_of_nonneg_left hzHwLe hu
  simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hweak
  obtain ⟨⟨⟨⟨⟨hoM, hoA⟩, hoH⟩, hwM⟩, hwA⟩, hwH⟩ := hweak
  have hMle := Dy.le_sound (𝕜 := 𝕜) hwM
  have hAle := Dy.le_sound (𝕜 := 𝕜) hwA
  have hHle := Dy.le_sound (𝕜 := 𝕜) hwH
  simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one] at hMle hAle
  refine ⟨Dy.nonneg_sound hoM, Dy.nonneg_sound hoA, Dy.nonneg_sound hoH, rHw, hrHw,
    hzM, hMhi.trans hHle, ?_⟩
  have hmLeM := mul_le_mul_of_nonneg_right hMle hM0
  have hetaExtra : (0 : 𝕜) ≤ (Dy.flushEta ty.fmt ftz).toField *
      (1 + ((Dy.nearestUnit ty.fmt).toField + (1 + (Dy.nearestUnit ty.fmt).toField) * mOp.toField)) := by
    positivity
  linarith

/-- Rule: derive `MagDyEst.Holds` directly from `DyEst.Holds` (leaf / exact-range bound, `M = |exact|`). -/
theorem rule_magOfDyEst {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {t : SymTerm} {e : DyEst} {out : MagDyEst}
    (hchk : checkMagOfDyEst e out = true)
    (he : e.Holds unspecified env M0 F t) :
    out.Holds unspecified env M0 F t := by
  simp only [checkMagOfDyEst, MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hoM, hoA⟩, hoH⟩, hwM⟩, hwA⟩, hwH⟩ := hchk
  refine ⟨Dy.nonneg_sound hoM, Dy.nonneg_sound hoA, Dy.nonneg_sound hoH, fun vExact hv => ?_⟩
  obtain ⟨x, hw, vHw, hhw, hofE, hofH, hxLo, hxHi, hxE⟩ := he.2.2 vExact hv
  have hxs := DyEst.abs_le_size hxLo hxHi
  have hmLe := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hwM) (abs_nonneg x)
  have haLe := Dy.le_sound (𝕜 := 𝕜) hwA
  exact ⟨x, hw, |x|, vHw, hhw, hofE, hofH, le_rfl, hxs.trans (Dy.le_sound hwH), by linarith⟩

/-- Rule: `MagDyEst` flush under `.ftz`. -/
theorem magFlush_sound (F : FloatFormat) (ftz : Bool) {m : MagDyEst} {x xHw M : 𝕜}
    (hm0 : (0 : 𝕜) ≤ m.mag.toField) (ha0 : (0 : 𝕜) ≤ m.abs.toField)
    (hMhi : M ≤ m.magHi.toField) (herr : |xHw - x| ≤ m.mag.toField * M + m.abs.toField) :
    (0 : 𝕜) ≤ (m.flush F ftz).mag.toField ∧ (0 : 𝕜) ≤ (m.flush F ftz).abs.toField ∧
      M ≤ (m.flush F ftz).magHi.toField ∧
      |flushVal F ftz xHw - x| ≤ (m.flush F ftz).mag.toField * M + (m.flush F ftz).abs.toField := by
  cases ftz
  · simp only [MagDyEst.flush, flushVal, Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨hm0, ha0, hMhi, herr⟩
  · have hN : (0 : 𝕜) < (2 : 𝕜) ^ F.emin := zpow_pos (by norm_num) _
    have hfl : |flushVal F true xHw - xHw| ≤ (2 : 𝕜) ^ F.emin := by
      unfold flushVal; split_ifs with h
      · rw [zero_sub, abs_neg]; exact h.2.le
      · rw [sub_self, abs_zero]; exact hN.le
    have htri := abs_sub_le (flushVal F true xHw) xHw x
    simp only [MagDyEst.flush, ↓reduceIte]
    rw [Dy.toField_add]
    have hNdy : ((⟨1, F.emin⟩ : Dy).toField : 𝕜) = (2 : 𝕜) ^ F.emin := by simp [Dy.toField]
    rw [hNdy]
    exact ⟨hm0, by linarith, hMhi, by linarith⟩

/-- Rule: `MagDyEst` binary float arithmetic (`add`, `sub`, `mul`, with `.ftz`). -/
theorem rule_magFbin {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : FBin} {m : FMods} {ty : FTy} {a b : SymTerm} {ma mb out : MagDyEst}
    (hty : ty.packed = false) (hrnd : m.rnd = none) (hsat : m.sat = false)
    (_happrox : m.approx = false) (_hfull : m.full = false)
    (hnm : readsMath (.app2 (.fbin op m ty) a b) = false)
    (hchk : checkMagFbin ty.fmt op m.ftz ma mb out = true)
    (ha : ma.Holds unspecified env M0 ty.fmt a) (hb : mb.Holds unspecified env M0 ty.fmt b) :
    out.Holds unspecified env M0 ty.fmt (.app2 (.fbin op m ty) a b) := by
  unfold checkMagFbin at hchk
  have hCheckOut : (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField := by
    cases op <;> simp only [reduceCtorEq] at hchk <;>
    · unfold checkMagFit at hchk; simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
      exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2, Dy.nonneg_sound hchk.2.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vExact hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, hf⟩ := exactVal_app2_some hnm hv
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
    rw [evalVal_fbin_exact env M0 .add m hsat ty va vb, exactLanes_scalar _ _ hty,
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
    rw [evalVal_fbin_exact env M0 .sub m hsat ty va vb, exactLanes_scalar _ _ hty,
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
      have h1 : |y| * ex ≤ My * (af.mag.toField * Mx + af.abs.toField) :=
        mul_le_mul hyM hfxE hex0 hMy0
      have h2 : |x| * ey ≤ Mx * (bf.mag.toField * My + bf.abs.toField) :=
        mul_le_mul hxM hfyE hey0 hMx0
      have h3 : ex * ey ≤ (af.mag.toField * Mx + af.abs.toField) * (bf.mag.toField * My + bf.abs.toField) :=
        mul_le_mul hfxE hfyE hey0 (by positivity)
      have h4 : af.abs.toField * My ≤ af.abs.toField * bf.magHi.toField :=
        mul_le_mul_of_nonneg_left hMyHi' hfxA
      have h5 : bf.abs.toField * Mx ≤ bf.abs.toField * af.magHi.toField :=
        mul_le_mul_of_nonneg_left hMxHi' hfyA
      have h6 : af.mag.toField * bf.abs.toField * Mx ≤ af.mag.toField * bf.abs.toField * af.magHi.toField :=
        mul_le_mul_of_nonneg_left hMxHi' (mul_nonneg hfxM hfyA)
      have h7 : bf.mag.toField * af.abs.toField * My ≤ bf.mag.toField * af.abs.toField * bf.magHi.toField :=
        mul_le_mul_of_nonneg_left hMyHi' (mul_nonneg hfyM hfxA)
      nlinarith
    have hMprod : |x * y| ≤ Mx * My := by rw [abs_mul]; exact mul_le_mul hxM hyM (abs_nonneg y) hMx0
    have hMhiProd : Mx * My ≤ (af.magHi.mul bf.magHi).toField := by
      rw [Dy.toField_mul]; exact mul_le_mul hMxHi' hMyHi' hMy0 (hMx0.trans hMxHi')
    obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk hMprod hMhiProd hcar
    rw [evalVal_fbin_exact env M0 .mul m hsat ty va vb, exactLanes_scalar _ _ hty,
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
    rw [evalVal_fbin_exact env M0 .min m hsat ty va vb, exactLanes_scalar _ _ hty,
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
    rw [evalVal_fbin_exact env M0 .max m hsat ty va vb, exactLanes_scalar _ _ hty,
        elem_of_ofVal hty hxv, elem_of_ofVal hty hyv] at hf
    simp only [Option.bind_some, FP.bin, extReal_max_coe, Option.map_some, Option.some.injEq] at hf; subst hf
    refine ⟨max x y, rHw, max Mx My, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hty,
      elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, Option.bind_eq_bind, Option.pure_def,
      Option.map_some, Option.bind_some, flushIn_coe, FP.bin, extReal_max_coe, hsat, Bool.false_eq_true,
      ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]

/-- Rule: `MagDyEst` `lo .b32 (cvtPack pt a b)` (low lane `b`, zero `Assumed` axioms!). -/
theorem rule_magLoCvtPack {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm} {ma mb outA outB : MagDyEst}
    (hchkA : checkMagCvt pt.fmt ma outA = true)
    (hchkB : checkMagCvt pt.fmt mb outB = true)
    (ha : ma.Holds unspecified env M0 .fp32 a) (hb : mb.Holds unspecified env M0 .fp32 b) :
    outB.Holds unspecified env M0 pt.fmt (.app1 (.lo .b32) (.app2 (.cvtPack pt) a b)) := by
  have hCheckOut : (0 : 𝕜) ≤ outB.mag.toField ∧ (0 : 𝕜) ≤ outB.abs.toField ∧ (0 : 𝕜) ≤ outB.magHi.toField := by
    unfold checkMagCvt checkMagFit at hchkB
    simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchkB
    exact ⟨Dy.nonneg_sound hchkB.2.1.1.1.1.1, Dy.nonneg_sound hchkB.2.1.1.1.1.2, Dy.nonneg_sound hchkB.2.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vExact hv => ?_⟩
  obtain ⟨vp, hvp, hloV⟩ := exactVal_app1_some rfl hv
  obtain ⟨va, vb, hva, hvb, hcvt⟩ := exactVal_app2_some rfl hvp
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hb.2.2.2 vb hvb
  obtain ⟨_, _, _, rHwA, hrHwA, _, _, _⟩ := checkMagFit_sound pt hchkA hxM hMxHi hxE
  obtain ⟨_, _, _, rHwB, hrHwB, hyM', hMyHi', hyE'⟩ := checkMagFit_sound pt hchkB hyM hMyHi hyE
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack env M0 pt hp] at hcvt
  simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
  rw [Fn1.evalVal_lo_b32_pair, Option.some.injEq] at hloV; subst hloV
  have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0 =
      some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified env M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
  refine ⟨y, rHwB, My, .num pt.fmt rHwB, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hyM', hMyHi', hyE'⟩
  change ((SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0).bind
    (Fn1.hwEvalWithInf unspecified M0 (.lo .b32)) = _
  rw [hHwPack, Option.bind_some, fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b32) rfl,
      Fn1.evalVal_lo_b32_pair]

/-- Rule: `MagDyEst` `hi .b32 (cvtPack pt a b)` (high lane `a`, zero `Assumed` axioms!). -/
theorem rule_magHiCvtPack {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm} {ma mb outA outB : MagDyEst}
    (hchkA : checkMagCvt pt.fmt ma outA = true)
    (hchkB : checkMagCvt pt.fmt mb outB = true)
    (ha : ma.Holds unspecified env M0 .fp32 a) (hb : mb.Holds unspecified env M0 .fp32 b) :
    outA.Holds unspecified env M0 pt.fmt (.app1 (.hi .b32) (.app2 (.cvtPack pt) a b)) := by
  have hCheckOut : (0 : 𝕜) ≤ outA.mag.toField ∧ (0 : 𝕜) ≤ outA.abs.toField ∧ (0 : 𝕜) ≤ outA.magHi.toField := by
    unfold checkMagCvt checkMagFit at hchkA
    simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchkA
    exact ⟨Dy.nonneg_sound hchkA.2.1.1.1.1.1, Dy.nonneg_sound hchkA.2.1.1.1.1.2, Dy.nonneg_sound hchkA.2.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vExact hv => ?_⟩
  obtain ⟨vp, hvp, hhiV⟩ := exactVal_app1_some rfl hv
  obtain ⟨va, vb, hva, hvb, hcvt⟩ := exactVal_app2_some rfl hvp
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hb.2.2.2 vb hvb
  obtain ⟨_, _, _, rHwA, hrHwA, hxM', hMxHi', hxE'⟩ := checkMagFit_sound pt hchkA hxM hMxHi hxE
  obtain ⟨_, _, _, rHwB, hrHwB, _, _, _⟩ := checkMagFit_sound pt hchkB hyM hMyHi hyE
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack env M0 pt hp] at hcvt
  simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
  rw [Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hhiV; subst hhiV
  have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0 =
      some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified env M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
  refine ⟨x, rHwA, Mx, .num pt.fmt rHwA, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hxM', hMxHi', hxE'⟩
  change ((SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0).bind
    (Fn1.hwEvalWithInf unspecified M0 (.hi .b32)) = _
  rw [hHwPack, Option.bind_some, fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b32) rfl,
      Fn1.evalVal_hi_b32_pair]

/-! ## 5. Packed 64-bit / 32-bit Projection & Write Wrapper Rules (Zero `Assumed` Axioms!) -/

/-- Rule: `lo .b64 (pack .b64 x y)` for f32 terms `x, y`. -/
theorem rule_pack64Lo_f32 {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {x y : SymTerm} {ex ey : DyEst}
    (hx : ex.Holds unspecified env M0 .fp32 x) (hy : ey.Holds unspecified env M0 .fp32 y) :
    ex.Holds unspecified env M0 .fp32 (.app1 (.lo .b64) (.app2 (.pack .b64) x y)) := by
  refine ⟨hx.1, hx.2.1, fun vExact hv => ?_⟩
  obtain ⟨vp, hvp, hlo⟩ := exactVal_app1_some rfl hv
  obtain ⟨vx, vy, hvx, hvy, hpk⟩ := exactVal_app2_some rfl hvp
  obtain ⟨rx, rxHw, vxHw, hxHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := hx.2.2 vx hvx
  obtain ⟨_, _, vyHw, hyHw, _, _, _, _, _⟩ := hy.2.2 vy hvy
  obtain ⟨rE, hrE, hofE⟩ := ofVal_lo_pack_b64 env M0 vx vy
  rw [hpk, Option.bind_some, hlo, Option.some.injEq] at hrE; subst hrE
  obtain ⟨rH, hrH, hofH⟩ := ofVal_lo_pack_b64 env M0 vxHw vyHw
  rw [Option.bind_eq_some_iff] at hrH
  obtain ⟨vpH, hpkH, hloH⟩ := hrH
  refine ⟨rx, rxHw, rH, ?_, hofE.trans hxv, hofH.trans hxvHw, hxLo, hxHi, hxE⟩
  simp only [SymTerm.hwVal, hxHw, hyHw, Option.bind_eq_bind, Option.bind_some]
  rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl, hpkH, Option.bind_some,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b64) rfl, hloH]

/-- Rule: `hi .b64 (pack .b64 x y)` for f32 terms `x, y`. -/
theorem rule_pack64Hi_f32 {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {x y : SymTerm} {ex ey : DyEst}
    (hx : ex.Holds unspecified env M0 .fp32 x) (hy : ey.Holds unspecified env M0 .fp32 y) :
    ey.Holds unspecified env M0 .fp32 (.app1 (.hi .b64) (.app2 (.pack .b64) x y)) := by
  refine ⟨hy.1, hy.2.1, fun vExact hv => ?_⟩
  obtain ⟨vp, hvp, hhi⟩ := exactVal_app1_some rfl hv
  obtain ⟨vx, vy, hvx, hvy, hpk⟩ := exactVal_app2_some rfl hvp
  obtain ⟨_, _, vxHw, hxHw, _, _, _, _, _⟩ := hx.2.2 vx hvx
  obtain ⟨ry, ryHw, vyHw, hyHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hy.2.2 vy hvy
  obtain ⟨rE, hrE, hofE⟩ := ofVal_hi_pack_b64 env M0 vx vy
  rw [hpk, Option.bind_some, hhi, Option.some.injEq] at hrE; subst hrE
  obtain ⟨rH, hrH, hofH⟩ := ofVal_hi_pack_b64 env M0 vxHw vyHw
  rw [Option.bind_eq_some_iff] at hrH
  obtain ⟨vpH, hpkH, hhiH⟩ := hrH
  refine ⟨ry, ryHw, rH, ?_, hofE.trans hyv, hofH.trans hyvHw, hyLo, hyHi, hyE⟩
  simp only [SymTerm.hwVal, hxHw, hyHw, Option.bind_eq_bind, Option.bind_some]
  rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl, hpkH, Option.bind_some,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b64) rfl, hhiH]

/-- Projection operator selecting the low (`false`) or high (`true`) 32-bit half of a 64-bit value. -/
def half64Op (isHi : Bool) : Fn1 := if isHi then .hi .b64 else .lo .b64

theorem half64Op_rounds (isHi : Bool) : (half64Op isHi).rounds = false := by
  cases isHi <;> rfl

theorem half64_evalVal_eq_half (M0 : Mem 𝕜) (isHi : Bool) (v : Val 𝕜) :
    Fn1.evalVal M0 (half64Op isHi) v = v.half .w32 isHi := by
  cases isHi with
  | false =>
    cases v with
    | int z => rfl
    | pair a b => exact evalVal_lo_b64_pair M0 a b
    | num f x =>
      simp [half64Op, Val.half, Fn1.evalVal, Fn1.isData, Fn1.instr, PackTy.whole, PackTy.part,
        Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
        Thread.setOpt, Thread.next, RegFile.get, RegFile.set, withSome, PtxSem.Semantics.upd]
  | true =>
    cases v with
    | int z => rfl
    | pair a b => exact evalVal_hi_b64_pair M0 a b
    | num f x =>
      simp [half64Op, Val.half, Fn1.evalVal, Fn1.isData, Fn1.instr, PackTy.whole, PackTy.part,
        Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set,
        Thread.setOpt, Thread.next, RegFile.get, RegFile.set, withSome, PtxSem.Semantics.upd]

theorem elem_f32x2_eq_half64 (M0 : Mem 𝕜) (isHi : Bool) (v : Val 𝕜) :
    FP.elem .f32x2 isHi v = (Fn1.evalVal M0 (half64Op isHi) v).bind (FP.ofVal .fp32) := by
  rw [half64_evalVal_eq_half]; rfl

/-- Rule: `lo .b64` / `hi .b64` of integer `0` is exact `0` as `.fp32` (`DyEst`). -/
theorem rule_half64_constZero_dy {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (isHi : Bool) :
    (⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩ : DyEst).Holds unspecified env M0 .fp32
      (.app1 (half64Op isHi) (.const 0)) := by
  have h0 : FP.ofVal (𝕜 := 𝕜) .fp32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
    have h0chk : ((decodeDy .fp32 0).map fun d => d.m == 0) = some true := by decide
    cases hd : decodeDy .fp32 0 with
    | none => simp [hd] at h0chk
    | some d =>
      simp only [hd, Option.map_some, Option.some.injEq, beq_iff_eq] at h0chk
      have hds := decodeDy_sound (𝕜 := 𝕜) hd
      have hd0 : d.toField (𝕜 := 𝕜) = 0 := by simp [Dy.toField, h0chk]
      simpa [hd0] using hds
  have hh : Fn1.evalVal M0 (half64Op isHi) (.int 0) = some (.int 0) := by
    rw [half64_evalVal_eq_half]; cases isHi <;> simp [Val.half]
  refine ⟨by simp [Dy.toField, Dy.zero], by simp [Dy.toField, Dy.zero], fun vExact hv => ?_⟩
  obtain ⟨v0, hv0, h1⟩ := exactVal_app1_some (by cases isHi <;> rfl) hv
  simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hv0; subst hv0
  rw [hh, Option.some.injEq] at h1; subst h1
  refine ⟨0, 0, .int 0, ?_, h0, h0, by simp [Dy.toField, Dy.zero], by simp [Dy.toField, Dy.zero],
    by simp [Dy.toField, Dy.zero]⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some]
  rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (half64Op isHi) (half64Op_rounds isHi), hh]

/-- Rule: `lo .b64` / `hi .b64` of integer `0` is exact `0` as `.fp32` (`MagDyEst`). -/
theorem rule_half64_constZero_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (isHi : Bool) :
    (⟨Dy.zero, Dy.zero, Dy.zero⟩ : MagDyEst).Holds unspecified env M0 .fp32
      (.app1 (half64Op isHi) (.const 0)) := by
  have h := rule_half64_constZero_dy (𝕜 := 𝕜) (unspecified := unspecified) (env := env) (M0 := M0) isHi
  refine ⟨by simp [Dy.toField, Dy.zero], by simp [Dy.toField, Dy.zero], by simp [Dy.toField, Dy.zero], fun vExact hv => ?_⟩
  obtain ⟨r, rHw, vHw, hhw, hofE, hofH, hlo, hhi, herr⟩ := h.2.2 vExact hv
  have hr0 : r = 0 := le_antisymm (by simpa [Dy.toField, Dy.zero] using hhi) (by simpa [Dy.toField, Dy.zero] using hlo)
  subst hr0
  exact ⟨0, rHw, 0, vHw, hhw, hofE, hofH, by simp, by simp [Dy.toField, Dy.zero],
    by simpa [Dy.toField, Dy.zero] using herr⟩

/-- Rule: `lo .b64 (pack .b64 x y)` for f32 terms `x, y` (`MagDyEst`). -/
theorem rule_pack64Lo_f32_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {x y : SymTerm} {mx my : MagDyEst}
    (hx : mx.Holds unspecified env M0 .fp32 x) (hy : my.Holds unspecified env M0 .fp32 y) :
    mx.Holds unspecified env M0 .fp32 (.app1 (.lo .b64) (.app2 (.pack .b64) x y)) := by
  refine ⟨hx.1, hx.2.1, hx.2.2.1, fun vExact hv => ?_⟩
  obtain ⟨vp, hvp, hlo⟩ := exactVal_app1_some rfl hv
  obtain ⟨vx, vy, hvx, hvy, hpk⟩ := exactVal_app2_some rfl hvp
  obtain ⟨rx, rxHw, Mx, vxHw, hxHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := hx.2.2.2 vx hvx
  obtain ⟨_, _, _, vyHw, hyHw, _, _, _, _, _⟩ := hy.2.2.2 vy hvy
  obtain ⟨rE, hrE, hofE⟩ := ofVal_lo_pack_b64 env M0 vx vy
  rw [hpk, Option.bind_some, hlo, Option.some.injEq] at hrE; subst hrE
  obtain ⟨rH, hrH, hofH⟩ := ofVal_lo_pack_b64 env M0 vxHw vyHw
  rw [Option.bind_eq_some_iff] at hrH
  obtain ⟨vpH, hpkH, hloH⟩ := hrH
  refine ⟨rx, rxHw, Mx, rH, ?_, hofE.trans hxv, hofH.trans hxvHw, hxM, hMxHi, hxE⟩
  simp only [SymTerm.hwVal, hxHw, hyHw, Option.bind_eq_bind, Option.bind_some]
  rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl, hpkH, Option.bind_some,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b64) rfl, hloH]

/-- Rule: `hi .b64 (pack .b64 x y)` for f32 terms `x, y` (`MagDyEst`). -/
theorem rule_pack64Hi_f32_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {x y : SymTerm} {mx my : MagDyEst}
    (hx : mx.Holds unspecified env M0 .fp32 x) (hy : my.Holds unspecified env M0 .fp32 y) :
    my.Holds unspecified env M0 .fp32 (.app1 (.hi .b64) (.app2 (.pack .b64) x y)) := by
  refine ⟨hy.1, hy.2.1, hy.2.2.1, fun vExact hv => ?_⟩
  obtain ⟨vp, hvp, hhi⟩ := exactVal_app1_some rfl hv
  obtain ⟨vx, vy, hvx, hvy, hpk⟩ := exactVal_app2_some rfl hvp
  obtain ⟨_, _, _, vxHw, hxHw, _, _, _, _, _⟩ := hx.2.2.2 vx hvx
  obtain ⟨ry, ryHw, My, vyHw, hyHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hy.2.2.2 vy hvy
  obtain ⟨rE, hrE, hofE⟩ := ofVal_hi_pack_b64 env M0 vx vy
  rw [hpk, Option.bind_some, hhi, Option.some.injEq] at hrE; subst hrE
  obtain ⟨rH, hrH, hofH⟩ := ofVal_hi_pack_b64 env M0 vxHw vyHw
  rw [Option.bind_eq_some_iff] at hrH
  obtain ⟨vpH, hpkH, hhiH⟩ := hrH
  refine ⟨ry, ryHw, My, rH, ?_, hofE.trans hyv, hofH.trans hyvHw, hyM, hMyHi, hyE⟩
  simp only [SymTerm.hwVal, hxHw, hyHw, Option.bind_eq_bind, Option.bind_some]
  rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl, hpkH, Option.bind_some,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b64) rfl, hhiH]

/-- Distributivity of `lo .b64` / `hi .b64` over `selp c a b` when `c.noRounding = true`. -/
theorem half64_selp_equiv {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (isHi : Bool) {c a b : SymTerm} (hcNoR : c.noRounding = true) :
    ∀ v, exactVal env M0 (.app1 (half64Op isHi) (.app3 .selp c a b)) = some v →
      exactVal env M0 (.app3 .selp c (.app1 (half64Op isHi) a) (.app1 (half64Op isHi) b)) = some v ∧
      (SymTerm.app1 (half64Op isHi) (.app3 .selp c a b)).hwVal unspecified env M0 =
      (SymTerm.app3 .selp c (.app1 (half64Op isHi) a) (.app1 (half64Op isHi) b)).hwVal unspecified env M0 := by
  intro v hv
  have hnm : readsMath (.app1 (half64Op isHi) (.app3 .selp c a b)) = false := by cases isHi <;> rfl
  obtain ⟨vs, hvs, hhalf⟩ := exactVal_app1_some hnm hv
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hvs
  have hcvEv : c.evalVal env M0 = some cv := by rw [exactVal_of_noRounding hcNoR] at hcv; exact hcv
  have hcvHw : c.hwVal unspecified env M0 = some cv := by rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcvEv]
  have hr : (half64Op isHi).rounds = false := half64Op_rounds isHi
  have hnmA : readsMath (.app1 (half64Op isHi) a) = false := by cases isHi <;> rfl
  have hnmB : readsMath (.app1 (half64Op isHi) b) = false := by cases isHi <;> rfl
  have hnmS : readsMath (.app3 .selp c (.app1 (half64Op isHi) a) (.app1 (half64Op isHi) b)) = false := rfl
  by_cases h1 : cv = .int 1
  · subst h1
    simp only [↓reduceIte] at hbr
    refine ⟨?_, ?_⟩
    · simp only [exactVal, readExp_of_readsMath_false hnmS, readExpChildren, SymTerm.evalVal,
        Option.bind_eq_bind, show c.readExp.evalVal env M0 = some (.int 1) from hcv,
        Option.bind_some, ↓reduceIte]
      simp only [exactVal, readExp_of_readsMath_false hnmA, readExpChildren, SymTerm.evalVal,
        Option.bind_eq_bind, show a.readExp.evalVal env M0 = some vs from hbr, Option.bind_some, hhalf]
    · simp only [SymTerm.hwVal, hcvHw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
  · simp only [h1, ↓reduceIte] at hbr
    refine ⟨?_, ?_⟩
    · simp only [exactVal, readExp_of_readsMath_false hnmS, readExpChildren, SymTerm.evalVal,
        Option.bind_eq_bind, show c.readExp.evalVal env M0 = some cv from hcv,
        Option.bind_some, h1, ↓reduceIte]
      simp only [exactVal, readExp_of_readsMath_false hnmB, readExpChildren, SymTerm.evalVal,
        Option.bind_eq_bind, show b.readExp.evalVal env M0 = some vs from hbr, Option.bind_some, hhalf]
    · simp only [SymTerm.hwVal, hcvHw, Option.bind_eq_bind, Option.bind_some, h1, ↓reduceIte]

/-- Rule: push `lo .b64` / `hi .b64` through `selp c a b` (`DyEst`). -/
theorem rule_half64_selp_dy {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (isHi : Bool) {c a b : SymTerm} {F : FloatFormat} {e : DyEst}
    (hcNoR : c.noRounding = true)
    (h : e.Holds unspecified env M0 F (.app3 .selp c (.app1 (half64Op isHi) a) (.app1 (half64Op isHi) b))) :
    e.Holds unspecified env M0 F (.app1 (half64Op isHi) (.app3 .selp c a b)) := by
  refine ⟨h.1, h.2.1, fun v hv => ?_⟩
  obtain ⟨hv2, hhw⟩ := half64_selp_equiv isHi hcNoR v hv
  obtain ⟨r, rHw, vHw, hhw2, rest⟩ := h.2.2 v hv2
  exact ⟨r, rHw, vHw, hhw.trans hhw2, rest⟩

/-- Rule: push `lo .b64` / `hi .b64` through `selp c a b` (`MagDyEst`). -/
theorem rule_half64_selp_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (isHi : Bool) {c a b : SymTerm} {F : FloatFormat} {m : MagDyEst}
    (hcNoR : c.noRounding = true)
    (h : m.Holds unspecified env M0 F (.app3 .selp c (.app1 (half64Op isHi) a) (.app1 (half64Op isHi) b))) :
    m.Holds unspecified env M0 F (.app1 (half64Op isHi) (.app3 .selp c a b)) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun v hv => ?_⟩
  obtain ⟨hv2, hhw⟩ := half64_selp_equiv isHi hcNoR v hv
  obtain ⟨r, rHw, M, vHw, hhw2, rest⟩ := h.2.2.2 v hv2
  exact ⟨r, rHw, M, vHw, hhw.trans hhw2, rest⟩

/-- Helper: any `cvtPack pt a b` produces a `Val.pair` in both exact & hardware evaluation, so
`lo .b64 (pack .b64 (cvtPack ...) (cvtPack ...))` reduces identically to the inner `cvtPack`! -/
theorem pack64_lo_cvtPack_eq {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a1 b1 a2 b2 : SymTerm}
    {ea1 eb1 ea2 eb2 outA1 outB1 outA2 outB2 : DyEst}
    (hchkA1 : checkFit pt.fmt false ea1.rel ea1.abs ea1.lo ea1.hi outA1 = true)
    (hchkB1 : checkFit pt.fmt false eb1.rel eb1.abs eb1.lo eb1.hi outB1 = true)
    (hchkA2 : checkFit pt.fmt false ea2.rel ea2.abs ea2.lo ea2.hi outA2 = true)
    (hchkB2 : checkFit pt.fmt false eb2.rel eb2.abs eb2.lo eb2.hi outB2 = true)
    (ha1 : ea1.Holds unspecified env M0 .fp32 a1) (hb1 : eb1.Holds unspecified env M0 .fp32 b1)
    (ha2 : ea2.Holds unspecified env M0 .fp32 a2) (hb2 : eb2.Holds unspecified env M0 .fp32 b2) :
    ∀ v, exactVal env M0 (SymTerm.app1 (.lo .b64) (SymTerm.app2 (.pack .b64) (SymTerm.app2 (.cvtPack pt) a1 b1) (SymTerm.app2 (.cvtPack pt) a2 b2))) = some v →
      exactVal env M0 (SymTerm.app2 (.cvtPack pt) a1 b1) = some v ∧
      (SymTerm.app1 (.lo .b64) (SymTerm.app2 (.pack .b64) (SymTerm.app2 (.cvtPack pt) a1 b1) (SymTerm.app2 (.cvtPack pt) a2 b2))).hwVal unspecified env M0 =
        (SymTerm.app2 (.cvtPack pt) a1 b1).hwVal unspecified env M0 := by
  intro v hv
  obtain ⟨vp, hvp, hlo⟩ := exactVal_app1_some rfl hv
  obtain ⟨v1, v2, hv1, hv2, hpk⟩ := exactVal_app2_some rfl hvp
  obtain ⟨va1, vb1, hva1, hvb1, hc1⟩ := exactVal_app2_some rfl hv1
  obtain ⟨va2, vb2, hva2, hvb2, hc2⟩ := exactVal_app2_some rfl hv2
  obtain ⟨x1, xHw1, vaHw1, haHw1, hxv1, hxvHw1, hxLo1, hxHi1, hxE1⟩ := ha1.2.2 va1 hva1
  obtain ⟨y1, yHw1, vbHw1, hbHw1, hyv1, hyvHw1, hyLo1, hyHi1, hyE1⟩ := hb1.2.2 vb1 hvb1
  obtain ⟨x2, xHw2, vaHw2, haHw2, hxv2, hxvHw2, hxLo2, hxHi2, hxE2⟩ := ha2.2.2 va2 hva2
  obtain ⟨y2, yHw2, vbHw2, hbHw2, hyv2, hyvHw2, hyLo2, hyHi2, hyE2⟩ := hb2.2.2 vb2 hvb2
  obtain ⟨_, _, rHwA1, hrHwA1, _, _, _⟩ := checkFit_sound pt hchkA1 hxLo1 hxHi1 hxE1
  obtain ⟨_, _, rHwB1, hrHwB1, _, _, _⟩ := checkFit_sound pt hchkB1 hyLo1 hyHi1 hyE1
  obtain ⟨_, _, rHwA2, hrHwA2, _, _, _⟩ := checkFit_sound pt hchkA2 hxLo2 hxHi2 hxE2
  obtain ⟨_, _, rHwB2, hrHwB2, _, _, _⟩ := checkFit_sound pt hchkB2 hyLo2 hyHi2 hyE2
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack env M0 pt hp] at hc1 hc2
  simp only [hxv1, hyv1, hxv2, hyv2, Option.bind_some, Option.some.injEq] at hc1 hc2
  subst hc1 hc2
  rw [evalVal_pack_b64_pair env M0 _ _ (by simp), Option.some.injEq] at hpk; subst hpk
  rw [evalVal_lo_b64_pair, Option.some.injEq] at hlo; subst hlo
  have hHw1 : (SymTerm.app2 (.cvtPack pt) a1 b1).hwVal unspecified env M0 =
      some (.pair (.num pt.fmt rHwB1) (.num pt.fmt rHwA1)) := by
    simp only [SymTerm.hwVal, haHw1, hbHw1, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified env M0 pt hp]; simp [hxvHw1, hyvHw1, hrHwB1, hrHwA1]
  have hHw2 : (SymTerm.app2 (.cvtPack pt) a2 b2).hwVal unspecified env M0 =
      some (.pair (.num pt.fmt rHwB2) (.num pt.fmt rHwA2)) := by
    simp only [SymTerm.hwVal, haHw2, hbHw2, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified env M0 pt hp]; simp [hxvHw2, hyvHw2, hrHwB2, hrHwA2]
  refine ⟨hv1, ?_⟩
  rw [hHw1]
  change (((SymTerm.app2 (.cvtPack pt) a1 b1).hwVal unspecified env M0).bind fun v1 =>
    ((SymTerm.app2 (.cvtPack pt) a2 b2).hwVal unspecified env M0).bind fun v2 =>
      Fn2.hwEvalWithInf unspecified env M0 (.pack .b64) v1 v2).bind
    (Fn1.hwEvalWithInf unspecified M0 (.lo .b64)) = _
  rw [hHw1, hHw2, Option.bind_some, Option.bind_some,
      fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl,
      evalVal_pack_b64_pair env M0 _ _ (by simp), Option.bind_some,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b64) rfl, evalVal_lo_b64_pair]

theorem pack64_hi_cvtPack_eq {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a1 b1 a2 b2 : SymTerm}
    {ea1 eb1 ea2 eb2 outA1 outB1 outA2 outB2 : DyEst}
    (hchkA1 : checkFit pt.fmt false ea1.rel ea1.abs ea1.lo ea1.hi outA1 = true)
    (hchkB1 : checkFit pt.fmt false eb1.rel eb1.abs eb1.lo eb1.hi outB1 = true)
    (hchkA2 : checkFit pt.fmt false ea2.rel ea2.abs ea2.lo ea2.hi outA2 = true)
    (hchkB2 : checkFit pt.fmt false eb2.rel eb2.abs eb2.lo eb2.hi outB2 = true)
    (ha1 : ea1.Holds unspecified env M0 .fp32 a1) (hb1 : eb1.Holds unspecified env M0 .fp32 b1)
    (ha2 : ea2.Holds unspecified env M0 .fp32 a2) (hb2 : eb2.Holds unspecified env M0 .fp32 b2) :
    ∀ v, exactVal env M0 (SymTerm.app1 (.hi .b64) (SymTerm.app2 (.pack .b64) (SymTerm.app2 (.cvtPack pt) a1 b1) (SymTerm.app2 (.cvtPack pt) a2 b2))) = some v →
      exactVal env M0 (SymTerm.app2 (.cvtPack pt) a2 b2) = some v ∧
      (SymTerm.app1 (.hi .b64) (SymTerm.app2 (.pack .b64) (SymTerm.app2 (.cvtPack pt) a1 b1) (SymTerm.app2 (.cvtPack pt) a2 b2))).hwVal unspecified env M0 =
        (SymTerm.app2 (.cvtPack pt) a2 b2).hwVal unspecified env M0 := by
  intro v hv
  obtain ⟨vp, hvp, hhi⟩ := exactVal_app1_some rfl hv
  obtain ⟨v1, v2, hv1, hv2, hpk⟩ := exactVal_app2_some rfl hvp
  obtain ⟨va1, vb1, hva1, hvb1, hc1⟩ := exactVal_app2_some rfl hv1
  obtain ⟨va2, vb2, hva2, hvb2, hc2⟩ := exactVal_app2_some rfl hv2
  obtain ⟨x1, xHw1, vaHw1, haHw1, hxv1, hxvHw1, hxLo1, hxHi1, hxE1⟩ := ha1.2.2 va1 hva1
  obtain ⟨y1, yHw1, vbHw1, hbHw1, hyv1, hyvHw1, hyLo1, hyHi1, hyE1⟩ := hb1.2.2 vb1 hvb1
  obtain ⟨x2, xHw2, vaHw2, haHw2, hxv2, hxvHw2, hxLo2, hxHi2, hxE2⟩ := ha2.2.2 va2 hva2
  obtain ⟨y2, yHw2, vbHw2, hbHw2, hyv2, hyvHw2, hyLo2, hyHi2, hyE2⟩ := hb2.2.2 vb2 hvb2
  obtain ⟨_, _, rHwA1, hrHwA1, _, _, _⟩ := checkFit_sound pt hchkA1 hxLo1 hxHi1 hxE1
  obtain ⟨_, _, rHwB1, hrHwB1, _, _, _⟩ := checkFit_sound pt hchkB1 hyLo1 hyHi1 hyE1
  obtain ⟨_, _, rHwA2, hrHwA2, _, _, _⟩ := checkFit_sound pt hchkA2 hxLo2 hxHi2 hxE2
  obtain ⟨_, _, rHwB2, hrHwB2, _, _, _⟩ := checkFit_sound pt hchkB2 hyLo2 hyHi2 hyE2
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack env M0 pt hp] at hc1 hc2
  simp only [hxv1, hyv1, hxv2, hyv2, Option.bind_some, Option.some.injEq] at hc1 hc2
  subst hc1 hc2
  rw [evalVal_pack_b64_pair env M0 _ _ (by simp), Option.some.injEq] at hpk; subst hpk
  rw [evalVal_hi_b64_pair, Option.some.injEq] at hhi; subst hhi
  have hHw1 : (SymTerm.app2 (.cvtPack pt) a1 b1).hwVal unspecified env M0 =
      some (.pair (.num pt.fmt rHwB1) (.num pt.fmt rHwA1)) := by
    simp only [SymTerm.hwVal, haHw1, hbHw1, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified env M0 pt hp]; simp [hxvHw1, hyvHw1, hrHwB1, hrHwA1]
  have hHw2 : (SymTerm.app2 (.cvtPack pt) a2 b2).hwVal unspecified env M0 =
      some (.pair (.num pt.fmt rHwB2) (.num pt.fmt rHwA2)) := by
    simp only [SymTerm.hwVal, haHw2, hbHw2, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified env M0 pt hp]; simp [hxvHw2, hyvHw2, hrHwB2, hrHwA2]
  refine ⟨hv2, ?_⟩
  rw [hHw2]
  change (((SymTerm.app2 (.cvtPack pt) a1 b1).hwVal unspecified env M0).bind fun v1 =>
    ((SymTerm.app2 (.cvtPack pt) a2 b2).hwVal unspecified env M0).bind fun v2 =>
      Fn2.hwEvalWithInf unspecified env M0 (.pack .b64) v1 v2).bind
    (Fn1.hwEvalWithInf unspecified M0 (.hi .b64)) = _
  rw [hHw1, hHw2, Option.bind_some, Option.bind_some,
      fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl,
      evalVal_pack_b64_pair env M0 _ _ (by simp), Option.bind_some,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b64) rfl, evalVal_hi_b64_pair]

/-- Lift any `WriteDyEst.Holds` across an exact/hw value equivalence (even across environments, e.g.
`familyReadOf`, `readOf`, `lo/hi .b64` of `pack .b64`), zero `sorry`. -/
theorem writeDyEst_env_lift {unspecified : Unspecified 𝕜} {env₁ env₂ : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {t₁ t₂ : SymTerm}
    (heq : ∀ v, exactVal env₁ M0 t₁ = some v →
      exactVal env₂ M0 t₂ = some v ∧ t₁.hwVal unspecified env₁ M0 = t₂.hwVal unspecified env₂ M0) :
    ∀ {we : WriteDyEst}, we.Holds unspecified env₂ M0 t₂ → we.Holds unspecified env₁ M0 t₁
  | .exact, h => fun v hv => by
    obtain ⟨hv2, hhw⟩ := heq v hv
    rw [hhw]; exact h v hv2
  | .one F e m?, ⟨he, hm⟩ => by
    refine ⟨⟨he.1, he.2.1, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨hv2, hhw⟩ := heq v hv
      obtain ⟨ex, hw, vHw, hhw2, hofE, hofH, hlo, hhi, herr⟩ := he.2.2 v hv2
      exact ⟨ex, hw, vHw, hhw.trans hhw2, hofE, hofH, hlo, hhi, herr⟩
    · cases m? with
      | none => trivial
      | some m =>
        refine ⟨hm.1, hm.2.1, hm.2.2.1, fun v hv => ?_⟩
        obtain ⟨hv2, hhw⟩ := heq v hv
        obtain ⟨ex, hw, M, vHw, hhw2, hofE, hofH, hM1, hM2, herr⟩ := hm.2.2.2 v hv2
        exact ⟨ex, hw, M, vHw, hhw.trans hhw2, hofE, hofH, hM1, hM2, herr⟩
  | .pair ty lanes m?, ⟨hl, hm⟩ => by
    refine ⟨⟨hl.1, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨hv2, hhw⟩ := heq v hv
      obtain ⟨vHw, hhw2, hlanes⟩ := hl.2 v hv2
      exact ⟨vHw, hhw.trans hhw2, hlanes⟩
    · cases m? with
      | none => trivial
      | some p =>
        obtain ⟨ml, mh⟩ := p
        refine ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, fun v hv => ?_⟩
        obtain ⟨hv2, hhw⟩ := heq v hv
        obtain ⟨vHw, hhw2, hlanes⟩ := hm.2.2.2.2.2.2 v hv2
        exact ⟨vHw, hhw.trans hhw2, hlanes⟩
  | .halves p lo hi, ⟨hlo, hhi⟩ => by
    have liftHalf (fn : Fn1) (hnm1 : readsMath (.app1 fn t₁) = false) (hnm2 : readsMath (.app1 fn t₂) = false) :
        ∀ v, exactVal env₁ M0 (.app1 fn t₁) = some v →
          exactVal env₂ M0 (.app1 fn t₂) = some v ∧
          (SymTerm.app1 fn t₁).hwVal unspecified env₁ M0 = (SymTerm.app1 fn t₂).hwVal unspecified env₂ M0 := by
      intro v hv
      obtain ⟨u, hu1, hfn⟩ := exactVal_app1_some hnm1 hv
      obtain ⟨hu2, hhw⟩ := heq u hu1
      refine ⟨?_, ?_⟩
      · simp only [exactVal, readExp_of_readsMath_false hnm2, readExpChildren, SymTerm.evalVal,
          Option.bind_eq_bind, Option.bind_eq_some_iff]
        exact ⟨u, hu2, hfn⟩
      · simp only [SymTerm.hwVal, hhw]
    exact ⟨writeDyEst_env_lift (liftHalf (.lo p) rfl rfl) hlo, writeDyEst_env_lift (liftHalf (.hi p) rfl rfl) hhi⟩
  | .inf F ie, ⟨hnn, hvals⟩ => by
    refine ⟨hnn, fun v hv => ?_⟩
    obtain ⟨hv2, hhw⟩ := heq v hv
    obtain ⟨vHw, hhw2, hcase⟩ := hvals v hv2
    exact ⟨vHw, hhw.trans hhw2, hcase⟩
  | .orExactFp F w, h =>
    h.elim
      (fun hEx => Or.inl fun v hv => by
        obtain ⟨hv2, hhw⟩ := heq v hv
        obtain ⟨vH, hhw2, hfp⟩ := hEx v hv2
        exact ⟨vH, hhw.trans hhw2, hfp⟩)
      (fun hW => Or.inr (writeDyEst_env_lift heq hW))

/-- Same-environment specialization of `writeDyEst_env_lift`. -/
theorem writeDyEst_lift {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {t₁ t₂ : SymTerm}
    (heq : ∀ v, exactVal env M0 t₁ = some v →
      exactVal env M0 t₂ = some v ∧ t₁.hwVal unspecified env M0 = t₂.hwVal unspecified env M0) :
    ∀ {we : WriteDyEst}, we.Holds unspecified env M0 t₂ → we.Holds unspecified env M0 t₁ :=
  writeDyEst_env_lift heq

/-- Rule: exact write where no rounding occurs anywhere in `t`. -/
theorem rule_writeExact {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {t : SymTerm} (hnoR : t.noRounding = true) :
    WriteDyEst.exact.Holds unspecified env M0 t := by
  intro v hv
  rw [exactVal_of_noRounding hnoR] at hv
  rw [hwVal_eq_evalVal unspecified env M0 t hnoR, hv]

/-- Rule: `MagDyEst` `fma.rn{.ftz}` (`app3 (.ffma m ty) a b c`). -/
theorem rule_magFfma {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {ty : FTy} {a b c : SymTerm} {ma mb mc out : MagDyEst}
    (hty : ty.packed = false) (hrnd : m.rnd = none) (hsat : m.sat = false)
    (hnm : readsMath (.app3 (.ffma m ty) a b c) = false)
    (hchk : checkMagFfma ty.fmt m.ftz ma mb mc out = true)
    (ha : ma.Holds unspecified env M0 ty.fmt a) (hb : mb.Holds unspecified env M0 ty.fmt b)
    (hc : mc.Holds unspecified env M0 ty.fmt c) :
    out.Holds unspecified env M0 ty.fmt (.app3 (.ffma m ty) a b c) := by
  unfold checkMagFfma at hchk
  have hCheckOut := checkMagFit_out_nonneg (𝕜 := 𝕜) hchk
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vExact hv => ?_⟩
  obtain ⟨va, vb, vc, hva, hvb, hvc, hf⟩ := exactVal_ffma_some hnm hv
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hb.2.2.2 vb hvb
  obtain ⟨w, wHw, Mw, vcHw, hcHw, hwv, hwvHw, hwM, hMwHi, hwE⟩ := hc.2.2.2 vc hvc
  obtain ⟨hfxM, hfxA, hMxHi', hfxE⟩ := magFlush_sound ty.fmt m.ftz ha.1 ha.2.1 hMxHi hxE
  obtain ⟨hfyM, hfyA, hMyHi', hfyE⟩ := magFlush_sound ty.fmt m.ftz hb.1 hb.2.1 hMyHi hyE
  obtain ⟨hfwM, hfwA, hMwHi', hfwE⟩ := magFlush_sound ty.fmt m.ftz hc.1 hc.2.1 hMwHi hwE
  have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg x) hxM
  have hMy0 : 0 ≤ My := le_trans (abs_nonneg y) hyM
  have hMw0 : 0 ≤ Mw := le_trans (abs_nonneg w) hwM
  set af := ma.flush ty.fmt m.ftz
  set bf := mb.flush ty.fmt m.ftz
  set cf := mc.flush ty.fmt m.ftz
  set m1 := af.mag.add (bf.mag.add (af.mag.mul bf.mag))
  set a1 := (af.abs.mul bf.magHi).add ((bf.abs.mul af.magHi).add
      (((af.mag.mul bf.abs).mul af.magHi).add
      (((bf.mag.mul af.abs).mul bf.magHi).add (af.abs.mul bf.abs))))
  have hprodCar : |(flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw) - (x * y)| ≤
      m1.toField * (Mx * My) + a1.toField := by
    simp only [m1, a1, Dy.toField_add, Dy.toField_mul]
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
  have hcar : |(flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw + flushVal ty.fmt m.ftz wHw) - (x * y + w)| ≤
      (m1.max cf.mag).toField * (Mx * My + Mw) + (a1.add cf.abs).toField := by
    rw [Dy.toField_max m1 cf.mag, Dy.toField_add a1 cf.abs]
    have htri := abs_add_sub_add_le (x * y) w (flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw) (flushVal ty.fmt m.ftz wHw)
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (m1.toField : 𝕜) cf.mag.toField) (mul_nonneg hMx0 hMy0)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (m1.toField : 𝕜) cf.mag.toField) hMw0
    linarith
  have hMsum : |x * y + w| ≤ Mx * My + Mw := by
    have hmp : |x * y| ≤ Mx * My := by rw [abs_mul]; exact mul_le_mul hxM hyM (abs_nonneg y) hMx0
    exact (abs_add_le _ _).trans (add_le_add hmp hwM)
  have hMhiSum : Mx * My + Mw ≤ ((af.magHi.mul bf.magHi).add cf.magHi).toField := by
    rw [Dy.toField_add, Dy.toField_mul]
    have := mul_le_mul hMxHi' hMyHi' hMy0 (hMx0.trans hMxHi')
    linarith
  obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk hMsum hMhiSum hcar
  have hfma : FP.fma (x : ExtReal 𝕜) y w = some ((x * y + w : 𝕜) : ExtReal 𝕜) := by
    simp [FP.fma, FP.mul, FP.add]
  have hfmaHw : FP.fma ((flushVal ty.fmt m.ftz xHw : 𝕜) : ExtReal 𝕜) ((flushVal ty.fmt m.ftz yHw : 𝕜) : ExtReal 𝕜)
      ((flushVal ty.fmt m.ftz wHw : 𝕜) : ExtReal 𝕜) =
      some ((flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw + flushVal ty.fmt m.ftz wHw : 𝕜) : ExtReal 𝕜) := by
    simp [FP.fma, FP.mul, FP.add]
  rw [evalVal_ffma_exact m hsat ty va vb vc, exactLanes_scalar _ _ hty,
      elem_of_ofVal hty hxv, elem_of_ofVal hty hyv, elem_of_ofVal hty hwv] at hf
  simp only [Option.bind_some, hfma, Option.map_some, Option.some.injEq] at hf; subst hf
  refine ⟨x * y + w, rHw, Mx * My + Mw, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
  simp only [SymTerm.hwVal, haHw, hbHw, hcHw, Option.bind_eq_bind, Option.bind_some]
  apply fn3_hwEvalWithInf_of_some
  simp only [Fn3.hwEval, hwLanes_scalar _ _ _ hty,
    elem_of_ofVal hty hxvHw, elem_of_ofVal hty hyvHw, elem_of_ofVal hty hwvHw,
    Option.bind_eq_bind, Option.pure_def, Option.map_some, Option.bind_some, flushIn_coe,
    hfmaHw, hsat, Bool.false_eq_true, ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]

/-- Rule: `MagDyEst` scalar float-to-float `cvt`. -/
theorem rule_magCvtFloat {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {ty src : FTy} {a : SymTerm} {ma out : MagDyEst}
    (hm : m = {} ∨ m = { rnd := some .rn }) (hty : ty.packed = false) (hsrc : src.packed = false)
    (hchk : checkMagCvt ty.fmt ma out = true)
    (ha : ma.Holds unspecified env M0 src.fmt a) :
    out.Holds unspecified env M0 ty.fmt (.app1 (.cvtData none m (.flt ty) (.flt src) ty.width src.width) a) := by
  unfold checkMagCvt at hchk
  have hCheckOut := checkMagFit_out_nonneg (𝕜 := 𝕜) hchk
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vExact hv => ?_⟩
  obtain ⟨va, hva, hf⟩ := exactVal_app1_some rfl hv
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound ty hchk hxM hMxHi hxE
  have hExact : Fn1.evalVal M0 (.cvtData none m (.flt ty) (.flt src) ty.width src.width) va =
      some (.num ty.fmt (x : ExtReal 𝕜)) := by
    rcases hm with rfl | rfl
    · rw [PtxSem.Symbolic.Fn1.evalVal_cvtData_flt M0 {} rfl rfl rfl ty src hty hsrc rfl rfl va]
      simp [FP.scalar, hsrc, hxv]
    · rw [evalVal_cvtData_rn, PtxSem.Symbolic.Fn1.evalVal_cvtData_flt M0 {} rfl rfl rfl ty src hty hsrc rfl rfl va]
      simp [FP.scalar, hsrc, hxv]
  rw [hExact, Option.some.injEq] at hf; subst hf
  have hHw : hwCvtToFloat none m ty (.flt src) ty.width src.width vaHw =
      some (.num ty.fmt (rHw : ExtReal 𝕜)) := by
    rcases hm with rfl | rfl
    · rw [hwCvtToFloat_scalar ty src hty vaHw]; simp [FP.scalar, hsrc, hxvHw, hrHw]
    · rw [hwCvtToFloat_rn, hwCvtToFloat_scalar ty src hty vaHw]; simp [FP.scalar, hsrc, hxvHw, hrHw]
  refine ⟨x, rHw, Mx, .num ty.fmt rHw, ?_, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩
  simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
  apply fn1_hwEvalWithInf_of_some
  simpa [Fn1.hwEval] using hHw

/-- Rule: `MagDyEst` exact-condition `selp c a b` hull. -/
theorem rule_magSelpExact {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c a b : SymTerm} {ma mb out : MagDyEst}
    (hcNoR : c.noRounding = true)
    (hchk : checkMagSelpHull ma mb out = true)
    (ha : ma.Holds unspecified env M0 F a) (hb : mb.Holds unspecified env M0 F b) :
    out.Holds unspecified env M0 F (.app3 .selp c a b) := by
  simp only [checkMagSelpHull, MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hoM, hoA⟩, hoH⟩, hwM⟩, hwA⟩, hwH⟩ := hchk
  have hMle : max (ma.mag.toField : 𝕜) mb.mag.toField ≤ out.mag.toField := by
    simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hwM
  have hAle : max (ma.abs.toField : 𝕜) mb.abs.toField ≤ out.abs.toField := by
    simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hwA
  have hHle : max (ma.magHi.toField : 𝕜) mb.magHi.toField ≤ out.magHi.toField := by
    simpa [Dy.toField_max] using Dy.le_sound (𝕜 := 𝕜) hwH
  refine ⟨Dy.nonneg_sound hoM, Dy.nonneg_sound hoA, Dy.nonneg_sound hoH, fun vExact hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvHw : c.hwVal unspecified env M0 = some cv := by
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, ← exactVal_of_noRounding hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 vExact hbr
    have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg x) hxM
    refine ⟨x, xHw, Mx, vaHw, by simp [SymTerm.hwVal, hcvHw, h1, haHw], hxv, hxvHw, hxM,
      hMxHi.trans ((le_max_left _ _).trans hHle), ?_⟩
    have hm1 := mul_le_mul_of_nonneg_right ((le_max_left (ma.mag.toField : 𝕜) mb.mag.toField).trans hMle) hMx0
    have ha1 := (le_max_left (ma.abs.toField : 𝕜) mb.abs.toField).trans hAle
    linarith
  · obtain ⟨x, xHw, Mx, vbHw, hbHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := hb.2.2.2 vExact hbr
    have hMx0 : 0 ≤ Mx := le_trans (abs_nonneg x) hxM
    refine ⟨x, xHw, Mx, vbHw, by simp [SymTerm.hwVal, hcvHw, h1, hbHw], hxv, hxvHw, hxM,
      hMxHi.trans ((le_max_right _ _).trans hHle), ?_⟩
    have hm1 := mul_le_mul_of_nonneg_right ((le_max_right (ma.mag.toField : 𝕜) mb.mag.toField).trans hMle) hMx0
    have ha1 := (le_max_right (ma.abs.toField : 𝕜) mb.abs.toField).trans hAle
    linarith

/-! ## 6. Composable `Bf16WordHolds` & `ReadDef`/`FamilyDef` Replay Rules (Zero `sorry`) -/

/-- Rule: constant `0` is a valid 32-bit `bf16` word with both lanes equal to `0`. -/
theorem rule_bf16Word_constZero {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    Bf16WordHolds Dy.zero Dy.zero unspecified env M0 (.const 0) := by
  intro v hv
  simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hv
  subst hv
  have hdec0 : FP.ofVal (𝕜 := 𝕜) .bf16 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
    have h := decodeDy_sound (𝕜 := 𝕜) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
    simpa [Dy.toField] using h
  refine ⟨rfl, Or.inl ⟨0, rfl⟩, ?_, ?_⟩
  · intro u hu
    rw [Fn1.evalVal_lo_b32_int, Option.some.injEq] at hu; subst hu
    exact ⟨0, by simpa using hdec0, by simp, by simp⟩
  · intro u hu
    rw [Fn1.evalVal_hi_b32_int, Option.some.injEq] at hu; subst hu
    exact ⟨0, by simpa using hdec0, by simp, by simp⟩

/-- Rule: a direct `readWords r` word of a `.bf16` read `r` satisfies `Bf16WordHolds`. -/
theorem rule_bf16Word_read {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads env M0)
    {r : ReadSummary} (hr : r ∈ reads) {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hfin : ρ.negInf = false) (hnoR : x.noRounding = true)
    {dLo dHi : Dy} (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true) :
    Bf16WordHolds dLo dHi unspecified env M0 x := by
  simp only [checkRangeDy, Bool.and_eq_true] at hchk
  intro v hv
  rw [exactVal_of_noRounding hnoR] at hv
  refine ⟨by rw [hwVal_eq_evalVal unspecified env M0 x hnoR, hv],
    hreads.2.2.1 r hr x hx .bf16 ρ hρ v hv, ?_, ?_⟩
  · intro u hu
    have hloEval : (SymTerm.app1 (.lo .b32) x).evalVal env M0 = some u := by
      simp [SymTerm.evalVal, hv, hu]
    rcases hreads.1 r hr (.app1 (.lo .b32) x) (mem_readElements_of_word hx false) .bf16 ρ hρ u hloEval with
      ⟨hinf, _⟩ | ⟨val, hof, h1, h2⟩
    · simp [hfin] at hinf
    · exact ⟨val, hof, (Dy.leRat_sound hchk.1).trans h1, h2.trans (Dy.ratLe_sound hchk.2)⟩
  · intro u hu
    have hhiEval : (SymTerm.app1 (.hi .b32) x).evalVal env M0 = some u := by
      simp [SymTerm.evalVal, hv, hu]
    rcases hreads.1 r hr (.app1 (.hi .b32) x) (mem_readElements_of_word hx true) .bf16 ρ hρ u hhiEval with
      ⟨hinf, _⟩ | ⟨val, hof, h1, h2⟩
    · simp [hfin] at hinf
    · exact ⟨val, hof, (Dy.leRat_sound hchk.1).trans h1, h2.trans (Dy.ratLe_sound hchk.2)⟩

/-- Rule: `lo .b32 (pack .b32 a b)` or `hi .b32 (pack .b32 a b)` read as 16-bit float (`f16` / `bf16`)
recovers the corresponding operand's `DyEst`. -/
theorem rule_half32_pack32 {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (isHi : Bool) {F : FloatFormat} (hF : F = .fp16 ∨ F = .bf16) {a b : SymTerm} {ea eb : DyEst}
    (ha : ea.Holds unspecified env M0 F a) (hb : eb.Holds unspecified env M0 F b) :
    (if isHi then eb else ea).Holds unspecified env M0 F
      (.app1 (if isHi then .hi .b32 else .lo .b32) (.app2 (.pack .b32) a b)) := by
  let ty : FTy := if F = .fp16 then .f16x2 else .bf16x2
  have hty : ty = .f16x2 ∨ ty = .bf16x2 := by rcases hF with rfl | rfl <;> decide
  have hfmt : ty.fmt = F := by rcases hF with rfl | rfl <;> rfl
  have hp : ty.packed = true := by rcases hF with rfl | rfl <;> rfl
  have hpart : ty.part = .w16 := by rcases hF with rfl | rfl <;> rfl
  have hnn : (0 : 𝕜) ≤ (if isHi then eb else ea).rel.toField ∧
      (0 : 𝕜) ≤ (if isHi then eb else ea).abs.toField := by
    cases isHi <;> simp [ha.1, ha.2.1, hb.1, hb.2.1]
  refine ⟨hnn.1, hnn.2, fun vExact hv => ?_⟩
  have hnm1 : readsMath (.app1 (if isHi then .hi .b32 else .lo .b32) (.app2 (.pack .b32) a b)) = false := by
    cases isHi <;> rfl
  obtain ⟨wE, hwE, hHalfE⟩ := exactVal_app1_some hnm1 hv
  obtain ⟨vaE, vbE, hvaE, hvbE, hPackE⟩ := exactVal_app2_some rfl hwE
  obtain ⟨xa, xaHw, vaHw, haHw, hxaE, hxaH, hxaLo, hxaHi, hxaErr⟩ := ha.2.2 vaE hvaE
  obtain ⟨xb, xbHw, vbHw, hbHw, hxbE, hxbH, hxbLo, hxbHi, hxbErr⟩ := hb.2.2 vbE hvbE
  obtain ⟨wE', hwE', hElemE⟩ := evalVal_pack_elem env M0 ty hty vaE vbE
  rw [hwE', Option.some.injEq] at hPackE; subst hPackE
  obtain ⟨wH, hwH, hElemH⟩ := evalVal_pack_elem env M0 ty hty vaHw vbHw
  have hHalfEq : ∀ (w : Val 𝕜), Fn1.evalVal M0 (if isHi then .hi .b32 else .lo .b32) w = w.half .w16 isHi := by
    intro w
    cases isHi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases w with
      | int z => rw [Fn1.evalVal_lo_b32_int]; rfl
      | pair p q => rw [Fn1.evalVal_lo_b32_pair]; rfl
      | num f y =>
        simp [Fn1.evalVal, Fn1.isData, Fn1.instr, PackTy.part, PackTy.whole, Scratch.run, exec,
          Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.setOpt, RegFile.get, Val.half, withSome]
    | true =>
      simp only [↓reduceIte]
      cases w with
      | int z => rw [Fn1.evalVal_hi_b32_int]; rfl
      | pair p q => rw [Fn1.evalVal_hi_b32_pair]; rfl
      | num f y =>
        simp [Fn1.evalVal, Fn1.isData, Fn1.instr, PackTy.part, PackTy.whole, Scratch.run, exec,
          Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.setOpt, RegFile.get, Val.half, withSome]
  have hElemOfHalf : ∀ (w u : Val 𝕜), Fn1.evalVal M0 (if isHi then .hi .b32 else .lo .b32) w = some u →
      FP.ofVal F u = FP.elem ty isHi w := by
    intro w u hu
    rw [hHalfEq w] at hu
    simp [FP.elem, hp, hpart, hfmt, hu]
  have hHalfH_ex : ∃ uH, Fn1.evalVal M0 (if isHi then .hi .b32 else .lo .b32) wH = some uH := by
    rw [hHalfEq wH]
    have hne : FP.elem ty isHi wH ≠ none := by
      rw [hElemH isHi, hfmt]; cases isHi <;> simp [hxaH, hxbH]
    simp only [FP.elem, hp, hpart, ↓reduceIte] at hne
    cases hh : wH.half .w16 isHi with
    | none => simp [hh] at hne
    | some uH => exact ⟨uH, rfl⟩
  obtain ⟨uH, huH⟩ := hHalfH_ex
  have hOfE : FP.ofVal F vExact = FP.ofVal F (if isHi then vbE else vaE) := by
    rw [hElemOfHalf wE' vExact hHalfE, hElemE isHi, hfmt]
  have hOfH : FP.ofVal F uH = FP.ofVal F (if isHi then vbHw else vaHw) := by
    rw [hElemOfHalf wH uH huH, hElemH isHi, hfmt]
  have hHwTerm : (SymTerm.app1 (if isHi then .hi .b32 else .lo .b32) (.app2 (.pack .b32) a b)).hwVal
      unspecified env M0 = some uH := by
    have hPackHw : (SymTerm.app2 (.pack .b32) a b).hwVal unspecified env M0 = some wH := by
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b32) rfl, hwH]
    change ((SymTerm.app2 (.pack .b32) a b).hwVal unspecified env M0).bind
      (Fn1.hwEvalWithInf unspecified M0 (if isHi then .hi .b32 else .lo .b32)) = some uH
    rw [hPackHw, Option.bind_some]
    have hrnd : (if isHi then Fn1.hi .b32 else Fn1.lo .b32).rounds = false := by cases isHi <;> rfl
    rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hrnd, huH]
  cases isHi with
  | false => exact ⟨xa, xaHw, uH, hHwTerm, hOfE.trans hxaE, hOfH.trans hxaH, hxaLo, hxaHi, hxaErr⟩
  | true => exact ⟨xb, xbHw, uH, hHwTerm, hOfE.trans hxbE, hOfH.trans hxbH, hxbLo, hxbHi, hxbErr⟩

/-- Rule: `.lo .b64` or `.hi .b64` of a `familyReadOf` calling a 4-element `.bf16` 64-bit global read
definition `d ∈ S.familyDefs` satisfies `Bf16WordHolds`. -/
theorem rule_bf16Word_familyHalf64 {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified env M0) (hdreads : S.DefsReadsWithin env M0)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {r : ReadSummary} (hr : r ∈ d.reads)
    (hspan : r.span = 4) (hwd : r.width = .w64)
    (hbody : d.body = .app1 (.initCell .w64) r.addr)
    {ρ : InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hfin : ρ.negInf = false) (haddrNoR : r.addr.noRounding = true)
    {hi64 : Bool} {t k is : SymTerm}
    (htNoR : t.noRounding = true) (hkNoR : k.noRounding = true)
    (hisNoR : is.noRounding = true)
    (hisLen : idxListLen is = some d.indices.length)
    {dLo dHi : Dy} (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true) :
    Bf16WordHolds dLo dHi unspecified env M0
      (.app1 (if hi64 then .hi .b64 else .lo .b64) (.app3 (.familyReadOf d.group d.site d.part) t k is)) := by
  simp only [checkRangeDy, Bool.and_eq_true] at hchk
  have hbodyNoR : d.body.noRounding = true := by
    rw [hbody]; simp [SymTerm.noRounding, Fn1.rounds, haddrNoR]
  have hhalfNm : readsMath (.app1 (if hi64 then .hi .b64 else .lo .b64)
      (.app3 (.familyReadOf d.group d.site d.part) t k is)) = false := by
    cases hi64 <;> rfl
  have hhalfRounds : (if hi64 then Fn1.hi .b64 else Fn1.lo .b64).rounds = false := by
    cases hi64 <;> rfl
  intro v hv
  obtain ⟨vp, hvp, hhalf⟩ := exactVal_app1_some hhalfNm hv
  have hfamNm : readsMath (.app3 (.familyReadOf d.group d.site d.part) t k is) = false := rfl
  simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
    Option.bind_eq_bind] at hvp
  rw [readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, readExp_of_noRounding is hisNoR] at hvp
  cases htE : t.evalVal env M0 with
  | none => simp [htE] at hvp
  | some vt =>
    cases hkE : k.evalVal env M0 with
    | none => simp [htE, hkE] at hvp
    | some vk =>
      simp only [htE, hkE, Option.bind_some] at hvp
      cases vt <;> try (simp at hvp)
      cases vk <;> try (simp at hvp)
      rename_i tv kv
      cases hisE : is.indexInts env with
      | none => simp [hisE] at hvp
      | some isv =>
        simp only [hisE] at hvp
        have hisLenEq : isv.length = d.indices.length := indexInts_length_eq hisLen hisE
        have hfamRun := hruns.2.1 d hd tv kv isv hisLenEq
        have hfamReads := hdreads.2.1 d hd tv kv isv hisLenEq
        set env' := envAtIndices env d.depth tv kv d.indices isv
        rw [hfamRun.1, exactVal_of_noRounding hbodyNoR] at hvp
        have hfamHw : (SymTerm.app3 (.familyReadOf d.group d.site d.part) t k is).hwVal unspecified env M0 = some vp := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified env M0 t htNoR, htE,
            hwVal_eq_evalVal unspecified env M0 k hkNoR, hkE, hisE, Option.bind_eq_bind, Option.bind_some]
          rw [hfamRun.2, hwVal_eq_evalVal unspecified env' M0 d.body hbodyNoR, hvp]
        have hwordMem : SymTerm.app1 (if hi64 then .hi .b64 else .lo .b64) d.body ∈ readWords r := by
          unfold readWords
          rw [hbody, hspan, hwd]
          cases hi64 <;> simp
        have hwordEval : (SymTerm.app1 (if hi64 then .hi .b64 else .lo .b64) d.body).evalVal env' M0 = some v := by
          simp [SymTerm.evalVal, hvp, hhalf]
        refine ⟨?_, hfamReads.2.2.1 r hr _ hwordMem .bf16 ρ hρ v hwordEval, ?_, ?_⟩
        · change ((SymTerm.app3 (.familyReadOf d.group d.site d.part) t k is).hwVal unspecified env M0).bind
            (Fn1.hwEvalWithInf unspecified M0 (if hi64 then .hi .b64 else .lo .b64)) = some v
          rw [hfamHw, Option.bind_some, fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hhalfRounds, hhalf]
        · intro u hu
          have hloEval : (SymTerm.app1 (.lo .b32) (.app1 (if hi64 then .hi .b64 else .lo .b64) d.body)).evalVal env' M0 = some u := by
            simp [SymTerm.evalVal, hvp, hhalf, hu]
          rcases hfamReads.1 r hr _ (mem_readElements_of_word hwordMem false) .bf16 ρ hρ u hloEval with
            ⟨hinf, _⟩ | ⟨val, hof, h1, h2⟩
          · simp [hfin] at hinf
          · exact ⟨val, hof, (Dy.leRat_sound hchk.1).trans h1, h2.trans (Dy.ratLe_sound hchk.2)⟩
        · intro u hu
          have hhiEval : (SymTerm.app1 (.hi .b32) (.app1 (if hi64 then .hi .b64 else .lo .b64) d.body)).evalVal env' M0 = some u := by
            simp [SymTerm.evalVal, hvp, hhalf, hu]
          rcases hfamReads.1 r hr _ (mem_readElements_of_word hwordMem true) .bf16 ρ hρ u hhiEval with
            ⟨hinf, _⟩ | ⟨val, hof, h1, h2⟩
          · simp [hfin] at hinf
          · exact ⟨val, hof, (Dy.leRat_sound hchk.1).trans h1, h2.trans (Dy.ratLe_sound hchk.2)⟩

/-- Rule: a 2-element `.bf16` 32-bit `familyReadOf` calling a global read definition `d ∈ S.familyDefs`
satisfies `Bf16WordHolds`. -/
theorem rule_bf16Word_family32 {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified env M0) (hdreads : S.DefsReadsWithin env M0)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {r : ReadSummary} (hr : r ∈ d.reads)
    (hspan : r.span = 2) (hwd : r.width = .w32)
    (hbody : d.body = .app1 (.initCell .w32) r.addr)
    {ρ : InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hfin : ρ.negInf = false) (haddrNoR : r.addr.noRounding = true)
    {t k is : SymTerm}
    (htNoR : t.noRounding = true) (hkNoR : k.noRounding = true)
    (hisNoR : is.noRounding = true)
    (hisLen : idxListLen is = some d.indices.length)
    {dLo dHi : Dy} (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true) :
    Bf16WordHolds dLo dHi unspecified env M0
      (.app3 (.familyReadOf d.group d.site d.part) t k is) := by
  simp only [checkRangeDy, Bool.and_eq_true] at hchk
  have hbodyNoR : d.body.noRounding = true := by
    rw [hbody]; simp [SymTerm.noRounding, Fn1.rounds, haddrNoR]
  intro v hv
  have hfamNm : readsMath (.app3 (.familyReadOf d.group d.site d.part) t k is) = false := rfl
  simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
    Option.bind_eq_bind] at hv
  rw [readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, readExp_of_noRounding is hisNoR] at hv
  cases htE : t.evalVal env M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : k.evalVal env M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      simp only [htE, hkE, Option.bind_some] at hv
      cases vt <;> try (simp at hv)
      cases vk <;> try (simp at hv)
      rename_i tv kv
      cases hisE : is.indexInts env with
      | none => simp [hisE] at hv
      | some isv =>
        simp only [hisE] at hv
        have hisLenEq : isv.length = d.indices.length := indexInts_length_eq hisLen hisE
        have hfamRun := hruns.2.1 d hd tv kv isv hisLenEq
        have hfamReads := hdreads.2.1 d hd tv kv isv hisLenEq
        set env' := envAtIndices env d.depth tv kv d.indices isv
        rw [hfamRun.1, exactVal_of_noRounding hbodyNoR] at hv
        have hwordMem : d.body ∈ readWords r := by
          unfold readWords
          rw [hbody, hspan, hwd]
          simp
        refine ⟨?_, hfamReads.2.2.1 r hr d.body hwordMem .bf16 ρ hρ v hv, ?_, ?_⟩
        · simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified env M0 t htNoR, htE,
            hwVal_eq_evalVal unspecified env M0 k hkNoR, hkE, hisE, Option.bind_eq_bind, Option.bind_some]
          rw [hfamRun.2, hwVal_eq_evalVal unspecified env' M0 d.body hbodyNoR, hv]
        · intro u hu
          have hloEval : (SymTerm.app1 (.lo .b32) d.body).evalVal env' M0 = some u := by
            simp [SymTerm.evalVal, hv, hu]
          rcases hfamReads.1 r hr _ (mem_readElements_of_word hwordMem false) .bf16 ρ hρ u hloEval with
            ⟨hinf, _⟩ | ⟨val, hof, h1, h2⟩
          · simp [hfin] at hinf
          · exact ⟨val, hof, (Dy.leRat_sound hchk.1).trans h1, h2.trans (Dy.ratLe_sound hchk.2)⟩
        · intro u hu
          have hhiEval : (SymTerm.app1 (.hi .b32) d.body).evalVal env' M0 = some u := by
            simp [SymTerm.evalVal, hv, hu]
          rcases hfamReads.1 r hr _ (mem_readElements_of_word hwordMem true) .bf16 ρ hρ u hhiEval with
            ⟨hinf, _⟩ | ⟨val, hof, h1, h2⟩
          · simp [hfin] at hinf
          · exact ⟨val, hof, (Dy.leRat_sound hchk.1).trans h1, h2.trans (Dy.ratLe_sound hchk.2)⟩

/-- Rule: general `familyReadOf` call reusing a proved `WriteDyEst` bound on `d.body` across any `(t, k, is)`. -/
theorem rule_familyReadOf_write {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified env M0)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {t k is : SymTerm}
    (htNoR : t.noRounding = true) (hkNoR : k.noRounding = true) (hisNoR : is.noRounding = true)
    (hisLen : idxListLen is = some d.indices.length)
    {we : WriteDyEst}
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      we.Holds unspecified (envAtIndices env d.depth tv kv d.indices isv) M0 d.body) :
    we.Holds unspecified env M0 (.app3 (.familyReadOf d.group d.site d.part) t k is) := by
  have hfamNm : readsMath (.app3 (.familyReadOf d.group d.site d.part) t k is) = false := rfl
  have hvac (hnone : ∀ v, exactVal env M0 (.app3 (.familyReadOf d.group d.site d.part) t k is) = some v → False) :
      we.Holds unspecified env M0 (.app3 (.familyReadOf d.group d.site d.part) t k is) :=
    writeDyEst_env_lift (fun v hv => (hnone v hv).elim)
      (hbody 0 0 (List.replicate d.indices.length 0) (by simp))
  cases htE : t.evalVal env M0 with
  | none =>
    apply hvac; intro v hv
    simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
      readExp_of_noRounding t htNoR, htE, Option.bind_eq_bind, Option.bind_none] at hv
    cases hv
  | some vt =>
    cases hkE : k.evalVal env M0 with
    | none =>
      apply hvac; intro v hv
      simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
        readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, htE, hkE,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hv
      cases hv
    | some vk =>
      cases vt with
      | num _ _ | pair _ _ =>
        apply hvac; intro v hv
        simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
          readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, htE, hkE,
          Option.bind_eq_bind, Option.bind_some] at hv
        cases hv
      | int tv =>
        cases vk with
        | num _ _ | pair _ _ =>
          apply hvac; intro v hv
          simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
            readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, htE, hkE,
            Option.bind_eq_bind, Option.bind_some] at hv
          cases hv
        | int kv =>
          cases hisE : is.indexInts env with
          | none =>
            apply hvac; intro v hv
            simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
              readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, readExp_of_noRounding is hisNoR,
              htE, hkE, hisE, Option.bind_eq_bind, Option.bind_some] at hv
            cases hv
          | some isv =>
            have hisLenEq : isv.length = d.indices.length := indexInts_length_eq hisLen hisE
            have hfamRun := hruns.2.1 d hd tv kv isv hisLenEq
            apply writeDyEst_env_lift _ (hbody tv kv isv hisLenEq)
            intro v hv
            simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
              readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, readExp_of_noRounding is hisNoR,
              htE, hkE, hisE, Option.bind_eq_bind, Option.bind_some] at hv
            refine ⟨hfamRun.1 ▸ hv, ?_⟩
            simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified env M0 t htNoR, htE,
              hwVal_eq_evalVal unspecified env M0 k hkNoR, hkE, hisE, Option.bind_eq_bind, Option.bind_some]
            exact hfamRun.2

/-- Rule: constant `0` is a valid 64-bit quad of four `bf16` zeros. -/
theorem rule_bf16Quad_constZero {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    Bf16QuadHolds Dy.zero Dy.zero unspecified env M0 (.const 0) := by
  have hdec0 : FP.ofVal (𝕜 := 𝕜) .bf16 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
    have h := decodeDy_sound (𝕜 := 𝕜) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
    simpa [Dy.toField] using h
  have hhalf (fn : Fn1) (hnm : readsMath (.app1 fn (.const 0)) = false) (hr : fn.rounds = false)
      (he : fn.evalVal M0 (.int 0) = some (.int 0)) :
      Bf16WordHolds Dy.zero Dy.zero unspecified env M0 (.app1 fn (.const 0)) := by
    intro v hv
    obtain ⟨v0, hv0, hfn⟩ := exactVal_app1_some hnm hv
    simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hv0; subst hv0
    rw [he, Option.some.injEq] at hfn; subst hfn
    refine ⟨?_, Or.inl ⟨0, rfl⟩, ?_, ?_⟩
    · simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some,
        fn1_hwEvalWithInf_of_rounds_false unspecified M0 fn hr, he]
    · intro u hu; rw [Fn1.evalVal_lo_b32_int, Option.some.injEq] at hu; subst hu
      exact ⟨0, by simpa using hdec0, by simp, by simp⟩
    · intro u hu; rw [Fn1.evalVal_hi_b32_int, Option.some.injEq] at hu; subst hu
      exact ⟨0, by simpa using hdec0, by simp, by simp⟩
  exact ⟨hhalf (.lo .b64) rfl rfl rfl, hhalf (.hi .b64) rfl rfl rfl⟩

/-- Rule: a 4-element `.bf16` 64-bit `familyReadOf` satisfies `Bf16QuadHolds`. -/
theorem rule_bf16Quad_family {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified env M0) (hdreads : S.DefsReadsWithin env M0)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {r : ReadSummary} (hr : r ∈ d.reads)
    (hspan : r.span = 4) (hwd : r.width = .w64)
    (hbody : d.body = .app1 (.initCell .w64) r.addr)
    {ρ : InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hfin : ρ.negInf = false) (haddrNoR : r.addr.noRounding = true)
    {t k is : SymTerm}
    (htNoR : t.noRounding = true) (hkNoR : k.noRounding = true) (hisNoR : is.noRounding = true)
    (hisLen : idxListLen is = some d.indices.length)
    {dLo dHi : Dy} (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true) :
    Bf16QuadHolds dLo dHi unspecified env M0 (.app3 (.familyReadOf d.group d.site d.part) t k is) :=
  ⟨rule_bf16Word_familyHalf64 hruns hdreads hd hr hspan hwd hbody hρ hfin haddrNoR (hi64 := false) htNoR hkNoR hisNoR hisLen hchk,
   rule_bf16Word_familyHalf64 hruns hdreads hd hr hspan hwd hbody hρ hfin haddrNoR (hi64 := true) htNoR hkNoR hisNoR hisLen hchk⟩

/-- Rule: exact-condition `selp c a b` hull over `Bf16QuadHolds`. -/
theorem rule_bf16Quad_selp {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {c a b : SymTerm} {loA hiA loB hiB lo hi : Dy}
    (hcNoR : c.noRounding = true)
    (hchk : checkWordHull loA hiA loB hiB lo hi = true)
    (ha : Bf16QuadHolds loA hiA unspecified env M0 a)
    (hb : Bf16QuadHolds loB hiB unspecified env M0 b) :
    Bf16QuadHolds lo hi unspecified env M0 (.app3 .selp c a b) := by
  simp only [checkWordHull, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hloA, hloB⟩, hhiA⟩, hhiB⟩ := hchk
  have hside (fn : Fn1) (hnmS : readsMath (.app1 fn (.app3 .selp c a b)) = false)
      (hnmA : readsMath (.app1 fn a) = false) (hnmB : readsMath (.app1 fn b) = false)
      (hA : Bf16WordHolds loA hiA unspecified env M0 (.app1 fn a))
      (hB : Bf16WordHolds loB hiB unspecified env M0 (.app1 fn b)) :
      Bf16WordHolds lo hi unspecified env M0 (.app1 fn (.app3 .selp c a b)) := by
    intro v hv
    obtain ⟨vp, hvp, hfn⟩ := exactVal_app1_some hnmS hv
    obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hvp
    have hcvHw : c.hwVal unspecified env M0 = some cv := by
      rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, ← exactVal_of_noRounding hcNoR, hcv]
    split_ifs at hbr with h1
    · have hvA : exactVal env M0 (.app1 fn a) = some v := by
        simp only [exactVal, readExp_of_readsMath_false hnmA, readExpChildren, SymTerm.evalVal,
          Option.bind_eq_bind, Option.bind_eq_some_iff]
        exact ⟨vp, hbr, hfn⟩
      obtain ⟨haHw, hword, hlo, hhi⟩ := hA v hvA
      refine ⟨?_, hword, ?_, ?_⟩
      · simpa only [SymTerm.hwVal, hcvHw, Option.bind_eq_bind, Option.bind_some, h1, ↓reduceIte] using haHw
      · intro u hu; obtain ⟨val, hof, h1', h2'⟩ := hlo u hu
        exact ⟨val, hof, (Dy.le_sound hloA).trans h1', h2'.trans (Dy.le_sound hhiA)⟩
      · intro u hu; obtain ⟨val, hof, h1', h2'⟩ := hhi u hu
        exact ⟨val, hof, (Dy.le_sound hloA).trans h1', h2'.trans (Dy.le_sound hhiA)⟩
    · have hvB : exactVal env M0 (.app1 fn b) = some v := by
        simp only [exactVal, readExp_of_readsMath_false hnmB, readExpChildren, SymTerm.evalVal,
          Option.bind_eq_bind, Option.bind_eq_some_iff]
        exact ⟨vp, hbr, hfn⟩
      obtain ⟨hbHw, hword, hlo, hhi⟩ := hB v hvB
      refine ⟨?_, hword, ?_, ?_⟩
      · simpa only [SymTerm.hwVal, hcvHw, Option.bind_eq_bind, Option.bind_some, h1, ↓reduceIte] using hbHw
      · intro u hu; obtain ⟨val, hof, h1', h2'⟩ := hlo u hu
        exact ⟨val, hof, (Dy.le_sound hloB).trans h1', h2'.trans (Dy.le_sound hhiB)⟩
      · intro u hu; obtain ⟨val, hof, h1', h2'⟩ := hhi u hu
        exact ⟨val, hof, (Dy.le_sound hloB).trans h1', h2'.trans (Dy.le_sound hhiB)⟩
  exact ⟨hside (.lo .b64) rfl rfl rfl ha.1 hb.1, hside (.hi .b64) rfl rfl rfl ha.2 hb.2⟩

/-- Rule: exact-condition `selp c a b` hull over `Bf16WordHolds`. -/
theorem rule_bf16Word_selp {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {c a b : SymTerm} {loA hiA loB hiB lo hi : Dy}
    (hcNoR : c.noRounding = true)
    (hchk : checkWordHull loA hiA loB hiB lo hi = true)
    (ha : Bf16WordHolds loA hiA unspecified env M0 a)
    (hb : Bf16WordHolds loB hiB unspecified env M0 b) :
    Bf16WordHolds lo hi unspecified env M0 (.app3 .selp c a b) := by
  simp only [checkWordHull, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hloA, hloB⟩, hhiA⟩, hhiB⟩ := hchk
  intro v hv
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvHw : c.hwVal unspecified env M0 = some cv := by
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, ← exactVal_of_noRounding hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨haHw, hword, hlo, hhi⟩ := ha v hbr
    refine ⟨by simp [SymTerm.hwVal, hcvHw, h1, haHw], hword, ?_, ?_⟩
    · intro u hu; obtain ⟨val, hof, h1', h2'⟩ := hlo u hu
      exact ⟨val, hof, (Dy.le_sound hloA).trans h1', h2'.trans (Dy.le_sound hhiA)⟩
    · intro u hu; obtain ⟨val, hof, h1', h2'⟩ := hhi u hu
      exact ⟨val, hof, (Dy.le_sound hloA).trans h1', h2'.trans (Dy.le_sound hhiA)⟩
  · obtain ⟨hbHw, hword, hlo, hhi⟩ := hb v hbr
    refine ⟨by simp [SymTerm.hwVal, hcvHw, h1, hbHw], hword, ?_, ?_⟩
    · intro u hu; obtain ⟨val, hof, h1', h2'⟩ := hlo u hu
      exact ⟨val, hof, (Dy.le_sound hloB).trans h1', h2'.trans (Dy.le_sound hhiB)⟩
    · intro u hu; obtain ⟨val, hof, h1', h2'⟩ := hhi u hu
      exact ⟨val, hof, (Dy.le_sound hloB).trans h1', h2'.trans (Dy.le_sound hhiB)⟩

/-- Rule: bf16 low-half widening `x << 16` from ANY `Bf16WordHolds` term `x`. -/
theorem rule_widenShl_word {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {x : SymTerm} {lo hi : Dy} (bas : Basic) {out : DyEst}
    (hchk : checkLeafDy lo hi out = true)
    (hx : Bf16WordHolds lo hi unspecified env M0 x) :
    out.Holds unspecified env M0 .fp32 (.app2 (.shl ⟨bas, .w32⟩) x (.const 16)) := by
  simp only [checkLeafDy, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vExact hv => ?_⟩
  obtain ⟨vx, _, hvx, hc, hshl⟩ := exactVal_app2_some rfl hv
  simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hc; subst hc
  obtain ⟨hxHw, hword, hlo, _⟩ := hx vx hvx
  obtain ⟨u, hu, hofEq⟩ := widen_shl env M0 bas hword hshl
  obtain ⟨val, hof, hvLo, hvHi⟩ := hlo u hu
  rw [hof] at hofEq
  refine ⟨val, val, vExact, ?_, hofEq, hofEq,
    (Dy.le_sound hLo).trans hvLo, hvHi.trans (Dy.le_sound hHi), ?_⟩
  · simp only [SymTerm.hwVal, hxHw, Option.bind_eq_bind, Option.bind_some]
    rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.shl ⟨bas, .w32⟩) rfl, hshl]
  · rw [sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg val)) (Dy.nonneg_sound hA)

/-- Rule: bf16 high-half widening `x & 0xFFFF0000` from ANY `Bf16WordHolds` term `x`. -/
theorem rule_widenAnd_word {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {x : SymTerm} {lo hi : Dy} (bas : Basic) {out : DyEst}
    (hchk : checkLeafDy lo hi out = true)
    (hx : Bf16WordHolds lo hi unspecified env M0 x) :
    out.Holds unspecified env M0 .fp32 (.app2 (.ibin .and ⟨bas, .w32⟩) x (.const 0xFFFF0000)) := by
  simp only [checkLeafDy, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vExact hv => ?_⟩
  obtain ⟨vx, _, hvx, hc, hand⟩ := exactVal_app2_some rfl hv
  simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hc; subst hc
  obtain ⟨hxHw, hword, _, hhi⟩ := hx vx hvx
  obtain ⟨u, hu, hofEq⟩ := widen_and env M0 bas hword hand
  obtain ⟨val, hof, hvLo, hvHi⟩ := hhi u hu
  rw [hof] at hofEq
  refine ⟨val, val, vExact, ?_, hofEq, hofEq,
    (Dy.le_sound hLo).trans hvLo, hvHi.trans (Dy.le_sound hHi), ?_⟩
  · simp only [SymTerm.hwVal, hxHw, Option.bind_eq_bind, Option.bind_some]
    rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.ibin .and ⟨bas, .w32⟩) rfl, hand]
  · rw [sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg val)) (Dy.nonneg_sound hA)

/-! ## 6. Outward Dyadic Power, Integer Bounds, Opaque Terms, Global-Agree Calls, Sum Folds & Write Composition -/

/-- Outward (upward) rounding of a nonnegative dyadic to at most `53` mantissa bits.
For non-positive mantissas, returns `d` unchanged. Sound: `d.toField ≤ (roundUpDy d).toField`. -/
def roundUpDy (d : Dy) : Dy :=
  if d.m ≤ 0 then d
  else
    let bits := d.m.natAbs.log2
    if bits ≤ 52 then d
    else
      let sh := bits - 52
      let step : Int := (2 ^ sh : Nat)
      ⟨(d.m + step - 1) / step, d.e + (sh : Int)⟩

theorem roundUpDy_sound (d : Dy) : (d.toField : 𝕜) ≤ (roundUpDy d).toField := by
  unfold roundUpDy
  split_ifs
  · exact le_rfl
  · dsimp only
    split_ifs
    · exact le_rfl
    · simp only [Dy.toField]
      set sh := d.m.natAbs.log2 - 52
      set step : Int := Int.ofNat (2 ^ sh)
      have hstepPos : (0 : ℤ) < step := by
        change (0 : ℤ) < ((2 ^ sh : Nat) : ℤ)
        positivity
      have hmul : d.m ≤ ((d.m + step - 1) / step) * step := by
        have hdiv : step * ((d.m + step - 1) / step) + (d.m + step - 1) % step = d.m + step - 1 :=
          Int.mul_ediv_add_emod (d.m + step - 1) step
        have hmod : (d.m + step - 1) % step < step := Int.emod_lt_of_pos _ hstepPos
        linarith
      have hmulK : (d.m : 𝕜) ≤ ((((d.m + step - 1) / step : ℤ) : 𝕜)) * (2 : 𝕜) ^ (sh : ℤ) := by
        have hcast : (d.m : 𝕜) ≤ ((((d.m + step - 1) / step) * step : ℤ) : 𝕜) := by exact_mod_cast hmul
        have hstepK : (step : 𝕜) = (2 : 𝕜) ^ (sh : ℤ) := by
          simp [step, zpow_natCast]
        simpa [Int.cast_mul, hstepK] using hcast
      have hpowPos : (0 : 𝕜) ≤ (2 : 𝕜) ^ d.e := le_of_lt (zpow_pos (by norm_num) d.e)
      have h2ne : (2 : 𝕜) ≠ 0 := by norm_num
      calc (d.m : 𝕜) * (2 : 𝕜) ^ d.e
          ≤ ((((d.m + step - 1) / step : ℤ) : 𝕜) * (2 : 𝕜) ^ (sh : ℤ)) * (2 : 𝕜) ^ d.e :=
            mul_le_mul_of_nonneg_right hmulK hpowPos
        _ = (((d.m + step - 1) / step : ℤ) : 𝕜) * ((2 : 𝕜) ^ d.e * (2 : 𝕜) ^ (sh : ℤ)) := by ring
        _ = (((d.m + step - 1) / step : ℤ) : 𝕜) * (2 : 𝕜) ^ (d.e + (sh : ℤ)) := by
            rw [zpow_add₀ h2ne]

theorem roundUpDy_nonneg {d : Dy} (hd : (0 : 𝕜) ≤ d.toField) : (0 : 𝕜) ≤ (roundUpDy d).toField :=
  le_trans hd (roundUpDy_sound d)

/-- O(log n) outward-rounded dyadic upper bound for `base ^ n` (`n < 2 ^ fuel`). -/
def dyPowUpFuel : Nat → Dy → Nat → Dy
  | _, _, 0 => Dy.one
  | 0, _, _ => Dy.zero
  | fuel + 1, base, n =>
    let half := dyPowUpFuel fuel base (n / 2)
    let sq := roundUpDy (half.mul half)
    if n % 2 == 1 then roundUpDy (sq.mul base) else sq

theorem dyPowUpFuel_sound {base : Dy} (hb : (0 : 𝕜) ≤ base.toField) :
    ∀ (fuel n : Nat), n < 2 ^ fuel → (base.toField : 𝕜) ^ n ≤ (dyPowUpFuel fuel base n).toField := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by omega
    subst hn0; simp [dyPowUpFuel, Dy.toField, Dy.one]
  | succ fuel ih =>
    intro n hn
    cases n with
    | zero => simp [dyPowUpFuel, Dy.toField, Dy.one]
    | succ m =>
      have hhalfLt : (m + 1) / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ihH := ih ((m + 1) / 2) hhalfLt
      have hbPow0 : (0 : 𝕜) ≤ (base.toField : 𝕜) ^ ((m + 1) / 2) := pow_nonneg hb _
      have hH0 : (0 : 𝕜) ≤ (dyPowUpFuel fuel base ((m + 1) / 2)).toField := le_trans hbPow0 ihH
      have hsq : (base.toField : 𝕜) ^ ((m + 1) / 2 + (m + 1) / 2) ≤
          (roundUpDy ((dyPowUpFuel fuel base ((m + 1) / 2)).mul (dyPowUpFuel fuel base ((m + 1) / 2)))).toField := by
        rw [pow_add]
        calc (base.toField : 𝕜) ^ ((m + 1) / 2) * (base.toField : 𝕜) ^ ((m + 1) / 2)
            ≤ (dyPowUpFuel fuel base ((m + 1) / 2)).toField * (dyPowUpFuel fuel base ((m + 1) / 2)).toField :=
              mul_le_mul ihH ihH hbPow0 hH0
          _ = ((dyPowUpFuel fuel base ((m + 1) / 2)).mul (dyPowUpFuel fuel base ((m + 1) / 2))).toField :=
              (Dy.toField_mul _ _).symm
          _ ≤ _ := roundUpDy_sound _
      simp only [dyPowUpFuel]
      split_ifs with hodd
      · have hmod : (m + 1) % 2 = 1 := by simpa using hodd
        have hdecomp : m + 1 = ((m + 1) / 2 + (m + 1) / 2) + 1 := by omega
        conv_lhs => rw [hdecomp, pow_succ]
        calc (base.toField : 𝕜) ^ ((m + 1) / 2 + (m + 1) / 2) * base.toField
            ≤ (roundUpDy ((dyPowUpFuel fuel base ((m + 1) / 2)).mul (dyPowUpFuel fuel base ((m + 1) / 2)))).toField * base.toField :=
              mul_le_mul_of_nonneg_right hsq hb
          _ = ((roundUpDy ((dyPowUpFuel fuel base ((m + 1) / 2)).mul (dyPowUpFuel fuel base ((m + 1) / 2)))).mul base).toField :=
              (Dy.toField_mul _ _).symm
          _ ≤ _ := roundUpDy_sound _
      · have hmod : (m + 1) % 2 = 0 := by
          have : (m + 1) % 2 ≠ 1 := by intro heq; simp [heq] at hodd
          omega
        have hdecomp : m + 1 = (m + 1) / 2 + (m + 1) / 2 := by omega
        conv_lhs => rw [hdecomp]
        exact hsq

/-! ### Decidable Sound Integer Interval Bounds (`intBounds`) -/

/-- Sound kernel-reducible integer interval evaluator over `S`'s integer parameters & sregs. -/
def intBounds (S : KernelNumericsSummary) : SymTerm → Option (ℤ × ℤ)
  | .const z => some (z, z)
  | .var (.param off wd) => S.intParamRange off wd
  | .var (.sreg r) => (S.sregRanges.find? fun x => x.1 == r).map fun (_, lo, hi) => (lo, hi)
  | .app1 (.cvt _ st _ dt dw) a => do
    let (lo, hi) ← intBounds S a
    let minBits := min st.bits (min dt.bits dw.bits)
    let cap : ℤ := 2 ^ (minBits - 1)
    if 0 ≤ lo && hi < cap then some (lo, hi) else none
  | .app2 (.ibin op t) a b => do
    let (la, ha) ← intBounds S a
    let (lb, hb) ← intBounds S b
    let cap : ℤ := 2 ^ (t.width.bits - 1)
    if !(0 ≤ la && ha < cap && 0 ≤ lb && hb < cap) then none
    else match op with
      | .add => if ha + hb < cap then some (la + lb, ha + hb) else none
      | .sub => if 0 ≤ la - hb && ha - lb < cap then some (la - hb, ha - lb) else none
      | .max => some (max la lb, max ha hb)
      | .min => some (min la lb, min ha hb)
      | .mulLo => if ha * hb < cap then some (la * lb, ha * hb) else none
      | _ => none
  | .app3 .selp _ a b => do
    let (la, ha) ← intBounds S a
    let (lb, hb) ← intBounds S b
    some (min la lb, max ha hb)
  | _ => none

private theorem int_lt_pow_bits (w : Width) {z : ℤ} (hlt : z < 2 ^ (w.bits - 1)) : z < 2 ^ w.bits := by
  have hbits : w.bits ≥ 1 := by cases w <;> decide
  have heq : w.bits = (w.bits - 1) + 1 := by omega
  have hpos : (0 : ℤ) < 2 ^ (w.bits - 1) := pow_pos (by decide) _
  have h2 : (2 : ℤ) ^ (w.bits - 1) < 2 ^ w.bits := by
    conv_rhs => rw [heq, pow_succ]
    omega
  omega

private theorem toSigned_of_nonneg_lt (w : Width) {z : ℤ} (hlt : z < 2 ^ (w.bits - 1)) :
    toSigned w z = z := by
  unfold toSigned
  have hnot : ¬ (2 ^ (w.bits - 1) ≤ z) := by omega
  simp [hnot]

private theorem itype_read_of_nonneg_lt (t : ITy) {z : ℤ} (h0 : 0 ≤ z) (hlt : z < 2 ^ (t.width.bits - 1)) :
    t.read z = z := by
  unfold ITy.read
  cases hb : t.basic with
  | s => simp [toSigned_of_nonneg_lt t.width hlt]
  | u | b | f => simp [Int.emod_eq_of_lt h0 (int_lt_pow_bits t.width hlt)]

theorem intBounds_sound {S : KernelNumericsSummary} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hp : S.ParamsWithin env M0) :
    ∀ {t : SymTerm} {lo hi : ℤ}, intBounds S t = some (lo, hi) →
      ∀ v, t.evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  intro t
  induction t with
  | const c =>
    intro lo hi hb v hv
    simp only [intBounds, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [SymTerm.evalVal, Option.some.injEq] at hv; subst hv
    exact ⟨c, rfl, le_rfl, le_rfl⟩
  | var x =>
    intro lo hi hb v hv
    cases x with
    | param off wd => exact hp.2.1 off wd lo hi hb v hv
    | sreg r =>
      simp only [intBounds, Option.map_eq_some_iff] at hb
      obtain ⟨⟨r', lo', hi'⟩, hfind, hmk⟩ := hb
      have hmem := List.mem_of_find?_eq_some hfind
      have hreq : r' = r := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      injection hmk with hlo hhi; subst hreq hlo hhi
      exact hp.2.2.1 r' lo' hi' hmem v hv
    | _ => simp [intBounds] at hb
  | unknown => intro _ _ hb _ _; simp [intBounds] at hb
  | app1 f a iha =>
    intro lo hi hb v hv
    cases f with
    | cvt ss st sd dt dw =>
      simp only [intBounds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨⟨la, ha⟩, hba, hcond⟩ := hb
      cases hok : (0 ≤ la && ha < (2 : ℤ) ^ (min st.bits (min dt.bits dw.bits) - 1)) with
      | false => simp [hok] at hcond
      | true =>
        simp only [hok, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcond
        obtain ⟨rfl, rfl⟩ := hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, hfn⟩ := hv
        obtain ⟨za, rfl, hza1, hza2⟩ := iha hba va hva
        have hmin1 : min st.bits (min dt.bits dw.bits) ≤ st.bits := Nat.min_le_left _ _
        have hmin2 : min st.bits (min dt.bits dw.bits) ≤ dt.bits := (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
        have hmin3 : min st.bits (min dt.bits dw.bits) ≤ dw.bits := (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
        have hza0 : 0 ≤ za := le_trans hok.1 hza1
        have hcap_le (w : Width) (hw : min st.bits (min dt.bits dw.bits) ≤ w.bits) : za < 2 ^ (w.bits - 1) := by
          have hpow : (2 : ℤ) ^ (min st.bits (min dt.bits dw.bits) - 1) ≤ 2 ^ (w.bits - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          omega
        have hltS := hcap_le st hmin1
        have hltD := hcap_le dt hmin2
        have hltW := hcap_le dw hmin3
        have hmodS : za % (2 ^ st.bits : ℤ) = za := Int.emod_eq_of_lt hza0 (int_lt_pow_bits st hltS)
        have hmodD : za % (2 ^ dt.bits : ℤ) = za := Int.emod_eq_of_lt hza0 (int_lt_pow_bits dt hltD)
        have hmodW : za % (2 ^ dw.bits : ℤ) = za := Int.emod_eq_of_lt hza0 (int_lt_pow_bits dw hltW)
        have htsS : toSigned st za = za := toSigned_of_nonneg_lt st hltS
        have htsD : toSigned dt za = za := toSigned_of_nonneg_lt dt hltD
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq] at hfn
        rw [hmodS] at hfn
        have hr : (if ss then toSigned st za else za) % (2 ^ dt.bits : ℤ) = za := by
          cases ss <;> simp [htsS, hmodD]
        rw [hr] at hfn
        have hout : (if sd ∧ dw ≠ dt then toSigned dt za else za) % (2 ^ dw.bits : ℤ) = za := by
          split_ifs <;> simp [htsD, hmodW]
        rw [hout] at hfn; subst hfn
        exact ⟨za, rfl, hza1, hza2⟩
    | _ => simp [intBounds] at hb
  | app2 f a b iha ihb =>
    intro lo hi hb v hv
    cases f with
    | ibin op ty =>
      simp only [intBounds, Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
      obtain ⟨⟨la, ha⟩, hba, ⟨lb, hb'⟩, hbb, hrest⟩ := hb
      cases hok : (0 ≤ la && ha < (2 : ℤ) ^ (ty.width.bits - 1) && 0 ≤ lb && hb' < (2 : ℤ) ^ (ty.width.bits - 1)) with
      | false => simp [hok] at hrest
      | true =>
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨hla0, hhaCap⟩, hlb0⟩, hhbCap⟩ := hok
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
        obtain ⟨za, rfl, hza1, hza2⟩ := iha hba va hva
        obtain ⟨zb, rfl, hzb1, hzb2⟩ := ihb hbb vb hvb
        have hza0 : 0 ≤ za := le_trans hla0 hza1
        have hzb0 : 0 ≤ zb := le_trans hlb0 hzb1
        have hzaCap : za < 2 ^ (ty.width.bits - 1) := lt_of_le_of_lt hza2 hhaCap
        have hzbCap : zb < 2 ^ (ty.width.bits - 1) := lt_of_le_of_lt hzb2 hhbCap
        have hra : ty.read za = za := itype_read_of_nonneg_lt ty hza0 hzaCap
        have hrb : ty.read zb = zb := itype_read_of_nonneg_lt ty hzb0 hzbCap
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra, hrb] at hfn
        cases op with
        | add =>
          dsimp only at hrest
          split_ifs at hrest with hsum
          injection hrest with hp'; injection hp' with hlo hhi; subst hlo hhi
          have hlt : za + zb < 2 ^ (ty.width.bits - 1) := by omega
          have hmod : (za + zb) % (2 ^ ty.width.bits : ℤ) = za + zb :=
            Int.emod_eq_of_lt (by omega) (int_lt_pow_bits ty.width hlt)
          simp only [IBin.eval, Option.map_some, hmod, Option.some.injEq] at hfn; subst hfn
          exact ⟨za + zb, rfl, by omega, by omega⟩
        | sub =>
          dsimp only at hrest
          split_ifs at hrest with hsub
          injection hrest with hp'; injection hp' with hlo hhi; subst hlo hhi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsub
          have h0 : 0 ≤ za - zb := by omega
          have hlt : za - zb < 2 ^ (ty.width.bits - 1) := by omega
          have hmod : (za - zb) % (2 ^ ty.width.bits : ℤ) = za - zb :=
            Int.emod_eq_of_lt h0 (int_lt_pow_bits ty.width hlt)
          simp only [IBin.eval, Option.map_some, hmod, Option.some.injEq] at hfn; subst hfn
          exact ⟨za - zb, rfl, by omega, by omega⟩
        | max =>
          dsimp only at hrest
          injection hrest with hp'; injection hp' with hlo hhi; subst hlo hhi
          have h0 : 0 ≤ max za zb := le_max_of_le_left hza0
          have hlt : max za zb < 2 ^ (ty.width.bits - 1) := max_lt hzaCap hzbCap
          have hmod : max za zb % (2 ^ ty.width.bits : ℤ) = max za zb := Int.emod_eq_of_lt h0 (int_lt_pow_bits ty.width hlt)
          simp only [IBin.eval, Option.map_some, hmod, Option.some.injEq] at hfn; subst hfn
          exact ⟨max za zb, rfl, max_le_max hza1 hzb1, max_le_max hza2 hzb2⟩
        | min =>
          dsimp only at hrest
          injection hrest with hp'; injection hp' with hlo hhi; subst hlo hhi
          have h0 : 0 ≤ min za zb := le_min hza0 hzb0
          have hlt : min za zb < 2 ^ (ty.width.bits - 1) := lt_of_le_of_lt (min_le_left _ _) hzaCap
          have hmod : min za zb % (2 ^ ty.width.bits : ℤ) = min za zb := Int.emod_eq_of_lt h0 (int_lt_pow_bits ty.width hlt)
          simp only [IBin.eval, Option.map_some, hmod, Option.some.injEq] at hfn; subst hfn
          exact ⟨min za zb, rfl, min_le_min hza1 hzb1, min_le_min hza2 hzb2⟩
        | mulLo =>
          dsimp only at hrest
          split_ifs at hrest with hmul
          injection hrest with hp'; injection hp' with hlo hhi; subst hlo hhi
          have h0 : 0 ≤ za * zb := mul_nonneg hza0 hzb0
          have hle1 : la * lb ≤ za * zb := mul_le_mul hza1 hzb1 hlb0 hza0
          have hle2 : za * zb ≤ ha * hb' := mul_le_mul hza2 hzb2 hzb0 (le_trans hza0 hza2)
          have hlt : za * zb < 2 ^ (ty.width.bits - 1) := lt_of_le_of_lt hle2 hmul
          have hmod : (za * zb) % (2 ^ ty.width.bits : ℤ) = za * zb := Int.emod_eq_of_lt h0 (int_lt_pow_bits ty.width hlt)
          simp only [IBin.eval, Option.map_some, hmod, Option.some.injEq] at hfn; subst hfn
          exact ⟨za * zb, rfl, hle1, hle2⟩
        | _ => cases hrest
    | _ => simp [intBounds] at hb
  | app3 f c a b _ iha ihb =>
    intro lo hi hb v hv
    cases f with
    | selp =>
      simp only [intBounds, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨⟨la, ha⟩, hba, ⟨lb, hb'⟩, hbb, rfl, rfl⟩ := hb
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨cv, _, hbr⟩ := hv
      split_ifs at hbr with h1
      · obtain ⟨za, rfl, h1', h2'⟩ := iha hba v hbr
        exact ⟨za, rfl, le_trans (min_le_left _ _) h1', le_trans h2' (le_max_left _ _)⟩
      · obtain ⟨zb, rfl, h1', h2'⟩ := ihb hbb v hbr
        exact ⟨zb, rfl, le_trans (min_le_right _ _) h1', le_trans h2' (le_max_right _ _)⟩
    | _ => simp [intBounds] at hb

/-! ### Opaque Term Rules (`S0.b32[...]` / `unknown`) -/

def WriteDyEst.nonnegB : WriteDyEst → Bool
  | .exact => true
  | .one _ e none => e.rel.nonneg && e.abs.nonneg
  | .one _ e (some m) => e.rel.nonneg && e.abs.nonneg && m.valid
  | .pair _ (el, eh) none => el.rel.nonneg && el.abs.nonneg && eh.rel.nonneg && eh.abs.nonneg
  | .pair _ (el, eh) (some (ml, mh)) =>
    el.rel.nonneg && el.abs.nonneg && eh.rel.nonneg && eh.abs.nonneg && ml.valid && mh.valid
  | .halves _ lo hi => lo.nonnegB && hi.nonnegB
  | .inf _ ie => ie.nonnegB
  | .orExactFp _ w => w.nonnegB

theorem rule_dyOpaque {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {t : SymTerm} {out : DyEst}
    (hop : isOpaqueTerm t = true) (hchk : (out.rel.nonneg && out.abs.nonneg) = true) :
    out.Holds unspecified env M0 F t := by
  simp only [Bool.and_eq_true] at hchk
  refine ⟨Dy.nonneg_sound hchk.1, Dy.nonneg_sound hchk.2, fun v hv => ?_⟩
  rw [exactVal_of_isOpaqueTerm hop] at hv; cases hv

theorem rule_magOpaque {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {t : SymTerm} {out : MagDyEst}
    (hop : isOpaqueTerm t = true) (hchk : out.valid = true) :
    out.Holds unspecified env M0 F t := by
  simp only [MagDyEst.valid, Bool.and_eq_true] at hchk
  refine ⟨Dy.nonneg_sound hchk.1.1, Dy.nonneg_sound hchk.1.2, Dy.nonneg_sound hchk.2, fun v hv => ?_⟩
  rw [exactVal_of_isOpaqueTerm hop] at hv; cases hv

theorem rule_writeOpaque {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {t : SymTerm} (hop : isOpaqueTerm t = true) :
    ∀ {we : WriteDyEst}, we.nonnegB = true → we.Holds unspecified env M0 t := by
  intro we
  induction we with
  | exact => intro _ v hv; rw [exactVal_of_isOpaqueTerm hop] at hv; cases hv
  | one F e m? =>
    intro h
    cases m? with
    | none => exact ⟨rule_dyOpaque hop h, trivial⟩
    | some m =>
      simp only [WriteDyEst.nonnegB, Bool.and_eq_true] at h
      exact ⟨rule_dyOpaque hop (by simp [h.1.1, h.1.2]), rule_magOpaque hop h.2⟩
  | pair ty lanes m? =>
    intro h
    obtain ⟨el, eh⟩ := lanes
    cases m? with
    | none =>
      simp only [WriteDyEst.nonnegB, Bool.and_eq_true] at h
      refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, Dy.nonneg_sound h.1.1.1, Dy.nonneg_sound h.1.1.2,
        Dy.nonneg_sound h.1.2, Dy.nonneg_sound h.2], fun v hv => ?_⟩, trivial⟩
      rw [exactVal_of_isOpaqueTerm hop] at hv; cases hv
    | some p =>
      obtain ⟨ml, mh⟩ := p
      simp only [WriteDyEst.nonnegB, MagDyEst.valid, Bool.and_eq_true] at h
      refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, Dy.nonneg_sound h.1.1.1.1.1, Dy.nonneg_sound h.1.1.1.1.2,
          Dy.nonneg_sound h.1.1.1.2, Dy.nonneg_sound h.1.1.2], fun v hv => ?_⟩,
        Dy.nonneg_sound h.1.2.1.1, Dy.nonneg_sound h.1.2.1.2, Dy.nonneg_sound h.1.2.2,
        Dy.nonneg_sound h.2.1.1, Dy.nonneg_sound h.2.1.2, Dy.nonneg_sound h.2.2, fun v hv => ?_⟩
      · rw [exactVal_of_isOpaqueTerm hop] at hv; cases hv
      · rw [exactVal_of_isOpaqueTerm hop] at hv; cases hv
  | halves p lo hi ihLo ihHi =>
    intro h
    simp only [WriteDyEst.nonnegB, Bool.and_eq_true] at h
    have hvac (fn : Fn1) (hnm : readsMath (.app1 fn t) = false) :
        ∀ v, exactVal env M0 (.app1 fn t) = some v → False := by
      intro v hv
      obtain ⟨u, hu, _⟩ := exactVal_app1_some hnm hv
      rw [exactVal_of_isOpaqueTerm hop] at hu; cases hu
    exact ⟨writeDyEst_lift (fun v hv => (hvac (.lo p) rfl v hv).elim) (ihLo h.1),
           writeDyEst_lift (fun v hv => (hvac (.hi p) rfl v hv).elim) (ihHi h.2)⟩
  | inf F ie =>
    intro h
    refine ⟨fun e he => ?_, fun v hv => by rw [exactVal_of_isOpaqueTerm hop] at hv; cases hv⟩
    simp only [WriteDyEst.nonnegB, InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at h
    exact ⟨Dy.nonneg_sound h.1, Dy.nonneg_sound h.2⟩
  | orExactFp F w _ =>
    intro _
    exact Or.inl fun v hv => by rw [exactVal_of_isOpaqueTerm hop] at hv; cases hv

/-! ### Global-Agree Call Rules (`readOf`, `familyReadOf`, `param`) -/

/-- Rule: float `.param` leaf under any environment agreeing with `env0` on globals. -/
theorem rule_leafParam_agree {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {off : Nat} {wd : Width} {F : FloatFormat} {lo hi : ℚ}
    (hP : S.paramRange off wd F = some (lo, hi))
    {out : DyEst} (hchk : checkLeafRange lo hi out = true) :
    out.Holds unspecified env M0 F (.var (.param off wd)) :=
  rule_leafParam (hparams.of_agree hagree) hP hchk

/-- Rule: scalar `readOf` calling a `span = 1` global `initCell` read definition `d ∈ S.readDefs`. -/
theorem rule_dy_readOf_initCell {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified env0 M0) (hdreads : S.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs)
    {r : ReadSummary} (hr : r ∈ d.reads)
    (hspan : r.span = 1) (hbody : d.body = .app1 (.initCell r.width) r.addr)
    {F : FloatFormat} {ρ : InputRange} (hρ : S.inputRange F r.view = some ρ)
    (hfin : ρ.negInf = false) (haddrNoR : r.addr.noRounding = true)
    {t k : SymTerm} (htNoR : t.noRounding = true) (hkNoR : k.noRounding = true)
    {out : DyEst} (hchk : checkLeafRange ρ.lo ρ.hi out = true) :
    out.Holds unspecified env M0 F (.app2 (.readOf d.group d.site d.part) t k) := by
  simp only [checkLeafRange, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  have hbodyNoR : d.body.noRounding = true := by
    rw [hbody]; simp [SymTerm.noRounding, Fn1.rounds, haddrNoR]
  have hnm : readsMath (.app2 (.readOf d.group d.site d.part) t k) = false := rfl
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vExact hv => ?_⟩
  simp only [exactVal, readExp_of_readsMath_false hnm, readExpChildren, SymTerm.evalVal,
    readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, Option.bind_eq_bind] at hv
  cases htE : t.evalVal env M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : k.evalVal env M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      simp only [htE, hkE, Option.bind_some] at hv
      cases vt <;> try (simp [Fn2.evalVal] at hv)
      cases vk <;> try (simp [Fn2.evalVal] at hv)
      rename_i tv kv
      simp only [Fn2.evalVal, hagree (.readAt d.group d.site d.part tv kv) rfl] at hv
      have hrun := hruns.1 d hd tv kv
      have hreads := hdreads.1 d hd tv kv
      rw [hrun.1, exactVal_of_noRounding hbodyNoR] at hv
      have hmem : d.body ∈ readElements r := by simp [readElements, hspan, hbody]
      rcases hreads.1 r hr d.body hmem F ρ hρ vExact hv with ⟨hinf, _⟩ | ⟨val, hof, hvLo, hvHi⟩
      · simp [hfin] at hinf
      · refine ⟨val, val, vExact, ?_, hof, hof,
          (Dy.leRat_sound hLo).trans hvLo, hvHi.trans (Dy.ratLe_sound hHi), ?_⟩
        · simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified env M0 t htNoR, htE,
            hwVal_eq_evalVal unspecified env M0 k hkNoR, hkE, Option.bind_eq_bind, Option.bind_some]
          apply fn2_hwEvalWithInf_of_some
          simp only [Fn2.hwEval, hagree (.readHwAt d.group d.site d.part tv kv) rfl, hrun.2]
          rw [hwVal_eq_evalVal unspecified (envAt env0 d.depth tv kv) M0 d.body hbodyNoR, hv]
        · rw [sub_self, abs_zero]
          exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg val)) (Dy.nonneg_sound hA)

/-- Rule: scalar `familyReadOf` calling a `span = 1` global `initCell` read-family `d ∈ S.familyDefs`. -/
theorem rule_dy_familyReadOf_initCell {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified env0 M0) (hdreads : S.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {r : ReadSummary} (hr : r ∈ d.reads)
    (hspan : r.span = 1) (hbody : d.body = .app1 (.initCell r.width) r.addr)
    {F : FloatFormat} {ρ : InputRange} (hρ : S.inputRange F r.view = some ρ)
    (hfin : ρ.negInf = false) (haddrNoR : r.addr.noRounding = true)
    {t k is : SymTerm}
    (htNoR : t.noRounding = true) (hkNoR : k.noRounding = true) (hisNoR : is.noRounding = true)
    (hisLen : idxListLen is = some d.indices.length)
    {out : DyEst} (hchk : checkLeafRange ρ.lo ρ.hi out = true) :
    out.Holds unspecified env M0 F (.app3 (.familyReadOf d.group d.site d.part) t k is) := by
  simp only [checkLeafRange, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  have hbodyNoR : d.body.noRounding = true := by
    rw [hbody]; simp [SymTerm.noRounding, Fn1.rounds, haddrNoR]
  have hnm : readsMath (.app3 (.familyReadOf d.group d.site d.part) t k is) = false := rfl
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vExact hv => ?_⟩
  simp only [exactVal, readExp_of_readsMath_false hnm, readExpChildren, SymTerm.evalVal,
    readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, readExp_of_noRounding is hisNoR,
    Option.bind_eq_bind] at hv
  cases htE : t.evalVal env M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : k.evalVal env M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      simp only [htE, hkE, Option.bind_some] at hv
      cases vt <;> try (simp at hv)
      cases vk <;> try (simp at hv)
      rename_i tv kv
      cases hisE : is.indexInts env with
      | none => simp [hisE] at hv
      | some isv =>
        simp only [hisE, hagree (.familyAt d.group d.site d.part tv kv isv) rfl] at hv
        have hisLenEq : isv.length = d.indices.length := indexInts_length_eq hisLen hisE
        have hrun := hruns.2.1 d hd tv kv isv hisLenEq
        have hreads := hdreads.2.1 d hd tv kv isv hisLenEq
        rw [hrun.1, exactVal_of_noRounding hbodyNoR] at hv
        have hmem : d.body ∈ readElements r := by simp [readElements, hspan, hbody]
        rcases hreads.1 r hr d.body hmem F ρ hρ vExact hv with ⟨hinf, _⟩ | ⟨val, hof, hvLo, hvHi⟩
        · simp [hfin] at hinf
        · refine ⟨val, val, vExact, ?_, hof, hof,
            (Dy.leRat_sound hLo).trans hvLo, hvHi.trans (Dy.ratLe_sound hHi), ?_⟩
          · simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified env M0 t htNoR, htE,
              hwVal_eq_evalVal unspecified env M0 k hkNoR, hkE, hisE, Option.bind_eq_bind, Option.bind_some]
            rw [hagree (.familyHwAt d.group d.site d.part tv kv isv) rfl, hrun.2,
                hwVal_eq_evalVal unspecified (envAtIndices env0 d.depth tv kv d.indices isv) M0 d.body hbodyNoR, hv]
          · rw [sub_self, abs_zero]
            exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg val)) (Dy.nonneg_sound hA)

/-- Rule: general `familyReadOf` call reusing a proved `WriteDyEst` bound on `d.body` under `EnvGlobalAgree`. -/
theorem rule_familyReadOf_write_agree {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {t k is : SymTerm}
    (htNoR : t.noRounding = true) (hkNoR : k.noRounding = true) (hisNoR : is.noRounding = true)
    (hisLen : idxListLen is = some d.indices.length)
    {we : WriteDyEst}
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      we.Holds unspecified (envAtIndices env0 d.depth tv kv d.indices isv) M0 d.body) :
    we.Holds unspecified env M0 (.app3 (.familyReadOf d.group d.site d.part) t k is) := by
  have hfamNm : readsMath (.app3 (.familyReadOf d.group d.site d.part) t k is) = false := rfl
  have hvac (hnone : ∀ v, exactVal env M0 (.app3 (.familyReadOf d.group d.site d.part) t k is) = some v → False) :
      we.Holds unspecified env M0 (.app3 (.familyReadOf d.group d.site d.part) t k is) :=
    writeDyEst_env_lift (fun v hv => (hnone v hv).elim)
      (hbody 0 0 (List.replicate d.indices.length 0) (by simp))
  cases htE : t.evalVal env M0 with
  | none =>
    apply hvac; intro v hv
    simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
      readExp_of_noRounding t htNoR, htE, Option.bind_eq_bind, Option.bind_none] at hv
    cases hv
  | some vt =>
    cases hkE : k.evalVal env M0 with
    | none =>
      apply hvac; intro v hv
      simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
        readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, htE, hkE,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hv
      cases hv
    | some vk =>
      cases vt with
      | num _ _ | pair _ _ =>
        apply hvac; intro v hv
        simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
          readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, htE, hkE,
          Option.bind_eq_bind, Option.bind_some] at hv
        cases hv
      | int tv =>
        cases vk with
        | num _ _ | pair _ _ =>
          apply hvac; intro v hv
          simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
            readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, htE, hkE,
            Option.bind_eq_bind, Option.bind_some] at hv
          cases hv
        | int kv =>
          cases hisE : is.indexInts env with
          | none =>
            apply hvac; intro v hv
            simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
              readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, readExp_of_noRounding is hisNoR,
              htE, hkE, hisE, Option.bind_eq_bind, Option.bind_some] at hv
            cases hv
          | some isv =>
            have hisLenEq : isv.length = d.indices.length := indexInts_length_eq hisLen hisE
            have hfamRun := hruns.2.1 d hd tv kv isv hisLenEq
            apply writeDyEst_env_lift _ (hbody tv kv isv hisLenEq)
            intro v hv
            simp only [exactVal, readExp_of_readsMath_false hfamNm, readExpChildren, SymTerm.evalVal,
              readExp_of_noRounding t htNoR, readExp_of_noRounding k hkNoR, readExp_of_noRounding is hisNoR,
              htE, hkE, hisE, Option.bind_eq_bind, Option.bind_some] at hv
            rw [hagree (.familyAt d.group d.site d.part tv kv isv) rfl] at hv
            refine ⟨hfamRun.1 ▸ hv, ?_⟩
            simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified env M0 t htNoR, htE,
              hwVal_eq_evalVal unspecified env M0 k hkNoR, hkE, hisE, Option.bind_eq_bind, Option.bind_some]
            rw [hagree (.familyHwAt d.group d.site d.part tv kv isv) rfl]
            exact hfamRun.2

/-! ### WriteDyEst Composition (`cvtPack` → `pair`, `selp` hull, `pack64` → `halves`) -/

def checkWriteWeaken : WriteDyEst → WriteDyEst → Bool
  | .exact, .exact => true
  | .one F e1 none, .one G e2 none => F == G && DyEst.leWeaken e1 e2
  | .one F e1 (some m1), .one G e2 (some m2) => F == G && DyEst.leWeaken e1 e2 && MagDyEst.leWeaken m1 m2
  | .one F e1 (some _), .one G e2 none => F == G && DyEst.leWeaken e1 e2
  | .pair t1 (l1, h1) none, .pair t2 (l2, h2) none =>
    t1 == t2 && DyEst.leWeaken l1 l2 && DyEst.leWeaken h1 h2
  | .pair t1 (l1, h1) (some (ml1, mh1)), .pair t2 (l2, h2) (some (ml2, mh2)) =>
    t1 == t2 && DyEst.leWeaken l1 l2 && DyEst.leWeaken h1 h2 &&
      MagDyEst.leWeaken ml1 ml2 && MagDyEst.leWeaken mh1 mh2
  | .pair t1 (l1, h1) (some _), .pair t2 (l2, h2) none =>
    t1 == t2 && DyEst.leWeaken l1 l2 && DyEst.leWeaken h1 h2
  | .halves p1 a1 b1, .halves p2 a2 b2 =>
    p1 == p2 && checkWriteWeaken a1 a2 && checkWriteWeaken b1 b2
  | .inf F1 ie1, .inf F2 ie2 => F1 == F2 && InfDyEst.leWeaken ie1 ie2
  | .exact, .orExactFp _ _ => true
  | .orExactFp F1 w1, .orExactFp F2 w2 => F1 == F2 && checkWriteWeaken w1 w2
  | w1, .orExactFp _ w2 => checkWriteWeaken w1 w2
  | _, _ => false

theorem dyEst_weaken {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {t : SymTerm} {e1 e2 : DyEst}
    (hchk : DyEst.leWeaken e1 e2 = true) (h1 : e1.Holds unspecified env M0 F t) :
    e2.Holds unspecified env M0 F t := by
  simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hR2, hA2⟩, hRle⟩, hAle⟩, hLole⟩, hHile⟩ := hchk
  refine ⟨Dy.nonneg_sound hR2, Dy.nonneg_sound hA2, fun v hv => ?_⟩
  obtain ⟨ex, hw, vHw, hhw, hofE, hofH, hlo, hhi, herr⟩ := h1.2.2 v hv
  refine ⟨ex, hw, vHw, hhw, hofE, hofH, (Dy.le_sound hLole).trans hlo, hhi.trans (Dy.le_sound hHile), ?_⟩
  have h1' := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hRle) (abs_nonneg ex)
  have h2' := Dy.le_sound (𝕜 := 𝕜) hAle
  linarith

theorem magDyEst_weaken {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {t : SymTerm} {m1 m2 : MagDyEst}
    (hchk : MagDyEst.leWeaken m1 m2 = true) (h1 : m1.Holds unspecified env M0 F t) :
    m2.Holds unspecified env M0 F t := by
  simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hM2, hA2⟩, hH2⟩, hMle⟩, hAle⟩, hHle⟩ := hchk
  refine ⟨Dy.nonneg_sound hM2, Dy.nonneg_sound hA2, Dy.nonneg_sound hH2, fun v hv => ?_⟩
  obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, hM1, hM2', herr⟩ := h1.2.2.2 v hv
  have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hM1
  refine ⟨ex, hw, M, vHw, hhw, hofE, hofH, hM1, hM2'.trans (Dy.le_sound hHle), ?_⟩
  have h1' := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hMle) hM0
  have h2' := Dy.le_sound (𝕜 := 𝕜) hAle
  linarith

theorem writeDyEst_weaken {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {t : SymTerm} :
    ∀ {w1 w2 : WriteDyEst}, checkWriteWeaken w1 w2 = true →
      w1.Holds unspecified env M0 t → w2.Holds unspecified env M0 t
  | .exact, .exact, _, h => h
  | .one F e1 m1?, .one G e2 m2?, hchk, ⟨he1, hm1⟩ => by
    cases m1? <;> cases m2? <;> simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
    · obtain ⟨rfl, hwe⟩ := hchk; exact ⟨dyEst_weaken hwe he1, trivial⟩
    · exact False.elim (by cases hchk)
    · obtain ⟨rfl, hwe⟩ := hchk; exact ⟨dyEst_weaken hwe he1, trivial⟩
    · obtain ⟨⟨rfl, hwe⟩, hwm⟩ := hchk; exact ⟨dyEst_weaken hwe he1, magDyEst_weaken hwm hm1⟩
  | .pair t1 (l1, h1) m1?, .pair t2 (l2, h2) m2?, hchk, ⟨hl, hm⟩ => by
    have liftLanes (ht : t1 = t2) (hL : DyEst.leWeaken l1 l2 = true) (hH : DyEst.leWeaken h1 h2 = true) :
        LaneDyEst.Holds (l2, h2) unspecified env M0 t2 t := by
      subst ht
      simp only [DyEst.leWeaken, Bool.and_eq_true] at hL hH
      refine ⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, Dy.nonneg_sound hL.1.1.1.1.1,
        Dy.nonneg_sound hL.1.1.1.1.2, Dy.nonneg_sound hH.1.1.1.1.1, Dy.nonneg_sound hH.1.1.1.1.2], fun v hv => ?_⟩
      obtain ⟨vHw, hhw, hlanes⟩ := hl.2 v hv
      refine ⟨vHw, hhw, fun hi => ?_⟩
      obtain ⟨ex, hw, hofE, hofH, hlo, hhi, herr⟩ := hlanes hi
      cases hi with
      | false =>
        simp only [LaneDyEst.lane, Bool.false_eq_true, ↓reduceIte] at hlo hhi herr ⊢
        have h1' := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hL.1.1.1.2) (abs_nonneg ex)
        have h2' := Dy.le_sound (𝕜 := 𝕜) hL.1.1.2
        exact ⟨ex, hw, hofE, hofH, (Dy.le_sound hL.1.2).trans hlo, hhi.trans (Dy.le_sound hL.2), by linarith⟩
      | true =>
        simp only [LaneDyEst.lane, ↓reduceIte] at hlo hhi herr ⊢
        have h1' := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hH.1.1.1.2) (abs_nonneg ex)
        have h2' := Dy.le_sound (𝕜 := 𝕜) hH.1.1.2
        exact ⟨ex, hw, hofE, hofH, (Dy.le_sound hH.1.2).trans hlo, hhi.trans (Dy.le_sound hH.2), by linarith⟩
    cases m1? <;> cases m2? <;> simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
    · obtain ⟨⟨rfl, hL⟩, hH⟩ := hchk; exact ⟨liftLanes rfl hL hH, trivial⟩
    · exact False.elim (by cases hchk)
    · obtain ⟨⟨rfl, hL⟩, hH⟩ := hchk; exact ⟨liftLanes rfl hL hH, trivial⟩
    · rename_i p1 p2
      obtain ⟨ml1, mh1⟩ := p1; obtain ⟨ml2, mh2⟩ := p2
      simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨rfl, hL⟩, hH⟩, hML⟩, hMH⟩ := hchk
      simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hML hMH
      refine ⟨liftLanes rfl hL hH,
        Dy.nonneg_sound hML.1.1.1.1.1, Dy.nonneg_sound hML.1.1.1.1.2, Dy.nonneg_sound hML.1.1.1.2,
        Dy.nonneg_sound hMH.1.1.1.1.1, Dy.nonneg_sound hMH.1.1.1.1.2, Dy.nonneg_sound hMH.1.1.1.2,
        fun v hv => ?_⟩
      obtain ⟨vHw, hhw, ⟨exL, hwL, ML, hEL, hHL, hML1, hML2, herrL⟩,
                        ⟨exH, hwH, MH, hEH, hHH, hMH1, hMH2, herrH⟩⟩ := hm.2.2.2.2.2.2 v hv
      have hML0 : 0 ≤ ML := le_trans (abs_nonneg exL) hML1
      have hMH0 : 0 ≤ MH := le_trans (abs_nonneg exH) hMH1
      refine ⟨vHw, hhw,
        ⟨exL, hwL, ML, hEL, hHL, hML1, hML2.trans (Dy.le_sound hML.2), by
          have := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hML.1.1.2) hML0
          have := Dy.le_sound (𝕜 := 𝕜) hML.1.2; linarith⟩,
        ⟨exH, hwH, MH, hEH, hHH, hMH1, hMH2.trans (Dy.le_sound hMH.2), by
          have := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hMH.1.1.2) hMH0
          have := Dy.le_sound (𝕜 := 𝕜) hMH.1.2; linarith⟩⟩
  | .halves p1 a1 b1, .halves p2 a2 b2, hchk, ⟨ha, hb⟩ => by
    simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨rfl, hA⟩, hB⟩ := hchk
    exact ⟨writeDyEst_weaken hA ha, writeDyEst_weaken hB hb⟩
  | .inf F1 ie1, .inf F2 ie2, hchk, ⟨_, hvals⟩ => by
    simp only [checkWriteWeaken, InfDyEst.leWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨rfl, ⟨⟨⟨hnn2, hneg⟩, hpos⟩, hfin⟩⟩ := hchk
    refine ⟨fun e he => ?_, fun v hv => ?_⟩
    · simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hnn2
      exact ⟨Dy.nonneg_sound hnn2.1, Dy.nonneg_sound hnn2.2⟩
    · obtain ⟨vHw, hhw, hcase⟩ := hvals v hv
      refine ⟨vHw, hhw, ?_⟩
      rcases hcase with ⟨hn1, hE, hH⟩ | ⟨hp1, hE, hH⟩ | ⟨e1, he1, ex, hw, hE, hH, hlo, hhi, herr⟩
      · left
        have hn2 : ie2.negInf = true := by simp [hn1] at hneg; exact hneg
        exact ⟨hn2, hE, hH⟩
      · right; left
        have hp2 : ie2.posInf = true := by simp [hp1] at hpos; exact hpos
        exact ⟨hp2, hE, hH⟩
      · right; right
        rw [he1] at hfin
        cases he2 : ie2.fin with
        | none => simp [he2] at hfin
        | some e2 =>
          rw [he2] at hfin
          simp only [DyEst.leWeaken, Bool.and_eq_true] at hfin
          obtain ⟨⟨⟨⟨⟨_, _⟩, hRle⟩, hAle⟩, hLole⟩, hHile⟩ := hfin
          have h1' := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hRle) (abs_nonneg ex)
          have h2' := Dy.le_sound (𝕜 := 𝕜) hAle
          exact ⟨e2, rfl, ex, hw, hE, hH, (Dy.le_sound hLole).trans hlo, hhi.trans (Dy.le_sound hHile), by linarith⟩
  | .exact, .orExactFp _ _, _, h => Or.inl fun v hv => ⟨v, h v hv, rfl⟩
  | .orExactFp F1 w1, .orExactFp F2 w2, hchk, h => by
    simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨rfl, hw⟩ := hchk
    exact h.elim Or.inl (fun hW => Or.inr (writeDyEst_weaken hw hW))
  | .one F e m?, .orExactFp _ w2, hchk, h => by
    simp only [checkWriteWeaken] at hchk; exact Or.inr (writeDyEst_weaken hchk h)
  | .pair ty lanes m?, .orExactFp _ w2, hchk, h => by
    simp only [checkWriteWeaken] at hchk; exact Or.inr (writeDyEst_weaken hchk h)
  | .halves p lo hi, .orExactFp _ w2, hchk, h => by
    simp only [checkWriteWeaken] at hchk; exact Or.inr (writeDyEst_weaken hchk h)
  | .inf F ie, .orExactFp _ w2, hchk, h => by
    simp only [checkWriteWeaken] at hchk; exact Or.inr (writeDyEst_weaken hchk h)
  | .exact, .one .., hchk, _ | .exact, .pair .., hchk, _ | .exact, .halves .., hchk, _ | .exact, .inf .., hchk, _
  | .one .., .exact, hchk, _ | .one .., .pair .., hchk, _ | .one .., .halves .., hchk, _ | .one .., .inf .., hchk, _
  | .pair .., .exact, hchk, _ | .pair .., .one .., hchk, _ | .pair .., .halves .., hchk, _ | .pair .., .inf .., hchk, _
  | .halves .., .exact, hchk, _ | .halves .., .one .., hchk, _ | .halves .., .pair .., hchk, _ | .halves .., .inf .., hchk, _
  | .inf .., .exact, hchk, _ | .inf .., .one .., hchk, _ | .inf .., .pair .., hchk, _ | .inf .., .halves .., hchk, _
  | .orExactFp .., .exact, hchk, _ | .orExactFp .., .one .., hchk, _ | .orExactFp .., .pair .., hchk, _
  | .orExactFp .., .halves .., hchk, _ | .orExactFp .., .inf .., hchk, _ => by
    simp [checkWriteWeaken] at hchk

/-- Rule: exact-condition `selp c a b` hull over any `WriteDyEst`. -/
theorem rule_writeSelp {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {c a b : SymTerm} {wA wB wOut : WriteDyEst}
    (hcNoR : c.noRounding = true)
    (hchkA : checkWriteWeaken wA wOut = true) (hchkB : checkWriteWeaken wB wOut = true)
    (ha : wA.Holds unspecified env M0 a) (hb : wB.Holds unspecified env M0 b) :
    wOut.Holds unspecified env M0 (.app3 .selp c a b) := by
  have ha' := writeDyEst_weaken hchkA ha
  have hb' := writeDyEst_weaken hchkB hb
  cases hcE : c.evalVal env M0 with
  | none =>
    apply writeDyEst_lift _ ha'
    intro v hv
    obtain ⟨cv, hcv, _⟩ := exactVal_selp_some hv
    rw [exactVal_of_noRounding hcNoR, hcE] at hcv; cases hcv
  | some cv =>
    have hcvEx : exactVal env M0 c = some cv := by rw [exactVal_of_noRounding hcNoR, hcE]
    have hcvHw : c.hwVal unspecified env M0 = some cv := by rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcE]
    by_cases h1 : cv = .int 1
    · apply writeDyEst_lift _ ha'
      intro v hv
      obtain ⟨cv', hcv', hbr⟩ := exactVal_selp_some hv
      rw [hcvEx, Option.some.injEq] at hcv'; subst hcv'
      simp only [h1, ↓reduceIte] at hbr
      exact ⟨hbr, by simp only [SymTerm.hwVal, hcvHw, Option.bind_eq_bind, Option.bind_some, h1, ↓reduceIte]⟩
    · apply writeDyEst_lift _ hb'
      intro v hv
      obtain ⟨cv', hcv', hbr⟩ := exactVal_selp_some hv
      rw [hcvEx, Option.some.injEq] at hcv'; subst hcv'
      simp only [h1, ↓reduceIte] at hbr
      exact ⟨hbr, by simp only [SymTerm.hwVal, hcvHw, Option.bind_eq_bind, Option.bind_some, h1, ↓reduceIte]⟩

/-- Branch-splitting `selp c a b` for any `WriteDyEst`, exposing `c = 1` in `then` and `c ≠ 1` in `else`. -/
theorem rule_writeSelpBranch {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {c a b : SymTerm} {wA wB wOut : WriteDyEst}
    (hcNoR : c.noRounding = true)
    (hOutNN : wOut.nonnegB = true)
    (hchkA : checkWriteWeaken wA wOut = true) (hchkB : checkWriteWeaken wB wOut = true)
    (ha : c.evalVal env M0 = some (.int 1) → wA.Holds unspecified env M0 a)
    (hb : (∃ cv, c.evalVal env M0 = some cv ∧ cv ≠ .int 1) → wB.Holds unspecified env M0 b) :
    wOut.Holds unspecified env M0 (.app3 .selp c a b) := by
  cases hcE : c.evalVal env M0 with
  | none =>
    apply writeDyEst_lift _ (rule_writeOpaque (t := .unknown) rfl hOutNN)
    intro v hv
    obtain ⟨cv, hcv, _⟩ := exactVal_selp_some hv
    rw [exactVal_of_noRounding hcNoR, hcE] at hcv; cases hcv
  | some cv =>
    have hcvEx : exactVal env M0 c = some cv := by rw [exactVal_of_noRounding hcNoR, hcE]
    have hcvHw : c.hwVal unspecified env M0 = some cv := by rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcE]
    by_cases h1 : cv = .int 1
    · subst h1
      apply writeDyEst_lift _ (writeDyEst_weaken hchkA (ha hcE))
      intro v hv
      obtain ⟨cv', hcv', hbr⟩ := exactVal_selp_some hv
      rw [hcvEx, Option.some.injEq] at hcv'; subst hcv'
      simp only [↓reduceIte] at hbr
      exact ⟨hbr, by simp only [SymTerm.hwVal, hcvHw, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]⟩
    · apply writeDyEst_lift _ (writeDyEst_weaken hchkB (hb ⟨cv, hcE, h1⟩))
      intro v hv
      obtain ⟨cv', hcv', hbr⟩ := exactVal_selp_some hv
      rw [hcvEx, Option.some.injEq] at hcv'; subst hcv'
      simp only [h1, ↓reduceIte] at hbr
      exact ⟨hbr, by simp only [SymTerm.hwVal, hcvHw, Option.bind_eq_bind, Option.bind_some, h1, ↓reduceIte]⟩

/-- Rule: packed `cvtPack pt a b` produces `WriteDyEst.pair pt (el, eh) (some (ml, mh))`
(recall PTX `cvt.bf16x2.f32 d, a, b` puts `b` in the low lane and `a` in the high lane!). -/
theorem rule_writePair_cvtPack {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm}
    {ea eb el eh : DyEst} {ma mb ml mh : MagDyEst}
    (hchkB : checkFit pt.fmt false eb.rel eb.abs eb.lo eb.hi el = true)
    (hchkA : checkFit pt.fmt false ea.rel ea.abs ea.lo ea.hi eh = true)
    (hchkMB : checkMagCvt pt.fmt mb ml = true)
    (hchkMA : checkMagCvt pt.fmt ma mh = true)
    (ha : ea.Holds unspecified env M0 .fp32 a) (hb : eb.Holds unspecified env M0 .fp32 b)
    (hma : ma.Holds unspecified env M0 .fp32 a) (hmb : mb.Holds unspecified env M0 .fp32 b) :
    (WriteDyEst.pair pt (el, eh) (some (ml, mh))).Holds unspecified env M0 (.app2 (.cvtPack pt) a b) := by
  have hEl := checkFit_out_nonneg (𝕜 := 𝕜) hchkB
  have hEh := checkFit_out_nonneg (𝕜 := 𝕜) hchkA
  have hMl := checkMagFit_out_nonneg (𝕜 := 𝕜) hchkMB
  have hMh := checkMagFit_out_nonneg (𝕜 := 𝕜) hchkMA
  refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, hEl.1, hEl.2, hEh.1, hEh.2], fun vExact hv => ?_⟩,
    hMl.1, hMl.2.1, hMl.2.2, hMh.1, hMh.2.1, hMh.2.2, fun vExact hv => ?_⟩
  · obtain ⟨va, vb, hva, hvb, hcvt⟩ := exactVal_app2_some rfl hv
    obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
    obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
    obtain ⟨_, _, rHwA, hrHwA, hLoA, hHiA, hEA⟩ := checkFit_sound pt hchkA hxLo hxHi hxE
    obtain ⟨_, _, rHwB, hrHwB, hLoB, hHiB, hEB⟩ := checkFit_sound pt hchkB hyLo hyHi hyE
    rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack env M0 pt hp] at hcvt
    simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
    have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0 =
        some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      rw [hwEval_cvtPack unspecified env M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
    refine ⟨_, hHwPack, fun hi => ?_⟩
    cases hi with
    | false => exact ⟨y, rHwB, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hLoB, hHiB, hEB⟩
    | true => exact ⟨x, rHwA, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hLoA, hHiA, hEA⟩
  · obtain ⟨va, vb, hva, hvb, hcvt⟩ := exactVal_app2_some rfl hv
    obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := hma.2.2.2 va hva
    obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hmb.2.2.2 vb hvb
    obtain ⟨_, _, _, rHwA, hrHwA, hxM', hMxHi', hxE'⟩ := checkMagFit_sound pt hchkMA hxM hMxHi hxE
    obtain ⟨_, _, _, rHwB, hrHwB, hyM', hMyHi', hyE'⟩ := checkMagFit_sound pt hchkMB hyM hMyHi hyE
    rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack env M0 pt hp] at hcvt
    simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
    have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified env M0 =
        some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      rw [hwEval_cvtPack unspecified env M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
    exact ⟨_, hHwPack,
      ⟨y, rHwB, My, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hyM', hMyHi', hyE'⟩,
      ⟨x, rHwA, Mx, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hxM', hMxHi', hxE'⟩⟩

/-- Rule: integer `0` as a packed pair (`f16x2`, `bf16x2`, `f32x2`, etc.) has both lanes exact `0`. -/
theorem rule_writePair_constZero {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true)
    (h0 : ((decodeDy pt.fmt 0).map fun d => d.m == 0) = some true) :
    (WriteDyEst.pair pt (⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩)
      (some (⟨Dy.zero, Dy.zero, Dy.zero⟩, ⟨Dy.zero, Dy.zero, Dy.zero⟩))).Holds
      unspecified env M0 (.const 0) := by
  have hof : FP.ofVal (𝕜 := 𝕜) pt.fmt (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
    cases hd : decodeDy pt.fmt 0 with
    | none => simp [hd] at h0
    | some d =>
      simp only [hd, Option.map_some, Option.some.injEq, beq_iff_eq] at h0
      have hds := decodeDy_sound (𝕜 := 𝕜) hd
      have hd0 : d.toField (𝕜 := 𝕜) = 0 := by simp [Dy.toField, h0]
      simpa [hd0] using hds
  have helem (hi : Bool) : FP.elem (𝕜 := 𝕜) pt hi (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
    cases hi <;> simp [FP.elem, hp, Val.half, hof]
  refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane], fun vExact hv => ?_⟩,
    by simp, by simp, by simp, by simp, by simp, by simp, fun vExact hv => ?_⟩
  · simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hv; subst hv
    exact ⟨.int 0, rfl, fun hi => ⟨0, 0, helem hi, helem hi,
      by cases hi <;> simp [LaneDyEst.lane], by cases hi <;> simp [LaneDyEst.lane],
      by cases hi <;> simp [LaneDyEst.lane]⟩⟩
  · simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hv; subst hv
    exact ⟨.int 0, rfl,
      ⟨0, 0, 0, helem false, helem false, by simp, by simp, by simp⟩,
      ⟨0, 0, 0, helem true, helem true, by simp, by simp, by simp⟩⟩

/-- Helper: `FP.elem pt hi` on `lo .b64 (pack .b64 u w)` equals `FP.elem pt hi u` for any packed 16-bit type `pt`. -/
theorem ofElem_lo_pack_b64 (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    {pt : FTy} (hp : pt.packed = true) (hpart : pt.part = .w16) (u w : Val 𝕜) :
    ∃ r, (Fn2.evalVal env M0 (.pack .b64) u w).bind (Fn1.evalVal M0 (.lo .b64)) = some r ∧
      ∀ hi : Bool, FP.elem (𝕜 := 𝕜) pt hi r = FP.elem pt hi u := by
  cases u <;> cases w
  case int.int x y =>
    refine ⟨.int (x % 2 ^ 32), ?_, fun hi => ?_⟩
    · have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
      have h1 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
        Option.map_some, Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.eval]
      congr 2; omega
    · cases hi with
      | false =>
        simp only [FP.elem, hp, hpart, Val.half, Width.bits, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        have hmod : (x % 2 ^ 32) % 2 ^ 16 = x % 2 ^ 16 := by omega
        rw [hmod]
      | true =>
        simp only [FP.elem, hp, hpart, Val.half, Width.bits, ↓reduceIte, Option.bind_some]
        have hdiv : (x % 2 ^ 32) / 2 ^ 16 % 2 ^ 16 = x / 2 ^ 16 % 2 ^ 16 := by omega
        rw [hdiv]
  all_goals
    exact ⟨_, by rw [evalVal_pack_b64_pair env M0 _ _ (by simp), Option.bind_some, evalVal_lo_b64_pair], fun _ => rfl⟩

/-- Helper: `FP.elem pt hi` on `hi .b64 (pack .b64 u w)` equals `FP.elem pt hi w` for any packed 16-bit type `pt`. -/
theorem ofElem_hi_pack_b64 (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    {pt : FTy} (hp : pt.packed = true) (hpart : pt.part = .w16) (u w : Val 𝕜) :
    ∃ r, (Fn2.evalVal env M0 (.pack .b64) u w).bind (Fn1.evalVal M0 (.hi .b64)) = some r ∧
      ∀ hi : Bool, FP.elem (𝕜 := 𝕜) pt hi r = FP.elem pt hi w := by
  cases u <;> cases w
  case int.int x y =>
    refine ⟨.int (y % 2 ^ 32), ?_, fun hi => ?_⟩
    · have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
      have h1 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
        Option.map_some, Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.eval]
      congr 2; omega
    · cases hi with
      | false =>
        simp only [FP.elem, hp, hpart, Val.half, Width.bits, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
        have hmod : (y % 2 ^ 32) % 2 ^ 16 = y % 2 ^ 16 := by omega
        rw [hmod]
      | true =>
        simp only [FP.elem, hp, hpart, Val.half, Width.bits, ↓reduceIte, Option.bind_some]
        have hdiv : (y % 2 ^ 32) / 2 ^ 16 % 2 ^ 16 = y / 2 ^ 16 % 2 ^ 16 := by omega
        rw [hdiv]
  all_goals
    exact ⟨_, by rw [evalVal_pack_b64_pair env M0 _ _ (by simp), Option.bind_some, evalVal_hi_b64_pair], fun _ => rfl⟩

/-- Rule: `pack .b64 a b` of two packed 16-bit pair terms (`bf16x2` / `f16x2`) satisfies
`WriteDyEst.halves .b64 (.pair pt lA mA) (.pair pt lB mB)`. -/
theorem rule_writeHalves_pack64_pair {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) (hpart : pt.part = .w16)
    {a b : SymTerm} {lA lB : LaneDyEst} {mA mB : Option (MagDyEst × MagDyEst)}
    (ha : (WriteDyEst.pair pt lA mA).Holds unspecified env M0 a)
    (hb : (WriteDyEst.pair pt lB mB).Holds unspecified env M0 b) :
    (WriteDyEst.halves .b64 (.pair pt lA mA) (.pair pt lB mB)).Holds unspecified env M0 (.app2 (.pack .b64) a b) := by
  have hside (isHi : Bool) :
      (if isHi then WriteDyEst.pair pt lB mB else WriteDyEst.pair pt lA mA).Holds unspecified env M0
        (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) a b)) := by
    cases isHi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨ha.1.1, fun vExact hv => ?_⟩, ?_⟩
      · obtain ⟨vp, hvp, hlo⟩ := exactVal_app1_some rfl hv
        obtain ⟨va, vb, hva, hvb, hpk⟩ := exactVal_app2_some rfl hvp
        obtain ⟨vaHw, haHw, hlanesA⟩ := ha.1.2 va hva
        obtain ⟨vbHw, hbHw, _⟩ := hb.1.2 vb hvb
        obtain ⟨rE, hrE, hofE⟩ := ofElem_lo_pack_b64 env M0 hp hpart va vb
        rw [hpk, Option.bind_some, hlo, Option.some.injEq] at hrE; subst hrE
        obtain ⟨rH, hrH, hofH⟩ := ofElem_lo_pack_b64 env M0 hp hpart vaHw vbHw
        rw [Option.bind_eq_some_iff] at hrH
        obtain ⟨vpH, hpkH, hloH⟩ := hrH
        refine ⟨rH, ?_, fun hi => ?_⟩
        · simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
          rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl, hpkH, Option.bind_some,
              fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b64) rfl, hloH]
        · obtain ⟨ex, hw, hE, hH, h1, h2, h3⟩ := hlanesA hi
          exact ⟨ex, hw, (hofE hi).trans hE, (hofH hi).trans hH, h1, h2, h3⟩
      · cases mA with
        | none => trivial
        | some pA =>
          obtain ⟨ml, mh⟩ := pA
          refine ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, fun vExact hv => ?_⟩
          obtain ⟨vp, hvp, hlo⟩ := exactVal_app1_some rfl hv
          obtain ⟨va, vb, hva, hvb, hpk⟩ := exactVal_app2_some rfl hvp
          obtain ⟨vaHw, haHw, ⟨exL, hwL, ML, hEL, hHL, hML1, hML2, herrL⟩,
                            ⟨exH, hwH, MH, hEH, hHH, hMH1, hMH2, herrH⟩⟩ := ha.2.2.2.2.2.2.2 va hva
          obtain ⟨vbHw, hbHw, _⟩ := hb.1.2 vb hvb
          obtain ⟨rE, hrE, hofE⟩ := ofElem_lo_pack_b64 env M0 hp hpart va vb
          rw [hpk, Option.bind_some, hlo, Option.some.injEq] at hrE; subst hrE
          obtain ⟨rH, hrH, hofH⟩ := ofElem_lo_pack_b64 env M0 hp hpart vaHw vbHw
          rw [Option.bind_eq_some_iff] at hrH
          obtain ⟨vpH, hpkH, hloH⟩ := hrH
          refine ⟨rH, ?_,
            ⟨exL, hwL, ML, (hofE false).trans hEL, (hofH false).trans hHL, hML1, hML2, herrL⟩,
            ⟨exH, hwH, MH, (hofE true).trans hEH, (hofH true).trans hHH, hMH1, hMH2, herrH⟩⟩
          simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
          rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl, hpkH, Option.bind_some,
              fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b64) rfl, hloH]
    | true =>
      simp only [↓reduceIte]
      refine ⟨⟨hb.1.1, fun vExact hv => ?_⟩, ?_⟩
      · obtain ⟨vp, hvp, hhi⟩ := exactVal_app1_some rfl hv
        obtain ⟨va, vb, hva, hvb, hpk⟩ := exactVal_app2_some rfl hvp
        obtain ⟨vaHw, haHw, _⟩ := ha.1.2 va hva
        obtain ⟨vbHw, hbHw, hlanesB⟩ := hb.1.2 vb hvb
        obtain ⟨rE, hrE, hofE⟩ := ofElem_hi_pack_b64 env M0 hp hpart va vb
        rw [hpk, Option.bind_some, hhi, Option.some.injEq] at hrE; subst hrE
        obtain ⟨rH, hrH, hofH⟩ := ofElem_hi_pack_b64 env M0 hp hpart vaHw vbHw
        rw [Option.bind_eq_some_iff] at hrH
        obtain ⟨vpH, hpkH, hhiH⟩ := hrH
        refine ⟨rH, ?_, fun hi => ?_⟩
        · simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
          rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl, hpkH, Option.bind_some,
              fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b64) rfl, hhiH]
        · obtain ⟨ex, hw, hE, hH, h1, h2, h3⟩ := hlanesB hi
          exact ⟨ex, hw, (hofE hi).trans hE, (hofH hi).trans hH, h1, h2, h3⟩
      · cases mB with
        | none => trivial
        | some pB =>
          obtain ⟨ml, mh⟩ := pB
          refine ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, fun vExact hv => ?_⟩
          obtain ⟨vp, hvp, hhi⟩ := exactVal_app1_some rfl hv
          obtain ⟨va, vb, hva, hvb, hpk⟩ := exactVal_app2_some rfl hvp
          obtain ⟨vaHw, haHw, _⟩ := ha.1.2 va hva
          obtain ⟨vbHw, hbHw, ⟨exL, hwL, ML, hEL, hHL, hML1, hML2, herrL⟩,
                            ⟨exH, hwH, MH, hEH, hHH, hMH1, hMH2, herrH⟩⟩ := hb.2.2.2.2.2.2.2 vb hvb
          obtain ⟨rE, hrE, hofE⟩ := ofElem_hi_pack_b64 env M0 hp hpart va vb
          rw [hpk, Option.bind_some, hhi, Option.some.injEq] at hrE; subst hrE
          obtain ⟨rH, hrH, hofH⟩ := ofElem_hi_pack_b64 env M0 hp hpart vaHw vbHw
          rw [Option.bind_eq_some_iff] at hrH
          obtain ⟨vpH, hpkH, hhiH⟩ := hrH
          refine ⟨rH, ?_,
            ⟨exL, hwL, ML, (hofE false).trans hEL, (hofH false).trans hHL, hML1, hML2, herrL⟩,
            ⟨exH, hwH, MH, (hofE true).trans hEH, (hofH true).trans hHH, hMH1, hMH2, herrH⟩⟩
          simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
          rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b64) rfl, hpkH, Option.bind_some,
              fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b64) rfl, hhiH]
  exact ⟨hside false, hside true⟩

/-! ### Closed-Form Additive Sum-Fold Rule (`rule_sumFold_fp32`) -/

/-- Decidable dyadic check for an additive fp32 sum fold of at most `n` steps (`init = 0`,
`update = add.f32{.ftz} term self` or `add.f32{.ftz} self term`) where each step's addend `term`
satisfies `termMag : MagDyEst`. Uses O(log n) outward-rounded dyadic power (`dyPowUpFuel`) and
proves both `outDy : DyEst` and `outMag : MagDyEst` in one closed-form step without unrolling! -/
def checkSumFoldFp32 (ftz : Bool) (n : Nat) (termMag : MagDyEst) (outDy : DyEst) (outMag : MagDyEst) : Bool :=
  let u := Dy.nearestUnit .fp32
  let eta := Dy.flushEta .fp32 ftz
  let opF := Dy.flushUnit .fp32 ftz
  let stepRel := u.add ((Dy.one.add u).mul termMag.mag)
  let stepAbs := ((Dy.one.add u).mul (termMag.abs.add (opF.add opF))).add eta
  let grow := dyPowUpFuel 20 (Dy.one.add stepRel) n
  let totalMag := (Dy.ofInt (n : ℤ)).mul termMag.magHi
  let magBnd := grow.sub Dy.one
  let absBnd := ((Dy.ofInt (n : ℤ)).mul grow).mul stepAbs
  decide (n < 2 ^ 20) &&
  termMag.valid && outDy.valid && outMag.valid &&
  magBnd.le outMag.mag && absBnd.le outMag.abs && totalMag.le outMag.magHi &&
  outDy.lo.le totalMag.neg && totalMag.le outDy.hi &&
  ((outMag.mag.mul totalMag).add outMag.abs).le outDy.abs &&
  (totalMag.add (outDy.abs.add (opF.add opF))).le (Dy.maxFinite .fp32)

/-- Helper: single-step hardware `add.f32` error bound with optional operand `.ftz` flushing. -/
private theorem sumFold_add_step_error {ftz : Bool} {hwK hwT exT M_j : 𝕜}
    {termMag : MagDyEst}
    (htMag0 : (0 : 𝕜) ≤ termMag.mag.toField) (htAbs0 : (0 : 𝕜) ≤ termMag.abs.toField)
    (hM0 : 0 ≤ M_j) (hExT : |exT| ≤ M_j)
    (hTermErr : |hwT - exT| ≤ termMag.mag.toField * M_j + termMag.abs.toField)
    (hMax : |hwK| + |hwT| + 2 * (Dy.flushUnit .fp32 ftz).toField ≤ FloatFormat.fp32.maxFinite) :
    let u := (Dy.nearestUnit .fp32).toField (𝕜 := 𝕜)
    let eta := (Dy.flushEta .fp32 ftz).toField (𝕜 := 𝕜)
    let opF := (Dy.flushUnit .fp32 ftz).toField (𝕜 := 𝕜)
    let stepRel := u + (1 + u) * termMag.mag.toField
    let stepAbs := (1 + u) * (termMag.abs.toField + (opF + opF)) + eta
    ∃ rHw : 𝕜,
      hwFit .f32 { ftz := ftz } (((flushVal .fp32 ftz hwK + flushVal .fp32 ftz hwT : 𝕜) : ExtReal 𝕜)) =
        some (rHw : ExtReal 𝕜) ∧
      |rHw - (hwK + exT)| ≤ stepRel * (|hwK| + M_j) + stepAbs := by
  intro u eta opF stepRel stepAbs
  have hfl (x : 𝕜) : |flushVal .fp32 ftz x - x| ≤ opF := by
    unfold flushVal; simp only [opF]; rw [Dy.flushUnit_toField]
    cases ftz with
    | false => simp
    | true =>
      simp only [true_and, ↓reduceIte]
      split_ifs with h
      · rw [zero_sub, abs_neg]; exact le_of_lt h
      · rw [sub_self, abs_zero]; positivity
  have hflK : |flushVal .fp32 ftz hwK - hwK| ≤ opF := hfl hwK
  have hflT : |flushVal .fp32 ftz hwT - hwT| ≤ opF := hfl hwT
  have hflK_abs : |flushVal .fp32 ftz hwK| ≤ |hwK| + opF := by
    have := abs_sub_abs_le_abs_sub (flushVal .fp32 ftz hwK) hwK; linarith
  have hflT_abs : |flushVal .fp32 ftz hwT| ≤ |hwT| + opF := by
    have := abs_sub_abs_le_abs_sub (flushVal .fp32 ftz hwT) hwT; linarith
  set s := flushVal .fp32 ftz hwK + flushVal .fp32 ftz hwT
  have hsAbs : |s| ≤ |hwK| + |hwT| + 2 * opF := by
    have := abs_add_le (flushVal .fp32 ftz hwK) (flushVal .fp32 ftz hwT); linarith
  have hsMax : |s| ≤ FloatFormat.fp32.maxFinite := le_trans hsAbs hMax
  obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 ftz hsMax
  have hround := abs_hwFit_sub_le .f32 { ftz := ftz } hrHw hsMax
  have hunit : roundUnit FTy.f32.fmt none = u := by simp [u, FTy.fmt, roundUnit, Dy.nearestUnit_toField]
  have hupos : (0 : 𝕜) ≤ u := by simp only [u]; rw [Dy.nearestUnit_toField]; positivity
  have hetaH : fitEta FTy.f32.fmt { ftz := ftz } ≤ eta := by
    simp only [eta, FTy.fmt]; rw [Dy.flushEta_toField]
    have hsub : (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ) + 1) =
        2 * (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ)) := by
      rw [zpow_add_one₀ two_ne_zero, mul_comm]
    have hpos : (0 : 𝕜) < (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ)) := zpow_pos (by norm_num) _
    simp only [fitEta, roundEta]; linarith
  rw [hunit] at hround
  have hrS : |rHw - s| ≤ u * |s| + eta := by linarith
  have hhwTAbs : |hwT| ≤ (1 + termMag.mag.toField) * M_j + termMag.abs.toField := by
    have := abs_sub_abs_le_abs_sub hwT exT; linarith
  have hsDiff : |s - (hwK + exT)| ≤ termMag.mag.toField * M_j + termMag.abs.toField + (opF + opF) := by
    have heq : s - (hwK + exT) =
        (flushVal .fp32 ftz hwK - hwK) + ((flushVal .fp32 ftz hwT - hwT) + (hwT - exT)) := by
      simp only [s]; ring
    rw [heq]
    have h1 := abs_add_le (flushVal .fp32 ftz hwK - hwK) ((flushVal .fp32 ftz hwT - hwT) + (hwT - exT))
    have h2 := abs_add_le (flushVal .fp32 ftz hwT - hwT) (hwT - exT)
    linarith
  have htri : |rHw - (hwK + exT)| ≤ |rHw - s| + |s - (hwK + exT)| := by
    have := abs_add_le (rHw - s) (s - (hwK + exT))
    rwa [sub_add_sub_cancel] at this
  refine ⟨rHw, hrHw, ?_⟩
  have hMulS : u * |s| ≤ u * (|hwK| + (1 + termMag.mag.toField) * M_j + termMag.abs.toField + (opF + opF)) := by
    apply mul_le_mul_of_nonneg_left _ hupos
    linarith
  have hStepRelMul : u * (|hwK| + (1 + termMag.mag.toField) * M_j) + termMag.mag.toField * M_j ≤
      stepRel * (|hwK| + M_j) := by
    have h1 : (0 : 𝕜) ≤ (1 + u) * termMag.mag.toField * |hwK| := by positivity
    simp only [stepRel]
    nlinarith
  simp only [stepAbs]
  linarith

/-- Rule: closed-form additive fp32 sum fold (`init = 0`, `update = add.f32 term self` or `add.f32 self term`),
returning BOTH `outDy.Holds` and `outMag.Holds` for `carried f.site f.reg.1 f.reg.2 tArg kArg` where
`kArg = f.trips` (with `noLocalVars kArg = true`) is bounded in `[0, n]` by `intBounds`. -/
theorem rule_sumFold_fp32 {S : KernelNumericsSummary}
    {unspecified : Unspecified 𝕜} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hruns : S.DefsRun unspecified env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    {f : FoldSummary} (hf : f ∈ S.folds)
    (hfThr : f.thread = .var .tid) (hfInit : f.init = .const 0)
    {m : FMods} (hmRnd : m.rnd = none) (hmSat : m.sat = false)
    {term : SymTerm} {termLeft : Bool}
    (hfUpd : f.update = if termLeft then
        .app2 (.fbin .add m .f32) term (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth)))
      else
        .app2 (.fbin .add m .f32) (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) term)
    {tArg kArg : SymTerm}
    (hfTrips : f.trips = some kArg)
    (htNoR : tArg.noRounding = true) (hkNoR : kArg.noRounding = true) (hkNoLoc : noLocalVars kArg = true)
    {kLo kHi : ℤ} {n : Nat}
    (hBnd : intBounds S kArg = some (kLo, kHi))
    (hkLo : (0 : ℤ) ≤ kLo) (hkHi : kHi ≤ (n : ℤ))
    {termMag : MagDyEst} {outDy : DyEst} {outMag : MagDyEst}
    (hchk : checkSumFoldFp32 m.ftz n termMag outDy outMag = true)
    (hterm : ∀ tv kv : ℤ, termMag.Holds unspecified (envAt env0 f.depth tv kv) M0 .fp32 term)
    (hfDepth : f.depth = 0 := by rfl) :
    outDy.Holds unspecified env M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) ∧
    outMag.Holds unspecified env M0 .fp32 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) := by
  unfold checkSumFoldFp32 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, DyEst.valid, MagDyEst.valid] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnLt, ⟨⟨htM0, htA0⟩, htH0⟩⟩, ⟨⟨hoR0, hoA0⟩, _⟩⟩, ⟨⟨homM0, homA0⟩, homH0⟩⟩,
    hMagLe⟩, hAbsLe⟩, hHiLe⟩, hLoLe⟩, hHiDyLe⟩, hDyAbsLe⟩, hMaxLe⟩ := hchk
  set uDy := Dy.nearestUnit .fp32
  set etaDy := Dy.flushEta .fp32 m.ftz
  set opFDy := Dy.flushUnit .fp32 m.ftz
  set stepRelDy := uDy.add ((Dy.one.add uDy).mul termMag.mag)
  set stepAbsDy := ((Dy.one.add uDy).mul (termMag.abs.add (opFDy.add opFDy))).add etaDy
  set growDy := dyPowUpFuel 20 (Dy.one.add stepRelDy) n
  set totalMagDy := (Dy.ofInt (n : ℤ)).mul termMag.magHi
  set u : 𝕜 := uDy.toField
  set eta : 𝕜 := etaDy.toField
  set opF : 𝕜 := opFDy.toField
  set stepRel : 𝕜 := stepRelDy.toField
  set stepAbs : 𝕜 := stepAbsDy.toField
  set g : 𝕜 := 1 + stepRel
  have hu0 : (0 : 𝕜) ≤ u := by simp only [u, uDy]; rw [Dy.nearestUnit_toField]; positivity
  have heta0 : (0 : 𝕜) ≤ eta := by
    simp only [eta, etaDy]; rw [Dy.flushEta_toField]
    have : (0 : 𝕜) ≤ if m.ftz = true then (2 : 𝕜) ^ FloatFormat.fp32.emin else 0 := by split_ifs <;> positivity
    positivity
  have hopF0 : (0 : 𝕜) ≤ opF := by
    simp only [opF, opFDy]; rw [Dy.flushUnit_toField]; split_ifs <;> positivity
  have htMK : (0 : 𝕜) ≤ termMag.mag.toField := Dy.nonneg_sound htM0
  have htAK : (0 : 𝕜) ≤ termMag.abs.toField := Dy.nonneg_sound htA0
  have htHK : (0 : 𝕜) ≤ termMag.magHi.toField := Dy.nonneg_sound htH0
  have hStepRelEq : stepRel = u + (1 + u) * termMag.mag.toField := by
    simp only [stepRel, stepRelDy, u, Dy.toField_add, Dy.toField_mul, Dy.toField_one]
  have hStepAbsEq : stepAbs = (1 + u) * (termMag.abs.toField + (opF + opF)) + eta := by
    simp only [stepAbs, stepAbsDy, u, opF, eta, Dy.toField_add, Dy.toField_mul, Dy.toField_one]
  have hStepRel0 : 0 ≤ stepRel := by rw [hStepRelEq]; positivity
  have hStepAbs0 : 0 ≤ stepAbs := by rw [hStepAbsEq]; positivity
  have hg1 : 1 ≤ g := by simp only [g]; linarith
  have hGrowGe : g ^ n ≤ growDy.toField := by
    have h1 : (Dy.one.add stepRelDy).toField (𝕜 := 𝕜) = g := by
      simp only [g, stepRel, Dy.toField_add, Dy.toField_one]
    rw [← h1]
    exact dyPowUpFuel_sound (by rw [h1]; linarith) 20 n hnLt
  have hOfIntN : ((Dy.ofInt (n : ℤ)).toField : 𝕜) = (n : 𝕜) := by
    simp [Dy.toField, Dy.ofInt]
  have hTotEq : (totalMagDy.toField : 𝕜) = (n : 𝕜) * termMag.magHi.toField := by
    simp only [totalMagDy]; rw [Dy.toField_mul, hOfIntN]
  have hMagBnd : g ^ n - 1 ≤ outMag.mag.toField := by
    have h := Dy.le_sound (𝕜 := 𝕜) hMagLe
    rw [Dy.toField_sub, Dy.toField_one] at h; linarith
  have hAbsBnd : (n : 𝕜) * g ^ n * stepAbs ≤ outMag.abs.toField := by
    have h := Dy.le_sound (𝕜 := 𝕜) hAbsLe
    rw [Dy.toField_mul, Dy.toField_mul, hOfIntN] at h
    have hn0 : (0 : 𝕜) ≤ n := Nat.cast_nonneg n
    have hmul : (n : 𝕜) * g ^ n * stepAbs ≤ (n : 𝕜) * growDy.toField * stepAbs := by
      apply mul_le_mul_of_nonneg_right _ hStepAbs0
      exact mul_le_mul_of_nonneg_left hGrowGe hn0
    linarith
  have hHiBnd : (n : 𝕜) * termMag.magHi.toField ≤ outMag.magHi.toField := by
    have h := Dy.le_sound (𝕜 := 𝕜) hHiLe; rwa [hTotEq] at h
  have hDyAbsBnd : outMag.mag.toField * ((n : 𝕜) * termMag.magHi.toField) + outMag.abs.toField ≤ outDy.abs.toField := by
    have h := Dy.le_sound (𝕜 := 𝕜) hDyAbsLe
    rw [Dy.toField_add, Dy.toField_mul, hTotEq] at h; exact h
  have hMaxK : (n : 𝕜) * termMag.magHi.toField + outDy.abs.toField + (opF + opF) ≤ FloatFormat.fp32.maxFinite := by
    have h := Dy.le_sound (𝕜 := 𝕜) hMaxLe
    rw [Dy.toField_add, Dy.toField_add, Dy.toField_add, hTotEq, Dy.maxFinite_toField] at h
    linarith
  have hLoK : outDy.lo.toField ≤ -((n : 𝕜) * termMag.magHi.toField) := by
    have h := Dy.le_sound (𝕜 := 𝕜) hLoLe
    rw [Dy.toField_neg, hTotEq] at h; exact h
  have hHiDyK : (n : 𝕜) * termMag.magHi.toField ≤ outDy.hi.toField := by
    have h := Dy.le_sound (𝕜 := 𝕜) hHiDyLe; rwa [hTotEq] at h
  -- Main claim for any evaluation of `carried f.site f.reg.1 f.reg.2 tArg kArg`:
  have hMain : ∀ vExact : Val 𝕜,
      exactVal env M0 (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) = some vExact →
      ∃ (exact hw M : 𝕜) (vHw : Val 𝕜),
        (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg).hwVal unspecified env M0 = some vHw ∧
        FP.ofVal .fp32 vExact = some (exact : ExtReal 𝕜) ∧
        FP.ofVal .fp32 vHw = some (hw : ExtReal 𝕜) ∧
        |exact| ≤ M ∧ M ≤ outMag.magHi.toField ∧
        |hw - exact| ≤ outMag.mag.toField * M + outMag.abs.toField ∧
        outDy.lo.toField ≤ exact ∧ exact ≤ outDy.hi.toField ∧
        |hw - exact| ≤ outDy.rel.toField * |exact| + outDy.abs.toField := by
    intro vExact hv
    have hnm : readsMath (.app2 (.carried f.site f.reg.1 f.reg.2) tArg kArg) = false := rfl
    simp only [exactVal, readExp_of_readsMath_false hnm, readExpChildren, SymTerm.evalVal,
      readExp_of_noRounding tArg htNoR, readExp_of_noRounding kArg hkNoR, Option.bind_eq_bind] at hv
    cases htE : tArg.evalVal env M0 with
    | none => simp [htE] at hv
    | some vt =>
      cases hkE : kArg.evalVal env M0 with
      | none => simp [htE, hkE] at hv
      | some vk =>
        simp only [htE, hkE, Option.bind_some] at hv
        cases vt <;> try (simp [Fn2.evalVal] at hv)
        cases vk <;> try (simp [Fn2.evalVal] at hv)
        rename_i tv kv
        simp only [Fn2.evalVal, hagree (.carriedAt f.site f.reg.1 f.reg.2 tv kv) rfl] at hv
        have hkE0 : kArg.evalVal env0 M0 = some (.int kv) := by
          rw [← evalVal_eq_of_noLocalVars hagree hkNoLoc, hkE]
        obtain ⟨kv', hkvEq, hkvLo, hkvHi⟩ := intBounds_sound hparams hBnd (.int kv) hkE0
        injection hkvEq with hkvEq; subst hkvEq
        have hkvNonneg : 0 ≤ kv := le_trans hkLo hkvLo
        have hkvLeN : kv ≤ (n : ℤ) := le_trans hkvHi hkHi
        set N : Nat := kv.toNat
        have hN_eq : (N : ℤ) = kv := Int.toNat_of_nonneg hkvNonneg
        have hN_le : N ≤ n := by omega
        have hfoldRun := hruns.2.2.1 f hf hfThr tv
        have hfk0 : foldKey env0 f.depth 0 = 0 := by rw [hfDepth]; rfl
        have hfkS : ∀ k : ℤ, foldKey env0 f.depth (k + 1) = k + 1 := fun k => by rw [hfDepth]; rfl
        simp only [hfk0, hfkS] at hfoldRun
        -- Induction over `j ≤ N`:
        have hInd : ∀ j : Nat, j ≤ N →
            ∀ vEx : Val 𝕜, env0 (.carriedAt f.site f.reg.1 f.reg.2 tv (j : ℤ)) = some vEx →
            ∃ (ex hw S_j : 𝕜) (vHw : Val 𝕜),
              env0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (j : ℤ)) = some vHw ∧
              FP.ofVal .fp32 vEx = some (ex : ExtReal 𝕜) ∧
              FP.ofVal .fp32 vHw = some (hw : ExtReal 𝕜) ∧
              |ex| ≤ S_j ∧ S_j ≤ (j : 𝕜) * termMag.magHi.toField ∧
              |hw - ex| ≤ (g ^ j - 1) * S_j + (j : 𝕜) * g ^ j * stepAbs := by
          intro j
          induction j with
          | zero =>
            intro _ vEx hv0
            simp only [Nat.cast_zero] at hv0 ⊢
            rw [hfoldRun.1, hfInit] at hv0
            simp only [exactVal, SymTerm.readExp, SymTerm.evalVal, Option.some.injEq] at hv0; subst hv0
            have hdec0 : FP.ofVal (𝕜 := 𝕜) .fp32 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
              have h := decodeDy_sound (𝕜 := 𝕜) (F := .fp32) (z := 0) (d := ⟨0, -149⟩) (by decide)
              simpa [Dy.toField] using h
            refine ⟨0, 0, 0, .int 0, ?_, hdec0, hdec0, by simp, by simp, by simp⟩
            rw [hfoldRun.2.1, hfInit]; rfl
          | succ j ih =>
            intro hjLe vEx hvSucc
            have hjLtN : j < N := by omega
            have hjLeN : j ≤ N := by omega
            have hjLtKv : (j : ℤ) < kv := by omega
            have hStepRun := hfoldRun.2.2 (j : ℤ) (Int.natCast_nonneg j) (fun n' hn' => by
              rw [hfTrips, Option.bind_some] at hn'
              rw [evalVal_eq_of_noLocalVars ((EnvGlobalAgree.refl env0).envAt f.depth tv (j : ℤ)) hkNoLoc, hkE0] at hn'
              injection hn' with hn''; injection hn'' with hn'''; subst hn'''; exact hjLtKv)
            have hj1 : ((j + 1 : Nat) : ℤ) = (j : ℤ) + 1 := by omega
            rw [hj1, hStepRun.1, hfUpd] at hvSucc
            set envJ := envAt env0 f.depth tv (j : ℤ)
            have hIterNeTid : Var.iter f.depth ≠ Var.tid := by intro h; cases h
            have hSelfExEval : exactVal envJ M0 (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) =
                env0 (.carriedAt f.site f.reg.1 f.reg.2 tv (j : ℤ)) := by
              have hnmS : readsMath (.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))) = false := rfl
              simp only [exactVal, readExp_of_readsMath_false hnmS, readExpChildren, SymTerm.readExp,
                SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some, envJ, Numerics.envAt, ↓reduceIte,
                hIterNeTid, Fn2.evalVal]
              exact (EnvGlobalAgree.refl env0).envAt f.depth tv (j : ℤ) (.carriedAt f.site f.reg.1 f.reg.2 tv (j : ℤ)) rfl
            have hSelfHwEval (vHwS : Val 𝕜) (hS : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv (j : ℤ)) = some vHwS) :
                (SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))).hwVal unspecified envJ M0 =
                some vHwS := by
              simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some, envJ, Numerics.envAt, ↓reduceIte,
                hIterNeTid]
              apply fn2_hwEvalWithInf_of_some
              simp only [Fn2.hwEval,
                (EnvGlobalAgree.refl env0).envAt f.depth tv (j : ℤ) (.carriedHwAt f.site f.reg.1 f.reg.2 tv (j : ℤ)) rfl, hS]
            -- Extract `(vTermEx, vSelfEx)` and exact sum regardless of `termLeft`:
            have hPair : ∃ (vTermEx vSelfEx : Val 𝕜),
                exactVal envJ M0 term = some vTermEx ∧
                env0 (.carriedAt f.site f.reg.1 f.reg.2 tv (j : ℤ)) = some vSelfEx ∧
                (if termLeft then Fn2.evalVal envJ M0 (.fbin .add m .f32) vTermEx vSelfEx
                 else Fn2.evalVal envJ M0 (.fbin .add m .f32) vSelfEx vTermEx) = some vEx := by
              cases termLeft with
              | true =>
                simp only [↓reduceIte] at hvSucc
                obtain ⟨va, vb, hva, hvb, hfAdd⟩ := exactVal_app2_some rfl hvSucc
                rw [hSelfExEval] at hvb
                exact ⟨va, vb, hva, hvb, by simpa using hfAdd⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hvSucc
                obtain ⟨va, vb, hva, hvb, hfAdd⟩ := exactVal_app2_some rfl hvSucc
                rw [hSelfExEval] at hva
                exact ⟨vb, va, hvb, hva, by simpa using hfAdd⟩
            obtain ⟨vTermEx, vSelfEx, hvT, hvS, hfAdd⟩ := hPair
            obtain ⟨exJ, hwJ, S_j, vSelfHw, hSelfHwSome, hofExJ, hofHwJ, hExJLe, hSjLe, hErrJ⟩ := ih hjLeN vSelfEx hvS
            obtain ⟨exT, hwT, M_j, vTermHw, hTermHwSome, hofExT, hofHwT, hExTLe, hMjLe, hErrT⟩ :=
              (hterm tv (j : ℤ)).2.2.2 vTermEx hvT
            have hMj0 : 0 ≤ M_j := le_trans (abs_nonneg exT) hExTLe
            have hSj0 : 0 ≤ S_j := le_trans (abs_nonneg exJ) hExJLe
            have hj1LeN : ((j + 1 : Nat) : 𝕜) ≤ (n : 𝕜) := by exact_mod_cast (show j + 1 ≤ n by omega)
            have hgPowLe : g ^ j ≤ g ^ n := pow_le_pow_right₀ hg1 (by omega)
            have hjLeN_K : (j : 𝕜) ≤ (n : 𝕜) := by exact_mod_cast (show j ≤ n by omega)
            have hErrJLeOut : |hwJ - exJ| ≤ outMag.mag.toField * S_j + outMag.abs.toField := by
              have h1 : (g ^ j - 1) * S_j ≤ outMag.mag.toField * S_j :=
                mul_le_mul_of_nonneg_right (by linarith) hSj0
              have h2 : (j : 𝕜) * g ^ j * stepAbs ≤ (n : 𝕜) * g ^ n * stepAbs := by
                apply mul_le_mul_of_nonneg_right _ hStepAbs0
                exact mul_le_mul hjLeN_K hgPowLe (pow_nonneg (by linarith) j) (Nat.cast_nonneg n)
              linarith
            have hHwJAbs : |hwJ| ≤ S_j + |hwJ - exJ| := by
              have := abs_add_le (hwJ - exJ) exJ; rw [sub_add_cancel] at this; linarith
            have hHwTAbs : |hwT| ≤ M_j + (termMag.mag.toField * M_j + termMag.abs.toField) := by
              have := abs_add_le (hwT - exT) exT; rw [sub_add_cancel] at this; linarith
            -- Show `|hwJ| + |hwT| + 2 * opF ≤ maxFinite`:
            have hSumMax : |hwJ| + |hwT| + 2 * opF ≤ FloatFormat.fp32.maxFinite := by
              have hS1 : S_j + M_j ≤ (n : 𝕜) * termMag.magHi.toField := by
                have : (j : 𝕜) * termMag.magHi.toField + termMag.magHi.toField = ((j + 1 : Nat) : 𝕜) * termMag.magHi.toField := by
                  push_cast; ring
                have hle := mul_le_mul_of_nonneg_right hj1LeN htHK
                linarith
              have hTmag : (termMag.mag.toField : 𝕜) ≤ outMag.mag.toField := by
                have hpow1 : g ≤ g ^ n := by
                  have hn1 : 1 ≤ n := by omega
                  calc g = g ^ 1 := (pow_one g).symm
                    _ ≤ g ^ n := pow_le_pow_right₀ hg1 hn1
                have hmul1 : (termMag.mag.toField : 𝕜) ≤ (1 + u) * termMag.mag.toField := by
                  have : 0 ≤ u * termMag.mag.toField := mul_nonneg hu0 htMK
                  linarith
                have : (termMag.mag.toField : 𝕜) ≤ stepRel := by rw [hStepRelEq]; linarith
                linarith
              have hErrSum : |hwJ - exJ| + (termMag.mag.toField * M_j + termMag.abs.toField) ≤ outDy.abs.toField := by
                have hSjM : outMag.mag.toField * S_j + termMag.mag.toField * M_j ≤
                    outMag.mag.toField * ((n : 𝕜) * termMag.magHi.toField) := by
                  have h1 : termMag.mag.toField * M_j ≤ outMag.mag.toField * M_j :=
                    mul_le_mul_of_nonneg_right hTmag hMj0
                  have h2 : outMag.mag.toField * (S_j + M_j) ≤ outMag.mag.toField * ((n : 𝕜) * termMag.magHi.toField) :=
                    mul_le_mul_of_nonneg_left hS1 (Dy.nonneg_sound homM0)
                  linarith
                have hAbsTot : (j : 𝕜) * g ^ j * stepAbs + termMag.abs.toField ≤ (n : 𝕜) * g ^ n * stepAbs := by
                  have hta : (termMag.abs.toField : 𝕜) ≤ stepAbs := by
                    have h0 : 0 ≤ u * (termMag.abs.toField + (opF + opF)) := mul_nonneg hu0 (by linarith)
                    rw [hStepAbsEq]; linarith
                  have hg1' : 1 ≤ g ^ j := one_le_pow₀ hg1
                  have hstep1 : ((j + 1 : Nat) : 𝕜) * g ^ j ≤ (n : 𝕜) * g ^ n :=
                    mul_le_mul hj1LeN hgPowLe (pow_nonneg (by linarith) j) (Nat.cast_nonneg n)
                  have hmul1 : ((j : 𝕜) * g ^ j + 1) * stepAbs ≤ ((j + 1 : Nat) : 𝕜) * g ^ j * stepAbs := by
                    apply mul_le_mul_of_nonneg_right _ hStepAbs0
                    push_cast; linarith
                  have hmul2 : ((j + 1 : Nat) : 𝕜) * g ^ j * stepAbs ≤ (n : 𝕜) * g ^ n * stepAbs :=
                    mul_le_mul_of_nonneg_right hstep1 hStepAbs0
                  linarith
                have hGjLe : (g ^ j - 1) * S_j ≤ outMag.mag.toField * S_j :=
                  mul_le_mul_of_nonneg_right (by linarith) hSj0
                linarith
              linarith
            obtain ⟨rHw, hrHw, hStepErr⟩ := sumFold_add_step_error htMK htAK hMj0 hExTLe hErrT hSumMax
            rw [← hStepRelEq, ← hStepAbsEq] at hStepErr
            -- Exact value of `add`:
            have hExSum : vEx = .num .fp32 (exJ + exT) := by
              cases termLeft with
              | true =>
                simp only [↓reduceIte] at hfAdd
                rw [evalVal_fbin_exact envJ M0 .add m hmSat .f32 vTermEx vSelfEx, exactLanes_scalar _ _ rfl,
                    elem_of_ofVal (ty := .f32) rfl hofExT, elem_of_ofVal (ty := .f32) rfl hofExJ] at hfAdd
                simp only [Option.bind_some, FP.bin, FP.add, Option.map_some, Option.some.injEq] at hfAdd
                rw [add_comm] at hfAdd; exact hfAdd.symm
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hfAdd
                rw [evalVal_fbin_exact envJ M0 .add m hmSat .f32 vSelfEx vTermEx, exactLanes_scalar _ _ rfl,
                    elem_of_ofVal (ty := .f32) rfl hofExJ, elem_of_ofVal (ty := .f32) rfl hofExT] at hfAdd
                simp only [Option.bind_some, FP.bin, FP.add, Option.map_some, Option.some.injEq] at hfAdd
                exact hfAdd.symm
            -- Hardware value of `add`:
            have hHwSum : env0 (.carriedHwAt f.site f.reg.1 f.reg.2 tv ((j + 1 : Nat) : ℤ)) = some (.num .fp32 rHw) := by
              rw [hj1, hStepRun.2, hfUpd]
              cases termLeft with
              | true =>
                simp only [↓reduceIte]
                change ((term.hwVal unspecified envJ M0).bind fun va =>
                  ((SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))).hwVal unspecified envJ M0).bind fun vb =>
                    Fn2.hwEvalWithInf unspecified envJ M0 (.fbin .add m .f32) va vb) = some (.num .fp32 rHw)
                rw [hTermHwSome, hSelfHwEval vSelfHw hSelfHwSome, Option.bind_some, Option.bind_some]
                apply fn2_hwEvalWithInf_of_some
                simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 m _ rfl,
                  elem_of_ofVal (ty := .f32) rfl hofHwT, elem_of_ofVal (ty := .f32) rfl hofHwJ, Option.bind_eq_bind, Option.pure_def,
                  Option.map_some, Option.bind_some, flushIn_coe, FP.bin, FP.add, hmSat, Bool.false_eq_true,
                  ↓reduceIte, hwFit_eq_ftz_nearest .f32 (Or.inl hmRnd), FTy.fmt]
                rw [add_comm (flushVal .fp32 m.ftz hwT), hrHw]; rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                change (((SymTerm.app2 (.carried f.site f.reg.1 f.reg.2) (.var .tid) (.var (.iter f.depth))).hwVal unspecified envJ M0).bind fun va =>
                  (term.hwVal unspecified envJ M0).bind fun vb =>
                    Fn2.hwEvalWithInf unspecified envJ M0 (.fbin .add m .f32) va vb) = some (.num .fp32 rHw)
                rw [hSelfHwEval vSelfHw hSelfHwSome, hTermHwSome, Option.bind_some, Option.bind_some]
                apply fn2_hwEvalWithInf_of_some
                simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 m _ rfl,
                  elem_of_ofVal (ty := .f32) rfl hofHwJ, elem_of_ofVal (ty := .f32) rfl hofHwT, Option.bind_eq_bind, Option.pure_def,
                  Option.map_some, Option.bind_some, flushIn_coe, FP.bin, FP.add, hmSat, Bool.false_eq_true,
                  ↓reduceIte, hwFit_eq_ftz_nearest .f32 (Or.inl hmRnd), FTy.fmt, hrHw]
            -- Inductive algebraic step (exact algebra of `ErrorBound.sumFold_error`):
            have hErrNext : |rHw - (exJ + exT)| ≤ (g ^ (j + 1) - 1) * (S_j + M_j) + ((j + 1 : Nat) : 𝕜) * g ^ (j + 1) * stepAbs := by
              have htri : |rHw - (exJ + exT)| ≤ |rHw - (hwJ + exT)| + |hwJ - exJ| := by
                have := abs_add_le (rHw - (hwJ + exT)) (hwJ - exJ)
                rw [show rHw - (hwJ + exT) + (hwJ - exJ) = rHw - (exJ + exT) by ring] at this
                exact this
              have hpow1 : 1 ≤ g ^ j := one_le_pow₀ hg1
              have hpowSucc : g ^ (j + 1) = g ^ j * g := pow_succ g j
              have hpowGeG : g ≤ g ^ (j + 1) := by
                rw [hpowSucc]; exact le_mul_of_one_le_left (by linarith) hpow1
              have hrelGrow : stepRel * M_j ≤ (g ^ (j + 1) - 1) * M_j := by
                apply mul_le_mul_of_nonneg_right _ hMj0; simp only [g] at hpowGeG ⊢; linarith
              have habsGrow : stepAbs ≤ g ^ (j + 1) * stepAbs :=
                le_mul_of_one_le_left hStepAbs0 (le_trans hg1 hpowGeG)
              have hSterm : g * ((g ^ j - 1) * S_j) + stepRel * S_j = (g ^ (j + 1) - 1) * S_j := by
                rw [hpowSucc]; simp only [g]; ring
              have hstepM : stepRel * |hwJ| ≤ stepRel * (S_j + |hwJ - exJ|) :=
                mul_le_mul_of_nonneg_left hHwJAbs hStepRel0
              have herr1 : |rHw - (exJ + exT)| ≤ g * |hwJ - exJ| + stepRel * (S_j + M_j) + stepAbs := by
                have hgm : g * |hwJ - exJ| = |hwJ - exJ| + stepRel * |hwJ - exJ| := by simp only [g]; ring
                linarith
              have herr2 : g * |hwJ - exJ| ≤ g * ((g ^ j - 1) * S_j + (j : 𝕜) * g ^ j * stepAbs) :=
                mul_le_mul_of_nonneg_left hErrJ (by linarith)
              have htermJ : g * ((j : 𝕜) * g ^ j * stepAbs) = (j : 𝕜) * g ^ (j + 1) * stepAbs := by
                rw [hpowSucc]; ring
              have hsuccCast : ((j + 1 : Nat) : 𝕜) * g ^ (j + 1) * stepAbs =
                  (j : 𝕜) * g ^ (j + 1) * stepAbs + g ^ (j + 1) * stepAbs := by push_cast; ring
              have hMsplit : (g ^ (j + 1) - 1) * (S_j + M_j) =
                  (g ^ (j + 1) - 1) * S_j + (g ^ (j + 1) - 1) * M_j := by ring
              have hdist1 : g * ((g ^ j - 1) * S_j + (j : 𝕜) * g ^ j * stepAbs) =
                  g * ((g ^ j - 1) * S_j) + g * ((j : 𝕜) * g ^ j * stepAbs) := by ring
              have hdist2 : stepRel * (S_j + M_j) = stepRel * S_j + stepRel * M_j := by ring
              linarith
            refine ⟨exJ + exT, rHw, S_j + M_j, .num .fp32 rHw, hHwSum,
              by rw [hExSum]; simp [FP.ofVal], by simp [FP.ofVal],
              le_trans (abs_add_le exJ exT) (add_le_add hExJLe hExTLe),
              by push_cast; linarith, hErrNext⟩
        -- Apply induction at `j = N`:
        rw [← hN_eq] at hv
        obtain ⟨ex, hw, S_N, vHw, hHwSome, hofEx, hofHw, hExLe, hSNLe, hErrN⟩ := hInd N le_rfl vExact hv
        have hSN0 : 0 ≤ S_N := le_trans (abs_nonneg ex) hExLe
        have hNLe_K : (N : 𝕜) ≤ (n : 𝕜) := by exact_mod_cast hN_le
        have hPowLe : g ^ N ≤ g ^ n := pow_le_pow_right₀ hg1 hN_le
        have hSN_tot : S_N ≤ (n : 𝕜) * termMag.magHi.toField := by
          have := mul_le_mul_of_nonneg_right hNLe_K htHK; linarith
        have hErrMag : |hw - ex| ≤ outMag.mag.toField * S_N + outMag.abs.toField := by
          have h1 : (g ^ N - 1) * S_N ≤ outMag.mag.toField * S_N :=
            mul_le_mul_of_nonneg_right (by linarith) hSN0
          have h2 : (N : 𝕜) * g ^ N * stepAbs ≤ (n : 𝕜) * g ^ n * stepAbs := by
            apply mul_le_mul_of_nonneg_right _ hStepAbs0
            exact mul_le_mul hNLe_K hPowLe (pow_nonneg (by linarith) N) (Nat.cast_nonneg n)
          linarith
        have hExBounds : outDy.lo.toField ≤ ex ∧ ex ≤ outDy.hi.toField := by
          have hAbs : |ex| ≤ (n : 𝕜) * termMag.magHi.toField := le_trans hExLe hSN_tot
          obtain ⟨h1, h2⟩ := abs_le.mp hAbs
          exact ⟨by linarith, by linarith⟩
        have hErrDy : |hw - ex| ≤ outDy.rel.toField * |ex| + outDy.abs.toField := by
          have h1 : outMag.mag.toField * S_N ≤ outMag.mag.toField * ((n : 𝕜) * termMag.magHi.toField) :=
            mul_le_mul_of_nonneg_left hSN_tot (Dy.nonneg_sound homM0)
          have h2 : 0 ≤ outDy.rel.toField * |ex| := mul_nonneg (Dy.nonneg_sound hoR0) (abs_nonneg ex)
          linarith
        refine ⟨ex, hw, S_N, vHw, ?_, hofEx, hofHw, hExLe, hSN_tot.trans hHiBnd, hErrMag,
          hExBounds.1, hExBounds.2, hErrDy⟩
        simp only [SymTerm.hwVal, hwVal_eq_evalVal unspecified env M0 tArg htNoR, htE,
          hwVal_eq_evalVal unspecified env M0 kArg hkNoR, hkE, Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval]
        rw [hagree (.carriedHwAt f.site f.reg.1 f.reg.2 tv kv) rfl, ← hN_eq, hHwSome]
  refine ⟨⟨Dy.nonneg_sound hoR0, Dy.nonneg_sound hoA0, fun v hv => ?_⟩,
          ⟨Dy.nonneg_sound homM0, Dy.nonneg_sound homA0, Dy.nonneg_sound homH0, fun v hv => ?_⟩⟩
  · obtain ⟨ex, hw, _, vHw, hhw, hofE, hofH, _, _, _, hlo, hhi, herr⟩ := hMain v hv
    exact ⟨ex, hw, vHw, hhw, hofE, hofH, hlo, hhi, herr⟩
  · obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, hM1, hM2, herr, _, _, _⟩ := hMain v hv
    exact ⟨ex, hw, M, vHw, hhw, hofE, hofH, hM1, hM2, herr⟩

/-- Rule: `pack .b32 a b` of two scalar 16-bit floats (`f16` / `bf16`) produces
`WriteDyEst.pair ty (ea, eb) none` (`a` low lane, `b` high lane). -/
theorem rule_writePair_pack32 {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) {a b : SymTerm} {ea eb : DyEst}
    (ha : ea.Holds unspecified env M0 ty.fmt a) (hb : eb.Holds unspecified env M0 ty.fmt b) :
    (WriteDyEst.pair ty (ea, eb) none).Holds unspecified env M0 (.app2 (.pack .b32) a b) := by
  refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, ha.1, ha.2.1, hb.1, hb.2.1], fun vExact hv => ?_⟩, trivial⟩
  obtain ⟨va, vb, hva, hvb, hpack⟩ := exactVal_app2_some rfl hv
  obtain ⟨xa, xaHw, vaHw, haHw, hxaE, hxaH, hxaLo, hxaHi, hxaErr⟩ := ha.2.2 va hva
  obtain ⟨xb, xbHw, vbHw, hbHw, hxbE, hxbH, hxbLo, hxbHi, hxbErr⟩ := hb.2.2 vb hvb
  obtain ⟨wE, hwE, hElemE⟩ := evalVal_pack_elem env M0 ty hty va vb
  rw [hwE, Option.some.injEq] at hpack; subst hpack
  obtain ⟨wH, hwH, hElemH⟩ := evalVal_pack_elem env M0 ty hty vaHw vbHw
  refine ⟨wH, ?_, fun hi => ?_⟩
  · simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    rw [fn2_hwEvalWithInf_of_rounds_false unspecified env M0 (.pack .b32) rfl, hwH]
  · cases hi with
    | false => exact ⟨xa, xaHw, (hElemE false).trans hxaE, (hElemH false).trans hxaH, hxaLo, hxaHi, hxaErr⟩
    | true => exact ⟨xb, xbHw, (hElemE true).trans hxbE, (hElemH true).trans hxbH, hxbLo, hxbHi, hxbErr⟩

/-- Rule: a `Bf16WordHolds dLo dHi` term yields an exact `WriteDyEst.pair .bf16x2` estimate. -/
theorem rule_writePair_of_bf16Word {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {dLo dHi : Dy} {e : DyEst} (he : e = ⟨Dy.zero, Dy.zero, dLo, dHi⟩) {t : SymTerm}
    (hw : Bf16WordHolds dLo dHi unspecified env M0 t) :
    (WriteDyEst.pair .bf16x2 (e, e) none).Holds unspecified env M0 t := by
  subst he
  refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, Dy.toField, Dy.zero], fun vExact hv => ?_⟩, trivial⟩
  obtain ⟨hHw, hword, hlo, hhi⟩ := hw vExact hv
  refine ⟨vExact, hHw, fun hi => ?_⟩
  cases hi with
  | false =>
    rcases hword with ⟨z, rfl⟩ | ⟨p, q, rfl, _, _⟩
    · obtain ⟨val, hof, h1, h2⟩ := hlo (.int (z % 2 ^ 16)) (Fn1.evalVal_lo_b32_int M0 z)
      have helem : FP.elem .bf16x2 false (.int z) = some (val : ExtReal 𝕜) := by
        simpa [FP.elem, FTy.packed, FTy.fmt, FTy.part, Val.half, Width.bits] using hof
      exact ⟨val, val, helem, helem, h1, h2, by simp [LaneDyEst.lane, Dy.toField, Dy.zero]⟩
    · obtain ⟨val, hof, h1, h2⟩ := hlo p (Fn1.evalVal_lo_b32_pair M0 p q)
      have helem : FP.elem .bf16x2 false (.pair p q) = some (val : ExtReal 𝕜) := by
        simpa [FP.elem, FTy.packed, FTy.fmt, Val.half] using hof
      exact ⟨val, val, helem, helem, h1, h2, by simp [LaneDyEst.lane, Dy.toField, Dy.zero]⟩
  | true =>
    rcases hword with ⟨z, rfl⟩ | ⟨p, q, rfl, _, _⟩
    · obtain ⟨val, hof, h1, h2⟩ := hhi (.int (z / 2 ^ 16 % 2 ^ 16)) (Fn1.evalVal_hi_b32_int M0 z)
      have helem : FP.elem .bf16x2 true (.int z) = some (val : ExtReal 𝕜) := by
        simpa [FP.elem, FTy.packed, FTy.fmt, FTy.part, Val.half, Width.bits] using hof
      exact ⟨val, val, helem, helem, h1, h2, by simp [LaneDyEst.lane, Dy.toField, Dy.zero]⟩
    · obtain ⟨val, hof, h1, h2⟩ := hhi q (Fn1.evalVal_hi_b32_pair M0 p q)
      have helem : FP.elem .bf16x2 true (.pair p q) = some (val : ExtReal 𝕜) := by
        simpa [FP.elem, FTy.packed, FTy.fmt, Val.half] using hof
      exact ⟨val, val, helem, helem, h1, h2, by simp [LaneDyEst.lane, Dy.toField, Dy.zero]⟩

/-- Rule: packed binary float arithmetic (`add`, `sub`, `mul` on `.f16x2` / `.bf16x2` / `.f32x2`). -/
theorem rule_writePair_fbin {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : FBin} {m : FMods} {ty : FTy} {a b : SymTerm}
    {ea0 ea1 eb0 eb1 eo0 eo1 : DyEst} {ma? mb? : Option (MagDyEst × MagDyEst)}
    (hty : ty.packed = true) (hrnd : m.rnd = none) (hsat : m.sat = false)
    (_happrox : m.approx = false) (_hfull : m.full = false)
    (hnm : readsMath (.app2 (.fbin op m ty) a b) = false)
    (hchk0 : checkFbinArith ty.fmt op m.ftz false ea0 eb0 eo0 = true)
    (hchk1 : checkFbinArith ty.fmt op m.ftz false ea1 eb1 eo1 = true)
    (ha : (WriteDyEst.pair ty (ea0, ea1) ma?).Holds unspecified env M0 a)
    (hb : (WriteDyEst.pair ty (eb0, eb1) mb?).Holds unspecified env M0 b) :
    (WriteDyEst.pair ty (eo0, eo1) none).Holds unspecified env M0 (.app2 (.fbin op m ty) a b) := by
  unfold checkFbinArith at hchk0 hchk1
  cases hp0 : propagateArithDy op false (ea0.flush ty.fmt m.ftz) (eb0.flush ty.fmt m.ftz) with
  | none => simp [hp0] at hchk0
  | some q0 =>
    cases hp1 : propagateArithDy op false (ea1.flush ty.fmt m.ftz) (eb1.flush ty.fmt m.ftz) with
    | none => simp [hp1] at hchk1
    | some q1 =>
      obtain ⟨r0, a0, l0, h0⟩ := q0
      obtain ⟨r1, a1, l1, h1⟩ := q1
      simp only [hp0] at hchk0
      simp only [hp1] at hchk1
      have hfixed : op.fixed m = true := by
        cases op <;> simp [propagateArithDy] at hp0 <;> simp [FBin.fixed]
      have hCheckOut0 : (0 : 𝕜) ≤ eo0.rel.toField ∧ (0 : 𝕜) ≤ eo0.abs.toField := by
        unfold checkFit at hchk0
        split_ifs at hchk0
        · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk0
          exact ⟨Dy.nonneg_sound hchk0.1.1.1.1.1, Dy.nonneg_sound hchk0.1.1.1.1.2⟩
        · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk0
          exact ⟨Dy.nonneg_sound hchk0.2.1.1.1.1.1, Dy.nonneg_sound hchk0.2.1.1.1.1.2⟩
      have hCheckOut1 : (0 : 𝕜) ≤ eo1.rel.toField ∧ (0 : 𝕜) ≤ eo1.abs.toField := by
        unfold checkFit at hchk1
        split_ifs at hchk1
        · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk1
          exact ⟨Dy.nonneg_sound hchk1.1.1.1.1.1, Dy.nonneg_sound hchk1.1.1.1.1.2⟩
        · simp only [DyEst.leWeaken, Bool.and_eq_true] at hchk1
          exact ⟨Dy.nonneg_sound hchk1.2.1.1.1.1.1, Dy.nonneg_sound hchk1.2.1.1.1.1.2⟩
      refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, hCheckOut0.1, hCheckOut0.2, hCheckOut1.1, hCheckOut1.2], fun vExact hv => ?_⟩, trivial⟩
      obtain ⟨va, vb, hva, hvb, hf⟩ := exactVal_app2_some hnm hv
      obtain ⟨vaHw, haHw, hLanesA⟩ := ha.1.2 va hva
      obtain ⟨vbHw, hbHw, hLanesB⟩ := hb.1.2 vb hvb
      obtain ⟨x0, x0Hw, hx0E, hx0H, hx0Lo, hx0Hi, hx0Err⟩ := hLanesA false
      obtain ⟨x1, x1Hw, hx1E, hx1H, hx1Lo, hx1Hi, hx1Err⟩ := hLanesA true
      obtain ⟨y0, y0Hw, hy0E, hy0H, hy0Lo, hy0Hi, hy0Err⟩ := hLanesB false
      obtain ⟨y1, y1Hw, hy1E, hy1H, hy1Lo, hy1Hi, hy1Err⟩ := hLanesB true
      obtain ⟨ha0R, ha0A⟩ := ha.1.1 false
      obtain ⟨ha1R, ha1A⟩ := ha.1.1 true
      obtain ⟨hb0R, hb0A⟩ := hb.1.1 false
      obtain ⟨hb1R, hb1A⟩ := hb.1.1 true
      obtain ⟨hfx0R, hfx0A, hfx0Lo, hfx0Hi, hfx0E⟩ := DyEst.flush_sound ty.fmt m.ftz ha0R ha0A hx0Lo hx0Hi hx0Err
      obtain ⟨hfy0R, hfy0A, hfy0Lo, hfy0Hi, hfy0E⟩ := DyEst.flush_sound ty.fmt m.ftz hb0R hb0A hy0Lo hy0Hi hy0Err
      obtain ⟨hfx1R, hfx1A, hfx1Lo, hfx1Hi, hfx1E⟩ := DyEst.flush_sound ty.fmt m.ftz ha1R ha1A hx1Lo hx1Hi hx1Err
      obtain ⟨hfy1R, hfy1A, hfy1Lo, hfy1Hi, hfy1E⟩ := DyEst.flush_sound ty.fmt m.ftz hb1R hb1A hy1Lo hy1Hi hy1Err
      obtain ⟨z0, z0Hw, hz0, hz0Hw, hz0Lo, hz0Hi, hz0E⟩ :=
        propagateArithDy_sound hp0 hfx0R hfx0A hfy0R hfy0A hfx0Lo hfx0Hi hfy0Lo hfy0Hi hfx0E hfy0E (fun h => Bool.noConfusion h)
      obtain ⟨z1, z1Hw, hz1, hz1Hw, hz1Lo, hz1Hi, hz1E⟩ :=
        propagateArithDy_sound hp1 hfx1R hfx1A hfy1R hfy1A hfx1Lo hfx1Hi hfy1Lo hfy1Hi hfx1E hfy1E (fun h => Bool.noConfusion h)
      obtain ⟨_, _, r0Hw, hr0Hw, hr0Lo, hr0Hi, hr0E⟩ := checkFit_sound ty hchk0 hz0Lo hz0Hi hz0E
      obtain ⟨_, _, r1Hw, hr1Hw, hr1Lo, hr1Hi, hr1E⟩ := checkFit_sound ty hchk1 hz1Lo hz1Hi hz1E
      rw [evalVal_fbin_exact env M0 op m hsat ty va vb] at hf
      simp only [FP.exactLanes, hty, ↓reduceIte, hx0E, hy0E, hx1E, hy1E, Option.bind_eq_bind,
        Option.bind_some, hz0, hz1, Option.pure_def, Option.some.injEq] at hf
      subst hf
      refine ⟨.pair (.num ty.fmt r0Hw) (.num ty.fmt r1Hw), ?_, fun hi => ?_⟩
      · simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
        apply fn2_hwEvalWithInf_of_some
        simp only [Fn2.hwEval, hfixed, ↓reduceIte, hwLanes_packed _ _ _ hty,
          hx0H, hy0H, hx1H, hy1H, Option.bind_eq_bind, Option.pure_def,
          Option.map_some, Option.bind_some, flushIn_coe, hz0Hw, hz1Hw,
          hsat, Bool.false_eq_true, ↓reduceIte, hwFit_eq_ftz_nearest ty (Or.inl hrnd), hr0Hw, hr1Hw]
      · cases hi with
        | false => exact ⟨z0, r0Hw, by simp [FP.elem, hty, Val.half, FP.ofVal], by simp [FP.elem, hty, Val.half, FP.ofVal], hr0Lo, hr0Hi, hr0E⟩
        | true => exact ⟨z1, r1Hw, by simp [FP.elem, hty, Val.half, FP.ofVal], by simp [FP.elem, hty, Val.half, FP.ofVal], hr1Lo, hr1Hi, hr1E⟩

/-- Rule: `pack .b64 a b` of two scalar `f32` values produces
`WriteDyEst.halves .b64 (.one .fp32 ea none) (.one .fp32 eb none)`. -/
theorem rule_writeHalves_pack64_one {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {a b : SymTerm} {ea eb : DyEst}
    (ha : ea.Holds unspecified env M0 .fp32 a) (hb : eb.Holds unspecified env M0 .fp32 b) :
    (WriteDyEst.halves .b64 (.one .fp32 ea none) (.one .fp32 eb none)).Holds unspecified env M0 (.app2 (.pack .b64) a b) :=
  ⟨⟨rule_pack64Lo_f32 ha hb, trivial⟩, ⟨rule_pack64Hi_f32 ha hb, trivial⟩⟩

/-- Rule: `Fn1.assumed site` is an annotation tag whose exact and hardware semantics are the identity. -/
theorem rule_assumed_dy {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {s : Nat} {a : SymTerm} {e : DyEst}
    (ha : e.Holds unspecified env M0 F a) :
    e.Holds unspecified env M0 F (.app1 (.assumed s) a) := by
  refine ⟨ha.1, ha.2.1, fun v hv => ?_⟩
  obtain ⟨va, hva, hfn⟩ := exactVal_app1_some rfl hv
  simp only [Fn1.evalVal, Option.some.injEq] at hfn; subst hfn
  obtain ⟨ex, hw, vHw, hhw, hE, hH, hlo, hhi, herr⟩ := ha.2.2 va hva
  refine ⟨ex, hw, vHw, ?_, hE, hH, hlo, hhi, herr⟩
  simp only [SymTerm.hwVal, hhw, Option.bind_eq_bind, Option.bind_some]
  rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.assumed s) rfl]
  rfl

/-- Rule: `Fn1.assumed site` preserves `MagDyEst.Holds` identically. -/
theorem rule_assumed_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {s : Nat} {a : SymTerm} {m : MagDyEst}
    (ha : m.Holds unspecified env M0 F a) :
    m.Holds unspecified env M0 F (.app1 (.assumed s) a) := by
  refine ⟨ha.1, ha.2.1, ha.2.2.1, fun v hv => ?_⟩
  obtain ⟨va, hva, hfn⟩ := exactVal_app1_some rfl hv
  simp only [Fn1.evalVal, Option.some.injEq] at hfn; subst hfn
  obtain ⟨ex, hw, M, vHw, hhw, hE, hH, h1, h2, herr⟩ := ha.2.2.2 va hva
  refine ⟨ex, hw, M, vHw, ?_, hE, hH, h1, h2, herr⟩
  simp only [SymTerm.hwVal, hhw, Option.bind_eq_bind, Option.bind_some]
  rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.assumed s) rfl]
  rfl

/-! ### 32-Bit Pack Reassembly of Split 16-Bit Halves (`pack .b32` as `.fp32`) -/

/-- Reassembling the `.lo .b32` and `.hi .b32` halves of any value `v` via `pack .b32`
preserves its `.fp32` decoding (`FP.ofVal .fp32`) identically. -/
theorem pack32_lo_hi_ofVal_fp32 (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) {v vlo vhi vp : Val 𝕜}
    (hlo : Fn1.evalVal M0 (.lo .b32) v = some vlo)
    (hhi : Fn1.evalVal M0 (.hi .b32) v = some vhi)
    (hpk : Fn2.evalVal env M0 (.pack .b32) vlo vhi = some vp) :
    FP.ofVal .fp32 vp = FP.ofVal .fp32 v := by
  have h16 : (2 : ℤ) ^ (16 : ℕ) = 65536 := by norm_num
  have h32 : (2 : ℤ) ^ (32 : ℕ) = 4294967296 := by norm_num
  cases v with
  | int z =>
    simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      Width.bits, Option.map_some, Option.some.injEq] at hlo hhi
    subst hlo; subst hhi
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      Width.bits, Option.map_some, Option.some.injEq] at hpk
    subst hpk
    simp only [FP.ofVal]
    have hre : z % 2 ^ 16 % 2 ^ 16 + z / 2 ^ 16 % 2 ^ 16 % 2 ^ 16 * 2 ^ 16 = z % 2 ^ 32 := by
      rw [Int.emod_emod, Int.emod_emod, h16, h32]; omega
    rw [hre]
    exact ofBits_emod (𝕜 := 𝕜) (F := .fp32) z
  | num f x =>
    simp only [Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
      Thread.eval, RegFile.get, PackTy.part, Val.half, withSome] at hlo
    cases hlo
  | pair lo hi =>
    have hlo' : vlo = lo := by
      simp only [Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
        Thread.eval, RegFile.get, PackTy.part, Val.half, withSome, Thread.setOpt, Thread.set,
        Thread.next, RegFile.set] at hlo
      exact (Option.some.inj hlo).symm
    have hhi' : vhi = hi := by
      simp only [Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
        Thread.eval, RegFile.get, PackTy.part, Val.half, withSome, Thread.setOpt, Thread.set,
        Thread.next, RegFile.set] at hhi
      exact (Option.some.inj hhi).symm
    subst hlo'; subst hhi'
    cases vlo with
    | int x =>
      cases vhi with
      | int y =>
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
          Width.bits, Option.map_some, Option.some.injEq] at hpk
        subst hpk; rfl
      | num _ _ | pair _ _ =>
        simp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
          Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PackTy.whole,
          PtxSem.Semantics.upd, Option.some.injEq] at hpk
        subst hpk; rfl
    | num _ _ | pair _ _ =>
      simp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
        Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PackTy.whole,
        PtxSem.Semantics.upd, Option.some.injEq] at hpk
      subst hpk; rfl

/-- Rule: `pack .b32` with an opaque operand (`unknown` or `initShared`) has `exactVal = none`. -/
theorem rule_pack32_opaque_tail {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {a b : SymTerm} {e : DyEst}
    (hnn : (e.rel.nonneg && e.abs.nonneg) = true)
    (hop : isOpaqueTerm a = true ∨ isOpaqueTerm b = true) :
    e.Holds unspecified env M0 F (.app2 (.pack .b32) a b) := by
  simp only [Bool.and_eq_true] at hnn
  refine ⟨Dy.nonneg_sound hnn.1, Dy.nonneg_sound hnn.2, fun v hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, _⟩ := exactVal_app2_some rfl hv
  rcases hop with ha | hb
  · rw [exactVal_of_isOpaqueTerm ha] at hva; cases hva
  · rw [exactVal_of_isOpaqueTerm hb] at hvb; cases hvb

/-- Rule: strip a dead `selp` arm (`c ≠ 1`) on the left operand of `pack .b32`. -/
theorem rule_pack32_selp_deadThenL {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c a b rhs : SymTerm} {e : DyEst}
    (hcNoR : c.noRounding = true)
    (hcFalse : ∀ cv, c.evalVal env M0 = some cv → cv ≠ .int 1)
    (hrest : e.Holds unspecified env M0 F (.app2 (.pack .b32) b rhs)) :
    e.Holds unspecified env M0 F (.app2 (.pack .b32) (.app3 .selp c a b) rhs) := by
  refine ⟨hrest.1, hrest.2.1, fun v hv => ?_⟩
  obtain ⟨vL, vR, hvL, hvR, hpk⟩ := exactVal_app2_some rfl hv
  have hnmS : readsMath (.app3 .selp c a b) = false := rfl
  simp only [exactVal, readExp_of_readsMath_false hnmS, readExpChildren, SymTerm.evalVal,
    readExp_of_noRounding c hcNoR, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvL
  obtain ⟨vc, hvc, hbr⟩ := hvL
  have hne := hcFalse vc hvc
  simp only [hne, ↓reduceIte] at hbr
  have hvRest : exactVal env M0 (.app2 (.pack .b32) b rhs) = some v := by
    have hnmP : readsMath (.app2 (.pack .b32) b rhs) = false := rfl
    simp only [exactVal, readExp_of_readsMath_false hnmP, readExpChildren, SymTerm.evalVal,
      Option.bind_eq_bind, Option.bind_some, show b.readExp.evalVal env M0 = some vL from hbr,
      show rhs.readExp.evalVal env M0 = some vR from hvR, hpk]
  obtain ⟨ex, hw, vHw, hhw, hE, hH, hlo, hhi, herr⟩ := hrest.2.2 v hvRest
  refine ⟨ex, hw, vHw, ?_, hE, hH, hlo, hhi, herr⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hhw ⊢
  rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hvc, Option.bind_some]
  simp only [hne, ↓reduceIte]
  exact hhw

/-- Rule: strip a dead `selp` arm (`c ≠ 1`) on the right operand of `pack .b32`. -/
theorem rule_pack32_selp_deadThenR {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {lhs c a b : SymTerm} {e : DyEst}
    (hcNoR : c.noRounding = true)
    (hcFalse : ∀ cv, c.evalVal env M0 = some cv → cv ≠ .int 1)
    (hrest : e.Holds unspecified env M0 F (.app2 (.pack .b32) lhs b)) :
    e.Holds unspecified env M0 F (.app2 (.pack .b32) lhs (.app3 .selp c a b)) := by
  refine ⟨hrest.1, hrest.2.1, fun v hv => ?_⟩
  obtain ⟨vL, vR, hvL, hvR, hpk⟩ := exactVal_app2_some rfl hv
  have hnmS : readsMath (.app3 .selp c a b) = false := rfl
  simp only [exactVal, readExp_of_readsMath_false hnmS, readExpChildren, SymTerm.evalVal,
    readExp_of_noRounding c hcNoR, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvR
  obtain ⟨vc, hvc, hbr⟩ := hvR
  have hne := hcFalse vc hvc
  simp only [hne, ↓reduceIte] at hbr
  have hvRest : exactVal env M0 (.app2 (.pack .b32) lhs b) = some v := by
    have hnmP : readsMath (.app2 (.pack .b32) lhs b) = false := rfl
    simp only [exactVal, readExp_of_readsMath_false hnmP, readExpChildren, SymTerm.evalVal,
      Option.bind_eq_bind, Option.bind_some, show lhs.readExp.evalVal env M0 = some vL from hvL,
      show b.readExp.evalVal env M0 = some vR from hbr, hpk]
  obtain ⟨ex, hw, vHw, hhw, hE, hH, hlo, hhi, herr⟩ := hrest.2.2 v hvRest
  refine ⟨ex, hw, vHw, ?_, hE, hH, hlo, hhi, herr⟩
  simp only [SymTerm.hwVal, Option.bind_eq_bind] at hhw ⊢
  cases hL : lhs.hwVal unspecified env M0 with
  | none => simp [hL] at hhw
  | some vLh =>
    simp only [hL, Option.bind_some] at hhw ⊢
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hvc, Option.bind_some]
    simp only [hne, ↓reduceIte]
    exact hhw

/-- Rule: synchronized `selp` pair under `pack .b32` when `c1.evalVal = c2.evalVal`. -/
theorem rule_pack32_selp_matched {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c1 a1 b1 c2 a2 b2 : SymTerm} {eA eB out : DyEst}
    (hc1NoR : c1.noRounding = true) (hc2NoR : c2.noRounding = true)
    (hcEq : c1.evalVal env M0 = c2.evalVal env M0)
    (hA : eA.Holds unspecified env M0 F (.app2 (.pack .b32) a1 a2))
    (hB : eB.Holds unspecified env M0 F (.app2 (.pack .b32) b1 b2))
    (hchk : checkSelpHull eA eB out = true) :
    out.Holds unspecified env M0 F (.app2 (.pack .b32) (.app3 .selp c1 a1 b1) (.app3 .selp c2 a2 b2)) := by
  simp only [checkSelpHull, DyEst.leWeaken, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hoR, hoA⟩, hwR⟩, hwA⟩, hwLo⟩, hwHi⟩ := hchk
  have hRle := Dy.le_sound (𝕜 := 𝕜) hwR
  have hAle := Dy.le_sound (𝕜 := 𝕜) hwA
  have hLole := Dy.le_sound (𝕜 := 𝕜) hwLo
  have hHile := Dy.le_sound (𝕜 := 𝕜) hwHi
  rw [Dy.toField_max] at hRle hAle hHile
  rw [Dy.toField_min] at hLole
  refine ⟨Dy.nonneg_sound hoR, Dy.nonneg_sound hoA, fun v hv => ?_⟩
  obtain ⟨vL, vR, hvL, hvR, hpk⟩ := exactVal_app2_some rfl hv
  have hnmS1 : readsMath (.app3 .selp c1 a1 b1) = false := rfl
  have hnmS2 : readsMath (.app3 .selp c2 a2 b2) = false := rfl
  simp only [exactVal, readExp_of_readsMath_false hnmS1, readExpChildren, SymTerm.evalVal,
    readExp_of_noRounding c1 hc1NoR, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvL
  simp only [exactVal, readExp_of_readsMath_false hnmS2, readExpChildren, SymTerm.evalVal,
    readExp_of_noRounding c2 hc2NoR, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvR
  obtain ⟨vc1, hvc1, hbr1⟩ := hvL
  obtain ⟨vc2, hvc2, hbr2⟩ := hvR
  have hvcEq : vc2 = vc1 := by rw [← hcEq, hvc1, Option.some.injEq] at hvc2; exact hvc2.symm
  subst hvcEq
  by_cases h1 : vc2 = .int 1
  · simp only [h1, ↓reduceIte] at hbr1 hbr2
    have hvA : exactVal env M0 (.app2 (.pack .b32) a1 a2) = some v := by
      have hnmP : readsMath (.app2 (.pack .b32) a1 a2) = false := rfl
      simp only [exactVal, readExp_of_readsMath_false hnmP, readExpChildren, SymTerm.evalVal,
        Option.bind_eq_bind, Option.bind_some, show a1.readExp.evalVal env M0 = some vL from hbr1,
        show a2.readExp.evalVal env M0 = some vR from hbr2, hpk]
    obtain ⟨ex, hw, vHw, hhw, hE, hH, hlo, hhi, herr⟩ := hA.2.2 v hvA
    refine ⟨ex, hw, vHw, ?_, hE, hH, (hLole.trans (min_le_left _ _)).trans hlo,
      hhi.trans ((le_max_left _ _).trans hHile), ?_⟩
    · simp only [SymTerm.hwVal, Option.bind_eq_bind] at hhw ⊢
      rw [hwVal_eq_evalVal unspecified env M0 c1 hc1NoR, hvc1, Option.bind_some]
      simp only [h1, ↓reduceIte]
      cases ha1 : a1.hwVal unspecified env M0 with
      | none => simp [ha1] at hhw
      | some va1 =>
        simp only [ha1, Option.bind_some] at hhw ⊢
        rw [hwVal_eq_evalVal unspecified env M0 c2 hc2NoR, ← hcEq, hvc1, Option.bind_some]
        simp only [h1, ↓reduceIte]
        exact hhw
    · have h1r : eA.rel.toField * |ex| ≤ out.rel.toField * |ex| :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hRle) (abs_nonneg ex)
      have h1a : (eA.abs.toField : 𝕜) ≤ out.abs.toField := (le_max_left _ _).trans hAle
      linarith
  · simp only [h1, ↓reduceIte] at hbr1 hbr2
    have hvB : exactVal env M0 (.app2 (.pack .b32) b1 b2) = some v := by
      have hnmP : readsMath (.app2 (.pack .b32) b1 b2) = false := rfl
      simp only [exactVal, readExp_of_readsMath_false hnmP, readExpChildren, SymTerm.evalVal,
        Option.bind_eq_bind, Option.bind_some, show b1.readExp.evalVal env M0 = some vL from hbr1,
        show b2.readExp.evalVal env M0 = some vR from hbr2, hpk]
    obtain ⟨ex, hw, vHw, hhw, hE, hH, hlo, hhi, herr⟩ := hB.2.2 v hvB
    refine ⟨ex, hw, vHw, ?_, hE, hH, (hLole.trans (min_le_right _ _)).trans hlo,
      hhi.trans ((le_max_right _ _).trans hHile), ?_⟩
    · simp only [SymTerm.hwVal, Option.bind_eq_bind] at hhw ⊢
      rw [hwVal_eq_evalVal unspecified env M0 c1 hc1NoR, hvc1, Option.bind_some]
      simp only [h1, ↓reduceIte]
      cases hb1 : b1.hwVal unspecified env M0 with
      | none => simp [hb1] at hhw
      | some vb1 =>
        simp only [hb1, Option.bind_some] at hhw ⊢
        rw [hwVal_eq_evalVal unspecified env M0 c2 hc2NoR, ← hcEq, hvc1, Option.bind_some]
        simp only [h1, ↓reduceIte]
        exact hhw
    · have h1r : eB.rel.toField * |ex| ≤ out.rel.toField * |ex| :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hRle) (abs_nonneg ex)
      have h1a : (eB.abs.toField : 𝕜) ≤ out.abs.toField := (le_max_right _ _).trans hAle
      linarith

/-- Rule: `pack .b32 (lo .b32 (initCell .w32 aLo)) (hi .b32 (initCell .w32 aHi))` where `aLo` and
`aHi` evaluate to the same address and `initCell .w32 aLo` is a finite `.fp32` read in `reads`. -/
theorem rule_pack32_lo_hi_initCell_fp32 {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads env M0)
    {r : ReadSummary} (hr : r ∈ reads)
    {aLo aHi : SymTerm}
    (hs : (.app1 (.initCell .w32) aLo) ∈ readElements r)
    {ρ : InputRange} (hρ : S.inputRange .fp32 r.view = some ρ)
    (hfin : ρ.negInf = false)
    (hnoRLo : aLo.noRounding = true) (hnoRHi : aHi.noRounding = true)
    (hEq : aLo.evalVal env M0 = aHi.evalVal env M0)
    {out : DyEst} (hchk : checkLeafRange ρ.lo ρ.hi out = true) :
    out.Holds unspecified env M0 .fp32
      (.app2 (.pack .b32) (.app1 (.lo .b32) (.app1 (.initCell .w32) aLo))
                          (.app1 (.hi .b32) (.app1 (.initCell .w32) aHi))) := by
  simp only [checkLeafRange, DyEst.valid, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hR, hA⟩, _⟩, hLo⟩, hHi⟩ := hchk
  have hnoRAll : (SymTerm.app2 (.pack .b32) (.app1 (.lo .b32) (.app1 (.initCell .w32) aLo))
      (.app1 (.hi .b32) (.app1 (.initCell .w32) aHi))).noRounding = true := by
    simp [SymTerm.noRounding, Fn1.rounds, Fn2.rounds, hnoRLo, hnoRHi]
  refine ⟨Dy.nonneg_sound hR, Dy.nonneg_sound hA, fun vp hv => ?_⟩
  rw [exactVal_of_noRounding hnoRAll] at hv
  have hvCopy := hv
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨vlo, ⟨v, ⟨a, haLo, hcellLo⟩, hlo⟩, vhi, ⟨v', ⟨a', haHi, hcellHi⟩, hhi⟩, hpk⟩ := hv
  rw [← hEq, haLo, Option.some.injEq] at haHi
  subst haHi
  rw [hcellLo, Option.some.injEq] at hcellHi
  subst hcellHi
  have hofEq : FP.ofVal .fp32 vp = FP.ofVal .fp32 v := pack32_lo_hi_ofVal_fp32 env M0 hlo hhi hpk
  have hvLoCell : (SymTerm.app1 (.initCell .w32) aLo).evalVal env M0 = some v := by
    simp [SymTerm.evalVal, haLo, hcellLo]
  rcases hreads.1 r hr _ hs .fp32 ρ hρ v hvLoCell with ⟨hinf, _⟩ | ⟨x, hof, hxLo, hxHi⟩
  · simp [hfin] at hinf
  · rw [← hofEq] at hof
    refine ⟨x, x, vp, by rw [hwVal_eq_evalVal unspecified env M0 _ hnoRAll, hvCopy], hof, hof,
      (Dy.leRat_sound hLo).trans hxLo, hxHi.trans (Dy.ratLe_sound hHi), ?_⟩
    rw [sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (Dy.nonneg_sound hR) (abs_nonneg x)) (Dy.nonneg_sound hA)

end Soundness

end PtxSem.Symbolic.Reconstruct.Numerics
