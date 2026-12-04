import Reconstruct.Numerics.StandardModel
import PtxSem.Semantics.Float
import PtxSem.Symbolic.ValueEval

/-!
# The hardware's result of one float instruction

PtxSem's semantics gives an instruction's result exactly: its operands flushed under `.ftz`
(`FP.flushIn`), the operation (`FP.bin`, `FP.fma`, `FP.un`), then the format's range and `.ftz`
(`FP.fit`). The hardware rounds between the last two steps: to its format's grid by the
instruction's rounding mode (`roundBy`), then the same range applies (`hwFit`). On a value of the
grid, `FP.fit`'s thresholds are the hardware's: what rounds to zero is 0, what overflows is the
mode's infinity or largest finite value.

`abs_hwFit_sub_le` is the new rounding of a node in the induction of `ErrorBound/README.md`: where
the hardware's result is finite and the exact result within the format's largest finite value, it is
off by at most `roundUnit · |y| + fitEta`.

`SymTerm.hwVal` is `code_FP`: a term valued as `evalVal` values it, each float node the hardware's
result of its instruction.
-/

namespace ErrorBound

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- Rounding to format `F`'s grid by a PTX rounding mode (none: the default, to nearest even), with
no upper limit on the exponent: the range is `FP.fit`'s. -/
def roundBy (F : FloatFormat) : Option FRnd → 𝕜 → 𝕜
  | none, x | some .rn, x => roundTo F.p F.emin x
  | some .rz, x => roundTowardZero F.p F.emin x
  | some .rm, x => roundDown F.p F.emin x
  | some .rp, x => roundUp F.p F.emin x

/-- The hardware's result of type `t` under modifiers `m`, from the exact result `z` of the operation
on its operands (flushed under `.ftz`): rounded to the grid by `m`'s mode, then fit to the format's
range as `FP.fit` fits the semantics' exact result. -/
def hwFit (t : FTy) (m : FMods) (z : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  FP.fit t m (z.map (roundBy t.fmt m.rnd))

/-- The relative error of one rounding by mode `rnd` to format `F`: half a spacing to nearest, a
whole spacing directed. -/
def roundUnit (F : FloatFormat) : Option FRnd → 𝕜
  | none | some .rn => 2 ^ (-(F.p : ℤ))
  | some .rz | some .rm | some .rp => 2 ^ (1 - (F.p : ℤ))

/-- The absolute error of one rounding by mode `rnd` to format `F`: half the smallest subnormal to
nearest, a whole one directed. -/
def roundEta (F : FloatFormat) : Option FRnd → 𝕜
  | none | some .rn => 2 ^ (F.emin - F.p)
  | some .rz | some .rm | some .rp => 2 ^ (F.emin - F.p + 1)

/-- The absolute error of one rounding under modifiers `m`: `roundEta`, and under `.ftz` up to the
smallest normal more (a flushed result). -/
def fitEta (F : FloatFormat) (m : FMods) : 𝕜 :=
  roundEta F m.rnd + (if m.ftz then 2 ^ F.emin else 0)

/-- The rounded value is a multiple of the spacing at `x`, which is at least the smallest
subnormal: below it, the rounded value is 0. -/
theorem roundBy_eq_zero (F : FloatFormat) (rnd : Option FRnd) (x : 𝕜)
    (hsmall : |roundBy F rnd x| < 2 ^ (F.emin - F.p + 1)) : roundBy F rnd x = 0 := by
  have hulp : (2 : 𝕜) ^ (F.emin - F.p + 1) ≤ ulp F.p F.emin x := by
    unfold ulp
    exact zpow_le_zpow_right₀ (by norm_num) (by have := le_max_right (Int.log 2 |x|) F.emin; omega)
  -- the rounded value is `ulp · k` for an integer `k`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, roundBy F rnd x = ulp F.p F.emin x * k := by
    rcases rnd with _ | _ | _ | _ | _
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · simp only [roundBy, roundTowardZero]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hpos : (0 : 𝕜) < 2 ^ (F.emin - F.p + 1) := zpow_pos (by norm_num) _
  rw [hk, abs_mul, abs_of_pos (lt_of_lt_of_le hpos hulp)] at hsmall
  have hk0 : k = 0 := by
    by_contra hne
    have : (1 : 𝕜) ≤ |(k : 𝕜)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    nlinarith
  rw [hk, hk0, Int.cast_zero, mul_zero]

/-- The error of one rounding by mode `rnd`, before the range. -/
theorem abs_roundBy_sub_le (F : FloatFormat) (rnd : Option FRnd) (y : 𝕜) :
    |roundBy F rnd y - y| ≤ roundUnit F rnd * |y| + roundEta F rnd := by
  rcases rnd with _ | _ | _ | _ | _
  · exact abs_roundTo_sub_le F.p F.emin y
  · exact abs_roundTo_sub_le F.p F.emin y
  · exact abs_roundTowardZero_sub_le F.p F.emin y
  · exact abs_roundDown_sub_le F.p F.emin y
  · exact abs_roundUp_sub_le F.p F.emin y

omit [FloorRing 𝕜] in
/-- Clamping to `[-bound, bound]` brings a value no farther from one inside it. -/
theorem abs_clamp_sub_le {bound x y : 𝕜} (hy : |y| ≤ bound) :
    |max (-bound) (min bound x) - y| ≤ |x - y| := by
  rw [abs_le] at hy
  rcases le_total x bound with hx | hx
  · rw [min_eq_right hx]
    rcases le_total (-bound) x with hx' | hx'
    · rw [max_eq_right hx']
    · rw [max_eq_left hx', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left hx, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

/-- A format's largest finite value is not negative. -/
theorem maxFinite_nonneg (F : FloatFormat) : (0 : 𝕜) ≤ F.maxFinite := by
  unfold FloatFormat.maxFinite
  have hpow : (2 : 𝕜) ^ (-(F.mbits : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpos : (0 : 𝕜) ≤ 2 ^ F.emax := (zpow_pos (by norm_num) _).le
  apply mul_nonneg _ hpos
  split_ifs <;> linarith

/-- What `FP.fit` gives a finite value `x` when its result is a finite `r`: 0 (from a value below the
smallest subnormal, or below the smallest normal under `.ftz`), `x` itself, or `x` clamped to the
format's largest finite value. -/
theorem fit_eq_coe_cases (t : FTy) (m : FMods) {x r : 𝕜}
    (h : FP.fit t m (x : ExtReal 𝕜) = some (r : ExtReal 𝕜)) :
    (r = 0 ∧ (|x| < 2 * FP.halfSubnormal t.fmt ∨ (m.ftz = true ∧ |x| < 2 ^ t.fmt.emin))) ∨ r = x ∨
      r = max (-t.fmt.maxFinite) (min t.fmt.maxFinite x) := by
  have hhalf : (0 : 𝕜) < FP.halfSubnormal t.fmt := zpow_pos (by norm_num) _
  have hmx := maxFinite_nonneg (𝕜 := 𝕜) t.fmt
  obtain ⟨rnd, ftz, sat, approx, full⟩ := m
  simp only at h ⊢
  unfold FP.fit at h
  simp only [ExtReal.toReal?_coe] at h
  -- with the mode known, the conditions of `FP.fit` reduce; then its first `if` is whether it is 0
  rcases rnd with _ | _ | _ | _ | _ <;>
    simp only [Option.some.injEq, reduceCtorEq, or_false, false_or, or_true, false_and,
      true_and, ↓reduceIte] at h
  · -- to nearest (the default)
    split at h
    · next hz =>
      left
      refine ⟨by simpa using h.symm, ?_⟩
      rcases hz with hxs | ⟨hf, hxs⟩
      · left; linarith
      · right; exact ⟨hf, by linarith⟩
    · right; left
      split at h
      · simp at h
      · split at h
        · simp at h
        · simpa using h.symm
  · -- `.rn`
    split at h
    · next hz =>
      left
      refine ⟨by simpa using h.symm, ?_⟩
      rcases hz with hxs | ⟨hf, hxs⟩
      · left; linarith
      · right; exact ⟨hf, by linarith⟩
    · right; left
      split at h
      · simp at h
      · split at h
        · simp at h
        · simpa using h.symm
  · -- toward zero: clamped
    split at h
    · next hz =>
      left
      refine ⟨by simpa using h.symm, ?_⟩
      rcases hz with hxs | ⟨hf, hxs⟩
      · left; exact hxs
      · right; exact ⟨hf, hxs⟩
    · right; right
      simp only [Option.some.injEq, WithBot.coe_inj, WithTop.coe_inj, WithTop.coe_inj] at h
      exact h.symm
  · -- toward -inf: the largest finite value above it, -inf below it
    split at h
    · next hz =>
      left
      refine ⟨by simpa using h.symm, ?_⟩
      rcases hz with ⟨hx0, hxs⟩ | ⟨hf, hxs⟩
      · left; rw [abs_of_nonneg hx0]; exact hxs
      · right; exact ⟨hf, hxs⟩
    · right
      split at h
      · next hover =>
        right
        have hr : r = t.fmt.maxFinite := by simpa using h.symm
        rw [hr, min_eq_left hover.le, max_eq_right (by linarith)]
      · split at h
        · simp at h
        · left; simpa using h.symm
  · -- toward +inf: +inf above it, the least finite value below it
    split at h
    · next hz =>
      left
      refine ⟨by simpa using h.symm, ?_⟩
      rcases hz with ⟨hxs, hx0⟩ | ⟨hf, hxs⟩
      · left; rw [abs_of_nonpos hx0]; linarith
      · right; exact ⟨hf, hxs⟩
    · right
      split at h
      · simp at h
      · split at h
        · next hover hunder =>
          right
          have hr : r = -t.fmt.maxFinite := (ExtReal.coe_injective (Option.some.inj h)).symm
          rw [hr, min_eq_right (by linarith), max_eq_left hunder.le]
        · left; simpa using h.symm

/-- `FP.fit` of a finite value is never `+inf` (that is its `none`). -/
theorem _root_.PtxSem.Semantics.FP.fit_coe_ne_top (t : FTy) (m : FMods) (y : 𝕜) :
    FP.fit t m ((y : 𝕜) : ExtReal 𝕜) ≠ some ⊤ := by
  have hzero : (0 : ExtReal 𝕜) ≠ ⊤ := fun h => WithTop.zero_ne_top (WithBot.coe_injective h)
  unfold FP.fit
  simp only [ExtReal.toReal?_coe]
  split_ifs <;> (try split) <;> (try split_ifs) <;> simp [hzero, WithTop.coe_ne_top]

/-- The new rounding of a node: where the hardware's result `r` of an exact result `y` is finite and
`|y|` at most the format's largest finite value, `r` is within `roundUnit · |y| + fitEta` of `y`. -/
theorem abs_hwFit_sub_le (t : FTy) (m : FMods) {y r : 𝕜}
    (hfit : hwFit t m (y : ExtReal 𝕜) = some (r : ExtReal 𝕜))
    (hmargin : |y| ≤ t.fmt.maxFinite) :
    |r - y| ≤ roundUnit t.fmt m.rnd * |y| + fitEta t.fmt m := by
  set F := t.fmt with hF
  set x := roundBy F m.rnd y with hx
  have hround := abs_roundBy_sub_le F m.rnd y
  rw [← hx] at hround
  have hzero := roundBy_eq_zero F m.rnd y
  rw [← hx] at hzero
  have hftz : 0 ≤ (if m.ftz then (2 : 𝕜) ^ F.emin else 0) := by
    split_ifs
    · exact (zpow_pos (by norm_num) _).le
    · exact le_rfl
  have hsub : (2 : 𝕜) * FP.halfSubnormal F = 2 ^ (F.emin - F.p + 1) := by
    unfold FP.halfSubnormal
    rw [zpow_add_one₀ two_ne_zero, mul_comm]
  have hhalf : FP.halfSubnormal F < (2 : 𝕜) ^ (F.emin - F.p + 1) := by
    rw [← hsub]
    have : (0 : 𝕜) < FP.halfSubnormal F := zpow_pos (by norm_num) _
    linarith
  have hB : |x - y| ≤ roundUnit F m.rnd * |y| + fitEta F m := by unfold fitEta; linarith
  have hfit' : FP.fit t m (x : ExtReal 𝕜) = some (r : ExtReal 𝕜) := by
    unfold hwFit at hfit
    rwa [ExtReal.map_coe, ← hx] at hfit
  rcases fit_eq_coe_cases t m hfit' with ⟨hr0, hsmall | ⟨hf, hxs⟩⟩ | hrx | hclamp
  · -- flushed: the rounded value was 0
    rw [← hF, hsub] at hsmall
    rw [hr0, ← hzero hsmall]
    exact hB
  · -- flushed by `.ftz` below the smallest normal
    have heta : fitEta F m = roundEta F m.rnd + (2 : 𝕜) ^ F.emin := by unfold fitEta; simp [hf]
    have hy : |y| ≤ |x| + |x - y| := by
      have := abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm y x] at this
      linarith
    rw [← hF] at hxs
    rw [hr0, zero_sub, abs_neg, heta]
    linarith
  · rw [hrx]
    exact hB
  · rw [hclamp, ← hF]
    exact (abs_clamp_sub_le hmargin).trans hB

/-! ## The hardware's value of a term

`code_FP`, a term valued as `SymTerm.evalVal` values it (`PtxSem/Symbolic/ValueEval.lean`), each
float node by the hardware: where the semantics fits an exact result to its format (`FP.lanes`,
`FP.satFinite`), the hardware rounds it to the format's grid by the instruction's mode first
(`hwLanes`, `hwFit`). Where the PTX ISA leaves the result open (an approximate function or division,
a tensor core's accumulation), the hardware's value is a function of the operands, given
(`Unspecified`) and bounded by what the ISA states. Every other node is the semantics' own; the
leaves, the launch's values and initial memory, are the same in both. -/

/-- What the hardware gives where the PTX ISA leaves the result open, as functions of the operands
(flushed under `.ftz`): a lane of an approximate unary function (`approx1`), of an approximate
division (`.approx`, `.full`: `approxDiv`), of one of a finite value by `+inf` (`approxDivInf`); a
tensor core's accumulation of `c` and the products of its pairs of type `ty` elements, in order
(`mma ty c products`). -/
structure Unspecified (𝕜 : Type) where
  approx1 : FUn → FMods → FTy → 𝕜 → 𝕜
  approxDiv : FMods → FTy → 𝕜 → 𝕜 → 𝕜
  approxDivInf : FMods → FTy → 𝕜 → 𝕜
  mma : FTy → 𝕜 → List (𝕜 × 𝕜) → 𝕜
  mmaFp8 : FloatFormat → 𝕜 → List (𝕜 × 𝕜) → 𝕜 := fun _ c _ => c

/-- Whether the PTX ISA fixes the result of `op` under `m`: `neg` and `abs` exactly; `rcp` and `sqrt`
rounded by a mode (IEEE), without `.approx`. The others are approximations. -/
def _root_.PtxSem.Semantics.FUn.fixed : FUn → FMods → Bool
  | .neg, _ | .abs, _ => true
  | .rcp, m | .sqrt, m => !m.approx
  | _, _ => false

/-- Whether the PTX ISA fixes the result of `op` under `m`: a division only rounded by a mode, without
`.approx` or `.full`. -/
def _root_.PtxSem.Semantics.FBin.fixed : FBin → FMods → Bool
  | .div, m => !(m.approx || m.full)
  | _, _ => true

/-- `FP.lanes`, each lane's exact result first rounded to the grid by `m`'s mode: the hardware's
lanes, each `hwFit` of the exact one. -/
def hwLanes (t : FTy) (m : FMods) (lane : Bool → Option (ExtReal 𝕜)) : Option (Val 𝕜) :=
  FP.lanes t m fun i => (lane i).map (ExtReal.map (roundBy t.fmt m.rnd))

omit [IsStrictOrderedRing 𝕜] in
/-- A lane of a scalar type is `hwFit` of the exact result. -/
theorem hwLanes_scalar (t : FTy) (m : FMods) (lane : Bool → Option (ExtReal 𝕜))
    (hscalar : t.packed = false) :
    hwLanes t m lane = ((lane false).bind (hwFit t m)).map (.num t.fmt) := by
  unfold hwLanes FP.lanes hwFit
  rw [hscalar]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases lane false <;> rfl

/-- A lane of an approximate instruction: the hardware's `value` of the operand `x` where `x` and the
exact result `y` are finite; else `y` (`2^-inf = 0`, `lg2 0 = -inf`). -/
def approxLane (x y : ExtReal 𝕜) (value : 𝕜 → 𝕜) : ExtReal 𝕜 :=
  match x.toReal?, y.toReal? with
  | some x, some _ => ((value x : 𝕜) : ExtReal 𝕜)
  | _, _ => y

/-- A lane of an approximate division `a / b`, as `approxLane`. -/
def approxLane2 (a b y : ExtReal 𝕜) (value : 𝕜 → 𝕜 → 𝕜) : ExtReal 𝕜 :=
  match a.toReal?, b.toReal?, y.toReal? with
  | some a, some b, some _ => ((value a b : 𝕜) : ExtReal 𝕜)
  | _, _, _ => y

/-- The hardware's `cvt` to float type `t`, from a value of type `st` in a `sw`-bit register into a
`dw`-bit one: the semantics' (`exec`), the value rounded to `t`'s grid by `m`'s mode before it is
fit. -/
def hwCvtToFloat (irnd : Option IRnd) (m : FMods) (t : FTy) (st : CTy) (dw sw : Width) (v : Val 𝕜) :
    Option (Val 𝕜) := do
  let fl (x : ExtReal 𝕜) : Option (Val 𝕜) := do
    (CTy.flt t).ity.widen dw (.num t.fmt (← hwFit t m (if m.sat then FP.sat x else x)))
  if t.packed then none
  let v ← Val.chop sw st.width v
  match st with
  | .int s w =>
    let z ← v.bits? st.width
    fl (((if s then toSigned w z else z : ℤ) : 𝕜) : ExtReal 𝕜)
  | .flt u =>
    let x := FP.flushIn u m (← FP.scalar u v)
    fl (match irnd with | some r => FP.roundF r x | none => x)

/-! ## `+inf` on the hardware

The semantics' results are exact, never `+inf`. The hardware's result is `+inf` where it rounds past
its format's largest finite value (`FP.fit`'s `none`), and a later instruction may read it: a register
holds its code (`posInfCode`), which the semantics reads as no value (`FP.ofBits`), and on it the
hardware computes as IEEE 754 does (`HwFloat.bin`, `HwFloat.un`, with the PTX ISA's tables of `ex2`,
`rcp`, `rsqrt`, `sqrt`, `lg2`, `tanh` at `+Inf`; an approximate division of a finite value by `+inf`
is `unspecified`'s, `approxDivInfStated`). Scalar types only: a packed lane past its range has no
value. -/

/-- The code of format `F`'s `+inf`: sign 0, the exponent all ones, the mantissa 0; none for a format
without infinities. -/
def posInfCode (F : FloatFormat) : Option ℤ :=
  if F.nonFinite = .ieee then some ((2 ^ F.ebits - 1) * 2 ^ F.mbits) else none

/-- Whether `v` holds format `F`'s `+inf` code. -/
def isPosInf (F : FloatFormat) : Val 𝕜 → Bool
  | .int z => posInfCode F == some (z % 2 ^ FloatBits.width F)
  | _ => false

/-- A scalar float on the hardware: a value the semantics has (finite, or `-inf` as `⊥`), or `+inf`. -/
inductive HwFloat (𝕜 : Type) where
  | val (x : ExtReal 𝕜)
  | posInf

/-- Scalar `v` of float type `t` on the hardware, flushed under `.ftz`: `+inf` where it holds the
format's code, else as the semantics reads it (`FP.scalar`). -/
def hwScalar (t : FTy) (m : FMods) (v : Val 𝕜) : Option (HwFloat 𝕜) :=
  if t.packed = false ∧ isPosInf t.fmt v then some .posInf
  else (FP.scalar t v).map fun x => .val (FP.flushIn t m x)

/-- A scalar result of type `t` on the hardware, rounded: `+inf`'s code, or the value fit to the
format's range under `m` (`FP.fit`), past it `+inf`'s code. -/
def hwResult (t : FTy) (m : FMods) : HwFloat 𝕜 → Option (Val 𝕜)
  | .posInf => (posInfCode t.fmt).map .int
  | .val z =>
    match FP.fit t m z with
    | some r => some (.num t.fmt r)
    | none => (posInfCode t.fmt).map .int

/-- `op` on hardware floats: on two values the semantics has, its operation (`FP.bin`); with `+inf`,
IEEE 754's: an infinity, or `x / ∞ = 0`; `none` for NaN (`∞ - ∞`, `∞ + -∞`, `∞ · 0`, `∞ / ∞`), where a
zero's sign decides (`∞ / 0`), and for `min.xorsign.abs`. -/
def HwFloat.bin : FBin → HwFloat 𝕜 → HwFloat 𝕜 → Option (HwFloat 𝕜)
  | op, .val x, .val y => (FP.bin op x y).map .val
  | .add, .posInf, .posInf => some .posInf
  | .add, .posInf, .val y | .add, .val y, .posInf => if y = ⊥ then none else some .posInf
  | .sub, .posInf, .val y => if y = ⊤ then none else some .posInf
  | .sub, .val y, .posInf => if y = ⊤ then none else some (.val ⊥)
  | .mul, .posInf, .posInf => some .posInf
  | .mul, .posInf, .val y | .mul, .val y, .posInf =>
    match (y : Option (Option 𝕜)) with
    | some (some c) => if 0 < c then some .posInf else if c < 0 then some (.val ⊥) else none
    | some none => some .posInf
    | none => some (.val ⊥)
  | .div, .val y, .posInf =>
    match y.toReal? with
    | some _ => some (.val ((0 : 𝕜) : ExtReal 𝕜))
    | none => none
  | .div, .posInf, .val y =>
    match y.toReal? with
    | some c => if 0 < c then some .posInf else if c < 0 then some (.val ⊥) else none
    | none => none
  | .max, .posInf, _ | .max, _, .posInf => some .posInf
  | .min, .posInf, b | .min, b, .posInf => some b
  | _, _, _ => none

variable [Spec.Transcendental 𝕜]

/-- A unary operation on a hardware float: on a value the semantics has, its operation (`FP.un`); on
`+inf`, IEEE 754's (`neg`, `abs`) and the PTX ISA's tables at `+Inf` (`ex2`, `sqrt`, `lg2`: `+Inf`;
`rcp`, `rsqrt`: `+0.0`; `tanh`: `1.0`); `none` for `exp` and `log`, which are no PTX instructions. -/
def HwFloat.un (op : FUn) : HwFloat 𝕜 → Option (HwFloat 𝕜)
  | .val x => (FP.un op x).map .val
  | .posInf =>
    match op with
    | .neg => some (.val ⊥)
    | .abs | .ex2 | .sqrt | .lg2 => some .posInf
    | .rcp | .rsqrt => some (.val ↑(0 : 𝕜))
    | .tanh => some (.val ↑(1 : 𝕜))
    | .exp | .log => none

/-- The hardware's result of a unary symbol where `Fn1.hwEval` has none: a scalar float function's
past its format's range, `+inf` (`hwResult`), or on `+inf` (`HwFloat.un`). -/
def _root_.PtxSem.Symbolic.Fn1.hwBeyond (unspecified : Unspecified 𝕜) : Fn1 → Val 𝕜 → Option (Val 𝕜)
  | .fun1 op m t, v => do
    if t.packed || m.sat then none
    match ← hwScalar t m v with
    | .posInf => hwResult t m (← HwFloat.un op .posInf)
    | .val x =>
      let y ← FP.un op x
      hwResult t m (.val (if op.fixed m then y.map (roundBy t.fmt m.rnd)
        else approxLane x y (unspecified.approx1 op m t)))
  | _, _ => none

/-- The hardware's result of a binary symbol where `Fn2.hwEval` has none: a scalar float operation's
past its format's range, `+inf`, or with a `+inf` operand (`HwFloat.bin`; an approximate division of
a finite value by `+inf`, `unspecified`'s). -/
def _root_.PtxSem.Symbolic.Fn2.hwBeyond (unspecified : Unspecified 𝕜) : Fn2 → Val 𝕜 → Val 𝕜 → Option (Val 𝕜)
  | .fbin op m t, u, v => do
    if t.packed || m.sat then none
    let a ← hwScalar t m u
    let b ← hwScalar t m v
    match a, b with
    | .val x, .val y =>
      let z ← FP.bin op x y
      hwResult t m (.val (if op.fixed m then z.map (roundBy t.fmt m.rnd)
        else approxLane2 x y z (unspecified.approxDiv m t)))
    | _, _ =>
      if op.fixed m then hwResult t m (← HwFloat.bin op a b)
      else
        match op, a, b with
        | .div, .val x, .posInf =>
          match x.toReal? with
          | some x => hwResult t m (.val ((unspecified.approxDivInf m t x : 𝕜) : ExtReal 𝕜))
          | none => none
        | _, _, _ => none
  | _, _, _ => none

/-- The hardware's result of a ternary symbol where `Fn3.hwEval` has none: a scalar `fma`'s past its
format's range, `+inf`, or with a `+inf` operand (`a · b` then `+ c`, exact, by `HwFloat.bin`). -/
def _root_.PtxSem.Symbolic.Fn3.hwBeyond : Fn3 → Val 𝕜 → Val 𝕜 → Val 𝕜 → Option (Val 𝕜)
  | .ffma m t, u, v, w => do
    if t.packed || m.sat then none
    let a ← hwScalar t m u
    let b ← hwScalar t m v
    let c ← hwScalar t m w
    match a, b, c with
    | .val x, .val y, .val z => hwResult t m (.val ((← FP.fma x y z).map (roundBy t.fmt m.rnd)))
    | _, _, _ => hwResult t m (← (HwFloat.bin .mul a b).bind (HwFloat.bin .add · c))
  | _, _, _, _ => none

/-- The hardware's result of a unary symbol: a float instruction's, rounded, or `unspecified`'s where
it is approximate; any other symbol's as the semantics has it. -/
def _root_.PtxSem.Symbolic.Fn1.hwEval (unspecified : Unspecified 𝕜) (M0 : Mem 𝕜) :
    Fn1 → Val 𝕜 → Option (Val 𝕜)
  | .fun1 op m t, v =>
    if op.fixed m then hwLanes t m fun i => do FP.un op (FP.flushIn t m (← FP.elem t i v))
    else FP.lanes t m fun i => do
      let x := FP.flushIn t m (← FP.elem t i v)
      pure (approxLane x (← FP.un op x) (unspecified.approx1 op m t))
  | .cvtData irnd m (.flt t) st dw sw, v => hwCvtToFloat irnd m t st dw sw v
  | .cvtFromF8x2 f, v => hwLanes .f16x2 {} fun hi => (v.half .w8 hi).bind (FP.ofVal f.fmt)
  | f, v => f.evalVal M0 v

/-- The hardware's result of a binary symbol, as `Fn1.hwEval`: `cvt.rn.satfinite` to fp8 rounds to
nearest before it saturates; an approximate division of a finite value by `+inf`, `unspecified`'s. An `mma`'s accumulation is its term's (`SymTerm.hwVal`). -/
def _root_.PtxSem.Symbolic.Fn2.hwEval (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) : Fn2 → Val 𝕜 → Val 𝕜 → Option (Val 𝕜)
  | .fbin op m t, u, v =>
    let opnd (i : Bool) (x : Val 𝕜) := (FP.elem t i x).map (FP.flushIn t m)
    let sat (r : ExtReal 𝕜) := if m.sat then FP.sat r else r
    if op.fixed m then hwLanes t m fun i => do pure (sat (← FP.bin op (← opnd i u) (← opnd i v)))
    else FP.lanes t m fun i => do
      let a ← opnd i u
      let b ← opnd i v
      -- (a finite value divided approximately by `+inf`: the ISA leaves it open, `unspecified`'s)
      match op, (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
      | .div, some (some x), some none => pure (sat ((unspecified.approxDivInf m t x : 𝕜) : ExtReal 𝕜))
      | _, _, _ => pure (sat (approxLane2 a b (← FP.bin op a b) (unspecified.approxDiv m t)))
  | .cvtPack t, u, v => do
    if !t.packed then none
    let x ← FP.ofVal .fp32 u
    let y ← FP.ofVal .fp32 v
    hwLanes t {} fun hi => some (if hi then x else y)
  | .cvtToF8x2 f, u, v => do
    let toF8 (x : ExtReal 𝕜) : ExtReal 𝕜 := FP.satFinite f.fmt (x.map (roundBy f.fmt (some .rn)))
    let x ← FP.ofVal .fp32 u
    let y ← FP.ofVal .fp32 v
    pure (.pair (.num f.fmt (toF8 y)) (.num f.fmt (toF8 x)))
  | .mmaAcc, _, _ | .mmaSum, _, _ => none
  -- (a fold's call: the value the hardware's run of it gives, the launch's valuation's)
  | .carried s c i, .int t, .int k => env (.carriedHwAt s c i t k)
  | .carried .., _, _ => none
  -- (a read kept as a call: the value the hardware's run of its definition gives, the launch's valuation's)
  | .readOf g s j, .int t, .int k => env (.readHwAt g s j t k)
  | .readOf .., _, _ => none
  | f, u, v => f.evalVal env M0 u v

/-- The hardware's result of a ternary symbol, as `Fn1.hwEval`. -/
def _root_.PtxSem.Symbolic.Fn3.hwEval : Fn3 → Val 𝕜 → Val 𝕜 → Val 𝕜 → Option (Val 𝕜)
  | .ffma m t, u, v, w =>
    let opnd (i : Bool) (x : Val 𝕜) := (FP.elem t i x).map (FP.flushIn t m)
    hwLanes t m fun i => do
      let r ← FP.fma (← opnd i u) (← opnd i v) (← opnd i w)
      pure (if m.sat then FP.sat r else r)
  -- (a mixed-precision `fma`, `fma.rn{.ftz}{.sat}.f32.{f16,bf16}` (PTX ISA, `fma`, sm_100): the multiplicands of
  -- format `s`, the addend and the result of `t`, the exact `a · b + c` rounded once to `t`, as the exact semantics'
  -- (`ThreadStep`, `ffmaMix`) value rounded)
  | .ffmaMix m t s, u, v, w =>
    hwLanes t m fun _ => do
      let r ← FP.fma (FP.flushIn s m (← FP.elem s false u)) (FP.flushIn s m (← FP.elem s false v))
        (FP.flushIn t m (← FP.elem t false w))
      pure (if m.sat then FP.sat r else r)
  | f, u, v, w => f.evalVal u v w

/-- The hardware's result of a unary symbol, `+inf` included: `Fn1.hwEval`'s, else `Fn1.hwBeyond`'s. -/
def _root_.PtxSem.Symbolic.Fn1.hwEvalWithInf (unspecified : Unspecified 𝕜) (M0 : Mem 𝕜) (f : Fn1) (v : Val 𝕜) :
    Option (Val 𝕜) :=
  match f.hwEval unspecified M0 v with
  | some r => some r
  | none => f.hwBeyond unspecified v

/-- The hardware's result of a binary symbol, `+inf` included: `Fn2.hwEval`'s, else `Fn2.hwBeyond`'s. -/
def _root_.PtxSem.Symbolic.Fn2.hwEvalWithInf (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (f : Fn2) (u v : Val 𝕜) : Option (Val 𝕜) :=
  match f.hwEval unspecified env M0 u v with
  | some r => some r
  | none => f.hwBeyond unspecified u v

/-- The hardware's result of a ternary symbol, `+inf` included: `Fn3.hwEval`'s, else `Fn3.hwBeyond`'s. -/
def _root_.PtxSem.Symbolic.Fn3.hwEvalWithInf (f : Fn3) (u v w : Val 𝕜) : Option (Val 𝕜) :=
  match f.hwEval u v w with
  | some r => some r
  | none => f.hwBeyond u v w

mutual
/-- `code_FP`: the hardware's value of a term under `env` and initial global memory `M0` (`evalVal`'s),
the results the PTX ISA leaves open `unspecified`'s, `+inf` as its code; `none` where it reaches
`unknown` or an unvalued variable, or an instruction goes wrong or gives NaN. -/
def _root_.PtxSem.Symbolic.SymTerm.hwVal (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) : SymTerm → Option (Val 𝕜)
  | .const z => some (.int z)
  | .var v => env v
  | .app1 f a => do f.hwEvalWithInf unspecified M0 (← a.hwVal unspecified env M0)
  -- `mma.sync`/`wgmma`'s result: the tensor core's accumulation of `c` and the products, fit to f32
  | .app2 .mmaAcc c dot => do
    let some c := (← FP.ofVal .fp32 (← c.hwVal unspecified env M0)).toReal? | none
    match dot.hwProducts unspecified env M0 with
    | some (ty, products) =>
      (FP.fit .f32 {} ((unspecified.mma ty c products : 𝕜) : ExtReal 𝕜)).map (.num .fp32)
    | none =>
      let (fmt, products) ← dot.hwProductsFp8 unspecified env M0
      (FP.fit .f32 {} ((unspecified.mmaFp8 fmt c products : 𝕜) : ExtReal 𝕜)).map (.num .fp32)
  | .app2 f a b => do
    f.hwEvalWithInf unspecified env M0 (← a.hwVal unspecified env M0) (← b.hwVal unspecified env M0)
  | .app3 .selp c a b => do
    if (← c.hwVal unspecified env M0) = .int 1 then a.hwVal unspecified env M0 else b.hwVal unspecified env M0
  -- (a wgmma multiplicand's element kept as a call: the value the hardware's run of its definition gives, the
  -- launch's valuation's)
  | .app3 (.wgElemOf g s w) a b c => do
    match ← a.hwVal unspecified env M0, ← b.hwVal unspecified env M0, ← c.hwVal unspecified env M0 with
    | .int t, .int k, .int n => env (.wgElemHwAt g s w t k n)
    | _, _, _ => none
  -- (a read family's call: the value the hardware's run of its definition gives at its indices (`indexInts`), the
  -- launch's valuation's, as a read kept as a call)
  | .app3 (.familyReadOf g s f) a b c => do
    match ← a.hwVal unspecified env M0, ← b.hwVal unspecified env M0, c.indexInts env with
    | .int t, .int k, some is => env (.familyHwAt g s f t k is)
    | _, _, _ => none
  -- Blackwell `tcgen05.mma` TMEM loop accumulation (`RedOp.radd`): sequential `unspecified.mma` over `i ∈ [lo, hi)`
  | .app3 (.reduce .radd k) lo hi body => do
    let .int l ← lo.hwVal unspecified env M0 | none
    let .int h ← hi.hwVal unspecified env M0 | none
    if h ≤ l then none
    else
      let acc ← (List.range (h - l).toNat).foldlM (init := (0 : 𝕜)) fun acc i =>
        body.hwTmemStep unspecified (fun v => if v == .bound k then some (.int (l + i)) else env v) M0 acc
      (FP.fit .f32 {} (acc : ExtReal 𝕜)).map (.num .fp32)
  -- standalone single-dot `tcgen05.mma` (`RedOp.msum`): one `unspecified.mma` from 0, fit to f32
  | .app3 (.reduce .msum k) (.const lo) (.const hi) body => do
    let parts ← (List.range (hi - lo).toNat).mapM fun i =>
      body.hwProducts unspecified (fun v => if v == .bound k then some (.int (lo + i)) else env v) M0
    let (ty, _) ← parts.head?
    if parts.any (·.1 ≠ ty) then none
    (FP.fit .f32 {} ((unspecified.mma ty 0 (parts.flatMap (·.2)) : 𝕜) : ExtReal 𝕜)).map (.num .fp32)
  | .app3 f a b c => do
    f.hwEvalWithInf (← a.hwVal unspecified env M0) (← b.hwVal unspecified env M0) (← c.hwVal unspecified env M0)
  | .unknown => none

/-- One iteration of a Blackwell `tcgen05.mma` TMEM dot-product chain (`mmaSum` of `reduce .msum`),
accumulating sequentially into `acc` via `unspecified.mma`. -/
def _root_.PtxSem.Symbolic.SymTerm.hwTmemStep (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (acc : 𝕜) : SymTerm → Option 𝕜
  | .app2 .mmaSum a b => do
    let acc' ← a.hwTmemStep unspecified env M0 acc
    b.hwTmemStep unspecified env M0 acc'
  | .app3 (.reduce .msum k) (.const lo) (.const hi) body => do
    let parts ← (List.range (hi - lo).toNat).mapM fun i =>
      body.hwProducts unspecified (fun v => if v == .bound k then some (.int (lo + i)) else env v) M0
    let (ty, _) ← parts.head?
    if parts.any (·.1 ≠ ty) then none
    pure (unspecified.mma ty acc (parts.flatMap (·.2)))
  | _ => none

/-- The products of an `mma`'s dot product (f32 products of elements of type `ty` widened, under
`mmaSum`s: `resolveMma` in `Check/Resolve/Resolve.lean`), each the hardware's values of its factors,
in order, with `ty`; of a dot product kept as a call (the read of its site, or a read family's call at its indices),
the valuation's; `none` for any other term. -/
def _root_.PtxSem.Symbolic.SymTerm.hwProducts (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) : SymTerm → Option (FTy × List (𝕜 × 𝕜))
  | .app2 .mmaSum s p => do
    let (ty, left) ← s.hwProducts unspecified env M0
    let (ty', right) ← p.hwProducts unspecified env M0
    if ty ≠ ty' then none
    pure (ty, left ++ right)
  -- (a dot product over its `k` (`RedOp.msum`): its body's products at each index of its range, in order)
  | .app3 (.reduce .msum k) (.const lo) (.const hi) body => do
    let parts ← (List.range (hi - lo).toNat).mapM fun i =>
      body.hwProducts unspecified (fun v => if v == .bound k then some (.int (lo + i)) else env v) M0
    let (ty, _) ← parts.head?
    if parts.any (·.1 ≠ ty) then none
    pure (ty, parts.flatMap (·.2))
  | .app2 (.fbin .mul m .f32) x y => do
    if m ≠ {} then none
    let ty ← widened x
    if widened y ≠ some ty then none
    let some x := (← FP.ofVal .fp32 (← x.hwVal unspecified env M0)).toReal? | none
    let some y := (← FP.ofVal .fp32 (← y.hwVal unspecified env M0)).toReal? | none
    pure (ty, [(x, y)])
  -- (a dot product kept as a call, the read of an `mma`'s site: its products the valuation's, its definition's at the
  -- call's thread and iteration (`DotRuns`): the elements' type (`dotTyAt`, `0` f16, `1` bf16, `2` f32/tf32), their
  -- number (`dotLenAt`), each factor's hardware value (`dotFactorHwAt`))
  | .app2 (.readOf g s j) t k => do
    let .int tv ← t.hwVal unspecified env M0 | none
    let .int kv ← k.hwVal unspecified env M0 | none
    let .int code ← env (.dotTyAt g s j) | none
    let ty ← if code = 0 then some FTy.f16 else if code = 1 then some FTy.bf16 else if code = 2 then some FTy.f32 else none
    let .int n ← env (.dotLenAt g s j) | none
    let ps ← (List.range n.toNat).mapM fun i => do
      let some x := (← FP.ofVal .fp32 (← env (.dotFactorHwAt g s j tv kv i false))).toReal? | none
      let some y := (← FP.ofVal .fp32 (← env (.dotFactorHwAt g s j tv kv i true))).toReal? | none
      pure (x, y)
    pure (ty, ps)
  -- (a dot product kept as a read family's call (an `mma.sync`'s pair of accumulators, `Check.Ctx.mmaAccumulator`): its
  -- products the valuation's, its definition's at the call's thread, iteration and indices (`indexInts`,
  -- `FamilyDotRuns`), as a read's call's)
  | .app3 (.familyReadOf g s f) t k i => do
    let .int tv ← t.hwVal unspecified env M0 | none
    let .int kv ← k.hwVal unspecified env M0 | none
    let is ← i.indexInts env
    let .int code ← env (.familyDotTyAt g s f) | none
    let ty ← if code = 0 then some FTy.f16 else if code = 1 then some FTy.bf16 else if code = 2 then some FTy.f32 else none
    let .int n ← env (.familyDotLenAt g s f) | none
    let ps ← (List.range n.toNat).mapM fun j => do
      let some x := (← FP.ofVal .fp32 (← env (.familyDotFactorHwAt g s f tv kv is j false))).toReal? | none
      let some y := (← FP.ofVal .fp32 (← env (.familyDotFactorHwAt g s f tv kv is j true))).toReal? | none
      pure (x, y)
    pure (ty, ps)
  | _ => none
where
  /-- the type of an element widened to f32 (`cvt.f32.f16`, `cvt.f32.bf16`), a raw f32 TF32 `wgElemOf`,
  or a Blackwell `tcgen05.mma.kind::mxf8f6f4` block-scaled FP8 element (`decode.{e4m3,e5m2} * ex2.f32`) -/
  widened : SymTerm → Option FTy
    | .app1 (.cvtData none m (.flt .f32) (.flt ty) _ _) _ => if m = {} then some ty else none
    | .app3 (.wgElemOf ..) _ _ _ => some .f32
    | .app2 (.fbin .mul m .f32) (.app1 (.decodeFloat fmt) _) (.app1 (.fun1 .ex2 m' .f32) _) =>
      if m = {} ∧ m' = {} ∧ (fmt = .e4m3fn ∨ fmt = .e5m2) then some .bf16 else none
    | _ => none

/-- The products of an FP8 `wgmma`/`QGMMA` dot product (`decode.e4m3`/`decode.e5m2` widened to f32,
under `mmaSum` / `reduce .msum`, or kept as a read/family call with `dotTyAt`/`familyDotTyAt` code
`3` = `e4m3fn`, `4` = `e5m2`). Strictly disjoint from `hwProducts`. -/
def _root_.PtxSem.Symbolic.SymTerm.hwProductsFp8 (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) : SymTerm → Option (FloatFormat × List (𝕜 × 𝕜))
  | .app2 .mmaSum s p => do
    let (fmt, left) ← s.hwProductsFp8 unspecified env M0
    let (fmt', right) ← p.hwProductsFp8 unspecified env M0
    if fmt ≠ fmt' then none
    pure (fmt, left ++ right)
  | .app3 (.reduce .msum k) (.const lo) (.const hi) body => do
    let parts ← (List.range (hi - lo).toNat).mapM fun i =>
      body.hwProductsFp8 unspecified (fun v => if v == .bound k then some (.int (lo + i)) else env v) M0
    let (fmt, _) ← parts.head?
    if parts.any (·.1 ≠ fmt) then none
    pure (fmt, parts.flatMap (·.2))
  | .app2 (.fbin .mul m .f32) x y => do
    if m ≠ {} then none
    let fmt ← widenedFp8 x
    if widenedFp8 y ≠ some fmt then none
    let some x := (← FP.ofVal .fp32 (← x.hwVal unspecified env M0)).toReal? | none
    let some y := (← FP.ofVal .fp32 (← y.hwVal unspecified env M0)).toReal? | none
    pure (fmt, [(x, y)])
  | .app2 (.readOf g s j) t k => do
    let .int tv ← t.hwVal unspecified env M0 | none
    let .int kv ← k.hwVal unspecified env M0 | none
    let .int code ← env (.dotTyAt g s j) | none
    let fmt ← if code = 3 then some FloatFormat.e4m3fn else if code = 4 then some FloatFormat.e5m2 else none
    let .int n ← env (.dotLenAt g s j) | none
    let ps ← (List.range n.toNat).mapM fun i => do
      let some x := (← FP.ofVal .fp32 (← env (.dotFactorHwAt g s j tv kv i false))).toReal? | none
      let some y := (← FP.ofVal .fp32 (← env (.dotFactorHwAt g s j tv kv i true))).toReal? | none
      pure (x, y)
    pure (fmt, ps)
  | .app3 (.familyReadOf g s f) t k i => do
    let .int tv ← t.hwVal unspecified env M0 | none
    let .int kv ← k.hwVal unspecified env M0 | none
    let is ← i.indexInts env
    let .int code ← env (.familyDotTyAt g s f) | none
    let fmt ← if code = 3 then some FloatFormat.e4m3fn else if code = 4 then some FloatFormat.e5m2 else none
    let .int n ← env (.familyDotLenAt g s f) | none
    let ps ← (List.range n.toNat).mapM fun j => do
      let some x := (← FP.ofVal .fp32 (← env (.familyDotFactorHwAt g s f tv kv is j false))).toReal? | none
      let some y := (← FP.ofVal .fp32 (← env (.familyDotFactorHwAt g s f tv kv is j true))).toReal? | none
      pure (x, y)
    pure (fmt, ps)
  | _ => none
where
  widenedFp8 : SymTerm → Option FloatFormat
    | .app1 (.decodeFloat F) _ => if F = .e4m3fn ∨ F = .e5m2 then some F else none
    | _ => none
end

end ErrorBound
