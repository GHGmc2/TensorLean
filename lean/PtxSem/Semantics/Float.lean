module

public import Spec.TensorOps.Pointwise
public import PtxSem.Semantics.FloatBits
public import PtxSem.Semantics.Syntax
public import PtxSem.Semantics.Memory

@[expose] public section

/-! Float arithmetic on `ExtReal 𝕜` (`⊥` = `-inf`, `⊤` = `+inf`), exact in every format: a value is
the real it has, tagged with its format, and is not rounded, flushed or fit to the format's range
(`exactLanes`); an explicit conversion changes the format it is tagged with, not the value. Rounding,
`.ftz` and the format's range are the error analysis's (`ErrorBound`, whose hardware model is `fit`,
`lanes`, `flushIn` and `satFinite`). An infinity in or out is IEEE 754's, as the instructions' tables
give it (PTX ISA 9.7.3: `rcp`, `sqrt`, `rsqrt`, `lg2`, `ex2`, `tanh`); an operation whose IEEE result
is NaN returns `none` (UB), and so does one whose infinity takes its sign from a zero (`1/0`,
`rsqrt 0`), the semantics' 0 having none. `.sat` clamps to [0, 1] and `.satfinite` to the largest
finite values (`clampFinite`), as the instructions say. -/

namespace PtxSem.Semantics

/-- The format of a float type's elements. -/
def FTy.fmt : FTy → Spec.Numerics.FloatFormat
  | .f32 | .f32x2 => .fp32
  | .f16 | .f16x2 => .fp16
  | .bf16 | .bf16x2 => .bf16
  | .f64 => .fp64

/-- The format of an fp8 type. -/
def F8.fmt : F8 → Spec.Numerics.FloatFormat
  | .e4m3 => .e4m3fn
  | .e5m2 => .e5m2


/-- `y` is within format `F`'s range: a value `FP.fit` keeps as it is, to nearest, zero or above half
the smallest subnormal and below where it overflows (`maxFinite` plus half an ulp there). The bounds
are `F`'s numbers in `ℚ`, so that a field without a floor states it (`MemSpec`'s). -/
def _root_.Spec.Numerics.FloatFormat.InRange {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    (F : Spec.Numerics.FloatFormat) (y : 𝕜) : Prop :=
  y = 0 ∨ (((2 : ℚ) ^ (F.emin - F.p) : ℚ) : 𝕜) < |y| ∧
    |y| < (((F.maxFinite : ℚ) + (2 : ℚ) ^ (F.emax - F.p) : ℚ) : 𝕜)

namespace FP

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The `-inf` code of an IEEE format: the sign bit and an all-ones exponent. -/
def negInf (F : Spec.Numerics.FloatFormat) : ℕ :=
  2 ^ (F.ebits + F.mbits) + (2 ^ F.ebits - 1) * 2 ^ F.mbits

/-- The `+inf` code of an IEEE format: an all-ones exponent. -/
def posInf (F : Spec.Numerics.FloatFormat) : ℕ :=
  (2 ^ F.ebits - 1) * 2 ^ F.mbits

/-- The exact value of bits `z` in format `F`: finite values via `FloatBits.decode`, `-inf` as `⊥`,
`+inf` as `⊤`; `none` for NaN. -/
def ofBits (F : Spec.Numerics.FloatFormat) (z : ℤ) : Option (ExtReal 𝕜) :=
  if F.nonFinite = .ieee ∧ z % 2 ^ FloatBits.width F = negInf F then some ⊥
  else if F.nonFinite = .ieee ∧ z % 2 ^ FloatBits.width F = posInf F then some ⊤
  else (FloatBits.decode F (BitVec.ofInt _ z) : Option 𝕜).map (fun x => ((x : 𝕜) : ExtReal 𝕜))

/-- The code of `x` in format `F`, if `x` is exactly representable there (`±inf` included). -/
def toBits (F : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜) : Option ℤ :=
  match (x : Option (Option 𝕜)) with
  | some (some y) =>
    let c := FloatBits.encode F y
    if FloatBits.decode F c = some y then some c.toNat else none
  | some none => if F.nonFinite = .ieee then some (posInf F) else none
  | none => if F.nonFinite = .ieee then some (negInf F) else none

end FP

section
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The `w` bits of a value: an integer's; a float's code, when it is `w` wide and exactly
representable in its format (always so for fp16/bf16); a pair's halves side by side. -/
def Val.bits? : Width → Val 𝕜 → Option ℤ
  | _, .int z => some z
  | w, .num f x => if f.regWidth? = some w then FP.toBits f x else none
  | w, .pair lo hi => do
    let h ← w.half?
    pure ((← lo.bits? h) % 2 ^ h.bits + (← hi.bits? h) % 2 ^ h.bits * 2 ^ h.bits)

end

namespace FP

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- Whether `G`'s codes are the high halves of `F`'s: half as wide, the same exponent field and bias,
both IEEE (bf16 of fp32, e5m2 of fp16). A code of `F` whose low half is zero has the value its high
half has in `G`. -/
abbrev _root_.Spec.Numerics.FloatFormat.truncates (G F : Spec.Numerics.FloatFormat) : Prop :=
  2 * FloatBits.width G = FloatBits.width F ∧ G.ebits = F.ebits ∧ G.bias = F.bias ∧
    G.nonFinite = .ieee ∧ F.nonFinite = .ieee

/-- A pair `lo hi`, a register whose halves were written apart, read as format `F`: its halves' bits
side by side, as the hardware reads the register (`and.b32 x, 0xFFFF0000` of a `bf16x2` word, its
high element as an f32); zero low bits under a float of a format whose codes are the high halves of
`F`'s (`truncates`), that float's number, which is the code's value where it has one. -/
def pairVal (F : Spec.Numerics.FloatFormat) (lo hi : Val 𝕜) : Option (ExtReal 𝕜) :=
  match lo, hi with
  | .int z, .num G x =>
    if G.truncates F ∧ z % 2 ^ FloatBits.width G = 0 then some x
    else F.regWidth?.bind fun w => ((Val.pair lo hi).bits? w).bind (ofBits F)
  | _, _ => F.regWidth?.bind fun w => ((Val.pair lo hi).bits? w).bind (ofBits F)

/-- `v` as an exact float of format `F`: a `num` of `F`, or bits decoded (an other format's `num`
by its code; a pair, `pairVal`). -/
def ofVal (F : Spec.Numerics.FloatFormat) : Val 𝕜 → Option (ExtReal 𝕜)
  | .num f x => if f = F then some x else (toBits f x).bind (ofBits F)
  | .int z => ofBits F z
  | .pair lo hi => pairVal F lo hi

/-- `v` as a scalar of float type `t`; `none` for a packed type. -/
def scalar (t : FTy) (v : Val 𝕜) : Option (ExtReal 𝕜) := if t.packed then none else ofVal t.fmt v

/-- Element `hi` of a value of float type `t`: the value itself, or one of its packed halves. -/
def elem (t : FTy) (hi : Bool) (v : Val 𝕜) : Option (ExtReal 𝕜) :=
  if t.packed then (v.half t.part hi).bind (ofVal t.fmt) else ofVal t.fmt v

/-- Element `hi` of a value of float type `t` is a NaN: its bits known and a code of the format with no
value (`ofBits`; IEEE 754 §3.4: an all-ones exponent and a significand not zero). A number held exactly
(`num`) with no code in the format is not one. -/
def isNaN (t : FTy) (hi : Bool) (v : Val 𝕜) : Bool :=
  match (if t.packed then v.half t.part hi else some v), t.fmt.regWidth? with
  | some e, some w => match e.bits? w with
    | some z => (ofBits (𝕜 := 𝕜) t.fmt z).isNone
    | none => false
  | _, _ => false

/-- Half the smallest subnormal of `F`: to nearest, a smaller magnitude (or this one, a tie to the
even 0) rounds to 0. -/
def halfSubnormal (F : Spec.Numerics.FloatFormat) : 𝕜 := 2 ^ (F.emin - F.p)

/-- Half an ulp at `F`'s largest finite value: to nearest, `maxFinite` plus this (a tie to the even
infinity) or more overflows. -/
def halfUlpMax (F : Spec.Numerics.FloatFormat) : 𝕜 := 2 ^ (F.emax - F.p)

/-- A result of float type `t` under the modifiers `m` as the format's range has it: the hardware's
(`ErrorBound`'s `hwFit`), not the semantics', whose results are exact. Exact where it lies in the
format's range (not rounded: rounding within the range is the error analysis's). It is zero where it rounds to zero: to
nearest, at most half the smallest subnormal; toward zero, below the smallest subnormal; toward
`-inf` or `+inf`, below it on the side the mode rounds to 0; under `.ftz`, also below the smallest
normal (to nearest: below the midpoint under it, which rounds up to it). Where it overflows it is the
mode's infinity or largest finite value: to nearest, from `maxFinite + halfUlpMax`. `+inf`, from it
or past the range, is `none`: the hardware's `+inf`, which `ErrorBound`'s `hwResult` writes as its
code; `-inf` stays. -/
def fit (t : FTy) (m : FMods) (x : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  let F := t.fmt
  match x.toReal? with
  | none => if x = ⊥ then some ⊥ else none
  | some y =>
    let sub : 𝕜 := 2 * halfSubnormal F
    let normal : 𝕜 := 2 ^ F.emin
    let mx : 𝕜 := F.maxFinite
    let nearest := m.rnd = none ∨ m.rnd = some .rn
    let toZero : Prop :=
      (nearest ∧ |y| ≤ halfSubnormal F) ∨ (m.rnd = some .rz ∧ |y| < sub) ∨
      (m.rnd = some .rm ∧ 0 ≤ y ∧ y < sub) ∨ (m.rnd = some .rp ∧ -sub < y ∧ y ≤ 0) ∨
      (m.ftz = true ∧ |y| < (if nearest then normal - halfSubnormal F else normal))
    if toZero then some ((0 : 𝕜) : ExtReal 𝕜)
    else match m.rnd with
      | some .rz => some ((max (-mx) (min mx y) : 𝕜) : ExtReal 𝕜)
      | some .rm => if mx < y then some ((mx : 𝕜) : ExtReal 𝕜) else if y < -mx then some ⊥ else some ((y : 𝕜) : ExtReal 𝕜)
      | some .rp => if mx < y then none else if y < -mx then some ((-mx : 𝕜) : ExtReal 𝕜) else some ((y : 𝕜) : ExtReal 𝕜)
      | _ => if mx + halfUlpMax F ≤ y then none else if y ≤ -(mx + halfUlpMax F) then some ⊥ else some ((y : 𝕜) : ExtReal 𝕜)

/-- A result within its format's range, rounded to nearest without `.ftz`, is itself. -/
theorem fit_of_inRange {t : FTy} {m : FMods} {y : 𝕜} (h : t.fmt.InRange y)
    (hrnd : m.rnd = none ∨ m.rnd = some .rn) (hftz : m.ftz = false) :
    fit t m ((y : 𝕜) : ExtReal 𝕜) = some ((y : 𝕜) : ExtReal 𝕜) := by
  have hsub : (((2 : ℚ) ^ (t.fmt.emin - t.fmt.p) : ℚ) : 𝕜) = halfSubnormal t.fmt := by
    simp [halfSubnormal]
  have hmax : (((t.fmt.maxFinite : ℚ) + (2 : ℚ) ^ (t.fmt.emax - t.fmt.p) : ℚ) : 𝕜) =
      t.fmt.maxFinite + halfUlpMax t.fmt := by
    simp [halfUlpMax, Spec.Numerics.FloatFormat.maxFinite, apply_ite]
  rw [Spec.Numerics.FloatFormat.InRange, hsub, hmax] at h
  have hpos : (0 : 𝕜) < halfSubnormal t.fmt := by simp [halfSubnormal]; positivity
  simp only [fit, ExtReal.toReal?_coe]
  rcases h with rfl | ⟨hlo, hhi⟩
  · rcases hrnd with h | h <;> simp [h, hftz, hpos.le]
  · have hy1 : ¬ t.fmt.maxFinite + halfUlpMax t.fmt ≤ y := fun h' => by
      have := le_abs_self y; linarith
    have hy2 : ¬ y ≤ -(t.fmt.maxFinite + halfUlpMax t.fmt) := fun h' => by
      have := neg_abs_le y; linarith
    have hz : ¬ |y| ≤ halfSubnormal t.fmt := not_le.mpr hlo
    rcases hrnd with h | h <;> simp [h, hftz, hz, hy1, hy2] <;> linarith [neg_abs_le y, le_abs_self y]

/-- An operand under `.ftz`: a subnormal (below the smallest normal) is 0. -/
def flushIn (t : FTy) (m : FMods) (x : ExtReal 𝕜) : ExtReal 𝕜 :=
  match x.toReal? with
  | some y => if m.ftz ∧ |y| < (2 : 𝕜) ^ t.fmt.emin then ((0 : 𝕜) : ExtReal 𝕜) else x
  | none => x

omit [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] in
/-- Without `.ftz` an operand is as it is. -/
@[simp] theorem flushIn_noFtz (t : FTy) (x : ExtReal 𝕜) : flushIn t {} x = x := by
  unfold flushIn; split <;> simp

/-- `.satfinite` to format `F`, exact: clamped to `±maxFinite` (`±inf` too), zero where it rounds to
zero (to nearest). -/
def satFinite (F : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜) : ExtReal 𝕜 :=
  match (x : Option (Option 𝕜)) with
  | some (some y) => if |y| ≤ halfSubnormal F then ((0 : 𝕜) : ExtReal 𝕜) else ((max (-F.maxFinite) (min F.maxFinite y) : 𝕜) : ExtReal 𝕜)
  | some none => ((F.maxFinite : 𝕜) : ExtReal 𝕜)
  | none => ((-F.maxFinite : 𝕜) : ExtReal 𝕜)

/-- A value of float type `t` computed elementwise by `g` (only `g false` for a scalar type), each
element exact: the semantics' result of a float instruction. -/
def exactLanes (t : FTy) (g : Bool → Option (ExtReal 𝕜)) : Option (Val 𝕜) :=
  if t.packed then do pure (.pair (.num t.fmt (← g false)) (.num t.fmt (← g true)))
  else (g false).map (.num t.fmt)

/-- `.satfinite` to format `F`, exact: clamped to `±maxFinite` (`±inf` too); the semantics'. -/
def clampFinite (F : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜) : ExtReal 𝕜 :=
  match (x : Option (Option 𝕜)) with
  | some (some y) => ((max (-F.maxFinite) (min F.maxFinite y) : 𝕜) : ExtReal 𝕜)
  | some none => ((F.maxFinite : 𝕜) : ExtReal 𝕜)
  | none => ((-F.maxFinite : 𝕜) : ExtReal 𝕜)

/-- A value of float type `t` computed elementwise by `g` (only `g false` for a scalar type), each
element fit to `t` under the modifiers `m`: the hardware's range (`ErrorBound`), not the
semantics'. -/
def lanes (t : FTy) (m : FMods) (g : Bool → Option (ExtReal 𝕜)) : Option (Val 𝕜) :=
  let h (i : Bool) := (g i).bind (fit t m)
  if t.packed then do pure (.pair (.num t.fmt (← h false)) (.num t.fmt (← h true)))
  else (h false).map (.num t.fmt)

/-- The infinity of sign `positive`. -/
def inf (positive : Bool) : ExtReal 𝕜 := if positive then ⊤ else ⊥

/-- `-a`; `-(-inf)` is `+inf`. -/
def neg (a : ExtReal 𝕜) : ExtReal 𝕜 :=
  match (a : Option (Option 𝕜)) with
  | some (some x) => ((-x : 𝕜) : ExtReal 𝕜)
  | some none => ⊥
  | none => ⊤

/-- `a + b`; an infinity absorbs finite values and its own sign, `(-inf) + (+inf)` is NaN. -/
def add (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => some ((x + y : 𝕜) : ExtReal 𝕜)
  | none, some none | some none, none => none
  | none, _ | _, none => some ⊥
  | some none, _ | _, some none => some ⊤

/-- `a - b`: of reals their difference, else `a + (-b)`. -/
def sub (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => some ((x - y : 𝕜) : ExtReal 𝕜)
  | _, _ => add a (neg b)

/-- `a * b`; an infinity times `c ≠ 0` (or an infinity) is the infinity of their signs' product, times
`0` NaN. -/
def mul (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => some ((x * y : 𝕜) : ExtReal 𝕜)
  | some (some c), i | i, some (some c) =>
    if c = 0 then none else some (inf ((i matches some none) == decide (0 < c)))
  | i, j => some (inf (i == j))

/-- `a / b`; division by an exact `0` is UB (the sign of zero, hence of the infinity, is lost); a
finite value over an infinity is `0`, an infinity over an infinity NaN. -/
def div (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => if y = 0 then none else some ((x / y : 𝕜) : ExtReal 𝕜)
  | i, some (some c) => if c = 0 then none else some (inf ((i matches some none) == decide (0 < c)))
  | some (some _), _ => some ((0 : 𝕜) : ExtReal 𝕜)
  | _, _ => none

/-- `min.xorsign.abs`: `min |a| |b|` with sign `sign a · sign b`; `|±inf| = +inf`. -/
def minXorAbs (a b : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  let sg (x : 𝕜) : 𝕜 := if x < 0 then -1 else 1
  match (a : Option (Option 𝕜)), (b : Option (Option 𝕜)) with
  | some (some x), some (some y) => some ((sg x * sg y * min |x| |y| : 𝕜) : ExtReal 𝕜)
  | i, some (some y) | some (some y), i => some (((if i matches some none then 1 else -1) * y : 𝕜) : ExtReal 𝕜)
  | i, j => some (inf (i == j))

/-- A binary operation; `min`/`max` order `-inf` lowest and `+inf` highest. -/
def bin : FBin → ExtReal 𝕜 → ExtReal 𝕜 → Option (ExtReal 𝕜)
  | .add, a, b => add a b
  | .sub, a, b => sub a b
  | .mul, a, b => mul a b
  | .div, a, b => div a b
  | .min, a, b => some (min a b)
  | .max, a, b => some (max a b)
  | .minXorAbs, a, b => minXorAbs a b

/-- `a * b + c`, exactly (no intermediate rounding to drop). -/
def fma (a b c : ExtReal 𝕜) : Option (ExtReal 𝕜) := (mul a b).bind (add · c)

/-- A unary operation, read exactly; `none` where the IEEE result is NaN or an infinity whose sign is
a zero's (PTX ISA 9.7.3.13–22's tables). -/
def un [Spec.Transcendental 𝕜] (op : FUn) (a : ExtReal 𝕜) : Option (ExtReal 𝕜) :=
  match op, (a : Option (Option 𝕜)) with
  -- neg: of `∓inf` is `±inf`; abs: of `±inf` is `+inf`
  | .neg, _ => some (neg a)
  | .abs, some (some x) => some ((|x| : 𝕜) : ExtReal 𝕜)
  | .abs, _ => some ⊤
  -- ex2 x = 2^x = exp (x log 2); 2^-inf = 0, 2^+inf = +inf
  | .ex2, some (some x) => some ((Spec.exp (x * Spec.log 2) : 𝕜) : ExtReal 𝕜)
  | .ex2, none => some ((0 : 𝕜) : ExtReal 𝕜)
  | .ex2, some none => some ⊤
  -- exp x; exp -inf = 0, exp +inf = +inf
  | .exp, some (some x) => some ((Spec.exp x : 𝕜) : ExtReal 𝕜)
  | .exp, none => some ((0 : 𝕜) : ExtReal 𝕜)
  | .exp, some none => some ⊤
  -- lg2 x = log x / log 2; lg2 0 = -inf, lg2 +inf = +inf; negative or -inf is NaN
  | .lg2, some (some x) =>
    if 0 < x then some ((Spec.log x / Spec.log 2 : 𝕜) : ExtReal 𝕜) else if x = 0 then some ⊥ else none
  | .lg2, some none => some ⊤
  -- log x; log 0 = -inf, log +inf = +inf; negative or -inf is NaN
  | .log, some (some x) => if 0 < x then some ((Spec.log x : 𝕜) : ExtReal 𝕜) else if x = 0 then some ⊥ else none
  | .log, some none => some ⊤
  -- rcp x = 1/x; 1/0 = ±inf by the zero's sign; 1/±inf = 0
  | .rcp, some (some x) => if x = 0 then none else some ((x⁻¹ : 𝕜) : ExtReal 𝕜)
  | .rcp, _ => some ((0 : 𝕜) : ExtReal 𝕜)
  -- sqrt; sqrt +inf = +inf; negative or -inf is NaN
  | .sqrt, some (some x) => if 0 ≤ x then some ((Spec.sqrt x : 𝕜) : ExtReal 𝕜) else none
  | .sqrt, some none => some ⊤
  -- rsqrt x = 1/sqrt x; of 0 ±inf by the zero's sign; rsqrt +inf = 0; negative or -inf is NaN
  | .rsqrt, some (some x) => if 0 < x then some (((Spec.sqrt x)⁻¹ : 𝕜) : ExtReal 𝕜) else none
  | .rsqrt, some none => some ((0 : 𝕜) : ExtReal 𝕜)
  -- tanh; tanh ∓inf = ∓1
  | .tanh, some (some x) => some ((Spec.tanh x : 𝕜) : ExtReal 𝕜)
  | .tanh, none => some ((-1 : 𝕜) : ExtReal 𝕜)
  | .tanh, some none => some ((1 : 𝕜) : ExtReal 𝕜)
  | _, none => none

/-- `.sat`: clamp to `[0, 1]`; `-inf` becomes `0`, `+inf` `1`. -/
def sat (a : ExtReal 𝕜) : ExtReal 𝕜 :=
  match (a : Option (Option 𝕜)) with
  | some (some x) => ((max 0 (min 1 x) : 𝕜) : ExtReal 𝕜)
  | some none => ((1 : 𝕜) : ExtReal 𝕜)
  | none => ((0 : 𝕜) : ExtReal 𝕜)

/-- Round to an integer by a `cvt` integer rounding mode. -/
def roundInt (r : IRnd) (x : 𝕜) : ℤ :=
  match r with
  | .rz => if 0 ≤ x then ⌊x⌋ else ⌈x⌉
  | .rn => Spec.Numerics.roundEven x
  | .rm => ⌊x⌋
  | .rp => ⌈x⌉

/-- Round to a whole number, staying a float; an infinity stays. -/
def roundF (r : IRnd) (x : ExtReal 𝕜) : ExtReal 𝕜 :=
  match x.toReal? with
  | some y => (((roundInt r y : ℤ) : 𝕜) : ExtReal 𝕜)
  | none => x

/-- Float to a `w`-bit integer: round by `r`, then clamp to the destination range (PTX ISA, `cvt`:
"the result is clamped to the destination range by default"); `-inf` gives the minimum, `+inf` the
maximum. -/
def toInt (r : IRnd) (signed : Bool) (w : Width) (x : ExtReal 𝕜) : ℤ :=
  let lo : ℤ := if signed then -2 ^ (w.bits - 1) else 0
  let hi : ℤ := if signed then 2 ^ (w.bits - 1) - 1 else 2 ^ w.bits - 1
  match (x : Option (Option 𝕜)) with
  | some (some y) => max lo (min hi (roundInt r y))
  | some none => hi
  | none => lo

end FP

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- The low `t` bits of a `w`-wide value (an operand of `ld`/`st`/`cvt` in a wider register): its
low half, repeatedly; or else its exact bits. -/
def Val.chop (w t : Width) (v : Val 𝕜) : Option (Val 𝕜) :=
  ((w.halves.filter (t.bits ≤ ·.bits)).foldlM (fun v h => v.half h false) v) <|>
  (v.bits? w).map fun z => .int (z % 2 ^ t.bits)

end PtxSem.Semantics
