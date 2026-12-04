module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Spec.TensorOps.Tensor

@[expose] public section

/-!
# Pointwise operations

As on torch tensors, `+`, `-`, `*`, `/` of two tensors of one shape and `exp`, `log`, `sqrt`,
`tanh`, `erf`, `sigmoid`, `silu`, `rsqrt`, `gelu`, `gelu_tanh` of a tensor act entry by entry; so do
`c * x`, `x * c`, `x / c`, `x + c`, `x - c` for a scalar `c`, and a numeral is a constant tensor.
`softplus`, `relu`, `clamp`, `sign` are functions of scalars.

`exp`, `log`, `sqrt`, `tanh` come from the class `Transcendental`. Specs are stated over `ℝ`, where
these are Mathlib's functions with Mathlib's conventions: `log 0 = 0`, `log x = log |x|`, and
`sqrt x = 0` for `x < 0`. As a class they let a spec also be evaluated on another type, such as `ℚ`
with approximations, to test it against its kernel.
-/

namespace Spec

universe u

/-! ## `exp`, `log`, `sqrt`, `tanh` -/

class Transcendental (𝕜 : Type*) where
  exp : 𝕜 → 𝕜
  log : 𝕜 → 𝕜
  sqrt : 𝕜 → 𝕜
  tanh : 𝕜 → 𝕜
  pi : 𝕜

export Transcendental (exp log sqrt tanh)

noncomputable instance : Transcendental ℝ where
  exp := Real.exp
  log := Real.log
  sqrt := Real.sqrt
  tanh := Real.tanh
  pi := Real.pi

/-! ## Tensors of scalars -/

/-- `exp(x)`, `log(x)`, `sqrt(x)`, `tanh(x)` of a tensor, entry by entry. -/
instance instTranscendentalPi {n : ℕ} {β : Type u} [Transcendental β] :
    Transcendental (Fin n → β) where
  exp x i := exp (x i)
  log x i := log (x i)
  sqrt x i := sqrt (x i)
  tanh x i := tanh (x i)
  pi := fun _ => Transcendental.pi

/-! ## `erf` -/

/-- The error function, for the exact `F.gelu`. Mathlib has no `erf`; over `ℝ` it is
`2 / √π ∫₀ˣ exp(-t²) dt`. -/
class Erf (𝕜 : Type*) where
  erf : 𝕜 → 𝕜

export Erf (erf)

noncomputable instance : Erf ℝ where
  erf x := 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- `erf(x)` of a tensor, entry by entry. -/
instance instErfPi {n : ℕ} {β : Type u} [Erf β] : Erf (Fin n → β) where
  erf x i := erf (x i)

/-- `torch.cos`, `torch.sin`, for rotary angles a kernel computes itself (`pos * freq`). -/
class Trig (𝕜 : Type*) where
  cos : 𝕜 → 𝕜
  sin : 𝕜 → 𝕜

export Trig (cos sin)

noncomputable instance : Trig ℝ := ⟨Real.cos, Real.sin⟩

/-- `cos(x)`, `sin(x)` of a tensor, entry by entry. -/
instance instTrigPi {n : ℕ} {β : Type u} [Trig β] : Trig (Fin n → β) where
  cos x i := cos (x i)
  sin x i := sin (x i)

/-- A decimal literal as a constant tensor. -/
instance instOfScientificPi {n : ℕ} {β : Type u} [OfScientific β] : OfScientific (Fin n → β) :=
  ⟨fun m s e _ => OfScientific.ofScientific m s e⟩

/-- `f x c` at every entry `x` of a tensor, for a scalar `c`. -/
def withScalarRight {α 𝕜 : Type u} (f : α → 𝕜 → α) : {s : List ℕ} → Tensor α s → 𝕜 → Tensor α s
  | [], x, c => f x c
  | _ :: _, x, c => fun i => withScalarRight f (x i) c

/-- `f c x` at every entry `x` of a tensor, for a scalar `c`. -/
def withScalarLeft {α 𝕜 : Type u} (f : 𝕜 → α → α) : {s : List ℕ} → 𝕜 → Tensor α s → Tensor α s
  | [], c, x => f c x
  | _ :: _, c, x => fun i => withScalarLeft f c (x i)

section
variable {α 𝕜 : Type u} {n : ℕ} {s : List ℕ}

/-- `c * x` for a scalar `c`. -/
instance instScalarMul [HMul 𝕜 α α] : HMul 𝕜 (Tensor α (n :: s)) (Tensor α (n :: s)) :=
  ⟨withScalarLeft (· * ·)⟩

/-- `x * c` for a scalar `c`. -/
instance instMulScalar [HMul α 𝕜 α] : HMul (Tensor α (n :: s)) 𝕜 (Tensor α (n :: s)) :=
  ⟨withScalarRight (· * ·)⟩

/-- `x / c` for a scalar `c`. -/
instance instDivScalar [HDiv α 𝕜 α] : HDiv (Tensor α (n :: s)) 𝕜 (Tensor α (n :: s)) :=
  ⟨withScalarRight (· / ·)⟩

/-- `x + c` for a scalar `c`. -/
instance instAddScalar [HAdd α 𝕜 α] : HAdd (Tensor α (n :: s)) 𝕜 (Tensor α (n :: s)) :=
  ⟨withScalarRight (· + ·)⟩

/-- `x - c` for a scalar `c`. -/
instance instSubScalar [HSub α 𝕜 α] : HSub (Tensor α (n :: s)) 𝕜 (Tensor α (n :: s)) :=
  ⟨withScalarRight (· - ·)⟩

end

/-- `c * x` for a tensor given by a function of its index. -/
instance (priority := low) instScalarMulFun {n : ℕ} {𝕜 β : Type u} [HMul 𝕜 β β] :
    HMul 𝕜 (Fin n → β) (Fin n → β) :=
  ⟨fun c x i => c * x i⟩

/-- `x / c` for a tensor given by a function of its index. -/
instance (priority := low) instDivScalarFun {n : ℕ} {𝕜 β : Type u} [HDiv β 𝕜 β] :
    HDiv (Fin n → β) 𝕜 (Fin n → β) :=
  ⟨fun x c i => x i / c⟩

namespace Tensor

/-! ## Functions of scalars and of tensors -/

section
variable {α : Type u}

/-- `torch.rsqrt`. -/
def rsqrt [Inv α] [Transcendental α] (x : α) : α := (sqrt x)⁻¹

/-- `torch.sigmoid`: `1 / (1 + exp(-x))`. -/
def sigmoid [One α] [Add α] [Neg α] [Div α] [Transcendental α] (x : α) : α := 1 / (1 + exp (-x))

/-- `F.silu`: `x * sigmoid(x)`. -/
def silu [One α] [Add α] [Neg α] [Mul α] [Div α] [Transcendental α] (x : α) : α := x * sigmoid x

/-- `F.gelu(x, approximate='tanh')`: `x / 2 * (1 + tanh(√(2/π) * (x + 0.044715 x³)))`. -/
def gelu_tanh [CommRing α] [Div α] [OfScientific α] [Transcendental α] (x : α) : α :=
  x / 2 * (1 + tanh (sqrt (2 / Transcendental.pi) * (x + 0.044715 * x ^ 3)))

/-- `F.gelu(x)` (exact, `approximate='none'`): `x / 2 * (1 + erf(x / √2))`. -/
def gelu [CommRing α] [Div α] [Transcendental α] [Erf α] (x : α) : α :=
  x / 2 * (1 + erf (x / sqrt 2))

end

/-- Scalar functions defined by cases (`relu`, `clamp`, `sign`, `softplus`), applied to every entry
of a tensor. -/
class Entrywise (α : Type u) (𝕜 : outParam (Type u)) where
  map : (𝕜 → 𝕜) → α → α

instance (priority := low) {𝕜 : Type u} : Entrywise 𝕜 𝕜 := ⟨id⟩

instance {n : ℕ} {β 𝕜 : Type u} [Entrywise β 𝕜] : Entrywise (Fin n → β) 𝕜 :=
  ⟨fun f x i => Entrywise.map f (x i)⟩

section
variable {α 𝕜 : Type u} [Entrywise α 𝕜]

/-- `F.softplus(x, beta, threshold)`: `log(1 + exp(beta x)) / beta`, and `x` once
`beta x > threshold`. -/
def softplus [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜] (beta threshold : 𝕜) (x : α) : α :=
  Entrywise.map (fun t => if beta * t > threshold then t else log (1 + exp (beta * t)) / beta) x

/-- `F.relu`. -/
def relu [LinearOrder 𝕜] [Zero 𝕜] (x : α) : α := Entrywise.map (fun t => max t 0) x

/-- `torch.clamp(x, lo, hi)`: `min(max(x, lo), hi)`. -/
def clamp [LinearOrder 𝕜] (lo hi : 𝕜) (x : α) : α := Entrywise.map (fun t => min (max t lo) hi) x

/-- `torch.clamp_min(x, lo)`: `max(x, lo)`. -/
def clamp_min [LinearOrder 𝕜] (x : α) (lo : 𝕜) : α := Entrywise.map (fun t => max t lo) x

/-- `torch.clamp_max(x, hi)`: `min(x, hi)`. -/
def clamp_max [LinearOrder 𝕜] (x : α) (hi : 𝕜) : α := Entrywise.map (fun t => min t hi) x

/-- `torch.sign`: `1`, `-1` or `0`. -/
def sign [Ring 𝕜] [LinearOrder 𝕜] (x : α) : α :=
  Entrywise.map (fun t => if 0 < t then 1 else if t < 0 then -1 else 0) x

end

end Tensor

end Spec
