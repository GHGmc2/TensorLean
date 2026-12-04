module

public import Spec.Numerics.Round

@[expose] public section

/-!
# Floating-point formats

A binary format is fixed by its exponent and mantissa widths, its bias, and how it encodes
non-finite values. Precision, smallest normal exponent and largest finite value derive from these.
-/

namespace Spec.Numerics

/-- How a format encodes non-finite values. -/
inductive NonFinite
  /-- All-ones exponent is infinity or NaN (fp32, bf16, fp16, e5m2). -/
  | ieee
  /-- Only all-ones exponent and mantissa is NaN; no infinity (e4m3fn). -/
  | fn
  /-- Only negative zero is NaN; no infinity (e4m3fnuz). -/
  | fnuz
  /-- Every code is finite (e2m1). -/
  | none
  deriving DecidableEq

/-- A binary floating-point format. -/
structure FloatFormat where
  ebits : ℕ
  mbits : ℕ
  bias : ℕ
  nonFinite : NonFinite
  deriving DecidableEq

namespace FloatFormat

variable (F : FloatFormat)

/-- Significand bits, hidden bit included. -/
def p : ℕ := F.mbits + 1

/-- Exponent of the smallest normal value. -/
def emin : ℤ := 1 - F.bias

/-- Exponent of the largest finite value. -/
def emax : ℤ :=
  match F.nonFinite with
  | .ieee => 2 ^ F.ebits - 2 - F.bias
  | _ => 2 ^ F.ebits - 1 - F.bias

section

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- Largest finite value: `(2 - 2^-mbits) · 2^emax`, one mantissa step less for `fn`. -/
def maxFinite : 𝕜 :=
  (2 - (if F.nonFinite = .fn then 2 else 1) * 2 ^ (-(F.mbits : ℤ))) * 2 ^ F.emax

/-- Round to `F`, ties to even, assuming no overflow (a plain cast such as `.to(bf16)`). -/
def round (x : 𝕜) : 𝕜 := roundTo F.p F.emin x

/-- Round to `F`, ties to even, saturating to `±maxFinite`. -/
def roundSat (x : 𝕜) : 𝕜 := saturate F.maxFinite (F.round x)

end

def fp32 : FloatFormat := ⟨8, 23, 127, .ieee⟩
def bf16 : FloatFormat := ⟨8, 7, 127, .ieee⟩
def fp16 : FloatFormat := ⟨5, 10, 15, .ieee⟩
def e5m2 : FloatFormat := ⟨5, 2, 15, .ieee⟩
def e4m3fn : FloatFormat := ⟨4, 3, 7, .fn⟩
def e4m3fnuz : FloatFormat := ⟨4, 3, 8, .fnuz⟩
def e2m1 : FloatFormat := ⟨2, 1, 1, .none⟩

/-- The format's name, as a binding names a pointer's element type (`Out.dtype` of `Out : *bf16` is
`"bf16"`). -/
def name : String :=
  if F = fp32 then "fp32" else if F = bf16 then "bf16" else if F = fp16 then "fp16"
  else if F = e5m2 then "e5m2" else if F = e4m3fn then "e4m3fn" else if F = e4m3fnuz then "e4m3fnuz"
  else if F = e2m1 then "e2m1" else s!"e{F.ebits}m{F.mbits}"

/-- The default format, `fp32`: a buffer assert's elements' where it names none (`Spec.KernelBufferAssert.format`). -/
instance : Inhabited FloatFormat := ⟨fp32⟩

instance : Repr FloatFormat := ⟨fun F _ => F.name⟩

end FloatFormat

end Spec.Numerics
