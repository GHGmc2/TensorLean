module

public import Spec.Numerics.FloatFormat

@[expose] public section

/-! Floating-point codes: a format's bit patterns and the values they stand for. The Spec library
states values only (a spec rounds to a format and never encodes it in bits); registers and memory
hold bits, so the semantics keeps the codes. From the Spec library's former
`Numerics/Encode.lean`. -/

namespace PtxSem.Semantics.FloatBits
open Spec.Numerics

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
variable (F : FloatFormat)

/-- Code width: sign, exponent and mantissa bits. -/
def width : ℕ := 1 + F.ebits + F.mbits

/-- Value of a code; `none` for NaN and infinities. -/
def decode (c : BitVec (width F)) : Option α :=
  let m := c.toNat % 2 ^ F.mbits
  let e := c.toNat / 2 ^ F.mbits % 2 ^ F.ebits
  let neg := decide (c.toNat / 2 ^ (F.mbits + F.ebits) = 1)
  let nonFinite := match F.nonFinite with
    | .ieee => decide (e = 2 ^ F.ebits - 1)
    | .fn => decide (e = 2 ^ F.ebits - 1 ∧ m = 2 ^ F.mbits - 1)
    | .fnuz => decide (neg ∧ e = 0 ∧ m = 0)
    | .none => false
  let sign : α := if neg then -1 else 1
  if nonFinite then none
  else if e = 0 then some (sign * m * 2 ^ (F.emin - F.mbits))
  else some (sign * (2 ^ F.mbits + m) * 2 ^ ((e : ℤ) - F.bias - F.mbits))

/-- Code of a finite value `x` of `F`; meaningful when `x` is representable in `F`. -/
def encode (x : α) : BitVec (width F) :=
  let a := |x|
  let s : ℕ := if x < 0 then 1 else 0
  let em : ℕ × ℕ :=
    if a < 2 ^ F.emin then (0, ⌊a / 2 ^ (F.emin - F.mbits)⌋.toNat)
    else
      let k := Int.log 2 a
      ((k + F.bias).toNat, ⌊a / 2 ^ (k - F.mbits)⌋.toNat - 2 ^ F.mbits)
  BitVec.ofNat _ (s * 2 ^ (F.ebits + F.mbits) + em.1 * 2 ^ F.mbits + em.2)

end PtxSem.Semantics.FloatBits
