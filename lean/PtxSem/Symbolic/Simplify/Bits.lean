module

public import PtxSem.Symbolic.Simplify.Engine

public section

/-! Rules on the low bits of integer terms: a sum's low `j` bits are its other operand's where one operand's
are 0 (`lowZeroBits`), the carries of the sum reaching no bit below `j` and its reduction modulo `2^w` neither
(`2^j` divides `2^w`). A cluster's CTA's index `(ctaid / c) · c + r` (`SymRegs.clusterBaseTerm`) read by its
parity, `& 1` or `% 2`, is its rank's `r`'s. -/

namespace PtxSem.Symbolic.Simplify.Bits
open PtxSem.Semantics

/-- The `j` of a low-bits read of type `t` by constant `m`: a mask `& (2^j - 1)`, or an unsigned remainder
by `2^j`; none for any other. -/
def lowBitsRead? (op : IBin) (t : ITy) (m : ℤ) : Option Nat :=
  if m ≤ 0 then none else
  let n := m.toNat
  match op with
  | .and => if 2 ^ (n + 1).log2 == n + 1 then some (n + 1).log2 else none
  | .rem => if t.basic == .u && 2 ^ n.log2 == n then some n.log2 else none
  | _ => none

/-- `(x + y) & (2^j - 1)` and `(x + y) % 2^j` (unsigned), one operand's low `j` bits 0 (`lowZeroBits`), the
sum's width and the read's at least `j`: that read of the other operand; and such a read of a term whose own low `j`
bits are 0, `0` (the sum's case with its other operand `0`, which `mk2` drops: `c · 2 + 0` is `c · 2`). -/
def lowBitsOfSum : SymRewriteRule where
  name := "the low bits of a sum one of whose operands has them 0"
  rewrite _
    | .app2 (.ibin op t) z (.const m) => do
      let j ← lowBitsRead? op t m
      guard (j ≤ t.width.bits)
      let read (z : SymTerm) : SymTerm := SymTerm.mk2 (.ibin op t) z (.const m)
      match z with
      | .app2 (.ibin .add t') x y =>
        guard (j ≤ t'.width.bits)
        if j ≤ x.lowZeroBits then pure (read y)
        else if j ≤ y.lowZeroBits then pure (read x)
        else none
      | _ => if 0 < j && j ≤ z.lowZeroBits then pure (.const 0) else none
    | _ => none

/-- The rules on low bits. -/
def bitRules : List SymRewriteRule := [lowBitsOfSum]

end PtxSem.Symbolic.Simplify.Bits
