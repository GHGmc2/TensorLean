module

public import Spec.Lowering.Layout

@[expose] public section

/-! The CuTe DSL's `FastDivmodDivisorV2` (`cutlass/cute/core.py`) as a layout's condition: its contract, for
the specs of the kernels that take one (FA4's `FlashPrepareScheduler`, `FlashAttentionForwardCombine`), beside
CUTLASS's `FastDivmod` of `Layout.Expr.fastDivmod`. -/

namespace Spec.Layout.Expr

/-- The contract of the CuTe DSL's `FastDivmodDivisorV2` source variable `x` (`cute.FastDivmodDivisorV2`,
`cutlass/cute/core.py`: `divmod(n, x)` is `n // divisor`, `n % divisor`) at a dividend `n`: its divisor
`x.divisor` (the scalar it carries, a `.param` of its own) and the encoding its kernel reads (the
multiplier `x.multiplier`, the shifts `x.shift1`, `x.shift2`), from which the kernel computes the
quotient as `((n - umulhi(n, m)) >> s1 + umulhi(n, m)) >> s2`, give `n / divisor` where the divisor
is positive. The encoding is computed by the DSL's own lowering, which publishes no formula; the
contract is stated as such for an `Int32` dividend not negative:
`{ holds := ∀ n : Fin (2 ^ 31), Layout.Expr.fastDivmodV2 tile_m_divmod n }`. -/
def fastDivmodV2 : Expr → Expr → Expr
  | var x, n =>
    let divisor := var (x ++ ".divisor")
    let high := div (mul n (var (x ++ ".multiplier"))) (pow 2 32)
    or (lt divisor 1)
      (eq (div (add (div (sub n high) (pow 2 (var (x ++ ".shift1")))) high) (pow 2 (var (x ++ ".shift2"))))
        (div n divisor))
  | _, _ => lit 0

/-- The other half of the contract of a `FastDivmodDivisorV2` source variable `x`: the encoding its kernel
reads holds, at its bytes 0-3 (`x.encodedDivisor`), the divisor `x.divisor` it carries. Both are built from
the one divisor (`__extract_mlir_values__` gives `[encoding, divisor]`, the encoding made from that divisor,
`cutlass/cute/core.py`), and a kernel's remainder `n - q * d` reads the encoding's (FA4 Combine sm90's
`ld.param.b32 %r43, [param_4]`, `mul.lo.s32 %r59, %r58, %r43`):
`{ holds := Layout.Expr.fastDivmodV2Encoding seqlen_divmod }`. -/
def fastDivmodV2Encoding : Expr → Expr
  | var x => eq (var (x ++ ".encodedDivisor")) (var (x ++ ".divisor"))
  | _ => lit 0

end Spec.Layout.Expr
