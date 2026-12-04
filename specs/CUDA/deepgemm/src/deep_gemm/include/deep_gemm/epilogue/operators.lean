import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/epilogue/operators.cuh`

The epilogue of an sm100 GEMM (`EpilogueClass`), applied to `A @ B.T` before it is stored or added
to `D`. Its rounding is `D`'s tolerance.
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.epilogue.operators

open Spec common.types Numerics.FloatFormat

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

inductive Epilogue (𝕜 : Type)
  | identity
  /-- `D = C + alpha * (A @ B.T)` -/
  | scaleByAlpha (alpha : 𝕜)
  /-- `D = A @ B.T`, stored as fp8 `e4m3` codes and one scale per row and 32 columns (`d`, `sfd`) -/
  | quantizeToFP8
  /-- `D = A @ B.T`, stored in bf16 rounded stochastically -/
  | stochasticRoundToBF16

/-- The kernel's `epilogue_operator_t`. -/
def Epilogue.className : Epilogue 𝕜 → String
  | .identity => "deep_gemm::epilogue::operators::Identity"
  | .scaleByAlpha _ => "deep_gemm::epilogue::operators::ScaleByAlpha"
  | .quantizeToFP8 => "deep_gemm::epilogue::operators::QuantizeToFP8"
  | .stochasticRoundToBF16 => "deep_gemm::epilogue::operators::StochasticRoundToBF16"

/-- The scalar multiplier of `epilogue`: `alpha` for `scaleByAlpha`, `1` otherwise
(`EpilogueOperatorArgs.alpha` defaults to `1.0f`, `common/types.cuh:51`). -/
def Epilogue.alpha : Epilogue 𝕜 → 𝕜
  | .scaleByAlpha a => a
  | _ => 1

/-- The operands of an sm100 GEMM and its epilogue. -/
structure Sm100GemmIn (𝕜 : Type) (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType) where
  problem : GemmIn 𝕜 M N K G Ks t
  epilogue : Epilogue 𝕜

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.epilogue.operators
