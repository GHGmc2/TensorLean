import Spec

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_bmk_bnk_mn.cuh`

`einsum("bmk,bnk->mn", a, b, d, c=d)` (`S = shape_s`, `M = shape_m`, `N = shape_n`, `K = shape_k`):
the sum over the batch of bf16 products, added to an fp32 `d` in place (a bf16 `d` goes through a
zeroed fp32 workspace).
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜]

/-! ## `sm90_bmn_bnk_mn_gemm_impl` (`:25`) -/

structure sm90_bmn_bnk_mn_gemm_impl_In (𝕜 : Type) (S M N K : ℕ) where
  a : Tensor 𝕜 [S, M, K]
  b : Tensor 𝕜 [S, N, K]

section
variable (S M N K : ℕ)

local notation "In" => sm90_bmn_bnk_mn_gemm_impl_In 𝕜 S M N K
local notation "State" => Tensor 𝕜 [M, N]

/-- `M` and `N` are multiples of 64, at least one batch. -/
@[kernel "deep_gemm::sm90_bmn_bnk_mn_gemm_impl"]
def sm90_bmn_bnk_mn_gemm_impl_spec [LinearOrder 𝕜] : KernelSpec In Unit State where
  -- a, b, d: `torch.randn` (DeepGEMM tests/test_einsum.py:26-28)
  -- `0 < S`: at `s = 0` the host divides by `split_factor = ceil_div(s * (k / block_k), …) = 0` for
  -- the grid before launching (`csrc/jit_kernels/impls/sm90_bmk_bnk_mn.hpp:35, 93`)
  Pre (state : State) (input : In) : Prop :=
    0 < S ∧ M % 64 = 0 ∧ N % 64 = 0 ∧
    (∀ s m k, |input.a s m k| ≤ sigmaRange) ∧
    (∀ s n k, |input.b s n k| ≤ sigmaRange) ∧
    ∀ m n, |state m n| ≤ sigmaRange
  -- the state after the launch: `d` plus the sum of `a[s] @ b[s].T`
  f_machine (state : State) (input : In) : State := state + ∑ s, input.a[s] @ (input.b[s])ᵀ
  -- launched on `(num_mn_blocks * cdiv(num_sk_blocks, split_factor),)`
  -- (`csrc/jit_kernels/impls/sm90_bmk_bnk_mn.hpp:93`), the batches' `K` blocks split among them; the
  -- kernel's own arguments: `a` and `b` moved by TMA, the batches' rows following each other
  -- (`s * SHAPE_M + m`, the shapes compiled in), their strides their descriptors' in elements
  -- (dimension 0 the contiguous one); `d` written as a pointer, its rows `SHAPE_N` long
  -- CTAs of `num_tma_threads + num_math_threads` threads
  -- (`csrc/jit_kernels/impls/sm90_bmk_bnk_mn.hpp:94`)
  Layout := with (shape_s, SHAPE_M, SHAPE_N, SHAPE_K, BLOCK_M, BLOCK_N, BLOCK_K, kSplitFactor,
                  tensor_map_a, tensor_map_b, d, kNumTMAThreads, kNumMathThreads)
    { inputs := [
        -- their maps' boxes `(128 / 2, BLOCK_M)` and `(128 / 2, BLOCK_N)` over extents `(K, S * M)` and
        -- `(K, S * N)`, swizzled by 128 bytes (`make_tma_2d_desc(a, k, s * m, block_k, block_m, k,
        -- swizzle_ab_mode)`, the swizzle asserted 128: `csrc/jit_kernels/impls/sm90_bmk_bnk_mn.hpp:28-29,
        -- 64-65`; a swizzled box's inner dimension the swizzle's bytes in elements)
        { tensor := input.a[s, m, k]
          var    := tensor_map_a
          box    := (128 / 2, BLOCK_M)
          extent := (K, S * M)
          swizzle := 128
          layout := (s * SHAPE_M + m) * tensor_map_a.stride[1] + k },
        { tensor := input.b[s, n, k]
          var    := tensor_map_b
          box    := (128 / 2, BLOCK_N)
          extent := (K, S * N)
          swizzle := 128
          layout := (s * SHAPE_N + n) * tensor_map_b.stride[1] + k },
        { tensor := state[m, n]
          var    := d
          layout := m * SHAPE_N + n },
        { tensor := S
          var    := shape_s },
        { tensor := M
          var    := SHAPE_M },
        { tensor := N
          var    := SHAPE_N },
        { tensor := K
          var    := SHAPE_K },
        { grid := ((SHAPE_M + BLOCK_M - 1) / BLOCK_M * ((SHAPE_N + BLOCK_N - 1) / BLOCK_N)
                     * ((shape_s * (SHAPE_K / BLOCK_K) + kSplitFactor - 1) / kSplitFactor), 1, 1) },
        { block := (kNumTMAThreads + kNumMathThreads, 1, 1) },
        -- the kernel steps `SHAPE_K / BLOCK_K` blocks a batch
        { holds := SHAPE_K % BLOCK_K = 0 } ]

      -- tolerance: the componentwise GEMM criterion `|D - exact| ≤ √EPS · scale` (reference BLAS's
      -- `dblat3`, `DMMCH`; Higham §3.5), EPS the f32 output's `2^(1-p)` = 2^-23, its root 3.4527e-4
      -- rounded down; the floor the format's smallest normal. DeepGEMM's own test checks
      -- `calc_diff < 1e-5` (tests/test_einsum.py:34), which no elementwise bound implies.
      outputs := [
        { tensor    := state[m, n]
          tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
          scale     := (|old(state)| + ∑ s, |input.a[s]| @ |input.b[s]|ᵀ)[m, n]
          var       := d
          layout    := m * SHAPE_N + n } ] }

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bmk_bnk_mn
