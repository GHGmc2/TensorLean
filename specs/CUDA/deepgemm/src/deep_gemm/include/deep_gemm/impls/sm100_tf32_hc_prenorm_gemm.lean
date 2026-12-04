import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_tf32_hc_prenorm_gemm

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_tf32_hc_prenorm_gemm.cuh`
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_tf32_hc_prenorm_gemm

open Spec sm90_tf32_hc_prenorm_gemm Numerics

variable {𝕜 : Type} [Field 𝕜]

/-! ## `sm100_tf32_hc_prenorm_gemm_impl` (`:42`)

`hcPrenormGemm` with `N ≤ 128` a multiple of 8. -/

section
variable (M N K S : ℕ)

local notation "In" => HcPrenormIn 𝕜 M N K S
local notation "Out" => HcPrenormOut 𝕜 M N S

@[kernel "deep_gemm::sm100_tf32_hc_prenorm_gemm_impl"]
def sm100_tf32_hc_prenorm_gemm_impl_spec [LinearOrder 𝕜] : KernelSpec In Out where
  -- a (bf16), b (fp32): `torch.randn` (DeepGEMM tests/test_hyperconnection.py:24-25)
  Pre _ (input : In) : Prop :=
    HcPrenormIn.Valid(input) ∧ N ≤ 128 ∧ N % 8 = 0 ∧
    (∀ m k, |input.a m k| ≤ sigmaRange) ∧
    ∀ n k, |input.b n k| ≤ sigmaRange
  f_math _ (input : In) : Out := hcPrenormGemm input
  -- the kernel's own arguments: `a`, `b` and `d` moved by TMA, their strides their descriptors'
  -- in elements (dimension 0 the contiguous one: `a` and `b` K-major); `d` is 2-D with one split
  -- (`kNumSplits`), its splits a third dimension otherwise; the splits' ranges follow from
  -- `kNumSplits`: split `s` from block `s * (KB / kNumSplits) + min(s, KB % kNumSplits)` of the
  -- `KB = cdiv(SHAPE_K, BLOCK_K)`; launched on `(num_splits * cdiv(m, block_m),)`
  -- (`csrc/jit_kernels/impls/sm100_tf32_hc_prenorm_gemm.hpp:106`)
  -- CTAs of `num_mma_threads + num_cast_and_reduce_threads` threads
  -- (`csrc/jit_kernels/impls/sm100_tf32_hc_prenorm_gemm.hpp:107`)
  Layout := with (kNumSplits, shape_m, SHAPE_N, SHAPE_K, BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleCDMode,
                  tensor_map_a, tensor_map_b, tensor_map_d, sqr_sum, kNumMMAThreads, kNumCastAndReduceThreads)
    { inputs := [
        -- their maps' boxes `(128 / 2, BLOCK_M)` (bf16) and `(128 / 4, BLOCK_N)` (fp32) over extents `(K, M)` and
        -- `(K, N)`, swizzled by 128 bytes (`make_tma_a_desc`/`make_tma_b_desc`, K-major, `get_swizzle_mode(64, 2)` and
        -- `get_swizzle_mode(64, 4)` = 128: `csrc/jit_kernels/impls/sm100_tf32_hc_prenorm_gemm.hpp:32-41`; a swizzled
        -- box's inner dimension the swizzle's bytes in elements, `runtime_utils.hpp:130-131`)
        { tensor := input.a[m, k]
          var    := tensor_map_a
          box    := (128 / 2, BLOCK_M)
          extent := (K, M)
          swizzle := 128
          layout := m * tensor_map_a.stride[1] + k },
        { tensor := input.b[n, k]
          var    := tensor_map_b
          box    := (128 / 4, BLOCK_N)
          extent := (K, N)
          swizzle := 128
          layout := n * tensor_map_b.stride[1] + k },
        { tensor := input.kSplit.cu[s]
          var    := (if (s * ((SHAPE_K + BLOCK_K - 1) / BLOCK_K / kNumSplits)
                         + (if s < (SHAPE_K + BLOCK_K - 1) / BLOCK_K % kNumSplits then s
                            else (SHAPE_K + BLOCK_K - 1) / BLOCK_K % kNumSplits)) * BLOCK_K
                        < SHAPE_K then
                       (s * ((SHAPE_K + BLOCK_K - 1) / BLOCK_K / kNumSplits)
                         + (if s < (SHAPE_K + BLOCK_K - 1) / BLOCK_K % kNumSplits then s
                            else (SHAPE_K + BLOCK_K - 1) / BLOCK_K % kNumSplits)) * BLOCK_K
                     else SHAPE_K) },
        { tensor := M
          var    := shape_m },
        { tensor := N
          var    := SHAPE_N },
        { tensor := K
          var    := SHAPE_K },
        { tensor := S
          var    := kNumSplits },
        { grid := (kNumSplits * ((shape_m + BLOCK_M - 1) / BLOCK_M), 1, 1) },
        { block := (kNumMMAThreads + kNumCastAndReduceThreads, 1, 1) } ]

      -- tolerance: the componentwise GEMM criterion `|D - exact| ≤ √EPS · scale` (reference BLAS's
      -- `dblat3`, `DMMCH`; Higham §3.5):
      -- - `d` (TF32 tcgen05.mma into fp32): EPS = 2^(1-11) = 2^-10, √EPS = 2^-5 = 0.03125 (31/1000 rounded down),
      --   floor 1 / 2^119 (covering K ≤ 4096 TF32 input-truncation subnormal floor).
      -- - `sqr_sum` (fp32 `.ftz` sum of squares): EPS = 2^(1-24) = 2^-23, √EPS = 3.4527e-4 (345/1000000 rounded down),
      --   floor 1 / 2^109 (≈ 1.54e-33, covering K ≤ 4096 `.ftz` input/output flush-to-zero floor).
      -- DeepGEMM's own test checks `calc_diff < 1e-8` (tests/test_hyperconnection.py:38), which no elementwise bound implies.
      -- `d`'s map: of one split 2-D (`make_tma_cd_desc(d, m, n, block_m, block_n, …)`), else 3-D
      -- (`make_tma_3d_desc(d, n, m, num_splits, block_n, block_m, 1, …)`), its box `(kSwizzleCDMode / 4, BLOCK_M, 1)`
      -- over `(N, M, S)` either way (the 2-D map the 3-D of one split), swizzled by `kSwizzleCDMode` bytes
      -- (`get_swizzle_mode(BLOCK_N, 4)`: 64 for `BLOCK_N = 16`, 128 for `BLOCK_N = 32`,
      -- `csrc/jit_kernels/impls/sm100_tf32_hc_prenorm_gemm.hpp:31,42-50`)
      outputs := [
        { tensor    := output.d[s, m, n]
          tolerance := (.scaled (31 / 1000) (1 / 2 ^ 119))
          scale     := (hcPrenormGemm (HcPrenormIn.abs input)).d[s, m, n]
          var       := tensor_map_d
          box       := (kSwizzleCDMode / 4, BLOCK_M, 1)
          extent    := (N, M, S)
          swizzle   := kSwizzleCDMode
          layout    := (if kNumSplits = 1 then m * tensor_map_d.stride[1] + n
                        else n + m * tensor_map_d.stride[1] + s * tensor_map_d.stride[2]) },
        { tensor    := output.sqr_sum[s, m]
          tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 109))
          scale     := (hcPrenormGemm input).sqr_sum[s, m]
          var       := sqr_sum
          layout    := s * shape_m + m } ] }

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_tf32_hc_prenorm_gemm
