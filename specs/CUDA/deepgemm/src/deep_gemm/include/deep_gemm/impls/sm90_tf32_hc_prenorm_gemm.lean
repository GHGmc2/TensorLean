import Spec

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_tf32_hc_prenorm_gemm.cuh`

`tf32_hc_prenorm_gemm` (HyperConnection): `D = A @ B.T` with the sum of squares of each row of `A`
(for the RMS norm that follows), each over the `K` range of a split (`S = num_splits`; one split
without it):

```
d[s] = a[:, slice s] @ b[:, slice s].T
sqr_sum[s] = (a[:, slice s] ** 2).sum(-1)
```

The product is computed in tf32; precision casts are not rounded.
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_tf32_hc_prenorm_gemm

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜]

structure HcPrenormIn (𝕜 : Type) (M N K S : ℕ) where
  /-- bf16 -/
  a : Tensor 𝕜 [M, K]
  /-- fp32 -/
  b : Tensor 𝕜 [N, K]
  /-- the `K` range of each split: blocks of `BLOCK_K` dealt out in order, the first
  `num_k_blocks % num_splits` splits taking one more -/
  kSplit : Tensor.Varlen S K

structure HcPrenormOut (𝕜 : Type) (M N S : ℕ) where
  d : Tensor 𝕜 [S, M, N]
  sqr_sum : Tensor 𝕜 [S, M]

/-- The splits cover `[0, K)`. -/
def HcPrenormIn.Valid {M N K S : ℕ} (args : HcPrenormIn 𝕜 M N K S) : Prop :=
  0 < S ∧ args.kSplit.cu[0] = 0 ∧ args.kSplit.cu[Fin.last S] = K

/-- `args` with each entry of `a` and `b` replaced by its absolute value (for `scale`). -/
def HcPrenormIn.abs [LinearOrder 𝕜] {M N K S : ℕ} (args : HcPrenormIn 𝕜 M N K S) :
    HcPrenormIn 𝕜 M N K S :=
  { args with a := |args.a|, b := |args.b| }

/-- The outputs, as above. -/
def hcPrenormGemm {M N K S : ℕ} (args : HcPrenormIn 𝕜 M N K S) : HcPrenormOut 𝕜 M N S :=
  let { a, b, kSplit } := args
  { d := fun s => (kSplit.get(aᵀ, s))ᵀ @ kSplit.get(bᵀ, s)
    sqr_sum := fun s => Tensor.sum(((kSplit.get(aᵀ, s))ᵀ) ^ 2) }

/-! ## `sm90_tf32_hc_prenorm_gemm_impl` (`:41`)

`hcPrenormGemm` with `N ≤ 32` a multiple of 8. -/

section
variable (M N K S : ℕ)

local notation "In" => HcPrenormIn 𝕜 M N K S
local notation "Out" => HcPrenormOut 𝕜 M N S

@[kernel "deep_gemm::sm90_tf32_hc_prenorm_gemm_impl"]
def sm90_tf32_hc_prenorm_gemm_impl_spec [LinearOrder 𝕜] : KernelSpec In Out where
  -- a (bf16), b (fp32): `torch.randn` (DeepGEMM tests/test_hyperconnection.py:24-25)
  Pre _ (input : In) : Prop :=
    HcPrenormIn.Valid(input) ∧ N ≤ 32 ∧ N % 8 = 0 ∧
    (∀ m k, |input.a m k| ≤ sigmaRange) ∧
    ∀ n k, |input.b n k| ≤ sigmaRange
  f_math _ (input : In) : Out := hcPrenormGemm input
  -- the kernel's own arguments: `a`, `b` and `d` moved by TMA, their strides their descriptors'
  -- in elements (dimension 0 the contiguous one: `a` and `b` K-major); `d` is 2-D with one split
  -- (`kNumSplits`), its splits a third dimension otherwise; the splits' ranges follow from
  -- `kNumSplits`: split `s` from block `s * (KB / kNumSplits) + min(s, KB % kNumSplits)` of the
  -- `KB = cdiv(SHAPE_K, BLOCK_K)`; launched on `(num_splits * cdiv(m, block_m),)`
  -- (`csrc/jit_kernels/impls/sm90_tf32_hc_prenorm_gemm.hpp:109`)
  -- CTAs of `num_math_threads + num_tma_threads` threads
  -- (`csrc/jit_kernels/impls/sm90_tf32_hc_prenorm_gemm.hpp:110`)
  -- the maps' boxes: `a`'s `(block_k, block_m)`, `b`'s `(block_k, block_n)`, `d`'s `(block_n, block_m)`, a swizzled
  -- box's inner dimension the swizzle's bytes in elements (`make_tma_2d_desc`,
  -- `csrc/jit_kernels/impls/runtime_utils.hpp`); `a`'s and `b`'s swizzle `get_swizzle_mode(block_k, elem)`, 128 with
  -- `block_k` 64 (`csrc/jit_kernels/impls/sm90_tf32_hc_prenorm_gemm.hpp:22, 34-43`,
  -- `csrc/jit_kernels/heuristics/utils.hpp:22`), `d`'s the kernel's `kSwizzleCDMode` (`:33, 44-47`); `d`'s box as
  -- its 2-D map's, with one split (with more, its map is 3-D, `make_tma_3d_desc`, `:48-52`: not stated here)
  Layout := with (kNumSplits, shape_m, SHAPE_N, SHAPE_K, BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleCDMode, tensor_map_a,
                  tensor_map_b, tensor_map_d, sqr_sum, kNumMathThreads, kNumTMAThreads)
    { inputs := [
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
        { block := (kNumMathThreads + kNumTMAThreads, 1, 1) } ]

      -- tolerance: the componentwise GEMM criterion `|D - exact| ≤ √EPS · scale` (reference BLAS's
      -- `dblat3`, `DMMCH`; Higham §3.5):
      -- - `d` (TF32 WGMMA into fp32): EPS = 2^(1-11) = 2^-10, √EPS = 2^-5 = 0.03125 (31/1000 rounded down),
      --   floor 1 / 2^119 (covering K ≤ 4096 TF32 input-truncation subnormal floor).
      -- - `sqr_sum` (fp32 `.ftz` sum of squares): EPS = 2^(1-24) = 2^-23, √EPS = 3.4527e-4 (345/1000000 rounded down),
      --   floor 1 / 2^109 (≈ 1.54e-33, covering K ≤ 4096 `.ftz` input/output flush-to-zero floor).
      -- DeepGEMM's own test checks `calc_diff < 1e-8` (tests/test_hyperconnection.py:38), which no elementwise bound implies.
      outputs := [
        { tensor    := output.d[s, m, n]
          tolerance := (.scaled (31 / 1000) (1 / 2 ^ 119))
          scale     := (hcPrenormGemm (HcPrenormIn.abs input)).d[s, m, n]
          var       := tensor_map_d
          box       := (kSwizzleCDMode / 4, BLOCK_M)
          extent    := (N, M)
          swizzle   := kSwizzleCDMode
          layout    := (if kNumSplits = 1 then m * tensor_map_d.stride[1] + n
                        else n + m * tensor_map_d.stride[1] + s * tensor_map_d.stride[2]) },
        { tensor    := output.sqr_sum[s, m]
          tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 109))
          scale     := (hcPrenormGemm input).sqr_sum[s, m]
          var       := sqr_sum
          layout    := s * shape_m + m } ] }

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_tf32_hc_prenorm_gemm
