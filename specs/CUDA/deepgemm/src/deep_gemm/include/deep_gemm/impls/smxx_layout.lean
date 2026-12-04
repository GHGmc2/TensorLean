import Spec

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/smxx_layout.cuh`

Scaling factors moved into the storage formats the GEMMs read (`transform_sf_into_required_layout`):
transposed to a TMA-aligned MN-major order, and fp32 scales packed four to an `int32` as `ue8m0`
exponents (`G` groups, `MN` rows, `SFK` scales per row). Each kernel leaves the scales' values
unchanged: a packed scale must be a power of two, whose exponent is all an `ue8m0` code holds.
-/

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜]

/-- `ue8m0` holds the scale exactly: a normal power of two. -/
def IsUE8M0 (s : 𝕜) : Prop := ∃ k : ℤ, -126 ≤ k ∧ k ≤ 127 ∧ s = 2 ^ k

/-! ## `transpose_fp32` (`:12`) -/

structure transpose_fp32_In (𝕜 : Type) (G MN SFK : ℕ) where
  sf : Tensor 𝕜 [G, MN, SFK]

structure transpose_fp32_Out (𝕜 : Type) (G MN SFK : ℕ) where
  out : Tensor 𝕜 [G, MN, SFK]

section
variable (G MN SFK : ℕ)

local notation "In" => transpose_fp32_In 𝕜 G MN SFK
local notation "Out" => transpose_fp32_Out 𝕜 G MN SFK

@[kernel "deep_gemm::transpose_fp32"]
def transpose_fp32_spec [LinearOrder 𝕜] : KernelSpec In Out where
  -- sf: `clamp(amax, 1e-4) / 448` of `torch.randn` rows, rounded up to a power of 2 with ue8m0
  -- (DeepGEMM deep_gemm/utils/math.py:35-37, tests/test_layout.py:48-49), at most doubled by it
  Pre _ (input : In) : Prop :=
    ∀ g m k, 1e-4 / 448 ≤ input.sf g m k ∧ input.sf g m k ≤ 2 * sigmaRange / 448
  f_math _ (input : In) : Out := { out := input.sf }
  -- launched on `(cdiv(mn, block_mn) * cdiv(sf_k, block_sf_k), num_sf_batches)` CTAs of
  -- `num_threads` threads (`csrc/jit_kernels/impls/smxx_layout.hpp:98`); the scales a row are the
  -- template's `SF_K`
  Layout := with (sf, out, mn, SF_K, BLOCK_MN, BLOCK_SF_K, kNumThreads)
    { inputs := [
        { tensor := input.sf[g, m, k]
          var    := sf
          layout := (g * mn + m) * SF_K + k },
        { tensor := MN
          var    := mn },
        { tensor := SFK
          var    := SF_K },
        -- `mn` below `2^31`: the host takes the sizes as `int`s (`static_cast<int>`,
        -- `csrc/utils/layout.hpp:53`, in `preprocess_sf`), a larger one negative, which `out`'s
        -- `torch::empty_strided` refuses (`csrc/jit_kernels/impls/smxx_layout.hpp:67`)
        { holds := mn < 2147483648 },
        { grid := ((mn + BLOCK_MN - 1) / BLOCK_MN * ((SF_K + BLOCK_SF_K - 1) / BLOCK_SF_K), G, 1) },
        { block := (kNumThreads, 1, 1) } ]

      outputs := [
        { tensor := output.out[g, m, k]
          var    := out
          layout := (g * SF_K + k) * ((mn + 3) / 4 * 4) + m } ] }

end

/-! ## `transpose_and_pack_fp32_into_ue8m0` (`:78`)

The scales of the rows of each group (with a psum layout, the gaps between groups are storage). -/

structure transpose_and_pack_fp32_into_ue8m0_In (𝕜 : Type) (G MN SFK : ℕ) where
  sf : Tensor 𝕜 [G, MN, SFK]

structure transpose_and_pack_fp32_into_ue8m0_Out (𝕜 : Type) (G MN SFK : ℕ) where
  out : Tensor 𝕜 [G, MN, SFK]

section
variable (G MN SFK : ℕ)

local notation "In" => transpose_and_pack_fp32_into_ue8m0_In 𝕜 G MN SFK
local notation "Out" => transpose_and_pack_fp32_into_ue8m0_Out 𝕜 G MN SFK

@[kernel "deep_gemm::transpose_and_pack_fp32_into_ue8m0"]
def transpose_and_pack_fp32_into_ue8m0_spec [LinearOrder 𝕜] : KernelSpec In Out where
  -- the groups' scales in whole 128-bit pieces (the host takes the PyTorch path otherwise, `:152`)
  -- sf: ue8m0 values, `2 ^ k` with `-126 ≤ k ≤ 127`
  Pre _ (input : In) : Prop :=
    (∀ g m k, IsUE8M0(input.sf[g, m, k]) ∧ (MN * SFK % 4 = 0 ∨ G = 1)) ∧
    ∀ g m k, 2 ^ (-126 : ℤ) ≤ input.sf g m k ∧ input.sf g m k ≤ 2 ^ (127 : ℤ)
  f_math _ (input : In) : Out := { out := input.sf }
  -- launched on `(cdiv(mn, block_mn) * cdiv(sf_k, block_sf_k), num_sf_batches)` CTAs of
  -- `num_threads` threads (`csrc/jit_kernels/impls/smxx_layout.hpp:179`), without a psum layout;
  -- the scales a row `SFK` are the template's (`SF_K`); `out` holds the `ue8m0` codes packed four
  -- to a `uint32` along `K`, a group's `cdiv(SF_K, 4)` packed rows of `align(mn, 4)` words (`:137`)
  Layout := with (sf, out, mn, SF_K, BLOCK_MN, BLOCK_SF_K, kNumThreads)
    { inputs := [
        { tensor := input.sf[g, m, k]
          var    := sf
          layout := (g * mn + m) * SFK + k },
        { tensor := MN
          var    := mn },
        { tensor := SFK
          var    := SF_K },
        -- each block's scales loaded 128 bits at a time; `mn` below `2^31`: the host takes the sizes
        -- as `int`s (`static_cast<int>`, `csrc/utils/layout.hpp:53`, in `preprocess_sf`), a larger
        -- one negative, which `out`'s `torch::empty_strided` refuses (`smxx_layout.hpp:137`)
        { holds := sf % 16 = 0 ∧ mn < 2147483648 },
        { grid := ((mn + BLOCK_MN - 1) / BLOCK_MN * ((SF_K + BLOCK_SF_K - 1) / BLOCK_SF_K), G, 1) },
        { block := (kNumThreads, 1, 1) } ]

      outputs := [
        { tensor := output.out[g, m, k]
          var    := (2 ^ (out[(g * ((SF_K + 3) / 4) + k / 4) * ((mn + 3) / 4 * 4) + m]
                          / 256 ^ (k % 4 : Layout.Expr) % 256 - 127)) } ] }

end

/-! ## `pack_fp32_into_ue8m0` (`:195`)

MN-major scales packed along `K`, each group of a k-grouped GEMM from a new packed row (the padding
is storage). -/

structure pack_fp32_into_ue8m0_In (𝕜 : Type) (SFK MN : ℕ) where
  sf : Tensor 𝕜 [SFK, MN]

structure pack_fp32_into_ue8m0_Out (𝕜 : Type) (SFK MN : ℕ) where
  out : Tensor 𝕜 [SFK, MN]

section
variable (SFK MN : ℕ)

local notation "In" => pack_fp32_into_ue8m0_In 𝕜 SFK MN
local notation "Out" => pack_fp32_into_ue8m0_Out 𝕜 SFK MN

@[kernel "deep_gemm::pack_fp32_into_ue8m0"]
def pack_fp32_into_ue8m0_spec [LinearOrder 𝕜] : KernelSpec In Out where
  -- sf: ue8m0 values, `2 ^ k` with `-126 ≤ k ≤ 127`
  Pre _ (input : In) : Prop :=
    MN % 4 = 0 ∧ (∀ k m, IsUE8M0(input.sf[k, m])) ∧
    ∀ k m, 2 ^ (-126 : ℤ) ≤ input.sf k m ∧ input.sf k m ≤ 2 ^ (127 : ℤ)
  f_math _ (input : In) : Out := { out := input.sf }
  -- launched on `(cdiv(mn, block_mn), cdiv(packed_sf_k, block_packed_sf_k))` CTAs of `num_threads`
  -- threads (`csrc/jit_kernels/impls/smxx_layout.hpp:210`), one group without a psum layout; `out`
  -- holds the `ue8m0` codes packed four to a `uint32` along `K`, `packed_sf_k` rows of `mn` words
  Layout := with (sf, out, mn, sf_k, packed_sf_k, BLOCK_MN, BLOCK_PACKED_SF_K, kNumThreads)
    { inputs := [
        { tensor := input.sf[k, m]
          var    := sf
          layout := k * mn + m },
        { tensor := SFK
          var    := sf_k },
        { tensor := MN
          var    := mn },
        { holds := packed_sf_k = (sf_k + 3) / 4 },
        -- four scales of a row loaded, and their packed words stored, 128 bits at a time; `mn` and
        -- `sf_k` below `2^31`: the host takes the sizes as `int`s (`static_cast<int>`,
        -- `csrc/utils/layout.hpp:53`, in `preprocess_sf`), a larger one negative, which `out`'s
        -- `torch::empty_strided` refuses (`smxx_layout.hpp:137`)
        { holds := sf % 16 = 0 ∧ out % 16 = 0 ∧ mn < 2147483648 ∧ sf_k < 2147483648 },
        { grid := ((mn + BLOCK_MN - 1) / BLOCK_MN,
                   (packed_sf_k + BLOCK_PACKED_SF_K - 1) / BLOCK_PACKED_SF_K, 1) },
        { block := (kNumThreads, 1, 1) } ]

      outputs := [
        { tensor := output.out[k, m]
          var    := (2 ^ (out[k / 4 * mn + m] / 256 ^ (k % 4 : Layout.Expr) % 256 - 127)) } ] }

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout
