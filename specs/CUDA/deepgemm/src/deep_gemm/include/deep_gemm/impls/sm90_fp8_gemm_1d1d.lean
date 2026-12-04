import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_gemm_1d1d.cuh`
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d

open Spec common.types Numerics

variable {𝕜 : Type} [Field 𝕜]

/-! ## The kernel's operands

`a` and `b` as the kernel takes them, e4m3 codes, and their fp32 scales, one per row and block of 128
along `K` (the scaling blocks the kernel's `BLOCK_K`, `DG_STATIC_ASSERT(BLOCK_K == 128)`, `:53`), as
the host takes them (`fp8_gemm_nt((a, sfa), (b, sfb), d, c)` with `gran_n == 1`,
`csrc/apis/gemm.hpp:121`); their rows aligned to 4 as the host stores them (`get_tma_aligned_size`),
the rows past `M` or `N` read by the kernel's TMA and scaling none of `a`'s or `b`'s; a k-grouped
GEMM's blocks counted over all groups (`sum_sf_k`, each group's `K` a multiple of 128,
`csrc/jit_kernels/impls/sm90_fp8_gemm_1d1d.hpp:162-166`). The GEMM is over each code times its
scale (`Fp8In.dequant`). -/

/-- The kernel's operands: `GemmIn`'s, `a` and `b` their e4m3 codes, and their scales. -/
structure Fp8In (𝕜 : Type) (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType) where
  codes : GemmIn 𝕜 M N K G Ks t
  sfa : Tensor 𝕜 [(M + 3) / 4 * 4, (K + 127) / 128]
  sfb : Tensor 𝕜 [(N + 3) / 4 * 4, (K + 127) / 128]

section
variable {M N K G : ℕ} {Ks : Fin G → ℕ}

/-- The operands the GEMM multiplies: each code times its scale. -/
def Fp8In.dequant : (t : GemmType) → Fp8In 𝕜 M N K G Ks t → GemmIn 𝕜 M N K G Ks t
  | .normal, x =>
    { a := fun m k => x.codes.a[m, k] * Tensor.getAtOr(x.sfa, [(m : ℕ), (k : ℕ) / 128], 0)
      b := fun n k => x.codes.b[n, k] * Tensor.getAtOr(x.sfb, [(n : ℕ), (k : ℕ) / 128], 0) }
  | .kGroupedContiguous, x =>
    { a := fun g k m => x.codes.a[g, k, m] *
        Tensor.getAtOr(x.sfa, [(m : ℕ), (kStart Ks g + (k : ℕ)) / 128], 0)
      b := fun g k n => x.codes.b[g, k, n] *
        Tensor.getAtOr(x.sfb, [(n : ℕ), (kStart Ks g + (k : ℕ)) / 128], 0) }
  | .mGroupedContiguous, x => x.codes
  | .mGroupedMasked, x => x.codes
  | .batched, x => x.codes

end

/-! ## `sm90_fp8_gemm_1d1d_impl` (`:38`)

`gemm` for normal and k-grouped GEMMs (`t`), always accumulating into an fp32 `D`. -/

section
variable (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)

local notation "In" => Fp8In 𝕜 M N K G Ks t
local notation "State" => Tensor 𝕜 [t.dGroups G, M, N]

@[kernel "deep_gemm::sm90_fp8_gemm_1d1d_impl"]
def sm90_fp8_gemm_1d1d_impl_spec [LinearOrder 𝕜] : KernelSpec In Unit State where
  -- a, b: `torch.randn`, cast to fp8 with each block's scale its amax over 448, so within the amax
  -- (DeepGEMM tests/generators.py:357-358, :387-388, :450-451, :585-586); d: `torch.randn(…) * 32`
  -- (:359, :578)
  Pre (state : State) (input : In) : Prop :=
    (t = .normal ∨ t = .kGroupedContiguous) ∧ GemmIn.Valid(t, input.codes) ∧
    GemmIn.Within(sigmaRange, t, Fp8In.dequant(t, input)) ∧
    (∀ g m n, |state g m n| ≤ 32 * sigmaRange) ∧
    GemmIn.Within(448, t, input.codes) ∧
    (∀ m k, |input.sfa m k| ≤ sigmaRange / 448) ∧
    (∀ n k, |input.sfb n k| ≤ sigmaRange / 448)
  -- the state after the launch: `d` (the host's copy of `c`, `csrc/apis/gemm.hpp:50-51`) plus A @ Bᵀ
  f_machine (state : State) (input : In) : State := state + gemm(t, Fp8In.dequant(t, input))
  -- the kernel's own arguments: the codes, their scales and `D` moved by TMA, their strides their
  -- descriptors' in elements (dimension 0 the contiguous one), a k-grouped `D`'s groups following
  -- each other in its outer dimension (`g * M + m`); the scales MN-major, their rows `M` or `N`
  -- aligned to 4 (`get_tma_aligned_size`); a k-grouped `a`'s group `g` a K-major block `[M, Ks g]`
  -- after the groups before it, through a descriptor the kernel points there
  -- (`sm90_fp8_gemm_1d1d.cuh:198`), its scales' blocks counted over all groups (`:225`), `Ks` the
  -- host's `ks` (`grouped_layout`, `scheduler/gemm.cuh:80`), each a multiple of 128
  -- (`csrc/jit_kernels/impls/sm90_fp8_gemm_1d1d.hpp:165`), `b` likewise. Each map as the host builds
  -- it (`csrc/jit_kernels/impls/sm90_fp8_gemm_1d1d.hpp:105-120,188-204`): `a`'s and `b`'s boxes
  -- `BLOCK_K` (the swizzle's bytes of e4m3 elements, `swizzle_a_mode == block_k`) by `BLOCK_M` or
  -- `BLOCK_N`; the scales' `BLOCK_M` or `BLOCK_N` of one block (`make_tma_sf_desc`,
  -- `runtime_utils.hpp:384`); `D`'s `BLOCK_N` fp32 elements by 64 rows, unswizzled (one warpgroup's
  -- store, `heuristics/sm90.hpp:128`; no swizzle for fp32 outputs, `:138`). CTAs of
  -- `num_tma_threads + num_math_threads` threads (`csrc/jit_kernels/heuristics/sm90.hpp:196`)
  Layout := match t with
    | .normal => with (tensor_map_a_base, tensor_map_b_base, tensor_map_sfa, tensor_map_sfb,
                       tensor_map_cd, kGemmType, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n,
                       shape_k, kNumGroups, kNumSMs, BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleAMode,
                       kSwizzleBMode, kNumTMAThreads, kNumMathThreads)
      { inputs := [
          { tensor := input.codes.a[m, k]
            var    := tensor_map_a_base
            box    := (if kSwizzleAMode then kSwizzleAMode else BLOCK_K, BLOCK_M)
            extent := (K, M)
            swizzle := kSwizzleAMode
            layout := m * tensor_map_a_base.stride[1] + k },
          { tensor := input.sfa[m, kb]
            var    := tensor_map_sfa
            box    := (BLOCK_M, 1)
            extent := ((M + 3) / 4 * 4, (K + BLOCK_K - 1) / BLOCK_K)
            swizzle := 0
            layout := m + kb * tensor_map_sfa.stride[1] },
          { tensor := input.codes.b[n, k]
            var    := tensor_map_b_base
            box    := (if kSwizzleBMode then kSwizzleBMode else BLOCK_K, BLOCK_N)
            extent := (K, N)
            swizzle := kSwizzleBMode
            layout := n * tensor_map_b_base.stride[1] + k },
          { tensor := input.sfb[n, kb]
            var    := tensor_map_sfb
            box    := (BLOCK_N, 1)
            extent := ((N + 3) / 4 * 4, (K + BLOCK_K - 1) / BLOCK_K)
            swizzle := 0
            layout := n + kb * tensor_map_sfb.stride[1] },
          { tensor := state[g, m, n]
            var    := tensor_map_cd
            box    := (BLOCK_N, 64)
            extent := (N, M)
            swizzle := 0
            layout := m * tensor_map_cd.stride[1] + n },
          { tensor := t.code
            var    := kGemmType },
          { tensor := M
            var    := (if SHAPE_M then SHAPE_M else shape_m) },
          { tensor := N
            var    := (if SHAPE_N then SHAPE_N else shape_n) },
          { tensor := K
            var    := (if SHAPE_K then SHAPE_K else shape_k) },
          { tensor := G
            var    := kNumGroups },
          { grid := (kNumSMs, 1, 1) },
          { block := (kNumTMAThreads + kNumMathThreads, 1, 1) },
          -- rows, columns and a reduction: the host returns before launching at `m == 0 or n == 0`
          -- and at `k == 0` (`early_return`, from `fp8_fp4_gemm_nt`, `csrc/apis/gemm.hpp:20,40,109`),
          -- the sizes `int`s (`static_cast<int>`, `csrc/utils/layout.hpp:53`)
          { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                     shape_k < 2147483648 } ]

        -- tolerance: fp8 × fp8 (Hopper QGMMA FDA-13 + E8M13 truncation, DeepGEMM tests/test_fp8_fp4.py:55)
        outputs := [
          { tensor    := state[g, m, n]
            tolerance := (.scaled (2 / 100) (2 / 1000))
            scale     := (|old(state)| + gemm(.normal, GemmIn.abs(.normal, Fp8In.dequant(.normal, input))))[g, m, n]
            var       := tensor_map_cd
            layout    := m * tensor_map_cd.stride[1] + n } ] }
    | .kGroupedContiguous => with (gmem_a_ptr, gmem_b_ptr, grouped_layout, tensor_map_sfa,
                                   tensor_map_sfb, tensor_map_cd, kGemmType, SHAPE_M, SHAPE_N,
                                   SHAPE_K, shape_m, shape_n, shape_k, kNumGroups, kNumSMs, BLOCK_M,
                                   BLOCK_N, BLOCK_K, kNumTMAThreads, kNumMathThreads)
      { inputs := [
          { tensor := input.codes.a[g, k, m]
            var    := gmem_a_ptr
            layout := kStart Ks g * (if SHAPE_M then SHAPE_M else shape_m) + m * Ks g + k },
          { tensor := input.sfa[m, kb]
            var    := tensor_map_sfa
            box    := (BLOCK_M, 1)
            extent := ((M + 3) / 4 * 4, (K + BLOCK_K - 1) / BLOCK_K)
            swizzle := 0
            layout := m + kb * tensor_map_sfa.stride[1] },
          { tensor := input.codes.b[g, k, n]
            var    := gmem_b_ptr
            layout := kStart Ks g * (if SHAPE_N then SHAPE_N else shape_n) + n * Ks g + k },
          { tensor := input.sfb[n, kb]
            var    := tensor_map_sfb
            box    := (BLOCK_N, 1)
            extent := ((N + 3) / 4 * 4, (K + BLOCK_K - 1) / BLOCK_K)
            swizzle := 0
            layout := n + kb * tensor_map_sfb.stride[1] },
          { tensor := Ks[g]
            var    := grouped_layout[g] },
          { holds := ∀ g : Fin G, grouped_layout[(g : Layout.Expr)] % BLOCK_K = 0 },
          { tensor := state[g, m, n]
            var    := tensor_map_cd
            box    := (BLOCK_N, 64)
            extent := (N, M * G)
            swizzle := 0
            layout := (g * M + m) * tensor_map_cd.stride[1] + n },
          { tensor := t.code
            var    := kGemmType },
          { tensor := M
            var    := (if SHAPE_M then SHAPE_M else shape_m) },
          { tensor := N
            var    := (if SHAPE_N then SHAPE_N else shape_n) },
          { tensor := K
            var    := (if SHAPE_K then SHAPE_K else shape_k) },
          { tensor := G
            var    := kNumGroups },
          { grid := (kNumSMs, 1, 1) },
          { block := (kNumTMAThreads + kNumMathThreads, 1, 1) } ]

        outputs := [
          { tensor    := state[g, m, n]
            tolerance := (.scaled (2 / 100) (2 / 1000))
            scale     := (|old(state)| + gemm(.kGroupedContiguous, GemmIn.abs(.kGroupedContiguous, Fp8In.dequant(.kGroupedContiguous, input))))[g, m, n]
            var       := tensor_map_cd
            layout    := (g * M + m) * tensor_map_cd.stride[1] + n } ] }
    | _ => none

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d1d
