import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_gemm_1d2d.cuh`
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d

open Spec common.types Numerics

variable {𝕜 : Type} [Field 𝕜]

/-! ## The kernel's operands

`a` and `b` as the kernel takes them, e4m3 codes, and their fp32 scales: `sfa` one per row and block
of 128 along `K`, `sfb` one per block of 128 × 128 (the scaling blocks the kernel's `BLOCK_K`,
`DG_STATIC_ASSERT(BLOCK_K == 128)`, `:56`), as the host takes them (`fp8_gemm_nt((a, sfa), (b, sfb),
d)`); `sfa`'s rows `M` aligned to 4 as the host stores them (`get_tma_aligned_size`), the rows past
`M` read by the kernel's TMA and scaling none of `a`'s. The GEMM is over each code times its scale
(`Fp8In.dequant`). -/

/-- The groups of `b` and `sfb`: one for a normal GEMM, `G` otherwise. -/
abbrev sfbGroups (G : ℕ) : GemmType → ℕ
  | .normal => 1
  | _ => G

/-- The kernel's operands: `GemmIn`'s, `a` and `b` their e4m3 codes, and their scales. -/
structure Fp8In (𝕜 : Type) (M N K G : ℕ) (t : GemmType) where
  codes : GemmIn 𝕜 M N K G (fun _ => 0) t
  sfa : Tensor 𝕜 [t.dGroups G, (M + 3) / 4 * 4, (K + 127) / 128]
  sfb : Tensor 𝕜 [sfbGroups G t, (N + 127) / 128, (K + 127) / 128]

section
variable {M N K G : ℕ}

/-- The operands the GEMM multiplies: each code times its scale. -/
def Fp8In.dequant : (t : GemmType) → Fp8In 𝕜 M N K G t → GemmIn 𝕜 M N K G (fun _ => 0) t
  | .normal, x =>
    { a := fun m k => x.codes.a[m, k] * Tensor.getAtOr(x.sfa[(0 : Fin 1)], [(m : ℕ), (k : ℕ) / 128], 0)
      b := fun n k => x.codes.b[n, k] * Tensor.getAtOr(x.sfb[(0 : Fin 1)], [(n : ℕ) / 128, (k : ℕ) / 128], 0) }
  | .mGroupedContiguous, x =>
    { x.codes with
      a := fun m k => x.codes.a[m, k] * Tensor.getAtOr(x.sfa[(0 : Fin 1)], [(m : ℕ), (k : ℕ) / 128], 0)
      b := fun g n k => x.codes.b[g, n, k] * Tensor.getAtOr(x.sfb[g], [(n : ℕ) / 128, (k : ℕ) / 128], 0) }
  | .mGroupedMasked, x =>
    { x.codes with
      a := fun g m k => x.codes.a[g, m, k] * Tensor.getAtOr(x.sfa[g], [(m : ℕ), (k : ℕ) / 128], 0)
      b := fun g n k => x.codes.b[g, n, k] * Tensor.getAtOr(x.sfb[g], [(n : ℕ) / 128, (k : ℕ) / 128], 0) }
  | .kGroupedContiguous, x => x.codes
  | .batched, x =>
    { a := fun g m k => x.codes.a[g, m, k] * Tensor.getAtOr(x.sfa[g], [(m : ℕ), (k : ℕ) / 128], 0)
      b := fun g n k => x.codes.b[g, n, k] * Tensor.getAtOr(x.sfb[g], [(n : ℕ) / 128, (k : ℕ) / 128], 0) }

end

/-! ## `sm90_fp8_gemm_1d2d_impl` (`:47`)

`gemm` for normal, m-grouped and batched GEMMs (`t`), into a bf16 `D` without accumulation. -/

section
variable (t : GemmType) (M N K G : ℕ)

-- no k-grouped GEMM (`Pre`), so no groups' `K`
local notation "In" => Fp8In 𝕜 M N K G t
local notation "State" => Tensor 𝕜 [t.dGroups G, M, N]

@[kernel "deep_gemm::sm90_fp8_gemm_1d2d_impl"]
def sm90_fp8_gemm_1d2d_impl_spec [LinearOrder 𝕜] : KernelSpec In Unit State where
  -- a, b: `torch.randn`, cast to fp8 with each block's scale its amax over 448, so within the amax
  -- (DeepGEMM tests/generators.py:357-358, :387-388, :450-451, :585-586)
  Pre (_ : State) (input : In) : Prop :=
    t ≠ .kGroupedContiguous ∧ GemmIn.Valid(t, input.codes) ∧
      GemmIn.Within(sigmaRange, t, Fp8In.dequant(t, input)) ∧
      GemmIn.Within(448, t, input.codes) ∧
      (∀ g m k, |input.sfa g m k| ≤ sigmaRange / 448) ∧
      (∀ g n k, |input.sfb g n k| ≤ sigmaRange / 448)
  -- the state after the launch: `D` with `A @ Bᵀ` at the entries the kernel writes
  f_machine (d : State) (input : In) : State :=
    stored(t, Fp8In.dequant(t, input), gemm(t, Fp8In.dequant(t, input)), d)
  -- the kernel's own arguments: `a`, `b` and `D` moved by TMA, their strides their descriptors' in
  -- elements (dimension 0 the contiguous one), a masked GEMM's groups following each other in their
  -- outer dimension (`g * M + m`), a batched one's in a third; `grouped_layout` is the m-grouped
  -- GEMMs' groups of each row or rows of each group (`masked_m`), their blocks of `BLOCK_M` rows the
  -- kernel's; `sfa` MN-major by TMA, its `M` aligned to 4 (`get_tma_aligned_size`), a masked or
  -- batched GEMM's groups following each other along `K`; `sfb` a group's `cdiv(N, 128) ×
  -- cdiv(K, 128)` after the last, K-major unless `kMajorSFB`. Each map as the host builds it
  -- (`csrc/jit_kernels/impls/sm90_fp8_gemm_1d2d.hpp:101-117,174-194,241-261,306-331`): `a`'s and
  -- `b`'s boxes `BLOCK_K` (the swizzle's bytes of e4m3 elements, `swizzle_a_mode == block_k`) by
  -- `BLOCK_M` or `BLOCK_N`, `D`'s the swizzle's bf16 elements by `BLOCK_M` (`store_block_m`,
  -- `heuristics/sm90.hpp:129`), `sfa`'s `BLOCK_M` scales of one block (`make_tma_sf_desc`,
  -- `runtime_utils.hpp:384`); a batched GEMM's maps of three dimensions, a box of one group.
  -- CTAs of `num_tma_threads + num_math_threads` threads (`csrc/jit_kernels/heuristics/sm90.hpp:196`)
  Layout := match t with
    | .normal => with (tensor_map_d, kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K,
                       shape_m, shape_n, shape_k, kNumGroups, kNumSMs, kNumTMAThreads,
                       kNumMathThreads, tensor_map_a, tensor_map_b, tensor_map_sfa, sfb, BLOCK_M,
                       BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, kMajorSFB)
      { inputs := [
          { tensor := input.codes.a[m, k]
            var    := tensor_map_a
            box    := (if kSwizzleAMode then kSwizzleAMode else BLOCK_K, BLOCK_M)
            extent := (K, M)
            swizzle := kSwizzleAMode
            layout := m * tensor_map_a.stride[1] + k },
          { tensor := input.sfa[g, m, kb]
            var    := tensor_map_sfa
            box    := (BLOCK_M, 1)
            extent := ((M + 3) / 4 * 4, (K + BLOCK_K - 1) / BLOCK_K)
            swizzle := 0
            layout := m + kb * tensor_map_sfa.stride[1] },
          { tensor := input.codes.b[n, k]
            var    := tensor_map_b
            box    := (if kSwizzleBMode then kSwizzleBMode else BLOCK_K, BLOCK_N)
            extent := (K, N)
            swizzle := kSwizzleBMode
            layout := n * tensor_map_b.stride[1] + k },
          { tensor := input.sfb[g, nb, kb]
            var    := sfb
            layout := (if kMajorSFB then nb + kb * ((N + BLOCK_K - 1) / BLOCK_K)
                       else nb * ((K + BLOCK_K - 1) / BLOCK_K) + kb) },
          { tensor := state[g, m, n]
            var    := tensor_map_d
            box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
            extent := (N, M)
            swizzle := kSwizzleDMode
            layout := m * tensor_map_d.stride[1] + n },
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

        -- tolerance: fp8 × fp8 (Hopper QGMMA FDA-13 + E8M13 truncation + bf16 store, DeepGEMM tests/test_fp8_fp4.py:55)
        outputs := [
          { tensor    := state[g, m, n]
            tolerance := (.scaled (3 / 100) (2 / 1000))
            scale     := gemm(.normal, GemmIn.abs(.normal, Fp8In.dequant(.normal, input)))[g, m, n]
            var       := tensor_map_d
            box       := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
            extent    := (N, M)
            swizzle   := kSwizzleDMode
            layout    := m * tensor_map_d.stride[1] + n } ] }
    | .mGroupedContiguous => with (BLOCK_M, grouped_layout, tensor_map_d, kGemmType,
                                   kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n,
                                   shape_k, kNumGroups, kNumSMs, kNumTMAThreads, kNumMathThreads,
                                   tensor_map_a, tensor_map_b, tensor_map_sfa, sfb, BLOCK_N, BLOCK_K,
                                   kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, kMajorSFB)
      { inputs := [
          { tensor := input.codes.a[m, k]
            var    := tensor_map_a
            box    := (if kSwizzleAMode then kSwizzleAMode else BLOCK_K, BLOCK_M)
            extent := (K, M)
            swizzle := kSwizzleAMode
            layout := m * tensor_map_a.stride[1] + k },
          { tensor := input.sfa[g, m, kb]
            var    := tensor_map_sfa
            box    := (BLOCK_M, 1)
            extent := ((M + 3) / 4 * 4, (K + BLOCK_K - 1) / BLOCK_K)
            swizzle := 0
            layout := m + kb * tensor_map_sfa.stride[1] },
          { tensor := input.codes.b[g, n, k]
            var    := tensor_map_b
            box    := (if kSwizzleBMode then kSwizzleBMode else BLOCK_K, BLOCK_N)
            extent := (K, N * G)
            swizzle := kSwizzleBMode
            layout := (g * N + n) * tensor_map_b.stride[1] + k },
          { tensor := input.sfb[g, nb, kb]
            var    := sfb
            layout := (g * ((N + BLOCK_K - 1) / BLOCK_K) * ((K + BLOCK_K - 1) / BLOCK_K) +
                       (if kMajorSFB then nb + kb * ((N + BLOCK_K - 1) / BLOCK_K)
                        else nb * ((K + BLOCK_K - 1) / BLOCK_K) + kb)) },
          { tensor := input.codes.grouped_layout[m]
            var    := grouped_layout
            layout := m },
          { tensor := input.codes.mk_alignment
            var    := BLOCK_M },
          { tensor := state[g, m, n]
            var    := tensor_map_d
            box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
            extent := (N, M)
            swizzle := kSwizzleDMode
            layout := m * tensor_map_d.stride[1] + n },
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

        -- tolerance: fp8 × fp8 (Hopper QGMMA FDA-13 + E8M13 truncation + bf16 store, DeepGEMM tests/test_fp8_fp4.py:55)
        outputs := [
          { tensor    := state[g, m, n]
            tolerance := (.scaled (3 / 100) (2 / 1000))
            scale     := gemm(.mGroupedContiguous, GemmIn.abs(.mGroupedContiguous, Fp8In.dequant(.mGroupedContiguous, input)))[g, m, n]
            var       := tensor_map_d
            box       := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
            extent    := (N, M)
            swizzle   := kSwizzleDMode
            layout    := m * tensor_map_d.stride[1] + n } ] }
    | .mGroupedMasked => with (BLOCK_M, grouped_layout, tensor_map_d, kGemmType, kWithAccumulation,
                               SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k, kNumGroups,
                               kNumSMs, kNumTMAThreads, kNumMathThreads, tensor_map_a,
                               tensor_map_b, tensor_map_sfa, sfb, BLOCK_N, BLOCK_K, kSwizzleAMode,
                               kSwizzleBMode, kSwizzleDMode, kMajorSFB)
      { inputs := [
          { tensor := input.codes.a[g, m, k]
            var    := tensor_map_a
            box    := (if kSwizzleAMode then kSwizzleAMode else BLOCK_K, BLOCK_M)
            extent := (K, M * G)
            swizzle := kSwizzleAMode
            layout := (g * M + m) * tensor_map_a.stride[1] + k },
          { tensor := input.sfa[g, m, kb]
            var    := tensor_map_sfa
            box    := (BLOCK_M, 1)
            extent := ((M + 3) / 4 * 4, (K + BLOCK_K - 1) / BLOCK_K * G)
            swizzle := 0
            layout := m + (g * ((K + BLOCK_K - 1) / BLOCK_K) + kb) * tensor_map_sfa.stride[1] },
          { tensor := input.codes.b[g, n, k]
            var    := tensor_map_b
            box    := (if kSwizzleBMode then kSwizzleBMode else BLOCK_K, BLOCK_N)
            extent := (K, N * G)
            swizzle := kSwizzleBMode
            layout := (g * N + n) * tensor_map_b.stride[1] + k },
          { tensor := input.sfb[g, nb, kb]
            var    := sfb
            layout := (g * ((N + BLOCK_K - 1) / BLOCK_K) * ((K + BLOCK_K - 1) / BLOCK_K) +
                       (if kMajorSFB then nb + kb * ((N + BLOCK_K - 1) / BLOCK_K)
                        else nb * ((K + BLOCK_K - 1) / BLOCK_K) + kb)) },
          { tensor := input.codes.masked_m[g]
            var    := grouped_layout
            layout := g },
          { tensor := input.codes.block_m
            var    := BLOCK_M },
          { tensor := state[g, m, n]
            var    := tensor_map_d
            box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
            extent := (N, M * G)
            swizzle := kSwizzleDMode
            layout := (g * M + m) * tensor_map_d.stride[1] + n },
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
            tolerance := (.scaled (3 / 100) (2 / 1000))
            scale     := gemm(.mGroupedMasked, GemmIn.abs(.mGroupedMasked, Fp8In.dequant(.mGroupedMasked, input)))[g, m, n]
            var       := tensor_map_d
            box       := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
            extent    := (N, M * G)
            swizzle   := kSwizzleDMode
            layout    := (g * M + m) * tensor_map_d.stride[1] + n } ] }
    | .batched => with (tensor_map_d, kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K,
                        shape_m, shape_n, shape_k, kNumGroups, kNumSMs, kNumTMAThreads,
                        kNumMathThreads, tensor_map_a, tensor_map_b, tensor_map_sfa, sfb, BLOCK_M,
                        BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, kMajorSFB)
      { inputs := [
          { tensor := input.codes.a[g, m, k]
            var    := tensor_map_a
            box    := (if kSwizzleAMode then kSwizzleAMode else BLOCK_K, BLOCK_M, 1)
            extent := (K, M, G)
            swizzle := kSwizzleAMode
            layout := g * tensor_map_a.stride[2] + m * tensor_map_a.stride[1] + k },
          { tensor := input.sfa[g, m, kb]
            var    := tensor_map_sfa
            box    := (BLOCK_M, 1)
            extent := ((M + 3) / 4 * 4, (K + BLOCK_K - 1) / BLOCK_K * G)
            swizzle := 0
            layout := m + (g * ((K + BLOCK_K - 1) / BLOCK_K) + kb) * tensor_map_sfa.stride[1] },
          { tensor := input.codes.b[g, n, k]
            var    := tensor_map_b
            box    := (if kSwizzleBMode then kSwizzleBMode else BLOCK_K, BLOCK_N, 1)
            extent := (K, N, G)
            swizzle := kSwizzleBMode
            layout := g * tensor_map_b.stride[2] + n * tensor_map_b.stride[1] + k },
          { tensor := input.sfb[g, nb, kb]
            var    := sfb
            layout := (g * ((N + BLOCK_K - 1) / BLOCK_K) * ((K + BLOCK_K - 1) / BLOCK_K) +
                       (if kMajorSFB then nb + kb * ((N + BLOCK_K - 1) / BLOCK_K)
                        else nb * ((K + BLOCK_K - 1) / BLOCK_K) + kb)) },
          { tensor := state[g, m, n]
            var    := tensor_map_d
            box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M, 1)
            extent := (N, M, G)
            swizzle := kSwizzleDMode
            layout := n + m * tensor_map_d.stride[1] + g * tensor_map_d.stride[2] },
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
          -- rows, columns and a reduction: the host returns before launching at `batch_size == 0`,
          -- `m == 0 or n == 0` and at `k == 0` (`early_return`, from `fp8_einsum`, `csrc/apis/einsum.hpp:230`,
          -- `csrc/apis/gemm.hpp:20,40`), the sizes `int`s (`static_cast<int>`, `csrc/utils/layout.hpp:53`)
          { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                     shape_k < 2147483648 } ]

        outputs := [
          { tensor    := state[g, m, n]
            tolerance := (.scaled (3 / 100) (2 / 1000))
            scale     := gemm(.batched, GemmIn.abs(.batched, Fp8In.dequant(.batched, input)))[g, m, n]
            var       := tensor_map_d
            box       := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M, 1)
            extent    := (N, M, G)
            swizzle   := kSwizzleDMode
            layout    := n + m * tensor_map_d.stride[1] + g * tensor_map_d.stride[2] } ] }
    | _ => none

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d
