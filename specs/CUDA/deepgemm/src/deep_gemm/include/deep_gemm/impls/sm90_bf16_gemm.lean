import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_bf16_gemm.cuh`
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm

open Spec common.types Numerics

variable {𝕜 : Type} [Field 𝕜]

/-- `A @ Bᵀ` of an m-grouped contiguous GEMM as this kernel computes it: each block of rows with the group
of its first row, a padding block's (`-1`) with group 0, whose rows it computes and stores too (its
scheduler takes `max(0, group)`, `scheduler/gemm.cuh:152`; it never asks `is_computation_valid`, and
its epilogue stores every block). -/
def mGroupedWithPadding {M N K G : ℕ} (args : MGroupedContiguousIn 𝕜 M N K G) : Tensor 𝕜 [1, M, N] :=
  fun _ m =>
    let g := args.blockGroup m
    if let some g := Tensor.asIndex?(G, if g < 0 then 0 else g) then args.a[m] @ (args.b[g])ᵀ else 0

/-! ## `sm90_bf16_gemm_impl` (`:38`)

`gemm` for every `GemmType`, added to `D` when the kernel accumulates (`kWithAccumulation`). -/

@[kernel "deep_gemm::sm90_bf16_gemm_impl"]
def sm90_bf16_gemm_impl_spec [LinearOrder 𝕜] (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (accumulate : Bool) :
    KernelSpec
      (State := Tensor 𝕜 [t.dGroups G, M, N])
      (In := GemmIn 𝕜 M N K G Ks t)
      (Out := Unit) :=
  match accumulate with
  | true =>
      -- a, b: `torch.randn` (DeepGEMM tests/generators.py:357-358, :387-388, :450-451, :585-586); d:
      -- `torch.randn(…) * 32` (:359, :578)
    { Pre := fun d args =>
        (t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧ GemmIn.Valid(t, args) ∧
        GemmIn.Within(sigmaRange, t, args) ∧ ∀ g m n, |d g m n| ≤ 32 * sigmaRange
      -- the state after the launch: `d` plus A @ Bᵀ
      f_machine := fun d args => d + gemm(t, args)
      -- the kernel's own arguments: each operand moved by TMA, its strides its descriptor's in
      -- elements (dimension 0 the contiguous one: `k` where `kMajorA` is `K` (0), `m` where it
      -- is `MN` (1)); a grouped tensor's groups follow each other in its outer dimension
      -- (`g * M + m`); a batched GEMM's operands depend on its launcher (`bhr_hdr_bhd` or
      -- `bhd_hdr_bhr`)
      -- CTAs of `num_tma_threads + num_math_threads` threads
      -- (`csrc/jit_kernels/heuristics/sm90.hpp:196`); each map's box as the host builds it
      -- (`make_tma_2d_desc`, `csrc/jit_kernels/impls/runtime_utils.hpp:119`): its inner dimension
      -- `BLOCK_K` (`BLOCK_M`, `BLOCK_N` where MN-major), or the swizzle's bytes of bf16 elements
      -- where the map swizzles; D's `BLOCK_N` by `BLOCK_M` (`store_block_m`, `sm90.hpp:129`); its
      -- extents the operands' shapes, the contiguous dimension first, a grouped operand's groups
      -- in its outer one (`make_tma_a_desc` …, `runtime_utils.hpp:325,346,367`, from
      -- `sm90_bf16_gemm.hpp:99,170,231,299`); the sizes below `2^31`: the host takes
      -- them as `int`s (`static_cast<int>` of the tensors' sizes, `utils/layout.hpp:53`), a larger
      -- one negative there, which the map's extent (`cuuint64_t`) makes too large for
      -- `cuTensorMapEncodeTiled`, the launch refused (`runtime_utils.hpp:143,153`)
      Layout := match t with
        | .normal => with (kMajorA, kMajorB, BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, tensor_map_a, tensor_map_b, tensor_map_cd, kGemmType,
                           kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                           kNumGroups, kNumSMs, kNumTMAThreads, kNumMathThreads)
          { inputs := [
              { tensor := input.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / 2 else (if kMajorA then BLOCK_M else BLOCK_K_),
                           if kMajorA then BLOCK_K_ else BLOCK_M)
                extent := (if kMajorA then M else K, if kMajorA then K else M)
                swizzle := kSwizzleAMode
                layout := (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.b[n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / 2 else (if kMajorB then BLOCK_N else BLOCK_K_),
                           if kMajorB then BLOCK_K_ else BLOCK_N)
                extent := (if kMajorB then N else K, if kMajorB then K else N)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
                extent := (N, M)
                swizzle := kSwizzleDMode
                layout := m * tensor_map_cd.stride[1] + n },
              { tensor := t.code
                var    := kGemmType },
              { tensor := accumulate
                var    := kWithAccumulation },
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
              -- and at `k == 0` (`early_return`, from `bf16_gemm_nt`, `csrc/apis/gemm.hpp:20,40,512`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            -- tolerance: the componentwise GEMM criterion `|D - exact| ≤ √EPS · scale` (reference BLAS's
            -- `dblat3`, `DMMCH`; Higham §3.5), EPS the f32 output's `2^(1-p)` = 2^-23, its root 3.4527e-4
            -- rounded down; the floor the format's smallest normal. DeepGEMM's own test checks
            -- `calc_diff < 1e-5` (tests/test_bf16.py:46), which no elementwise bound implies. The TMA
            -- reduction adds in f32 to nearest, subnormals kept (the PTX ISA states it of
            -- `cp.reduce.async.bulk`'s `.add.f32`, not of the `.tensor` form's: assumed the same).
            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
                scale     := (|old(state)| + gemm(.normal, GemmIn.abs(.normal, input)))[g, m, n]
                var       := tensor_map_cd
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .kGroupedContiguous => with (BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, tensor_map_a, tensor_map_b, tensor_map_cd, grouped_layout, kGemmType,
                                       kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m,
                                       shape_n, shape_k, kNumGroups, kNumSMs,
                                       kNumTMAThreads, kNumMathThreads)
          { inputs := [
              { tensor := input.a[g, k, m]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / 2 else BLOCK_M, BLOCK_K_)
                extent := (M, K)
                swizzle := kSwizzleAMode
                layout := m + (kStart Ks g + k) * tensor_map_a.stride[1] },
              { tensor := input.b[g, k, n]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / 2 else BLOCK_N, BLOCK_K_)
                extent := (N, K)
                swizzle := kSwizzleBMode
                layout := n + (kStart Ks g + k) * tensor_map_b.stride[1] },
              { tensor := Ks[g]
                var    := grouped_layout[g] },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
                extent := (N, M * G)
                swizzle := kSwizzleDMode
                layout := (g * M + m) * tensor_map_cd.stride[1] + n },
              { tensor := t.code
                var    := kGemmType },
              { tensor := accumulate
                var    := kWithAccumulation },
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
              -- rows, columns and a reduction: the host returns before launching at `m == 0 or n == 0` and at
              -- `sum_k == 0` (`early_return(m, n, sum_k, d, c)`, `k_grouped_bf16_gemm_tn_contiguous`,
              -- `csrc/apis/gemm.hpp:21,40,703`); the kernel's `shape_k` that `sum_k`
              -- (`csrc/jit_kernels/impls/sm90_bf16_gemm.hpp:286`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 },
              -- the operands' maps as the host builds them (`make_tma_a_desc`, `make_tma_b_desc` of `sum_k`,
              -- `csrc/jit_kernels/impls/sm90_bf16_gemm.hpp:299,304`), whatever each group's `K`: the views state their maps
              -- at each of their elements (`MapLaid`), under `∀ g < G, ∀ k < Ks g`, of which no fact of a map is read alone
              -- (a group's `K` may be 0, the host's `k % 128 == 0`, `:277`)
              { tmap := tensor_map_a
                box := (if kSwizzleAMode then kSwizzleAMode / 2 else BLOCK_M, BLOCK_K_)
                extent := (M, K)
                swizzle := kSwizzleAMode },
              { tmap := tensor_map_b
                box := (if kSwizzleBMode then kSwizzleBMode / 2 else BLOCK_N, BLOCK_K_)
                extent := (N, K)
                swizzle := kSwizzleBMode } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
                scale     := (|old(state)| + gemm(.kGroupedContiguous, GemmIn.abs(.kGroupedContiguous, input)))[g, m, n]
                var       := tensor_map_cd
                layout    := (g * M + m) * tensor_map_cd.stride[1] + n } ] }
        | _ => none }
  | false =>
      -- a, b: `torch.randn` (DeepGEMM tests/generators.py:357-358, :387-388, :450-451, :585-586)
    { Pre := fun _ args => GemmIn.Valid(t, args) ∧ GemmIn.Within(sigmaRange, t, args)
      -- the state after the launch: `D` with `A @ Bᵀ` at the entries the kernel writes; an m-grouped
      -- contiguous GEMM's every entry, its padding blocks' too (`mGroupedWithPadding`)
      f_machine := fun d args => match t, args, d with
        | .mGroupedContiguous, args, _ => mGroupedWithPadding(args)
        | t, args, d => stored(t, args, gemm(t, args), d)
      -- the kernel's own arguments, as above; `grouped_layout` is the m-grouped GEMMs' groups of
      -- each row (`m_indices`) or rows of each group (`masked_m`), their blocks of `BLOCK_M` rows
      -- the kernel's; `ks` is the host's (`ks_cpu`)
      Layout := match t with
        | .normal => with (kMajorA, kMajorB, BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, tensor_map_a, tensor_map_b, tensor_map_cd, kGemmType,
                           kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                           kNumGroups, kNumSMs, kNumTMAThreads, kNumMathThreads)
          { inputs := [
              { tensor := input.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / 2 else (if kMajorA then BLOCK_M else BLOCK_K_),
                           if kMajorA then BLOCK_K_ else BLOCK_M)
                extent := (if kMajorA then M else K, if kMajorA then K else M)
                swizzle := kSwizzleAMode
                layout := (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.b[n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / 2 else (if kMajorB then BLOCK_N else BLOCK_K_),
                           if kMajorB then BLOCK_K_ else BLOCK_N)
                extent := (if kMajorB then N else K, if kMajorB then K else N)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
                extent := (N, M)
                swizzle := kSwizzleDMode
                layout := m * tensor_map_cd.stride[1] + n },
              { tensor := t.code
                var    := kGemmType },
              { tensor := accumulate
                var    := kWithAccumulation },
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
              -- and at `k == 0` (`early_return`, from `bf16_gemm_nt`, `csrc/apis/gemm.hpp:20,40,512`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            -- tolerance: the componentwise GEMM criterion `|D - exact| ≤ √EPS · scale` (reference BLAS's
            -- `dblat3`, `DMMCH`; Higham §3.5), EPS the bf16 output's `2^(1-p)` = 2^-7, its root 0.088388
            -- rounded down; the floor the format's smallest normal. DeepGEMM's own test checks
            -- `calc_diff < 1e-5` (tests/test_bf16.py:46), which no elementwise bound implies.
            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (gemm(.normal, GemmIn.abs(.normal, input)))[g, m, n]
                var       := tensor_map_cd
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .mGroupedContiguous => with (kMajorB, BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, grouped_layout, tensor_map_a, tensor_map_b,
                                       tensor_map_cd, kGemmType, kWithAccumulation, SHAPE_M,
                                       SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k, kNumGroups,
                                       kNumSMs, kNumTMAThreads, kNumMathThreads)
          { inputs := [
              { tensor := input.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / 2 else BLOCK_K_, BLOCK_M)
                extent := (K, M)
                swizzle := kSwizzleAMode
                layout := m * tensor_map_a.stride[1] + k },
              { tensor := input.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / 2 else (if kMajorB then BLOCK_N else BLOCK_K_),
                           if kMajorB then BLOCK_K_ else BLOCK_N)
                extent := (if kMajorB then N else K, if kMajorB then K * G else N * G)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + (g * K + k) * tensor_map_b.stride[1]
                           else (g * N + n) * tensor_map_b.stride[1] + k) },
              { tensor := input.grouped_layout[m]
                var    := grouped_layout
                layout := m },
              { tensor := input.mk_alignment
                var    := BLOCK_M },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
                extent := (N, M)
                swizzle := kSwizzleDMode
                layout := m * tensor_map_cd.stride[1] + n },
              { tensor := t.code
                var    := kGemmType },
              { tensor := accumulate
                var    := kWithAccumulation },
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
              -- rows, columns and a reduction: the host returns at `m == 0` and asserts `n > 0 and k > 0`
              -- (`m_grouped_bf16_gemm_nt_contiguous`, `csrc/apis/gemm.hpp:585,605`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (mGroupedWithPadding(GemmIn.abs(.mGroupedContiguous, input)))[g, m, n]
                var       := tensor_map_cd
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .mGroupedMasked => with (BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, grouped_layout, tensor_map_a, tensor_map_b,
                                   tensor_map_cd, kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N,
                                   SHAPE_K, shape_m, shape_n, shape_k, kNumGroups, kNumSMs,
                                   kNumTMAThreads, kNumMathThreads)
          { inputs := [
              { tensor := input.a[g, m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / 2 else BLOCK_K_, BLOCK_M)
                extent := (K, M * G)
                swizzle := kSwizzleAMode
                layout := (g * M + m) * tensor_map_a.stride[1] + k },
              { tensor := input.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / 2 else BLOCK_K_, BLOCK_N)
                extent := (K, N * G)
                swizzle := kSwizzleBMode
                layout := (g * N + n) * tensor_map_b.stride[1] + k },
              { tensor := input.masked_m[g]
                var    := grouped_layout
                layout := g },
              { tensor := input.block_m
                var    := BLOCK_M },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
                extent := (N, M * G)
                swizzle := kSwizzleDMode
                layout := (g * M + m) * tensor_map_cd.stride[1] + n },
              { tensor := t.code
                var    := kGemmType },
              { tensor := accumulate
                var    := kWithAccumulation },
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
              -- rows, columns and a reduction: the host asserts them positive before launching
              -- (`DG_HOST_ASSERT(expected_m > 0 and m > 0 and n > 0 and k > 0 and num_groups > 0)`,
              -- `m_grouped_bf16_gemm_nt_masked`, `csrc/apis/gemm.hpp:652`; the kernel's `shape_m, shape_n, shape_k`
              -- those `m, n, k`, `csrc/jit_kernels/impls/sm90_bf16_gemm.hpp:70`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (gemm(.mGroupedMasked, GemmIn.abs(.mGroupedMasked, input)))[g, m, n]
                var       := tensor_map_cd
                layout    := (g * M + m) * tensor_map_cd.stride[1] + n } ] }
        | .kGroupedContiguous => with (BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode, kSwizzleDMode, tensor_map_a, tensor_map_b, tensor_map_cd, grouped_layout, kGemmType,
                                       kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m,
                                       shape_n, shape_k, kNumGroups, kNumSMs,
                                       kNumTMAThreads, kNumMathThreads)
          { inputs := [
              { tensor := input.a[g, k, m]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / 2 else BLOCK_M, BLOCK_K_)
                extent := (M, K)
                swizzle := kSwizzleAMode
                layout := m + (kStart Ks g + k) * tensor_map_a.stride[1] },
              { tensor := input.b[g, k, n]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / 2 else BLOCK_N, BLOCK_K_)
                extent := (N, K)
                swizzle := kSwizzleBMode
                layout := n + (kStart Ks g + k) * tensor_map_b.stride[1] },
              { tensor := Ks[g]
                var    := grouped_layout[g] },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleDMode then kSwizzleDMode / 2 else BLOCK_N, BLOCK_M)
                extent := (N, M * G)
                swizzle := kSwizzleDMode
                layout := (g * M + m) * tensor_map_cd.stride[1] + n },
              { tensor := t.code
                var    := kGemmType },
              { tensor := accumulate
                var    := kWithAccumulation },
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
              -- rows, columns and a reduction: the host returns before launching at `m == 0 or n == 0` and at
              -- `sum_k == 0` (`early_return(m, n, sum_k, d, c)`, `k_grouped_bf16_gemm_tn_contiguous`,
              -- `csrc/apis/gemm.hpp:21,40,703`); the kernel's `shape_k` that `sum_k`
              -- (`csrc/jit_kernels/impls/sm90_bf16_gemm.hpp:286`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 },
              -- the operands' maps as the host builds them (`make_tma_a_desc`, `make_tma_b_desc` of `sum_k`,
              -- `csrc/jit_kernels/impls/sm90_bf16_gemm.hpp:299,304`), whatever each group's `K`: the views state their maps
              -- at each of their elements (`MapLaid`), under `∀ g < G, ∀ k < Ks g`, of which no fact of a map is read alone
              -- (a group's `K` may be 0, the host's `k % 128 == 0`, `:277`)
              { tmap := tensor_map_a
                box := (if kSwizzleAMode then kSwizzleAMode / 2 else BLOCK_M, BLOCK_K_)
                extent := (M, K)
                swizzle := kSwizzleAMode },
              { tmap := tensor_map_b
                box := (if kSwizzleBMode then kSwizzleBMode / 2 else BLOCK_N, BLOCK_K_)
                extent := (N, K)
                swizzle := kSwizzleBMode } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (gemm(.kGroupedContiguous, GemmIn.abs(.kGroupedContiguous, input)))[g, m, n]
                var       := tensor_map_cd
                layout    := (g * M + m) * tensor_map_cd.stride[1] + n } ] }
        | .batched => none }

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_bf16_gemm
