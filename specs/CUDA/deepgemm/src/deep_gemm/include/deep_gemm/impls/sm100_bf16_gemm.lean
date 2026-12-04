import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.epilogue.operators

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_bf16_gemm.cuh`
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm

open Spec common.types epilogue.operators Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- `A @ Bᵀ` of an m-grouped contiguous GEMM as this kernel computes it: each block of rows with the group
of its first row, a padding block's (`-1`) with group 0, whose rows it computes and stores too (its
scheduler takes `max(0, group)`, `scheduler/gemm.cuh:152`; it never asks `is_computation_valid`, and
its epilogue stores every block). -/
def mGroupedWithPadding {M N K G : ℕ} (args : MGroupedContiguousIn 𝕜 M N K G) : Tensor 𝕜 [1, M, N] :=
  fun _ m =>
    let g := args.blockGroup m
    if let some g := Tensor.asIndex?(G, if g < 0 then 0 else g) then args.a[m] @ (args.b[g])ᵀ else 0

/-! ## `sm100_bf16_gemm_impl` (`:36`)

`gemm` of bf16 operands for every `GemmType`, through the epilogue, added to `D` when the kernel
accumulates (`kWithAccumulation`). -/

set_option maxHeartbeats 1600000 in
/-- The epilogue is not `quantizeToFP8` (`D` is bf16 or fp32), and with accumulation it is
`identity` or `scaleByAlpha`. -/
@[kernel "deep_gemm::sm100_bf16_gemm_impl"]
def sm100_bf16_gemm_impl_spec (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (accumulate : Bool) :
    KernelSpec
      (State := Tensor 𝕜 [t.dGroups G, M, N])
      (In := Sm100GemmIn 𝕜 M N K G Ks t)
      (Out := Unit) :=
  match accumulate with
  | true =>
      -- a, b: `torch.randn` (DeepGEMM tests/generators.py:357-358, :387-388, :450-451, :585-586); d:
      -- `torch.randn(…) * 32` (:359, :578)
    { Pre := fun d args =>
        (t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧ GemmIn.Valid(t, args.problem) ∧
        args.epilogue ≠ .quantizeToFP8 ∧ args.epilogue ≠ .stochasticRoundToBF16 ∧
        GemmIn.Within(sigmaRange, t, args.problem) ∧ ∀ g m n, |d g m n| ≤ 32 * sigmaRange
      -- the state after the launch: `d` plus `alpha * (A @ Bᵀ)`
      f_machine := fun d args => d + args.epilogue.alpha * gemm(t, args.problem)
      -- the kernel's own arguments: each operand moved by TMA, its strides its descriptor's in
      -- elements (dimension 0 the contiguous one: `k` where `kMajorA` is `K` (0), `m` where it
      -- is `MN` (1)); a grouped tensor's groups follow each other in its outer dimension
      -- (`g * M + m`), a k-grouped `D`'s in a third dimension; the epilogue's `alpha`
      -- (`epilogue_operator`) is not written yet; a batched GEMM's operands depend on its launcher
      -- (`bhr_hdr_bhd` or `bhd_hdr_bhr`)
      -- CTAs of `num_threads` (256) threads, `num_non_epilogue_threads + num_epilogue_threads`
      -- (`csrc/jit_kernels/heuristics/sm100.hpp:258`)
      -- Each map's box is the host's `(block_k, load_block_m)` (`(load_block_m, block_k)` for an
      -- `MN`-major operand), `(store_block_n, store_block_m)` for `D`, its inner dimension the
      -- swizzle's bytes in elements where swizzled; its extents `(k, m)`, `(n, m)`, the groups
      -- in the outer one (`make_tma_a_desc`, `make_tma_b_desc`, `make_tma_cd_desc`,
      -- `make_tma_3d_desc`: `csrc/jit_kernels/impls/runtime_utils.hpp:119-131, 325-382`;
      -- `sm100_bf16_gemm.hpp:104-118, 176-190, 234-248, 300-315`); `load_block_m` is
      -- `BLOCK_M` over the multicast CTAs on `A`, `store_block_m` `min(128, BLOCK_M)` (16 when
      -- swapping `A` and `B`) (`heuristics/sm100.hpp:165-189`). A k-grouped operand's extent
      -- along `K` is the groups' `ks` together: not given.
      Layout := match t with
        | .normal => with (kMajorA, kMajorB, tensor_map_a, tensor_map_b, tensor_map_cd, kGemmType,
                           kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                           kNumGroups, kNumSMs, epilogue_operator_t, epilogue_operator,
                           kNumNonEpilogueThreads, kNumEpilogueThreads,
                           BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                           kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.problem.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else if kMajorA then BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1)
                           else BLOCK_K_,
                           if kMajorA then BLOCK_K_
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
                extent := (if kMajorA then M else K, if kMajorA then K else M)
                swizzle := kSwizzleAMode
                layout := (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.problem.b[n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K_,
                           if kMajorB then BLOCK_K_
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
                extent := (if kMajorB then N else K, if kMajorB then K else N)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                           else BLOCK_N,
                           (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent := (N, M)
                swizzle := kSwizzleCDMode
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
              { tensor := input.epilogue.className
                var    := epilogue_operator_t },
              { tensor := input.epilogue.alpha
                var    := epilogue_operator.alpha },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              { cluster := (kNumMulticast, 1, 1) },
              -- rows, columns and a reduction: the host returns before launching at `m == 0 or n == 0`
              -- and at `k == 0` (`early_return`, from `bf16_gemm_nt`, `csrc/apis/gemm.hpp:512`); each below
              -- `2^31`, the host takes the sizes as `int`s (`get_shape`, `static_cast<int>`,
              -- `csrc/utils/layout.hpp:53`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            -- tolerance: the componentwise GEMM criterion `|D - exact| ≤ √EPS · scale` (reference BLAS's
            -- `dblat3`, `DMMCH`; Higham §3.5), EPS the f32 output's `2^(1-p)` = 2^-23, its root 3.4527e-4
            -- rounded down; the floor the format's smallest normal. DeepGEMM's own test checks
            -- `calc_diff < 1e-5` (tests/test_bf16.py:46), which no elementwise bound implies.
            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
                scale     := (|old(state)| + |input.epilogue.alpha| * gemm(.normal, GemmIn.abs(.normal, input.problem)))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent    := (N, M)
                swizzle   := kSwizzleCDMode
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .kGroupedContiguous => with (tensor_map_a, tensor_map_b, tensor_map_cd, grouped_layout,
                                       kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m,
                                       shape_n, shape_k, kNumGroups, kNumSMs, epilogue_operator_t,
                                       epilogue_operator, kNumNonEpilogueThreads, kNumEpilogueThreads,
                                       BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                                       kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.problem.a[g, k, m]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                           BLOCK_K_)
                extent := (M, K)
                swizzle := kSwizzleAMode
                layout := m + (kStart Ks g + k) * tensor_map_a.stride[1] },
              { tensor := input.problem.b[g, k, n]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                           BLOCK_K_)
                extent := (N, K)
                swizzle := kSwizzleBMode
                layout := n + (kStart Ks g + k) * tensor_map_b.stride[1] },
              { tensor := Ks[g]
                var    := grouped_layout[g] },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                           else BLOCK_N,
                           (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                           1)
                extent := (N, M, G)
                swizzle := kSwizzleCDMode
                layout := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] },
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
              { tensor := input.epilogue.className
                var    := epilogue_operator_t },
              { tensor := input.epilogue.alpha
                var    := epilogue_operator.alpha },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              { cluster := (kNumMulticast, 1, 1) },
              -- the host returns before launching at `m == 0 or n == 0` and at a total `k == 0`
              -- (`early_return(m, n, sum_k)`, from `k_grouped_bf16_gemm_tn_contiguous`,
              -- `csrc/apis/gemm.hpp:40,703`); each size below `2^31`: the host takes them as `int`s
              -- (`get_shape`, `static_cast<int>`, `csrc/utils/layout.hpp:53`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
                scale     := (|old(state)| + |input.epilogue.alpha| * gemm(.kGroupedContiguous, GemmIn.abs(.kGroupedContiguous, input.problem)))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                              1)
                extent    := (N, M, G)
                swizzle   := kSwizzleCDMode
                layout    := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] } ] }
        | .batched => with (kMajorA, kMajorB, tensor_map_a, tensor_map_b, tensor_map_cd, kGemmType,
                            kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                            kNumGroups, kNumSMs, epilogue_operator_t, epilogue_operator,
                            kNumNonEpilogueThreads, kNumEpilogueThreads,
                            BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                            kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.problem.a[g, m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else if kMajorA then BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1)
                           else BLOCK_K_,
                           if kMajorA then BLOCK_K_
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                           1)
                extent := (if kMajorA then M else K, if kMajorA then K else M, G)
                swizzle := kSwizzleAMode
                layout := g * tensor_map_a.stride[2] +
                          (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.problem.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K_,
                           if kMajorB then BLOCK_K_
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                           1)
                extent := (if kMajorB then N else K, if kMajorB then K else N, G)
                swizzle := kSwizzleBMode
                layout := g * tensor_map_b.stride[2] +
                          (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                           else BLOCK_N,
                           (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                           1)
                extent := (N, M, G)
                swizzle := kSwizzleCDMode
                layout := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] },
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
              { tensor := input.epilogue.className
                var    := epilogue_operator_t },
              { tensor := input.epilogue.alpha
                var    := epilogue_operator.alpha },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              { cluster := (kNumMulticast, 1, 1) },
              -- the host returns before launching at `h == 0` or `m == 0 or n == 0 or k == 0`
              -- (`bhr_hdr_bhd` / `bhd_hdr_bhr`, `csrc/apis/einsum.hpp:73,107`); each size below `2^31`
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
                scale     := (|old(state)| + |input.epilogue.alpha| * gemm(.batched, GemmIn.abs(.batched, input.problem)))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                              1)
                extent    := (N, M, G)
                swizzle   := kSwizzleCDMode
                layout    := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] } ] }
        | _ => none }
  | false =>
      -- a, b: `torch.randn` (DeepGEMM tests/generators.py:357-358, :387-388, :450-451, :585-586)
    { Pre := fun _ args =>
        GemmIn.Valid(t, args.problem) ∧ args.epilogue ≠ .quantizeToFP8 ∧
        GemmIn.Within(sigmaRange, t, args.problem)
      -- the state after the launch: `D` with `alpha * (A @ Bᵀ)` at the entries the kernel writes; an
      -- m-grouped contiguous GEMM's every entry, its padding blocks' too (`mGroupedWithPadding`)
      f_machine := fun d args =>
        let alpha : 𝕜 := args.epilogue.alpha
        match t, args.problem, d with
        | .mGroupedContiguous, p, _ => alpha * mGroupedWithPadding(p)
        | t, p, d => stored(t, p, alpha * gemm(t, p), d)
      -- the kernel's own arguments, as above; `grouped_layout` is the m-grouped GEMMs' groups of
      -- each row or rows of each group (`masked_m`), their blocks of `BLOCK_M` rows the kernel's;
      -- `ks` is the host's (`ks_cpu`); the maps' boxes, extents and swizzles as above
      Layout := match t with
        | .normal => with (kMajorA, kMajorB, tensor_map_a, tensor_map_b, tensor_map_cd, kGemmType,
                           kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                           kNumGroups, kNumSMs, epilogue_operator_t, epilogue_operator,
                           kNumNonEpilogueThreads, kNumEpilogueThreads,
                           BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                           kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.problem.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else if kMajorA then BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1)
                           else BLOCK_K_,
                           if kMajorA then BLOCK_K_
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
                extent := (if kMajorA then M else K, if kMajorA then K else M)
                swizzle := kSwizzleAMode
                layout := (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.problem.b[n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K_,
                           if kMajorB then BLOCK_K_
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
                extent := (if kMajorB then N else K, if kMajorB then K else N)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                           else BLOCK_N,
                           (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent := (N, M)
                swizzle := kSwizzleCDMode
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
              { tensor := input.epilogue.className
                var    := epilogue_operator_t },
              { tensor := input.epilogue.alpha
                var    := epilogue_operator.alpha },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              { cluster := (kNumMulticast, 1, 1) },
              -- rows, columns and a reduction: the host returns before launching at `m == 0 or n == 0`
              -- and at `k == 0` (`early_return`, from `bf16_gemm_nt`, `csrc/apis/gemm.hpp:512`); each below
              -- `2^31`, the host takes the sizes as `int`s (`get_shape`, `static_cast<int>`,
              -- `csrc/utils/layout.hpp:53`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            -- tolerance: the componentwise GEMM criterion `|D - exact| ≤ √EPS · scale` (reference BLAS's
            -- `dblat3`, `DMMCH`; Higham §3.5), EPS the bf16 output's `2^(1-p)` = 2^-7, its root 0.088388
            -- rounded down; the floor the format's smallest normal. DeepGEMM's own test checks
            -- `calc_diff < 1e-5` (tests/test_bf16.py:46), which no elementwise bound implies.
            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.epilogue.alpha| * gemm(.normal, GemmIn.abs(.normal, input.problem)))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent    := (N, M)
                swizzle   := kSwizzleCDMode
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .mGroupedContiguous => with (kMajorB, BLOCK_M, grouped_layout, tensor_map_a, tensor_map_b,
                                       tensor_map_cd, kGemmType, kWithAccumulation, SHAPE_M,
                                       SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k, kNumGroups,
                                       kNumSMs, epilogue_operator_t, epilogue_operator,
                                       kNumNonEpilogueThreads, kNumEpilogueThreads,
                                       BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                                       kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.problem.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else BLOCK_K_,
                           BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
                extent := (K, M)
                swizzle := kSwizzleAMode
                layout := m * tensor_map_a.stride[1] + k },
              { tensor := input.problem.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K_,
                           if kMajorB then BLOCK_K_
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
                extent := (if kMajorB then N else K, (if kMajorB then K else N) * G)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + (g * K + k) * tensor_map_b.stride[1]
                           else (g * N + n) * tensor_map_b.stride[1] + k) },
              { tensor := input.problem.grouped_layout[m]
                var    := grouped_layout
                layout := m },
              { tensor := input.problem.mk_alignment
                var    := BLOCK_M },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                           else BLOCK_N,
                           (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent := (N, M)
                swizzle := kSwizzleCDMode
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
              { tensor := input.epilogue.className
                var    := epilogue_operator_t },
              { tensor := input.epilogue.alpha
                var    := epilogue_operator.alpha },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              { cluster := (kNumMulticast, 1, 1) },
              -- rows, columns and a reduction: the host returns at `m == 0` and asserts `n > 0 and k > 0`
              -- (`m_grouped_bf16_gemm_nt_contiguous`, `csrc/apis/gemm.hpp:585,605`); each size below `2^31`
              -- (`int`s, `csrc/utils/layout.hpp:53`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.epilogue.alpha| * mGroupedWithPadding(GemmIn.abs(.mGroupedContiguous, input.problem)))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent    := (N, M)
                swizzle   := kSwizzleCDMode
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .mGroupedMasked => with (BLOCK_M, grouped_layout, tensor_map_a, tensor_map_b,
                                   tensor_map_cd, kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N,
                                   SHAPE_K, shape_m, shape_n, shape_k, kNumGroups, kNumSMs,
                                   epilogue_operator_t, epilogue_operator,
                                   kNumNonEpilogueThreads, kNumEpilogueThreads,
                                   BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode, kSwizzleCDMode,
                                   kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.problem.a[g, m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else BLOCK_K_,
                           BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
                extent := (K, M * G)
                swizzle := kSwizzleAMode
                layout := (g * M + m) * tensor_map_a.stride[1] + k },
              { tensor := input.problem.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else BLOCK_K_,
                           BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
                extent := (K, N * G)
                swizzle := kSwizzleBMode
                layout := (g * N + n) * tensor_map_b.stride[1] + k },
              { tensor := input.problem.masked_m[g]
                var    := grouped_layout
                layout := g },
              { tensor := input.problem.block_m
                var    := BLOCK_M },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                           else BLOCK_N,
                           (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent := (N, M * G)
                swizzle := kSwizzleCDMode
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
              { tensor := input.epilogue.className
                var    := epilogue_operator_t },
              { tensor := input.epilogue.alpha
                var    := epilogue_operator.alpha },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              { cluster := (kNumMulticast, 1, 1) },
              -- `m > 0 and n > 0 and k > 0` asserted (`m_grouped_bf16_gemm_nt_masked`,
              -- `csrc/apis/gemm.hpp:652`); each size below `2^31` (`int`s, `csrc/utils/layout.hpp:53`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧
                         shape_m < 2147483648 ∧ shape_n < 2147483648 ∧ shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.epilogue.alpha| * gemm(.mGroupedMasked, GemmIn.abs(.mGroupedMasked, input.problem)))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent    := (N, M * G)
                swizzle   := kSwizzleCDMode
                layout    := (g * M + m) * tensor_map_cd.stride[1] + n } ] }
        | .kGroupedContiguous => with (tensor_map_a, tensor_map_b, tensor_map_cd, grouped_layout,
                                       kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m,
                                       shape_n, shape_k, kNumGroups, kNumSMs, epilogue_operator_t,
                                       epilogue_operator, kNumNonEpilogueThreads, kNumEpilogueThreads,
                                       BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                                       kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.problem.a[g, k, m]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                           BLOCK_K_)
                extent := (M, K)
                swizzle := kSwizzleAMode
                layout := m + (kStart Ks g + k) * tensor_map_a.stride[1] },
              { tensor := input.problem.b[g, k, n]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                           BLOCK_K_)
                extent := (N, K)
                swizzle := kSwizzleBMode
                layout := n + (kStart Ks g + k) * tensor_map_b.stride[1] },
              { tensor := Ks[g]
                var    := grouped_layout[g] },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                           else BLOCK_N,
                           (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                           1)
                extent := (N, M, G)
                swizzle := kSwizzleCDMode
                layout := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] },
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
              { tensor := input.epilogue.className
                var    := epilogue_operator_t },
              { tensor := input.epilogue.alpha
                var    := epilogue_operator.alpha },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              { cluster := (kNumMulticast, 1, 1) },
              -- the host returns before launching at `m == 0 or n == 0` and at a total `k == 0`
              -- (`early_return(m, n, sum_k)`, from `k_grouped_bf16_gemm_tn_contiguous`,
              -- `csrc/apis/gemm.hpp:40,703`); each size below `2^31`: the host takes them as `int`s
              -- (`get_shape`, `static_cast<int>`, `csrc/utils/layout.hpp:53`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.epilogue.alpha| * gemm(.kGroupedContiguous, GemmIn.abs(.kGroupedContiguous, input.problem)))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                              1)
                extent    := (N, M, G)
                swizzle   := kSwizzleCDMode
                layout    := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] } ] }
        | .batched => with (kMajorA, kMajorB, tensor_map_a, tensor_map_b, tensor_map_cd, kGemmType,
                            kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                            kNumGroups, kNumSMs, epilogue_operator_t, epilogue_operator,
                            kNumNonEpilogueThreads, kNumEpilogueThreads,
                            BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                            kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.problem.a[g, m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else if kMajorA then BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1)
                           else BLOCK_K_,
                           if kMajorA then BLOCK_K_
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                           1)
                extent := (if kMajorA then M else K, if kMajorA then K else M, G)
                swizzle := kSwizzleAMode
                layout := g * tensor_map_a.stride[2] +
                          (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.problem.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K_,
                           if kMajorB then BLOCK_K_
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                           1)
                extent := (if kMajorB then N else K, if kMajorB then K else N, G)
                swizzle := kSwizzleBMode
                layout := g * tensor_map_b.stride[2] +
                          (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := state[g, m, n]
                var    := tensor_map_cd
                box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                           else BLOCK_N,
                           (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                           1)
                extent := (N, M, G)
                swizzle := kSwizzleCDMode
                layout := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] },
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
              { tensor := input.epilogue.className
                var    := epilogue_operator_t },
              { tensor := input.epilogue.alpha
                var    := epilogue_operator.alpha },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              { cluster := (kNumMulticast, 1, 1) },
              -- the host returns before launching at `h == 0` or `m == 0 or n == 0 or k == 0`
              -- (`bhr_hdr_bhd` / `bhd_hdr_bhr`, `csrc/apis/einsum.hpp:73,107`); each size below `2^31`
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.epilogue.alpha| * gemm(.batched, GemmIn.abs(.batched, input.problem)))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                              1)
                extent    := (N, M, G)
                swizzle   := kSwizzleCDMode
                layout    := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] } ] } }

/-! ### Psum-layout specializations (`GemmType` 5 and 6)

`MGroupedContiguousWithPsumLayout` (`5`) and `KGroupedContiguousWithPsumLayout` (`6`) take a
per-group end-offset array `grouped_layout : [G]` whose group `g` starts at `alignUp(end[g-1], align)`
(`0` for `g = 0`) and ends at `end[g]`, leaving gap rows `[end[g], alignUp(end[g], align))`. -/

/-- Smallest multiple of `a` at least `x` (`math::align`, `common/math.cuh`). -/
def alignUp (x a : ℕ) : ℕ := (x + a - 1) / a * a

/-- Inputs of `MGroupedContiguousWithPsumLayout` (`kGemmType = 5`). -/
structure MGroupedPsumIn (𝕜 : Type) (M N K G : ℕ) where
  a : Tensor 𝕜 [M, K]
  b : Tensor 𝕜 [G, N, K]
  /-- per-group inclusive end row offset in `M` (`grouped_layout[g]`) -/
  grouped_layout : Tensor ℕ [G]
  /-- `BLOCK_M`, the start alignment between consecutive groups -/
  block_m : ℕ
  /-- `kEnsureZeroPadding`: when false with `kSwapAB`, the last M block of a group is trimmed to
  16-row granularity (`get_aligned_effective_m_in_block`, `scheduler/gemm.cuh:177-183`). -/
  ensure_zero_padding : Bool
  epilogue : Epilogue 𝕜

/-- Start row of group `g` in `MGroupedContiguousWithPsumLayout`. -/
def mPsumStart {G : ℕ} (psum : Tensor ℕ [G]) (blockM : ℕ) (g : Fin G) : ℕ :=
  if h : 0 < (g : ℕ) then alignUp (psum ⟨(g : ℕ) - 1, by omega⟩) blockM else 0

/-- Output `D` after `MGroupedContiguousWithPsumLayout`: every group `g` writes its rows
`[start(g), alignUp(end(g), step))` (`step = BLOCK_M` if `ensure_zero_padding`, else `16`), and
unwritten rows keep their initial value `d`. -/
def mPsumOutput {M N K G : ℕ} (d : Tensor 𝕜 [1, M, N]) (args : MGroupedPsumIn 𝕜 M N K G) :
    Tensor 𝕜 [1, M, N] :=
  fun _ m n =>
    let step := if args.ensure_zero_padding then args.block_m else 16
    let hit (g : Fin G) : Bool :=
      decide (mPsumStart args.grouped_layout args.block_m g ≤ (m : ℕ) ∧
              (m : ℕ) < alignUp (args.grouped_layout g) step)
    if ∃ g : Fin G, hit g then
      ∑ g : Fin G, if hit g then args.epilogue.alpha * (args.a[m] @ (args.b[g])ᵀ)[n] else 0
    else d[0, m, n]

set_option maxHeartbeats 800000 in
/-- `sm100_bf16_gemm_impl` for `GemmType::MGroupedContiguousWithPsumLayout` (`kGemmType = 5`). -/
@[kernel "deep_gemm::sm100_bf16_gemm_impl"]
def sm100_bf16_gemm_mgrouped_psum_spec (M N K G : ℕ) :
    KernelSpec
      (State := Tensor 𝕜 [1, M, N])
      (In := MGroupedPsumIn 𝕜 M N K G)
      (Out := Unit) :=
  { Pre := fun _ args =>
      0 < args.block_m ∧ args.epilogue ≠ .quantizeToFP8 ∧
      (∀ g : Fin G, mPsumStart args.grouped_layout args.block_m g ≤ args.grouped_layout g ∧
                    args.grouped_layout g ≤ M) ∧
      (∀ m k, |args.a[m, k]| ≤ sigmaRange) ∧ ∀ g n k, |args.b[g, n, k]| ≤ sigmaRange
    f_machine := fun d args => mPsumOutput d args
    Layout := with (kMajorB, BLOCK_M, grouped_layout, tensor_map_a, tensor_map_b,
                    tensor_map_cd, kGemmType, kWithAccumulation, SHAPE_M,
                    SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k, kNumGroups,
                    kNumSMs, epilogue_operator_t, epilogue_operator,
                    kNumNonEpilogueThreads, kNumEpilogueThreads,
                    BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                    kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB,
                    kEnsureZeroPadding)
      { inputs := [
          { tensor := input.a[m, k]
            var    := tensor_map_a
            box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                       else BLOCK_K_,
                       BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
            extent := (K, M)
            swizzle := kSwizzleAMode
            layout := m * tensor_map_a.stride[1] + k },
          { tensor := input.b[g, n, k]
            var    := tensor_map_b
            box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                       else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                       else BLOCK_K_,
                       if kMajorB then BLOCK_K_
                       else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
            extent := (if kMajorB then N else K, (if kMajorB then K else N) * G)
            swizzle := kSwizzleBMode
            layout := (if kMajorB then n + (g * K + k) * tensor_map_b.stride[1]
                       else (g * N + n) * tensor_map_b.stride[1] + k) },
          { tensor := input.grouped_layout[g]
            var    := grouped_layout
            layout := g },
          { tensor := input.block_m
            var    := BLOCK_M },
          { tensor := input.ensure_zero_padding
            var    := kEnsureZeroPadding },
          { tensor := state[g, m, n]
            var    := tensor_map_cd
            box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                       else BLOCK_N,
                       (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
            extent := (N, M)
            swizzle := kSwizzleCDMode
            layout := m * tensor_map_cd.stride[1] + n },
          { tensor := (5 : ℕ)
            var    := kGemmType },
          { tensor := false
            var    := kWithAccumulation },
          { tensor := M
            var    := (if SHAPE_M then SHAPE_M else shape_m) },
          { tensor := N
            var    := (if SHAPE_N then SHAPE_N else shape_n) },
          { tensor := K
            var    := (if SHAPE_K then SHAPE_K else shape_k) },
          { tensor := G
            var    := kNumGroups },
          { tensor := input.epilogue.className
            var    := epilogue_operator_t },
          { tensor := input.epilogue.alpha
            var    := epilogue_operator.alpha },
          { grid := (kNumSMs, 1, 1) },
          { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
          { cluster := (kNumMulticast, 1, 1) },
          { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                     shape_k < 2147483648 } ]
        outputs := [
          { tensor    := state[g, m, n]
            tolerance := (.calcDiff 1e-5)
            var       := tensor_map_cd
            box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                          else BLOCK_N,
                          (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
            extent    := (N, M)
            swizzle   := kSwizzleCDMode
            layout    := m * tensor_map_cd.stride[1] + n } ] } }

/-- Inputs of `KGroupedContiguousWithPsumLayout` (`kGemmType = 6`). -/
structure KGroupedPsumIn (𝕜 : Type) (M N K G : ℕ) where
  a : Tensor 𝕜 [K, M]
  b : Tensor 𝕜 [K, N]
  /-- per-group end offset in `K` (`grouped_layout[g]`) -/
  grouped_layout : Tensor ℕ [G]
  /-- `kKAlignment`, the start alignment between consecutive groups (multiple of 128) -/
  k_alignment : ℕ
  epilogue : Epilogue 𝕜

/-- Start `K` offset of group `g` in `KGroupedContiguousWithPsumLayout`. -/
def kPsumStart {G : ℕ} (psum : Tensor ℕ [G]) (kAlign : ℕ) (g : Fin G) : ℕ :=
  if h : 0 < (g : ℕ) then alignUp (psum ⟨(g : ℕ) - 1, by omega⟩) kAlign else 0

/-- Group-wise `A[g]ᵀ @ B[g]` over the `BLOCK_K`-rounded slice `[start(g), alignUp(end(g), 64))`
(with zero-padded K-gap rows `[end(g), alignUp(end(g), k_alignment))`, equals the sum over
`[start(g), end(g))`). -/
def kPsumGemm {M N K G : ℕ} (args : KGroupedPsumIn 𝕜 M N K G) : Tensor 𝕜 [G, M, N] :=
  fun g m n =>
    let start := kPsumStart args.grouped_layout args.k_alignment g
    let stop := alignUp (args.grouped_layout g) 64
    ∑ k : Fin K, if start ≤ (k : ℕ) ∧ (k : ℕ) < stop then args.a[k, m] * args.b[k, n] else 0

set_option maxHeartbeats 800000 in
/-- `sm100_bf16_gemm_impl` for `GemmType::KGroupedContiguousWithPsumLayout` (`kGemmType = 6`). -/
@[kernel "deep_gemm::sm100_bf16_gemm_impl"]
def sm100_bf16_gemm_kgrouped_psum_spec (M N K G : ℕ) (accumulate : Bool) :
    KernelSpec
      (State := Tensor 𝕜 [G, M, N])
      (In := KGroupedPsumIn 𝕜 M N K G)
      (Out := Unit) :=
  { Pre := fun d args =>
      0 < args.k_alignment ∧ args.k_alignment % 128 = 0 ∧
      args.epilogue ≠ .quantizeToFP8 ∧
      (accumulate = true → args.epilogue ≠ .stochasticRoundToBF16) ∧
      (∀ g : Fin G, kPsumStart args.grouped_layout args.k_alignment g ≤ args.grouped_layout g ∧
                    args.grouped_layout g ≤ K) ∧
      (∀ k m, |args.a[k, m]| ≤ sigmaRange) ∧ (∀ k n, |args.b[k, n]| ≤ sigmaRange) ∧
      (accumulate = true → ∀ g m n, |d g m n| ≤ 32 * sigmaRange)
    f_machine := fun d args =>
      if accumulate then d + args.epilogue.alpha * kPsumGemm args
      else args.epilogue.alpha * kPsumGemm args
    Layout := with (tensor_map_a, tensor_map_b, tensor_map_cd, grouped_layout,
                    kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m,
                    shape_n, shape_k, kNumGroups, kNumSMs, epilogue_operator_t,
                    epilogue_operator, kNumNonEpilogueThreads, kNumEpilogueThreads,
                    BLOCK_M, BLOCK_N, BLOCK_K_, kSwizzleAMode, kSwizzleBMode,
                    kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB, kKAlignment)
      { inputs := [
          { tensor := input.a[k, m]
            var    := tensor_map_a
            box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                       else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                       BLOCK_K_)
            extent := (M, K)
            swizzle := kSwizzleAMode
            layout := m + k * tensor_map_a.stride[1] },
          { tensor := input.b[k, n]
            var    := tensor_map_b
            box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                       else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                       BLOCK_K_)
            extent := (N, K)
            swizzle := kSwizzleBMode
            layout := n + k * tensor_map_b.stride[1] },
          { tensor := input.grouped_layout[g]
            var    := grouped_layout
            layout := g },
          { tensor := input.k_alignment
            var    := kKAlignment },
          { tensor := state[g, m, n]
            var    := tensor_map_cd
            box    := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                       else BLOCK_N,
                       (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                       1)
            extent := (N, M, G)
            swizzle := kSwizzleCDMode
            layout := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] },
          { tensor := (6 : ℕ)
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
          { tensor := input.epilogue.className
            var    := epilogue_operator_t },
          { tensor := input.epilogue.alpha
            var    := epilogue_operator.alpha },
          { grid := (kNumSMs, 1, 1) },
          { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
          { cluster := (kNumMulticast, 1, 1) },
          { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                     shape_k < 2147483648 } ]
        outputs := [
          { tensor    := state[g, m, n]
            tolerance := (.calcDiff 1e-5)
            var       := tensor_map_cd
            box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                          else BLOCK_N,
                          (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                          1)
            extent    := (N, M, G)
            swizzle   := kSwizzleCDMode
            layout    := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] } ] } }

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm
