import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.epilogue.operators

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_fp8_fp4_gemm_1d1d.cuh`
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d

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

/-! ## The kernel's operands

`a` and `b` as the kernel takes them, e4m3 codes, and their UE8M0 scales, one per row and `GA` (`GB`)
elements along `K` (`kGranKA`, `kGranKB`: 32 or 128), four a `u32` word along `K`, the low byte the
first (`transform_sf_pair_into_required_layout`, `csrc/apis/gemm.hpp:112`), the words MN-major, their
rows `M` or `N` aligned to 4 (`get_tma_aligned_size`, `make_tma_sf_desc`,
`csrc/jit_kernels/impls/runtime_utils.hpp:384-405`); a masked or batched GEMM's scales of each group
following each other along `K`, an m-grouped contiguous GEMM's `sfb` likewise; a k-grouped GEMM's scale
words of each group after those of the groups before it, each group's `K` aligned to `KA`
(`kKAlignment`) and counted in whole words (`current_sf_k_cumsum`, `scheduler/gemm.cuh:241-242`). The
GEMM is over each code times its scale (`Fp8Fp4In.dequant`). -/

/-- The groups of `sfa`: one but for a masked or batched GEMM. -/
abbrev sfaGroups (G : ℕ) : GemmType → ℕ
  | .mGroupedMasked => G
  | .batched => G
  | _ => 1

/-- The groups of `sfb`: one for a normal or k-grouped GEMM. -/
abbrev sfbGroups (G : ℕ) : GemmType → ℕ
  | .normal => 1
  | .kGroupedContiguous => 1
  | _ => G

/-- A group's scale words along `K`, four scales of `gran` elements a word; a k-grouped GEMM's of all
groups, each group's `K` aligned to `KA`. -/
abbrev sfWords {G : ℕ} (t : GemmType) (K : ℕ) (Ks : Fin G → ℕ) (KA gran : ℕ) : ℕ :=
  match t with
  | .kGroupedContiguous => ∑ g, ((Ks g + KA - 1) / KA * KA + 4 * gran - 1) / (4 * gran)
  | _ => (K + 4 * gran - 1) / (4 * gran)

/-- Where group `g`'s scale words start in a k-grouped GEMM: after the groups before it. -/
def sfStart {G : ℕ} (Ks : Fin G → ℕ) (KA gran : ℕ) (g : Fin G) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < g), ((Ks j + KA - 1) / KA * KA + 4 * gran - 1) / (4 * gran)

/-- The UE8M0 scale of element `k` along `K` of row `r`: `2 ^ (e - 127)` of byte `k / gran % 4` of word
`w0 + k / (4 * gran)`. -/
def sfScale {R W : ℕ} (sf : Tensor ℕ [R, W]) (gran w0 r k : ℕ) : 𝕜 :=
  (2 : 𝕜) ^ (((Tensor.getAtOr(sf, [r, w0 + k / (4 * gran)], 0) / 256 ^ (k / gran % 4) % 256 : ℕ) : ℤ) - 127)

/-- The kernel's operands: `Sm100GemmIn`'s, `a` and `b` their e4m3 codes, and their scale words. -/
structure Fp8Fp4In (𝕜 : Type) (M N K G : ℕ) (Ks : Fin G → ℕ) (t : GemmType) (GA GB KA : ℕ) where
  codes : Sm100GemmIn 𝕜 M N K G Ks t
  sfa : Tensor ℕ [sfaGroups G t, (M + 3) / 4 * 4, sfWords t K Ks KA GA]
  sfb : Tensor ℕ [sfbGroups G t, (N + 3) / 4 * 4, sfWords t K Ks KA GB]

section
variable {M N K G GA GB KA : ℕ} {Ks : Fin G → ℕ}

/-- The operands the GEMM multiplies: each code times its scale. -/
def Fp8Fp4In.dequant : (t : GemmType) → Fp8Fp4In 𝕜 M N K G Ks t GA GB KA → GemmIn 𝕜 M N K G Ks t
  | .normal, x =>
    { a := fun m k => x.codes.problem.a[m, k] * sfScale (x.sfa[(0 : Fin 1)]) GA 0 m k
      b := fun n k => x.codes.problem.b[n, k] * sfScale (x.sfb[(0 : Fin 1)]) GB 0 n k }
  | .mGroupedContiguous, x =>
    { x.codes.problem with
      a := fun m k => x.codes.problem.a[m, k] * sfScale (x.sfa[(0 : Fin 1)]) GA 0 m k
      b := fun g n k => x.codes.problem.b[g, n, k] * sfScale (x.sfb[g]) GB 0 n k }
  | .mGroupedMasked, x =>
    { x.codes.problem with
      a := fun g m k => x.codes.problem.a[g, m, k] * sfScale (x.sfa[g]) GA 0 m k
      b := fun g n k => x.codes.problem.b[g, n, k] * sfScale (x.sfb[g]) GB 0 n k }
  | .kGroupedContiguous, x =>
    { a := fun g k m => x.codes.problem.a[g, k, m] *
        sfScale (x.sfa[(0 : Fin 1)]) GA (sfStart Ks KA GA g) m k
      b := fun g k n => x.codes.problem.b[g, k, n] *
        sfScale (x.sfb[(0 : Fin 1)]) GB (sfStart Ks KA GB g) n k }
  | .batched, x =>
    { a := fun g m k => x.codes.problem.a[g, m, k] * sfScale (x.sfa[g]) GA 0 m k
      b := fun g n k => x.codes.problem.b[g, n, k] * sfScale (x.sfb[g]) GB 0 n k }

end

/-! ## `sm100_fp8_fp4_gemm_1d1d_impl` (`:38`)

`gemm` of fp8 operands for every `GemmType`, through the epilogue, added to `D` when the kernel
accumulates (`kWithAccumulation`). -/

-- five GEMM types' maps, each with its scales: past the default heartbeats
set_option maxHeartbeats 1600000 in
/-- The epilogue with accumulation is `identity` or `scaleByAlpha`; `quantizeToFP8` is for batched
GEMMs with `N` a multiple of 128. -/
@[kernel "deep_gemm::sm100_fp8_fp4_gemm_1d1d_impl"]
def sm100_fp8_fp4_gemm_1d1d_impl_spec (t : GemmType) (M N K G : ℕ) (Ks : Fin G → ℕ)
    (GA GB KA : ℕ) (accumulate : Bool) :
    KernelSpec
      (State := Tensor 𝕜 [t.dGroups G, M, N])
      (In := Fp8Fp4In 𝕜 M N K G Ks t GA GB KA)
      (Out := Unit) :=
  match accumulate with
  | true =>
      -- a, b: `torch.randn`, cast to fp8 with each block's scale its amax over the format's largest
      -- value, so within the amax (DeepGEMM tests/generators.py:357-358, :387-388, :450-451,
      -- :585-586); d: `torch.randn(…) * 32` (:359, :578)
    { Pre := fun d args =>
        (t = .normal ∨ t = .kGroupedContiguous ∨ t = .batched) ∧ GemmIn.Valid(t, args.codes.problem) ∧
        (args.codes.epilogue = .identity ∨ ∃ alpha, args.codes.epilogue = .scaleByAlpha alpha) ∧
        GemmIn.Within(sigmaRange, t, Fp8Fp4In.dequant(t, args)) ∧
        (∀ g m n, |d g m n| ≤ 32 * sigmaRange) ∧
        GemmIn.Within(448, t, args.codes.problem) ∧
        (∀ g m w (j : Fin 4), 0 ≤ args.sfa g m w / 256 ^ (j : ℕ) % 256 ∧ args.sfa g m w / 256 ^ (j : ℕ) % 256 ≤ 121) ∧
        (∀ g n w (j : Fin 4), 0 ≤ args.sfb g n w / 256 ^ (j : ℕ) % 256 ∧ args.sfb g n w / 256 ^ (j : ℕ) % 256 ≤ 121)
      -- the state after the launch: `d` plus `alpha * (A @ Bᵀ)`
      f_machine := fun d args =>
        let alpha : 𝕜 := if let .scaleByAlpha alpha := args.codes.epilogue then alpha else 1
        d + alpha * gemm(t, Fp8Fp4In.dequant(t, args))
      -- the kernel's own arguments: the codes, their scales and `D` moved by TMA, their strides their
      -- descriptors' in elements (dimension 0 the contiguous one: `k` where `kMajorA` is `K` (0), `m`
      -- where it is `MN` (1)); a k-grouped or batched `D`'s groups in a third dimension; a k-grouped
      -- `a`'s group `g` MN-major rows of `K` from `kStart Ks g` (`current_k_start`), `b` likewise; the
      -- epilogue's `alpha` (`epilogue_operator`) is not written yet.
      -- CTAs of `num_threads` (256) threads, `num_non_epilogue_threads + num_epilogue_threads`
      -- (`csrc/jit_kernels/heuristics/sm100.hpp:258`).
      -- Each map as the host builds it (`csrc/jit_kernels/impls/sm100_fp8_fp4_gemm_1d1d.hpp:124-143,
      -- 360-380, 431-457`; `make_tma_a_desc`, `make_tma_b_desc`, `make_tma_cd_desc`, `make_tma_3d_desc`,
      -- `make_tma_sf_desc`: `runtime_utils.hpp:119-200, 325-405`): the codes' boxes `(block_k,
      -- load_block_m)` (`(load_block_m, block_k)` for an `MN`-major operand), `D`'s `(store_block_n,
      -- store_block_m)`, the inner dimension the swizzle's bytes in elements where swizzled
      -- (`load_block_m` `BLOCK_M` over the multicast CTAs on `A`, `store_block_m` `min(128, BLOCK_M)`, 16
      -- when swapping `A` and `B`, `heuristics/sm100.hpp:165-189`); the scales' `(sf_block_m,
      -- block_k / 128)`, `sf_block_m` `BLOCK_M` aligned to 128 (`get_sf_uttcp_aligned_block_sizes`,
      -- `heuristics/sm100.hpp:18-28`), unswizzled. A k-grouped operand's or scales' extent along `K` is
      -- the host's tensor's: not given.
      Layout := match t with
        | .normal => with (kMajorA, kMajorB, kGranKA, kGranKB, kKAlignment, tensor_map_a,
                           tensor_map_b, tensor_map_sfa, tensor_map_sfb, tensor_map_cd, kGemmType,
                           kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                           kNumGroups, kNumSMs, epilogue_operator_t,
                           kNumNonEpilogueThreads, kNumEpilogueThreads,
                           BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode,
                           kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.codes.problem.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else if kMajorA then BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1)
                           else BLOCK_K,
                           if kMajorA then BLOCK_K
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
                extent := (if kMajorA then M else K, if kMajorA then K else M)
                swizzle := kSwizzleAMode
                layout := (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.sfa[g, m, w]
                var    := tensor_map_sfa
                box    := ((BLOCK_M + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((M + 3) / 4 * 4, (K + 4 * kGranKA - 1) / (4 * kGranKA))
                swizzle := 0
                layout := m + w * tensor_map_sfa.stride[1] },
              { tensor := input.codes.problem.b[n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K,
                           if kMajorB then BLOCK_K
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
                extent := (if kMajorB then N else K, if kMajorB then K else N)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := input.sfb[g, n, w]
                var    := tensor_map_sfb
                box    := ((BLOCK_N + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((N + 3) / 4 * 4, (K + 4 * kGranKB - 1) / (4 * kGranKB))
                swizzle := 0
                layout := n + w * tensor_map_sfb.stride[1] },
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
              { tensor := GA
                var    := kGranKA },
              { tensor := GB
                var    := kGranKB },
              { tensor := KA
                var    := kKAlignment },
              { tensor := input.codes.epilogue.className
                var    := epilogue_operator_t },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              -- rows, columns and a reduction: the host returns before launching at `m == 0 or n == 0`
              -- and at `k == 0` (`early_return`, from `fp8_fp4_gemm_nt`, `csrc/apis/gemm.hpp:20,40,109`);
              -- each below `2^31`, the host takes the sizes as `int`s (`get_shape`, `static_cast<int>`,
              -- `csrc/utils/layout.hpp:53`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            -- tolerance: componentwise GEMM criterion `|D - exact| ≤ √EPS · scale` (Higham §3.5 / BLAS `dblat3`)
            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
                scale     := (|old(state)| + |input.codes.epilogue.alpha| * gemm(.normal, GemmIn.abs(.normal, Fp8Fp4In.dequant(.normal, input))))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent    := (N, M)
                swizzle   := kSwizzleCDMode
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .kGroupedContiguous => with (kGranKA, kGranKB, kKAlignment, tensor_map_a, tensor_map_b,
                                       tensor_map_sfa, tensor_map_sfb, tensor_map_cd, grouped_layout,
                                       kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m,
                                       shape_n, shape_k, kNumGroups, kNumSMs, epilogue_operator_t,
                                       kNumNonEpilogueThreads, kNumEpilogueThreads,
                                       BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode,
                                       kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.codes.problem.a[g, k, m]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                           BLOCK_K)
                extent := (M, K)
                swizzle := kSwizzleAMode
                layout := m + (kStart Ks g + k) * tensor_map_a.stride[1] },
              { tensor := input.sfa[g, m, w]
                var    := tensor_map_sfa
                box    := ((BLOCK_M + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((M + 3) / 4 * 4, sfWords t K Ks KA GA)
                swizzle := 0
                layout := m + w * tensor_map_sfa.stride[1] },
              { tensor := input.codes.problem.b[g, k, n]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                           BLOCK_K)
                extent := (N, K)
                swizzle := kSwizzleBMode
                layout := n + (kStart Ks g + k) * tensor_map_b.stride[1] },
              { tensor := input.sfb[g, n, w]
                var    := tensor_map_sfb
                box    := ((BLOCK_N + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((N + 3) / 4 * 4, sfWords t K Ks KA GB)
                swizzle := 0
                layout := n + w * tensor_map_sfb.stride[1] },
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
              { tensor := GA
                var    := kGranKA },
              { tensor := GB
                var    := kGranKB },
              { tensor := KA
                var    := kKAlignment },
              { tensor := input.codes.epilogue.className
                var    := epilogue_operator_t },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              -- the host returns before launching at `m == 0 or n == 0` and at a total `k == 0`
              -- (`early_return(m, n, sum_k)`, from `k_grouped_fp8_gemm_tn_contiguous`,
              -- `csrc/apis/gemm.hpp:40,357`); each size below `2^31` (`int`s)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
                scale     := (|old(state)| + |input.codes.epilogue.alpha| * gemm(.kGroupedContiguous, GemmIn.abs(.kGroupedContiguous, Fp8Fp4In.dequant(.kGroupedContiguous, input))))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                              1)
                extent    := (N, M, G)
                swizzle   := kSwizzleCDMode
                layout    := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] } ] }
        | .batched => with (kMajorA, kMajorB, kGranKA, kGranKB, kKAlignment, tensor_map_a,
                            tensor_map_b, tensor_map_sfa, tensor_map_sfb, tensor_map_cd, kGemmType,
                            kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                            kNumGroups, kNumSMs, epilogue_operator_t,
                            kNumNonEpilogueThreads, kNumEpilogueThreads,
                            BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode,
                            kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.codes.problem.a[g, m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else if kMajorA then BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1)
                           else BLOCK_K,
                           if kMajorA then BLOCK_K
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                           1)
                extent := (if kMajorA then M else K, if kMajorA then K else M, G)
                swizzle := kSwizzleAMode
                layout := g * tensor_map_a.stride[2] +
                          (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.sfa[g, m, w]
                var    := tensor_map_sfa
                box    := ((BLOCK_M + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((M + 3) / 4 * 4, (K + 4 * kGranKA - 1) / (4 * kGranKA) * G)
                swizzle := 0
                layout := m + (g * ((K + 4 * kGranKA - 1) / (4 * kGranKA)) + w) * tensor_map_sfa.stride[1] },
              { tensor := input.codes.problem.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K,
                           if kMajorB then BLOCK_K
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                           1)
                extent := (if kMajorB then N else K, if kMajorB then K else N, G)
                swizzle := kSwizzleBMode
                layout := g * tensor_map_b.stride[2] +
                          (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := input.sfb[g, n, w]
                var    := tensor_map_sfb
                box    := ((BLOCK_N + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((N + 3) / 4 * 4, (K + 4 * kGranKB - 1) / (4 * kGranKB) * G)
                swizzle := 0
                layout := n + (g * ((K + 4 * kGranKB - 1) / (4 * kGranKB)) + w) * tensor_map_sfb.stride[1] },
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
              { tensor := GA
                var    := kGranKA },
              { tensor := GB
                var    := kGranKB },
              { tensor := KA
                var    := kKAlignment },
              { tensor := input.codes.epilogue.className
                var    := epilogue_operator_t },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              -- the host returns before launching at `batch_size == 0`, `m == 0 or n == 0` and at
              -- `k == 0` (`early_return`, from `fp8_einsum`, `csrc/apis/einsum.hpp:230`,
              -- `csrc/apis/gemm.hpp:20,40`); each size below `2^31` (`int`s)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (345 / 1000000) (1 / 2 ^ 126))
                scale     := (|old(state)| + |input.codes.epilogue.alpha| * gemm(.batched, GemmIn.abs(.batched, Fp8Fp4In.dequant(.batched, input))))[g, m, n]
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
      -- a, b: `torch.randn`, cast to fp8 with each block's scale its amax over the format's largest
      -- value, so within the amax (DeepGEMM tests/generators.py:357-358, :387-388, :450-451, :585-586)
    { Pre := fun _ args =>
        GemmIn.Valid(t, args.codes.problem) ∧
        (args.codes.epilogue = .quantizeToFP8 → t = .batched ∧ N % 128 = 0) ∧
        GemmIn.Within(sigmaRange, t, Fp8Fp4In.dequant(t, args)) ∧
        GemmIn.Within(448, t, args.codes.problem) ∧
        (∀ g m w (j : Fin 4), 0 ≤ args.sfa g m w / 256 ^ (j : ℕ) % 256 ∧ args.sfa g m w / 256 ^ (j : ℕ) % 256 ≤ 121) ∧
        (∀ g n w (j : Fin 4), 0 ≤ args.sfb g n w / 256 ^ (j : ℕ) % 256 ∧ args.sfb g n w / 256 ^ (j : ℕ) % 256 ≤ 121)
      -- the state after the launch: `D` with A @ Bᵀ through the epilogue at the entries the kernel
      -- writes; an m-grouped contiguous GEMM's every entry, its padding blocks' too (`mGroupedWithPadding`)
      f_machine := fun d args =>
        match t, args, d with
        | .mGroupedContiguous, args, _ =>
          let product := mGroupedWithPadding(Fp8Fp4In.dequant(.mGroupedContiguous, args))
          match args.codes.epilogue with
          | .scaleByAlpha alpha => alpha * product
          | _ => product
        | t, args, d =>
          let product := gemm(t, Fp8Fp4In.dequant(t, args))
          let value : Tensor 𝕜 [t.dGroups G, M, N] :=
            match args.codes.epilogue with
            | .scaleByAlpha alpha => alpha * product
            | _ => product
          stored(t, args.codes.problem, value, d)
      -- the kernel's own arguments, as above; `grouped_layout` is the m-grouped GEMMs' groups of each
      -- row or rows of each group (`masked_m`), their blocks of `BLOCK_M` rows the kernel's; an
      -- m-grouped GEMM's `a` K-major (`csrc/apis/gemm.hpp:196`), a masked one's groups following each
      -- other in its outer dimension (`g * M + m`), `b`'s and `sfb`'s groups in their outer dimension
      -- (`make_tma_b_desc`'s `num_groups`, `make_tma_sf_desc`'s); the maps as above
      -- (`sm100_fp8_fp4_gemm_1d1d.hpp:209-229, 280-300`)
      Layout := match t with
        | .normal => with (kMajorA, kMajorB, kGranKA, kGranKB, kKAlignment, tensor_map_a,
                           tensor_map_b, tensor_map_sfa, tensor_map_sfb, tensor_map_cd, kGemmType,
                           kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                           kNumGroups, kNumSMs, epilogue_operator_t,
                           kNumNonEpilogueThreads, kNumEpilogueThreads,
                           BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode,
                           kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.codes.problem.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else if kMajorA then BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1)
                           else BLOCK_K,
                           if kMajorA then BLOCK_K
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
                extent := (if kMajorA then M else K, if kMajorA then K else M)
                swizzle := kSwizzleAMode
                layout := (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.sfa[g, m, w]
                var    := tensor_map_sfa
                box    := ((BLOCK_M + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((M + 3) / 4 * 4, (K + 4 * kGranKA - 1) / (4 * kGranKA))
                swizzle := 0
                layout := m + w * tensor_map_sfa.stride[1] },
              { tensor := input.codes.problem.b[n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K,
                           if kMajorB then BLOCK_K
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
                extent := (if kMajorB then N else K, if kMajorB then K else N)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := input.sfb[g, n, w]
                var    := tensor_map_sfb
                box    := ((BLOCK_N + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((N + 3) / 4 * 4, (K + 4 * kGranKB - 1) / (4 * kGranKB))
                swizzle := 0
                layout := n + w * tensor_map_sfb.stride[1] },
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
              { tensor := GA
                var    := kGranKA },
              { tensor := GB
                var    := kGranKB },
              { tensor := KA
                var    := kKAlignment },
              { tensor := input.codes.epilogue.className
                var    := epilogue_operator_t },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              -- as with accumulation (`csrc/apis/gemm.hpp:20,40,109`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.codes.epilogue.alpha| * gemm(.normal, GemmIn.abs(.normal, Fp8Fp4In.dequant(.normal, input))))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent    := (N, M)
                swizzle   := kSwizzleCDMode
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .mGroupedContiguous => with (kMajorB, kGranKA, kGranKB, kKAlignment, BLOCK_M, grouped_layout,
                                       tensor_map_a, tensor_map_b, tensor_map_sfa, tensor_map_sfb,
                                       tensor_map_cd, kGemmType, kWithAccumulation, SHAPE_M,
                                       SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k, kNumGroups,
                                       kNumSMs, epilogue_operator_t,
                                       kNumNonEpilogueThreads, kNumEpilogueThreads,
                                       BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode,
                                       kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.codes.problem.a[m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else BLOCK_K,
                           BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
                extent := (K, M)
                swizzle := kSwizzleAMode
                layout := m * tensor_map_a.stride[1] + k },
              { tensor := input.sfa[g, m, w]
                var    := tensor_map_sfa
                box    := ((BLOCK_M + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((M + 3) / 4 * 4, (K + 4 * kGranKA - 1) / (4 * kGranKA))
                swizzle := 0
                layout := m + w * tensor_map_sfa.stride[1] },
              { tensor := input.codes.problem.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K,
                           if kMajorB then BLOCK_K
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
                extent := (if kMajorB then N else K, (if kMajorB then K else N) * G)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + (g * K + k) * tensor_map_b.stride[1]
                           else (g * N + n) * tensor_map_b.stride[1] + k) },
              { tensor := input.sfb[g, n, w]
                var    := tensor_map_sfb
                box    := ((BLOCK_N + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((N + 3) / 4 * 4, (K + 4 * kGranKB - 1) / (4 * kGranKB) * G)
                swizzle := 0
                layout := n + (g * ((K + 4 * kGranKB - 1) / (4 * kGranKB)) + w) * tensor_map_sfb.stride[1] },
              { tensor := input.codes.problem.grouped_layout[m]
                var    := grouped_layout
                layout := m },
              { tensor := input.codes.problem.mk_alignment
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
              { tensor := GA
                var    := kGranKA },
              { tensor := GB
                var    := kGranKB },
              { tensor := KA
                var    := kKAlignment },
              { tensor := input.codes.epilogue.className
                var    := epilogue_operator_t },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              -- rows, columns and a reduction: `n > 0 and k > 0` asserted, the host returns before
              -- launching at `m == 0` (`m_grouped_fp8_fp4_gemm_nt_contiguous`, `csrc/apis/gemm.hpp:208,226`);
              -- each size below `2^31` (`int`s, `csrc/utils/layout.hpp:53`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.codes.epilogue.alpha| * mGroupedWithPadding(GemmIn.abs(.mGroupedContiguous, Fp8Fp4In.dequant(.mGroupedContiguous, input))))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent    := (N, M)
                swizzle   := kSwizzleCDMode
                layout    := m * tensor_map_cd.stride[1] + n } ] }
        | .mGroupedMasked => with (kMajorB, kGranKA, kGranKB, kKAlignment, BLOCK_M, grouped_layout,
                                   tensor_map_a, tensor_map_b, tensor_map_sfa, tensor_map_sfb,
                                   tensor_map_cd, kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N,
                                   SHAPE_K, shape_m, shape_n, shape_k, kNumGroups, kNumSMs,
                                   epilogue_operator_t, kNumNonEpilogueThreads, kNumEpilogueThreads,
                                   BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode, kSwizzleCDMode,
                                   kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.codes.problem.a[g, m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else BLOCK_K,
                           BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1))
                extent := (K, M * G)
                swizzle := kSwizzleAMode
                layout := (g * M + m) * tensor_map_a.stride[1] + k },
              { tensor := input.sfa[g, m, w]
                var    := tensor_map_sfa
                box    := ((BLOCK_M + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((M + 3) / 4 * 4, (K + 4 * kGranKA - 1) / (4 * kGranKA) * G)
                swizzle := 0
                layout := m + (g * ((K + 4 * kGranKA - 1) / (4 * kGranKA)) + w) * tensor_map_sfa.stride[1] },
              { tensor := input.codes.problem.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K,
                           if kMajorB then BLOCK_K
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast))
                extent := (if kMajorB then N else K, (if kMajorB then K else N) * G)
                swizzle := kSwizzleBMode
                layout := (if kMajorB then n + (g * K + k) * tensor_map_b.stride[1]
                           else (g * N + n) * tensor_map_b.stride[1] + k) },
              { tensor := input.sfb[g, n, w]
                var    := tensor_map_sfb
                box    := ((BLOCK_N + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((N + 3) / 4 * 4, (K + 4 * kGranKB - 1) / (4 * kGranKB) * G)
                swizzle := 0
                layout := n + (g * ((K + 4 * kGranKB - 1) / (4 * kGranKB)) + w) * tensor_map_sfb.stride[1] },
              { tensor := input.codes.problem.masked_m[g]
                var    := grouped_layout
                layout := g },
              { tensor := input.codes.problem.block_m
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
              { tensor := GA
                var    := kGranKA },
              { tensor := GB
                var    := kGranKB },
              { tensor := KA
                var    := kKAlignment },
              { tensor := input.codes.epilogue.className
                var    := epilogue_operator_t },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              -- `m > 0 and n > 0 and k > 0` asserted (`m_grouped_fp8_fp4_gemm_nt_masked`,
              -- `csrc/apis/gemm.hpp:294`); each size below `2^31` (`int`s)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.codes.epilogue.alpha| * gemm(.mGroupedMasked, GemmIn.abs(.mGroupedMasked, Fp8Fp4In.dequant(.mGroupedMasked, input))))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128))
                extent    := (N, M * G)
                swizzle   := kSwizzleCDMode
                layout    := (g * M + m) * tensor_map_cd.stride[1] + n } ] }
        | .kGroupedContiguous => with (kGranKA, kGranKB, kKAlignment, tensor_map_a, tensor_map_b,
                                       tensor_map_sfa, tensor_map_sfb, tensor_map_cd, grouped_layout,
                                       kGemmType, kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m,
                                       shape_n, shape_k, kNumGroups, kNumSMs, epilogue_operator_t,
                                       kNumNonEpilogueThreads, kNumEpilogueThreads,
                                       BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode,
                                       kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.codes.problem.a[g, k, m]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                           BLOCK_K)
                extent := (M, K)
                swizzle := kSwizzleAMode
                layout := m + (kStart Ks g + k) * tensor_map_a.stride[1] },
              { tensor := input.sfa[g, m, w]
                var    := tensor_map_sfa
                box    := ((BLOCK_M + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((M + 3) / 4 * 4, sfWords t K Ks KA GA)
                swizzle := 0
                layout := m + w * tensor_map_sfa.stride[1] },
              { tensor := input.codes.problem.b[g, k, n]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                           BLOCK_K)
                extent := (N, K)
                swizzle := kSwizzleBMode
                layout := n + (kStart Ks g + k) * tensor_map_b.stride[1] },
              { tensor := input.sfb[g, n, w]
                var    := tensor_map_sfb
                box    := ((BLOCK_N + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((N + 3) / 4 * 4, sfWords t K Ks KA GB)
                swizzle := 0
                layout := n + w * tensor_map_sfb.stride[1] },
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
              { tensor := GA
                var    := kGranKA },
              { tensor := GB
                var    := kGranKB },
              { tensor := KA
                var    := kKAlignment },
              { tensor := input.codes.epilogue.className
                var    := epilogue_operator_t },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              -- as with accumulation (`csrc/apis/gemm.hpp:40,357`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.codes.epilogue.alpha| * gemm(.kGroupedContiguous, GemmIn.abs(.kGroupedContiguous, Fp8Fp4In.dequant(.kGroupedContiguous, input))))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                              1)
                extent    := (N, M, G)
                swizzle   := kSwizzleCDMode
                layout    := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] } ] }
        | .batched => with (kMajorA, kMajorB, kGranKA, kGranKB, kKAlignment, tensor_map_a,
                            tensor_map_b, tensor_map_sfa, tensor_map_sfb, tensor_map_cd, kGemmType,
                            kWithAccumulation, SHAPE_M, SHAPE_N, SHAPE_K, shape_m, shape_n, shape_k,
                            kNumGroups, kNumSMs, epilogue_operator_t,
                            kNumNonEpilogueThreads, kNumEpilogueThreads,
                            BLOCK_M, BLOCK_N, BLOCK_K, kSwizzleAMode, kSwizzleBMode,
                            kSwizzleCDMode, kIsMulticastOnA, kNumMulticast, kSwapAB)
          { inputs := [
              { tensor := input.codes.problem.a[g, m, k]
                var    := tensor_map_a
                box    := (if kSwizzleAMode then kSwizzleAMode / tensor_map_a.elementBytes
                           else if kMajorA then BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1)
                           else BLOCK_K,
                           if kMajorA then BLOCK_K
                           else BLOCK_M / (if kIsMulticastOnA then kNumMulticast else 1),
                           1)
                extent := (if kMajorA then M else K, if kMajorA then K else M, G)
                swizzle := kSwizzleAMode
                layout := g * tensor_map_a.stride[2] +
                          (if kMajorA then m + k * tensor_map_a.stride[1]
                           else m * tensor_map_a.stride[1] + k) },
              { tensor := input.sfa[g, m, w]
                var    := tensor_map_sfa
                box    := ((BLOCK_M + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((M + 3) / 4 * 4, (K + 4 * kGranKA - 1) / (4 * kGranKA) * G)
                swizzle := 0
                layout := m + (g * ((K + 4 * kGranKA - 1) / (4 * kGranKA)) + w) * tensor_map_sfa.stride[1] },
              { tensor := input.codes.problem.b[g, n, k]
                var    := tensor_map_b
                box    := (if kSwizzleBMode then kSwizzleBMode / tensor_map_b.elementBytes
                           else if kMajorB then BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast)
                           else BLOCK_K,
                           if kMajorB then BLOCK_K
                           else BLOCK_N / (if kIsMulticastOnA then 1 else kNumMulticast),
                           1)
                extent := (if kMajorB then N else K, if kMajorB then K else N, G)
                swizzle := kSwizzleBMode
                layout := g * tensor_map_b.stride[2] +
                          (if kMajorB then n + k * tensor_map_b.stride[1]
                           else n * tensor_map_b.stride[1] + k) },
              { tensor := input.sfb[g, n, w]
                var    := tensor_map_sfb
                box    := ((BLOCK_N + 127) / 128 * 128, BLOCK_K / 128)
                extent := ((N + 3) / 4 * 4, (K + 4 * kGranKB - 1) / (4 * kGranKB) * G)
                swizzle := 0
                layout := n + (g * ((K + 4 * kGranKB - 1) / (4 * kGranKB)) + w) * tensor_map_sfb.stride[1] },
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
              { tensor := GA
                var    := kGranKA },
              { tensor := GB
                var    := kGranKB },
              { tensor := KA
                var    := kKAlignment },
              { tensor := input.codes.epilogue.className
                var    := epilogue_operator_t },
              { grid := (kNumSMs, 1, 1) },
              { block := (kNumNonEpilogueThreads + kNumEpilogueThreads, 1, 1) },
              -- as with accumulation (`csrc/apis/einsum.hpp:230`, `csrc/apis/gemm.hpp:20,40`)
              { holds := 0 < shape_m ∧ 0 < shape_n ∧ 0 < shape_k ∧ shape_m < 2147483648 ∧ shape_n < 2147483648 ∧
                         shape_k < 2147483648 } ]

            outputs := [
              { tensor    := state[g, m, n]
                tolerance := (.scaled (88 / 1000) (1 / 2 ^ 126))
                scale     := (|input.codes.epilogue.alpha| * gemm(.batched, GemmIn.abs(.batched, Fp8Fp4In.dequant(.batched, input))))[g, m, n]
                var       := tensor_map_cd
                box       := (if kSwizzleCDMode then kSwizzleCDMode / tensor_map_cd.elementBytes
                              else BLOCK_N,
                              (if kSwapAB then 16 else if BLOCK_M < 128 then BLOCK_M else 128),
                              1)
                extent    := (N, M, G)
                swizzle   := kSwizzleCDMode
                layout    := n + m * tensor_map_cd.stride[1] + g * tensor_map_cd.stride[2] } ] } }

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_fp8_fp4_gemm_1d1d
