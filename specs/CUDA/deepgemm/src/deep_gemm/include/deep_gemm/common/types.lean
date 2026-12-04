import Spec

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/common/types.cuh`

The GEMMs of DeepGEMM, `D = C + A @ B.T`, as the reference (`tests/generators.py`) computes them,
for each `GemmType` (`M = m`, `N = n`, `K = k`, `G = num_groups`):

* normal: `a [M, K]`, `b [N, K]`; `D = a @ b.T`;
* m-grouped contiguous: `a [M, K]`, `b [G, N, K]`, the group `g` of each row `m`;
  `D[m] = a[m] @ b[g].T`;
* m-grouped masked: `a [G, M, K]`, `b [G, N, K]`, `masked_m [G]`; `D[g, m] = a[g, m] @ b[g].T` for
  `m < masked_m[g]`;
* k-grouped contiguous: the `K` split into `G` groups of `Ks g` (`ks`), group `g`'s rows of
  `a [K, M]`, `b [K, N]` its `a [Ks g, M]`, `b [Ks g, N]`; `D[g] = a[g].T @ b[g]`;
* batched: `a [G, M, K]`, `b [G, N, K]`; `D[g] = a[g] @ b[g].T`.

An fp8 or fp4 operand is its dequantized value: its values times their block scales (`recipe`). The
scales, their granularity and packing, and the operands' major order are storage formats.

`D` has a group dimension, of one group for normal and m-grouped contiguous GEMMs. With `c` the host
copies it into `D` and the kernel adds to `D` (`kWithAccumulation`), so `D` is the kernel's state;
only normal, k-grouped and batched GEMMs accumulate. Otherwise `D` is an output, unspecified at the
padding rows of an m-grouped GEMM (`valid_mask`).
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types

open Spec

variable {𝕜 : Type} [Field 𝕜]

inductive GemmType
  | normal
  | mGroupedContiguous
  | mGroupedMasked
  | kGroupedContiguous
  | batched
  deriving DecidableEq

/-- The kernel's `GemmType` value (`types.cuh:13`). -/
def GemmType.code : GemmType → ℕ
  | .normal => 0
  | .mGroupedContiguous => 1
  | .mGroupedMasked => 2
  | .kGroupedContiguous => 3
  | .batched => 4

/-- The groups of `D`. -/
abbrev GemmType.dGroups (G : ℕ) : GemmType → ℕ
  | .normal => 1
  | .mGroupedContiguous => 1
  | .mGroupedMasked => G
  | .kGroupedContiguous => G
  | .batched => G

structure NormalIn (𝕜 : Type) (M N K : ℕ) where
  a : Tensor 𝕜 [M, K]
  b : Tensor 𝕜 [N, K]

structure MGroupedContiguousIn (𝕜 : Type) (M N K G : ℕ) where
  a : Tensor 𝕜 [M, K]
  b : Tensor 𝕜 [G, N, K]
  /-- the group of each row (`grouped_layout`), `-1` for a padding row -/
  grouped_layout : Tensor ℤ [M]
  /-- `get_mk_alignment_for_contiguous_layout()`, the kernel's `BLOCK_M` -/
  mk_alignment : ℕ

structure MGroupedMaskedIn (𝕜 : Type) (M N K G : ℕ) where
  a : Tensor 𝕜 [G, M, K]
  b : Tensor 𝕜 [G, N, K]
  masked_m : Tensor ℕ [G]
  /-- the kernel's `BLOCK_M` -/
  block_m : ℕ

/-- Group `g`'s rows of `a` and `b`, `Ks g` of them (`ks`, aligned: the gaps zero rows). -/
structure KGroupedContiguousIn (𝕜 : Type) (M N G : ℕ) (Ks : Fin G → ℕ) where
  a : (g : Fin G) → Tensor 𝕜 [Ks g, M]
  b : (g : Fin G) → Tensor 𝕜 [Ks g, N]

structure BatchedIn (𝕜 : Type) (M N K G : ℕ) where
  a : Tensor 𝕜 [G, M, K]
  b : Tensor 𝕜 [G, N, K]

/-- The operands of each `GemmType`; `Ks` the groups' `K` of a k-grouped GEMM. -/
abbrev GemmIn (𝕜 : Type) (M N K G : ℕ) (Ks : Fin G → ℕ) : GemmType → Type
  | .normal => NormalIn 𝕜 M N K
  | .mGroupedContiguous => MGroupedContiguousIn 𝕜 M N K G
  | .mGroupedMasked => MGroupedMaskedIn 𝕜 M N K G
  | .kGroupedContiguous => KGroupedContiguousIn 𝕜 M N G Ks
  | .batched => BatchedIn 𝕜 M N K G

variable {M N K G : ℕ} {Ks : Fin G → ℕ}

/-- Where group `g` of a k-grouped GEMM starts in `K`: after the groups before it. -/
def kStart (Ks : Fin G → ℕ) (g : Fin G) : ℕ := ∑ j ∈ Finset.univ.filter (· < g), Ks j

/-- The group of the block of `mk_alignment` rows that row `m` is in: that of the block's first row
(the kernel reads one group per block), `-1` for padding. -/
def MGroupedContiguousIn.blockGroup (args : MGroupedContiguousIn 𝕜 M N K G) (m : Fin M) : ℤ :=
  Tensor.getOr(args.grouped_layout, (m : ℕ) / args.mk_alignment * args.mk_alignment, -1)

/-- `A @ B.T` for each `GemmType`, as above; a row of an m-grouped contiguous GEMM with the group of
its block (`0` in a padding block). -/
def gemm : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Tensor 𝕜 [t.dGroups G, M, N]
  | .normal, args => fun _ => args.a @ args.bᵀ
  | .mGroupedContiguous, args => fun _ m =>
    if let some g := Tensor.asIndex?(G, args.blockGroup m) then args.a[m] @ (args.b[g])ᵀ else 0
  | .mGroupedMasked, args => args.a @ args.bᵀ
  | .kGroupedContiguous, args => fun g => (args.a g)ᵀ @ args.b g
  | .batched, args => args.a @ args.bᵀ

/-- The operands by magnitude, each element of `a` and `b` its absolute value: a GEMM's error scale,
`gemm(t, GemmIn.abs(t, args))` is `|A| |B|ᵀ` (Higham §3.5; reference BLAS's `dblat3`). -/
def GemmIn.abs [LinearOrder 𝕜] : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → GemmIn 𝕜 M N K G Ks t
  | .normal, args => { args with a := |args.a|, b := |args.b| }
  | .mGroupedContiguous, args => { args with a := |args.a|, b := |args.b| }
  | .mGroupedMasked, args => { args with a := |args.a|, b := |args.b| }
  | .kGroupedContiguous, args => { args with a := |args.a|, b := |args.b| }
  | .batched, args => { args with a := |args.a|, b := |args.b| }

/-- The entries of `D` the kernel writes, block by block: in an m-grouped contiguous GEMM the blocks
whose group is not padding, in a masked one the blocks of `block_m` rows that start before
`masked_m[g]` (`is_computation_valid`), and every entry otherwise. -/
def written : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Tensor Bool [t.dGroups G, M, N]
  | .mGroupedContiguous, args => fun _ m _ => 0 ≤ args.blockGroup m
  | .mGroupedMasked, args => fun g m _ => (m : ℕ) / args.block_m * args.block_m < args.masked_m[g]
  | _, _ => fun _ _ _ => true

/-- `D` after the kernel writes `value` at the entries it writes, the others as they were in
`old`. -/
def stored (t : GemmType) (args : GemmIn 𝕜 M N K G Ks t)
    (value old : Tensor 𝕜 [t.dGroups G, M, N]) :
    Tensor 𝕜 [t.dGroups G, M, N] :=
  fun g m n => if written(t, args)[g, m, n] then value[g, m, n] else old[g, m, n]

/-- The problems the kernels cover: in an m-grouped contiguous GEMM each row a group or `-1`, a row
of a group in the group of its block; in a masked one a positive `block_m` and `masked_m` at most
`M`; in a k-grouped one the groups' `K` adding up to `K` (the host's `sum_k`,
`csrc/jit_kernels/impls/sm90_fp8_gemm_1d1d.hpp:163`), each a multiple of 128 (`check_k_grouped_args`'s
`k % k_alignment == 0`, `csrc/apis/gemm.hpp:69`, its `k_alignment` a multiple of 128 at every k-grouped entry:
`:338`, `:394`, `:461`, `:691`). -/
def GemmIn.Valid : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Prop
  | .mGroupedContiguous, args =>
    0 < args.mk_alignment ∧ ∀ m,
      (args.grouped_layout[m] = -1 ∨ (0 ≤ args.grouped_layout[m] ∧ args.grouped_layout[m] < G)) ∧
      (0 ≤ args.grouped_layout[m] → args.blockGroup m = args.grouped_layout[m])
  | .mGroupedMasked, args => 0 < args.block_m ∧ ∀ g, args.masked_m[g] ≤ M
  | .kGroupedContiguous, _ => ∑ g, Ks g = K ∧ ∀ g, Ks g % 128 = 0
  | _, _ => True

/-- The operands within `r`, entry by entry: the range a spec's `Pre` gives them. -/
def GemmIn.Within [LinearOrder 𝕜] (r : 𝕜) : (t : GemmType) → GemmIn 𝕜 M N K G Ks t → Prop
  | .normal, args => (∀ m k, |args.a[m, k]| ≤ r) ∧ ∀ n k, |args.b[n, k]| ≤ r
  | .mGroupedContiguous, args => (∀ m k, |args.a[m, k]| ≤ r) ∧ ∀ g n k, |args.b[g, n, k]| ≤ r
  | .mGroupedMasked, args => (∀ g m k, |args.a[g, m, k]| ≤ r) ∧ ∀ g n k, |args.b[g, n, k]| ≤ r
  | .kGroupedContiguous, args => (∀ g k m, |args.a[g, k, m]| ≤ r) ∧ ∀ g k n, |args.b[g, k, n]| ≤ r
  | .batched, args => (∀ g m k, |args.a[g, m, k]| ≤ r) ∧ ∀ g n k, |args.b[g, n, k]| ≤ r

/-- `a` when the kernel accumulates into `D` (`kWithAccumulation`), `b` otherwise. -/
abbrev IfAccum (accumulate : Bool) (a b : Type) : Type :=
  match accumulate with
  | true => a
  | false => b

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
