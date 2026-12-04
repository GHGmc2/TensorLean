import Spec

/-!
# `flash_attention_4/src/flash_attn/cute/compute_block_sparsity.py`

## `BlockSparsityKernel` (`:32`)

For each head and block of `tile_m` query rows, the blocks of `tile_n` keys whose entries (inside
the sequences) are partly masked by `mask_mod` (mask blocks) and, with `compute_full_blocks`,
not masked at all (full blocks), in increasing order; fully masked blocks are listed nowhere, and
without `compute_full_blocks` neither are full blocks. With `use_fast_sampling` the kernel decides
each block from five sample entries; that mode is not specified.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity

open Spec

structure BlockSparsityKernel_In where
  compute_full_blocks : Bool
  use_fast_sampling : Bool

/-- `(isMask, isFull)` at `[b, h, qb, kb]`: query block `qb` and key block `kb` partly masked
(mask blocks), or not masked at all (full blocks). -/
def blockKinds {B H : ℕ} (Lq Lk tileM tileN : ℕ) (mask_mod : Fin B → Fin H → Fin Lq → Fin Lk → Bool) :
    Tensor Bool [B, H, Tensor.cdiv(Lq, tileM), Tensor.cdiv(Lk, tileN)] ×
      Tensor Bool [B, H, Tensor.cdiv(Lq, tileM), Tensor.cdiv(Lk, tileN)] :=
  -- some entry of the two blocks has `mask_mod = value`
  let anyEntry (value : Bool) (b : Fin B) (h : Fin H) (qb : Fin (Tensor.cdiv(Lq, tileM)))
      (kb : Fin (Tensor.cdiv(Lk, tileN))) : Prop :=
    ∃ i : Fin Lq, ∃ j : Fin Lk, i / tileM = qb ∧ j / tileN = kb ∧ mask_mod(b, h, i, j) = value
  (fun b h qb kb => decide (anyEntry true b h qb kb ∧ anyEntry false b h qb kb),
   fun b h qb kb => decide (anyEntry true b h qb kb ∧ ¬anyEntry false b h qb kb))

/-- The blocks of a kind in a row of query blocks: their number, and the `r`-th of them in increasing order (the
block of the kind with `r` of the kind before it): `Tensor.nonzero(isKind[b, h, qb])`'s length and entry `r`, as
counts and ranks. -/
def kindCount {B H M N : ℕ} (isKind : Tensor Bool [B, H, M, N]) (b : Fin B) (h : Fin H) (qb : Fin M) : ℕ :=
  ∑ kb : Fin N, if isKind[b, h, qb, kb] then 1 else 0

/-- Block `kb`'s place among the blocks of its kind in its row: those of the kind before it. -/
def kindRank {B H M N : ℕ} (isKind : Tensor Bool [B, H, M, N]) (b : Fin B) (h : Fin H) (qb : Fin M)
    (kb : Fin N) : ℕ :=
  ∑ kb' : Fin N, if (kb' : ℕ) < kb ∧ isKind[b, h, qb, kb'] then 1 else 0

/-- The `r`-th block of the kind in its row (`0` past the last). -/
def kindAt {B H M N : ℕ} (isKind : Tensor Bool [B, H, M, N]) (b : Fin B) (h : Fin H) (qb : Fin M) (r : ℕ) : ℤ :=
  ∑ kb : Fin N, if isKind[b, h, qb, kb] ∧ kindRank isKind b h qb kb = r then (kb : ℤ) else 0

structure BlockSparsityKernel_Out (B H M : ℕ) where
  mask_block_cnt : Tensor ℕ [B, H, M]
  full_block_cnt : Option (Tensor ℕ [B, H, M])

/-- The block lists, their first `cnt` entries written: `full_block_idx` given exactly with
`compute_full_blocks`. -/
structure BlockSparsityKernel_State (B H M N : ℕ) where
  mask_block_idx : Tensor ℤ [B, H, M, N]
  full_block_idx : Option (Tensor ℤ [B, H, M, N])

section
-- `mask_mod(b, h, i, j)` as `mask_mod b h i j`: a compile-time constant (`call_mask_mod(mask_mod: cutlass.Constexpr,
-- …)`, `mask.py:24`), inlined into the PTX, a parameter as the tile is, each instance's the function it compiles
variable (B H Lq Lk tileM tileN : ℕ) (mask_mod : Fin B → Fin H → Fin Lq → Fin Lk → Bool)

local notation "In" => BlockSparsityKernel_In
local notation "Out" => BlockSparsityKernel_Out B H (Tensor.cdiv(Lq, tileM))
local notation "State" =>
  BlockSparsityKernel_State B H (Tensor.cdiv(Lq, tileM)) (Tensor.cdiv(Lk, tileN))

/-- `tile_mn = (tileM, tileN)`; the blocks of each problem `b`. -/
@[kernel "BlockSparsityKernel"]
def BlockSparsityKernel_spec : KernelSpec In Out State where
  Pre (state : State) (input : In) : Prop :=
    0 < tileM ∧ 0 < tileN ∧ ¬input.use_fast_sampling ∧
      (state.full_block_idx.isSome ↔ input.compute_full_blocks)
  -- the state after the launch: each block list's first `cnt` entries, the rest as they were
  f_machine (state : State) (input : In) : State :=
    let { compute_full_blocks, .. } := input
    let blocks := blockKinds Lq Lk tileM tileN mask_mod
    let put (old : Tensor ℤ [B, H, Tensor.cdiv(Lq, tileM), Tensor.cdiv(Lk, tileN)])
        (isKind : Tensor Bool [B, H, Tensor.cdiv(Lq, tileM), Tensor.cdiv(Lk, tileN)]) :
        Tensor ℤ [B, H, Tensor.cdiv(Lq, tileM), Tensor.cdiv(Lk, tileN)] := fun b h qb r =>
      if (r : ℕ) < kindCount isKind b h qb then kindAt isKind b h qb r else old[b, h, qb, r]
    { mask_block_idx := put state.mask_block_idx blocks.1
      full_block_idx :=
        if compute_full_blocks then state.full_block_idx.map (put · blocks.2)
        else state.full_block_idx }
  -- the outputs: the counts
  f_math (_ : State) (input : In) : Out :=
    let { compute_full_blocks, .. } := input
    let blocks := blockKinds Lq Lk tileM tileN mask_mod
    { mask_block_cnt := fun b h qb => kindCount blocks.1 b h qb
      full_block_cnt :=
        if compute_full_blocks then
          some fun b h qb => kindCount blocks.2 b h qb
        else
          none }
  -- all problems `Lq = seqlen_q` and `Lk = seqlen_k` long (no `mCuSeqlensQ`, `mCuSeqlensK`);
  -- `compute_full_blocks` is the full tensors given, and
  -- `use_fast_sampling` is the kernel's
  Layout := with (blocksparse_tensors, seqlen_q, seqlen_k, batch_size, tile_mn, compute_full_blocks,
                  use_fast_sampling)
    { inputs := [
        -- the problem: the batch and heads `mask_idx.shape[0]`, `[1]` (`:85`), the sequences' lengths (`:66`–`:67`),
        -- the tile `self.tile_mn` (`:57`; the compile call's `(tile_m, tile_n)`, `:508`)
        { tensor := B
          var    := (blocksparse_tensors.mask_block_idx.shape[0]) },
        { tensor := H
          var    := (blocksparse_tensors.mask_block_idx.shape[1]) },
        { tensor := Lq
          var    := (seqlen_q) },
        { tensor := Lk
          var    := (seqlen_k) },
        { tensor := tileM
          var    := (tile_mn[0]) },
        { tensor := tileN
          var    := (tile_mn[1]) },
        -- compiled in (`self.compute_full_blocks`, `self.use_fast_sampling`, `:56`–`:59`)
        { tensor := input.compute_full_blocks
          var    := compute_full_blocks },
        { tensor := input.use_fast_sampling
          var    := use_fast_sampling },
        -- the host's: the kernel's `batch_size` the tensors' (`:85`, `:110`); each problem's blocks of tiles
        -- (`:384`–`:385`), the tensors' last dimensions (`:432`–`:450`)
        { holds := batch_size = blocksparse_tensors.mask_block_idx.shape[0] },
        { holds := blocksparse_tensors.mask_block_idx.shape[2] = (seqlen_q + tile_mn[0] - 1) / tile_mn[0] },
        { holds := blocksparse_tensors.mask_block_idx.shape[3] = (seqlen_k + tile_mn[1] - 1) / tile_mn[1] },
        -- a CTA per query block, head and problem (`grid = [num_m_blocks, num_heads, batch_size]`, `:102`)
        { grid := (blocksparse_tensors.mask_block_idx.shape[2], blocksparse_tensors.mask_block_idx.shape[1],
                   blocksparse_tensors.mask_block_idx.shape[0]) },
        { tensor := state.mask_block_idx[b, h, m, r]
          var    := blocksparse_tensors.mask_block_idx
          layout := b * blocksparse_tensors.mask_block_idx.stride[0]
                    + h * blocksparse_tensors.mask_block_idx.stride[1]
                    + m * blocksparse_tensors.mask_block_idx.stride[2]
                    + r * blocksparse_tensors.mask_block_idx.stride[3] },
        { tensor := state.full_block_idx.entries[b, h, m, r]
          var    := blocksparse_tensors.full_block_idx
          layout := b * blocksparse_tensors.full_block_idx.stride[0]
                    + h * blocksparse_tensors.full_block_idx.stride[1]
                    + m * blocksparse_tensors.full_block_idx.stride[2]
                    + r * blocksparse_tensors.full_block_idx.stride[3] } ]

      outputs := [
        { tensor := output.mask_block_cnt[b, h, m]
          var    := blocksparse_tensors.mask_block_cnt
          layout := b * blocksparse_tensors.mask_block_cnt.stride[0]
                    + h * blocksparse_tensors.mask_block_cnt.stride[1]
                    + m * blocksparse_tensors.mask_block_cnt.stride[2] },
        { tensor := output.full_block_cnt.entries[b, h, m]
          var    := blocksparse_tensors.full_block_cnt
          layout := b * blocksparse_tensors.full_block_cnt.stride[0]
                    + h * blocksparse_tensors.full_block_cnt.stride[1]
                    + m * blocksparse_tensors.full_block_cnt.stride[2] },
        { tensor := state.mask_block_idx[b, h, m, r]
          var    := blocksparse_tensors.mask_block_idx
          layout := b * blocksparse_tensors.mask_block_idx.stride[0]
                    + h * blocksparse_tensors.mask_block_idx.stride[1]
                    + m * blocksparse_tensors.mask_block_idx.stride[2]
                    + r * blocksparse_tensors.mask_block_idx.stride[3] },
        { tensor := state.full_block_idx.entries[b, h, m, r]
          var    := blocksparse_tensors.full_block_idx
          layout := b * blocksparse_tensors.full_block_idx.stride[0]
                    + h * blocksparse_tensors.full_block_idx.stride[1]
                    + m * blocksparse_tensors.full_block_idx.stride[2]
                    + r * blocksparse_tensors.full_block_idx.stride[3] } ] }

end

end CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity
