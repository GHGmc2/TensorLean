import Spec

/-!
# `flash_attention_4/src/flash_attn/cute/cu_blocks_kernel.py`
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel

open Spec

/-! ## `CuSeqlensToBlocksKernel` (`:12`)

With `blocks[b] = cdiv(seqlen_q_multiplier · seqlen[v(b)], tile)` blocks for batch entry `b` (`v`
the virtual batch order, the identity without): `mCuBlocks[k] = blocks[:k].sum()` and
`mCuSplitsBlocks[k] = (blocks * mNumSplits[v])[:k].sum()`. -/

structure CuSeqlensToBlocksKernel_In (B : ℕ) where
  /-- the sequence length of each batch entry (`mSeqUsed`, else from `mCuSeqlens`) -/
  seqlen : Tensor ℕ [B]
  mNumSplits : Option (Tensor ℕ [B])
  mVirtualBatchIdx : Option (Tensor (Fin B) [B])

structure CuSeqlensToBlocksKernel_Out (B : ℕ) where
  mCuBlocks : Tensor ℕ [B + 1]
  mCuSplitsBlocks : Option (Tensor ℕ [B + 1])

section
variable {B : ℕ} (tile m : ℕ) (input : CuSeqlensToBlocksKernel_In B)

/-- The batch entry at virtual position `b`: `mVirtualBatchIdx[b]` where given, else `b` (`:96`–`:97`). -/
def entryOf (b : Fin B) : Fin B := if let some order := input.mVirtualBatchIdx then order[b] else b

/-- The blocks of `tile` rows of the batch entry at virtual position `b`, its rows by the multiplier
(`seqlen *= self.seqlen_q_multiplier`, `(seqlen + self.tile - 1) // self.tile`, `:104`–`:105`). -/
def numBlocks (b : Fin B) : ℕ := Tensor.cdiv(m * input.seqlen[entryOf input b], tile)

end

section
variable (B tile m : ℕ)

local notation "In" => CuSeqlensToBlocksKernel_In B
local notation "Out" => CuSeqlensToBlocksKernel_Out B

/-- `tile` and `seqlen_q_multiplier` `m`. -/
@[kernel "CuSeqlensToBlocksKernel"]
def CuSeqlensToBlocksKernel_spec : KernelSpec In Out where
  -- the tile positive; the weakest bounds under which the kernel's `Int32` arithmetic does not overflow: a batch's
  -- rows by the multiplier plus a tile (`seqlen *= self.seqlen_q_multiplier`, `(seqlen + self.tile - 1) // self.tile`,
  -- `:104`–`:105`), and the blocks of every batch (the running totals, `:111`–`:145`, each at most their sum)
  Pre _ (input : In) : Prop :=
    0 < tile ∧ (∀ b, m * input.seqlen[b] + tile ≤ 2 ^ 31) ∧ ∑ b, numBlocks tile m input b < 2 ^ 31
  f_math _ (input : In) : Out :=
    { mCuBlocks := fun k => ∑ b : Fin B with b.val < k.val, numBlocks tile m input b
      mCuSplitsBlocks :=
        if let some splits := input.mNumSplits then
          some fun k => ∑ b : Fin B with b.val < k.val, numBlocks tile m input b * splits[entryOf input b]
        else
          none }
  -- the kernel's CuTe tensors; `seqlen` from `mSeqUsed`, or the differences of `mCuSeqlens`
  Layout := with (mCuBlocks, mCuSplitsBlocks, mCuSeqlens, mSeqUsed, mNumSplits, mVirtualBatchIdx,
                  seqlen_q_multiplier, tile)
    { inputs := [
        { tensor := input.seqlen[b]
          var    := (if mSeqUsed then mSeqUsed[b * mSeqUsed.stride[0]]
                     else mCuSeqlens[((b : ℕ) + 1) * mCuSeqlens.stride[0]]
                          - mCuSeqlens[b * mCuSeqlens.stride[0]]) },
        { tensor := input.mNumSplits.entries[b]
          var    := mNumSplits
          layout := b * mNumSplits.stride[0] },
        { tensor := input.mVirtualBatchIdx.entries[b]
          var    := mVirtualBatchIdx
          layout := b * mVirtualBatchIdx.stride[0] },
        -- the batch entries, `mCuBlocks.shape[0] - 1` (`batch_size`, `:85`), and `seqlen_q_multiplier`
        { tensor := B
          var    := (mCuBlocks.shape[0] - 1) },
        { tensor := m
          var    := (seqlen_q_multiplier) },
        -- the tile, `self.tile` (`:105`)
        { tensor := tile
          var    := (tile) },
        -- one CTA (`grid=[1, 1, 1]`, `:56`)
        { grid := (1, 1, 1) } ]

      outputs := [
        { tensor := output.mCuBlocks[k]
          var    := mCuBlocks
          layout := k * mCuBlocks.stride[0] },
        { tensor := output.mCuSplitsBlocks.entries[k]
          var    := mCuSplitsBlocks
          layout := k * mCuSplitsBlocks.stride[0] } ] }

end

/-! ## `CuBlocksToBatchKernel` (`:152`)

`mBlocksToBatchIdx[n]` is the batch entry whose block range `[cu[b], cu[b + 1])` holds `n` (`B` past
the last range): the number of entries `b` with `cu[b + 1] ≤ n`. -/

structure CuBlocksToBatchKernel_In (B : ℕ) where
  mCuTotalBlocks : Tensor ℕ [B + 1]

structure CuBlocksToBatchKernel_Out (N : ℕ) where
  mBlocksToBatchIdx : Tensor ℕ [N]

section
variable (B N : ℕ)

local notation "In" => CuBlocksToBatchKernel_In B
local notation "Out" => CuBlocksToBatchKernel_Out N

/-- `mCuTotalBlocks` is nondecreasing. -/
@[kernel "CuBlocksToBatchKernel"]
def CuBlocksToBatchKernel_spec : KernelSpec In Out where
  -- the entries nondecreasing; the weakest bound on the batches under which the kernel's `Int32` arithmetic does not
  -- overflow: the search's `lo + hi` (`utils.py:972`, `lo < hi ≤ batch_size`, at most `2 B - 1`; past `2^30` the
  -- search into the last batch reaches `2^31`)
  Pre _ (input : In) : Prop := Monotone input.mCuTotalBlocks ∧ 2 * B ≤ 2 ^ 31
  f_math _ (input : In) : Out :=
    { mBlocksToBatchIdx := fun n => ∑ b : Fin B with input.mCuTotalBlocks[b.succ] ≤ n.val, 1 }
  Layout := with (mCuTotalBlocks, mBlocksToBatchIdx, num_threads)
    { inputs := [
        { tensor := input.mCuTotalBlocks[b]
          var    := mCuTotalBlocks
          layout := b * mCuTotalBlocks.stride[0] },
        { tensor := B
          var    := (mCuTotalBlocks.shape[0] - 1) },
        { tensor := N
          var    := (mBlocksToBatchIdx.shape[0]) },
        -- a thread a block index, `cdiv(num_blocks, num_threads)` CTAs (`:167`)
        { grid := ((mBlocksToBatchIdx.shape[0] + num_threads - 1) / num_threads, 1, 1) } ]

      outputs := [
        { tensor := output.mBlocksToBatchIdx[n]
          var    := mBlocksToBatchIdx
          layout := n * mBlocksToBatchIdx.stride[0] } ] }

end

end CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel
