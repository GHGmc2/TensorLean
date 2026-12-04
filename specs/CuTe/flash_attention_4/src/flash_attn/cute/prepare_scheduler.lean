import Spec
import Spec.Lowering.FastDivmodV2

/-!
# `flash_attention_4/src/flash_attn/cute/prepare_scheduler.py`

## `FlashPrepareScheduler` (`:33`)

The varlen forward's scheduler metadata, FA3's `prepare_varlen_num_blocks_kernel` in CuTe DSL, a batch `b`
each: its blocks of query rows `num_m_blocks = cdiv(seqlen_q, tile_m)` (rows `seqlen_q · qhead_per_khead`
with `packgqa`), its splits `num_splits_dynamic` (from `n_blocks_per_split` where the host gives it; else one
where the launch has more than one CTA or one split is allowed; else its key blocks `cdiv(seqlen_k, tile_n)`
over `blocks_per_sm`, the launch's blocks with a margin a multiprocessor, at most `num_splits_static`, and at
least 1 with `zfill_padded_output`), and its heads that fit in the L2 `num_nheads_in_l2` (from its key
blocks a split). The forward's tile counter `tile_count_semaphore` is set to 0. `sort` is not implemented
(`assert not sort`, `:50`): no batch order.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler

open Spec Numerics

/-- Each batch's rows and the forward's tiling: `seqlen_k` the key rows the forward reads, `seqlen_k -
leftpad_k + seqlen_k_new` (`get_num_n_blocks`, `:356`); `nheads_computed` the heads (`nheads`, the KV heads
with `packgqa`, `:63`), `max_kvblocks_in_l2` the key blocks the L2 holds (`:81`). -/
structure FlashPrepareScheduler_In (B : ℕ) where
  seqlen_q : Tensor ℕ [B]
  seqlen_k : Tensor ℕ [B]
  qhead_per_khead : ℕ
  nheads_computed : ℕ
  num_sm : ℕ
  num_splits_static : ℕ
  max_kvblocks_in_l2 : ℤ
  packgqa : Bool
  zfill_padded_output : Bool
  n_blocks_per_split : Option ℕ

/-- The metadata, a batch each, each where the host gives it (`_get_scheduler_metadata`,
interface.py:4617–4627). -/
structure FlashPrepareScheduler_State (B : ℕ) where
  num_m_blocks : Option (Tensor ℤ [B])
  num_splits_dynamic : Option (Tensor ℤ [B])
  num_nheads_in_l2 : Option (Tensor ℤ [B])
  tile_count_semaphore : Option ℤ

section
variable {B : ℕ} (tile_m tile_n : ℕ) (input : FlashPrepareScheduler_In B)

/-- Batch `b`'s blocks of query rows (`get_num_m_blocks_and_seqlen`, `:282`). -/
def numMBlocks (b : Fin B) : ℕ :=
  ((if input.packgqa then input.seqlen_q[b] * input.qhead_per_khead else input.seqlen_q[b]) + tile_m - 1) / tile_m

/-- Batch `b`'s blocks of key rows (`get_num_n_blocks`, `:320`). -/
def numNBlocks (b : Fin B) : ℕ := (input.seqlen_k[b] + tile_n - 1) / tile_n

/-- `blocks_per_sm = max(Int32(Float32(total_blocks) * sm_margin * Float32(nheads_computed) / Float32(num_sm)), 1)`
with `sm_margin = max(num_sm / 128 + 0.001, 1.1)` (`:228`): the launch's blocks (one CTA, `B ≤ 992`) with the
margin a multiprocessor, `⌊total · margin · nheads / num_sm⌋` of reals (`Int32(…)` truncates a value at least
0), at least 1. The kernel computes it in `Float32`: its rounding the numerics' (where the exact quotient is
within it of an integer, the kernel's may be one off this one). -/
def blocksPerSm : ℤ :=
  let total := ∑ b, numMBlocks tile_m input b * numNBlocks tile_n input b
  let margin : ℝ := max ((input.num_sm : ℝ) / 128 + 0.001) 1.1
  max ⌊(total : ℝ) * margin * (input.nheads_computed : ℝ) / (input.num_sm : ℝ)⌋ 1

/-- Batch `b`'s splits (`num_splits_dynamic`, `:213`–`:248`): at least 1 with `zfill_padded_output`. -/
def numSplits (b : Fin B) : ℤ :=
  let atLeastOne (s : ℤ) : ℤ := if input.zfill_padded_output then max s 1 else s
  match input.n_blocks_per_split with
  | some n => atLeastOne (min (((numNBlocks tile_n input b : ℤ) + n - 1) / n) input.num_splits_static)
  | none =>
    if 992 < B ∨ input.num_splits_static = 1 then 1
    else atLeastOne (min (((numNBlocks tile_n input b : ℤ) + blocksPerSm tile_m tile_n input - 1)
                          / blocksPerSm tile_m tile_n input) input.num_splits_static)

/-- Batch `b`'s key blocks a split, `cdiv(num_n_blocks, num_splits_dynamic)` where the splits are positive
(`:222`, `:248`). -/
def numNBlocksSplit (b : Fin B) : ℤ :=
  let s := numSplits tile_m tile_n input b
  if 0 < s then ((numNBlocks tile_n input b : ℤ) + s - 1) / s else numNBlocks tile_n input b

/-- Batch `b`'s heads in the L2, from its key blocks a split (`get_num_nheads_in_l2`, `:367`). -/
def numHeadsInL2 (b : Fin B) : ℤ :=
  let n := numNBlocksSplit tile_m tile_n input b
  let l2 := input.max_kvblocks_in_l2
  min ((if n * 16 ≤ l2 then 16 else if n * 8 ≤ l2 then 8 else if n * 4 ≤ l2 then 4
        else if n * 2 ≤ l2 then 2 else 1) * (if input.packgqa then 1 else input.qhead_per_khead))
      input.nheads_computed

end

section
variable (B tile_m tile_n : ℕ)

local notation "In" => FlashPrepareScheduler_In B
local notation "State" => FlashPrepareScheduler_State B

@[kernel "FlashPrepareScheduler"]
def FlashPrepareScheduler_spec : KernelSpec In Unit State where
  -- the tiles, heads, SMs and splits positive (`tile_size_fwd_*`, `nheads // nheads_kv`, the device's SMs, the
  -- splits at least 1, interface.py); the weakest bounds under which the kernel's `Int32` arithmetic does not
  -- overflow: a batch's rows plus a block (`seqlen * qhead_per_khead`, `+ tile - 1`, `:300`, `:362`, the
  -- FastDivmods' dividends below `2^31`), its key blocks by 16 (`:375`), the heads by 16 (`:383`), and where the
  -- splits are computed the launch's blocks (`total_blocks`, `:224`) and a batch's key blocks plus
  -- `blocks_per_sm` (`ceil_div`, `:240`)
  Pre _ (input : In) : Prop :=
    0 < tile_m ∧ 0 < tile_n ∧ 0 < input.nheads_computed ∧ 0 < input.qhead_per_khead ∧ 0 < input.num_sm ∧
    0 < input.num_splits_static ∧ 16 * input.qhead_per_khead < 2 ^ 31 ∧
    (∀ n ∈ input.n_blocks_per_split, 0 < n) ∧
    (∀ b, (if input.packgqa then input.seqlen_q[b] * input.qhead_per_khead else input.seqlen_q[b]) + tile_m ≤ 2 ^ 31 ∧
          input.seqlen_k[b] + tile_n ≤ 2 ^ 31 ∧ 16 * numNBlocks tile_n input b < 2 ^ 31) ∧
    (input.n_blocks_per_split = none → ¬ (992 < B ∨ input.num_splits_static = 1) →
      ∑ b, numMBlocks tile_m input b * numNBlocks tile_n input b < 2 ^ 31 ∧
      ∀ b, (numNBlocks tile_n input b : ℤ) + blocksPerSm tile_m tile_n input ≤ 2 ^ 31)
  -- the metadata, and the tile counter 0 (`:183`)
  f_machine (state : State) (input : In) : State :=
    { num_m_blocks := state.num_m_blocks.map fun _ => fun b => numMBlocks tile_m input b
      num_splits_dynamic := state.num_splits_dynamic.map fun _ => numSplits tile_m tile_n input
      num_nheads_in_l2 := state.num_nheads_in_l2.map fun _ => numHeadsInL2 tile_m tile_n input
      tile_count_semaphore := state.tile_count_semaphore.map fun _ => 0 }
  -- the kernel's arguments as `_get_scheduler_metadata` passes them (interface.py:4703): a batch's query rows
  -- `mSeqUsedQ[b]`, else `mCuSeqlensQ[b + 1] - mCuSeqlensQ[b]`, else `seqlen_q_static` (`:290`), its key rows
  -- alike, less `mLeftPadK[b]`, plus the new rows (`:333`–`:361`); `cdiv(num_batch, 992)` CTAs of
  -- `32 · num_warps` threads (`get_grid_shape`, `:89`), `num_warps` the least power of two at least
  -- `cdiv(num_batch, 31)`, at most 32 (interface.py:4629). The metadata vectors are tensors of their own
  -- (interface.py:4617–4627).
  -- An optional tensor `x` given or not as the DSL decides it when it compiles the kernel (`const_expr(x is not None)`):
  -- `x.given`, the binding's, not its pointer at launch.
  Layout := with (seqlen_q_static, seqlen_k_static, seqlen_k_new_static, mCuSeqlensQ, mCuSeqlensK, mCuSeqlensKNew,
                  mSeqUsedQ, mSeqUsedK, mLeftPadK, num_batch, num_sm, num_splits_static, tile_m, tile_n, tile_m_divmod,
                  tile_n_divmod, tile_count_semaphore, num_m_blocks_ptr, num_splits_dynamic_ptr,
                  num_nheads_in_l2_ptr, n_blocks_per_split, num_warps, qhead_per_khead, nheads_computed,
                  max_kvblocks_in_l2, packgqa, zfill_padded_output)
    { inputs := [
        { tensor := input.seqlen_q[b]
          var    := (if mSeqUsedQ.given then
                       mSeqUsedQ[b * mSeqUsedQ.stride[0]]
                     else if mCuSeqlensQ.given then
                       mCuSeqlensQ[((b : ℕ) + 1) * mCuSeqlensQ.stride[0]] - mCuSeqlensQ[b * mCuSeqlensQ.stride[0]]
                     else
                       seqlen_q_static) },
        { tensor := input.seqlen_k[b]
          var    := ((if mSeqUsedK.given then
                        mSeqUsedK[b * mSeqUsedK.stride[0]]
                      else if mCuSeqlensK.given then
                        mCuSeqlensK[((b : ℕ) + 1) * mCuSeqlensK.stride[0]] - mCuSeqlensK[b * mCuSeqlensK.stride[0]]
                      else
                        seqlen_k_static)
                     - (if mLeftPadK.given then mLeftPadK[b * mLeftPadK.stride[0]] else 0)
                     + (if mCuSeqlensKNew.given then
                          mCuSeqlensKNew[((b : ℕ) + 1) * mCuSeqlensKNew.stride[0]]
                          - mCuSeqlensKNew[b * mCuSeqlensKNew.stride[0]]
                        else
                          seqlen_k_new_static)) },
        { tensor := tile_m
          var    := (tile_m) },
        { tensor := tile_n
          var    := (tile_n) },
        -- (the divisors of the tiles, `FastDivmodDivisorV2(self.tile_m)`, `FastDivmodDivisorV2(self.tile_n)` (`:110`–`:111`):
        -- the kernel divides by them and adds the tiles less one, `self.tile_m - 1` (`:308`, `:362`))
        { holds := tile_m_divmod.divisor = tile_m },
        { holds := tile_n_divmod.divisor = tile_n },
        { holds := ∀ n : Fin (2 ^ 31), Layout.Expr.fastDivmodV2 tile_m_divmod (n : Layout.Expr) },
        { holds := ∀ n : Fin (2 ^ 31), Layout.Expr.fastDivmodV2 tile_n_divmod (n : Layout.Expr) },
        { holds := Layout.Expr.fastDivmodV2Encoding tile_m_divmod },
        { holds := Layout.Expr.fastDivmodV2Encoding tile_n_divmod },
        { tensor := input.qhead_per_khead
          var    := (qhead_per_khead) },
        { tensor := input.nheads_computed
          var    := (nheads_computed) },
        { tensor := input.num_sm
          var    := (num_sm) },
        { tensor := input.num_splits_static
          var    := (num_splits_static) },
        { tensor := input.max_kvblocks_in_l2
          var    := (max_kvblocks_in_l2) },
        { tensor := input.packgqa
          var    := (packgqa) },
        { tensor := input.zfill_padded_output
          var    := (zfill_padded_output) },
        { tensor := input.n_blocks_per_split.entries
          var    := n_blocks_per_split },
        { tensor := B
          var    := (num_batch) },
        { tensor := state.num_m_blocks.isSome
          var    := (if num_m_blocks_ptr.given then 1 else 0) },
        { tensor := state.num_splits_dynamic.isSome
          var    := (if num_splits_dynamic_ptr.given then 1 else 0) },
        { tensor := state.num_nheads_in_l2.isSome
          var    := (if num_nheads_in_l2_ptr.given then 1 else 0) },
        { tensor := state.tile_count_semaphore.isSome
          var    := (if tile_count_semaphore.given then 1 else 0) },
        { holds := num_batch ≤ 31 * num_warps ∨ num_warps = 32 },
        { grid := ((num_batch + 991) / 992, 1, 1) } ]

      outputs := [
        { tensor := state.num_m_blocks.entries[b]
          var    := num_m_blocks_ptr
          layout := b * num_m_blocks_ptr.stride[0] },
        { tensor := state.num_splits_dynamic.entries[b]
          var    := num_splits_dynamic_ptr
          layout := b * num_splits_dynamic_ptr.stride[0] },
        { tensor := state.num_nheads_in_l2.entries[b]
          var    := num_nheads_in_l2_ptr
          layout := b * num_nheads_in_l2_ptr.stride[0] },
        { tensor := state.tile_count_semaphore.entries
          var    := tile_count_semaphore
          layout := 0 } ] }

end

end CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler
