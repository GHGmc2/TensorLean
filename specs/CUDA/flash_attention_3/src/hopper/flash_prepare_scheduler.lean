import Spec

/-!
# `flash_attention_3/src/hopper/flash_prepare_scheduler.cu`

## `cub::EmptyKernel`

CUB's empty kernel (`cub/util_device.cuh:90`, CUDA 12.9), compiled into each file that includes CUB:
`PtxVersionUncached` (`:296`) reads the device's PTX version from its attributes and never launches
it. It does nothing.

## `prepare_varlen_num_blocks_kernel` (`:43`)

The varlen forward's scheduler metadata, a batch `b` each: its blocks of query rows
`num_m_blocks = cdiv(seqlen_q, kBlockM)` (rows `seqlen_q · qhead_per_khead` with `packgqa`), its
splits `num_splits_dynamic` (one where the launch has more than one CTA or one split is allowed,
else its key blocks `cdiv(seqlen_k, kBlockN)` over `blocks_per_sm`, the launch's blocks with a 10%
margin a multiprocessor, between 1 and `num_splits_static`), and its heads that fit in the L2
`num_nheads_in_l2` (from its key blocks a split). With `Sort` each CTA's 992 batches are sorted by
key blocks a split, most first (causal: by `n · kBlockN - m · kBlockM`), stably
(`cub::BlockMergeSort::Sort`, whose `StableSort` is `Sort`, `cub/block/block_merge_sort.cuh:514`),
and the metadata stored at the sorted position, with `varlen_batch_idx` the batch there. The
forward's tile counter `tile_count_semaphore` is set to 0.
-/

noncomputable section

namespace CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler

open Spec Numerics

@[kernel "cub::CUB_200802_SM_900::EmptyKernel"]
def EmptyKernel_spec : KernelSpec Unit Unit where
  Layout := with (gridDim)
    { inputs := [
        { holds := 0 < gridDim.x ∧ 0 < gridDim.y ∧ 0 < gridDim.z } ] }

/-- Each batch's rows and the forward's tiling (`prepare_varlen_num_blocks`, `:219`): `seqlen_k` the
key rows the forward reads, `seqlen_k - leftpad_k + seqlen_k_new` (`:118`); `enable_pdl` lets the
forward launch early (`launch_dependent_grids`, `:72`), no memory's value. -/
structure PrepareVarlen_In (B : ℕ) where
  seqlen_q : Tensor ℕ [B]
  seqlen_k : Tensor ℕ [B]
  kBlockM : ℕ
  kBlockN : ℕ
  qhead_per_khead : ℕ
  num_head : ℕ
  num_sm : ℕ
  num_splits_static : ℕ
  max_kvblocks_in_l2 : ℤ
  is_causal : Bool
  packgqa : Bool
  «Sort» : Bool
  enable_pdl : Bool

/-- The metadata, a batch each; `varlen_batch_idx` (with `Sort`), `num_nheads_in_l2` and
`tile_count_semaphore` where the host gives them (`flash_api.cpp:1019`–`:1024`). -/
structure PrepareVarlen_State (B : ℕ) where
  num_splits_dynamic : Tensor ℤ [B]
  num_m_blocks : Tensor ℤ [B]
  varlen_batch_idx : Option (Tensor ℤ [B])
  num_nheads_in_l2 : Option (Tensor ℤ [B])
  tile_count_semaphore : Option ℤ

section
variable {B : ℕ} (input : PrepareVarlen_In B)

/-- Batch `b`'s blocks of query rows (`get_num_m_blocks`, `:81`). -/
def numMBlocks (b : Fin B) : ℕ :=
  ((if input.packgqa then input.seqlen_q[b] * input.qhead_per_khead else input.seqlen_q[b])
    + input.kBlockM - 1) / input.kBlockM

/-- Batch `b`'s blocks of key rows (`get_num_n_blocks`, `:97`). -/
def numNBlocks (b : Fin B) : ℕ := (input.seqlen_k[b] + input.kBlockN - 1) / input.kBlockN

/-- `blocks_per_sm = ceilf(float(total_blocks) * 1.1f * float(num_head) / float(num_sm))` (`:156`): the
launch's blocks (one CTA, `B ≤ 992`) with a 10% margin a multiprocessor, `⌈total · 1.1 · num_head / num_sm⌉`
of reals. The kernel computes it in `float` (`fp32` products, `1.1f`, and under `--use_fast_math`,
`setup.py:668`, an approximate division, `div.approx.ftz.f32`): their rounding the numerics' (where the exact
quotient is within it of an integer, the kernel's ceiling may be one off this one). -/
def blocksPerSm : ℤ :=
  let total := ∑ b, numMBlocks input b * numNBlocks input b
  ⌈(total : ℝ) * 1.1 * (input.num_head : ℝ) / (input.num_sm : ℝ)⌉

/-- Batch `b`'s splits (`num_splits_dynamic`, `:140`). -/
def numSplits (b : Fin B) : ℤ :=
  if 992 < B ∨ input.num_splits_static = 1 then 1
  else max (min (((numNBlocks input b : ℤ) + blocksPerSm input - 1) / blocksPerSm input)
              input.num_splits_static) 1

/-- Batch `b`'s key blocks a split, `cdiv(num_n_blocks, num_splits_dynamic)` (`:160`). -/
def numNBlocksSplit (b : Fin B) : ℤ := (numNBlocks input b + numSplits input b - 1) / numSplits input b

/-- Batch `b`'s heads in the L2, from its key blocks a split, at least one (`get_nheads_in_l2`, `:130`,
`:200`, `:208`). -/
def numHeadsInL2 (b : Fin B) : ℤ :=
  let n_blocks := max (numNBlocksSplit input b) 1
  let l2 := input.max_kvblocks_in_l2
  min ((if n_blocks * 16 ≤ l2 then 16 else if n_blocks * 8 ≤ l2 then 8 else if n_blocks * 4 ≤ l2 then 4
        else if n_blocks * 2 ≤ l2 then 2 else 1) * (if input.packgqa then 1 else input.qhead_per_khead))
      input.num_head

/-- Batch `b`'s sort key (`:164`): its key blocks a split; causal, its key rows less its query rows,
in blocks (`n · kBlockN - m · kBlockM`). -/
def sortKey (b : Fin B) : ℤ :=
  if input.is_causal then numNBlocksSplit input b * input.kBlockN - numMBlocks input b * input.kBlockM
  else numNBlocksSplit input b

/-- Batch `b`'s position sorted (`:179`, `:197`): its CTA's first batch (`blockIdx.x · 992`), then the
batches of its CTA before it, those of a larger key, or of its key and smaller. -/
def sortedPosition (b : Fin B) : ℕ :=
  992 * ((b : ℕ) / 992) + ∑ b' : Fin B,
    if (b' : ℕ) / 992 = (b : ℕ) / 992 ∧
       (sortKey input b < sortKey input b' ∨ (sortKey input b' = sortKey input b ∧ (b' : ℕ) < (b : ℕ)))
    then 1 else 0

/-- A batch's value `value` at its position: sorted with `Sort`, else its own. -/
def atPosition (value : Fin B → ℤ) (position : Fin B) : ℤ :=
  if input.«Sort» then ∑ b, if sortedPosition input b = (position : ℕ) then value b else 0
  else value position

end

section
variable (B : ℕ)

local notation "In" => PrepareVarlen_In B
local notation "State" => PrepareVarlen_State B

@[kernel "flash::prepare_varlen_num_blocks_kernel"]
def prepare_varlen_num_blocks_kernel_spec : KernelSpec In Unit State where
  -- the tile sizes (`tile_size_fwd_sm90`), the heads (`num_heads % num_heads_k == 0`,
  -- `flash_api.cpp:781`; `qhead_per_khead = cdiv(h, h_k)`, `flash_prepare_scheduler.cu:221`), the
  -- SMs the forward may use (`multiProcessorCount - sm_margin`, `flash_api.cpp:599`) and the splits
  -- (`num_splits <= 0 ? get_num_splits(params) : num_splits`, `:983`) all positive; the weakest bounds
  -- under which the kernel's `int` arithmetic does not overflow: a batch's rows plus a block (`seqlen
  -- *= qhead_per_khead`, `seqlen + divisor - 1`, `:92`, `:94`, `:118`, `:120`, also the FastDivmods'
  -- dividends below `2^31`), its key blocks by 16 (`n_blocks * 16`, `:131`), the heads by 16 (`:136`),
  -- and where the splits are computed the launch's blocks (`total_blocks`, `:146`), `blocks_per_sm` (its
  -- `static_cast<int>`, `:156`) and a batch's key blocks plus it (`:158`)
  Pre _ (input : In) : Prop :=
    0 < input.kBlockM ∧ 0 < input.kBlockN ∧ 0 < input.num_head ∧ 0 < input.qhead_per_khead ∧
    0 < input.num_sm ∧ 0 < input.num_splits_static ∧ 16 * input.qhead_per_khead < 2 ^ 31 ∧
    (∀ b, (if input.packgqa then input.seqlen_q[b] * input.qhead_per_khead else input.seqlen_q[b])
            + input.kBlockM ≤ 2 ^ 31 ∧
          input.seqlen_k[b] + input.kBlockN ≤ 2 ^ 31 ∧ 16 * numNBlocks input b < 2 ^ 31) ∧
    (¬ (992 < B ∨ input.num_splits_static = 1) →
      ∑ b, numMBlocks input b * numNBlocks input b < 2 ^ 31 ∧ blocksPerSm input < 2 ^ 31 ∧
      ∀ b, (numNBlocks input b : ℤ) + blocksPerSm input ≤ 2 ^ 31)
  -- the metadata at each batch's position, and the tile counter 0 (`:77`)
  f_machine (state : State) (input : In) : State :=
    { num_splits_dynamic := atPosition input (numSplits input)
      num_m_blocks := atPosition input fun b => numMBlocks input b
      varlen_batch_idx := state.varlen_batch_idx.map fun _ => atPosition input fun b => (b : ℤ)
      num_nheads_in_l2 := state.num_nheads_in_l2.map fun _ => atPosition input (numHeadsInL2 input)
      tile_count_semaphore := state.tile_count_semaphore.map fun _ => 0 }
  -- the kernel's arguments as `prepare_varlen_num_blocks` passes them (`:232`): a batch's query rows
  -- `seqused_q[b]`, else `cu_seqlens_q[b + 1] - cu_seqlens_q[b]`, else `seqlen_q_static` (`:83`), its key
  -- rows alike, less `leftpad_k_ptr[b]`, plus the new rows (`:98`–`:118`); `cdiv(b, 992)` CTAs of
  -- `32 · NumWarps` threads, `NumWarps` the least power of two from 1 to 32 at least `cdiv(b, 31)`
  -- (`NUM_WARP_SWITCH`, `static_switch.h:183`; `:222`); `Sort` the host's `varlen_sort_batches`
  -- (`BOOL_SWITCH`, `:230`), with it `varlen_batch_idx_ptr` given, else null (`flash_api.cpp:1021`).
  -- The metadata vectors are one allocation, `b_rounded = round_multiple(b, 4) ≥ b` apart
  -- (`flash_api.cpp:996`, `:1019`–`:1024`): different pointers' cells apart.
  Layout := with (seqlen_q_static, seqlen_k_static, seqlen_k_new_static, cu_seqlens_q, cu_seqlens_k,
                  cu_seqlens_k_new, seqused_q, seqused_k, leftpad_k_ptr, num_batch, num_head,
                  qhead_per_khead, num_sm, num_splits_static, blockm_divmod, blockn_divmod,
                  tile_count_semaphore, num_m_blocks_ptr, num_splits_dynamic_ptr, varlen_batch_idx_ptr,
                  num_nheads_in_l2_ptr, is_causal, packgqa, max_kvblocks_in_l2, NumWarps, «Sort», enable_pdl)
    { inputs := [
        { tensor := input.seqlen_q[b]
          var    := (if seqused_q then
                       seqused_q[b]
                     else if cu_seqlens_q then
                       cu_seqlens_q[(b : ℕ) + 1] - cu_seqlens_q[b]
                     else
                       seqlen_q_static) },
        { tensor := input.seqlen_k[b]
          var    := ((if seqused_k then
                        seqused_k[b]
                      else if cu_seqlens_k then
                        cu_seqlens_k[(b : ℕ) + 1] - cu_seqlens_k[b]
                      else
                        seqlen_k_static)
                     - (if leftpad_k_ptr then leftpad_k_ptr[b] else 0)
                     + (if cu_seqlens_k_new then
                          cu_seqlens_k_new[(b : ℕ) + 1] - cu_seqlens_k_new[b]
                        else
                          seqlen_k_new_static)) },
        { tensor := input.kBlockM
          var    := blockm_divmod.divisor },
        { tensor := input.kBlockN
          var    := blockn_divmod.divisor },
        { holds := Layout.Expr.fastDivmod blockm_divmod },
        { holds := Layout.Expr.fastDivmod blockn_divmod },
        { tensor := input.qhead_per_khead
          var    := qhead_per_khead },
        { tensor := input.num_head
          var    := num_head },
        { tensor := input.num_sm
          var    := num_sm },
        { tensor := input.num_splits_static
          var    := num_splits_static },
        { tensor := input.max_kvblocks_in_l2
          var    := max_kvblocks_in_l2 },
        { tensor := input.is_causal
          var    := is_causal },
        { tensor := input.packgqa
          var    := packgqa },
        { tensor := input.«Sort»
          var    := «Sort» },
        { tensor := input.enable_pdl
          var    := enable_pdl },
        { tensor := B
          var    := num_batch },
        { tensor := state.varlen_batch_idx.isSome
          var    := (if varlen_batch_idx_ptr then 1 else 0) },
        { tensor := state.num_nheads_in_l2.isSome
          var    := (if num_nheads_in_l2_ptr then 1 else 0) },
        { tensor := state.tile_count_semaphore.isSome
          var    := (if tile_count_semaphore then 1 else 0) },
        { holds := (if «Sort» then varlen_batch_idx_ptr ≠ 0 else varlen_batch_idx_ptr = 0) },
        { holds := num_batch ≤ 31 * NumWarps ∨ NumWarps = 32 },
        -- each thread's batch an `int`: its CTA's first `blockIdx.x · 992` plus `threadIdx.x` (sorting,
        -- `:197`) or `31 · warp + lane` (`:125`), at most the last CTA's first plus `32 · NumWarps - 1`;
        -- the weakest bound under which it does not overflow (past it the last CTA's threads past the
        -- batches wrap to negative batches, which pass `batch_idx < num_batch` and are stored at)
        { holds := ((num_batch + 991) / 992 - 1) * 992 + 32 * NumWarps ≤ 2147483648 },
        { grid := ((num_batch + 991) / 992, 1, 1) },
        { block := (32 * NumWarps, 1, 1) } ]

      outputs := [
        { tensor := state.num_splits_dynamic[b]
          var    := num_splits_dynamic_ptr
          layout := b },
        { tensor := state.num_m_blocks[b]
          var    := num_m_blocks_ptr
          layout := b },
        { tensor := state.varlen_batch_idx.entries[b]
          var    := varlen_batch_idx_ptr
          layout := b },
        { tensor := state.num_nheads_in_l2.entries[b]
          var    := num_nheads_in_l2_ptr
          layout := b },
        { tensor := state.tile_count_semaphore.entries
          var    := tile_count_semaphore
          layout := 0 } ] }

end

end CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler
