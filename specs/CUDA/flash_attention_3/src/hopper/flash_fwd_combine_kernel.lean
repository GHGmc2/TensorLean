import Spec

/-!
# `flash_attention_3/src/hopper/flash_fwd_combine_kernel.h`

## `FlashAttnFwdCombine` (`:26`)

`softmax_lse = logsumexp(softmax_lseaccum, dim=0)` and
`o = softmax(softmax_lseaccum, dim=0) @ oaccum` (the splits weighted by `exp(lse_s - softmax_lse)`;
a split with `lse_s = -∞` has weight `0`) over the `numSplits b` splits of each problem `b` with
more than one, in its `seqlen_q b` rows.
-/

noncomputable section

namespace CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-- Each problem's splits (`FlashAttnFwdSm90`'s `oaccum`, `softmax_lseaccum`). -/
structure FlashAttnFwdCombine_In (𝕜 : Type) (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) where
  oaccum : (b : Fin B) → Fin (numSplits b) → Tensor 𝕜 [H, seqlen_q b, Dv]
  softmax_lseaccum : (b : Fin B) → Fin (numSplits b) → Tensor (WithBot 𝕜) [H, seqlen_q b]

structure FlashAttnFwdCombine_State (𝕜 : Type) (B H Dv : ℕ) (seqlen_q : Fin B → ℕ) where
  o : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, Dv]
  softmax_lse : (b : Fin B) → Tensor (WithBot 𝕜) [H, seqlen_q b]

/-- The magnitude `o`'s rounding errors are relative to (`lean/ErrorBound/Magnitude.design.md`): the splits'
outputs weighted as `o` weighs them, each by its magnitude, `softmax(lse_s) @ |o_s|`, which cancellation
across the splits does not shrink; `o`'s `scaled` tolerance's scale. A row `o` does not combine, `0`. -/
def FlashAttnFwdCombine_In.scale {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (input : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, Dv] :=
  fun b i h e =>
    let lse_s : Tensor (WithBot 𝕜) [H, seqlen_q b, numSplits b] := fun h i s => input.softmax_lseaccum[b, s, h, i]
    let o_s : Tensor 𝕜 [H, seqlen_q b, numSplits b, Dv] := fun h i s => input.oaccum[b, s, h, i]
    let magnitude : Tensor 𝕜 [H, seqlen_q b, Dv] := Tensor.softmax(lse_s) @ |o_s|
    if 1 < numSplits b then
      (if ({s | lse_s[h, i, s] ≠ -∞} : Finset (Fin (numSplits b))).Nonempty then magnitude[h, i, e] else 0)
    else 0

section
variable (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ)

local notation "In" => FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits
local notation "State" => FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q

-- the layout's entries elaborate past the default limit (the virtual batches' pairs' `holds` took it past 200000),
-- as FwdSm90's and BwdSm90's specs
set_option maxHeartbeats 1600000 in
@[kernel "flash::FlashAttnFwdCombine"]
def FlashAttnFwdCombine_spec : KernelSpec In Unit State where
  -- oaccum: each split's output, a convex combination of `v`'s rows (`FlashAttnFwdSm90`); the batches
  -- at most `2^31 - 32`, the weakest bound under which `Varlen`'s batch search, 32 batches a step in
  -- `int`, does not overflow (`group_end_bidb += 32` while `group_end_bidb < params.b`,
  -- `flash_fwd_combine_kernel.h:352`, `:379`); softmax_lseaccum: each split's logsumexp
  -- (`FlashAttnFwdSm90`), its finite values within the scores' `sqrt(D) · sigmaRange²` (`|q|, |k| ≤
  -- sigmaRange`, `softmax_scale = D ** -0.5`, D ≤ 256: hopper/test_flash_attn.py `COMPILED_HDIMS`, :49)
  -- plus `log(seqlen_k) < 9` (seqlen_k ≤ 4224, :163), as `FlashAttnBwdPreprocess` states the whole one's
  Pre _ (input : In) : Prop := B ≤ 2 ^ 31 - 32 ∧ (∀ b s h i e, |input.oaccum b s h i e| ≤ sigmaRange) ∧
    ∀ b s h i (x : 𝕜), input.softmax_lseaccum b s h i = x →
      -(16 * sigmaRange * sigmaRange) ≤ x ∧ x ≤ 16 * sigmaRange * sigmaRange + 9
  -- the state after the launch: each problem with more than one split combined over them
  f_machine (state : State) (input : In) : State :=
    -- problem `b`'s splits last
    let lse_s (b : Fin B) : Tensor (WithBot 𝕜) [H, seqlen_q b, numSplits b] := fun h i s =>
      input.softmax_lseaccum[b, s, h, i]
    let o_s (b : Fin B) : Tensor 𝕜 [H, seqlen_q b, numSplits b, Dv] := fun h i s =>
      input.oaccum[b, s, h, i]
    let o (b : Fin B) : Tensor 𝕜 [H, seqlen_q b, Dv] := Tensor.softmax(lse_s b) @ o_s b
    -- a row whose splits are all `-∞` (masked) `0`, as the kernel leaves it: no split accumulated
    -- (`max_valid_split < 0`), `tOrO` cleared (`flash_fwd_combine_kernel.h:666–669`); stated, not
    -- softmax's `0 / 0`
    { o := fun b i h e => if 1 < numSplits b then
          (if ({s | (lse_s b)[h, i, s] ≠ -∞} : Finset (Fin (numSplits b))).Nonempty then (o b)[h, i, e] else 0)
        else state.o[b, i, h, e]
      softmax_lse := fun b h i =>
        if 1 < numSplits b then (Tensor.logsumexp(lse_s b))[h, i] else state.softmax_lse[b, h, i] }
  -- the kernel's own Params (`flash_fwd_combine_kernel.h:426`): `params` its `CollectiveParams`,
  -- `scheduler_params` its tile scheduler's, filled from the host's
  -- (`flash_fwd_combine_launch_template.h:27`, `:42`). Problem `b` is the kernel's batch `b`, in
  -- memory at batch `varlen_batch_idx_ptr[b]` when given (`flash_fwd_combine_kernel.h:456`), its
  -- splits `num_splits_dynamic_ptr[b]` when given (`:465`), at most the splits allocated
  -- (`flash_prepare_scheduler.cu:158`); `SeqlenInfo` with `cu_seqlens`, `seqused` given only with
  -- `Varlen` (`flash_fwd_combine_launch_template.h:71`), its rows then at `cu_seqlens` (no batch
  -- index, `:30`); rows `idx = h · seqlen + i` (`seqlen_divmod`). Launched on
  -- `(cdiv(seqlen_q · h, kBlockM), cdiv(dv, kBlockK), b)` CTAs, `seqlen_q` the batch's longest with
  -- `Varlen` (no Params field, a `gridDim.x` covering each problem's rows), or with `Varlen`'s
  -- linearized blocks `(cdiv(total_q · h, kBlockM) + b, ·, 1)` (`flash_fwd_combine_kernel.h:228`,
  -- `:315`), of `MaxThreadsPerBlock` threads (`flash_fwd_combine_launch_template.h:60`); the
  -- scheduler's own copies of the shapes and pointers (`:43`), no `prepare_seqlen_q_ptr` (`:44`),
  -- `num_heads_kv` dividing `num_heads` (`flash_api.cpp:781`)
  Layout := with (params, scheduler_params, Varlen, kBlockM, kBlockK, kMaxSplits, kGmemElemsPerLoad,
                  MaxThreadsPerBlock, gridDim)
    { inputs := [
        { tensor := input.oaccum[b, s, h, i, e]
          var    := params.ptr_O_partial
          layout := s * params.stride_O_partial[2]
                    + (if Varlen then
                         (if params.cu_seqlens then
                            params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                                 params.varlen_batch_idx_ptr[b] else b)]
                            * params.stride_O_partial[0]
                          else 0)
                       else
                         (if params.varlen_batch_idx_ptr then params.varlen_batch_idx_ptr[b] else b)
                         * params.stride_O_partial[4])
                    + i * params.stride_O_partial[0] + h * params.stride_O_partial[3] + e },
        { tensor := input.softmax_lseaccum[b, s, h, i]
          var    := params.ptr_LSE_partial
          layout := s * params.stride_LSE_partial[1] + h * params.stride_LSE_partial[2] + i
                    + (if Varlen then
                         (if params.cu_seqlens then
                            params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                                 params.varlen_batch_idx_ptr[b] else b)]
                          else 0)
                       else
                         (if params.varlen_batch_idx_ptr then params.varlen_batch_idx_ptr[b] else b)
                         * params.stride_LSE_partial[3]) },
        { tensor := seqlen_q[b]
          var    := (if Varlen then
                       (if params.seqused then
                          params.seqused[(if params.varlen_batch_idx_ptr then
                                            params.varlen_batch_idx_ptr[b] else b)]
                        else if params.cu_seqlens then
                          params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                               params.varlen_batch_idx_ptr[b] else b) + 1]
                          - params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                                 params.varlen_batch_idx_ptr[b] else b)]
                        else params.shape_LSE_partial[0])
                     else params.shape_LSE_partial[0]) },
        { tensor := numSplits[b]
          var    := (if params.num_splits_dynamic_ptr then params.num_splits_dynamic_ptr[b]
                     else params.shape_LSE_partial[1]) },
        { tensor := B
          var    := params.b },
        { tensor := H
          var    := params.shape_LSE_partial[2] },
        { tensor := Dv
          var    := params.shape_O_partial[1] },
        -- the head dimension a multiple of 4: `mha_combine` pads `out_partial` to it and allocates `out`
        -- of its rounded width (`alignment = 4`, `pad`, `round_multiple`, `flash_api.cpp:1602–1610`);
        -- the kernel's 4-wide copies test a chunk's first column alone (`tOpO(k)`)
        { holds := params.shape_O_partial[1] % 4 = 0 },
        -- `O_partial` loaded and `O` stored `kGmemElemsPerLoad` elements a copy, the copies assuming 128-bit
        -- alignment (`SM80_CP_ASYNC_CACHEGLOBAL<uint128_t>`, `AutoVectorizingCopyWithAssumedAlignment<128>`,
        -- `flash_fwd_combine_kernel.h:47`, `:52–67`): the pointers 16-byte aligned, the strides of whole
        -- copies. `mha_combine` checks only contiguous last dimensions (`flash_api.cpp:1587`, `:1620`),
        -- `mha_fwd` only `out`'s (`:865`), not the pointers or the other strides (a view a few elements in
        -- faults on a misaligned address); the buffers the hosts allocate (`out_accum`, `:1097`, `:1102`;
        -- `out`, `:1623`, `:1626`) are CUDA allocations (aligned to 256 bytes), contiguous, their rows a
        -- multiple of 4 elements (`:856`, `:1610`)
        { holds := params.ptr_O_partial % 16 = 0
                   ∧ params.stride_O_partial[0] % kGmemElemsPerLoad = 0 ∧ params.stride_O_partial[2] % kGmemElemsPerLoad = 0
                   ∧ params.stride_O_partial[3] % kGmemElemsPerLoad = 0 ∧ params.stride_O_partial[4] % kGmemElemsPerLoad = 0 },
        { holds := params.ptr_O % 16 = 0
                   ∧ params.stride_O[0] % kGmemElemsPerLoad = 0 ∧ params.stride_O[2] % kGmemElemsPerLoad = 0
                   ∧ params.stride_O[3] % kGmemElemsPerLoad = 0 },
        { holds := params.shape_LSE_partial[1] ≤ kMaxSplits },
        { holds := ∀ b : Fin B, (if params.num_splits_dynamic_ptr then
                                   1 ≤ params.num_splits_dynamic_ptr[(b : Layout.Expr)]
                                   ∧ params.num_splits_dynamic_ptr[(b : Layout.Expr)]
                                     ≤ params.shape_LSE_partial[1]
                                 else 1) },
        -- `Varlen` exactly where `cu_seqlens` or `seqused` is given (`BOOL_SWITCH(params.cu_seqlens_q ||
        -- params.seqused_q, Varlen, …)`, `flash_fwd_combine_launch_template.h:71`)
        { holds := (if Varlen then (if params.cu_seqlens ≠ 0 ∨ params.seqused ≠ 0 then 1 else 0)
                    else params.cu_seqlens = 0 ∧ params.seqused = 0) },
        -- `seqused` only with `cu_seqlens`, as the tests pass them (`seqused_q` with `cu_seqlens_q`,
        -- hopper/test_flash_attn.py:548–557). `seqused` without `cu_seqlens` under `Varlen` is FA3 #3104 (filed,
        -- benchmarks/BugReports/FA3/3104): the partials', `out`'s and `softmax_lse`'s batch strides 0, every
        -- batch's CTAs at batch 0's rows; that configuration excluded here, the bug reported. With the fact above
        -- (`Varlen` where one of them is given), `cu_seqlens` given under `Varlen`: stated so, one condition
        -- the launch fixes
        { holds := (if Varlen then (if params.cu_seqlens ≠ 0 then 1 else 0) else 1) },
        -- the sequence lengths' arrays `mha_fwd` checks and passes on (`cu_seqlens_q` of `batch_size + 1`,
        -- `seqused_q` of `batch_size`, int32, contiguous on the device, `flash_api.cpp:743–744`, `:811`,
        -- `:830–832`; the combine's `params.b` that `batch_size`): aligned to an int's 4 bytes, as C++
        -- requires of the pointer and torch of an int32 tensor, within the address space
        { holds := (if params.cu_seqlens then params.cu_seqlens % 4 = 0 ∧ params.cu_seqlens + (B + 1) ≤ 18446744073709551616 else 1) },
        { holds := (if params.seqused then params.seqused % 4 = 0 ∧ params.seqused + B ≤ 18446744073709551616 else 1) },
        -- the splits' counts and the batches' order `mha_fwd` gives in its own int32 buffer (`tile_count_semaphore`:
        -- `torch::empty` of int32, or `scheduler_metadata` checked contiguous and int32, `num_splits_dynamic_ptr` its
        -- start, `varlen_batch_idx_ptr` at `2 · b_rounded`, `flash_api.cpp:1005–1020`): aligned to an int's 4 bytes,
        -- `B` of each within the address space
        { holds := (if params.num_splits_dynamic_ptr then params.num_splits_dynamic_ptr % 4 = 0
                      ∧ params.num_splits_dynamic_ptr + B ≤ 18446744073709551616 else 1) },
        { holds := (if params.varlen_batch_idx_ptr then params.varlen_batch_idx_ptr % 4 = 0
                      ∧ params.varlen_batch_idx_ptr + B ≤ 18446744073709551616 else 1) },
        -- the lengths not negative and the offsets from 0 not decreasing, each used length within its
        -- sequence's: `cu_seqlens` the running sum of each problem's rows after a 0 (`F.pad(torch.cumsum(…),
        -- (1, 0))`), `seqused` the attention mask's rows of each (`attention_mask` within `all_masks`), as
        -- the tests make them (`unpad_input`, hopper/padding.py:21-26)
        { holds := ∀ b : Fin B, (if params.cu_seqlens then 0 ≤ params.cu_seqlens[(b : Layout.Expr)]
                                   ∧ params.cu_seqlens[(b : Layout.Expr)] ≤ params.cu_seqlens[(b : Layout.Expr) + 1] else 1)
                                ∧ (if params.seqused then 0 ≤ params.seqused[(b : Layout.Expr)] else 1) },
        { holds := ∀ b : Fin B, (if params.cu_seqlens then (if params.seqused then params.seqused[(b : Layout.Expr)]
                                   ≤ params.cu_seqlens[(b : Layout.Expr) + 1] - params.cu_seqlens[(b : Layout.Expr)] else 1) else 1) },
        -- each problem's rows within the packed rows: `unpad_input` returns `hidden_states[indices]`, the
        -- `Σ seqlens = cu_seqlens[-1]` rows (hopper/padding.py:21-32), `mha_fwd`'s `total_q` those rows
        -- (`q.sizes()[0]`, `flash_api.cpp:761`), the partials' rows under `Varlen` (`shape_LSE_partial[0] =
        -- total_q`, `flash_fwd_combine_launch_template.h:33`): each offset at most `total_q`, so each problem's
        -- `seqlen * heads` (`int max_idx`, `flash_fwd_combine_kernel.h:461`; the scheduler's `get_num_m_blocks`,
        -- `:367`) within the `int` the fact on `shape_LSE_partial[0] * shape_LSE_partial[2]` below bounds
        { holds := ∀ b : Fin B, (if params.cu_seqlens then params.cu_seqlens[(b : Layout.Expr) + 1]
                                   ≤ params.shape_LSE_partial[0] else 1) },
        -- each problem's batch in memory one of the batches (`prepare_varlen_num_blocks`, sorting:
        -- the batches past `num_batch` keyed `INT_MIN`, sorted last, each problem's
        -- `varlen_batch_idx_ptr[vb]` the batch of its sorted item, `flash_prepare_scheduler.cu:163`,
        -- `:203`): the cells `cu_seqlens`, `seqused` read at it in their arrays
        { holds := ∀ b : Fin B, (if params.varlen_batch_idx_ptr then
                                   0 ≤ params.varlen_batch_idx_ptr[(b : Layout.Expr)]
                                   ∧ params.varlen_batch_idx_ptr[(b : Layout.Expr)] < B
                                 else 1) },
        -- and one to one, with the range above a permutation of the batches: the sorted items' own batches
        -- (`batch_coords[0] = make_int4(…, batch_idx)`, `flash_prepare_scheduler.cu:171`), sorted (`:179`), the first
        -- `num_batch` of them the batches each once (past `num_batch` and lane 31 keyed `INT_MIN`, sorted last,
        -- `:164–165`), written at `:203`. (The varlen scheduler's prefix sums of the batches' tiles below `2^31`,
        -- `flash_fwd_combine_kernel.h:373`, rest on it: the batches' rows `Σ_b seqlen_q b` within `total_q`.)
        { holds := ∀ b b' : Fin B, (if params.varlen_batch_idx_ptr then
                     (if params.varlen_batch_idx_ptr[(b : Layout.Expr)] = params.varlen_batch_idx_ptr[(b' : Layout.Expr)]
                      then (b : Layout.Expr) = (b' : Layout.Expr) else 1)
                   else 1) },
        -- no semaphore to reset: `mha_combine` zeroes its params (`flash_api.cpp:1635`), the path of
        -- `test_flash_attn_combine` (`test_flash_attn.py:1190`); `mha_fwd`'s scheduler's is not covered
        { holds := params.semaphore_to_reset = 0 },
        { holds := params.seqlen_divmod.divisor = params.shape_LSE_partial[0] },
        { holds := Layout.Expr.fastDivmod params.seqlen_divmod },
        -- the rows `idx = h · seqlen + i` an `int` (`int max_idx = seqlen * heads`, `:461`), each the
        -- dividend of an `int` FastDivmod (`seqlen_divmod`, CUTLASS's dividends below `2^31`)
        { holds := params.shape_LSE_partial[0] * params.shape_LSE_partial[2] < 2147483648 },
        { holds := (if Varlen then
                      scheduler_params.b = params.b
                      ∧ scheduler_params.num_heads = params.shape_LSE_partial[2]
                      ∧ 0 < scheduler_params.num_heads_kv
                      ∧ scheduler_params.num_heads % scheduler_params.num_heads_kv = 0
                      ∧ scheduler_params.pack_gqa ≤ 1
                      ∧ scheduler_params.cu_seqlens_q = params.cu_seqlens
                      ∧ scheduler_params.seqused_q = params.seqused
                      ∧ scheduler_params.prepare_seqlen_q_ptr = 0
                      ∧ scheduler_params.varlen_batch_idx_ptr = params.varlen_batch_idx_ptr
                      -- `algo` a `SchedulingAlgo`, `STANDARD` (0) or `LINEARIZE_M_AND_BATCH` (1)
                      -- (`flash_fwd_combine_kernel.h:264–267`), as `choose_scheduling_algo` picks one (`:284–299`)
                      ∧ 0 ≤ scheduler_params.algo ∧ scheduler_params.algo ≤ 1
                    else 1) },
        { holds := ∀ b : Fin B,
            (if Varlen then
             (if scheduler_params.algo = 0 then
               (if params.seqused then
                  params.seqused[(if params.varlen_batch_idx_ptr then
                                    params.varlen_batch_idx_ptr[(b : Layout.Expr)]
                                  else (b : Layout.Expr))]
                else
                  params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                       params.varlen_batch_idx_ptr[(b : Layout.Expr)]
                                     else (b : Layout.Expr)) + 1]
                  - params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                         params.varlen_batch_idx_ptr[(b : Layout.Expr)]
                                       else (b : Layout.Expr))])
               * params.shape_LSE_partial[2]
               ≤ gridDim.x * kBlockM
             else 1)
             else 1) },
        { grid := ((if Varlen then
                      (if scheduler_params.algo = 0 then gridDim.x
                       else (params.shape_LSE_partial[0] * params.shape_LSE_partial[2] + kBlockM - 1)
                            / kBlockM + params.b)
                    else (params.shape_LSE_partial[0] * params.shape_LSE_partial[2] + kBlockM - 1)
                         / kBlockM),
                   (params.shape_O_partial[1] + kBlockK - 1) / kBlockK,
                   (if Varlen then (if scheduler_params.algo = 1 then 1 else params.b)
                    else params.b)) },
        { block := (MaxThreadsPerBlock, 1, 1) },
        { tensor := state.o[b, i, h, e]
          var    := params.ptr_O
          layout := (if Varlen then
                       (if params.cu_seqlens then
                          params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                               params.varlen_batch_idx_ptr[b] else b)]
                          * params.stride_O[0]
                        else 0)
                     else
                       (if params.varlen_batch_idx_ptr then params.varlen_batch_idx_ptr[b] else b)
                       * params.stride_O[3])
                    + i * params.stride_O[0] + h * params.stride_O[2] + e },
        { tensor := state.softmax_lse[b, h, i]
          var    := params.ptr_LSE
          layout := (if Varlen then
                       (if params.cu_seqlens then
                          params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                               params.varlen_batch_idx_ptr[b] else b)]
                        else 0)
                     else
                       (if params.varlen_batch_idx_ptr then params.varlen_batch_idx_ptr[b] else b)
                       * params.stride_LSE[2])
                    + i + h * params.stride_LSE[1] } ]

      -- o: the test's `max |out - ref| ≤ 2 · max |ref.to(dtype) - ref|` or `allclose(out, ref.to(dtype), 1e-5, 1e-5)`
      -- (`hopper/test_flash_attn.py:1218`) compares against a rounding of the data, which no statement over all
      -- inputs can; its error scales with the splits' magnitudes, not `|o|` (they cancel), so `scaled` by `input.scale`
      -- (`Magnitude.design.md`), each format its own (the user's choice, 2026-11-18): bf16 and fp16 PyTorch's
      -- defaults, `1.6e-2` and `1e-3`, floor `1e-5`; fp32 the bound Part B proves (2026-11-19: `2.38e-5` of the scale,
      -- `3.1e-9` absolute), rounded up to two digits. softmax_lse: the test's
      -- `allclose(lse, lse_ref, atol=1e-5, rtol=1e-5)` (`:1216`)
      outputs := [
        { tensor := state.o[b, i, h, e]
          tolerance := (.byFormat [(.bf16, .scaled (16 / 1000) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000)),
                                   (.fp32, .scaled (24 / 1000000) (32 / 10000000000))])
          scale := input.scale[b, i, h, e]
          var    := params.ptr_O
          layout := (if Varlen then
                       (if params.cu_seqlens then
                          params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                               params.varlen_batch_idx_ptr[b] else b)]
                          * params.stride_O[0]
                        else 0)
                     else
                       (if params.varlen_batch_idx_ptr then params.varlen_batch_idx_ptr[b] else b)
                       * params.stride_O[3])
                    + i * params.stride_O[0] + h * params.stride_O[2] + e },
        { tensor := state.softmax_lse[b, h, i]
          tolerance := (.allclose (1 / 100000) (1 / 100000))
          var    := params.ptr_LSE
          layout := (if Varlen then
                       (if params.cu_seqlens then
                          params.cu_seqlens[(if params.varlen_batch_idx_ptr then
                                               params.varlen_batch_idx_ptr[b] else b)]
                        else 0)
                     else
                       (if params.varlen_batch_idx_ptr then params.varlen_batch_idx_ptr[b] else b)
                       * params.stride_LSE[2])
                    + i + h * params.stride_LSE[1] } ] }

end

end CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
