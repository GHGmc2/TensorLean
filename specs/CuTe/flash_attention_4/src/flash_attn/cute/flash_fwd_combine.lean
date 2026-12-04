import Spec
import Spec.Lowering.FastDivmodV2

/-!
# `flash_attention_4/src/flash_attn/cute/flash_fwd_combine.py`

## `FlashAttentionForwardCombine` (`:28`)

`mLSE = logsumexp(mLSE_partial, dim=0)` and `mO = softmax(mLSE_partial, dim=0) @ mO_partial` (the
splits weighted by `exp(lse_s - mLSE)`; a split with `lse_s = -∞` has weight `0`), each problem in
its rows.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-- The splits of each problem, `numSplits b` of them (`num_splits_dynamic_ptr` when given). -/
structure FlashAttentionForwardCombine_In (𝕜 : Type) (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ)
    where
  mO_partial : (b : Fin B) → Fin (numSplits b) → Tensor 𝕜 [seqlen_q b, H, Dv]
  mLSE_partial : (b : Fin B) → Fin (numSplits b) → Tensor (WithBot 𝕜) [H, seqlen_q b]

structure FlashAttentionForwardCombine_Out (𝕜 : Type) (B H Dv : ℕ) (seqlen_q : Fin B → ℕ) where
  mO : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, Dv]
  mLSE : (b : Fin B) → Tensor (WithBot 𝕜) [H, seqlen_q b]

/-- The magnitude `mO`'s rounding errors are relative to (`lean/ErrorBound/Magnitude.design.md`): the splits' outputs
weighted as `mO` weighs them, each by its magnitude, `softmax(lse_s) @ |o_s|`, which cancellation across the splits
does not shrink; `mO`'s `scaled` tolerance's scale, as FA3's `FlashAttnFwdCombine_In.scale`. A row of no finite
split's, `0`. -/
def FlashAttentionForwardCombine_In.scale {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (input : FlashAttentionForwardCombine_In 𝕜 B H Dv seqlen_q numSplits) :
    (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, Dv] :=
  fun b i h e =>
    let lse_s : Tensor (WithBot 𝕜) [H, seqlen_q b, numSplits b] := fun h i s => input.mLSE_partial[b, s, h, i]
    let o_s : Tensor 𝕜 [H, seqlen_q b, numSplits b, Dv] := fun h i s => input.mO_partial[b, s, i, h]
    let magnitude : Tensor 𝕜 [H, seqlen_q b, Dv] := Tensor.softmax(lse_s) @ |o_s|
    if ({s | lse_s[h, i, s] ≠ -∞} : Finset (Fin (numSplits b))).Nonempty then magnitude[h, i, e] else 0

section
variable (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ)

local notation "In" => FlashAttentionForwardCombine_In 𝕜 B H Dv seqlen_q numSplits
local notation "Out" => FlashAttentionForwardCombine_Out 𝕜 B H Dv seqlen_q

@[kernel "FlashAttentionForwardCombine"]
def FlashAttentionForwardCombine_spec : KernelSpec In Out where
  -- mO_partial: each split's output, a convex combination of `v`'s rows; mLSE_partial: each split's logsumexp (the
  -- forward's), its finite values within the scores' `sqrt(D) · sigmaRange²` (`|q|, |k| ≤ sigmaRange`,
  -- `softmax_scale = D ** -0.5`, D ≤ 256: tests/cute/test_flash_attn.py:456 at 94e22c9) plus `log(seqlen_k) < 9`
  -- (seqlen_k ≤ 4224, :458–:488), as `flash_bwd_preprocess`'s mLSE
  Pre _ (input : In) : Prop := (∀ b s i h e, |input.mO_partial b s i h e| ≤ sigmaRange) ∧
    ∀ b s h i (x : 𝕜), input.mLSE_partial b s h i = x →
      -(16 * sigmaRange * sigmaRange) ≤ x ∧ x ≤ 16 * sigmaRange * sigmaRange + 9
  f_math _ (input : In) : Out :=
    let { mO_partial, mLSE_partial } := input
    -- problem `b`'s splits last
    let lse_s (b : Fin B) : Tensor (WithBot 𝕜) [H, seqlen_q b, numSplits b] := fun h i s =>
      mLSE_partial[b, s, h, i]
    let o_s (b : Fin B) : Tensor 𝕜 [H, seqlen_q b, numSplits b, Dv] := fun h i s =>
      mO_partial[b, s, i, h]
    { mO := fun b i h e => (Tensor.softmax(lse_s b) @ o_s b)[h, i, e]
      mLSE := fun b => Tensor.logsumexp(lse_s b) }
  -- the kernel's tensors as the host hands them over (`flash_fwd_combine.py:243–268`): `mO_partial`
  -- `(seqlen, d, splits, h, b)` (or `(total_q, d, splits, h)` with `cu_seqlens`), `mLSE_partial` `(seqlen,
  -- splits, h, b)`, `mO` `(seqlen, d, h, b)`, `mLSE` `(seqlen, h, b)`, problem `b`'s rows after row
  -- `cu_seqlens[b]` when given; its splits `num_splits_dynamic_ptr[b]` when given (`:414`), else the partials'
  -- (`mLSE_partial.shape[1]`); its rows `seqused[b]`, `cu_seqlens[b + 1] - cu_seqlens[b]`, or the partials'
  -- (`SeqlenInfo`, `:421`). Launched on `(num_block, num_head · num_splits, num_batch)` CTAs of 256 threads
  -- (`SingleTileScheduler.get_grid_shape`, tile_scheduler.py:62; `.reqntid`), `num_block = cdiv(seqlen · h,
  -- tile_m)`, `num_batch` the batches, `num_head = cdiv(head_dim, k_block_size)` and `num_splits = 1` compiled in
  -- (`:304–318`); `seqlen_divmod`, `head_divmod` and the scheduler's `num_splits_divmod` FastDivmodDivisorV2s of
  -- the rows, the heads and 1 (`:297`, tile_scheduler.py:23); the heads and the splits' bound compiled in
  -- (`compile_key`'s `num_head` and `log_max_splits`, interface.py:4436); no semaphore to reset
  -- (`flash_attn_combine`'s default, the path of `test_flash_attn_combine`); the rows `idx = h · seqlen + i` an
  -- `Int32` (`max_idx = seqlen * num_head`, `:431`), each the dividend of `seqlen_divmod`
  -- An optional tensor `x` given or not as the DSL decides it when it compiles the kernel (`const_expr(x is not None)`):
  -- `x.given`, the binding's, not its pointer at launch.
  Layout := with (mO_partial, mLSE_partial, mO, mLSE, cu_seqlens, seqused, num_splits_dynamic_ptr,
                  semaphore_to_reset, seqlen_divmod, head_divmod, tile_sched_params, tile_m, num_head, max_splits)
    { inputs := [
        { tensor := B
          var    := (if cu_seqlens.given then cu_seqlens.shape[0] - 1 else mO_partial.shape[4]) },
        { tensor := H
          var    := (mO_partial.shape[3]) },
        { tensor := Dv
          var    := (mO_partial.shape[1]) },
        { tensor := input.mO_partial[b, s, i, h, e]
          var    := mO_partial
          layout := if cu_seqlens.given then
                      (cu_seqlens[b] + i) * mO_partial.stride[0] + e * mO_partial.stride[1]
                      + s * mO_partial.stride[2] + h * mO_partial.stride[3]
                    else
                      i * mO_partial.stride[0] + e * mO_partial.stride[1] + s * mO_partial.stride[2]
                      + h * mO_partial.stride[3] + b * mO_partial.stride[4] },
        { tensor := input.mLSE_partial[b, s, h, i]
          var    := mLSE_partial
          layout := if cu_seqlens.given then
                      (cu_seqlens[b] + i) * mLSE_partial.stride[0] + s * mLSE_partial.stride[1]
                      + h * mLSE_partial.stride[2]
                    else
                      i * mLSE_partial.stride[0] + s * mLSE_partial.stride[1] + h * mLSE_partial.stride[2]
                      + b * mLSE_partial.stride[3] },
        { tensor := seqlen_q[b]
          var    := (if seqused.given then
                       seqused[b]
                     else if cu_seqlens.given then cu_seqlens[(b : ℕ) + 1] - cu_seqlens[b]
                     else mO_partial.shape[0]) },
        { tensor := numSplits[b]
          var    := (if num_splits_dynamic_ptr.given then num_splits_dynamic_ptr[b]
                     else mLSE_partial.shape[1]) },
        { grid := (tile_sched_params.num_block, tile_sched_params.num_head * tile_sched_params.num_splits,
                   tile_sched_params.num_batch) },
        { holds := tile_sched_params.num_block = (mO_partial.shape[0] * mO_partial.shape[3] + tile_m - 1) / tile_m },
        { holds := tile_sched_params.num_batch = (if cu_seqlens.given then cu_seqlens.shape[0] - 1 else mO_partial.shape[4]) },
        { holds := mO_partial.shape[3] = num_head },
        { holds := mLSE_partial.shape[1] ≤ max_splits },
        { holds := mLSE_partial.shape[0] = mO_partial.shape[0] ∧ mLSE_partial.shape[1] = mO_partial.shape[2]
                   ∧ mLSE_partial.shape[2] = mO_partial.shape[3] },
        { holds := seqlen_divmod.divisor = mO_partial.shape[0] },
        { holds := head_divmod.divisor = mO_partial.shape[3] },
        { holds := tile_sched_params.num_splits_divmod.divisor = tile_sched_params.num_splits },
        { holds := ∀ n : Fin (2 ^ 31), Layout.Expr.fastDivmodV2 seqlen_divmod (n : Layout.Expr) },
        { holds := ∀ n : Fin (2 ^ 31), Layout.Expr.fastDivmodV2 head_divmod (n : Layout.Expr) },
        { holds := ∀ n : Fin (2 ^ 31), Layout.Expr.fastDivmodV2 tile_sched_params.num_splits_divmod (n : Layout.Expr) },
        { holds := Layout.Expr.fastDivmodV2Encoding seqlen_divmod },
        { holds := Layout.Expr.fastDivmodV2Encoding head_divmod },
        { holds := Layout.Expr.fastDivmodV2Encoding tile_sched_params.num_splits_divmod },
        -- `mO_partial` (f32) compiled 16-byte aligned, its strides but the unit one (the head dimension's)
        -- multiples of 4 elements; `mO` (bf16) 8-byte aligned, its strides but the unit one multiples of 4
        -- elements: `_compile_fwd_combine`'s `divisibility=div`, `div = 128 // dtype_partial.width`
        -- (interface.py:4314, :4336-:4345), `make_fake_tensor`'s `assumed_align = divisibility * dtype.width // 8`
        -- (quack/compile_utils.py), as the call checks (CuTe DSL's tvm-ffi wrapper)
        { holds := mO_partial % 16 = 0 ∧ mO_partial.stride[0] % 4 = 0 ∧ mO_partial.stride[2] % 4 = 0
                   ∧ mO_partial.stride[3] % 4 = 0
                   ∧ (if cu_seqlens.given then 0 = 0 else mO_partial.stride[4] % 4 = 0) },
        { holds := mO % 8 = 0 ∧ mO.stride[0] % 4 = 0 ∧ mO.stride[2] % 4 = 0
                   ∧ (if cu_seqlens.given then 0 = 0 else mO.stride[3] % 4 = 0) },
        { holds := mO_partial.shape[0] * mO_partial.shape[3] < 2147483648 },
        { holds := semaphore_to_reset = 0 } ]

      -- mO: the test's `max |out - ref| ≤ 2 · max |ref.to(dtype) - ref|` or `allclose(out, ref.to(dtype), 1e-5, 1e-5)`
      -- (`check_combine_results`, tests/cute/test_flash_attn_combine.py:45–49 at 94e22c9) compares against a rounding
      -- of the data, which no statement over all inputs can; its error scales with the splits' magnitudes, not `|mO|`
      -- (they cancel), so `scaled` by `input.scale`, each format its own, as FA3's `FlashAttnFwdCombine` (the user's
      -- choice, 2026-11-18): bf16 and fp16 PyTorch's defaults, `1.6e-2` and `1e-3`, floor `1e-5`. mLSE: the test's
      -- `allclose(lse, lse_ref, atol=1e-5, rtol=1e-5)` (`:45`)
      outputs := [
        { tensor := output.mO[b, i, h, e]
          tolerance := (.byFormat [(.bf16, .scaled (16 / 1000) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000))])
          scale := input.scale[b, i, h, e]
          var    := mO
          layout := if cu_seqlens.given then
                      (cu_seqlens[b] + i) * mO.stride[0] + e * mO.stride[1] + h * mO.stride[2]
                    else
                      i * mO.stride[0] + e * mO.stride[1] + h * mO.stride[2] + b * mO.stride[3] },
        { tensor := output.mLSE[b, h, i]
          tolerance := (.allclose (1 / 100000) (1 / 100000))
          var    := mLSE
          layout := if cu_seqlens.given then (cu_seqlens[b] + i) * mLSE.stride[0] + h * mLSE.stride[1]
                    else i * mLSE.stride[0] + h * mLSE.stride[1] + b * mLSE.stride[2] } ] }

end

end CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine
