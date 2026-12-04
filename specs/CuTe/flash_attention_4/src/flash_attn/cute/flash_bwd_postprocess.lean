import Spec

/-!
# `flash_attention_4/src/flash_attn/cute/flash_bwd_postprocess.py`

With a learnable sink, `dsink[h] = -Σ_r exp(sink[h] - lse[h, r]) · dpsum[h, r]` over all query rows
`r` (of every batch entry): the sink column's probability times the gradient of its logit.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-- `LearnableSinkBwdTensors` without `dsink`, over the `R` query rows of every batch entry. -/
structure SinkBwd (𝕜 : Type) (H R : ℕ) where
  dpsum : Tensor 𝕜 [H, R]
  lse : Tensor 𝕜 [H, R]
  sink : Tensor 𝕜 [H]

/-- `dsink = -(exp(sink[:, None] - lse) * dpsum).sum(-1)`. -/
def dsink {H R : ℕ} (t : SinkBwd 𝕜 H R) : Tensor 𝕜 [H] :=
  -Tensor.sum(exp(Tensor.bcast(t.sink) - t.lse) * t.dpsum)

/-- The magnitude `dsink`'s rounding errors are relative to (`lean/ErrorBound/Magnitude.design.md`):
`Σ_r exp(sink[h] - lse[h, r]) · |dpsum[h, r]|`, the sum of the row terms' magnitudes which
cancellation across rows does not shrink. -/
def SinkBwd.scale {H R : ℕ} (t : SinkBwd 𝕜 H R) : Tensor 𝕜 [H] :=
  Tensor.sum(exp(Tensor.bcast(t.sink) - t.lse) * |t.dpsum|)

/-! ## `DSinkReduceKernel` (`:81`) -/

structure DSinkReduceKernel_Out (𝕜 : Type) (H : ℕ) where
  mDSink : Tensor 𝕜 [H]

section
variable (H R : ℕ)

local notation "In" => SinkBwd 𝕜 H R
local notation "Out" => DSinkReduceKernel_Out 𝕜 H

/-- `mDpsum`, `mLSE`, `mLearnableSink` as `SinkBwd`. -/
@[kernel "DSinkReduceKernel"]
def DSinkReduceKernel_spec : KernelSpec In Out where
  -- dpsum: `Σ dO · O`, within `Dv · sigmaRange²` (Dv ≤ 256, flash-attention
  -- tests/cute/test_flash_attn.py:316); lse: the scores' logsumexp with the sink, the scores within
  -- `sqrt(D) · sigmaRange²` or the cap, plus `log(seqlen_k + 1) < 9` (seqlen_k ≤ 4096, :345); sink:
  -- `torch.randn` (:456)
  Pre _ (input : In) : Prop :=
    (0 ≤ R ∧ R ≤ 1048576) ∧
    (∀ h r, |input.dpsum h r| ≤ 256 * sigmaRange * sigmaRange) ∧
    (∀ h r, -(16 * sigmaRange * sigmaRange) ≤ input.lse h r ∧
      input.lse h r ≤ 16 * sigmaRange * sigmaRange + 9) ∧
    ∀ h, |input.sink h| ≤ sigmaRange
  f_math _ (input : In) : Out := { mDSink := dsink(input) }
  -- the kernel's CuTe tensors: `mDpsum` and `mLSE` are `(rows, nheads)`
  Layout := with (mDpsum, mLSE, mLearnableSink, mDSink)
    { inputs := [
        { tensor := input.dpsum[h, r]
          var    := mDpsum
          layout := r * mDpsum.stride[0] + h * mDpsum.stride[1] },
        { tensor := input.lse[h, r]
          var    := mLSE
          layout := r * mLSE.stride[0] + h * mLSE.stride[1] },
        { tensor := input.sink[h]
          var    := mLearnableSink
          layout := h * mLearnableSink.stride[0] },
        { tensor := H
          var    := (mLearnableSink.shape[0]) },
        { tensor := R
          var    := (mDpsum.shape[0]) },
        -- `dpsum` and `lse` the same `(rows, nheads)` views, a head each of the sink's (`_bwd_dsink_reduce`,
        -- interface.py:3123: `reshape(-1, nheads)` with `nheads = learnable_sink.shape[0]`), `dsink` alike (`:3126`)
        { holds := mLSE.shape[0] = mDpsum.shape[0] ∧ mDpsum.shape[1] = mLearnableSink.shape[0]
                   ∧ mLSE.shape[1] = mLearnableSink.shape[0] ∧ mDSink.shape[0] = mLearnableSink.shape[0] },
        -- one CTA a head (`grid=[mLearnableSink.shape[0], 1, 1]`, `:101`)
        { grid := (mLearnableSink.shape[0], 1, 1) } ]

      -- mDSink: its error scales with the row terms' magnitudes `input.scale` (not `|mDSink|`, which cancellation
      -- across rows shrinks), PyTorch's default tolerances for bf16 (`1.6e-2`) and fp16 (`1e-3`), floor `1e-5`
      outputs := [
        { tensor := output.mDSink[h]
          tolerance := (.byFormat [(.bf16, .scaled (16 / 1000) (1 / 100000)),
                                   (.fp16, .scaled (1 / 1000) (1 / 100000))])
          scale := input.scale[h]
          var    := mDSink
          layout := h * mDSink.stride[0] } ] }

end

/-! ## `FlashAttentionBackwardPostprocess` (`:135`)

`mdQ = scale * mdQaccum` in each problem's rows (also `dk` from `dk_accum` with
`scale = softmax_scale` and `dv` from `dv_accum` with `scale = 1`), and with the sink tensors
`dsink`. -/

structure FlashAttentionBackwardPostprocess_In (𝕜 : Type) (B H D R : ℕ) (seqlen_q : Fin B → ℕ) where
  mdQaccum : (b : Fin B) → Tensor 𝕜 [H, seqlen_q b, D]
  scale : 𝕜
  sink_tensors : Option (SinkBwd 𝕜 H R)

structure FlashAttentionBackwardPostprocess_Out (𝕜 : Type) (B H D : ℕ) (seqlen_q : Fin B → ℕ) where
  mdQ : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D]
  /-- `dsink(sink_tensors)` -/
  dsink : Option (Tensor 𝕜 [H])

section
variable (B H D R : ℕ) (seqlen_q : Fin B → ℕ)

local notation "In" => FlashAttentionBackwardPostprocess_In 𝕜 B H D R seqlen_q
local notation "Out" => FlashAttentionBackwardPostprocess_Out 𝕜 B H D seqlen_q

@[kernel "FlashAttentionBackwardPostprocess"]
def FlashAttentionBackwardPostprocess_spec : KernelSpec In Out where
  -- mdQaccum: `Σ_j dS · k / scale` (`FlashAttentionBackwardSm90`), with `Σ_j P = 1`,
  -- `|dP - dPsum| ≤ 2 · Dv · sigmaRange²`, `|k| ≤ sigmaRange`, `scale ≥ D ** -0.5` and D, Dv ≤ 256;
  -- scale: at most 1; the sink's tensors as `DSinkReduceKernel`'s
  Pre _ (input : In) : Prop :=
    (∀ b h i d, |input.mdQaccum b h i d| ≤ 2 * 256 * 16 * sigmaRange * sigmaRange * sigmaRange) ∧
    (0 ≤ input.scale ∧ input.scale ≤ 1) ∧
    (∀ t ∈ input.sink_tensors, ∀ h r, |t.dpsum h r| ≤ 256 * sigmaRange * sigmaRange) ∧
    (∀ t ∈ input.sink_tensors, ∀ h r, -(16 * sigmaRange * sigmaRange) ≤ t.lse h r ∧
      t.lse h r ≤ 16 * sigmaRange * sigmaRange + 9) ∧
    ∀ t ∈ input.sink_tensors, ∀ h, |t.sink h| ≤ sigmaRange
  f_math _ (input : In) : Out :=
    { mdQ := fun b i h d => input.scale * input.mdQaccum[b, h, i, d]
      dsink :=
        if let some t := input.sink_tensors then
          some (dsink(t))
        else
          none }
  -- with `mCuSeqlensQ` given (varlen) `mdQ` is `(total, h, d)`, problem `b`'s rows after row
  -- `mCuSeqlensQ[b]`; the 1-D index tensors contiguous; `mdQaccum` `(b, h, ·)` (varlen `(h, ·)`, problem
  -- `b` from its padded offset `SeqlenInfoQK.padded_offset_q`) holds tiles of `tile_m` rows, each in the
  -- order of the accumulators that wrote it: sm90's two warpgroups' WGMMA accumulators of `dQ`
  -- transposed (`dQ_swapAB`, a warpgroup per 64 columns of `d`, row `m` of the tile its `N`),
  -- read through smem by 4 values a thread; sm100's 2-CTA layout (`_dQaccum_tile_layout_2cta`, `:322`)
  Layout := with (mdQ, mdQaccum, scale, sink_tensors, mCuSeqlensQ, mSeqUsedQ, tile_m, tile_hdim,
                  num_threads, AtomLayoutMdQ, dQ_swapAB, use_2cta_instrs, cluster_size)
    { inputs := [
        { tensor := input.mdQaccum[b, h, i, d]
          var    := mdQaccum
          layout := (if mCuSeqlensQ then
                       h * mdQaccum.stride[0]
                       + (mCuSeqlensQ[b] + b * (tile_m * cluster_size)) / (tile_m * cluster_size)
                         * (tile_m * cluster_size) * tile_hdim
                     else b * mdQaccum.stride[0] + h * mdQaccum.stride[1])
                    + i / tile_m * (tile_m * tile_hdim)
                    + (if use_2cta_instrs then
                         i % tile_m % 64 * 4 + i % tile_m / 64 * (64 * tile_hdim)
                         + d % 4 + d / 4 % (tile_hdim / 8) * 512 + d / (tile_hdim / 2) * 256
                       else
                         d / 64 * (tile_m * 64) + i % tile_m / 8 * 512 + d % 64 / 16 * 128
                         + d % 8 * 16 + i % tile_m % 8 / 2 * 4 + d % 16 / 8 * 2 + i % tile_m % 2) },
        -- the two configurations whose tile order the layout gives
        { holds := (if use_2cta_instrs then tile_m = 128 ∧ num_threads = 128
                    else dQ_swapAB = 1 ∧ AtomLayoutMdQ = 1 ∧ num_threads = 256 ∧ tile_hdim = 128) },
        -- the head dimension a multiple of 16 bytes of `mdQ`'s elements, 8 of bf16 or fp16, as the host
        -- asserts (`_validate_head_dims`, flash_attn/cute/interface.py:130-137, `alignment = 16 //
        -- element_size`): each thread's 16-byte store of a row all within it
        { holds := D % 8 = 0 },
        -- the kernel compiled for `dq`'s head dimension (`_bwd_postprocess_convert`'s compile key,
        -- interface.py:2211; `dq` of `q`'s shape, :2552), `tile_hdim` it rounded up to
        -- `hdim_multiple_of` (flash_bwd_postprocess.py:162)
        { holds := D ≤ tile_hdim },
        -- `mdQaccum` as the host allocates it (`dq_accum`, interface.py:2569, :2590): `(batch, heads,
        -- seqlen_q_rounded · head_dim_rounded)`, varlen `(heads, total_q_rounded_padded · head_dim_rounded)`,
        -- the rows rounded up to `m_block_size` (`tile_m`, :2462, :2588), the head dimension to
        -- `hdim_multiple_of` (:2565, the postprocess's `tile_hdim` by the same, :3086)
        { holds := if mCuSeqlensQ then
                     mdQaccum.shape[0] = mdQ.shape[1]
                     ∧ mdQaccum.shape[1]
                       = (mdQ.shape[0] + mCuSeqlensQ.shape[0] * tile_m - 1) / tile_m * tile_m * tile_hdim
                   else
                     mdQaccum.shape[0] = mdQ.shape[0] ∧ mdQaccum.shape[1] = mdQ.shape[2]
                     ∧ mdQaccum.shape[2] = (mdQ.shape[1] + tile_m - 1) / tile_m * tile_m * tile_hdim },
        -- the tensors compiled 16-byte aligned, their strides but the last multiples of 16 bytes
        -- (`make_fake_bwd_tensors`, interface.py:1971, `divisibility = 128 // dtype.width`), as the call
        -- checks (CuTe DSL's tvm-ffi wrapper: "Misaligned Tensor data", "expected to be divisible by")
        { holds := mdQ % 16 = 0 ∧ mdQaccum % 16 = 0
                   ∧ (if mCuSeqlensQ then
                        mdQ.stride[0] % 8 = 0 ∧ mdQ.stride[1] % 8 = 0 ∧ mdQaccum.stride[0] % 4 = 0
                      else
                        mdQ.stride[0] % 8 = 0 ∧ mdQ.stride[1] % 8 = 0 ∧ mdQ.stride[2] % 8 = 0
                        ∧ mdQaccum.stride[0] % 4 = 0 ∧ mdQaccum.stride[1] % 4 = 0) },
        { tensor := input.scale
          var    := scale },
        { tensor := seqlen_q[b]
          var    := (if mSeqUsedQ then
                       mSeqUsedQ[b]
                     else if mCuSeqlensQ then mCuSeqlensQ[(b : ℕ) + 1] - mCuSeqlensQ[b]
                     else mdQ.shape[1]) },
        { tensor := (input.sink_tensors.map SinkBwd.dpsum).entries[h, r]
          var    := sink_tensors.dpsum
          layout := r * sink_tensors.dpsum.stride[0] + h * sink_tensors.dpsum.stride[1] },
        { tensor := (input.sink_tensors.map SinkBwd.lse).entries[h, r]
          var    := sink_tensors.lse
          layout := r * sink_tensors.lse.stride[0] + h * sink_tensors.lse.stride[1] },
        { tensor := (input.sink_tensors.map SinkBwd.sink).entries[h]
          var    := sink_tensors.sink
          layout := h * sink_tensors.sink.stride[0] },
        { tensor := B
          var    := (if mCuSeqlensQ then mCuSeqlensQ.shape[0] - 1 else mdQ.shape[0]) },
        { tensor := H
          var    := (if mCuSeqlensQ then mdQ.shape[1] else mdQ.shape[2]) },
        { tensor := D
          var    := (if mCuSeqlensQ then mdQ.shape[2] else mdQ.shape[3]) },
        { tensor := R
          var    := (if sink_tensors then sink_tensors.dpsum.shape[0] else 0) },
        -- `SingleTileScheduler`, varlen `SingleTileVarlenScheduler` (`tile_scheduler.py:283`, `:1296`)
        { grid := ((if mCuSeqlensQ then
                      (mdQ.shape[0] + B * (tile_m * cluster_size - 1)) / tile_m * mdQ.shape[1]
                    else (mdQ.shape[1] + tile_m - 1) / tile_m),
                   (if mCuSeqlensQ then 1 else mdQ.shape[2]),
                   (if mCuSeqlensQ then 1 else mdQ.shape[0])) } ]

      outputs := [
        -- mdQ in bf16: no test checks this kernel alone (`tests/cute/test_flash_attn.py:792` at 94e22c9 checks dq end
        -- to end, against a PyTorch implementation's own error), so PyTorch's default for bf16
        -- (`torch.testing.assert_close`: rtol 1.6e-2, atol 1e-5), as FA3's `FlashAttnBwdPostprocessConvertdQ`
        { tensor := output.mdQ[b, i, h, d]
          tolerance := (.allclose (1 / 100000) (16 / 1000))
          var    := mdQ
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mdQ.stride[0] + h * mdQ.stride[1]
                      + d * mdQ.stride[2]
                    else
                      b * mdQ.stride[0] + i * mdQ.stride[1] + h * mdQ.stride[2]
                      + d * mdQ.stride[3] },
        { tensor := output.dsink.entries[h]
          var    := sink_tensors.dsink
          layout := h * sink_tensors.dsink.stride[0] } ] }

end

end CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_postprocess
