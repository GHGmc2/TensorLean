import CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd

/-!
# `flash_attention_4/src/flash_attn/cute/flash_bwd_sm90.py`

## `FlashAttentionBackwardSm90` (`:46`)

`backward` of each problem.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90

open Spec flash_bwd flash_fwd Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 1600000 in
@[kernel "FlashAttentionBackwardSm90"]
def FlashAttentionBackwardSm90_spec (B Hk G D Dv NQB NKB : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) :
    KernelSpec
      (State := BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
      (In := BatchGrad 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k)
      (Out := BwdOut 𝕜 B Hk D Dv seqlen_k) :=
  { backward B Hk G D Dv NQB NKB seqlen_q seqlen_k with
    Pre := fun state input =>
      BwdState.Valid state input ∧
      (∀ b i h d, |input.mQ b i h d| ≤ sigmaRange * 15 / 4) ∧
      (∀ b j h d, |input.mK b j h d| ≤ sigmaRange) ∧
      (∀ b j h e, |input.mV b j h e| ≤ sigmaRange) ∧
      -- `softmax_scale_log2` normal positive (`≥ 1/12`, `D ≤ 256` gives `softmax_scale ≥ 1/16`,
      -- and without softcapping `D ≥ 64` gives `softmax_scale ≤ 1/8`, `softmax_scale_log2 ≤ 1/5`,
      -- matching FA-3 `flash_bwd_kernel_sm90.lean:65`); `.ftz` or `0` would make `-∞ · 0` NaN
      (1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 1 / 5) ∧
      (∀ c ∈ input.softmax_scale, 1 / 16 ≤ c ∧ c ≤ 1) ∧
      (∀ b i h e, |input.mdO b i h e| ≤ sigmaRange) ∧
      (∀ b h i, -(3 / 2 * (16 * sigmaRange * sigmaRange)) ≤ input.mLSE b h i ∧
        input.mLSE b h i ≤ 3 / 2 * (16 * sigmaRange * sigmaRange + 9)) ∧
      (∀ b h i, |input.mdPsum b h i| ≤ 256 * sigmaRange * sigmaRange) ∧
      (∀ b h i d, |state.mdQaccum b h i d| ≤ 0) ∧
      (∀ f ∈ state.mdK, ∀ b g j d, |f b g j d| ≤ 0) ∧
      (∀ f ∈ state.mdV, ∀ b g j e, |f b g j e| ≤ 0) ∧
      (∀ b, 1 ≤ seqlen_q b ∧ seqlen_q b ≤ 1048576) ∧ ∀ b, 1 ≤ seqlen_k b ∧ seqlen_k b ≤ 1048576
    -- the kernel's tensors are the arguments transposed (`:393`): `(s, d, h, b)`, varlen
    -- (`mCuSeqlensQ`, `mCuSeqlensK` given) `(total, d, h)` with problem `b`'s rows after row
    -- `mCuSeqlens[b]`, the log-sum-exp and `mdPsum` `(s, h, b)` (`(total, h)`, at the offset padded
    -- to `tile_m`); the 1-D index tensors contiguous; `mdQaccum` `(·, h, b)` (varlen `(·, h)`, problem
    -- `b` from its padded offset) holds tiles of `tile_m` rows, each in the order of the two
    -- warpgroups' WGMMA accumulators of `dQ` transposed (`dQ_swapAB`), written through smem by 4
    -- values a thread and added by TMA (`dQaccum_store`, `:1802`), the order
    -- `FlashAttentionBackwardPostprocess` reads; `score_mod`, `score_mod_bwd` and `mask_mod` are
    -- compiled in, and a block-sparse pattern is count and index tensors: not in the layout
    Layout := with (mQ, mK, mV, mdO, mLSE, mdPsum, mdQaccum, mdK, mdV, mCuSeqlensQ, mCuSeqlensK,
                    mSeqUsedQ, mSeqUsedK, softmax_scale_log2, softmax_scale, window_size_left,
                    window_size_right, score_mod, score_mod_bwd, mask_mod, blocksparse_tensors,
                    tile_m, tile_n, tile_hdim, tile_hdimv, check_hdim_oob, check_hdim_v_oob, dQ_swapAB,
                    AtomLayoutMdQ, num_wg_dQ, qhead_per_kvhead, deterministic)
      { inputs := [
        -- mQ, mK, mV, mdO (and the outputs mdK, mdV) through the TMA maps the host builds from the
        -- tensors: their boxes and swizzles compiled in, their extents the tensor's shape with its
        -- unit-stride dimension first, as the compiled kernel's metadata gives them (as the forward's)
        { tensor := input.mQ[b, i, h, d]
          var    := mQ
          box    := (mQ.box[0], mQ.box[1], mQ.box[2], mQ.box[3])
          extent := (mQ.extent[0], mQ.extent[1], mQ.extent[2], mQ.extent[3])
          swizzle := mQ.swizzle
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mQ.stride[0] + d * mQ.stride[1] + h * mQ.stride[2]
                    else
                      i * mQ.stride[0] + d * mQ.stride[1] + h * mQ.stride[2] + b * mQ.stride[3] },
        { tensor := input.mK[b, j, g, d]
          var    := mK
          box    := (mK.box[0], mK.box[1], mK.box[2], mK.box[3])
          extent := (mK.extent[0], mK.extent[1], mK.extent[2], mK.extent[3])
          swizzle := mK.swizzle
          layout := if mCuSeqlensK then
                      (mCuSeqlensK[b] + j) * mK.stride[0] + d * mK.stride[1] + g * mK.stride[2]
                    else
                      j * mK.stride[0] + d * mK.stride[1] + g * mK.stride[2] + b * mK.stride[3] },
        { tensor := input.mV[b, j, g, e]
          var    := mV
          box    := (mV.box[0], mV.box[1], mV.box[2], mV.box[3])
          extent := (mV.extent[0], mV.extent[1], mV.extent[2], mV.extent[3])
          swizzle := mV.swizzle
          layout := if mCuSeqlensK then
                      (mCuSeqlensK[b] + j) * mV.stride[0] + e * mV.stride[1] + g * mV.stride[2]
                    else
                      j * mV.stride[0] + e * mV.stride[1] + g * mV.stride[2] + b * mV.stride[3] },
        { tensor := seqlen_q[b]
          var    := (if mSeqUsedQ then
                       mSeqUsedQ[b]
                     else if mCuSeqlensQ then mCuSeqlensQ[(b : ℕ) + 1] - mCuSeqlensQ[b]
                     else mQ.shape[0]) },
        { tensor := seqlen_k[b]
          var    := (if mSeqUsedK then
                       mSeqUsedK[b]
                     else if mCuSeqlensK then mCuSeqlensK[(b : ℕ) + 1] - mCuSeqlensK[b]
                     else mK.shape[0]) },
        { tensor := input.softmax_scale_log2
          var    := softmax_scale_log2 },
        { tensor := input.softmax_scale
          var    := softmax_scale },
        { tensor := input.window_size_left
          var    := window_size_left },
        { tensor := input.window_size_right
          var    := window_size_right },
        { tensor := input.mdO[b, i, h, e]
          var    := mdO
          box    := (mdO.box[0], mdO.box[1], mdO.box[2], mdO.box[3])
          extent := (mdO.extent[0], mdO.extent[1], mdO.extent[2], mdO.extent[3])
          swizzle := mdO.swizzle
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mdO.stride[0] + e * mdO.stride[1]
                      + h * mdO.stride[2]
                    else
                      i * mdO.stride[0] + e * mdO.stride[1] + h * mdO.stride[2]
                      + b * mdO.stride[3] },
        { tensor := input.mLSE[b, h, i]
          var    := mLSE
          layout := if mCuSeqlensQ then
                      ((mCuSeqlensQ[b] + b * tile_m) / tile_m * tile_m + i) * mLSE.stride[0]
                      + h * mLSE.stride[1]
                    else
                      i * mLSE.stride[0] + h * mLSE.stride[1] + b * mLSE.stride[2] },
        { tensor := input.mdPsum[b, h, i]
          var    := mdPsum
          layout := if mCuSeqlensQ then
                      ((mCuSeqlensQ[b] + b * tile_m) / tile_m * tile_m + i) * mdPsum.stride[0]
                      + h * mdPsum.stride[1]
                    else
                      i * mdPsum.stride[0] + h * mdPsum.stride[1] + b * mdPsum.stride[2] },
        { tensor := state.mdQaccum[b, h, i, d]
          var    := mdQaccum
          layout := (if mCuSeqlensQ then
                       (mCuSeqlensQ[b] + b * tile_m) / tile_m * tile_m * tile_hdim
                       + h * mdQaccum.stride[1]
                     else h * mdQaccum.stride[1] + b * mdQaccum.stride[2])
                    + i / tile_m * (tile_m * tile_hdim)
                    + d / 64 * (tile_m * 64) + i % tile_m / 8 * 512 + d % 64 / 16 * 128
                    + d % 8 * 16 + i % tile_m % 8 / 2 * 4 + d % 16 / 8 * 2 + i % tile_m % 2 },
        -- the configuration whose tile order the layout gives
        { holds := dQ_swapAB = 1 ∧ AtomLayoutMdQ = 1 ∧ num_wg_dQ = 2 ∧ tile_hdim = 128 },
        -- one query head a KV head (`:896`): grouped-query attention's `dk_accum`, `dv_accum` order
        -- not written
        { holds := qhead_per_kvhead = 1 ∧ mQ.shape[2] = mK.shape[2] },
        -- the host launches nothing for an empty `q` or `k` (`_flash_attn_bwd` returns zeros where
        -- `q.numel() == 0 or k.numel() == 0`, flash_attn/cute/interface.py:2294): rows of each
        { holds := 0 < mQ.shape[0] ∧ 0 < mK.shape[0] },
        -- the tensors' sizes the compile shares one (`make_fake_bwd_tensors`'s shared `sym_int`s,
        -- interface.py:1986-1993), in the kernel's order `(s, d, h, b)`: `mdO` `mQ`'s rows, heads and
        -- batch and `mV`'s head dimension; `mK` `mQ`'s head dimension; `mV`, `mdK`, `mdV` `mK`'s rows,
        -- heads and batch, `mdK` its head dimension, `mdV` `mV`'s; neither varlen, one batch
        { holds := mdO.shape[0] = mQ.shape[0] ∧ mdO.shape[1] = mV.shape[1] ∧ mdO.shape[2] = mQ.shape[2]
                   ∧ mK.shape[1] = mQ.shape[1] ∧ mV.shape[0] = mK.shape[0] ∧ mV.shape[2] = mK.shape[2]
                   ∧ mdK.shape[0] = mK.shape[0] ∧ mdK.shape[1] = mK.shape[1] ∧ mdK.shape[2] = mK.shape[2]
                   ∧ mdV.shape[0] = mK.shape[0] ∧ mdV.shape[1] = mV.shape[1] ∧ mdV.shape[2] = mK.shape[2]
                   ∧ (if mCuSeqlensQ then 0 = 0 else mdO.shape[3] = mQ.shape[3])
                   ∧ (if mCuSeqlensK then 0 = 0
                      else mV.shape[3] = mK.shape[3] ∧ mdK.shape[3] = mK.shape[3] ∧ mdV.shape[3] = mK.shape[3]
                        ∧ (if mCuSeqlensQ then 0 = 0 else mK.shape[3] = mQ.shape[3])) },
        -- the head dimensions the kernel is compiled for (the compile key's): `tile_hdim`, `tile_hdimv`
        -- themselves where their columns are unchecked (`check_hdim_oob`, flash_bwd_sm90.py:81-87)
        { holds := (check_hdim_oob ∨ mQ.shape[1] = tile_hdim) ∧ (check_hdim_v_oob ∨ mV.shape[1] = tile_hdimv) },
        -- `mLSE`, `mdPsum`, `mdQaccum` as the host allocates them (`lse_log2`, `dpsum`, `dq_accum`,
        -- interface.py:2568-2598): `mQ`'s rows rounded up to `tile_m` (`m_block_size`), varlen after
        -- each problem's padding (`total_q_rounded_padded`), `mdQaccum`'s each of `head_dim_rounded`
        -- entries (`tile_hdim` where the columns are unchecked: 128, a multiple of 32 and 64), their
        -- heads and batch `mQ`'s; 16-byte aligned, the strides but the unit one multiples of 4
        -- elements (`make_fake_bwd_tensors`'s `divisibility=4`, interface.py:2002-2004)
        { holds := (if mCuSeqlensQ then
                      mLSE.shape[0] = (mQ.shape[0] + mCuSeqlensQ.shape[0] * tile_m - 1) / tile_m * tile_m
                      ∧ mLSE.shape[1] = mQ.shape[2]
                    else
                      mLSE.shape[0] = (mQ.shape[0] + tile_m - 1) / tile_m * tile_m
                      ∧ mLSE.shape[1] = mQ.shape[2] ∧ mLSE.shape[2] = mQ.shape[3]
                      ∧ mdPsum.shape[2] = mQ.shape[3] ∧ mdQaccum.shape[2] = mQ.shape[3])
                   ∧ mdPsum.shape[0] = mLSE.shape[0] ∧ mdPsum.shape[1] = mQ.shape[2] ∧ mdQaccum.shape[1] = mQ.shape[2]
                   ∧ (check_hdim_oob ∨ mdQaccum.shape[0] = mLSE.shape[0] * tile_hdim)
                   ∧ mLSE % 16 = 0 ∧ mdPsum % 16 = 0 ∧ mdQaccum % 16 = 0
                   ∧ mLSE.stride[1] % 4 = 0 ∧ mdPsum.stride[1] % 4 = 0 ∧ mdQaccum.stride[1] % 4 = 0
                   ∧ (if mCuSeqlensQ then 0 = 0
                      else mLSE.stride[2] % 4 = 0 ∧ mdPsum.stride[2] % 4 = 0 ∧ mdQaccum.stride[2] % 4 = 0) },
        { tensor := input.score_mod.isSome
          var    := (if score_mod then 1 else 0) },
        { tensor := input.score_mod_bwd.isSome
          var    := (if score_mod_bwd then 1 else 0) },
        { tensor := input.mask_mod.isSome
          var    := (if mask_mod then 1 else 0) },
        { tensor := input.blocksparse_tensors.isSome
          var    := (if blocksparse_tensors then 1 else 0) },
        { tensor := B
          var    := (if mCuSeqlensQ then mCuSeqlensQ.shape[0] - 1 else mQ.shape[3]) },
        { tensor := Hk
          var    := mK.shape[2] },
        { tensor := G
          var    := (mQ.shape[2] / mK.shape[2]) },
        { tensor := D
          var    := mQ.shape[1] },
        { tensor := Dv
          var    := mV.shape[1] },
        { holds := (if blocksparse_tensors then 1 else NQB = 0 ∧ NKB = 0) },
        -- not deterministic: the deterministic kernel's tiles wait on semaphores in a workspace no
        -- spec gives yet
        { holds := deterministic = 0 },
        -- the tile scheduler's grid (`:519`), over blocks of `tile_n` keys: varlen
        -- (`SingleTileVarlenScheduler`) or one tile each (`SingleTileScheduler`)
        { grid := ((if mCuSeqlensK then (mK.shape[0] + B * (tile_n - 1)) / tile_n * mQ.shape[2]
                    else if mSeqUsedK then
                      (mK.shape[0] * mK.shape[3] + B * (tile_n - 1)) / tile_n * mQ.shape[2]
                    else (mK.shape[0] + tile_n - 1) / tile_n),
                   (if mCuSeqlensK then 1 else if mSeqUsedK then 1 else mQ.shape[2]),
                   (if mCuSeqlensK then 1 else if mSeqUsedK then 1 else mK.shape[3])) } ]

        outputs := [
        { tensor := state.mdQaccum[b, h, i, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (BwdState.scale old(state) input).mdQaccum[b, h, i, d]
          var    := mdQaccum
          layout := (if mCuSeqlensQ then
                       (mCuSeqlensQ[b] + b * tile_m) / tile_m * tile_m * tile_hdim
                       + h * mdQaccum.stride[1]
                     else h * mdQaccum.stride[1] + b * mdQaccum.stride[2])
                    + i / tile_m * (tile_m * tile_hdim)
                    + d / 64 * (tile_m * 64) + i % tile_m / 8 * 512 + d % 64 / 16 * 128
                    + d % 8 * 16 + i % tile_m % 8 / 2 * 4 + d % 16 / 8 * 2 + i % tile_m % 2 },
        { tensor := output.mdK.entries[b, j, g, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (BwdOut.scale input).mdK.entries[b, j, g, d]
          var    := mdK
          box    := (mdK.box[0], mdK.box[1], mdK.box[2], mdK.box[3])
          extent := (mdK.extent[0], mdK.extent[1], mdK.extent[2], mdK.extent[3])
          swizzle := mdK.swizzle
          layout := if mCuSeqlensK then
                      (mCuSeqlensK[b] + j) * mdK.stride[0] + d * mdK.stride[1]
                      + g * mdK.stride[2]
                    else
                      j * mdK.stride[0] + d * mdK.stride[1] + g * mdK.stride[2]
                      + b * mdK.stride[3] },
        { tensor := output.mdV.entries[b, j, g, e]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (BwdOut.scale input).mdV.entries[b, j, g, e]
          var    := mdV
          box    := (mdV.box[0], mdV.box[1], mdV.box[2], mdV.box[3])
          extent := (mdV.extent[0], mdV.extent[1], mdV.extent[2], mdV.extent[3])
          swizzle := mdV.swizzle
          layout := if mCuSeqlensK then
                      (mCuSeqlensK[b] + j) * mdV.stride[0] + e * mdV.stride[1]
                      + g * mdV.stride[2]
                    else
                      j * mdV.stride[0] + e * mdV.stride[1] + g * mdV.stride[2]
                      + b * mdV.stride[3] } ] } }

end CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90
