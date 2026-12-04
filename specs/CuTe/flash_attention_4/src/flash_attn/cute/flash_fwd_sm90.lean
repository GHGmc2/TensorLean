import CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd

/-!
# `flash_attention_4/src/flash_attn/cute/flash_fwd_sm90.py`

## `FlashAttentionForwardSm90` (`:52`)

`forward` of each problem, with one split and no fp8 scales.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_sm90

open Spec flash_fwd Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

section
variable (B Hk G D Dv NQB NKB : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)

local notation "In" => BatchFwdIn 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k (fun _ => 1)
local notation "Out" => BatchFwdOut 𝕜 B Hk G Dv seqlen_q (fun _ => 1)

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 400000 in
@[kernel "FlashAttentionForwardSm90"]
def FlashAttentionForwardSm90_spec : KernelSpec In Out where
  -- mQ: `torch.randn`, times `softcap / 4` with softcapping (flash-attention
  -- tests/cute/test_flash_attn.py:411-416), softcap at most 15 (:302); mK, mV, learnable_sink:
  -- `torch.randn` (:419, :427, :456); softmax_scale_log2: `scale · log₂ e`, or `log₂ e` with
  -- `score_mod`, below 3/2; softmax_scale: at most 1. Both positive (a scale of 0 makes a masked
  -- score's `-∞ · 0` NaN, softmax.py:229: an input the host does not reject, the kernel's NaN)
  Pre _ (input : In) : Prop := input.Valid ∧
    (∀ b i h d, |input.mQ b i h d| ≤ sigmaRange * 15 / 4) ∧
    (∀ b j h d, |input.mK b j h d| ≤ sigmaRange) ∧
    (∀ b j h e, |input.mV b j h e| ≤ sigmaRange) ∧
    -- `softmax_scale_log2` normal positive (`≤ 1/5` without `score_mod`, where `D ≥ 64` gives
    -- `softmax_scale = 1/√D ≤ 1/8` and `softmax_scale · log₂ e ≤ 0.181 < 1/5`, matching
    -- `flash_bwd_sm90.lean:36` and FA-3 `flash_bwd_kernel_sm90.lean:65`)
    (1 / 2 ^ 126 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 1 / 5) ∧
    (∀ c ∈ input.softmax_scale, 0 < c ∧ c ≤ 1) ∧
    (∀ s ∈ input.learnable_sink, ∀ h, |s h| ≤ sigmaRange) ∧
    -- (each sequence's queries and keys at most 2^20 (1M tokens, an LLM's longest context): the theorem's parameter,
    -- chosen by the user (2026-11-21), as FA3 BwdSm90's (`flash_bwd_kernel_sm90.lean`, 2026-11-15); the design bounds
    -- them by its `int32` shapes alone, and the error bound grows with the key blocks the online softmax runs over, so
    -- it is proved for every length up to it)
    (∀ b, 1 ≤ seqlen_q b ∧ seqlen_q b ≤ 1048576) ∧ ∀ b, 1 ≤ seqlen_k b ∧ seqlen_k b ≤ 1048576
  f_math _ (input : In) : Out := batchForward input
  -- the kernel's tensors are the arguments transposed (`:197`): `(s, d, h, b)`, varlen
  -- (`mCuSeqlensQ`, `mCuSeqlensK` given) `(total, d, h)` with problem `b`'s rows after row
  -- `mCuSeqlens[b]`, the log-sum-exp `(s, h, b)` (`(total, h)`); with `mPageTable` the keys in pages
  -- `(page_size, d, h_k, num_pages)`; the 1-D index tensors contiguous; `score_mod` and `mask_mod`
  -- are compiled in, a block-sparse pattern is count and index tensors (`blocksparse_tensors`), and
  -- the splits `keySplit` are the kernel's: not in the layout
  Layout := with (mQ, mK, mV, mO, mLSE, mCuSeqlensQ, mCuSeqlensK, mSeqUsedQ, mSeqUsedK, mPageTable,
                  softmax_scale_log2, softmax_scale, window_size_left, window_size_right,
                  learnable_sink, score_mod, mask_mod, blocksparse_tensors, is_causal, tile_m,
                  qhead_per_kvhead, tile_hdim, tile_hdimv, check_hdim_oob, check_hdim_v_oob)
    { inputs := [
        -- mQ, mK, mV, mO through the TMA maps the host builds from the tensors
        -- (`cpasync.make_tiled_tma_atom`, `make_packgqa_tiled_tma_atom` with `pack_gqa`, :274-316): their
        -- boxes and swizzles compiled in, their extents the tensor's shape with its unit-stride
        -- dimension first (`(d, s, h, b)`), as the compiled kernel's metadata gives them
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
          layout := if mPageTable then
                      mPageTable[b * mPageTable.stride[0] + j / mK.shape[0] * mPageTable.stride[1]]
                      * mK.stride[3]
                      + (j % mK.shape[0]) * mK.stride[0] + d * mK.stride[1] + g * mK.stride[2]
                    else if mCuSeqlensK then
                      (mCuSeqlensK[b] + j) * mK.stride[0] + d * mK.stride[1] + g * mK.stride[2]
                    else
                      j * mK.stride[0] + d * mK.stride[1] + g * mK.stride[2] + b * mK.stride[3] },
        { tensor := input.mV[b, j, g, e]
          var    := mV
          box    := (mV.box[0], mV.box[1], mV.box[2], mV.box[3])
          extent := (mV.extent[0], mV.extent[1], mV.extent[2], mV.extent[3])
          swizzle := mV.swizzle
          layout := if mPageTable then
                      mPageTable[b * mPageTable.stride[0] + j / mV.shape[0] * mPageTable.stride[1]]
                      * mV.stride[3]
                      + (j % mV.shape[0]) * mV.stride[0] + e * mV.stride[1] + g * mV.stride[2]
                    else if mCuSeqlensK then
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
                     else if mCuSeqlensK then
                       mCuSeqlensK[(b : ℕ) + 1] - mCuSeqlensK[b]
                     else
                       (if mPageTable then mK.shape[0] * mPageTable.shape[1] else mK.shape[0])) },
        { tensor := input.softmax_scale_log2
          var    := softmax_scale_log2 },
        { tensor := input.softmax_scale
          var    := softmax_scale },
        { tensor := input.window_size_left
          var    := window_size_left },
        -- a causal launch passes no window (`interface.py:437`)
        { tensor := input.window_size_right
          var    := (if is_causal then 0 else window_size_right) },
        { tensor := input.learnable_sink.entries[h]
          var    := learnable_sink
          layout := h * learnable_sink.stride[0] },
        { tensor := input.score_mod.isSome
          var    := (if score_mod then 1 else 0) },
        { tensor := input.mask_mod.isSome
          var    := (if mask_mod then 1 else 0) },
        { tensor := input.blocksparse_tensors.isSome
          var    := (if blocksparse_tensors then 1 else 0) },
        -- one split
        { tensor := input.keySplit[b, h, i, j]
          var    := 0 },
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
        -- the query heads per key/value head: the host asserts `num_head % num_head_kv == 0`
        -- (`interface.py:845`) and compiles a kernel per `num_head // num_head_kv` (its compile key's
        -- `nheads_per_kv`, `:1458`), the kernel's `qhead_per_kvhead`
        { holds := mQ.shape[2] = qhead_per_kvhead * mK.shape[2] },
        -- `k` and `v` as the host checks them (interface.py:776-785): `(b, s_k, h_k, d)` and
        -- `(b, s_k, h_k, d_v)`, of `q`'s batch (with `cu_seqlens_q`, its count) and head dimension and
        -- `v`'s keys and heads; paged `(num_pages, page_size, h_k, ·)`, varlen `(total_k, h_k, ·)`; the
        -- kernel's transposed, `(s_k, d, h_k, b)`
        { holds := mK.shape[1] = mQ.shape[1] ∧ mK.shape[0] = mV.shape[0] ∧ mK.shape[2] = mV.shape[2]
                   ∧ (if mCuSeqlensK then 0 = 0
                      else if mPageTable then mK.shape[3] = mV.shape[3]
                      else mK.shape[3] = (if mCuSeqlensQ then mCuSeqlensQ.shape[0] - 1 else mQ.shape[3])
                           ∧ mV.shape[3] = mK.shape[3]) },
        -- a launch with keys and queries: with `seqlen_k` (`v.shape[-3]`, paged `num_pages · page_size`,
        -- interface.py:770-773) or `total_q` (`batch_size · seqlen_q`, varlen `q.shape[0]`, :758-762) 0 the
        -- host writes `out` 0 and `lse` `-∞` itself and launches nothing (:896)
        { holds := (if mPageTable then 0 < mV.shape[0] ∧ 0 < mV.shape[3] else 0 < mV.shape[0])
                   ∧ (if mCuSeqlensQ then 0 < mQ.shape[0] else 0 < mQ.shape[0] ∧ 0 < mQ.shape[3]) },
        -- the kernel compiled for `head_dim` and `head_dim_v` (the compile key, interface.py:1456), each
        -- rounded up to `hdim_multiple_of`, its columns past them unchecked where the two are one
        -- (flash_fwd.py:83-89)
        { holds := D ≤ tile_hdim ∧ (check_hdim_oob ∨ D = tile_hdim)
                   ∧ Dv ≤ tile_hdimv ∧ (check_hdim_v_oob ∨ Dv = tile_hdimv) },
        -- `out` and `lse` as the host allocates or checks them (interface.py:871, :875, :892): `mO` `mQ`'s
        -- rows, heads and batch and `mV`'s head dimension, `mLSE` (where given: its unit stride compiled
        -- in) `mQ`'s rows, heads and batch; no stride of theirs 0 (`validate_output_layout`,
        -- cute_dsl_utils.py:104)
        { holds := mO.shape[0] = mQ.shape[0] ∧ mO.shape[1] = mV.shape[1] ∧ mO.shape[2] = mQ.shape[2]
                   ∧ mO.stride[0] ≠ 0 ∧ mO.stride[2] ≠ 0
                   ∧ (if mCuSeqlensQ then 0 = 0 else mO.shape[3] = mQ.shape[3] ∧ mO.stride[3] ≠ 0)
                   ∧ (if mLSE.stride[0] then
                        mLSE.shape[0] = mQ.shape[0] ∧ mLSE.shape[1] = mQ.shape[2] ∧ mLSE.stride[1] ≠ 0
                        ∧ (if mCuSeqlensQ then 0 = 0 else mLSE.shape[2] = mQ.shape[3] ∧ mLSE.stride[2] ≠ 0)
                      else 0 = 0) },
        -- the tile scheduler's grid (`:352`): varlen, causal (LPT) or one tile of rows each
        { grid := ((if mCuSeqlensQ then (mQ.shape[0] + B * (tile_m - 1)) / tile_m * mQ.shape[2]
                    else if mSeqUsedQ then
                      (mQ.shape[0] * mQ.shape[3] + B * (tile_m - 1)) / tile_m * mQ.shape[2]
                    else if is_causal then
                      (mQ.shape[0] + tile_m - 1) / tile_m * mQ.shape[2] * mQ.shape[3]
                    else (mQ.shape[0] + tile_m - 1) / tile_m),
                   (if mCuSeqlensQ then 1 else if mSeqUsedQ then 1 else if is_causal then 1
                    else mQ.shape[2]),
                   (if mCuSeqlensQ then 1 else if mSeqUsedQ then 1 else if is_causal then 1
                    else mQ.shape[3])) } ]

      outputs := [
        { tensor := output.mO[b, _, i, h, e]
          -- over `seqlen_k ≤ 1048576` (8192 Hopper bf16 WGMMA blocks), worst-case relative error is `9.16% < 1/10`
          tolerance := (.byFormat [(.bf16, .scaled (1 / 10) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000))])
          scale  := input.scale[b, _, i, h, e]
          var    := mO
          box    := (mO.box[0], mO.box[1], mO.box[2], mO.box[3])
          extent := (mO.extent[0], mO.extent[1], mO.extent[2], mO.extent[3])
          swizzle := mO.swizzle
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mO.stride[0] + e * mO.stride[1] + h * mO.stride[2]
                    else
                      i * mO.stride[0] + e * mO.stride[1] + h * mO.stride[2] + b * mO.stride[3] },
        { tensor := output.mLSE[b, _, h, i]
          -- rtol PyTorch's fp32 default (`1.3e-6`); atol `3e-2` (over `seqlen_k ≤ 1048576` = 8192
          -- key blocks, worst-case row-sum relative error is `2.66%` → `0.0273 < 3e-2`)
          tolerance := (.allclose (3 / 100) (13 / 10000000))
          var    := mLSE
          layout := if mCuSeqlensQ then (mCuSeqlensQ[b] + i) * mLSE.stride[0] + h * mLSE.stride[1]
                    else i * mLSE.stride[0] + h * mLSE.stride[1] + b * mLSE.stride[2] } ] }

end

end CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_sm90
