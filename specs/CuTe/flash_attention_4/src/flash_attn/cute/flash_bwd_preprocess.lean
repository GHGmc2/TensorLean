import Spec

/-!
# `flash_attention_4/src/flash_attn/cute/flash_bwd_preprocess.py`

## `FlashAttentionBackwardPreprocess` (`:38`)

`mPdPsum = (dO * O).sum(-1) - dLSE` (`dLSE = 0` without), `mLSElog2 = lse · log₂ e` (`0` for
`lse = -∞`), and with `mRowMax` given `mScaleP = exp(log 2 · softmax_scale_log2 · row_max - lse)`
per key block (`0` when either is `-∞`), each problem in its rows; the kernel takes the scale as
`softmax_scale_log2 = softmax_scale · log₂ e`. The state is `mdQaccum`, cleared when given.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

structure FlashAttentionBackwardPreprocess_In (𝕜 : Type) (B H Dv N : ℕ) (seqlen_q : Fin B → ℕ) where
  /-- stored as `mO + mOlo` with `mOlo` given -/
  mO : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, Dv]
  mdO : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, Dv]
  mLSE : Option ((b : Fin B) → Tensor (WithBot 𝕜) [H, seqlen_q b])
  mdLSE : Option ((b : Fin B) → Tensor 𝕜 [H, seqlen_q b])
  /-- of each of `N` key blocks -/
  mRowMax : Option ((b : Fin B) → Tensor (WithBot 𝕜) [seqlen_q b, N, H])
  /-- `softmax_scale · log₂ e` -/
  softmax_scale_log2 : 𝕜
  /-- `mLSElog2` is given -/
  writeLseLog2 : Bool
  /-- `mdQaccum` is given, and cleared -/
  clearDqAccum : Bool

structure FlashAttentionBackwardPreprocess_Out (𝕜 : Type) (B H N : ℕ) (seqlen_q : Fin B → ℕ) where
  mPdPsum : (b : Fin B) → Tensor 𝕜 [H, seqlen_q b]
  mLSElog2 : Option ((b : Fin B) → Tensor 𝕜 [H, seqlen_q b])
  mScaleP : Option ((b : Fin B) → Tensor 𝕜 [seqlen_q b, N, H])

section
variable (B H D Dv N : ℕ) (seqlen_q : Fin B → ℕ)

local notation "In" => FlashAttentionBackwardPreprocess_In 𝕜 B H Dv N seqlen_q
local notation "Out" => FlashAttentionBackwardPreprocess_Out 𝕜 B H N seqlen_q
set_option quotPrecheck false in
local notation "State" => (b : Fin B) → Tensor 𝕜 [H, seqlen_q b, D]

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 1600000 in
@[kernel "FlashAttentionBackwardPreprocess"]
def FlashAttentionBackwardPreprocess_spec : KernelSpec In Out State where
  -- mO: the forward's output, a convex combination of `v`'s rows; mdO: `torch.randn_like`
  -- (flash-attention tests/cute/test_flash_attn.py:593, :3029); mLSE: the forward's logsumexp, its
  -- finite values within the scores' `sqrt(D) · sigmaRange²` (D ≤ 256, :316) plus
  -- `log(seqlen_k) < 9` (seqlen_k ≤ 4096, :345), as `flash_bwd_postprocess`'s lse; softmax_scale_log2:
  -- below 3/2
  Pre (_ : State) (input : In) : Prop :=
    (input.writeLseLog2 → input.mLSE.isSome) ∧ (input.mRowMax.isSome → input.mLSE.isSome) ∧
    (∀ b i h e, |input.mO b i h e| ≤ sigmaRange) ∧
    (∀ b i h e, |input.mdO b i h e| ≤ sigmaRange) ∧
    (∀ lse ∈ input.mLSE, ∀ b h i (x : 𝕜), lse b h i = x →
      -(16 * sigmaRange * sigmaRange) ≤ x ∧ x ≤ 16 * sigmaRange * sigmaRange + 9) ∧
    (0 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 3 / 2)
  f_machine (state : State) (input : In) : State :=
    if input.clearDqAccum then 0 else state
  f_math (_ : State) (input : In) : Out :=
    let { mO, mdO, mLSE, mdLSE, mRowMax, softmax_scale_log2, writeLseLog2, .. } := input
    let finite {s : List ℕ} (x : Tensor (WithBot 𝕜) s) : Tensor 𝕜 s :=
      Tensor.nan_to_num(x, neginf := 0)
    { mPdPsum := fun b h i =>
        (∑ e, mdO[b, i, h, e] * mO[b, i, h, e]) - (mdLSE.map (·[b, h, i])).getD 0
      mLSElog2 :=
        if let (true, some lse) := (writeLseLog2, mLSE) then
          some fun b h i => (finite (lse b))[h, i] / (log 2 : 𝕜)
        else
          none
      mScaleP :=
        if let (some rowMax, some lse) := (mRowMax, mLSE) then
          some fun b i n h =>
            if rowMax[b, i, n, h] = -∞ ∨ lse[b, h, i] = -∞ then 0
            else exp((log 2 : 𝕜) * softmax_scale_log2 * (finite (rowMax b))[i, n, h]
                     - (finite (lse b))[h, i])
        else
          none }
  -- launched on the tile scheduler's grid (`:266`): `(cdiv(seqlen, tile_m), H, B)`, varlen
  -- `(cdiv(total + B * (tile_m - 1), tile_m) * H, 1, 1)`. The kernel's tensors are the arguments
  -- transposed (`:190`): `mO` `(s, d, h, b)` (varlen `(total, d, h)`), the LSE-like `(s, h, b)`
  -- (`(total, h)`), `mRowMax` `(s, n, h, b)` (`(total, n, h)`); `mdQaccum` is cleared in the
  -- kernel's tile order, here each row's `head_dim_padded` entries in turn; without `pack_gqa`.
  -- `mPdPsum`, `mLSElog2`, `mScaleP` are intermediate results the backward kernel reads, no test
  -- checks them
  Layout := with (mO, mdO, mPdPsum, mLSE, mLSElog2, mdQaccum, mdLSE, mRowMax, mScaleP, mCuSeqlensQ,
                  mSeqUsedQ, softmax_scale_log2, tile_m, head_dim_padded, use_padded_offsets,
                  pack_gqa, head_dim_v_padded, check_hdim_v_oob)
    { inputs := [
        { tensor := input.mO[b, i, h, e]
          var    := mO
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mO.stride[0] + e * mO.stride[1] + h * mO.stride[2]
                    else
                      i * mO.stride[0] + e * mO.stride[1] + h * mO.stride[2] + b * mO.stride[3] },
        { tensor := input.mdO[b, i, h, e]
          var    := mdO
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mdO.stride[0] + e * mdO.stride[1] + h * mdO.stride[2]
                    else
                      i * mdO.stride[0] + e * mdO.stride[1] + h * mdO.stride[2] + b * mdO.stride[3] },
        { tensor := input.mLSE.entries[b, h, i]
          var    := mLSE
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mLSE.stride[0] + h * mLSE.stride[1]
                    else
                      i * mLSE.stride[0] + h * mLSE.stride[1] + b * mLSE.stride[2] },
        { tensor := input.mdLSE.entries[b, h, i]
          var    := mdLSE
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mdLSE.stride[0] + h * mdLSE.stride[1]
                    else
                      i * mdLSE.stride[0] + h * mdLSE.stride[1] + b * mdLSE.stride[2] },
        { tensor := input.mRowMax.entries[b, i, n, h]
          var    := mRowMax
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mRowMax.stride[0] + n * mRowMax.stride[1]
                      + h * mRowMax.stride[2]
                    else
                      i * mRowMax.stride[0] + n * mRowMax.stride[1] + h * mRowMax.stride[2]
                      + b * mRowMax.stride[3] },
        { tensor := state[b, h, i, e]
          var    := mdQaccum
          layout := if mCuSeqlensQ then
                      (((mCuSeqlensQ[b] + b * tile_m) / tile_m * tile_m + i) * head_dim_padded + e)
                        * mdQaccum.stride[0]
                      + h * mdQaccum.stride[1]
                    else
                      (i * head_dim_padded + e) * mdQaccum.stride[0] + h * mdQaccum.stride[1]
                      + b * mdQaccum.stride[2] },
        { tensor := seqlen_q[b]
          var    := (if mSeqUsedQ then
                       mSeqUsedQ[b]
                     else if mCuSeqlensQ then mCuSeqlensQ[(b : ℕ) + 1] - mCuSeqlensQ[b]
                     else mO.shape[0]) },
        { tensor := input.softmax_scale_log2
          var    := softmax_scale_log2 },
        { tensor := input.writeLseLog2
          var    := (if mLSElog2.stride[0] then 1 else 0) },
        { tensor := input.clearDqAccum
          var    := (if mdQaccum.stride[0] then 1 else 0) },
        { tensor := B
          var    := (if mCuSeqlensQ then mCuSeqlensQ.shape[0] - 1 else mO.shape[3]) },
        { tensor := H
          var    := mO.shape[2] },
        { tensor := Dv
          var    := mO.shape[1] },
        { tensor := D
          var    := head_dim_padded },
        { tensor := N
          var    := (if mRowMax then mRowMax.shape[1] else 0) },
        { grid := ((if mCuSeqlensQ then
                      (mO.shape[0] + B * (tile_m - 1)) / tile_m * mO.shape[2]
                    else (mO.shape[0] + tile_m - 1) / tile_m),
                   (if mCuSeqlensQ then 1 else mO.shape[2]),
                   (if mCuSeqlensQ then 1 else mO.shape[3])) },
        { holds := pack_gqa = 0 },
        -- the kernel compiled for `Dv` (the compile key, interface.py:2116), `head_dim_v_padded` it
        -- rounded up to `hdim_multiple_of`, its columns unchecked where the two are one
        -- (flash_bwd_preprocess.py:69-70)
        { holds := Dv ≤ head_dim_v_padded ∧ (check_hdim_v_oob ∨ Dv = head_dim_v_padded) },
        -- `mO`, `mdO` compiled 16-byte aligned, their strides but the unit one multiples of 8 elements
        -- (`make_fake_bwd_tensors`, interface.py:1971), as the call checks
        { holds := mO % 16 = 0 ∧ mdO % 16 = 0 ∧ mO.stride[0] % 8 = 0 ∧ mO.stride[2] % 8 = 0
                   ∧ mdO.stride[0] % 8 = 0 ∧ mdO.stride[2] % 8 = 0
                   ∧ (if mCuSeqlensQ then 0 = 0 else mO.stride[3] % 8 = 0 ∧ mdO.stride[3] % 8 = 0) },
        -- `mPdPsum`, `mLSElog2`, `mdQaccum` compiled 16-byte aligned, their strides but the unit one
        -- multiples of 4 elements (`make_fake_bwd_tensors`'s `divisibility=4`, interface.py:2002-2004),
        -- an optional one where given
        { holds := mPdPsum % 16 = 0 ∧ mPdPsum.stride[1] % 4 = 0
                   ∧ (if mCuSeqlensQ then 0 = 0 else mPdPsum.stride[2] % 4 = 0)
                   ∧ (if mLSElog2.stride[0] then
                        mLSElog2 % 16 = 0 ∧ mLSElog2.stride[1] % 4 = 0
                        ∧ (if mCuSeqlensQ then 0 = 0 else mLSElog2.stride[2] % 4 = 0)
                      else 0 = 0)
                   ∧ (if mdQaccum.stride[0] then
                        mdQaccum % 16 = 0 ∧ mdQaccum.stride[1] % 4 = 0
                        ∧ (if mCuSeqlensQ then 0 = 0 else mdQaccum.stride[2] % 4 = 0)
                      else 0 = 0) },
        -- the tensors' sizes the compile shares one (`make_fake_bwd_tensors`'s shared `sym_int`s,
        -- interface.py:1976-2007, the call's "Mismatched" check), in the kernel's order: `mdO` of `mO`'s,
        -- `mLSE` `mO`'s rows, heads and batch, `mPdPsum` and `mLSElog2` its heads and batch and their rows
        -- one; those rows as the host allocates them (`dpsum`, `lse_log2`, :2580, :2597), rounded up to
        -- `m_block_size` (`tile_m`); an optional tensor given where compiled in (its unit stride, `1`)
        { holds := mdO.shape[0] = mO.shape[0] ∧ mdO.shape[1] = mO.shape[1] ∧ mdO.shape[2] = mO.shape[2]
                   ∧ mPdPsum.shape[1] = mO.shape[2]
                   ∧ (if mLSE.stride[0] then mLSE.shape[0] = mO.shape[0] ∧ mLSE.shape[1] = mO.shape[2] else 0 = 0)
                   ∧ (if mLSElog2.stride[0] then mLSElog2.shape[0] = mPdPsum.shape[0] ∧ mLSElog2.shape[1] = mO.shape[2]
                      else 0 = 0)
                   ∧ (if mCuSeqlensQ then
                        mPdPsum.shape[0] = (mO.shape[0] + mCuSeqlensQ.shape[0] * tile_m - 1) / tile_m * tile_m
                      else
                        mdO.shape[3] = mO.shape[3] ∧ mPdPsum.shape[2] = mO.shape[3]
                        ∧ mPdPsum.shape[0] = (mO.shape[0] + tile_m - 1) / tile_m * tile_m
                        ∧ (if mLSE.stride[0] then mLSE.shape[2] = mO.shape[3] else 0 = 0)
                        ∧ (if mLSElog2.stride[0] then mLSElog2.shape[2] = mO.shape[3] else 0 = 0)) },
        -- `mdQaccum` as the host allocates it (`dq_accum`, interface.py:2569, :2590), the rows rounded up
        -- to `m_block_size` (`tile_m`, :2462, :2588, passed at :2680), each of `head_dim_padded` entries
        { holds := if mdQaccum.stride[0] then
                     (if mCuSeqlensQ then
                        mdQaccum.shape[0]
                          = (mO.shape[0] + mCuSeqlensQ.shape[0] * tile_m - 1) / tile_m * tile_m * head_dim_padded
                        ∧ mdQaccum.shape[1] = mO.shape[2]
                      else
                        mdQaccum.shape[0] = (mO.shape[0] + tile_m - 1) / tile_m * tile_m * head_dim_padded
                        ∧ mdQaccum.shape[1] = mO.shape[2] ∧ mdQaccum.shape[2] = mO.shape[3])
                   else 0 = 0 } ]

      outputs := [
        { tensor := output.mPdPsum[b, h, i]
          tolerance := .intermediate
          var    := mPdPsum
          layout := if mCuSeqlensQ then
                      ((if use_padded_offsets then
                          (mCuSeqlensQ[b] + b * tile_m) / tile_m * tile_m
                        else
                          mCuSeqlensQ[b])
                       + i) * mPdPsum.stride[0]
                      + h * mPdPsum.stride[1]
                    else
                      i * mPdPsum.stride[0] + h * mPdPsum.stride[1] + b * mPdPsum.stride[2] },
        { tensor := output.mLSElog2.entries[b, h, i]
          tolerance := .intermediate
          var    := mLSElog2
          layout := if mCuSeqlensQ then
                      ((if use_padded_offsets then
                          (mCuSeqlensQ[b] + b * tile_m) / tile_m * tile_m
                        else
                          mCuSeqlensQ[b])
                       + i) * mLSElog2.stride[0]
                      + h * mLSElog2.stride[1]
                    else
                      i * mLSElog2.stride[0] + h * mLSElog2.stride[1] + b * mLSElog2.stride[2] },
        { tensor := output.mScaleP.entries[b, i, n, h]
          tolerance := .intermediate
          var    := mScaleP
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mScaleP.stride[0] + n * mScaleP.stride[1]
                      + h * mScaleP.stride[2]
                    else
                      i * mScaleP.stride[0] + n * mScaleP.stride[1] + h * mScaleP.stride[2]
                      + b * mScaleP.stride[3] },
        { tensor := state[b, h, i, e]
          var    := mdQaccum
          layout := if mCuSeqlensQ then
                      (((mCuSeqlensQ[b] + b * tile_m) / tile_m * tile_m + i) * head_dim_padded + e)
                        * mdQaccum.stride[0]
                      + h * mdQaccum.stride[1]
                    else
                      (i * head_dim_padded + e) * mdQaccum.stride[0] + h * mdQaccum.stride[1]
                      + b * mdQaccum.stride[2] } ] }

end

end CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_preprocess
