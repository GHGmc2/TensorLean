import Spec

/-!
# `flash_attention_4/src/flash_attn/cute/flash_fwd.py`

The attention problems of the FlashAttention-4 kernels (shapes `Hk = h_k`, `G = h / h_k`, `D = d`,
`Dv = dv`, `Lq = seqlen_q`, `Lk = seqlen_k`): a kernel solves a batch of `B` problems, each with its
own numbers of queries and keys. One, in PyTorch terms:

```
k, v = mK.repeat_interleave(G, 0), mV.repeat_interleave(G, 0)  # query head h reads KV head h // G
qk = mQ @ k.mT
S = log(2) * scale_log2 * qk                                     # without score_mod
S = log(2) * scale_log2 * score_mod(softmax_scale * qk, h, i, j) # softcapping is a score_mod
S = S.masked_fill(~visible, -inf)
S = torch.cat([S, learnable_sink[:, None, None]], -1)            # the sink column, of value 0
mO = softmax(S)[..., :Lk] @ v
mLSE = logsumexp(S)
```

Query `i` is aligned with key `a = i + Lk - Lq` and sees key `j` when `a - wl ≤ j ≤ a + wr`, a
missing bound being no bound (causal is `wr = 0`), and when `mask_mod(h, i, j)`; with a
block-sparse pattern (`blocksparse_tensors`), when the key block of `j` is a full block of the
query block of `i`, or a mask block and `mask_mod(h, i, j)`.

The kernels take the scale as the host makes it (`compute_softmax_scale_log2`): without
`score_mod`, `scale_log2 = softmax_scale · log₂ e` and no `softmax_scale` in the forward; with it,
`scale_log2 = log₂ e` and `softmax_scale`. The backward takes `softmax_scale` always.

fp8 inputs are their values: the stored values times the scales of their KV head
(`descale_tensors`), which are their storage format. The backward kernels and the sm80 and sm90
forward take no fp8 inputs.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-- `BlockSparseTensors` of the problem's batch, decoded: the key blocks (of `blockK` keys) each
query block (of `blockQ` rows) of a head visits, mask blocks through `mask_mod`, full blocks
whole. -/
structure BlockSparse (H Lq Lk : ℕ) where
  /-- `block_size` -/
  blockQ : ℕ
  blockK : ℕ
  /-- `maskBlock[h, qb, kb]`: key block `kb` is in `mask_block_idx` of query block `qb` -/
  maskBlock : Tensor Bool [H, Tensor.cdiv(Lq, blockQ), Tensor.cdiv(Lk, blockK)]
  /-- `fullBlock[h, qb, kb]`: key block `kb` is in `full_block_idx` of query block `qb` -/
  fullBlock : Tensor Bool [H, Tensor.cdiv(Lq, blockQ), Tensor.cdiv(Lk, blockK)]

structure Attn (𝕜 : Type) (Hk G D Dv Lq Lk : ℕ) where
  mQ : Tensor 𝕜 [Hk * G, Lq, D]
  mK : Tensor 𝕜 [Hk, Lk, D]
  mV : Tensor 𝕜 [Hk, Lk, Dv]
  /-- `softmax_scale · log₂ e`, or `log₂ e` with `score_mod` -/
  softmax_scale_log2 : 𝕜
  /-- the scale `score_mod` sees: given exactly where the kernel takes it -/
  softmax_scale : Option 𝕜
  /-- `none` is no bound -/
  window_size_left : Option ℕ
  /-- `none` is no bound -/
  window_size_right : Option ℕ
  /-- `score_mod(s, b, h, i, j)` as `score_mod h i j s` -/
  score_mod : Option (Fin (Hk * G) → Fin Lq → Fin Lk → 𝕜 → 𝕜)
  /-- `mask_mod(b, h, i, j)` as `mask_mod h i j` -/
  mask_mod : Option (Fin (Hk * G) → Fin Lq → Fin Lk → Bool)
  blocksparse_tensors : Option (BlockSparse (Hk * G) Lq Lk)

variable {Hk G D Dv Lq Lk : ℕ}

/-- The attention scores `S`, before masking. -/
def scores (args : Attn 𝕜 Hk G D Dv Lq Lk) : Tensor 𝕜 [Hk * G, Lq, Lk] :=
  let { mQ, mK, softmax_scale_log2, softmax_scale, score_mod, .. } := args
  let qk := mQ @ (Tensor.repeat_interleave(mK, G))ᵀ
  let modded : Tensor 𝕜 [Hk * G, Lq, Lk] :=
    if let (some mod, some scale) := (score_mod, softmax_scale) then
      fun h i j => mod(h, i, j, scale * qk[h, i, j])
    else
      qk
  (log 2 : 𝕜) * softmax_scale_log2 * modded

/-- `visible[h, i, j]`: query `i` sees key `j`. -/
def visible (args : Attn 𝕜 Hk G D Dv Lq Lk) : Tensor Bool [Hk * G, Lq, Lk] :=
  let { window_size_left, window_size_right, mask_mod, blocksparse_tensors, .. } := args
  let window : Tensor Bool [Hk * G, Lq, Lk] := fun _ i j =>
    let a : ℤ := i + Lk - Lq
    (∀ wl, window_size_left = some wl → a - wl ≤ j) ∧
      (∀ wr, window_size_right = some wr → j ≤ a + wr)
  let maskMod : Tensor Bool [Hk * G, Lq, Lk] := fun h i j =>
    if let some mask := mask_mod then mask(h, i, j) else true
  -- with a block-sparse pattern: `full | (mask & mask_mod)`, `false` past the tables
  let sparse : Tensor Bool [Hk * G, Lq, Lk] :=
    if let some b := blocksparse_tensors then
      let atKey
          (table : Tensor Bool [Hk * G, Tensor.cdiv(Lq, b.blockQ), Tensor.cdiv(Lk, b.blockK)]) :
          Tensor Bool [Hk * G, Lq, Lk] := fun h i j =>
        Tensor.getAtOr(table, [h, i / b.blockQ, j / b.blockK], false)
      atKey(b.fullBlock) ⊔ atKey(b.maskBlock) ⊓ maskMod
    else
      maskMod
  window ⊓ sparse

/-- The inputs the kernels cover: `softmax_scale` with `score_mod`, `mask_mod` without a window, a
block-sparse pattern without a window, positive block sizes, and no block both a mask block and a
full block. -/
def Attn.Valid (args : Attn 𝕜 Hk G D Dv Lq Lk) : Prop :=
  (args.score_mod.isSome → args.softmax_scale.isSome) ∧
  (args.mask_mod.isSome → args.window_size_left = none ∧ args.window_size_right = none) ∧
  ∀ b, args.blocksparse_tensors = some b →
    args.window_size_left = none ∧ args.window_size_right = none ∧ 0 < b.blockQ ∧
      0 < b.blockK ∧ ∀ h qb kb, ¬(b.maskBlock[h, qb, kb] ∧ b.fullBlock[h, qb, kb])

/-- The problem, its learnable sink and the split of each row's keys among `Nsplit` splits. -/
structure FwdIn (𝕜 : Type) (Hk G D Dv Lq Lk Nsplit : ℕ) extends Attn 𝕜 Hk G D Dv Lq Lk where
  learnable_sink : Option (Tensor 𝕜 [Hk * G])
  /-- the split of key `j` in row `i` of head `h` -/
  keySplit : Tensor (Fin Nsplit) [Hk * G, Lq, Lk]

structure FwdOut (𝕜 : Type) (Hk G Dv Lq Nsplit : ℕ) where
  /-- `mO` (one split) or `out_partial` -/
  mO : Tensor 𝕜 [Nsplit, Hk * G, Lq, Dv]
  /-- `mLSE` (one split) or `lse_partial` -/
  mLSE : Tensor (WithBot 𝕜) [Nsplit, Hk * G, Lq]

/-- The forward of the kernels: the output and log-sum-exp of each split over its keys, the first
split carrying the sink. A row without a key in its split has output `0` and log-sum-exp `-∞`. -/
def forward {Nsplit : ℕ} (args : FwdIn 𝕜 Hk G D Dv Lq Lk Nsplit) : FwdOut 𝕜 Hk G Dv Lq Nsplit :=
  let { mV, learnable_sink, keySplit, .. } := args
  let attn := args.toAttn
  let v := Tensor.repeat_interleave(mV, G)
  -- `S[s]`: the scores of split `s` with the sink column
  let inSplit : Tensor Bool [Nsplit, Hk * G, Lq, Lk] := fun s h i j => keySplit[h, i, j] = s
  let sink : Tensor (WithBot 𝕜) [Nsplit, Hk * G, 1] := fun s h _ =>
    if let some sink := learnable_sink then
      if (s : ℕ) = 0 then sink[h] else -∞
    else
      -∞
  let S : Tensor (WithBot 𝕜) [Nsplit, Hk * G, Lq, Lk + 1] := fun s h i =>
    let masked := Tensor.masked_fill(scores(attn), ~(visible(attn) ⊓ inSplit[s]), -∞)
    Tensor.cat(masked[h, i], sink[s, h])
  let P := Tensor.softmax(S)
  let lse := Tensor.logsumexp(S)
  -- the probabilities of the keys, without the sink column
  let Pk : Tensor 𝕜 [Nsplit, Hk * G, Lq, Lk] := fun s h i => (Tensor.split(P[s, h, i])).1
  { mO := fun s => Pk[s] @ v
    mLSE := lse }

/-- `forward`'s `mO` with each value by its magnitude (`Pk[s] @ |v|`), which cancellation does
not shrink: the scale `mO`'s `scaled` tolerance reads. -/
def forwardScale {Nsplit : ℕ} (args : FwdIn 𝕜 Hk G D Dv Lq Lk Nsplit) :
    Tensor 𝕜 [Nsplit, Hk * G, Lq, Dv] :=
  let { mV, learnable_sink, keySplit, .. } := args
  let attn := args.toAttn
  let v := Tensor.repeat_interleave(mV, G)
  let inSplit : Tensor Bool [Nsplit, Hk * G, Lq, Lk] := fun s h i j => keySplit[h, i, j] = s
  let sink : Tensor (WithBot 𝕜) [Nsplit, Hk * G, 1] := fun s h _ =>
    if let some sink := learnable_sink then
      if (s : ℕ) = 0 then sink[h] else -∞
    else
      -∞
  let S : Tensor (WithBot 𝕜) [Nsplit, Hk * G, Lq, Lk + 1] := fun s h i =>
    let masked := Tensor.masked_fill(scores(attn), ~(visible(attn) ⊓ inSplit[s]), -∞)
    Tensor.cat(masked[h, i], sink[s, h])
  let P := Tensor.softmax(S)
  let Pk : Tensor 𝕜 [Nsplit, Hk * G, Lq, Lk] := fun s h i => (Tensor.split(P[s, h, i])).1
  fun s => Pk[s] @ |v|

/-! ## Batches -/

/-- `BlockSparseTensors` of a batch, decoded per problem (`NQB`, `NKB` blocks at most). -/
structure BatchBlockSparse (B H NQB NKB : ℕ) where
  /-- `block_size` -/
  blockQ : ℕ
  blockK : ℕ
  maskBlock : Tensor Bool [B, H, NQB, NKB]
  fullBlock : Tensor Bool [B, H, NQB, NKB]

/-- A batch of `B` problems: problem `b` has `seqlen_q b` queries and `seqlen_k b` keys, its rows of
`mQ` and of `mK`, `mV` (a row's heads after it, as the kernels take them); `score_mod` and
`mask_mod` see the problem's index. -/
structure BatchAttn (𝕜 : Type) (B Hk G D Dv NQB NKB : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) where
  mQ : (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D]
  mK : (b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, D]
  mV : (b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, Dv]
  /-- `softmax_scale · log₂ e`, or `log₂ e` with `score_mod` -/
  softmax_scale_log2 : 𝕜
  /-- the scale `score_mod` sees: given exactly where the kernel takes it -/
  softmax_scale : Option 𝕜
  /-- `none` is no bound -/
  window_size_left : Option ℕ
  /-- `none` is no bound -/
  window_size_right : Option ℕ
  /-- `score_mod(s, b, h, i, j)` as `score_mod b h i j s` -/
  score_mod : Option (Fin B → Fin (Hk * G) → ℕ → ℕ → 𝕜 → 𝕜)
  /-- `mask_mod(b, h, i, j)` as `mask_mod b h i j` -/
  mask_mod : Option (Fin B → Fin (Hk * G) → ℕ → ℕ → Bool)
  blocksparse_tensors : Option (BatchBlockSparse B (Hk * G) NQB NKB)

variable {B NQB NKB : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}

/-- Problem `b` of the batch. -/
def BatchAttn.problem (x : BatchAttn 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k) (b : Fin B) :
    Attn 𝕜 Hk G D Dv (seqlen_q b) (seqlen_k b) :=
  { mQ := fun h i d => x.mQ[b, i, h, d]
    mK := fun g j d => x.mK[b, j, g, d]
    mV := fun g j e => x.mV[b, j, g, e]
    softmax_scale_log2 := x.softmax_scale_log2
    softmax_scale := x.softmax_scale
    window_size_left := x.window_size_left
    window_size_right := x.window_size_right
    score_mod := x.score_mod.map fun f h i j => f b h i j
    mask_mod := x.mask_mod.map fun f h i j => f b h i j
    blocksparse_tensors := x.blocksparse_tensors.map fun t =>
      { blockQ := t.blockQ
        blockK := t.blockK
        maskBlock := fun h qb kb => Tensor.getAtOr(t.maskBlock, [b, h, qb, kb], false)
        fullBlock := fun h qb kb => Tensor.getAtOr(t.fullBlock, [b, h, qb, kb], false) } }

/-- The batches the kernels cover: each problem is `Attn.Valid`. -/
def BatchAttn.Valid (x : BatchAttn 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k) : Prop :=
  ∀ b, Attn.Valid(x.problem b)

/-- The batch, its learnable sink, and the split of each row's keys among the `numSplits b` splits of
its problem (`num_splits_dynamic_ptr` when given). -/
structure BatchFwdIn (𝕜 : Type) (B Hk G D Dv NQB NKB : ℕ) (seqlen_q seqlen_k numSplits : Fin B → ℕ)
    extends BatchAttn 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k where
  learnable_sink : Option (Tensor 𝕜 [Hk * G])
  /-- the split of key `j` in row `i` of head `h` of problem `b` -/
  keySplit : (b : Fin B) → Tensor (Fin (numSplits b)) [Hk * G, seqlen_q b, seqlen_k b]

/-- The outputs of a batch, split `s` of problem `b` in `mO[b, s]` and `mLSE[b, s]`. -/
structure BatchFwdOut (𝕜 : Type) (B Hk G Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) where
  mO : (b : Fin B) → Fin (numSplits b) → Tensor 𝕜 [seqlen_q b, Hk * G, Dv]
  mLSE : (b : Fin B) → Fin (numSplits b) → Tensor (WithBot 𝕜) [Hk * G, seqlen_q b]

variable {numSplits : Fin B → ℕ}

/-- The forward of a batch: each problem's `forward`. -/
def batchForward (x : BatchFwdIn 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k numSplits) :
    BatchFwdOut 𝕜 B Hk G Dv seqlen_q numSplits :=
  let out (b : Fin B) :=
    forward ({ x.toBatchAttn.problem b with
                 learnable_sink := x.learnable_sink, keySplit := x.keySplit b } :
               FwdIn 𝕜 Hk G D Dv (seqlen_q b) (seqlen_k b) (numSplits b))
  { mO := fun b s i h e => (out b).mO[s, h, i, e]
    mLSE := fun b s => (out b).mLSE[s] }

/-- Each problem's `mO` by its magnitudes (`forwardScale`), indexed as `BatchFwdOut.mO`:
`mO`'s `scaled` tolerance's scale. -/
def BatchFwdIn.scale (x : BatchFwdIn 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k numSplits) :
    (b : Fin B) → Fin (numSplits b) → Tensor 𝕜 [seqlen_q b, Hk * G, Dv] :=
  fun b s i h e =>
    (forwardScale ({ x.toBatchAttn.problem b with
                       learnable_sink := x.learnable_sink, keySplit := x.keySplit b } :
                     FwdIn 𝕜 Hk G D Dv (seqlen_q b) (seqlen_k b) (numSplits b)))[s, h, i, e]

/-! ## `FlashAttentionForwardSm80` (`:579`)

`forward` of each problem, with one split, no learnable sink or block-sparse pattern. -/

section
variable (B Hk G D Dv NQB NKB : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)

local notation "In" => BatchFwdIn 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k (fun _ => 1)
local notation "Out" => BatchFwdOut 𝕜 B Hk G Dv seqlen_q (fun _ => 1)

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 1600000 in
@[kernel "FlashAttentionForwardSm80"]
def FlashAttentionForwardSm80_spec : KernelSpec In Out where
  -- mQ: `torch.randn`, times `softcap / 4` with softcapping (flash-attention
  -- tests/cute/test_flash_attn.py:411-416), softcap at most 15 (:302); mK, mV, learnable_sink:
  -- `torch.randn` (:419, :427, :456); softmax_scale_log2: `scale · log₂ e`, or `log₂ e` with
  -- `score_mod`, below 3/2; softmax_scale: at most 1
  Pre _ (input : In) : Prop := input.Valid ∧ input.learnable_sink.isNone ∧
    input.blocksparse_tensors.isNone ∧
    (∀ b i h d, |input.mQ b i h d| ≤ sigmaRange * 15 / 4) ∧
    (∀ b j h d, |input.mK b j h d| ≤ sigmaRange) ∧
    (∀ b j h e, |input.mV b j h e| ≤ sigmaRange) ∧
    (0 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 3 / 2) ∧
    (∀ c ∈ input.softmax_scale, 0 ≤ c ∧ c ≤ 1)
  f_math _ (input : In) : Out := batchForward input
  -- with `mCuSeqlensQ`, `mCuSeqlensK` given (varlen) the tensors are `(total, h, d)`, problem `b`'s
  -- rows after row `mCuSeqlens[b]`; the kernel takes no page table and no learnable sink; the 1-D
  -- index tensors contiguous; `score_mod` and `mask_mod` are compiled in, a block-sparse pattern is
  -- count and index tensors (`blocksparse_tensors`), and the splits `keySplit` are the kernel's: not
  -- in the layout
  Layout := with (mQ, mK, mV, mO, mLSE, mCuSeqlensQ, mCuSeqlensK, mSeqUsedQ, mSeqUsedK,
                  softmax_scale_log2, softmax_scale, window_size_left, window_size_right)
    { inputs := [
        { tensor := input.mQ[b, i, h, d]
          var    := mQ
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mQ.stride[0] + h * mQ.stride[1] + d * mQ.stride[2]
                    else
                      b * mQ.stride[0] + i * mQ.stride[1] + h * mQ.stride[2] + d * mQ.stride[3] },
        { tensor := input.mK[b, j, g, d]
          var    := mK
          layout := if mCuSeqlensK then
                      (mCuSeqlensK[b] + j) * mK.stride[0] + g * mK.stride[1] + d * mK.stride[2]
                    else
                      b * mK.stride[0] + j * mK.stride[1] + g * mK.stride[2] + d * mK.stride[3] },
        { tensor := input.mV[b, j, g, e]
          var    := mV
          layout := if mCuSeqlensK then
                      (mCuSeqlensK[b] + j) * mV.stride[0] + g * mV.stride[1] + e * mV.stride[2]
                    else
                      b * mV.stride[0] + j * mV.stride[1] + g * mV.stride[2] + e * mV.stride[3] },
        { tensor := seqlen_q[b]
          var    := (if mSeqUsedQ then
                       mSeqUsedQ[b]
                     else if mCuSeqlensQ then mCuSeqlensQ[(b : ℕ) + 1] - mCuSeqlensQ[b]
                     else mQ.shape[1]) },
        { tensor := seqlen_k[b]
          var    := (if mSeqUsedK then
                       mSeqUsedK[b]
                     else if mCuSeqlensK then
                       mCuSeqlensK[(b : ℕ) + 1] - mCuSeqlensK[b]
                     else
                       mK.shape[1]) },
        { tensor := input.softmax_scale_log2
          var    := softmax_scale_log2 },
        { tensor := input.softmax_scale
          var    := softmax_scale },
        { tensor := input.window_size_left
          var    := window_size_left },
        { tensor := input.window_size_right
          var    := window_size_right } ]

      outputs := [
        { tensor := output.mO[b, _, i, h, e]
          var    := mO
          layout := if mCuSeqlensQ then
                      (mCuSeqlensQ[b] + i) * mO.stride[0] + h * mO.stride[1] + e * mO.stride[2]
                    else
                      b * mO.stride[0] + i * mO.stride[1] + h * mO.stride[2] + e * mO.stride[3] },
        { tensor := output.mLSE[b, _, h, i]
          var    := mLSE
          layout := if mCuSeqlensQ then h * mLSE.stride[0] + (mCuSeqlensQ[b] + i) * mLSE.stride[1]
                    else b * mLSE.stride[0] + h * mLSE.stride[1] + i * mLSE.stride[2] } ] }

end

end CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd
