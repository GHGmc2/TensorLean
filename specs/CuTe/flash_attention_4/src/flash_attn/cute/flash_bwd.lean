import CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd

/-!
# `flash_attention_4/src/flash_attn/cute/flash_bwd.py`

The backward of one attention problem (`flash_fwd.Attn`), in PyTorch terms:

```
P  = exp(S - lse[..., None]).masked_fill(~visible, 0)      # lse = mLSE * log(2)
dS = score_mod_bwd(P * (dO @ v.mT - dPsum[..., None]), qk, h, i, j)
mdQaccum += dS @ k                                          # dQ / softmax_scale
dK, dV = softmax_scale * dS.mT @ q, P.mT @ dO               # summed over the KV head's query heads
```

With grouped-query attention the kernels add `dK / softmax_scale` and `dV` to `dk_accum` and
`dv_accum` (`mdK`, `mdV`). The learnable sink enters only through `lse` and `dPsum`.
-/

noncomputable section

namespace CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd

open Spec flash_fwd Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-- The problem with the gradient of its output. -/
structure Grad (𝕜 : Type) (Hk G D Dv Lq Lk : ℕ) extends Attn 𝕜 Hk G D Dv Lq Lk where
  /-- `score_mod_bwd(grad, s, b, h, i, j)` as `score_mod_bwd h i j grad s`: the gradient of `s`
  given the gradient `grad` of `score_mod(s, b, h, i, j)` -/
  score_mod_bwd : Option (Fin (Hk * G) → Fin Lq → Fin Lk → 𝕜 → 𝕜 → 𝕜)
  mdO : Tensor 𝕜 [Hk * G, Lq, Dv]
  /-- `lse · log₂ e` -/
  mLSE : Tensor 𝕜 [Hk * G, Lq]
  mdPsum : Tensor 𝕜 [Hk * G, Lq]

variable {Hk G D Dv Lq Lk : ℕ}

/-- The inputs the kernels cover: `Attn.Valid`, `softmax_scale` given (the backward takes it), and
`score_mod_bwd` exactly with `score_mod`. -/
def Grad.Valid (args : Grad 𝕜 Hk G D Dv Lq Lk) : Prop :=
  Attn.Valid(args.toAttn) ∧ args.softmax_scale.isSome ∧
    (args.score_mod_bwd.isSome ↔ args.score_mod.isSome)

/-- The gradients, with `dq` and `dk` divided by `softmax_scale` as the kernels accumulate them. -/
structure Grads (𝕜 : Type) (Hk G D Dv Lq Lk : ℕ) where
  /-- `dS @ k`: `dQ / softmax_scale` -/
  dq : Tensor 𝕜 [Hk * G, Lq, D]
  /-- `dS.mT @ q`, summed over the query heads of each KV head: `dK / softmax_scale` -/
  dk : Tensor 𝕜 [Hk, Lk, D]
  /-- `P.mT @ dO`, summed over the query heads of each KV head -/
  dv : Tensor 𝕜 [Hk, Lk, Dv]

/-- The gradients, as above. -/
def grads (args : Grad 𝕜 Hk G D Dv Lq Lk) : Grads 𝕜 Hk G D Dv Lq Lk :=
  let { mQ, mK, mV, softmax_scale, score_mod_bwd, mdO, mLSE, mdPsum, .. } := args
  let attn := args.toAttn
  let k := Tensor.repeat_interleave(mK, G)
  let v := Tensor.repeat_interleave(mV, G)
  -- the probabilities, and the gradient of `qk`, the scores before `score_mod`
  let lse := mLSE * (log 2 : 𝕜)
  let P := Tensor.masked_fill(exp(scores(attn) - Tensor.bcast(lse)), ~visible(attn), 0)
  let dS := P * (mdO @ vᵀ - Tensor.bcast(mdPsum))
  let qk := softmax_scale.getD 0 * (mQ @ kᵀ)
  let dS : Tensor 𝕜 [Hk * G, Lq, Lk] :=
    if let some modBwd := score_mod_bwd then
      fun h i j => modBwd(h, i, j, dS[h, i, j], qk[h, i, j])
    else
      dS
  -- the gradients of each query head `g * G + r`
  let dk : Tensor 𝕜 [Hk, G, Lk, D] := Tensor.unflatten(dSᵀ @ mQ)
  let dv : Tensor 𝕜 [Hk, G, Lk, Dv] := Tensor.unflatten(Pᵀ @ mdO)
  { dq := dS @ k
    dk := fun g => ∑ r, dk[g, r]
    dv := fun g => ∑ r, dv[g, r] }

/-- The gradients' magnitudes (`lean/ErrorBound/Magnitude.design.md`): `grads` with each value
replaced by its magnitude and each difference by a sum (`P ≥ 0`), the scale a `scaled` tolerance
of the gradients reads: each rounding error is relative to it, which cancellation does not shrink. -/
def gradsScale (args : Grad 𝕜 Hk G D Dv Lq Lk) : Grads 𝕜 Hk G D Dv Lq Lk :=
  let { mQ, mK, mV, softmax_scale, score_mod_bwd, mdO, mLSE, mdPsum, .. } := args
  let attn := args.toAttn
  let k := Tensor.repeat_interleave(mK, G)
  let v := Tensor.repeat_interleave(mV, G)
  let lse := mLSE * (log 2 : 𝕜)
  let P := Tensor.masked_fill(exp(scores(attn) - Tensor.bcast(lse)), ~visible(attn), 0)
  let dS := P * (|mdO| @ |v|ᵀ + Tensor.bcast(|mdPsum|))
  let qk := softmax_scale.getD 0 * (mQ @ kᵀ)
  let dS : Tensor 𝕜 [Hk * G, Lq, Lk] :=
    if let some modBwd := score_mod_bwd then
      fun h i j => |modBwd(h, i, j, dS[h, i, j], qk[h, i, j])|
    else
      dS
  let dk : Tensor 𝕜 [Hk, G, Lk, D] := Tensor.unflatten(dSᵀ @ |mQ|)
  let dv : Tensor 𝕜 [Hk, G, Lk, Dv] := Tensor.unflatten(Pᵀ @ |mdO|)
  { dq := dS @ |k|
    dk := fun g => ∑ r, dk[g, r]
    dv := fun g => ∑ r, dv[g, r] }

/-- A batch of `B` problems with the gradients of their outputs, problem `b`'s rows (a row's heads
after it, as the kernels take them; the log-sum-exp and `dPsum` after the heads). -/
structure BatchGrad (𝕜 : Type) (B Hk G D Dv NQB NKB : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)
    extends BatchAttn 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k where
  /-- `score_mod_bwd(grad, s, b, h, i, j)` as `score_mod_bwd b h i j grad s` -/
  score_mod_bwd : Option (Fin B → Fin (Hk * G) → ℕ → ℕ → 𝕜 → 𝕜 → 𝕜)
  mdO : (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, Dv]
  /-- `lse · log₂ e` -/
  mLSE : (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b]
  mdPsum : (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b]

variable {B NQB NKB : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}

/-- Problem `b` with the gradient of its output. -/
def BatchGrad.problem (x : BatchGrad 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k) (b : Fin B) :
    Grad 𝕜 Hk G D Dv (seqlen_q b) (seqlen_k b) :=
  { x.toBatchAttn.problem b with
    score_mod_bwd := x.score_mod_bwd.map fun f h i j => f b h i j
    mdO := fun h i e => x.mdO[b, i, h, e]
    mLSE := x.mLSE b
    mdPsum := x.mdPsum b }

/-- The accumulators the kernels add to: `mdQaccum`, and `dk_accum`, `dv_accum` (`mdK`, `mdV`) with
grouped-query attention. -/
structure BwdState (𝕜 : Type) (B Hk G D Dv : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) where
  mdQaccum : (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b, D]
  mdK : Option ((b : Fin B) → Tensor 𝕜 [Hk, seqlen_k b, D])
  mdV : Option ((b : Fin B) → Tensor 𝕜 [Hk, seqlen_k b, Dv])

/-- `dK` and `dV` of each problem; `none` with grouped-query attention (added to `dk_accum`,
`dv_accum`). -/
structure BwdOut (𝕜 : Type) (B Hk D Dv : ℕ) (seqlen_k : Fin B → ℕ) where
  mdK : Option ((b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, D])
  mdV : Option ((b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, Dv])

/-- Each problem is `Grad.Valid`, and the accumulators are given exactly with grouped-query
attention. -/
def BwdState.Valid (acc : BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
    (args : BatchGrad 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k) : Prop :=
  (∀ b, Grad.Valid(args.problem b)) ∧ (acc.mdK.isSome ↔ 1 < G) ∧ (acc.mdV.isSome ↔ 1 < G)

/-- The magnitudes the backward's state after the launch is stored to (`Magnitude.design.md`): each
problem's gradients' (`gradsScale`), the accumulators' values at the launch's added. -/
def BwdState.scale (old : BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
    (input : BatchGrad 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k) :
    BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k :=
  let gs (b : Fin B) := gradsScale(input.problem b)
  { mdQaccum := fun b h i d => |old.mdQaccum[b, h, i, d]| + (gs b).dq[h, i, d]
    mdK := old.mdK.map fun acc b g j d => |acc[b, g, j, d]| + (gs b).dk[g, j, d]
    mdV := old.mdV.map fun acc b g j e => |acc[b, g, j, e]| + (gs b).dv[g, j, e] }

/-- The magnitudes the backward's outputs `mdK`, `mdV` are stored to (`Magnitude.design.md`). -/
def BwdOut.scale (input : BatchGrad 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k) :
    BwdOut 𝕜 B Hk D Dv seqlen_k :=
  let gs (b : Fin B) := gradsScale(input.problem b)
  if 1 < G then { mdK := none, mdV := none }
  else
    { mdK := some fun b j g d => |input.softmax_scale.getD 0| * (gs b).dk[g, j, d]
      mdV := some fun b j g e => (gs b).dv[g, j, e] }

section
variable (B Hk G D Dv NQB NKB : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)

local notation "In" => BatchGrad 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k
local notation "Out" => BwdOut 𝕜 B Hk D Dv seqlen_k
local notation "State" => BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k

/-- The backward of the kernels: `mdQaccum += dQ / softmax_scale`; `dK` and `dV`, or with
grouped-query attention `dK / softmax_scale` added to `dk_accum` and `dV` to `dv_accum`. -/
def backward : KernelSpec In Out State where
  -- mQ: `torch.randn`, times `softcap / 4` with softcapping (flash-attention
  -- tests/cute/test_flash_attn.py:411-416, :302); mK, mV: `torch.randn` (:419, :427); mdO:
  -- `torch.randn_like` (:593); softmax_scale_log2, softmax_scale as the forward's; mLSE: `log₂ e`
  -- (< 3/2) times the scores' logsumexp, the scores within `sqrt(D) · sigmaRange²` (D ≤ 256, :316)
  -- or the cap, plus `log(seqlen_k + 1) < 9` (seqlen_k ≤ 4096, :345); mdPsum: `Σ dO · O`
  -- (`FlashAttentionBackwardPreprocess`), within `Dv · sigmaRange²` (Dv ≤ 256)
  -- the accumulators: 0, `mdQaccum` cleared by `FlashAttentionBackwardPreprocess`, `dk_accum`,
  -- `dv_accum` allocated by `torch.zeros` (flash_attn/cute/interface.py:2165-2190)
  Pre (state : State) (input : In) : Prop :=
    BwdState.Valid state input ∧
    (∀ b i h d, |input.mQ b i h d| ≤ sigmaRange * 15 / 4) ∧
    (∀ b j h d, |input.mK b j h d| ≤ sigmaRange) ∧
    (∀ b j h e, |input.mV b j h e| ≤ sigmaRange) ∧
    (0 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 3 / 2) ∧
    (∀ c ∈ input.softmax_scale, 0 ≤ c ∧ c ≤ 1) ∧
    (∀ b i h e, |input.mdO b i h e| ≤ sigmaRange) ∧
    (∀ b h i, -(3 / 2 * (16 * sigmaRange * sigmaRange)) ≤ input.mLSE b h i ∧
      input.mLSE b h i ≤ 3 / 2 * (16 * sigmaRange * sigmaRange + 9)) ∧
    (∀ b h i, |input.mdPsum b h i| ≤ 256 * sigmaRange * sigmaRange) ∧
    (∀ b h i d, |state.mdQaccum b h i d| ≤ 0) ∧
    (∀ f ∈ state.mdK, ∀ b g j d, |f b g j d| ≤ 0) ∧
    ∀ f ∈ state.mdV, ∀ b g j e, |f b g j e| ≤ 0
  -- the state after the launch: the accumulators plus the gradients
  f_machine (state : State) (input : In) : State :=
    let gr (b : Fin B) := grads(input.problem b)
    { mdQaccum := fun b h i d => state.mdQaccum[b, h, i, d] + (gr b).dq[h, i, d]
      mdK := state.mdK.map fun acc b g j d => acc[b, g, j, d] + (gr b).dk[g, j, d]
      mdV := state.mdV.map fun acc b g j e => acc[b, g, j, e] + (gr b).dv[g, j, e] }
  -- the outputs: `dK` and `dV` without grouped-query attention
  f_math (_ : State) (input : In) : Out :=
    let gr (b : Fin B) := grads(input.problem b)
    if 1 < G then { mdK := none, mdV := none }
    else
      { mdK := some fun b j g d => input.softmax_scale.getD 0 * (gr b).dk[g, j, d]
        mdV := some fun b j g e => (gr b).dv[g, j, e] }

end

/-! ## `FlashAttentionBackwardSm80` (`:31`)

`backward` of each problem, without `mask_mod` or a block-sparse pattern (the kernel takes
neither). The kernel calls `score_mod` and `score_mod_bwd` at batch, head, query and key index `0`,
so they must not depend on the position (the interface allows only softcapping here). -/

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 1600000 in
@[kernel "FlashAttentionBackwardSm80"]
def FlashAttentionBackwardSm80_spec (B Hk G D Dv NQB NKB : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) :
    KernelSpec
      (State := BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
      (In := BatchGrad 𝕜 B Hk G D Dv NQB NKB seqlen_q seqlen_k)
      (Out := BwdOut 𝕜 B Hk D Dv seqlen_k) :=
  { backward B Hk G D Dv NQB NKB seqlen_q seqlen_k with
    -- mQ: `torch.randn`, times `softcap / 4` with softcapping (flash-attention
    -- tests/cute/test_flash_attn.py:411-416, :302); mK, mV: `torch.randn` (:419, :427); mdO:
    -- `torch.randn_like` (:593); softmax_scale_log2, softmax_scale as the forward's; mLSE: `log₂ e`
    -- (< 3/2) times the scores' logsumexp, the scores within `sqrt(D) · sigmaRange²` (D ≤ 256, :316)
    -- or the cap, plus `log(seqlen_k + 1) < 9` (seqlen_k ≤ 4096, :345); mdPsum: `Σ dO · O`
    -- (`FlashAttentionBackwardPreprocess`), within `Dv · sigmaRange²` (Dv ≤ 256)
    -- the accumulators: 0, `mdQaccum` cleared by `FlashAttentionBackwardPreprocess`, `dk_accum`,
    -- `dv_accum` allocated by `torch.zeros` (flash_attn/cute/interface.py:2165-2190)
    Pre := fun state input =>
      BwdState.Valid(state, input) ∧ input.mask_mod.isNone ∧ input.blocksparse_tensors.isNone ∧
      (∀ mod, input.score_mod = some mod → ∀ b b' h h' i i' j j', mod b h i j = mod b' h' i' j') ∧
      (∀ modBwd, input.score_mod_bwd = some modBwd →
        ∀ b b' h h' i i' j j', modBwd b h i j = modBwd b' h' i' j') ∧
      (∀ b i h d, |input.mQ b i h d| ≤ sigmaRange * 15 / 4) ∧
      (∀ b j h d, |input.mK b j h d| ≤ sigmaRange) ∧
      (∀ b j h e, |input.mV b j h e| ≤ sigmaRange) ∧
      (0 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 3 / 2) ∧
      (∀ c ∈ input.softmax_scale, 0 ≤ c ∧ c ≤ 1) ∧
      (∀ b i h e, |input.mdO b i h e| ≤ sigmaRange) ∧
      (∀ b h i, -(3 / 2 * (16 * sigmaRange * sigmaRange)) ≤ input.mLSE b h i ∧
        input.mLSE b h i ≤ 3 / 2 * (16 * sigmaRange * sigmaRange + 9)) ∧
      (∀ b h i, |input.mdPsum b h i| ≤ 256 * sigmaRange * sigmaRange) ∧
      (∀ b h i d, |state.mdQaccum b h i d| ≤ 0) ∧
      (∀ f ∈ state.mdK, ∀ b g j d, |f b g j d| ≤ 0) ∧
      ∀ f ∈ state.mdV, ∀ b g j e, |f b g j e| ≤ 0
    -- with `mCuSeqlensQ`, `mCuSeqlensK` given (varlen) the tensors are `(total, h, d)`, problem
    -- `b`'s rows after row `mCuSeqlens[b]`; the 1-D index tensors contiguous, the log-sum-exp and
    -- `mdPsum` at the offset padded to `m_block_size`; `mdQaccum`, and with grouped-query attention
    -- `mdK`, `mdV` as `dk_accum`, `dv_accum`, hold each head's rows in the kernel's tile order;
    -- `score_mod`, `score_mod_bwd` and `mask_mod` are compiled in, and a block-sparse pattern is
    -- count and index tensors: not in the layout
    Layout := with (mQ, mK, mV, mdO, mLSE, mdPsum, mdK, mdV, mCuSeqlensQ, mCuSeqlensK, mSeqUsedQ,
                    mSeqUsedK, softmax_scale_log2, softmax_scale, window_size_left,
                    window_size_right, m_block_size)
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
                       else if mCuSeqlensK then mCuSeqlensK[(b : ℕ) + 1] - mCuSeqlensK[b]
                       else mK.shape[1]) },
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
            layout := if mCuSeqlensQ then
                        (mCuSeqlensQ[b] + i) * mdO.stride[0] + h * mdO.stride[1]
                        + e * mdO.stride[2]
                      else
                        b * mdO.stride[0] + i * mdO.stride[1] + h * mdO.stride[2]
                        + e * mdO.stride[3] },
          { tensor := input.mLSE[b, h, i]
            var    := mLSE
            layout := if mCuSeqlensQ then
                        h * mLSE.stride[0]
                        + ((mCuSeqlensQ[b] + b * m_block_size) / m_block_size * m_block_size + i)
                          * mLSE.stride[1]
                      else
                        b * mLSE.stride[0] + h * mLSE.stride[1] + i * mLSE.stride[2] },
          { tensor := input.mdPsum[b, h, i]
            var    := mdPsum
            layout := if mCuSeqlensQ then
                        h * mdPsum.stride[0]
                        + ((mCuSeqlensQ[b] + b * m_block_size) / m_block_size * m_block_size + i)
                          * mdPsum.stride[1]
                      else
                        b * mdPsum.stride[0] + h * mdPsum.stride[1] + i * mdPsum.stride[2] } ]

        outputs := [
          { tensor := output.mdK.entries[b, j, g, d]
            var    := mdK
            layout := if mCuSeqlensK then
                        (mCuSeqlensK[b] + j) * mdK.stride[0] + g * mdK.stride[1]
                        + d * mdK.stride[2]
                      else
                        b * mdK.stride[0] + j * mdK.stride[1] + g * mdK.stride[2]
                        + d * mdK.stride[3] },
          { tensor := output.mdV.entries[b, j, g, e]
            var    := mdV
            layout := if mCuSeqlensK then
                        (mCuSeqlensK[b] + j) * mdV.stride[0] + g * mdV.stride[1]
                        + e * mdV.stride[2]
                      else
                        b * mdV.stride[0] + j * mdV.stride[1] + g * mdV.stride[2]
                        + e * mdV.stride[3] } ] } }

end CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd
