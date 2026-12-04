import Spec

/-!
# `flash_attention_3/src/hopper/flash.h`

The attention problems of the FlashAttention-3 kernels (`Flash_fwd_params params`; shapes
`Hk = h_k`, `G = h / h_k`, `D = d`, `Dv = dv`, `Lq = seqlen_q`, `Lk = seqlen_k`): a kernel solves a
batch of `B = b` problems, each with its own numbers of queries and keys. One, in PyTorch terms:

```
k, v = k.repeat_interleave(G, 0), v.repeat_interleave(G, 0)    # query head h reads KV head h // G
qk = q @ k.mT + qv @ v.mT
S = log(2) * scale_log2 * qk      # softcapped: log(2) * scale_log2 * tanh(softcap_val * qk)
S = S.masked_fill(~visible, -inf)
o = softmax(S) @ v
```

Query `i` is aligned with key `a = i + Lk - Lq` and sees key `j` when `a - wl ≤ j ≤ a + wr`, a
negative bound being no bound (causal is `wr = 0`), and, with chunks of `C > 0` keys
(`attention_chunk`), when `j` is in the chunk of `a`: `a // C * C ≤ j < a // C * C + C`.

The kernels take the scale as the host makes it: `scale_log2 = scale * log2(e)` and
`softcap_val = 0`, or with a cap `scale_log2 = cap * log2(e)` and `softcap_val = scale / cap`, so
that `S = cap * tanh(scale * qk / cap)` (`softmax_scale_log2`, `softcap_val` of their Params); the
backward takes `scale` itself too.

fp8 inputs (`is_e4m3`) are their values: the stored values times the scales of their KV head,
`q_descale`, `k_descale` and `v_descale`, which are their storage format. The kernels take no fp8
inputs with `q_v`, in the backward, or on sm80.
-/

noncomputable section

namespace CUDA.flash_attention_3.src.hopper.flash

open Spec

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

structure Attn (𝕜 : Type) (Hk G D Dv Lq Lk : ℕ) where
  q : Tensor 𝕜 [Hk * G, Lq, D]
  k : Tensor 𝕜 [Hk, Lk, D]
  v : Tensor 𝕜 [Hk, Lk, Dv]
  qv : Option (Tensor 𝕜 [Hk * G, Lq, Dv])
  /-- `scale · log₂ e`, or `cap · log₂ e` with softcapping -/
  softmax_scale_log2 : 𝕜
  /-- `scale / cap`, `0` for no softcapping -/
  softcap_val : 𝕜
  /-- negative (`-1`) for no bound -/
  window_size_left : ℤ
  /-- negative (`-1`) for no bound -/
  window_size_right : ℤ
  /-- `0` for no chunks -/
  attention_chunk : ℕ

variable {Hk G D Dv Lq Lk : ℕ}

/-- The attention scores `S`, before masking. -/
def scores (params : Attn 𝕜 Hk G D Dv Lq Lk) : Tensor 𝕜 [Hk * G, Lq, Lk] :=
  let { q, k, v, qv, softmax_scale_log2, softcap_val, .. } := params
  let k := Tensor.repeat_interleave(k, G)
  let v := Tensor.repeat_interleave(v, G)
  let qk : Tensor 𝕜 [Hk * G, Lq, Lk] := if let some qv := qv then q @ kᵀ + qv @ vᵀ else q @ kᵀ
  if softcap_val = 0 then (log 2 : 𝕜) * softmax_scale_log2 * qk
  else (log 2 : 𝕜) * softmax_scale_log2 * tanh(softcap_val * qk)

/-- The derivative of the scores in `q @ k.mT`, without `q_v`, with the scale `softmax_scale`:
`softmax_scale * (1 - tanh(softcap_val * q @ k.mT)²)` under softcapping, `softmax_scale`
without. -/
def dscores (params : Attn 𝕜 Hk G D Dv Lq Lk) (softmax_scale : 𝕜) : Tensor 𝕜 [Hk * G, Lq, Lk] :=
  let { q, k, softcap_val, .. } := params
  let k := Tensor.repeat_interleave(k, G)
  if softcap_val = 0 then
    fun _ _ _ => softmax_scale
  else
    softmax_scale * (1 - tanh(softcap_val * (q @ kᵀ)) ^ 2)

/-- `visible[h, i, j]`: query `i` sees key `j`; the same in every head. -/
def visible (params : Attn 𝕜 Hk G D Dv Lq Lk) : Tensor Bool [Hk * G, Lq, Lk] := fun _ i j =>
  let { window_size_left := wl, window_size_right := wr, attention_chunk, .. } := params
  let C : ℤ := attention_chunk
  let a : ℤ := i + Lk - Lq
  (wl < 0 ∨ a - wl ≤ j) ∧ (wr < 0 ∨ j ≤ a + wr) ∧ (C = 0 ∨ (a / C * C ≤ j ∧ j < a / C * C + C))

/-! ## The forward kernels

Append `knew`, `vnew` to the cache, the appended keys rotated by `rotary`, then compute `o` and
`softmax_lse` over the keys of each split. Appended key `r` is rotated at position `pos + r`, and
query `i` at `pos + i` with a window or chunks, at `pos` without. -/

/-- The rotary table and the position of the first appended key. -/
structure Rotary (𝕜 : Type) (Ro R2 : ℕ) extends Tensor.RotaryTable 𝕜 Ro R2 where
  /-- `seqlens_rotary`, else the cache length plus `leftpad_k` -/
  pos : ℕ

/-- The cache (`k`, `v`, `Lc` keys), the keys to append (`Ln = seqlen_knew`), and the split of each
row's keys among `Nsplit` splits (`num_splits`). -/
structure FwdIn (𝕜 : Type) (Hk G D Dv Lq Lc Ln Ro R2 Nsplit : ℕ)
    extends Attn 𝕜 Hk G D Dv Lq Lc where
  knew : Tensor 𝕜 [Hk, Ln, D]
  vnew : Tensor 𝕜 [Hk, Ln, Dv]
  rotary : Option (Rotary 𝕜 Ro R2)
  /-- the split of key `j` in row `i` of head `h`; a key of none at `Nsplit` or past it -/
  keySplit : Tensor ℕ [Hk * G, Lq, Lc + Ln]

structure FwdOut (𝕜 : Type) (Hk G D Dv Lq Lk Nsplit : ℕ) where
  /-- `o` with one split -/
  oaccum : Tensor 𝕜 [Nsplit, Hk * G, Lq, Dv]
  /-- the rows of `oaccum` the kernel writes: with more than one split, those that see a key of
  the split -/
  written : Tensor Bool [Nsplit, Hk * G, Lq]
  /-- `softmax_lse` with one split -/
  softmax_lseaccum : Tensor (WithBot 𝕜) [Nsplit, Hk * G, Lq]
  /-- the cache after appending -/
  k : Tensor 𝕜 [Hk, Lk, D]
  v : Tensor 𝕜 [Hk, Lk, Dv]

variable {Lc Ln Ro R2 Nsplit : ℕ}

/-- The inputs the forward kernels cover: a rotary table that holds the rotated positions and
dimensions. -/
def FwdIn.Valid (params : FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit) : Prop :=
  ∀ r, params.rotary = some r → 0 < Ln ∧ 2 * R2 ≤ D ∧ r.pos + max Ln Lq ≤ Ro

/-- The forward of the sm90 and sm80 kernels: the output and log-sum-exp of each split over its
keys, and the cache after appending. -/
def forward (params : FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    FwdOut 𝕜 Hk G D Dv Lq (Lc + Ln) Nsplit :=
  let { q, knew, vnew, rotary, window_size_left, window_size_right, attention_chunk, keySplit,
        .. } := params
  -- the cache after appending `knew` (rotated) and `vnew`, and the rotated queries
  let rot (p : ℕ) (x : Tensor 𝕜 [D]) : Tensor 𝕜 [D] :=
    if let some r := rotary then r.rotate(p, x) else x
  let start := if let some r := rotary then r.pos else 0
  let k : Tensor 𝕜 [Hk, Lc + Ln, D] := fun g =>
    Tensor.cat(params.k[g], fun r => rot(start + r, knew[g, r]))
  let v : Tensor 𝕜 [Hk, Lc + Ln, Dv] := fun g => Tensor.cat(params.v[g], vnew[g])
  let moving := decide (0 ≤ window_size_left ∨ 0 ≤ window_size_right ∨ 0 < attention_chunk)
  let q : Tensor 𝕜 [Hk * G, Lq, D] := fun h i =>
    if moving then rot(start + i, q[h, i]) else rot(start, q[h, i])
  let attn : Attn 𝕜 Hk G D Dv Lq (Lc + Ln) := { params.toAttn with q := q, k := k, v := v }
  -- split `s`: its scores, its output, and its rows without a key, which the kernel does not write
  let inSplit (s : Fin Nsplit) : Tensor Bool [Hk * G, Lq, Lc + Ln] := fun h i j =>
    keySplit[h, i, j] = (s : ℕ)
  let S (s : Fin Nsplit) : Tensor (WithBot 𝕜) [Hk * G, Lq, Lc + Ln] :=
    Tensor.masked_fill(scores(attn), ~(visible(attn) ⊓ inSplit(s)), -∞)
  let o (s : Fin Nsplit) : Tensor 𝕜 [Hk * G, Lq, Dv] :=
    Tensor.softmax(S(s)) @ Tensor.repeat_interleave(v, G)
  { oaccum := o
    written := fun s h i => Nsplit ≤ 1 ∨ ∃ j, S(s)[h, i, j] ≠ -∞
    softmax_lseaccum := fun s => Tensor.logsumexp(S(s))
    k := k
    v := v }

/-- `forward`'s `oaccum` with each value by its magnitude (`lean/ErrorBound/Magnitude.design.md`):
`softmax(S(s)) @ |v|` (`P ≥ 0`), which cancellation does not shrink; the scale `oaccum`'s `scaled`
tolerance reads. -/
def forwardScale (params : FwdIn 𝕜 Hk G D Dv Lq Lc Ln Ro R2 Nsplit) :
    Tensor 𝕜 [Nsplit, Hk * G, Lq, Dv] :=
  let { q, knew, vnew, rotary, window_size_left, window_size_right, attention_chunk, keySplit,
        .. } := params
  let rot (p : ℕ) (x : Tensor 𝕜 [D]) : Tensor 𝕜 [D] :=
    if let some r := rotary then r.rotate(p, x) else x
  let start := if let some r := rotary then r.pos else 0
  let k : Tensor 𝕜 [Hk, Lc + Ln, D] := fun g =>
    Tensor.cat(params.k[g], fun r => rot(start + r, knew[g, r]))
  let v : Tensor 𝕜 [Hk, Lc + Ln, Dv] := fun g => Tensor.cat(params.v[g], vnew[g])
  let moving := decide (0 ≤ window_size_left ∨ 0 ≤ window_size_right ∨ 0 < attention_chunk)
  let q : Tensor 𝕜 [Hk * G, Lq, D] := fun h i =>
    if moving then rot(start + i, q[h, i]) else rot(start, q[h, i])
  let attn : Attn 𝕜 Hk G D Dv Lq (Lc + Ln) := { params.toAttn with q := q, k := k, v := v }
  let inSplit (s : Fin Nsplit) : Tensor Bool [Hk * G, Lq, Lc + Ln] := fun h i j =>
    keySplit[h, i, j] = (s : ℕ)
  let S (s : Fin Nsplit) : Tensor (WithBot 𝕜) [Hk * G, Lq, Lc + Ln] :=
    Tensor.masked_fill(scores(attn), ~(visible(attn) ⊓ inSplit(s)), -∞)
  fun s => Tensor.softmax(S(s)) @ |Tensor.repeat_interleave(v, G)|

/-- The rotary table and, per problem, the position of its first appended key. -/
structure BatchRotary (𝕜 : Type) (B Ro R2 : ℕ) extends Tensor.RotaryTable 𝕜 Ro R2 where
  /-- `seqlens_rotary`, else the cache length plus `leftpad_k` -/
  pos : Tensor ℕ [B]

/-- A batch of `B` forward problems: problem `b` has `seqlen_q b` queries, its rows of `q` (a row's
heads after it, as the kernels store them), appends its `seqlen_knew b` keys `knew`, `vnew` after the
`seqlen_k b` keys of its cache, and runs `numSplits b` splits. -/
structure BatchFwdIn (𝕜 : Type) (B Hk G D Dv Ro R2 : ℕ)
    (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ) where
  q : (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D]
  qv : Option ((b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, Dv])
  /-- `scale · log₂ e`, or `cap · log₂ e` with softcapping -/
  softmax_scale_log2 : 𝕜
  /-- `scale / cap`, `0` for no softcapping -/
  softcap_val : 𝕜
  /-- negative (`-1`) for no bound -/
  window_size_left : ℤ
  /-- negative (`-1`) for no bound -/
  window_size_right : ℤ
  /-- `0` for no chunks -/
  attention_chunk : ℕ
  knew : (b : Fin B) → Tensor 𝕜 [seqlen_knew b, Hk, D]
  vnew : (b : Fin B) → Tensor 𝕜 [seqlen_knew b, Hk, Dv]
  rotary : Option (BatchRotary 𝕜 B Ro R2)
  /-- the split of key `j` in row `i` of head `h` of problem `b`; a key of none at `numSplits b` or
  past it -/
  keySplit : (b : Fin B) → Tensor ℕ [Hk * G, seqlen_q b, seqlen_k b + seqlen_knew b]

/-- The state of the forward kernels: each problem's cache after its first `seqlen_k b` keys the
`seqlen_knew b` it appends, and the output and log-sum-exp of each split (`o` and `softmax_lse` with
one split). -/
structure FwdState (𝕜 : Type) (B Hk G D Dv : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ)
    where
  k : (b : Fin B) → Tensor 𝕜 [seqlen_k b + seqlen_knew b, Hk, D]
  v : (b : Fin B) → Tensor 𝕜 [seqlen_k b + seqlen_knew b, Hk, Dv]
  oaccum : (b : Fin B) → Fin (numSplits b) → Tensor 𝕜 [Hk * G, seqlen_q b, Dv]
  softmax_lseaccum : (b : Fin B) → Fin (numSplits b) → Tensor (WithBot 𝕜) [Hk * G, seqlen_q b]

variable {B : ℕ} {seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ}

/-- Problem `b`, its keys the first `seqlen_k b` of its cache in `st`. -/
def BatchFwdIn.problem (x : BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits)
    (st : FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits) (b : Fin B) :
    FwdIn 𝕜 Hk G D Dv (seqlen_q b) (seqlen_k b) (seqlen_knew b) Ro R2 (numSplits b) :=
  { q := fun h i d => x.q[b, i, h, d]
    k := fun g j d => (st.k b)[Fin.castAdd (seqlen_knew b) j, g, d]
    v := fun g j e => (st.v b)[Fin.castAdd (seqlen_knew b) j, g, e]
    qv := x.qv.map fun qv h i e => qv[b, i, h, e]
    softmax_scale_log2 := x.softmax_scale_log2
    softcap_val := x.softcap_val
    window_size_left := x.window_size_left
    window_size_right := x.window_size_right
    attention_chunk := x.attention_chunk
    knew := fun g r d => x.knew[b, r, g, d]
    vnew := fun g r e => x.vnew[b, r, g, e]
    rotary := x.rotary.map fun r => { r.toRotaryTable with pos := r.pos[b] }
    keySplit := x.keySplit b }

section
variable (x : BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits)

/-- The rotary table's pieces, `none` without rotary. -/
def BatchFwdIn.rotary_cos : Option (Tensor 𝕜 [Ro, R2]) := x.rotary.map fun r => r.cos

def BatchFwdIn.rotary_sin : Option (Tensor 𝕜 [Ro, R2]) := x.rotary.map fun r => r.sin

def BatchFwdIn.rotary_interleaved : Option Bool := x.rotary.map fun r => r.interleaved

def BatchFwdIn.rotary_pos : Option (Tensor ℕ [B]) := x.rotary.map fun r => r.pos

end

/-- The forward of a batch: each problem's `forward`, its cache after appending, and its splits'
outputs; the rows of a split that `forward` does not write keep their values. -/
def batchForward (x : BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits)
    (st : FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits) :
    FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits :=
  let out (b : Fin B) := forward (x.problem st b)
  { k := fun b j g d => (out b).k[g, j, d]
    v := fun b j g e => (out b).v[g, j, e]
    oaccum := fun b s h i e =>
      if (out b).written[s, h, i] then (out b).oaccum[s, h, i, e] else st.oaccum[b, s, h, i, e]
    softmax_lseaccum := fun b s => (out b).softmax_lseaccum[s] }

/-- Each problem's `oaccum` by its values' magnitudes (`forwardScale`), for `oaccum`'s `scaled`
tolerance. -/
def FwdState.scale (old : FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits)
    (input : BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits) :
    FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits :=
  { old with
    oaccum := fun b s h i e => (forwardScale (input.problem old b))[s, h, i, e] }

/-! ## The backward kernels

```
P  = exp(S - lse[..., None]).masked_fill(~visible, 0)     # lse = softmax_lse_log2 * log(2)
dS = P * (dO @ v.mT - dsoftmax_sum[..., None]) * dscores
dq_accum += dS @ k / scale
dk, dv = dS.mT @ q, P.mT @ dO     # summed over the query heads of each KV head
```
-/

structure BwdIn (𝕜 : Type) (Hk G D Dv Lq Lk : ℕ) extends Attn 𝕜 Hk G D Dv Lq Lk where
  /-- the scale itself, of `dk` and of `dq_accum` -/
  softmax_scale : 𝕜
  /-- `do` -/
  dout : Tensor 𝕜 [Hk * G, Lq, Dv]
  /-- `softmax_lse · log₂ e` -/
  softmax_lse_log2 : Tensor 𝕜 [Hk * G, Lq]
  dsoftmax_sum : Tensor 𝕜 [Hk * G, Lq]

/-- The gradients, with `dk`, `dv` summed over the query heads of each KV head. -/
structure Grads (𝕜 : Type) (Hk G D Dv Lq Lk : ℕ) where
  /-- `dS @ k / scale`, as the kernels accumulate it -/
  dq : Tensor 𝕜 [Hk * G, Lq, D]
  /-- `dS.mT @ q` -/
  dk : Tensor 𝕜 [Hk, Lk, D]
  /-- `P.mT @ dO` -/
  dv : Tensor 𝕜 [Hk, Lk, Dv]

/-- The gradients, as above. -/
def grads (params : BwdIn 𝕜 Hk G D Dv Lq Lk) : Grads 𝕜 Hk G D Dv Lq Lk :=
  let { q, softmax_scale, dout, softmax_lse_log2, dsoftmax_sum, .. } := params
  let attn := params.toAttn
  let k := Tensor.repeat_interleave(params.k, G)
  let v := Tensor.repeat_interleave(params.v, G)
  -- the probabilities and the gradient of the scores
  let lse := softmax_lse_log2 * (log 2 : 𝕜)
  let P := Tensor.masked_fill(exp(scores(attn) - Tensor.bcast(lse)), ~visible(attn), 0)
  let dS := P * (dout @ vᵀ - Tensor.bcast(dsoftmax_sum)) * dscores(attn, softmax_scale)
  -- the gradients of each query head `g * G + r`
  let dk : Tensor 𝕜 [Hk, G, Lk, D] := Tensor.unflatten(dSᵀ @ q)
  let dv : Tensor 𝕜 [Hk, G, Lk, Dv] := Tensor.unflatten(Pᵀ @ dout)
  { dq := (dS @ k) / softmax_scale
    dk := fun g => ∑ r, dk[g, r]
    dv := fun g => ∑ r, dv[g, r] }

/-- The gradients' magnitudes (`lean/ErrorBound/Magnitude.design.md`): `grads` with each value replaced by its magnitude
and each difference by a sum (`P ≥ 0`), the scale a `scaled` tolerance of the gradients reads: each rounding error is
relative to it, which cancellation does not shrink. -/
def gradsScale (params : BwdIn 𝕜 Hk G D Dv Lq Lk) : Grads 𝕜 Hk G D Dv Lq Lk :=
  let { q, softmax_scale, dout, softmax_lse_log2, dsoftmax_sum, .. } := params
  let attn := params.toAttn
  let k := Tensor.repeat_interleave(params.k, G)
  let v := Tensor.repeat_interleave(params.v, G)
  let lse := softmax_lse_log2 * (log 2 : 𝕜)
  let P := Tensor.masked_fill(exp(scores(attn) - Tensor.bcast(lse)), ~visible(attn), 0)
  let dS := P * (|dout| @ |v|ᵀ + Tensor.bcast(|dsoftmax_sum|)) * |dscores(attn, softmax_scale)|
  let dk : Tensor 𝕜 [Hk, G, Lk, D] := Tensor.unflatten(dSᵀ @ |q|)
  let dv : Tensor 𝕜 [Hk, G, Lk, Dv] := Tensor.unflatten(Pᵀ @ |dout|)
  { dq := (dS @ |k|) / |softmax_scale|
    dk := fun g => ∑ r, dk[g, r]
    dv := fun g => ∑ r, dv[g, r] }

/-- A batch of `B` backward problems: problem `b` has `seqlen_q b` queries and `seqlen_k b` keys, its
rows of `q`, `dout` and of `k`, `v`. -/
structure BatchBwdIn (𝕜 : Type) (B Hk G D Dv : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) where
  q : (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D]
  k : (b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, D]
  v : (b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, Dv]
  softmax_scale : 𝕜
  /-- `softmax_scale · log₂ e`, or `cap · log₂ e` with softcapping -/
  softmax_scale_log2 : 𝕜
  /-- `softmax_scale / cap`, `0` for no softcapping -/
  softcap_val : 𝕜
  /-- negative (`-1`) for no bound -/
  window_size_left : ℤ
  /-- negative (`-1`) for no bound -/
  window_size_right : ℤ
  /-- `do` -/
  dout : (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, Dv]
  /-- `softmax_lse · log₂ e` -/
  softmax_lse_log2 : (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b]
  dsoftmax_sum : (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b]

variable {seqlen_q seqlen_k : Fin B → ℕ}

/-- Problem `b` of the batch. -/
def BatchBwdIn.problem (x : BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k) (b : Fin B) :
    BwdIn 𝕜 Hk G D Dv (seqlen_q b) (seqlen_k b) :=
  { q := fun h i d => x.q[b, i, h, d]
    k := fun g j d => x.k[b, j, g, d]
    v := fun g j e => x.v[b, j, g, e]
    qv := none
    softmax_scale := x.softmax_scale
    softmax_scale_log2 := x.softmax_scale_log2
    softcap_val := x.softcap_val
    window_size_left := x.window_size_left
    window_size_right := x.window_size_right
    attention_chunk := 0
    dout := fun h i e => x.dout[b, i, h, e]
    softmax_lse_log2 := x.softmax_lse_log2 b
    dsoftmax_sum := x.dsoftmax_sum b }

/-- The state of the backward: `dq_accum`, `dk_accum` and `dv_accum` (with grouped-query attention),
which it adds to, and `dk`, `dv` (without). -/
structure BwdState (𝕜 : Type) (B Hk G D Dv : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) where
  dq_accum : (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b, D]
  dk_accum : Option ((b : Fin B) → Tensor 𝕜 [Hk, seqlen_k b, D])
  dv_accum : Option ((b : Fin B) → Tensor 𝕜 [Hk, seqlen_k b, Dv])
  /-- without grouped-query attention -/
  dk : Option ((b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, D])
  /-- without grouped-query attention -/
  dv : Option ((b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, Dv])

/-- The states and inputs the backward kernels cover: a nonzero scale, the accumulators exactly with
grouped-query attention, and `dk`, `dv` exactly without. -/
def BwdState.Valid (acc : BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
    (params : BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k) : Prop :=
  params.softmax_scale ≠ 0 ∧ (acc.dk_accum.isSome ↔ 1 < G) ∧ (acc.dv_accum.isSome ↔ 1 < G) ∧
    (acc.dk.isSome ↔ ¬ 1 < G) ∧ (acc.dv.isSome ↔ ¬ 1 < G)

/-- The magnitudes the backward's state after the launch is stored to (`Magnitude.design.md`): each problem's gradients'
(`gradsScale`), the accumulators' values at the launch's added; each output's `scaled` tolerance's scale. -/
def BwdState.scale (old : BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
    (input : BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k) : BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k :=
  let gs (b : Fin B) := gradsScale(input.problem b)
  { dq_accum := fun b h i d => |old.dq_accum[b, h, i, d]| + (gs b).dq[h, i, d]
    dk_accum := old.dk_accum.map fun acc b g j d => |acc[b, g, j, d]| + (gs b).dk[g, j, d]
    dv_accum := old.dv_accum.map fun acc b g j e => |acc[b, g, j, e]| + (gs b).dv[g, j, e]
    dk := old.dk.map fun _ b j g d => (gs b).dk[g, j, d]
    dv := old.dv.map fun _ b j g e => (gs b).dv[g, j, e] }

section
variable (B Hk G D Dv : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)

local notation "In" => BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k
local notation "State" => BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k

/-- The backward of the sm90 and sm80 kernels: `dq_accum += dS @ k / scale`; `dk`, `dv`, or with
grouped-query attention added to `dk_accum`, `dv_accum`. -/
def backward : KernelSpec In Unit State where
  Pre (state : State) (input : In) : Prop := BwdState.Valid state input
  -- the state after the launch: the accumulators plus the gradients, or `dk`, `dv`
  f_machine (state : State) (input : In) : State :=
    let gr (b : Fin B) := grads(input.problem b)
    { dq_accum := fun b h i d => state.dq_accum[b, h, i, d] + (gr b).dq[h, i, d]
      dk_accum := state.dk_accum.map fun acc b g j d => acc[b, g, j, d] + (gr b).dk[g, j, d]
      dv_accum := state.dv_accum.map fun acc b g j e => acc[b, g, j, e] + (gr b).dv[g, j, e]
      dk := state.dk.map fun _ b j g d => (gr b).dk[g, j, d]
      dv := state.dv.map fun _ b j g e => (gr b).dv[g, j, e] }

end

end CUDA.flash_attention_3.src.hopper.flash
