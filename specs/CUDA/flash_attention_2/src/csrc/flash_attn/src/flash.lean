import Spec

/-!
# `flash_attention_2/src/csrc/flash_attn/src/flash.h`

The attention problems of the FlashAttention-2 kernels (`Flash_fwd_params params`; shapes `Hk = h_k`,
`G = h / h_k`, `D = d`, `Lq = seqlen_q`, `Lk = seqlen_k`): a kernel solves a batch of `B = b`
problems, each with its own numbers of queries and keys. The scores of one, as in the reference
implementation (`attention_ref`),

```
k = k.repeat_interleave(G, 0)       # query head h reads KV head h // G
S = scale * q @ k.mT
S = cap * tanh(S / cap)             # with softcap
S = S - alibi                       # alibi[h, i, j] = slopes[h] * |i + Lk - Lq - j|
```

and the keys each query sees. Dropout is not specified.
-/

noncomputable section

namespace CUDA.flash_attention_2.src.csrc.flash_attn.src.flash

open Spec

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

structure Attn (𝕜 : Type) (Hk G D Lq Lk : ℕ) where
  q : Tensor 𝕜 [Hk * G, Lq, D]
  k : Tensor 𝕜 [Hk, Lk, D]
  v : Tensor 𝕜 [Hk, Lk, D]
  scale_softmax : 𝕜
  /-- negative (`-1`) for no bound -/
  window_size_left : ℤ
  /-- negative (`-1`) for no bound -/
  window_size_right : ℤ
  /-- `0` for no softcapping -/
  softcap : 𝕜
  alibi_slopes : Option (Tensor 𝕜 [Hk * G])

variable {Hk G D Lq Lk : ℕ}

/-- The attention scores `S`, before masking. -/
def scores (params : Attn 𝕜 Hk G D Lq Lk) : Tensor 𝕜 [Hk * G, Lq, Lk] :=
  let { q, k, scale_softmax, softcap, alibi_slopes, .. } := params
  let k := Tensor.repeat_interleave(k, G)
  let S := scale_softmax * (q @ kᵀ)
  let S := if softcap = 0 then S else softcap * tanh(S / softcap)
  let alibi : Tensor 𝕜 [Hk * G, Lq, Lk] := fun h i j =>
    if let some slopes := alibi_slopes then
      slopes[h] * |(i + Lk - Lq - j : ℤ)|
    else
      0
  S - alibi

/-- The derivative of the scores in `q @ k.mT`: `scale * (1 - tanh(scale * q @ k.mT / cap)²)` under
softcapping, `scale` without. -/
def dscores (params : Attn 𝕜 Hk G D Lq Lk) : Tensor 𝕜 [Hk * G, Lq, Lk] :=
  let { q, k, scale_softmax, softcap, .. } := params
  let k := Tensor.repeat_interleave(k, G)
  if softcap = 0 then
    fun _ _ _ => scale_softmax
  else
    scale_softmax * (1 - tanh(scale_softmax * (q @ kᵀ) / softcap) ^ 2)

/-- `visible[h, i, j]`: query `i` sees key `j`, `a - wl ≤ j ≤ a + wr` for the aligned key
`a = i + Lk - Lq`, a negative bound being no bound (causal is `wr = 0`); the same in every head. -/
def visible (params : Attn 𝕜 Hk G D Lq Lk) : Tensor Bool [Hk * G, Lq, Lk] := fun _ i j =>
  let { window_size_left := wl, window_size_right := wr, .. } := params
  let a : ℤ := i + Lk - Lq
  (wl < 0 ∨ a - wl ≤ j) ∧ (wr < 0 ∨ j ≤ a + wr)

/-- A batch of `B` problems: problem `b` has `seqlen_q b` queries and `seqlen_k b` keys, its rows of
`q` and of `k`, `v` (a row's heads after it, as the kernels store them); `alibi_slopes[b]` are its
slopes. -/
structure BatchAttn (𝕜 : Type) (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) where
  q : (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D]
  k : (b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, D]
  v : (b : Fin B) → Tensor 𝕜 [seqlen_k b, Hk, D]
  scale_softmax : 𝕜
  /-- negative (`-1`) for no bound -/
  window_size_left : ℤ
  /-- negative (`-1`) for no bound -/
  window_size_right : ℤ
  /-- `0` for no softcapping -/
  softcap : 𝕜
  alibi_slopes : Option (Tensor 𝕜 [B, Hk * G])

variable {B : ℕ} {seqlen_q seqlen_k : Fin B → ℕ}

/-- Problem `b` of the batch. -/
def BatchAttn.problem (x : BatchAttn 𝕜 B Hk G D seqlen_q seqlen_k) (b : Fin B) :
    Attn 𝕜 Hk G D (seqlen_q b) (seqlen_k b) :=
  { q := fun h i d => x.q[b, i, h, d]
    k := fun g j d => x.k[b, j, g, d]
    v := fun g j d => x.v[b, j, g, d]
    scale_softmax := x.scale_softmax
    window_size_left := x.window_size_left
    window_size_right := x.window_size_right
    softcap := x.softcap
    alibi_slopes := x.alibi_slopes.map (·[b]) }

end CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
