import Spec

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_paged_mqa_logits.cuh`

The paged MQA logits of the lightning indexer (`fp8_fp4_paged_mqa_logits`), as the reference
(`ref_paged_mqa_logits`) computes them (`B = batch_size`, `Nn = next_n`, `NP = num_kv_blocks`,
`BS = block_kv`, `MB` pages per row of `block_table`, `L = max_context_len`): token `t` of request
`b` scores the first `context_lens[b, t]` keys of its request, key `p` being row `p % BS` of page
`block_table[b, p / BS]` of the cache,

```
logits[b, t, p] = (relu(q[b, t] @ kv(b, p)) * weights[b, t]).sum()     # p < context_lens[b, t]
```

The kernel stores whole splits of `SPLIT` keys, as many as the request's last token needs (one for an
empty context): a token's positions past its context within the request's pages hold the scores of
the keys there, those past its pages within those splits the scores of row `p % BS` of page 0 (it
reads page 0 for a block past the context); the positions after them keep their values. `q` and the
cache are their dequantized values.
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

structure PagedMqaLogitsIn (𝕜 : Type) (B Nn H D NP BS MB : ℕ) where
  q : Tensor 𝕜 [B, Nn, H, D]
  /-- `NP` pages of `BS` keys -/
  kv_cache : Tensor 𝕜 [NP, BS, D]
  weights : Tensor 𝕜 [B, Nn, H]
  context_lens : Tensor ℕ [B, Nn]
  block_table : Tensor ℤ [B, MB]

variable {B Nn H D NP BS MB L : ℕ}

/-- Each context at most `L = max_context_len` keys, within the request's pages of the cache. The context length
this `∀`'s trigger (`Spec.trigger`): the scheduler's request is a schedule's entry, no index of the `∀`. -/
def PagedMqaLogitsIn.Valid (L : ℕ) (params : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB) : Prop :=
  0 < BS ∧
  ∀ b t, trigger params.context_lens[b, t] ≤ L ∧ params.context_lens[b, t] ≤ MB * BS ∧
    ∀ k : Fin MB, (k : ℕ) * BS < params.context_lens[b, t] →
      0 ≤ params.block_table[b, k] ∧ params.block_table[b, k] < NP

/-- Elementwise absolute values of the float inputs (for the numerical scale). -/
def PagedMqaLogitsIn.abs (params : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB) : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB :=
  { params with q := |params.q|, kv_cache := |params.kv_cache|, weights := |params.weights| }

/-- The scores, as above, of the first `L` keys of each request's pages, past a token's context
too. -/
def pagedMqaLogits (params : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB) : Tensor 𝕜 [B, Nn, L] :=
  let { q, kv_cache, weights, block_table, .. } := params
  fun b t p =>
    let page := Tensor.getOr(block_table[b], (p : ℕ) / BS, 0)
    let key : Tensor 𝕜 [D] := fun d => Tensor.getAtOr(kv_cache, [page.toNat, (p : ℕ) % BS, d], 0)
    let scores : Tensor 𝕜 [H] := Tensor.relu(q[b, t] @ key)
    scores @ weights[b, t]

/-- The scores of row `p % BS` of the cache's first page: what the kernel stores past a request's
pages within its splits. -/
def pageZeroLogits (params : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB) : Tensor 𝕜 [B, Nn, L] :=
  let { q, kv_cache, weights, .. } := params
  fun b t p =>
    let key : Tensor 𝕜 [D] := fun d => Tensor.getAtOr(kv_cache, [0, (p : ℕ) % BS, d], 0)
    Tensor.relu(q[b, t] @ key) @ weights[b, t]

/-- Request `b`'s splits of `SPLIT` keys, as many as its last token's context needs, one for an empty
context: its work items (`SM90PagedMQALogitsScheduler`). -/
def PagedMqaLogitsIn.splits (SPLIT : ℕ) (params : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB) (b : Fin B) : ℕ :=
  max 1 ((Tensor.getOr(params.context_lens[b], Nn - 1, 0) + SPLIT - 1) / SPLIT)

/-- `schedule_meta`, `S + 1` pairs `(b, k)`, SM `s` running the work items from pair `s` up to pair
`s + 1` (`SM90PagedMQALogitsScheduler`): from `(0, 0)` to `(B, 0)`, in order; each SM's a work item, split `k` of
request `b` (`PagedMqaLogitsIn.splits`), an SM of no work too: the metadata kernel's reversed allocation, the first
`S - r` SMs `q` segments each, the last `r` `q + 1`, an empty SM's start segment 0 (`scheduler/sm90_paged_mqa_logits.cuh:96-121`,
"Empty SMs … land on atom_idx == 0"), none the end but the last (`:122-124`); where no request has a segment (the
kernel's count, `ceil_div(context_len, SPLIT_KV)`, `:56-58`, 0 for an empty context; `splits` counts one for it, the
scheduler's walk), every SM's start the end `(B, 0)` (its search past every request's prefix sum, `:103-109`). -/
def PagedMqaLogitsIn.ScheduleValid (SPLIT S : ℕ) (params : PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB)
    (schedule : Tensor ℕ [S + 1, 2]) : Prop :=
  let start (s : Fin (S + 1)) : ℕ × ℕ := (schedule[s, 0], schedule[s, 1])
  start 0 = (0, 0) ∧ start (Fin.last S) = (B, 0) ∧
  (∀ s : Fin S, ((∀ b : Fin B, (Tensor.getOr(params.context_lens[b], Nn - 1, 0) + SPLIT - 1) / SPLIT = 0) ∧
      start s.castSucc = (B, 0)) ∨
    ∃ b : Fin B, (b : ℕ) = (start s.castSucc).1 ∧ (start s.castSucc).2 < params.splits(SPLIT, b)) ∧
  ∀ s : Fin S, (start s.castSucc).1 < (start s.succ).1 ∨
    (start s.castSucc).1 = (start s.succ).1 ∧ (start s.castSucc).2 ≤ (start s.succ).2

/-- `PagedMqaLogitsIn` with the SMs' work (`schedule_meta`, of `S` SMs). -/
structure Sm90PagedMqaLogitsIn (𝕜 : Type) (B Nn H D NP BS MB S : ℕ) extends PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB
    where
  schedule_meta : Tensor ℕ [S + 1, 2]

/-! ## `sm90_fp8_paged_mqa_logits` (`:29`)

`pagedMqaLogits` of fp8 operands with 32 or 64 heads and pages of 64 keys, one or two tokens a
request, stored up to the last split of the request's last context (`context_lens[b, Nn - 1]`). -/

section
variable (B Nn H D NP BS MB L S SPLIT : ℕ)

local notation "In" => Sm90PagedMqaLogitsIn 𝕜 B Nn H D NP BS MB S
local notation "State" => Tensor 𝕜 [B, Nn, L]

@[kernel "deep_gemm::sm90_fp8_paged_mqa_logits"]
def sm90_fp8_paged_mqa_logits_spec : KernelSpec In Unit State where
  -- q, the kv cache (fp8 codes times their scales, within the bf16 values' amax), weights:
  -- `torch.randn` (DeepGEMM tests/test_attention.py:335, :336, :355); one or two tokens a request,
  -- the logits' rows `L` whole splits (`fp8_fp4_paged_mqa_logits`, csrc/apis/attention.hpp:262);
  -- `schedule_meta` the work of the SMs (`get_paged_mqa_logits_metadata`)
  Pre _ (input : In) : Prop :=
    -- (`0 < B`: Q's tensor map has `B · Nn · H` rows, `jit_kernels/impls/sm90_fp8_mqa_logits.hpp:165`, and a tensor
    -- map's every dimension is non-zero, `cuTensorMapEncodeTiled`, cuda.h; `make_tma_2d_desc`'s driver check throws,
    -- `jit_kernels/impls/runtime_utils.hpp:153`, before the launch)
    (PagedMqaLogitsIn.Valid(L, input.toPagedMqaLogitsIn) ∧ 0 < B ∧ 1 ≤ Nn ∧ Nn ≤ 2 ∧ (H = 32 ∨ H = 64) ∧
      (D = 64 ∨ D = 128) ∧ BS = 64 ∧ 0 < L ∧ L % SPLIT = 0) ∧
    PagedMqaLogitsIn.ScheduleValid(SPLIT, S, input.toPagedMqaLogitsIn, input.schedule_meta) ∧
    (∀ b t h d, |input.q b t h d| ≤ sigmaRange) ∧
    (∀ p j d, |input.kv_cache p j d| ≤ sigmaRange) ∧
    ∀ b t h, |input.weights b t h| ≤ sigmaRange
  f_machine (logits : State) (input : In) : State := fun b t p =>
    let blocks := (Tensor.getOr(input.context_lens[b], Nn - 1, 0) + BS - 1) / BS
    if (p : ℕ) < blocks * BS then (pagedMqaLogits input.toPagedMqaLogitsIn : State)[b, t, p]
    else if (p : ℕ) < PagedMqaLogitsIn.splits(SPLIT, input.toPagedMqaLogitsIn, b) * SPLIT then
      (pageZeroLogits input.toPagedMqaLogitsIn : State)[b, t, p]
    else logits[b, t, p]
  -- the kernel's own arguments: `q` and `weights` moved by TMA, their strides their descriptors'
  -- in elements (dimension 0 the contiguous one; `q` rows of `D`), `context_lens` 2-D; the cache the
  -- fp8 data (`tensor_map_kv`, pages of `BS` rows of `D`) times each key's scale
  -- (`tensor_map_kv_scales`, pages of `BS`) (csrc/jit_kernels/impls/sm90_fp8_mqa_logits.hpp:169);
  -- `schedule_meta` the SMs' pairs one after another; a CTA an SM (`num_sms`), of the TMA and math
  -- threads. The maps' boxes, extents and swizzles as the host builds them (`:164–179`, `make_tma_2d_desc` and
  -- `make_tma_3d_desc`, `csrc/jit_kernels/impls/runtime_utils.hpp:119–131, 161–175`: a swizzled box's inner dimension
  -- the swizzle's bytes in elements): `q`'s `(D, a * H)` of `(D, B * Nn * H)` swizzled by `D` bytes (fp8), `weights`'
  -- `(H, a)` of `(H, B * Nn)`, `a` the host's `next_n_atom` (2 where varlen or `Nn ≥ 2`, `:164`); the cache's
  -- `(D, BS, 1)` by `D` and its scales' `(BS, 1)`, each on its own (`tmap`, the cache's view of both), their extents'
  -- block count the host's (`kv_cache`'s pages), no argument of the kernel: not stated
  Layout := with (tensor_map_q, tensor_map_weights, tensor_map_kv, tensor_map_kv_scales, context_lens,
                  block_table, block_table_stride, logits, logits_stride, schedule_meta, batch_size,
                  SPLIT_KV, kNumTMAThreads, kNumMathThreads, kNextN, kIsVarlen, kNumHeads, kHeadDim, BLOCK_KV)
    { inputs := [
        { tensor := input.q[b, t, h, d]
          var    := tensor_map_q
          box    := (kHeadDim, (if kIsVarlen = 1 ∨ 2 ≤ kNextN then 2 else 1) * kNumHeads)
          extent := (kHeadDim, batch_size * kNextN * kNumHeads)
          swizzle := kHeadDim
          layout := ((b * Nn + t) * H + h) * tensor_map_q.stride[1] + d },
        { tensor := input.kv_cache[p, j, d]
          var    := (tensor_map_kv[(p * tensor_map_kv.stride[2] + j * tensor_map_kv.stride[1] + d
                                    : Layout.Expr)] *
                     tensor_map_kv_scales[(p * tensor_map_kv_scales.stride[1] + j : Layout.Expr)]) },
        { tmap   := tensor_map_kv
          box    := (kHeadDim, BLOCK_KV, 1)
          swizzle := kHeadDim },
        { tmap   := tensor_map_kv_scales
          box    := (BLOCK_KV, 1)
          swizzle := 0 },
        { tensor := input.weights[b, t, h]
          var    := tensor_map_weights
          box    := (kNumHeads, (if kIsVarlen = 1 ∨ 2 ≤ kNextN then 2 else 1))
          extent := (kNumHeads, batch_size * kNextN)
          swizzle := 0
          layout := (b * Nn + t) * tensor_map_weights.stride[1] + h },
        { tensor := input.context_lens[b, t]
          var    := context_lens
          layout := b * Nn + t },
        { tensor := input.block_table[b, k]
          var    := block_table
          layout := b * block_table_stride + k },
        { tensor := input.schedule_meta[s, c]
          var    := schedule_meta
          layout := s * 2 + c },
        { tensor := state[b, t, p]
          var    := logits
          layout := (b * Nn + t) * logits_stride + p },
        { tensor := B
          var    := batch_size },
        { tensor := L
          var    := logits_stride },
        { tensor := SPLIT
          var    := SPLIT_KV },
        { tensor := Nn
          var    := kNextN },
        { tensor := H
          var    := kNumHeads },
        { tensor := D
          var    := kHeadDim },
        { tensor := BS
          var    := BLOCK_KV },
        { grid := (S, 1, 1) },
        { block := (kNumTMAThreads + kNumMathThreads, 1, 1) } ]

      -- tolerance: fp8 × fp8 (Hopper QGMMA FDA-13 + E8M13 truncation + ReLU + 64-head weighted sum, DeepGEMM tests/test_attention.py:372;
      -- floor 0.6 covers 64 heads × |weights| ≤ 6 × |scale_k| ≤ 6/448 × 4×QGMMA FDA-13 subnormal floor ≈ 0.5916)
      outputs := [
        { tensor    := state[b, t, p]
          tolerance := (.scaled (2 / 100) (6 / 10))
          scale     := (fun b t p =>
            let blocks := (Tensor.getOr(input.context_lens[b], Nn - 1, 0) + BS - 1) / BS
            if (p : ℕ) < blocks * BS then (pagedMqaLogits input.toPagedMqaLogitsIn.abs : State)[b, t, p]
            else if (p : ℕ) < PagedMqaLogitsIn.splits(SPLIT, input.toPagedMqaLogitsIn, b) * SPLIT then
              (pageZeroLogits input.toPagedMqaLogitsIn.abs : State)[b, t, p]
            else |old(state)|[b, t, p])[b, t, p]
          var       := logits
          layout    := (b * Nn + t) * logits_stride + p } ] }

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits
