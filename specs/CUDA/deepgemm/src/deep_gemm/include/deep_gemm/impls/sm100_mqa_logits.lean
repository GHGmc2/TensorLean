import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits
import CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_paged_mqa_logits

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm100_mqa_logits.cuh`

The MQA logits on sm100, of fp8 or fp4 operands with `ue8m0` scales.
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_mqa_logits

open Spec sm90_fp8_mqa_logits sm90_fp8_paged_mqa_logits Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

/-! ## `sm100_mqa_logits` (`:546`)

`mqaLogits` of fp8 operands with `ue8m0` scales, rows taken `BQ` at a time: a last block past the `Sq`
rows stores zeros in the rows after them (their `q` and weights read past their ends, as 0), over the
last row's keys. -/

/-- `MqaLogitsIn` with the SMs' work (`schedule_meta`, of `S` SMs and `NQB` blocks of rows): each SM's
first block and split, its count of splits, each block's keys `[base, base + n · SPLIT)`. -/
structure Sm100MqaLogitsIn (𝕜 : Type) (Sq H D Skv S NQB : ℕ) extends MqaLogitsIn 𝕜 Sq H D Skv where
  starts : Tensor ℕ [S, 2]
  counts : Tensor ℕ [S]
  spans : Tensor ℕ [NQB, 2]

variable {Sq H D Skv S NQB : ℕ}

/-- The SMs' work valid (`SM100MQALogitsScheduler`, made by `sm100_mqa_logits_metadata`): each block's
keys covering those of its rows (a row past the `Sq` the last); the splits numbered block after block,
SM `s` running the `counts[s]` splits from its start (a split of a block, or the end `(NQB, 0)`), the
SMs one after another from the first split to the last. -/
def Sm100MqaLogitsIn.ScheduleValid (SPLIT BQ : ℕ) (params : Sm100MqaLogitsIn 𝕜 Sq H D Skv S NQB) : Prop :=
  let before (b : ℕ) : ℕ := ∑ q : Fin NQB, if (q : ℕ) < b then params.spans[q, 1] else 0
  let position (s : Fin S) : ℕ := before params.starts[s, 0] + params.starts[s, 1]
  (∀ q : Fin NQB,
    params.spans[q, 0] ≤ Skv ∧
    params.spans[q, 0] + params.spans[q, 1] * SPLIT < Skv + SPLIT ∧
    ∀ t : Fin BQ,
      let r := min ((q : ℕ) * BQ + t) (Sq - 1)
      params.spans[q, 0] ≤ Tensor.getOr(params.cu_seq_len_k_start, r, 0) ∧
      Tensor.getOr(params.cu_seq_len_k_end, r, 0) ≤ params.spans[q, 0] + params.spans[q, 1] * SPLIT) ∧
  (∀ s, (params.starts[s, 0] = NQB ∧ params.starts[s, 1] = 0) ∨
    ∃ q : Fin NQB, (q : ℕ) = params.starts[s, 0] ∧ params.starts[s, 1] ≤ params.spans[q, 1]) ∧
  (∀ s : Fin S, (s : ℕ) = 0 → position s = 0) ∧
  ∀ s : Fin S, position s + params.counts[s] =
    if h : (s : ℕ) + 1 < S then position ⟨s + 1, h⟩ else before NQB

section
variable (Sq H D Skv L S NQB R SPLIT BQ : ℕ)

local notation "In" => Sm100MqaLogitsIn 𝕜 Sq H D Skv S NQB
local notation "State" => Tensor 𝕜 [R, L]

@[kernel "deep_gemm::sm100_mqa_logits"]
def sm100_mqa_logits_spec : KernelSpec In Unit State where
  -- q, kv (fp8 codes times their scales, within the bf16 values' amax), weights: `torch.randn`
  -- (DeepGEMM tests/test_attention.py:139-141); the logits' rows `R` whole blocks of `BQ`
  -- (`fp8_fp4_mqa_logits`, csrc/apis/attention.hpp:46); `schedule_meta` the work of the SMs
  -- (`sm100_mqa_logits_metadata`)
  Pre _ (input : In) : Prop :=
    (MqaLogitsIn.Valid(L, input.toMqaLogitsIn) ∧ (D = 32 ∨ D = 64 ∨ D = 128) ∧ 0 < Sq ∧ 0 < BQ ∧
      NQB = (Sq + BQ - 1) / BQ ∧ R = NQB * BQ) ∧
    Sm100MqaLogitsIn.ScheduleValid(SPLIT, BQ, input) ∧
    (∀ s h d, |input.q s h d| ≤ sigmaRange) ∧
    (∀ j d, |input.kv j d| ≤ sigmaRange) ∧
    ∀ s h, |input.weights s h| ≤ sigmaRange
  -- row `r`'s keys from `ks[r] + c`, a row past the `Sq` with the last row's, scoring 0
  f_machine (logits : State) (input : In) : State := fun r c =>
    let i := min (r : ℕ) (Sq - 1)
    let j := Tensor.getOr(input.cu_seq_len_k_start, i, 0) + c
    if j < Tensor.getOr(input.cu_seq_len_k_end, i, 0) then
      if (r : ℕ) < Sq then
        let query : Tensor 𝕜 [H, D] := fun h d => Tensor.getAtOr(input.q, [r, h, d], 0)
        let key : Tensor 𝕜 [D] := fun d => Tensor.getAtOr(input.kv, [j, d], 0)
        let weights : Tensor 𝕜 [H] := fun h => Tensor.getAtOr(input.weights, [r, h], 0)
        Tensor.relu(query @ key) @ weights
      else 0
    else logits[r, c]
  -- the kernel's own arguments, moved by TMA, their strides their descriptors' in elements
  -- (dimension 0 the contiguous one): `q` rows of `D`, `Sq * H` of them, and `kv` rows of `D`, their
  -- fp8 codes times the `ue8m0` scale of their 32 elements, four a `u32` word (`tensor_map_sf_q`,
  -- `tensor_map_sf_kv`; csrc/jit_kernels/impls/sm100_mqa_logits.hpp:230); `schedule_meta` the SMs'
  -- starts, their counts, then the blocks' spans at an even word; a CTA an SM, of the specialized
  -- and math threads
  Layout := with (tensor_map_q, tensor_map_sf_q, tensor_map_kv, tensor_map_sf_kv, tensor_map_weights,
                  cu_seq_len_k_start, cu_seq_len_k_end, schedule_meta, logits, logits_stride,
                  num_q_tokens, num_kv_tokens, kNumHeads, kHeadDim, BLOCK_Q, SPLIT_KV, kNumSMs,
                  kNumSpecializedThreads, kNumMathThreads)
    { inputs := [
        { tensor := input.q[s, h, d]
          var    := (tensor_map_q[((s * H + h) * tensor_map_q.stride[1] + d : Layout.Expr)] *
                     2 ^ (tensor_map_sf_q[(s * tensor_map_sf_q.stride[1] + h : Layout.Expr)]
                          / 256 ^ ((d : Layout.Expr) / 32 % 4) % 256 - 127 : Layout.Expr)) },
        { tensor := input.kv[j, d]
          var    := (tensor_map_kv[(j * tensor_map_kv.stride[1] + d : Layout.Expr)] *
                     2 ^ (tensor_map_sf_kv[(j : Layout.Expr)] / 256 ^ ((d : Layout.Expr) / 32 % 4) % 256 - 127
                          : Layout.Expr)) },
        { tensor := input.weights[i, h]
          var    := tensor_map_weights
          box    := ((H + 7) / 8 * 8, BQ)
          extent := (H, Sq)
          swizzle := 0
          layout := i * tensor_map_weights.stride[1] + h },
        { tmap := tensor_map_q
          box := (D, BQ * H)
          extent := (D, Sq * H)
          swizzle := D },
        { tmap := tensor_map_sf_q
          box := (H, BQ)
          extent := (H, Sq)
          swizzle := 0 },
        { tmap := tensor_map_kv
          box := (D, if SPLIT % 256 then 128 else 256)
          extent := (D, Skv)
          swizzle := D },
        { tmap := tensor_map_sf_kv
          box := (if SPLIT % 256 then 128 else 256, 1)
          extent := ((Skv + 3) / 4 * 4, 1)
          swizzle := 0 },
        { tensor := input.cu_seq_len_k_start[i]
          var    := cu_seq_len_k_start
          layout := i },
        { tensor := input.cu_seq_len_k_end[i]
          var    := cu_seq_len_k_end
          layout := i },
        { tensor := input.starts[s, c]
          var    := schedule_meta
          layout := s * 2 + c },
        { tensor := input.counts[s]
          var    := schedule_meta
          layout := 2 * S + s },
        { tensor := input.spans[q, c]
          var    := schedule_meta
          layout := (3 * S + 1) / 2 * 2 + q * 2 + c },
        { tensor := state[r, c]
          var    := logits
          layout := r * logits_stride + c },
        { tensor := Sq
          var    := num_q_tokens },
        { tensor := Skv
          var    := num_kv_tokens },
        { tensor := H
          var    := kNumHeads },
        { tensor := D
          var    := kHeadDim },
        { tensor := L
          var    := logits_stride },
        { tensor := SPLIT
          var    := SPLIT_KV },
        { tensor := BQ
          var    := BLOCK_Q },
        { tensor := NQB
          var    := ((num_q_tokens + BLOCK_Q - 1) / BLOCK_Q : Layout.Expr) },
        { tensor := R
          var    := ((num_q_tokens + BLOCK_Q - 1) / BLOCK_Q * BLOCK_Q : Layout.Expr) },
        { tensor := S
          var    := kNumSMs },
        { grid := (S, 1, 1) },
        { block := (kNumSpecializedThreads + kNumMathThreads, 1, 1) },
        -- `num_q_tokens`, `num_kv_tokens`, `logits_stride` are `int` (`sm100_mqa_logits.hpp:212`),
        -- `num_kv_tokens > 0` (`attention.hpp:55`), `max_seqlen_k > 0` (`attention.hpp:109`)
        { holds := 0 < num_kv_tokens ∧ num_q_tokens < 2147483648 ∧ num_kv_tokens < 2147483648 ∧
                   0 < logits_stride ∧ logits_stride < 2147483648 } ]

      outputs := [
        { tensor := state[r, c]
          var    := logits
          layout := r * logits_stride + c } ] }

end

/-! ## `sm100_paged_mqa_logits` (`:581`)

`pagedMqaLogits` with one token per row (`next_n = 1`): `Sq` tokens, each with its own context and
block-table row. -/

structure sm100_paged_mqa_logits_In (𝕜 : Type) (Sq H D NP BS MB S : ℕ)
    extends PagedMqaLogitsIn 𝕜 Sq 1 H D NP BS MB where
  /-- the request of each token -/
  indices : Tensor ℕ [Sq]
  /-- the SMs' work: each SM's first request (its first token) and split, and the end -/
  schedule_meta : Tensor ℕ [S + 1, 2]

variable {NP BS MB : ℕ}

/-- `schedule_meta` valid (`SM100PagedMQALogitsScheduler`, made by `sm100_paged_mqa_logits_metadata`):
`S + 1` pairs `(t, k)`, SM `s` running the splits from pair `s` up to pair `s + 1`, from `(0, 0)` to
`(Sq, 0)` in order, each the first token `t` of a request with a split `k` at most its splits (`SPLIT`
keys of a token's context, some token of the request), or the end. -/
def sm100_paged_mqa_logits_In.ScheduleValid (SPLIT : ℕ)
    (params : sm100_paged_mqa_logits_In 𝕜 Sq H D NP BS MB S) : Prop :=
  let start (s : Fin (S + 1)) : ℕ × ℕ := (params.schedule_meta[s, 0], params.schedule_meta[s, 1])
  start 0 = (0, 0) ∧ start (Fin.last S) = (Sq, 0) ∧
  (∀ s, start s = (Sq, 0) ∨ ∃ t : Fin Sq, (t : ℕ) = (start s).1 ∧
    ((t : ℕ) = 0 ∨ Tensor.getOr(params.indices, (t : ℕ) - 1, 0) ≠ params.indices[t]) ∧
    ((start s).2 = 0 ∨ ∃ u : Fin Sq, t ≤ u ∧ params.indices[u] = params.indices[t] ∧
      (start s).2 ≤ (params.context_lens[u, 0] + SPLIT - 1) / SPLIT)) ∧
  ∀ s : Fin S, (start s.castSucc).1 < (start s.succ).1 ∨
    (start s.castSucc).1 = (start s.succ).1 ∧ (start s.castSucc).2 ≤ (start s.succ).2

section
variable (Sq H D NP BS MB L S SPLIT : ℕ)

local notation "In" => sm100_paged_mqa_logits_In 𝕜 Sq H D NP BS MB S
local notation "State" => Tensor 𝕜 [Sq, 1, L]

/-- Pages of 32, 64 or 128 keys; the tokens of a request are consecutive, with the same block-table
row, and the last has the longest context. The kernel stores each token's context and leaves the
rest of `logits`. -/
@[kernel "deep_gemm::sm100_paged_mqa_logits"]
def sm100_paged_mqa_logits_spec : KernelSpec In Unit State where
  -- q, the kv cache (fp8 codes times their scales, within the bf16 values' amax), weights:
  -- `torch.randn` (DeepGEMM tests/test_attention.py:335, :336, :355); `schedule_meta` the work of
  -- the SMs (`get_paged_mqa_logits_metadata`)
  Pre _ (input : In) : Prop :=
    (PagedMqaLogitsIn.Valid(L, input.toPagedMqaLogitsIn) ∧ (BS = 32 ∨ BS = 64 ∨ BS = 128) ∧
     (D = 32 ∨ D = 64 ∨ D = 128) ∧ 0 < SPLIT ∧
     ∀ t t' : Fin Sq, t ≤ t' → input.indices[t] = input.indices[t'] →
       (∀ u : Fin Sq, t ≤ u → u ≤ t' → input.indices[u] = input.indices[t]) ∧
       input.block_table[t] = input.block_table[t'] ∧
       input.context_lens[t, 0] ≤ input.context_lens[t', 0]) ∧
    sm100_paged_mqa_logits_In.ScheduleValid(SPLIT, input) ∧
    (∀ b t h d, |input.q b t h d| ≤ sigmaRange) ∧
    (∀ p j d, |input.kv_cache p j d| ≤ sigmaRange) ∧
    ∀ b t h, |input.weights b t h| ≤ sigmaRange
  f_machine (logits : State) (input : In) : State := fun t n p =>
    let value : State := pagedMqaLogits(input.toPagedMqaLogitsIn)
    if (p : ℕ) < input.context_lens[t, n] then value[t, n, p] else logits[t, n, p]
  -- the kernel's own arguments, one row per token (`block_table` and `context_lens` too), moved by
  -- TMA, their strides their descriptors' in elements (dimension 0 the contiguous one): `q` rows of
  -- `D`, `Sq * H` of them, the cache pages of `BS` rows of `D`, their fp8 codes times the `ue8m0`
  -- scale of their 32 elements, four a `u32` word (`tensor_map_sf_q`, `tensor_map_sf_kv`;
  -- csrc/jit_kernels/impls/sm100_mqa_logits.hpp:318); `schedule_meta` the SMs' pairs one after
  -- another; a CTA an SM, of the specialized and math threads
  Layout := with (tensor_map_q, tensor_map_sf_q, tensor_map_kv, tensor_map_sf_kv, tensor_map_weights,
                  context_lens, logits, block_table, indices, logits_stride, block_table_stride,
                  schedule_meta, num_q_tokens_total, kNumHeads, kHeadDim, PAGE_KV, BLOCK_Q, SPLIT_KV,
                  kNumSpecializedThreads, kNumMathThreads)
    { inputs := [
        { tensor := input.q[t, n, h, d]
          var    := (tensor_map_q[((t * H + h) * tensor_map_q.stride[1] + d : Layout.Expr)] *
                     2 ^ (tensor_map_sf_q[(t * tensor_map_sf_q.stride[1] + h : Layout.Expr)]
                          / 256 ^ ((d : Layout.Expr) / 32 % 4) % 256 - 127 : Layout.Expr)) },
        { tensor := input.kv_cache[p, j, d]
          var    := (tensor_map_kv[(p * tensor_map_kv.stride[2] + j * tensor_map_kv.stride[1] + d
                                    : Layout.Expr)] *
                     2 ^ (tensor_map_sf_kv[(p * tensor_map_sf_kv.stride[1] + j : Layout.Expr)]
                          / 256 ^ ((d : Layout.Expr) / 32 % 4) % 256 - 127 : Layout.Expr)) },
        { tensor := input.weights[t, n, h]
          var    := tensor_map_weights
          box    := ((H + 7) / 8 * 8, BLOCK_Q)
          extent := (H, Sq)
          swizzle := 0
          layout := t * tensor_map_weights.stride[1] + h },
        { tmap := tensor_map_q
          box := (D, BLOCK_Q * H)
          extent := (D, Sq * H)
          swizzle := D },
        { tmap := tensor_map_sf_q
          box := (H, BLOCK_Q)
          extent := (H, Sq)
          swizzle := 0 },
        { tmap := tensor_map_kv
          box := (D, BS, 1)
          extent := (D, BS, NP)
          swizzle := D },
        { tmap := tensor_map_sf_kv
          box := (BS, 1)
          extent := (BS, NP)
          swizzle := 0 },
        { tensor := input.context_lens[t, n]
          var    := context_lens
          layout := t },
        { tensor := input.block_table[t, k]
          var    := block_table
          layout := t * block_table_stride + k },
        { tensor := input.indices[t]
          var    := indices
          layout := t },
        { tensor := input.schedule_meta[s, c]
          var    := schedule_meta
          layout := s * 2 + c },
        { tensor := state[t, n, p]
          var    := logits
          layout := t * logits_stride + p },
        { tensor := Sq
          var    := num_q_tokens_total },
        { tensor := H
          var    := kNumHeads },
        { tensor := D
          var    := kHeadDim },
        { tensor := BS
          var    := PAGE_KV },
        { tensor := SPLIT
          var    := SPLIT_KV },
        { tensor := L
          var    := logits_stride },
        { grid := (S, 1, 1) },
        { block := (kNumSpecializedThreads + kNumMathThreads, 1, 1) } ]

      outputs := [
        { tensor := state[t, n, p]
          var    := logits
          layout := t * logits_stride + p } ] }

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_mqa_logits
