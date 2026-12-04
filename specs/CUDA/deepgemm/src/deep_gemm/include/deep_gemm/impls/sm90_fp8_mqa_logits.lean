import Spec

/-!
# `deepgemm/src/deep_gemm/include/deep_gemm/impls/sm90_fp8_mqa_logits.cuh`

The MQA logits of the lightning indexer (`fp8_fp4_mqa_logits`), as the reference
(`tests/test_attention.py`, `ref_mqa_logits`) computes them (`Sq = seq_len`, `H = num_heads`,
`D = head_dim`, `Skv = seq_len_kv`, `L = max_seqlen_k`): query `i` scores the keys `[ks[i], ke[i])`
of `kv`,

```
logits[i, j] = (relu(q[i] @ kv[j]) * weights[i]).sum()       # ks[i] <= j < ke[i]
```

stored from column `0` (column `c` is key `ks[i] + c`). The columns past a row's keys are not
written. `q` and `kv` are their dequantized values (fp8 or fp4 with positive scales).
-/

noncomputable section

namespace CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]

structure MqaLogitsIn (𝕜 : Type) (Sq H D Skv : ℕ) where
  q : Tensor 𝕜 [Sq, H, D]
  kv : Tensor 𝕜 [Skv, D]
  weights : Tensor 𝕜 [Sq, H]
  cu_seq_len_k_start : Tensor ℕ [Sq]
  cu_seq_len_k_end : Tensor ℕ [Sq]

variable {Sq H D Skv L : ℕ}

/-- Each row's keys within `kv`, and at most `L = max_seqlen_k` of them. -/
def MqaLogitsIn.Valid (L : ℕ) (params : MqaLogitsIn 𝕜 Sq H D Skv) : Prop :=
  ∀ i, params.cu_seq_len_k_start[i] ≤ params.cu_seq_len_k_end[i] ∧
    params.cu_seq_len_k_end[i] ≤ Skv ∧ params.cu_seq_len_k_end[i] - params.cu_seq_len_k_start[i] ≤ L

/-- Elementwise absolute values of the float inputs (for the numerical scale). -/
def MqaLogitsIn.abs (params : MqaLogitsIn 𝕜 Sq H D Skv) : MqaLogitsIn 𝕜 Sq H D Skv :=
  { params with q := |params.q|, kv := |params.kv|, weights := |params.weights| }

/-- The logits, as above; the columns past a row's keys keep their values in `logits`. -/
def mqaLogits (params : MqaLogitsIn 𝕜 Sq H D Skv) (logits : Tensor 𝕜 [Sq, L]) : Tensor 𝕜 [Sq, L] :=
  let { q, kv, weights, cu_seq_len_k_start, cu_seq_len_k_end } := params
  fun i c =>
    let j := cu_seq_len_k_start[i] + c
    if j < cu_seq_len_k_end[i] then
      let key : Tensor 𝕜 [D] := fun d => Tensor.getAtOr(kv, [j, d], 0)
      let scores : Tensor 𝕜 [H] := Tensor.relu(q[i] @ key)
      scores @ weights[i]
    else
      logits[i, c]

/-! ## `sm90_fp8_mqa_logits` (`:28`)

`mqaLogits` of fp8 operands with 32 or 64 heads. -/

section
variable (Sq H D Skv L : ℕ)

local notation "In" => MqaLogitsIn 𝕜 Sq H D Skv
local notation "State" => Tensor 𝕜 [Sq, L]

@[kernel "deep_gemm::sm90_fp8_mqa_logits"]
def sm90_fp8_mqa_logits_spec : KernelSpec In Unit State where
  -- q, kv (fp8 codes times their scales, within the bf16 values' amax), weights: `torch.randn`
  -- (DeepGEMM tests/test_attention.py:139-141)
  Pre _ (input : In) : Prop :=
    (MqaLogitsIn.Valid(L, input) ∧ (H = 32 ∨ H = 64) ∧ (D = 64 ∨ D = 128)) ∧
    (∀ s h d, |input.q s h d| ≤ sigmaRange) ∧
    (∀ j d, |input.kv j d| ≤ sigmaRange) ∧
    ∀ s h, |input.weights s h| ≤ sigmaRange
  f_machine (logits : State) (input : In) : State := mqaLogits(input, logits)
  -- the kernel's own arguments: `q`, `kv` and `weights` moved by TMA, their strides their
  -- descriptors' in elements (dimension 0 the contiguous one; `q` rows of `D`, `seq_len * H` of
  -- them); `kv` is its fp8 codes (`tensor_map_kv`) times each key's scale (`tensor_map_kv_scales`),
  -- which the kernel applies after the `relu` (`:294`): the scales are not negative, as the
  -- quantizers that write them make them (a power of 2, vLLM's `indexer_k_store`), though
  -- `fp8_fp4_mqa_logits` does not check it (`csrc/apis/attention.hpp:93`); launched on `num_sms`
  -- CTAs of `num_specialized_threads + num_math_threads` threads
  -- (`csrc/jit_kernels/impls/sm90_fp8_mqa_logits.hpp:83`). The maps' boxes, extents and swizzles as the host builds
  -- them (`:29–38`, `make_tma_2d_desc`, `csrc/jit_kernels/impls/runtime_utils.hpp:119–131`: a swizzled box's inner
  -- dimension the swizzle's bytes in elements): `q`'s `(D, BLOCK_Q * H)` of `(D, seq_len * H)` swizzled by `D` bytes
  -- (fp8), `kv`'s `(D, BLOCK_KV)` of `(D, seq_len_kv)` by `D`, its scales' `(BLOCK_KV, 1)` of `seq_len_kv` aligned to
  -- 16 bytes (`get_tma_aligned_size`, `csrc/utils/math.hpp:23`), `weights`' `(H, BLOCK_Q)` of `(H, seq_len)`; `kv`'s
  -- two maps each on its own (`tmap`), its view of both
  Layout := with (tensor_map_q, tensor_map_kv, tensor_map_kv_scales, tensor_map_weights,
                  cu_seq_len_k_start, cu_seq_len_k_end, logits, stride_logits, seq_len, seq_len_kv,
                  kNumHeads, kHeadDim, BLOCK_Q, BLOCK_KV, kNumSMs, kNumTMAThreads, kNumMathThreads)
    { inputs := [
        { tensor := input.q[i, h, d]
          var    := tensor_map_q
          box    := (kHeadDim, BLOCK_Q * kNumHeads)
          extent := (kHeadDim, seq_len * kNumHeads)
          swizzle := kHeadDim
          layout := (i * H + h) * tensor_map_q.stride[1] + d },
        { tensor := input.kv[j, d]
          var    := (tensor_map_kv[(j * tensor_map_kv.stride[1] + d : Layout.Expr)] *
                     tensor_map_kv_scales[(j : Layout.Expr)]) },
        { tmap   := tensor_map_kv
          box    := (kHeadDim, BLOCK_KV)
          extent := (kHeadDim, seq_len_kv)
          swizzle := kHeadDim },
        { tmap   := tensor_map_kv_scales
          box    := (BLOCK_KV, 1)
          extent := ((seq_len_kv + 3) / 4 * 4, 1)
          swizzle := 0 },
        { tensor := input.weights[i, h]
          var    := tensor_map_weights
          box    := (kNumHeads, BLOCK_Q)
          extent := (kNumHeads, seq_len)
          swizzle := 0
          layout := i * tensor_map_weights.stride[1] + h },
        { tensor := input.cu_seq_len_k_start[i]
          var    := cu_seq_len_k_start
          layout := i },
        { tensor := input.cu_seq_len_k_end[i]
          var    := cu_seq_len_k_end
          layout := i },
        { tensor := state[i, c]
          var    := logits
          layout := i * stride_logits + c },
        { tensor := Sq
          var    := seq_len },
        { tensor := Skv
          var    := seq_len_kv },
        { tensor := H
          var    := kNumHeads },
        { tensor := D
          var    := kHeadDim },
        { holds := ∀ j : Fin Skv, 0 ≤ tensor_map_kv_scales[(j : Layout.Expr)] },
        -- the logits' row stride at least their columns: `stride_logits = align(align(max_seqlen_k, block_kv), 1024 /
        -- sizeof(float))`, the tensor sliced to `max_seqlen_k` columns (csrc/apis/attention.hpp:114–117)
        { holds := L ≤ stride_logits },
        -- the KV blocks a CTA uses below `2^32`: `num_total_kv_blocks` is a `uint32_t` (`:146`, stepped at `:200` and
        -- `:313`) whose value modulo `kNumKVStages` is each block's stage and phase (`get_kv_pipeline`, `:147–152`), past
        -- `2^32` out of order (`2^32 mod 3 = 1`). A CTA's Q blocks `blockIdx.x + k · kNumSMs` below `ceil(seq_len /
        -- BLOCK_Q)` (`:41`, `:119–123`; the grid `kNumSMs` CTAs, csrc/jit_kernels/impls/sm90_fp8_mqa_logits.hpp:83), each
        -- at most `ceil(seq_len_kv / BLOCK_KV)` KV blocks (its keys within `[0, seq_len_kv]`, `:126–142`): the product of
        -- the two counts below `2^32`, a condition of the design the host does not check
        { holds := ((seq_len + BLOCK_Q - 1) / BLOCK_Q + kNumSMs - 1) / kNumSMs * ((seq_len_kv + BLOCK_KV - 1) / BLOCK_KV)
                     < 4294967296 },
        { grid := (kNumSMs, 1, 1) },
        { block := (kNumTMAThreads + kNumMathThreads, 1, 1) } ]

      -- the host allocates `logits` with its rows aligned to `BLOCK_Q` before slicing it to `seq_len` rows
      -- (`torch::empty({align(seq_len, block_q), stride_logits})`, csrc/apis/attention.hpp:110–117): the last Q block's
      -- padded rows (`block_q_idx * BLOCK_Q + i ≥ seq_len`, their keys' bounds row `seq_len - 1`'s, `:132`) written there
      -- tolerance: fp8 × fp8 (Hopper QGMMA FDA-13 + E8M13 truncation + ReLU + 64-head weighted sum, DeepGEMM tests/test_attention.py:148;
      -- floor 0.6 covers 64 heads × |weights| ≤ 6 × |scale_k| ≤ 6/448 × 4×QGMMA FDA-13 subnormal floor ≈ 0.5916)
      outputs := [
        { tensor    := state[i, c]
          tolerance := (.scaled (2 / 100) (6 / 10))
          scale     := mqaLogits(input.abs, |old(state)|)[i, c]
          var       := logits
          allocated := ((seq_len + BLOCK_Q - 1) / BLOCK_Q * BLOCK_Q * stride_logits)
          layout    := i * stride_logits + c } ] }

end

end CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits
