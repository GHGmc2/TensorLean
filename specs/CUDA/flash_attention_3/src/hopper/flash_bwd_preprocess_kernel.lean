import Spec

/-!
# `flash_attention_3/src/hopper/flash_bwd_preprocess_kernel.h`

## `FlashAttnBwdPreprocess` (`:22`)

`dsoftmax_sum = (dO * O).sum(-1)` and `softmax_lse_log2 = softmax_lse · log₂ e` (`0` for `-∞`), each
problem in its rows; to the end of its last block of `kBlockM` rows (`R` rows, as the host allocates
them) `0` and `+∞`, which make the backward's probabilities of those rows `exp2(s - ∞) = 0`. The
state is `dq_accum`, cleared with `Clear_dQaccum`, and the deterministic backward's semaphores
(`dq_semaphore`, one a block of `kBlockM` rows, head and problem), set to 0 for it where given.
-/

noncomputable section

namespace CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

structure FlashAttnBwdPreprocess_In (𝕜 : Type) (B H Dv Lq : ℕ) where
  o : Tensor 𝕜 [B, Lq, H, Dv]
  /-- `do` -/
  dout : Tensor 𝕜 [B, Lq, H, Dv]
  softmax_lse : Tensor (WithBot 𝕜) [B, H, Lq]
  seqlen_q : Tensor ℕ [B]
  Clear_dQaccum : Bool

/-- `dq_accum`, `dsoftmax_sum` and `softmax_lse_log2` of `R` rows a head (the queries' rows rounded up
to whole blocks, `flash_api.cpp:1479`, `:1487`), the last `+∞` past a problem's rows; `dq_semaphore`,
of `NM` blocks of rows, where the backward is deterministic. -/
structure FlashAttnBwdPreprocess_State (𝕜 : Type) (B H D Lq R NM : ℕ) where
  dq_accum : Tensor 𝕜 [B, H, R, D]
  dsoftmax_sum : Tensor 𝕜 [B, H, R]
  softmax_lse_log2 : Tensor (WithTop 𝕜) [B, H, R]
  dq_semaphore : Option (Tensor ℤ [NM, B, H])

section
variable (B H D Dv Lq R NM : ℕ)

local notation "In" => FlashAttnBwdPreprocess_In 𝕜 B H Dv Lq
local notation "State" => FlashAttnBwdPreprocess_State 𝕜 B H D Lq R NM

@[kernel "flash::FlashAttnBwdPreprocess"]
def FlashAttnBwdPreprocess_spec : KernelSpec In Unit State where
  -- o: the forward's output, a convex combination of `v`'s rows (`FlashAttnFwdSm90`); dout:
  -- `torch.randn_like` (flash-attention hopper/test_flash_attn.py:295); softmax_lse: the forward's
  -- logsumexp, its finite values within the scores' `sqrt(D) · sigmaRange²` (`|q|, |k| ≤ sigmaRange`,
  -- `softmax_scale = D ** -0.5`, D ≤ 256: `COMPILED_HDIMS`, :49) plus `log(seqlen_k) < 9`
  -- (seqlen_k ≤ 4224, :163), as FlashAttention 4's preprocess states it
  Pre _ (input : In) : Prop :=
    (∀ b i h e, |input.o b i h e| ≤ sigmaRange) ∧
    (∀ b i h e, |input.dout b i h e| ≤ sigmaRange) ∧
    ∀ b h i (x : 𝕜), input.softmax_lse b h i = x →
      -(16 * sigmaRange * sigmaRange) ≤ x ∧ x ≤ 16 * sigmaRange * sigmaRange + 9
  -- the state after the launch: `dq_accum`, cleared with `Clear_dQaccum`, in each problem's rows
  -- `softmax_d` and the log-sum-exp in base 2, past them `0` and `+∞` (the kernel's `dP_sum` of the
  -- rows past the problem's 0 and `lse` `INFINITY`, `flash_bwd_preprocess_kernel.h:167`, `:220`,
  -- `:228`), and the semaphores 0
  f_machine (state : State) (input : In) : State :=
    let { o, dout, softmax_lse, seqlen_q, Clear_dQaccum } := input
    { dq_semaphore := state.dq_semaphore.map fun _ => 0
      dq_accum := if Clear_dQaccum then 0 else state.dq_accum
      dsoftmax_sum := fun b h i =>
        if hi : (i : ℕ) < seqlen_q[b] ∧ (i : ℕ) < Lq then
          ∑ e, dout[b, ⟨(i : ℕ), hi.2⟩, h, e] * o[b, ⟨(i : ℕ), hi.2⟩, h, e]
        else 0
      softmax_lse_log2 := fun b h i =>
        if hi : (i : ℕ) < seqlen_q[b] ∧ (i : ℕ) < Lq then
          (((Tensor.nan_to_num(softmax_lse, neginf := 0) : Tensor 𝕜 [B, H, Lq])[b, h, ⟨(i : ℕ), hi.2⟩]
            / (log 2 : 𝕜) : 𝕜) : WithTop 𝕜)
        else ⊤ }
  -- `SeqlenInfo` with `cu_seqlens_q` given (varlen) or not, with it each problem's rows of
  -- `softmax_d` and the log-sum-exp in base 2 at `offset_padded` (rounded with the tile's
  -- `kBlockM`); `Clear_dQaccum` is the template's; the kernel's own Params
  -- (`flash_bwd_preprocess_kernel.h:93`), filled from the host's (`flash_bwd_launch_template.h:51`);
  -- a varlen problem's rows of `dPsum` and `LSE_log2` start at its first row padded by `kBlockM` per
  -- problem before it; `dq_accum` `(R · kHeadDim, h, b)`, `R` the rows rounded up to whole blocks
  -- (`flash_api.cpp:1392`), cleared a block of `kBlockM` rows at a time: all zeros, its rows in any
  -- order within a block, row-major here; `dq_semaphore[h + b · H + m · H · B]` (`:245`)
  Layout := with (ptr_O, shape_O, stride_O, ptr_dO, stride_dO, ptr_dPsum, stride_dPsum, ptr_LSE,
                  stride_LSE, ptr_LSE_log2, stride_LSE_log2, cu_seqlens, seqused, kBlockM, kHeadDim,
                  ptr_dQaccum, shape_dQaccum, stride_dQaccum, num_batch, dq_semaphore, Clear_dQaccum,
                  Varlen, MaxThreadsPerBlock)
    { inputs := [
        { tensor := input.o[b, i, h, e]
          var    := ptr_O
          layout := (if cu_seqlens then cu_seqlens[b] * stride_O[0] else b * stride_O[3])
                    + i * stride_O[0] + h * stride_O[2] + e },
        { tensor := input.dout[b, i, h, e]
          var    := ptr_dO
          layout := (if cu_seqlens then cu_seqlens[b] * stride_dO[0] else b * stride_dO[3])
                    + i * stride_dO[0] + h * stride_dO[2] + e },
        { tensor := input.softmax_lse[b, h, i]
          var    := ptr_LSE
          layout := (if cu_seqlens then cu_seqlens[b] + i else i)
                    + h * stride_LSE[1] + b * stride_LSE[2] },
        { tensor := input.seqlen_q[b]
          var    := (if seqused then
                       seqused[b]
                     else if cu_seqlens then
                       cu_seqlens[(b : ℕ) + 1] - cu_seqlens[b]
                     else
                       shape_O[0]) },
        { tensor := state.dsoftmax_sum[b, h, i]
          var    := ptr_dPsum
          layout := (if cu_seqlens then (cu_seqlens[b] + b * kBlockM) / kBlockM * kBlockM + i else i)
                    + h * stride_dPsum[1] + b * stride_dPsum[2] },
        { tensor := state.softmax_lse_log2[b, h, i]
          var    := ptr_LSE_log2
          layout := (if cu_seqlens then (cu_seqlens[b] + b * kBlockM) / kBlockM * kBlockM + i else i)
                    + h * stride_LSE_log2[1] + b * stride_LSE_log2[2] },
        { tensor := state.dq_accum[b, h, i, d]
          var    := ptr_dQaccum
          layout := h * stride_dQaccum[1] + b * stride_dQaccum[2] + i * kHeadDim + d },
        { tensor := state.dq_semaphore.entries[m, b, h]
          var    := dq_semaphore
          layout := h + b * shape_O[2] + m * shape_O[2] * num_batch },
        -- the semaphores fewer than `2^31`: the kernel indexes them with an `int`
        -- (`bidh + bidb * num_head + m_block * num_head * num_batch`, `:245`) over the `NM × B × H` the host
        -- allocates (`flash_api.cpp:1536`); past it the index wraps (`q` then over `2^45` bytes)
        { holds := (if dq_semaphore then NM * B * H < 2147483648 else 1) },
        { tensor := state.dq_semaphore.isSome
          var    := (if dq_semaphore then 1 else 0) },
        { tensor := input.Clear_dQaccum
          var    := Clear_dQaccum },
        -- one problem's rows a launch (varlen's accumulators, one buffer for all problems, not
        -- written); not varlen, the host gives no sequence lengths (`flash_api.cpp`)
        { holds := Varlen = 0 ∧ cu_seqlens = 0 ∧ seqused = 0 },
        -- rows aligned to 16 bytes, as the kernel's 128-bit copies of `O` and `dO` need
        -- (`kGmemElemsPerLoad` elements, `flash_bwd_preprocess_kernel.h:38`); `mha_bwd` checks only a
        -- contiguous last dimension and a head size of a multiple of 8 (`flash_api.cpp:1311`,
        -- `:1349`), not the pointers or the other strides (a view a few elements in faults on a
        -- misaligned address)
        { holds := ptr_O % 16 = 0 ∧ ptr_dO % 16 = 0 ∧ shape_O[1] % 8 = 0 },
        -- a head of some dimension: the tests' head sizes, those compiled, all positive
        -- (hopper/test_flash_attn.py:139)
        { holds := 0 < shape_O[1] },
        -- the instance the host runs for heads of `d` and `dv` with `max(d, dv)` rounded up to its
        -- `kHeadDim` (`mha_bwd`, `round_up_headdim(std::max(head_size, head_size_v))`,
        -- `flash_api.cpp:1368`; `run_mha_bwd`, `params.d_rounded == 128`, `:1235`), `out` of `dv`
        -- columns (`:1399`)
        { holds := shape_O[1] ≤ kHeadDim },
        { holds := stride_O[0] % 8 = 0 ∧ stride_O[2] % 8 = 0 ∧ stride_O[3] % 8 = 0 ∧
                   stride_dO[0] % 8 = 0 ∧ stride_dO[2] % 8 = 0 ∧ stride_dO[3] % 8 = 0 },
        -- `dq_accum` cleared by 128 bits: a fresh allocation (`torch::empty`, `flash_api.cpp:1487`,
        -- aligned as CUDA's allocator aligns, to 256 bytes), its strides the host's, contiguous
        -- (`flash_bwd_launch_template.h:66`, not varlen)
        { holds := ptr_dQaccum % 16 = 0 ∧ stride_dQaccum[1] = shape_dQaccum[0] ∧
                   stride_dQaccum[2] = shape_dQaccum[0] * shape_dQaccum[1] },
        { tensor := B
          var    := num_batch },
        { tensor := H
          var    := shape_O[2] },
        { tensor := Dv
          var    := shape_O[1] },
        { tensor := D
          var    := kHeadDim },
        { tensor := Lq
          var    := shape_O[0] },
        { tensor := R
          var    := (shape_dQaccum[0] / kHeadDim) },
        { tensor := NM
          var    := ((shape_O[0] + kBlockM - 1) / kBlockM) },
        -- `dq_accum` of the rows rounded up to whole blocks, a head and problem each
        { holds := shape_dQaccum[0] = (shape_O[0] + kBlockM - 1) / kBlockM * kBlockM * kHeadDim
                   ∧ shape_dQaccum[1] = shape_O[2] ∧ shape_dQaccum[2] = num_batch
                   ∧ shape_O[3] = num_batch },
        -- a block of rows, a head and a problem each (`flash_bwd_launch_template.h:73`)
        { grid := ((shape_O[0] + kBlockM - 1) / kBlockM, shape_O[2], num_batch) },
        { block := (MaxThreadsPerBlock, 1, 1) } ]

      outputs := [
        -- dPsum and LSE·log2: the backward kernel's inputs, no test checks them (`hopper/test_flash_attn.py:317`,
        -- commented out): intermediate results, their errors that kernel's input errors
        { tensor := state.dsoftmax_sum[b, h, i]
          tolerance := .intermediate
          var    := ptr_dPsum
          layout := (if cu_seqlens then (cu_seqlens[b] + b * kBlockM) / kBlockM * kBlockM + i else i)
                    + h * stride_dPsum[1] + b * stride_dPsum[2] },
        { tensor := state.softmax_lse_log2[b, h, i]
          tolerance := .intermediate
          var    := ptr_LSE_log2
          layout := (if cu_seqlens then (cu_seqlens[b] + b * kBlockM) / kBlockM * kBlockM + i else i)
                    + h * stride_LSE_log2[1] + b * stride_LSE_log2[2] },
        { tensor := state.dq_accum[b, h, i, d]
          var    := ptr_dQaccum
          layout := h * stride_dQaccum[1] + b * stride_dQaccum[2] + i * kHeadDim + d },
        { tensor := state.dq_semaphore.entries[m, b, h]
          var    := dq_semaphore
          layout := h + b * shape_O[2] + m * shape_O[2] * num_batch } ] }
end

end CUDA.flash_attention_3.src.hopper.flash_bwd_preprocess_kernel
