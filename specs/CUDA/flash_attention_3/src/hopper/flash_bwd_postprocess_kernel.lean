import Spec

/-!
# `flash_attention_3/src/hopper/flash_bwd_postprocess_kernel.h`

## `FlashAttnBwdPostprocessConvertdQ` (`:23`)

`dQ = softmax_scale * dQaccum`: `dq` from `dq_accum` with `scale_softmax`, and with grouped-query
attention `dk`, `dv` from `dk_accum`, `dv_accum` with `1`; each problem in its rows.
-/

noncomputable section

namespace CUDA.flash_attention_3.src.hopper.flash_bwd_postprocess_kernel

open Spec Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-- Each problem's `seqlen_q b` rows of `dQaccum`. -/
structure FlashAttnBwdPostprocessConvertdQ_In (𝕜 : Type) (B H D : ℕ) (seqlen_q : Fin B → ℕ) where
  dQaccum : (b : Fin B) → Tensor 𝕜 [H, seqlen_q b, D]
  softmax_scale : 𝕜

/-- Each problem's `seqlen_q b` rows of `dQ`: with varlen one tensor of all problems' rows,
`(total_q, h, d)` (`flash_api.cpp:1274`, `:1438`), no row of one problem past its length. -/
structure FlashAttnBwdPostprocessConvertdQ_State (𝕜 : Type) (B H D : ℕ) (seqlen_q : Fin B → ℕ) where
  dq : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D]

section
variable (B H L D : ℕ) (seqlen_q : Fin B → ℕ)

local notation "In" => FlashAttnBwdPostprocessConvertdQ_In 𝕜 B H D seqlen_q
local notation "State" => FlashAttnBwdPostprocessConvertdQ_State 𝕜 B H D seqlen_q

@[kernel "flash::FlashAttnBwdPostprocessConvertdQ"]
def FlashAttnBwdPostprocessConvertdQ_spec : KernelSpec In Unit State where
  -- dQaccum: `Σ_j dS · k / scale` (`FlashAttnBwdSm90`), with `Σ_j P = 1`,
  -- `|dP - D| ≤ 2 · Dv · sigmaRange²`, `|k| ≤ sigmaRange`, `scale ≥ D ** -0.5` and D, Dv ≤ 256;
  -- softmax_scale: `D ** -0.5`, at most 1
  Pre _ (input : In) : Prop :=
    (∀ b h i d, |input.dQaccum b h i d| ≤ 2 * 256 * 16 * sigmaRange * sigmaRange * sigmaRange) ∧
    (0 ≤ input.softmax_scale ∧ input.softmax_scale ≤ 1)
  -- the state after the launch: `dQ` in each problem's rows, all of them (a CTA past a problem's
  -- rows returns, `flash_bwd_postprocess_kernel.h:172`; its last block's rows to the length, `:250`)
  f_machine (_ : State) (input : In) : State :=
    { dq := fun b i h d => input.softmax_scale * input.dQaccum[b, h, i, d] }
  -- `SeqlenInfo` with `cu_seqlens_q` given (varlen) or not; `dQaccum` `(·, h, b)` (varlen `(·, h)`,
  -- problem `b` from `offset_padded`) holds tiles of `kBlockM` rows, each in the order of the WGMMA
  -- accumulators that wrote it (`TiledMmadQ`, a warpgroup per 64 rows of the tile, or per `MmaShapeN`
  -- columns; `dQ` transposed with `dQ_swapAB`), read by 4 values a thread (`R2STiledCopydQaccum`);
  -- the grid `(⌈seqlen_q / kBlockM⌉, h, b)`, CTAs of `MaxThreadsPerBlock` (`:243`); the kernel's own Params
  -- (`flash_bwd_postprocess_kernel.h:124`), filled from the host's (`flash_bwd_launch_template.h:230`)
  -- (`mdQaccum`: the tensor of `ptr_dQaccum`, `shape_dQaccum`, `stride_dQaccum`, `:175`, its buffer the
  -- whole `dq_accum` the host allocates, the padded rows and columns a tile's bulk copy reads too)
  Layout := with (softmax_scale, shape_dQ, ptr_dQ, stride_dQ, cu_seqlens, seqused, ptr_dQaccum, shape_dQaccum,
                  stride_dQaccum, mdQaccum, kBlockM, kHeadDim, MmaShapeN, NumdQWarpGgroups, dQ_swapAB, IsSm90,
                  MaxThreadsPerBlock)
    { inputs := [
        { tensor := input.dQaccum[b, h, i, d]
          var    := mdQaccum
          layout := h * stride_dQaccum[1]
                    + (if cu_seqlens then (cu_seqlens[b] + b * kBlockM) / kBlockM * kBlockM * kHeadDim
                       else b * stride_dQaccum[2])
                    + i / kBlockM * (kBlockM * kHeadDim)
                    + (if dQ_swapAB then d else i % kBlockM) % 64 / 16 * 128
                    + (if dQ_swapAB then d else i % kBlockM) % 8 * 16
                    + (if dQ_swapAB then i % kBlockM else d) % MmaShapeN % 8 / 2 * 4
                    + (if dQ_swapAB then d else i % kBlockM) % 16 / 8 * 2
                    + (if dQ_swapAB then i % kBlockM else d) % MmaShapeN % 2
                    + (if dQ_swapAB then i % kBlockM else d) % MmaShapeN / 8 * 512
                    + ((if dQ_swapAB then d else i % kBlockM) / 64
                       + (if dQ_swapAB then kHeadDim else kBlockM) / 64
                         * ((if dQ_swapAB then i % kBlockM else d) / MmaShapeN))
                      * (kBlockM * kHeadDim / NumdQWarpGgroups) },
        -- sm90's order (an sm80 kernel reads `dQaccum` in its own)
        { holds := IsSm90 = 1 },
        -- `dQ`'s rows stored by 128 bits (`kGmemElemsPerLoad` elements, `flash_bwd_postprocess_kernel.h:86`),
        -- aligned to 16 bytes; `mha_bwd` checks only `dq.stride(-1) == 1` and a head size of a multiple
        -- of 8 (`flash_api.cpp:1434`, `:1349`), not the pointer or the other strides
        { holds := ptr_dQ % 16 = 0 ∧ shape_dQ[1] % 8 = 0 },
        -- a head of some dimension: the tests' head sizes, those compiled, all positive
        -- (hopper/test_flash_attn.py:139)
        { holds := 0 < shape_dQ[1] },
        -- the instance the host runs for heads of `d` with `d` rounded up to its `kHeadDim`
        -- (`run_mha_bwd`, `params.d_rounded == 128`, `flash_api.cpp:1216`)
        { holds := shape_dQ[1] ≤ kHeadDim },
        { holds := stride_dQ[0] % 8 = 0 ∧ stride_dQ[2] % 8 = 0 ∧ stride_dQ[3] % 8 = 0 },
        -- `dQ`'s strides a torch tensor's (`dq_row_stride`, `dq_head_stride`, `dq_batch_stride`), none negative;
        -- `dq_accum` contiguous as the host passes it, one problem's rows after another's where not varlen
        -- (`flash_bwd_launch_template.h:231-235`)
        { holds := 0 ≤ stride_dQ[0] ∧ 0 ≤ stride_dQ[2] ∧ 0 ≤ stride_dQ[3] },
        -- `dq` contiguous: `torch::empty_like(q)` (`flash_api.cpp:1441`) of the tests' `q`, made by
        -- `torch.randn(batch_size, seqlen_q, nheads, d)` (hopper/test_flash_attn.py:193; varlen's `q_unpad`
        -- of rows, :496); `dq_accum`'s heads `dq`'s (`params.h`, `flash_bwd_launch_template.h:232`, `:235`),
        -- its problems `batch_q`, the grid's `params.b` where not varlen, else 1 (`:46`, `:232`, `:244`); `dQ`'s
        -- problems `batch_q` too (`shape_dQ`'s last, `:235`)
        { holds := stride_dQ[2] = shape_dQ[1] ∧ stride_dQ[0] = shape_dQ[2] * shape_dQ[1]
                   ∧ (if cu_seqlens then 1 else stride_dQ[3] = shape_dQ[0] * stride_dQ[0])
                   ∧ shape_dQaccum[1] = shape_dQ[2] ∧ shape_dQaccum[2] = (if cu_seqlens then 1 else B)
                   ∧ shape_dQ[3] = (if cu_seqlens then 1 else B) },
        { holds := stride_dQaccum[1] = shape_dQaccum[0]
                   ∧ stride_dQaccum[2] = (if cu_seqlens then 0 else shape_dQaccum[0] * shape_dQaccum[1]) },
        -- a head's row of `dq_accum`, `shape_dQaccum[0]` floats: the host's `seqlen_q_rounded * d_rounded`
        -- (`flash_bwd_launch_template.h:232`), `seqlen_q` (`shape_dQ[0]`, `:235`; `total_q` where varlen,
        -- `:42`) rounded up to `kBlockM` (`flash_api.cpp:1392`), varlen's `total_q + b * kBlockM` so
        -- rounded (`:1394`, `flash_bwd_launch_template.h:38`, `:44`); `d_rounded` this kernel's `kHeadDim`
        -- (the instance runs where `d_rounded == 128`, `flash_api.cpp:1235`); `dq_accum` so allocated
        -- (`flash_api.cpp:1487`, `:1489`)
        { holds := shape_dQaccum[0] = ((if cu_seqlens then shape_dQ[0] + B * kBlockM else shape_dQ[0]) + kBlockM - 1)
                                      / kBlockM * kBlockM * kHeadDim },
        -- varlen's sequences as the tests make them (`unpad_input`, hopper/padding.py:21-26): `cu_seqlens`
        -- the cumulative lengths from 0, their last the rows of the unpadded `q` (`total_q`, `shape_dQ[0]`);
        -- `seqused` the attention mask's rows of each sequence, within its own (`all_masks =
        -- attention_mask + unused_mask`): each sequence's rows within `q`'s, each used length within its
        -- sequence's
        { holds := ∀ b : Fin B, (if cu_seqlens then cu_seqlens[(b : ℕ) + 1] ≤ shape_dQ[0] else 1) },
        { holds := ∀ b : Fin B, (if cu_seqlens then (if seqused then seqused[b] ≤ cu_seqlens[(b : ℕ) + 1] - cu_seqlens[b]
                                                     else 1) else 1) },
        -- the sequence lengths' arrays the host gives (`B + 1` offsets, `B` lengths, `int const*`: aligned
        -- to an `int`'s 4 bytes, as C++ requires of the pointer and torch of an int32 tensor), within
        -- the address space
        { holds := (if cu_seqlens then cu_seqlens % 4 = 0 ∧ cu_seqlens + (B + 1) ≤ 18446744073709551616 else 1) },
        { holds := (if seqused then seqused % 4 = 0 ∧ seqused + B ≤ 18446744073709551616 else 1) },
        -- the lengths not negative and the offsets from 0 not decreasing: `seqused` the rows each
        -- problem's mask selects, `cu_seqlens` the running sum of all its rows after a 0, given with
        -- `seqused` or not (`unpad_input` returns both, hopper/padding.py:21-26)
        { holds := ∀ b : Fin B, (if cu_seqlens then 0 ≤ cu_seqlens[b] ∧ cu_seqlens[b] ≤ cu_seqlens[(b : ℕ) + 1]
                                 else 1)
                                ∧ (if seqused then 0 ≤ seqused[b] else 1) },
        -- each problem's rows within the `L` the host launches for (`⌈seqlen_q / kBlockM⌉` blocks,
        -- `flash_bwd_launch_template.h:242`): the problem's own (`shape_dQ[0]`, `:42`, `:235`), or
        -- varlen's `max_seqlen_q`, the batch's longest (`unpad_input`, hopper/test_flash_attn.py:768)
        { holds := ∀ b : Fin B, (if seqused then seqused[b]
                                 else if cu_seqlens then cu_seqlens[(b : ℕ) + 1] - cu_seqlens[b]
                                 else shape_dQ[0]) ≤ L },
        -- not varlen, `L` the rows `dQ` has (`shape_dQ[0]`, the same `params.seqlen_q`, `:42`, `:235`)
        { holds := (if cu_seqlens then 1 else L = shape_dQ[0]) },
        -- `L` an `int` on the host (`int const seqlen_q`, the rows or `max_seqlen_q`, `flash_api.cpp:1341`)
        { holds := L < 2147483648 },
        { tensor := input.softmax_scale
          var    := softmax_scale },
        { tensor := seqlen_q[b]
          var    := (if seqused then
                       seqused[b]
                     else if cu_seqlens then
                       cu_seqlens[(b : ℕ) + 1] - cu_seqlens[b]
                     else
                       shape_dQ[0]) },
        { tensor := state.dq[b, i, h, d]
          var    := ptr_dQ
          layout := (if cu_seqlens then cu_seqlens[b] * stride_dQ[0] else b * stride_dQ[3])
                    + i * stride_dQ[0] + h * stride_dQ[2] + d },
        { tensor := H
          var    := shape_dQ[2] },
        { tensor := D
          var    := shape_dQ[1] },
        { grid := ((L + kBlockM - 1) / kBlockM, H, B) },
        { block := (MaxThreadsPerBlock, 1, 1) } ]

      outputs := [
        -- dQ in bf16: no test checks this kernel alone (`hopper/test_flash_attn.py:344` checks dq end to end,
        -- against a PyTorch implementation's own error), so PyTorch's default for bf16 (`torch.testing.assert_close`:
        -- rtol 1.6e-2, atol 1e-5)
        { tensor := state.dq[b, i, h, d]
          tolerance := (.allclose (1 / 100000) (16 / 1000))
          var    := ptr_dQ
          layout := (if cu_seqlens then cu_seqlens[b] * stride_dQ[0] else b * stride_dQ[3])
                    + i * stride_dQ[0] + h * stride_dQ[2] + d } ] }
end

end CUDA.flash_attention_3.src.hopper.flash_bwd_postprocess_kernel
