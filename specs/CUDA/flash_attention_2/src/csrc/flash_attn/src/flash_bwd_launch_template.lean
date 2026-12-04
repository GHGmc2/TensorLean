import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash

/-!
# `flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.h`

The kernels `run_flash_bwd` launches, for each problem `b` of the batch in PyTorch terms (`S` the
scores, `visible` as in `flash`):

```
P  = exp(S - lse[..., None]).masked_fill(~visible, 0)
D  = (dO * O).sum(-1)                         # dsoftmax_sum
dS = P * (dO @ v.mT - D[..., None]) * dscores   # the gradient of q @ k.mT
dQ, dK, dV = dS @ k, dS.mT @ q, P.mT @ dO     # per query head
```

`dq_accum` holds `dQ / c`, scaled by `c` at the end (`c = cap` under softcapping, else `scale`).
-/

noncomputable section

namespace CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template

open Spec flash Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-! ## `dq_accum`'s order

Each CTA's tile of `kBlockM` rows and `kHeadDim` columns of `dq_accum` holds its `acc_dq`, the
accumulator of `TiledMmadQ` (`kernel_traits.h:205`), in the order of the
`GmemTiledCopydQaccumAtomicAdd` partition (`:336`): thread `t`'s register `r` at that copy's `r`-th
place of `t` (`flash_bwd_kernel.h:678`, `flash_bwd_preprocess_kernel.h:246`). Element `(m, n)` of
the tile is register `v + 4 mi + 4 Mr ni` of thread `lane + 32 w`: its `m16n8` atom's value
`v = n % 2 + 2 (m / 8 % 2)` at lane `4 (m % 8) + n / 2 % 4`, its warp `w` of the `AtomLayoutMdQ ×
kNWarps / AtomLayoutMdQ` warps, its tile `(mi, ni)` of `Mr × ·` (`Mr = kBlockM / (16 AtomLayoutMdQ)`);
the copy's threads `8 × 32` (`kNWarps = 8`) put it at row `w + 8 (r % (kBlockM / 8))` and column
`lane + 32 (r / (kBlockM / 8))`. With `AtomLayoutMdQ = 2`, `r % (kBlockM / 8) = v + 4 mi` and
`r / (kBlockM / 8) = ni`: each digit of `m` and `n` at a place of its own, below. -/

/-- Row `i`, column `d` of a problem's `dq_accum` (`AtomLayoutMdQ = 2`, `kNWarps = 8`): the row of
its place, in its tile of `BM` rows: the warp `m / 16 % 2 + 2 (n / 8 % 4)`, then `8 v + 32 mi`. -/
abbrev dqAccumRow (BM AM NW i d : Layout.Expr) : Layout.Expr :=
  i / BM * BM + i % BM / 16 % AM + AM * (d / 8 % (NW / AM)) + 8 * (d % 2) + 16 * (i % BM / 8 % 2)
    + 32 * (i % BM / (16 * AM))

/-- Row `i`, column `d` of a problem's `dq_accum` (`AtomLayoutMdQ = 2`, `kNWarps = 8`): the column
of its place: the lane `4 (m % 8) + n / 2 % 4`, then `32 ni`. -/
abbrev dqAccumCol (BM AM NW i d : Layout.Expr) : Layout.Expr :=
  4 * (i % BM % 8) + d / 2 % 4 + 32 * (d / (8 * (NW / AM)))

/-! ## `flash_bwd_dot_do_o_kernel` (`:51`)

`softmax_d = (dO * O).sum(-1)` of each problem. The state is `dq_accum`, cleared with
`Clear_dQaccum`. -/

structure flash_bwd_dot_do_o_kernel_In (𝕜 : Type) (B H D : ℕ) (seqlen_q : Fin B → ℕ) where
  o : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D]
  /-- `do` -/
  dout : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D]
  Clear_dQaccum : Bool

structure flash_bwd_dot_do_o_kernel_Out (𝕜 : Type) (B H : ℕ) (seqlen_q : Fin B → ℕ) where
  dsoftmax_sum : (b : Fin B) → Tensor 𝕜 [H, seqlen_q b]

section
variable (B H D : ℕ) (seqlen_q : Fin B → ℕ)

local notation "In" => flash_bwd_dot_do_o_kernel_In 𝕜 B H D seqlen_q
local notation "Out" => flash_bwd_dot_do_o_kernel_Out 𝕜 B H seqlen_q
set_option quotPrecheck false in
local notation "State" => (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D]

@[kernel "flash::flash_bwd_dot_do_o_kernel"]
def flash_bwd_dot_do_o_kernel_spec (clear : Bool) : KernelSpec In Out State where
  -- o: the forward's output, a convex combination of `v`'s rows (`flash_fwd_kernel`); dout:
  -- `torch.randn_like` (flash-attention tests/test_flash_attn.py:1071)
  Pre _ (input : In) : Prop :=
    (∀ b i h d, |input.o b i h d| ≤ sigmaRange) ∧
    ∀ b i h d, |input.dout b i h d| ≤ sigmaRange
  -- the state after the launch: `dq_accum`, each problem's rows cleared with `Clear_dQaccum` (the
  -- kernel clears the rest of a problem's last tile too, inside the 128 rows after it)
  f_machine (state : State) (input : In) : State := fun b i h d =>
    if input.Clear_dQaccum then 0 else state[b, i, h, d]
  -- the outputs: `softmax_d`
  f_math (_ : State) (input : In) : Out :=
    { dsoftmax_sum := fun b h i => ∑ d, input.dout[b, i, h, d] * input.o[b, i, h, d] }
  -- `BlockInfo` with `cu_seqlens_q` given (varlen) or not; with it each problem's rows of
  -- `dq_accum` and `softmax_d` after `128 * b` padding rows; `Clear_dQaccum` is the template's.
  -- The other fields as `mha_bwd` and `mha_varlen_bwd` set them (`flash_api.cpp`): the LSE (and
  -- `softmax_d`) unpadded with `cu_seqlens_q` given (`:969`, `:1201`), `total_q` its rows then
  -- (`:1203`); no dropout; launched on `(cdiv(seqlen_q, kBlockM), b, h)`
  -- (`flash_bwd_launch_template.h:75`, `:85`) in CTAs of `kNThreads = kNWarps * 32` threads
  -- (`kernel_traits.h:180`)
  -- By `Clear_dQaccum` (the template's, `clear`): where the kernel clears `dq_accum` it is an output; where
  -- it does not, the kernel writes none of it, so it is no output and its cells are the launch's (the frame).
  Layout := match clear with
    | true => with (params, Kernel_traits, Clear_dQaccum)
      { inputs := [
          { tensor := input.o[b, i, h, d]
            var    := params.o_ptr
            layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.o_row_stride
                       else b * params.o_batch_stride)
                      + i * params.o_row_stride + h * params.o_head_stride + d },
          { tensor := input.dout[b, i, h, d]
            var    := params.do_ptr
            layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.do_row_stride
                       else b * params.do_batch_stride)
                      + i * params.do_row_stride + h * params.do_head_stride + d },
          { tensor := seqlen_q[b]
            var    := (if params.cu_seqlens_q then
                         params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b]
                       else params.seqlen_q) },
          { tensor := input.Clear_dQaccum
            var    := Clear_dQaccum },
          -- the case of the layout: `dq_accum` an output where the kernel clears it
          { tensor := clear
            var    := Clear_dQaccum },
          { tensor := B
            var    := params.b },
          { tensor := H
            var    := params.h },
          { tensor := D
            var    := params.d },
          -- varlen: `cu_seqlens_q` the lengths' prefix sums from 0 (`flash_attn_interface.py:1435`;
          -- its values not checked by `mha_varlen_bwd`), as `flash_fwd_kernel_spec`'s: a batch's first
          -- row not negative, the sums not decreasing and within `total_q`; `seqlen_q` the batch's
          -- longest
          { tensor := (fun (_ : Fin B) => true)[b]
            var    := (if params.cu_seqlens_q then
                         (if 0 ≤ params.cu_seqlens_q[b] ∧
                             params.cu_seqlens_q[b] ≤ params.cu_seqlens_q[(b : ℕ) + 1] ∧
                             params.cu_seqlens_q[(b : ℕ) + 1] ≤ params.total_q ∧
                             params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b] ≤ params.seqlen_q
                          then 1 else 0)
                       else 1) },
          { holds := params.d_rounded = (if params.d ≤ 128 then (params.d + 31) / 32 * 32
                                         else (params.d + 63) / 64 * 64) },
          { holds := params.seqlen_q_rounded = (params.seqlen_q + 127) / 128 * 128 },
          { holds := params.unpadded_lse = (if params.cu_seqlens_q then 1 else 0) },
          { holds := (if params.cu_seqlens_q then params.cu_seqlens_q[params.b] ≤ params.total_q
                      else 1) },
          -- the index array the views read in the address space, as the tensor the host checks the
          -- shape of is: `cu_seqlens_q` (`B + 1`, `flash_api.cpp:1105`), as `flash_fwd_kernel_spec`'s
          { holds := (if params.cu_seqlens_q then params.cu_seqlens_q + (params.b + 1) ≤ 18446744073709551616 else 1) },
          -- rows aligned to 16 bytes, as the kernel's 128-bit copies of dO and O and its clears of
          -- `dq_accum` need, as `flash_fwd_kernel_spec`'s; `mha_bwd` checks only a contiguous last
          -- dimension and a head size of a multiple of 8 (`flash_api.cpp:855`, `:856`, `:867`), not the
          -- pointers or the other strides; `dq_accum` is the host's own allocation (`:926`)
          { holds := params.o_ptr % 16 = 0 ∧ params.do_ptr % 16 = 0 ∧ params.dq_accum_ptr % 16 = 0 },
          -- `dq_accum`, the host's own allocation, in the address space (its count `allocated`'s), as
          -- `BuffersPlaced` has every input's buffer and `flash_bwd_convert_dq_kernel_spec`'s hold has it
          { holds := as(params.dq_accum_ptr, f32)
                       + (if params.cu_seqlens_q then params.total_q + 128 * params.b
                          else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded
                     ≤ 18446744073709551616 },
          { holds := params.o_batch_stride % 8 = 0 ∧ params.o_row_stride % 8 = 0 ∧
                     params.o_head_stride % 8 = 0 ∧ params.do_batch_stride % 8 = 0 ∧
                     params.do_row_stride % 8 = 0 ∧ params.do_head_stride % 8 = 0 },
          -- the strides PyTorch strides, not negative (`flash_api.cpp:90`, `:97`, `:232`, `:245`; a
          -- varlen batch's 0)
          { holds := 0 ≤ params.o_batch_stride ∧ 0 ≤ params.o_row_stride ∧ 0 ≤ params.o_head_stride ∧
                     0 ≤ params.do_batch_stride ∧ 0 ≤ params.do_row_stride ∧ 0 ≤ params.do_head_stride },
          -- no dropout (not specified): the kept fraction `1`
          { tensor := (1 : 𝕜)
            var    := params.p_dropout },
          { grid := ((params.seqlen_q + Kernel_traits.kBlockM - 1) / Kernel_traits.kBlockM, params.b,
                     params.h) },
          -- `dq_accum`'s order as `dqAccumRow` reads it
          { holds := Kernel_traits.AtomLayoutMdQ = 2 ∧ Kernel_traits.kNWarps = 8 },
          -- the kernel of the least head dimension not below `params.d` (`HEADDIM_SWITCH`,
          -- `flash_api.cpp:792`, `static_switch.h:90`), a multiple of 8 (`mha_bwd`'s and
          -- `mha_varlen_bwd`'s check, `flash_api.cpp:867`, `:1087`)
          { holds := params.d ≤ Kernel_traits.kHeadDim ∧ params.d % 8 = 0 ∧
                     (if Kernel_traits.kHeadDim ≤ 32 then 0 ≤ params.d
                      else if Kernel_traits.kHeadDim ≤ 128 then Kernel_traits.kHeadDim < params.d + 32
                      else Kernel_traits.kHeadDim < params.d + 64) },
          { block := (Kernel_traits.kNWarps * 32, 1, 1) },
          { tensor := state[b, i, h, d]
            var    := params.dq_accum_ptr
            allocated := ((if params.cu_seqlens_q then params.total_q + 128 * params.b else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded)
            layout := ((if params.cu_seqlens_q then params.cu_seqlens_q[b] + 128 * b
                        else b * params.seqlen_q_rounded)
                       + dqAccumRow Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d)
                      * (params.h * params.d_rounded) + h * params.d_rounded
                      + dqAccumCol Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d } ]

        -- `softmax_d` an intermediate result the backward kernel reads, no test checks it
        outputs := [
          { tensor := output.dsoftmax_sum[b, h, i]
            tolerance := .intermediate
            var    := params.dsoftmax_sum
            allocated := (if params.cu_seqlens_q then params.h * (params.total_q + 128 * params.b) else params.b * params.h * params.seqlen_q_rounded)
            layout := if params.unpadded_lse then
                        h * (params.total_q + 128 * params.b) + 128 * b + i
                        + (if params.cu_seqlens_q then params.cu_seqlens_q[b]
                           else b * params.seqlen_q_rounded)
                      else (b * params.h + h) * params.seqlen_q_rounded + i },
          { tensor := state[b, i, h, d]
            var    := params.dq_accum_ptr
            allocated := ((if params.cu_seqlens_q then params.total_q + 128 * params.b else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded)
            layout := ((if params.cu_seqlens_q then params.cu_seqlens_q[b] + 128 * b
                        else b * params.seqlen_q_rounded)
                       + dqAccumRow Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d)
                      * (params.h * params.d_rounded) + h * params.d_rounded
                      + dqAccumCol Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d } ] }
    | false => with (params, Kernel_traits, Clear_dQaccum)
      { inputs := [
          { tensor := input.o[b, i, h, d]
            var    := params.o_ptr
            layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.o_row_stride
                       else b * params.o_batch_stride)
                      + i * params.o_row_stride + h * params.o_head_stride + d },
          { tensor := input.dout[b, i, h, d]
            var    := params.do_ptr
            layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.do_row_stride
                       else b * params.do_batch_stride)
                      + i * params.do_row_stride + h * params.do_head_stride + d },
          { tensor := seqlen_q[b]
            var    := (if params.cu_seqlens_q then
                         params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b]
                       else params.seqlen_q) },
          { tensor := input.Clear_dQaccum
            var    := Clear_dQaccum },
          -- the case of the layout: `dq_accum` an output where the kernel clears it
          { tensor := clear
            var    := Clear_dQaccum },
          { tensor := B
            var    := params.b },
          { tensor := H
            var    := params.h },
          { tensor := D
            var    := params.d },
          -- varlen: `cu_seqlens_q` the lengths' prefix sums from 0 (`flash_attn_interface.py:1435`;
          -- its values not checked by `mha_varlen_bwd`), as `flash_fwd_kernel_spec`'s: a batch's first
          -- row not negative, the sums not decreasing and within `total_q`; `seqlen_q` the batch's
          -- longest
          { tensor := (fun (_ : Fin B) => true)[b]
            var    := (if params.cu_seqlens_q then
                         (if 0 ≤ params.cu_seqlens_q[b] ∧
                             params.cu_seqlens_q[b] ≤ params.cu_seqlens_q[(b : ℕ) + 1] ∧
                             params.cu_seqlens_q[(b : ℕ) + 1] ≤ params.total_q ∧
                             params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b] ≤ params.seqlen_q
                          then 1 else 0)
                       else 1) },
          { holds := params.d_rounded = (if params.d ≤ 128 then (params.d + 31) / 32 * 32
                                         else (params.d + 63) / 64 * 64) },
          { holds := params.seqlen_q_rounded = (params.seqlen_q + 127) / 128 * 128 },
          { holds := params.unpadded_lse = (if params.cu_seqlens_q then 1 else 0) },
          { holds := (if params.cu_seqlens_q then params.cu_seqlens_q[params.b] ≤ params.total_q
                      else 1) },
          -- the index array the views read in the address space, as the tensor the host checks the
          -- shape of is: `cu_seqlens_q` (`B + 1`, `flash_api.cpp:1105`), as `flash_fwd_kernel_spec`'s
          { holds := (if params.cu_seqlens_q then params.cu_seqlens_q + (params.b + 1) ≤ 18446744073709551616 else 1) },
          -- rows aligned to 16 bytes, as the kernel's 128-bit copies of dO and O and its clears of
          -- `dq_accum` need, as `flash_fwd_kernel_spec`'s; `mha_bwd` checks only a contiguous last
          -- dimension and a head size of a multiple of 8 (`flash_api.cpp:855`, `:856`, `:867`), not the
          -- pointers or the other strides; `dq_accum` is the host's own allocation (`:926`)
          { holds := params.o_ptr % 16 = 0 ∧ params.do_ptr % 16 = 0 ∧ params.dq_accum_ptr % 16 = 0 },
          -- `dq_accum`, the host's own allocation, in the address space (its count `allocated`'s), as
          -- `BuffersPlaced` has every input's buffer and `flash_bwd_convert_dq_kernel_spec`'s hold has it
          { holds := as(params.dq_accum_ptr, f32)
                       + (if params.cu_seqlens_q then params.total_q + 128 * params.b
                          else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded
                     ≤ 18446744073709551616 },
          { holds := params.o_batch_stride % 8 = 0 ∧ params.o_row_stride % 8 = 0 ∧
                     params.o_head_stride % 8 = 0 ∧ params.do_batch_stride % 8 = 0 ∧
                     params.do_row_stride % 8 = 0 ∧ params.do_head_stride % 8 = 0 },
          -- the strides PyTorch strides, not negative (`flash_api.cpp:90`, `:97`, `:232`, `:245`; a
          -- varlen batch's 0)
          { holds := 0 ≤ params.o_batch_stride ∧ 0 ≤ params.o_row_stride ∧ 0 ≤ params.o_head_stride ∧
                     0 ≤ params.do_batch_stride ∧ 0 ≤ params.do_row_stride ∧ 0 ≤ params.do_head_stride },
          -- no dropout (not specified): the kept fraction `1`
          { tensor := (1 : 𝕜)
            var    := params.p_dropout },
          { grid := ((params.seqlen_q + Kernel_traits.kBlockM - 1) / Kernel_traits.kBlockM, params.b,
                     params.h) },
          -- `dq_accum`'s order as `dqAccumRow` reads it
          { holds := Kernel_traits.AtomLayoutMdQ = 2 ∧ Kernel_traits.kNWarps = 8 },
          -- the kernel of the least head dimension not below `params.d` (`HEADDIM_SWITCH`,
          -- `flash_api.cpp:792`, `static_switch.h:90`), a multiple of 8 (`mha_bwd`'s and
          -- `mha_varlen_bwd`'s check, `flash_api.cpp:867`, `:1087`)
          { holds := params.d ≤ Kernel_traits.kHeadDim ∧ params.d % 8 = 0 ∧
                     (if Kernel_traits.kHeadDim ≤ 32 then 0 ≤ params.d
                      else if Kernel_traits.kHeadDim ≤ 128 then Kernel_traits.kHeadDim < params.d + 32
                      else Kernel_traits.kHeadDim < params.d + 64) },
          { block := (Kernel_traits.kNWarps * 32, 1, 1) },
          { tensor := state[b, i, h, d]
            var    := params.dq_accum_ptr
            allocated := ((if params.cu_seqlens_q then params.total_q + 128 * params.b else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded)
            layout := ((if params.cu_seqlens_q then params.cu_seqlens_q[b] + 128 * b
                        else b * params.seqlen_q_rounded)
                       + dqAccumRow Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d)
                      * (params.h * params.d_rounded) + h * params.d_rounded
                      + dqAccumCol Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d } ]

        -- `softmax_d` an intermediate result the backward kernel reads, no test checks it
        outputs := [
          { tensor := output.dsoftmax_sum[b, h, i]
            tolerance := .intermediate
            var    := params.dsoftmax_sum
            allocated := (if params.cu_seqlens_q then params.h * (params.total_q + 128 * params.b) else params.b * params.h * params.seqlen_q_rounded)
            layout := if params.unpadded_lse then
                        h * (params.total_q + 128 * params.b) + 128 * b + i
                        + (if params.cu_seqlens_q then params.cu_seqlens_q[b]
                           else b * params.seqlen_q_rounded)
                      else (b * params.h + h) * params.seqlen_q_rounded + i } ] }

end

/-! ## `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` (`:42`)

`dq_accum[s] += dS.masked_fill(~in_split, 0) @ k / c` for each split `s` of the keys,
`dk = dS.mT @ q` and `dv = P.mT @ dO` per query head, each problem in its rows. -/

structure flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In (𝕜 : Type) (B Hk G D Lk Nsplit : ℕ)
    (seqlen_q seqlen_k : Fin B → ℕ) extends BatchAttn 𝕜 B Hk G D seqlen_q seqlen_k where
  /-- `do` -/
  dout : (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D]
  softmax_lse : (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b]
  dsoftmax_sum : (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b]
  /-- the split of `dq_accum` that key `j` adds to -/
  keySplit : Tensor (Fin Nsplit) [Lk]

structure flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_Out (𝕜 : Type) (B H D : ℕ)
    (seqlen_k : Fin B → ℕ) where
  dk : (b : Fin B) → Tensor 𝕜 [seqlen_k b, H, D]
  dv : (b : Fin B) → Tensor 𝕜 [seqlen_k b, H, D]

section
variable (B Hk G D Lk : ℕ) (Nsplit : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)

local notation "In" =>
  flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In 𝕜 B Hk G D Lk Nsplit seqlen_q seqlen_k
local notation "Out" => flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_Out 𝕜 B (Hk * G) D seqlen_k
set_option quotPrecheck false in
local notation "State" => Fin Nsplit → (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D]

/-- Problem `b`'s `dO`, `P` and `dS`. -/
def flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In.PdS {B Hk G D Lk Nsplit : ℕ}
    {seqlen_q seqlen_k : Fin B → ℕ}
    (input : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In 𝕜 B Hk G D Lk Nsplit seqlen_q seqlen_k)
    (b : Fin B) : Tensor 𝕜 [Hk * G, seqlen_q b, D] × Tensor 𝕜 [Hk * G, seqlen_q b, seqlen_k b] ×
      Tensor 𝕜 [Hk * G, seqlen_q b, seqlen_k b] :=
  let attn := input.problem b
  let dO : Tensor 𝕜 [Hk * G, seqlen_q b, D] := fun h i d => input.dout[b, i, h, d]
  let v := Tensor.repeat_interleave(attn.v, G)
  let P := Tensor.masked_fill(exp(scores(attn) - Tensor.bcast(input.softmax_lse b)),
    ~visible(attn), 0)
  (dO, P, P * (dO @ vᵀ - Tensor.bcast(input.dsoftmax_sum b)) * dscores(attn))

/-- `PdS` with each value by its magnitude (`lean/ErrorBound/Magnitude.design.md`): `|dO|`, `P` (`P ≥ 0`), and `dS`'s
difference a sum, `P · (|dO| @ |v|ᵀ + |dsoftmax_sum|) · |dscores|`, as FA3's `gradsScale`: what the gradients' `scaled`
tolerances' scales are built of, which cancellation does not shrink. -/
def flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In.PdSScale {B Hk G D Lk Nsplit : ℕ}
    {seqlen_q seqlen_k : Fin B → ℕ}
    (input : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In 𝕜 B Hk G D Lk Nsplit seqlen_q seqlen_k)
    (b : Fin B) : Tensor 𝕜 [Hk * G, seqlen_q b, D] × Tensor 𝕜 [Hk * G, seqlen_q b, seqlen_k b] ×
      Tensor 𝕜 [Hk * G, seqlen_q b, seqlen_k b] :=
  let attn := input.problem b
  let dO : Tensor 𝕜 [Hk * G, seqlen_q b, D] := fun h i d => |input.dout[b, i, h, d]|
  let v := Tensor.repeat_interleave(attn.v, G)
  let P := Tensor.masked_fill(exp(scores(attn) - Tensor.bcast(input.softmax_lse b)),
    ~visible(attn), 0)
  (dO, P, P * (dO @ |v|ᵀ + Tensor.bcast(|input.dsoftmax_sum b|)) * |dscores(attn)|)

/-- The magnitudes `dq_accum` is stored to after the launch (`PdSScale`): its value at the launch's, plus each split's
`|dS| @ |k| / |c|` (`f_machine`'s `dq`, each value by its magnitude); its `scaled` tolerance's scale, indexed as the
state. -/
def flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In.dqScale {B Hk G D Lk Nsplit : ℕ}
    {seqlen_q seqlen_k : Fin B → ℕ}
    (input : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In 𝕜 B Hk G D Lk Nsplit seqlen_q seqlen_k)
    (old : Fin Nsplit → (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D]) :
    Fin Nsplit → (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D] :=
  let c : 𝕜 := if input.softcap = 0 then input.scale_softmax else input.softcap
  let dq (s : Fin Nsplit) (b : Fin B) : Tensor 𝕜 [Hk * G, seqlen_q b, D] :=
    let inSplit : Tensor Bool [Hk * G, seqlen_q b, seqlen_k b] := fun _ _ j =>
      Tensor.getOr(input.keySplit, j, s) = s
    let k := Tensor.repeat_interleave((input.problem b).k, G)
    Tensor.masked_fill((input.PdSScale b).2.2, ~inSplit, 0) @ |k| / |c|
  fun s b i h d => |old[s, b, i, h, d]| + (dq s b)[h, i, d]

/-- The magnitudes `dk` and `dv` are stored to (`PdSScale`): `|dS|ᵀ @ |q|` and `Pᵀ @ |dO|` (`f_math`'s, each value by its
magnitude), indexed as `dk`, `dv`: their `scaled` tolerances' scales. -/
def flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In.scale {B Hk G D Lk Nsplit : ℕ}
    {seqlen_q seqlen_k : Fin B → ℕ}
    (input : flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_In 𝕜 B Hk G D Lk Nsplit seqlen_q seqlen_k) :
    flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_Out 𝕜 B (Hk * G) D seqlen_k :=
  let dk (b : Fin B) : Tensor 𝕜 [Hk * G, seqlen_k b, D] :=
    (input.PdSScale b).2.2ᵀ @ |(input.problem b).q|
  let dv (b : Fin B) : Tensor 𝕜 [Hk * G, seqlen_k b, D] := (input.PdSScale b).2.1ᵀ @ (input.PdSScale b).1
  { dk := fun b j h d => (dk b)[h, j, d]
    dv := fun b j h d => (dv b)[h, j, d] }

@[kernel "flash::flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel"]
def flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec : KernelSpec In Out State where
  -- q, k, v, `scale_softmax`, `softcap`, `alibi_slopes` as `flash_fwd_kernel`'s; dout:
  -- `torch.randn_like` (flash-attention tests/test_flash_attn.py:1071); dsoftmax_sum: `Σ_d dO · O`
  -- (`flash_bwd_dot_do_o_kernel`), within `D · sigmaRange²`, D ≤ 256 (:878); softmax_lse: the
  -- scores' logsumexp, the scores within `sqrt(D) · sigmaRange²` (`softmax_scale = D ** -0.5`) less
  -- the ALiBi bias (at most `0.3 · seqlen_k`, seqlen_k ≤ 2048, :896), plus `log(seqlen_k) < 8`;
  -- dq_accum: 0, cleared by `flash_bwd_dot_do_o_kernel`
  Pre (state : State) (input : In) : Prop :=
    (let c : 𝕜 := if input.softcap = 0 then input.scale_softmax else input.softcap
     c ≠ 0) ∧
    (∀ b i h d, |input.q b i h d| ≤ sigmaRange) ∧
    (∀ b j h d, |input.k b j h d| ≤ sigmaRange) ∧
    (∀ b j h d, |input.v b j h d| ≤ sigmaRange) ∧
    -- (`scale_softmax_log2`, `scale_softmax` or `softcap` over `ln 2`, a normal float: `.ftz` reads a subnormal one as
    -- 0 and a masked score's `-inf · 0` is NaN, benchmarks/BugReports/FA2/unfiled/softmax; `1 / 2^126 ≤ ·` the
    -- rational form, stronger by `ln 2` than `· / ln 2 ≥ 2^-126`)
    (1 / 2 ^ 126 ≤ input.scale_softmax ∧ input.scale_softmax ≤ 1) ∧
    (0 ≤ input.softcap ∧ input.softcap ≤ 50) ∧ (input.softcap = 0 ∨ 1 / 2 ^ 126 ≤ input.softcap) ∧
    (∀ a ∈ input.alibi_slopes, ∀ b h, 0 ≤ a b h ∧ a b h ≤ 3 / 10) ∧
    (∀ b i h d, |input.dout b i h d| ≤ sigmaRange) ∧
    (∀ b h i, |input.dsoftmax_sum b h i| ≤ 256 * sigmaRange * sigmaRange) ∧
    (∀ b h i, -(16 * sigmaRange * sigmaRange + 3 / 10 * 2048) ≤ input.softmax_lse b h i ∧
      input.softmax_lse b h i ≤ 16 * sigmaRange * sigmaRange + 8) ∧
    (∀ b, 0 ≤ seqlen_q b ∧ seqlen_q b ≤ 131072) ∧ (∀ b, 0 ≤ seqlen_k b ∧ seqlen_k b ≤ 131072) ∧
    ∀ s b i h d, |state s b i h d| ≤ 0
  -- the state after the launch: `dq_accum` plus `dQ / c` of the keys of each split
  f_machine (state : State) (input : In) : State :=
    let { softcap, scale_softmax, keySplit, .. } := input
    let c : 𝕜 := if softcap = 0 then scale_softmax else softcap
    let dq (s : Fin Nsplit) (b : Fin B) : Tensor 𝕜 [Hk * G, seqlen_q b, D] :=
      let inSplit : Tensor Bool [Hk * G, seqlen_q b, seqlen_k b] := fun _ _ j =>
        Tensor.getOr(keySplit, j, s) = s
      let k := Tensor.repeat_interleave((input.problem b).k, G)
      Tensor.masked_fill((input.PdS b).2.2, ~inSplit, 0) @ k / c
    fun s b i h d => state[s, b, i, h, d] + (dq s b)[h, i, d]
  -- the outputs: `dk`, `dv`
  f_math (_ : State) (input : In) : Out :=
    let dk (b : Fin B) : Tensor 𝕜 [Hk * G, seqlen_k b, D] :=
      (input.PdS b).2.2ᵀ @ (input.problem b).q
    let dv (b : Fin B) : Tensor 𝕜 [Hk * G, seqlen_k b, D] := (input.PdS b).2.1ᵀ @ (input.PdS b).1
    { dk := fun b j h d => (dk b)[h, j, d]
      dv := fun b j h d => (dv b)[h, j, d] }
  -- `BlockInfo` with `cu_seqlens_q`, `cu_seqlens_k` given (varlen) or not; with it each problem's
  -- rows of `dq_accum` and `softmax_d` after `128 * b` padding rows, and the LSE `[h, total_q]`
  -- with `unpadded_lse`; the splits are the key blocks with `deterministic` (`blockIdx.x`), else
  -- one: CTA `x` takes key blocks `x`, `x + gridDim.x`, … into split `x`
  -- (`flash_bwd_kernel.h:125`, `:835`). The other fields as `mha_bwd` and `mha_varlen_bwd` set them
  -- (`flash_api.cpp`): the scales from `scale_softmax` (`:133`, `:138`, no dropout `:148`), the LSE
  -- unpadded with `cu_seqlens_q` given (`:969`, `:1201`), `total_q` its rows then (`:1203`), no
  -- used lengths, left padding or appended keys (`:74`, `:219`); launched on
  -- `(cdiv(seqlen_k, kBlockN), b, h)`, deterministic `(·, b, h)` (`flash_bwd_launch_template.h:76`)
  -- in CTAs of `kNThreads = kNWarps * 32` threads (`kernel_traits.h:180`)
  Layout := with (params, Kernel_traits, gridDim, Is_dropout, Is_causal, Is_local, Has_alibi,
                  Is_even_MN, Is_even_K, Is_softcap)
    { inputs := [
        { tensor := input.q[b, i, h, d]
          var    := params.q_ptr
          layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.q_row_stride
                     else b * params.q_batch_stride)
                    + i * params.q_row_stride + h * params.q_head_stride + d },
        { tensor := input.k[b, j, g, d]
          var    := params.k_ptr
          layout := (if params.cu_seqlens_k then params.cu_seqlens_k[b] * params.k_row_stride
                     else b * params.k_batch_stride)
                    + j * params.k_row_stride + g * params.k_head_stride + d },
        { tensor := input.v[b, j, g, d]
          var    := params.v_ptr
          layout := (if params.cu_seqlens_k then params.cu_seqlens_k[b] * params.v_row_stride
                     else b * params.v_batch_stride)
                    + j * params.v_row_stride + g * params.v_head_stride + d },
        { tensor := seqlen_q[b]
          var    := (if params.cu_seqlens_q then
                       params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b]
                     else params.seqlen_q) },
        { tensor := seqlen_k[b]
          var    := (if params.cu_seqlens_k then
                       params.cu_seqlens_k[(b : ℕ) + 1] - params.cu_seqlens_k[b]
                     else params.seqlen_k) },
        { tensor := input.scale_softmax
          var    := params.scale_softmax },
        { tensor := input.window_size_left
          var    := params.window_size_left },
        { tensor := input.window_size_right
          var    := params.window_size_right },
        { tensor := input.softcap
          var    := params.softcap },
        { tensor := input.alibi_slopes.entries[b, h]
          var    := params.alibi_slopes_ptr
          layout := b * params.alibi_slopes_batch_stride + h },
        { tensor := input.dout[b, i, h, d]
          var    := params.do_ptr
          layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.do_row_stride
                     else b * params.do_batch_stride)
                    + i * params.do_row_stride + h * params.do_head_stride + d },
        { tensor := input.softmax_lse[b, h, i]
          var    := params.softmax_lse_ptr
          layout := if params.unpadded_lse then
                      h * params.total_q + i
                      + (if params.cu_seqlens_q then params.cu_seqlens_q[b]
                         else b * params.seqlen_q)
                    else (b * params.h + h) * params.seqlen_q + i },
        { tensor := input.dsoftmax_sum[b, h, i]
          var    := params.dsoftmax_sum
          allocated := (if params.cu_seqlens_q then params.h * (params.total_q + 128 * params.b) else params.b * params.h * params.seqlen_q_rounded)
          layout := if params.unpadded_lse then
                      h * (params.total_q + 128 * params.b) + 128 * b + i
                      + (if params.cu_seqlens_q then params.cu_seqlens_q[b]
                         else b * params.seqlen_q_rounded)
                    else (b * params.h + h) * params.seqlen_q_rounded + i },
        { tensor := state[s, b, i, h, d]
          var    := params.dq_accum_ptr
          allocated := ((if params.deterministic then gridDim.x else 1) * (if params.cu_seqlens_q then params.total_q + 128 * params.b else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded)
          layout := s * params.dq_accum_split_stride
                    + ((if params.cu_seqlens_q then params.cu_seqlens_q[b] + 128 * b
                      else b * params.seqlen_q_rounded)
                     + dqAccumRow Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d)
                    * (params.h * params.d_rounded) + h * params.d_rounded
                    + dqAccumCol Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d },
        { tensor := input.keySplit[j]
          var    := (if params.deterministic then j / Kernel_traits.kBlockN % gridDim.x else 0) },
        { tensor := Nsplit
          var    := (if params.deterministic then gridDim.x else 1) },
        { tensor := Lk
          var    := params.seqlen_k },
        { tensor := B
          var    := params.b },
        { tensor := (Hk * G)
          var    := params.h },
        { tensor := Hk
          var    := params.h_k },
        { tensor := G
          var    := params.h_h_k_ratio },
        { tensor := D
          var    := params.d },
        -- varlen: `seqlen_q` and `seqlen_k` are the batch's longest
        { tensor := (fun (_ : Fin B) => true)[b]
          var    := (if params.cu_seqlens_q then
                       (if params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b] ≤ params.seqlen_q
                        then 1 else 0)
                     else 1) },
        { tensor := (fun (_ : Fin B) => true)[b]
          var    := (if params.cu_seqlens_k then
                       (if params.cu_seqlens_k[(b : ℕ) + 1] - params.cu_seqlens_k[b] ≤ params.seqlen_k
                        then 1 else 0)
                     else 1) },
        { holds := params.d_rounded = (if params.d ≤ 128 then (params.d + 31) / 32 * 32
                                       else (params.d + 63) / 64 * 64) },
        { holds := params.seqlen_q_rounded = (params.seqlen_q + 127) / 128 * 128 },
        { holds := params.unpadded_lse = (if params.cu_seqlens_q then 1 else 0) },
        { holds := (if params.cu_seqlens_q then params.cu_seqlens_q[params.b] ≤ params.total_q
                    else 1) },
        { tensor := (input.scale_softmax / log 2)
          var    := params.scale_softmax_log2 },
        -- no dropout (not specified)
        { tensor := input.scale_softmax
          var    := params.scale_softmax_rp_dropout },
        { holds := params.seqused_k = 0 ∧ params.leftpad_k = 0 ∧ params.knew_ptr = 0 ∧
                   params.seqlen_knew = 0 },
        -- `cu_seqlens_k` cumulative (`flash_api.cpp:169`)
        { holds := params.is_seqlens_k_cumulative = 1 },
        { holds := (if params.deterministic then 0 < gridDim.x else 1) },
        { grid := ((if params.deterministic then gridDim.x
                    else (params.seqlen_k + Kernel_traits.kBlockN - 1) / Kernel_traits.kBlockN),
                   params.b, params.h) },
        -- `dq_accum`'s order as `dqAccumRow` reads it
        { holds := Kernel_traits.AtomLayoutMdQ = 2 ∧ Kernel_traits.kNWarps = 8 },
        -- the kernel of the least head dimension not below `params.d` (`HEADDIM_SWITCH`,
        -- `flash_api.cpp:792`, `static_switch.h:90`), a multiple of 8 (`mha_bwd`'s and
        -- `mha_varlen_bwd`'s check, `flash_api.cpp:867`, `:1087`)
        { holds := params.d ≤ Kernel_traits.kHeadDim ∧ params.d % 8 = 0 ∧
                   (if Kernel_traits.kHeadDim ≤ 32 then 0 ≤ params.d
                    else if Kernel_traits.kHeadDim ≤ 128 then Kernel_traits.kHeadDim < params.d + 32
                    else Kernel_traits.kHeadDim < params.d + 64) },
        -- host template dispatch (`flash_bwd_launch_template.h:88–100`)
        { tensor := (decide (input.softcap ≠ 0))
          var    := Is_softcap },
        { holds := (if Is_local then 1
                    else if Is_causal then params.window_size_right = 0
                    else params.window_size_left < 0 ∧ params.window_size_right < 0) },
        { tensor := input.alibi_slopes.isSome
          var    := Has_alibi },
        { holds := (if Is_even_K then params.d = Kernel_traits.kHeadDim else 1) },
        { holds := (if Is_even_MN then
                      params.cu_seqlens_q = 0 ∧ params.cu_seqlens_k = 0 ∧
                      params.seqlen_k % Kernel_traits.kBlockN = 0 ∧
                      params.seqlen_q % Kernel_traits.kBlockM = 0
                    else 1) },
        { block := (Kernel_traits.kNWarps * 32, 1, 1) } ]

      -- dq_accum, dk, dv: the tests' `max |dq - dq_ref| ≤ 3 · max |dq_pt - dq_ref|` and dk's, dv's
      -- (tests/test_flash_attn.py:1130–:1132) compare against a low-precision PyTorch run, which no statement over all
      -- inputs can; `scaled` by the gradients' magnitudes (`input.dqScale`, `input.scale`, `Magnitude.design.md`), tol
      -- `7e-2`, floor `1e-5`, as FA3's backward outputs (the user's choice, 2026-11-16, for FA2 2026-11-19)
      outputs := [
        { tensor := state[s, b, i, h, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (input.dqScale old(state))[s, b, i, h, d]
          var    := params.dq_accum_ptr
          allocated := ((if params.deterministic then gridDim.x else 1) * (if params.cu_seqlens_q then params.total_q + 128 * params.b else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded)
          layout := s * params.dq_accum_split_stride
                    + ((if params.cu_seqlens_q then params.cu_seqlens_q[b] + 128 * b
                      else b * params.seqlen_q_rounded)
                     + dqAccumRow Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d)
                    * (params.h * params.d_rounded) + h * params.d_rounded
                    + dqAccumCol Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d },
        { tensor := output.dk[b, j, h, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := input.scale.dk[b, j, h, d]
          var    := params.dk_ptr
          layout := (if params.cu_seqlens_k then params.cu_seqlens_k[b] * params.dk_row_stride
                     else b * params.dk_batch_stride)
                    + j * params.dk_row_stride + h * params.dk_head_stride + d },
        { tensor := output.dv[b, j, h, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := input.scale.dv[b, j, h, d]
          var    := params.dv_ptr
          layout := (if params.cu_seqlens_k then params.cu_seqlens_k[b] * params.dv_row_stride
                     else b * params.dv_batch_stride)
                    + j * params.dv_row_stride + h * params.dv_head_stride + d } ] }

end

/-! ## `flash_bwd_convert_dq_kernel` (`:63`)

`dq = c * dq_accum.sum(0)`. -/

structure flash_bwd_convert_dq_kernel_In (𝕜 : Type) (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ)
    where
  dq_accum : Fin Nsplit → (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D]
  /-- `c` -/
  scale_softmax_rp_dropout : 𝕜

structure flash_bwd_convert_dq_kernel_Out (𝕜 : Type) (B H D : ℕ) (seqlen_q : Fin B → ℕ) where
  dq : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D]

/-- The magnitudes `dq`'s rounding errors are relative to (`lean/ErrorBound/Magnitude.design.md`): `|c| · Σ_s
|dq_accum[s]|`, which cancellation across the splits does not shrink; `dq`'s `scaled` tolerance's scale, indexed as
`dq`. -/
def flash_bwd_convert_dq_kernel_In.scale {Nsplit B H D : ℕ} {seqlen_q : Fin B → ℕ}
    (input : flash_bwd_convert_dq_kernel_In 𝕜 Nsplit B H D seqlen_q) : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D] :=
  fun b i h d => |input.scale_softmax_rp_dropout| * ∑ s, |input.dq_accum[s, b, i, h, d]|

section
variable (Nsplit B H D : ℕ) (seqlen_q : Fin B → ℕ)

local notation "In" => flash_bwd_convert_dq_kernel_In 𝕜 Nsplit B H D seqlen_q
local notation "Out" => flash_bwd_convert_dq_kernel_Out 𝕜 B H D seqlen_q

@[kernel "flash::flash_bwd_convert_dq_kernel"]
def flash_bwd_convert_dq_kernel_spec : KernelSpec In Out where
  -- dq_accum: each split's `Σ_j dS · k / c` (`flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel`), with
  -- `Σ_j P = 1`, `|dP - D| ≤ 2 · D · sigmaRange²`, `|k| ≤ sigmaRange`, `c ≥ D ** -0.5` and D ≤ 256;
  -- scale_softmax_rp_dropout: `c`, the scale (at most 1) or the cap (at most 50);
  -- Nsplit: `1` unless deterministic, else `cdiv(num_sm, b * h)` (`flash_bwd_launch_template.h:77–80`, `:124`;
  -- `dq_accum`'s splits, `flash_api.cpp:928`), at most `num_sm`: 132 on an H100 SXM, the most of any sm_90 GPU
  Pre _ (input : In) : Prop :=
    (∀ s b i h d, |input.dq_accum s b i h d| ≤ 2 * 256 * 16 * sigmaRange * sigmaRange * sigmaRange) ∧
    (0 < input.scale_softmax_rp_dropout ∧ input.scale_softmax_rp_dropout ≤ 50) ∧
    (1 ≤ Nsplit ∧ Nsplit ≤ 132)
  f_math _ (input : In) : Out :=
    let { dq_accum, scale_softmax_rp_dropout } := input
    { dq := fun b i h d => scale_softmax_rp_dropout * ∑ s, dq_accum[s, b, i, h, d] }
  -- `BlockInfo` with `cu_seqlens_q` given (varlen) or not; with it each problem's rows of
  -- `dq_accum` after `128 * b` padding rows; `nsplits` the splits `dq_accum` holds (`1` unless
  -- deterministic, `flash_bwd_launch_template.h:124`); the sizes rounded as `mha_bwd` and
  -- `mha_varlen_bwd` round them (`flash_api.cpp:872`, `:1093`); launched on
  -- `(cdiv(seqlen_q, kBlockM), b, h)` (`flash_bwd_launch_template.h:75`, `:124`) in CTAs of
  -- `kNThreads = kNWarps * 32` threads (`kernel_traits.h:180`)
  Layout := with (params, Kernel_traits, nsplits)
    { inputs := [
        { tensor := input.dq_accum[s, b, i, h, d]
          var    := params.dq_accum_ptr
          allocated := (nsplits * (if params.cu_seqlens_q then params.total_q + 128 * params.b else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded)
          layout := s * params.dq_accum_split_stride
                    + ((if params.cu_seqlens_q then params.cu_seqlens_q[b] + 128 * b
                      else b * params.seqlen_q_rounded)
                     + dqAccumRow Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d)
                    * (params.h * params.d_rounded) + h * params.d_rounded
                    + dqAccumCol Kernel_traits.kBlockM Kernel_traits.AtomLayoutMdQ Kernel_traits.kNWarps i d },
        { tensor := seqlen_q[b]
          var    := (if params.cu_seqlens_q then
                       params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b]
                     else params.seqlen_q) },
        { tensor := input.scale_softmax_rp_dropout
          var    := params.scale_softmax_rp_dropout },
        { tensor := Nsplit
          var    := nsplits },
        { tensor := B
          var    := params.b },
        { tensor := H
          var    := params.h },
        { tensor := D
          var    := params.d },
        -- varlen: `cu_seqlens_q` the lengths' prefix sums from 0 (`flash_attn_interface.py:1435`;
        -- its values not checked by `mha_varlen_bwd`), as `flash_fwd_kernel_spec`'s: a batch's first
        -- row not negative, the sums not decreasing and within `total_q`; `seqlen_q` the batch's
        -- longest
        { tensor := (fun (_ : Fin B) => true)[b]
          var    := (if params.cu_seqlens_q then
                       (if 0 ≤ params.cu_seqlens_q[b] ∧
                           params.cu_seqlens_q[b] ≤ params.cu_seqlens_q[(b : ℕ) + 1] ∧
                           params.cu_seqlens_q[(b : ℕ) + 1] ≤ params.total_q ∧
                           params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b] ≤ params.seqlen_q
                        then 1 else 0)
                     else 1) },
        { holds := params.d_rounded = (if params.d ≤ 128 then (params.d + 31) / 32 * 32
                                       else (params.d + 63) / 64 * 64) },
        { holds := params.seqlen_q_rounded = (params.seqlen_q + 127) / 128 * 128 },
        -- the splits `dq_accum` holds: one unless deterministic, else the backward kernel's blocks
        -- along x, `cdiv(num_sm, b * h)` (`flash_bwd_launch_template.h:77–80`, `:124`), each after
        -- the last by `dq_accum`'s first stride (`flash_api.cpp:970`, `:1202`), the elements of one
        -- split (its shape, `:926–929`, `:1155–1158`); at most `num_sm`, 132 as `Pre`'s
        { holds := 1 ≤ nsplits ∧ nsplits ≤ 132 },
        { holds := (if params.deterministic then
                      params.dq_accum_split_stride
                        = (if params.cu_seqlens_q then params.total_q + 128 * params.b
                           else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded
                    else nsplits = 1 ∧ params.dq_accum_split_stride = 0) },
        { holds := (if params.cu_seqlens_q then params.cu_seqlens_q[params.b] ≤ params.total_q
                    else 1) },
        -- the index array the views read in the address space, as the tensor the host checks the
        -- shape of is: `cu_seqlens_q` (`B + 1`, `flash_api.cpp:1105`), as `flash_fwd_kernel_spec`'s
        { holds := (if params.cu_seqlens_q then params.cu_seqlens_q + (params.b + 1) ≤ 18446744073709551616 else 1) },
        -- rows aligned to 16 bytes, as the kernel's 128-bit copies of `dq_accum` and its stores of
        -- dQ need, as `flash_fwd_kernel_spec`'s; `mha_bwd` checks only dQ's contiguous last dimension
        -- and a head size of a multiple of 8 (`flash_api.cpp:892`, `:867`), not its pointer or its
        -- other strides; `dq_accum` is the host's own allocation (`:926`)
        { holds := params.dq_ptr % 16 = 0 ∧ params.dq_accum_ptr % 16 = 0 },
        -- `dq_accum`, the host's own allocation, in the address space (its count `allocated`'s), as
        -- `BuffersPlaced` has every input's buffer and the index arrays' holds have theirs
        { holds := as(params.dq_accum_ptr, f32)
                     + nsplits * (if params.cu_seqlens_q then params.total_q + 128 * params.b
                                  else params.b * params.seqlen_q_rounded) * params.h * params.d_rounded
                   ≤ 18446744073709551616 },
        { holds := params.dq_batch_stride % 8 = 0 ∧ params.dq_row_stride % 8 = 0 ∧
                   params.dq_head_stride % 8 = 0 },
        -- the strides PyTorch strides, not negative (`flash_api.cpp:237`, `:240`, `:246`; a varlen
        -- batch's 0)
        { holds := 0 ≤ params.dq_batch_stride ∧ 0 ≤ params.dq_row_stride ∧ 0 ≤ params.dq_head_stride },
        { grid := ((params.seqlen_q + Kernel_traits.kBlockM - 1) / Kernel_traits.kBlockM, params.b,
                   params.h) },
        -- `dq_accum`'s order as `dqAccumRow` reads it
        { holds := Kernel_traits.AtomLayoutMdQ = 2 ∧ Kernel_traits.kNWarps = 8 },
        -- the kernel of the least head dimension not below `params.d` (`HEADDIM_SWITCH`,
        -- `flash_api.cpp:792`, `static_switch.h:90`), a multiple of 8 (`mha_bwd`'s and
        -- `mha_varlen_bwd`'s check, `flash_api.cpp:867`, `:1087`)
        { holds := params.d ≤ Kernel_traits.kHeadDim ∧ params.d % 8 = 0 ∧
                   (if Kernel_traits.kHeadDim ≤ 32 then 0 ≤ params.d
                    else if Kernel_traits.kHeadDim ≤ 128 then Kernel_traits.kHeadDim < params.d + 32
                    else Kernel_traits.kHeadDim < params.d + 64) },
        { block := (Kernel_traits.kNWarps * 32, 1, 1) } ]

      -- dq in fp16 or bf16: no test checks this kernel alone (tests/test_flash_attn.py:1130 checks dq end to end,
      -- against a PyTorch implementation's own error); its f32 sum over the splits rounds relative to their
      -- magnitudes, which cancellation does not shrink, so no `allclose` holds for every input: `scaled` by
      -- `input.scale` (`|c| · Σ_s |dq_accum[s]|`), PyTorch's default of its format (bf16 `1.6e-2`, fp16 `1e-3`), floor
      -- `1e-5`, as FA's backward outputs (the user's choice, 2026-11-15)
      outputs := [
        { tensor := output.dq[b, i, h, d]
          tolerance := (.byFormat [(.bf16, .scaled (16 / 1000) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000))])
          scale := input.scale[b, i, h, d]
          var    := params.dq_ptr
          layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.dq_row_stride
                     else b * params.dq_batch_stride)
                    + i * params.dq_row_stride + h * params.dq_head_stride + d } ] }

end

end CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template
