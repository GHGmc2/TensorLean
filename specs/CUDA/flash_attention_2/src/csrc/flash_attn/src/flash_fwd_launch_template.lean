import CUDA.flash_attention_2.src.csrc.flash_attn.src.flash

/-!
# `flash_attention_2/src/csrc/flash_attn/src/flash_fwd_launch_template.h`
-/

noncomputable section

namespace CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template

open Spec flash Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

/-! ## `flash_fwd_kernel` (`:32`)

`O = softmax(S) V` and `LSE = logsumexp(S)` of each problem, with `S` the scores at `-∞` where a
query does not see a key. The stored LSE of a row without a visible key is `+∞`, the kernel's
sentinel (`softmax.h:180`, `flash_fwd_kernel.h:132`). `P` (`Return_softmax`) is not specified. -/

/-- The outputs of one problem. -/
structure AttnOut (𝕜 : Type) (H D Lq : ℕ) where
  o : Tensor 𝕜 [H, Lq, D]
  softmax_lse : Tensor (WithBot 𝕜) [H, Lq]

/-- `O` and `LSE` over the keys that `sees` marks, the scores at `-∞` elsewhere. -/
def attention {Hk G D Lq Lk : ℕ} (params : Attn 𝕜 Hk G D Lq Lk)
    (sees : Tensor Bool [Hk * G, Lq, Lk]) : AttnOut 𝕜 (Hk * G) D Lq :=
  let S := Tensor.masked_fill(scores(params), ~sees, -∞)
  let v := Tensor.repeat_interleave(params.v, G)
  { o := Tensor.softmax(S) @ v
    softmax_lse := Tensor.logsumexp(S) }

/-- `attention`'s `o` with each value by its magnitude (`lean/ErrorBound/Magnitude.design.md`): the values weighted as `o`
weighs them, each by its magnitude, `softmax(S) @ |v|` (`P ≥ 0`), which cancellation does not shrink; the scale `o`'s
`scaled` tolerance reads. -/
def attentionScale {Hk G D Lq Lk : ℕ} (params : Attn 𝕜 Hk G D Lq Lk)
    (sees : Tensor Bool [Hk * G, Lq, Lk]) : Tensor 𝕜 [Hk * G, Lq, D] :=
  let S := Tensor.masked_fill(scores(params), ~sees, -∞)
  let v := Tensor.repeat_interleave(params.v, G)
  Tensor.softmax(S) @ |v|

/-- The outputs of a batch, problem `b` in `o[b]` and `softmax_lse[b]`. -/
structure flash_fwd_kernel_Out (𝕜 : Type) (B H D : ℕ) (seqlen_q : Fin B → ℕ) where
  o : (b : Fin B) → Tensor 𝕜 [seqlen_q b, H, D]
  softmax_lse : (b : Fin B) → Tensor (WithTop 𝕜) [H, seqlen_q b]

/-- Each problem's `o` by its magnitudes (`attentionScale`, its visible keys), indexed as `o`: `o`'s `scaled`
tolerance's scale. -/
def _root_.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash.BatchAttn.scale {B Hk G D : ℕ}
    {seqlen_q seqlen_k : Fin B → ℕ} (input : BatchAttn 𝕜 B Hk G D seqlen_q seqlen_k) :
    (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D] :=
  fun b i h d => (attentionScale(input.problem b, visible(input.problem b)))[h, i, d]

section
variable (B Hk G D : ℕ) (seqlen_q seqlen_k : Fin B → ℕ)

local notation "In" => BatchAttn 𝕜 B Hk G D seqlen_q seqlen_k
local notation "Out" => flash_fwd_kernel_Out 𝕜 B (Hk * G) D seqlen_q

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 400000 in
@[kernel "flash::flash_fwd_kernel"]
def flash_fwd_kernel_spec : KernelSpec In Out where
  -- q, k, v: `torch.randn` (flash-attention tests/test_flash_attn.py:921, :930, :933);
  -- `scale_softmax`: `D ** -0.5` by default (flash_attn_interface.py:477); `softcap`: 0 or 50
  -- (test_flash_attn.py:902); `alibi_slopes`: `torch.rand(…) * 0.3` (:937)
  Pre _ (input : In) : Prop :=
    (∀ b i h d, |input.q b i h d| ≤ sigmaRange) ∧
    (∀ b j h d, |input.k b j h d| ≤ sigmaRange) ∧
    (∀ b j h d, |input.v b j h d| ≤ sigmaRange) ∧
    -- (`scale_softmax_log2`, `scale_softmax` or `softcap` over `ln 2`, a normal float: `.ftz` reads a subnormal one as
    -- 0 and a masked score's `-inf · 0` is NaN, benchmarks/BugReports/FA2/unfiled/softmax; `1 / 2^126 ≤ ·` the
    -- rational form, stronger by `ln 2` than `· / ln 2 ≥ 2^-126`)
    (1 / 2 ^ 126 ≤ input.scale_softmax ∧ input.scale_softmax ≤ 1) ∧
    (0 ≤ input.softcap ∧ input.softcap ≤ 50) ∧ (input.softcap = 0 ∨ 1 / 2 ^ 126 ≤ input.softcap) ∧
    (∀ a ∈ input.alibi_slopes, ∀ b h, 0 ≤ a b h ∧ a b h ≤ 3 / 10) ∧
    -- (each sequence's keys `seqlen_k b`, at most 131072 (128K tokens): the theorem's parameter, chosen by the user, as
    -- `flash_fwd_splitkv_kernel_spec`'s `Cap` (FA2's design bounds it by `int` alone); the error bound grows with the
    -- key blocks, `seqlen_k b / kBlockN` of them, so it is proved for every length up to it)
    ∀ b, seqlen_k b ≤ 131072
  f_math _ (input : In) : Out :=
    let out (b : Fin B) := attention(input.problem b, visible(input.problem b))
    { o := fun b i h d => (out b).o[h, i, d]
      softmax_lse := fun b h i =>
        let lse := (out b).softmax_lse[h, i]
        let keys : Finset (Fin (seqlen_k b)) := {j | visible(input.problem b)[h, i, j] = true}
        if keys.Nonempty then
          ((WithBot.unbotD 0 lse : 𝕜) : WithTop 𝕜)
        else ⊤ }
  -- `sum_q`, `sum_k`: where problem `b`'s rows start (`BlockInfo`), with `cu_seqlens_q`,
  -- `cu_seqlens_k` given (varlen) or not; the keys after `leftpad_k[b]` rows; the LSE as
  -- `get_lse_tile` stores it. The other fields as `mha_fwd` and `mha_varlen_fwd` set them
  -- (`flash_api.cpp`): with softcapping `scale_softmax` holds the cap and `softcap` the scale over it
  -- (`:130`); the windows as the kernel's `Is_causal`, `Is_local` take them, a local one's missing
  -- bound filled with `seqlen_k` (`:159`, no bound for these keys); no dropout, split, rotary or
  -- appended keys; launched on `(cdiv(seqlen_q, kBlockM), b, h)` (`flash_fwd_launch_template.h:64`)
  -- in CTAs of `Kernel_traits::kNThreads = kNWarps * 32` threads (`:91`, `kernel_traits.h:64`)
  Layout := with (params, Kernel_traits, Is_dropout, Is_causal, Is_local, Has_alibi, Is_even_MN,
                  Is_even_K, Is_softcap, Return_softmax)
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
                    + (if params.leftpad_k then params.leftpad_k[b] * params.k_row_stride else 0)
                    + j * params.k_row_stride + g * params.k_head_stride + d },
        { tensor := input.v[b, j, g, d]
          var    := params.v_ptr
          layout := (if params.cu_seqlens_k then params.cu_seqlens_k[b] * params.v_row_stride
                     else b * params.v_batch_stride)
                    + (if params.leftpad_k then params.leftpad_k[b] * params.v_row_stride else 0)
                    + j * params.v_row_stride + g * params.v_head_stride + d },
        { tensor := seqlen_q[b]
          var    := (if params.cu_seqlens_q then
                       params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b]
                     else params.seqlen_q) },
        { tensor := seqlen_k[b]
          var    := ((if params.seqused_k then params.seqused_k[b]
                     else if params.cu_seqlens_k then
                       params.cu_seqlens_k[(b : ℕ) + 1] - params.cu_seqlens_k[b]
                     else params.seqlen_k)
                    - (if params.leftpad_k then params.leftpad_k[b] else 0)) },
        { tensor := (if input.softcap = 0 then input.scale_softmax else input.softcap)
          var    := params.scale_softmax },
        { tensor := (if input.softcap = 0 then 0 else input.scale_softmax / input.softcap)
          var    := params.softcap },
        { tensor := ((if input.softcap = 0 then input.scale_softmax else input.softcap) / log 2)
          var    := params.scale_softmax_log2 },
        { tensor := (decide (input.softcap ≠ 0))
          var    := Is_softcap },
        { tensor := input.window_size_left
          var    := (if Is_local then params.window_size_left else 0 - 1) },
        { tensor := input.window_size_right
          var    := (if Is_causal then 0 else if Is_local then params.window_size_right else 0 - 1) },
        { tensor := (decide (input.window_size_left < 0 ∧ input.window_size_right = 0))
          var    := params.is_causal },
        { holds := (if Is_local then 1
                    else if Is_causal then params.window_size_right = 0
                    else params.window_size_left < 0 ∧ params.window_size_right < 0) },
        { tensor := input.alibi_slopes.isSome
          var    := Has_alibi },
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
        -- varlen: `cu_seqlens_q`, `cu_seqlens_k` the lengths' prefix sums from 0
        -- (`flash_attn_interface.py:1435`; their values not checked by `mha_varlen_fwd`): a batch's
        -- first row not negative, the kernel reads it unsigned, `-1` its mark of no varlen
        -- (`block_info.h:30`, `:35`); the sums not decreasing, the queries' within `total_q`;
        -- `seqlen_q` and `seqlen_k` the batch's longest
        { tensor := (fun (_ : Fin B) => true)[b]
          var    := (if params.cu_seqlens_q then
                       (if 0 ≤ params.cu_seqlens_q[b] ∧
                           params.cu_seqlens_q[b] ≤ params.cu_seqlens_q[(b : ℕ) + 1] ∧
                           params.cu_seqlens_q[(b : ℕ) + 1] ≤ params.total_q ∧
                           params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b] ≤ params.seqlen_q
                        then 1 else 0)
                     else 1) },
        { tensor := (fun (_ : Fin B) => true)[b]
          var    := (if params.cu_seqlens_k then
                       (if 0 ≤ params.cu_seqlens_k[b] ∧
                           params.cu_seqlens_k[b] ≤ params.cu_seqlens_k[(b : ℕ) + 1] ∧
                           params.cu_seqlens_k[(b : ℕ) + 1] - params.cu_seqlens_k[b] ≤ params.seqlen_k
                        then 1 else 0)
                     else 1) },
        -- `seqused_k` the keys used of each batch's (`flash_api.cpp:545`: "only this many elements of
        -- each batch element's keys are used"), `leftpad_k` the rows before them, not negative
        -- (`flash_attn_interface.py:1567`: "the index that the KV cache starts"); their values not
        -- checked by `mha_varlen_fwd`, as `cu_seqlens_k`'s
        { tensor := (fun (_ : Fin B) => true)[b]
          var    := (if params.seqused_k then
                       (if 0 ≤ params.seqused_k[b] ∧
                           params.seqused_k[b] ≤ (if params.cu_seqlens_k then
                                                    params.cu_seqlens_k[(b : ℕ) + 1] - params.cu_seqlens_k[b]
                                                  else params.seqlen_k)
                        then 1 else 0)
                     else 1) },
        { tensor := (fun (_ : Fin B) => true)[b]
          var    := (if params.leftpad_k then (if 0 ≤ params.leftpad_k[b] then 1 else 0) else 1) },
        { holds := params.d_rounded = (if params.d ≤ 128 then (params.d + 31) / 32 * 32
                                       else (params.d + 63) / 64 * 64) },
        { holds := params.seqlen_q_rounded = (params.seqlen_q + 127) / 128 * 128 ∧
                   params.seqlen_k_rounded = (params.seqlen_k + 127) / 128 * 128 },
        -- the index arrays the views read in the address space, as the tensors the host checks the
        -- shapes of are, as `flash_fwd_splitkv_kernel_spec`'s: `cu_seqlens_q`, `cu_seqlens_k`
        -- (`B + 1`, `:652`, `:653`), `seqused_k` (`:659`), `leftpad_k` (`:746`)
        { holds := (if params.cu_seqlens_q then params.cu_seqlens_q + (params.b + 1) ≤ 18446744073709551616 else 1) },
        { holds := (if params.cu_seqlens_k then params.cu_seqlens_k + (params.b + 1) ≤ 18446744073709551616 else 1) },
        { holds := (if params.seqused_k then params.seqused_k + params.b ≤ 18446744073709551616 else 1) },
        { holds := (if params.leftpad_k then params.leftpad_k + params.b ≤ 18446744073709551616 else 1) },
        { holds := (if params.cu_seqlens_q then params.cu_seqlens_q[params.b] ≤ params.total_q
                    else 1) },
        -- launched for some key: `mha_fwd` only where `seqlen_k > 0`, `mha_varlen_fwd` where
        -- `max_seqlen_k > 0` (`flash_api.cpp:521`, `:770`), filling the outputs itself otherwise
        { holds := 0 < params.seqlen_k },
        -- some key head: `num_heads_k` a size of `k` (`flash_api.cpp:414`, `:606`), which the host takes
        -- `num_heads`'s remainder by (`:418`, `:636`)
        { holds := 0 < params.h_k },
        -- rows aligned to 16 bytes, as the kernel's 128-bit copies of Q, K, V and its stores of O need
        -- (`kGmemElemsPerLoad` elements); `mha_fwd` checks only a contiguous last dimension and a
        -- head size of a multiple of 8 (`flash_api.cpp:403`, `:417`), not the pointers or the other
        -- strides (a view a few elements in faults on a misaligned address)
        { holds := params.q_ptr % 16 = 0 ∧ params.k_ptr % 16 = 0 ∧ params.v_ptr % 16 = 0 ∧
                   params.o_ptr % 16 = 0 },
        { holds := params.q_batch_stride % 8 = 0 ∧ params.q_row_stride % 8 = 0 ∧
                   params.q_head_stride % 8 = 0 ∧ params.k_batch_stride % 8 = 0 ∧
                   params.k_row_stride % 8 = 0 ∧ params.k_head_stride % 8 = 0 ∧
                   params.v_batch_stride % 8 = 0 ∧ params.v_row_stride % 8 = 0 ∧
                   params.v_head_stride % 8 = 0 ∧ params.o_batch_stride % 8 = 0 ∧
                   params.o_row_stride % 8 = 0 ∧ params.o_head_stride % 8 = 0 },
        -- the strides PyTorch strides, not negative (`flash_api.cpp:83`, `:94`; a varlen batch's 0):
        -- an element's place between the first's and the last's
        { holds := 0 ≤ params.q_batch_stride ∧ 0 ≤ params.q_row_stride ∧ 0 ≤ params.q_head_stride ∧
                   0 ≤ params.k_batch_stride ∧ 0 ≤ params.k_row_stride ∧ 0 ≤ params.k_head_stride ∧
                   0 ≤ params.v_batch_stride ∧ 0 ≤ params.v_row_stride ∧ 0 ≤ params.v_head_stride ∧
                   0 ≤ params.o_batch_stride ∧ 0 ≤ params.o_row_stride ∧ 0 ≤ params.o_head_stride },
        -- no dropout (not specified): the kept fraction `1`
        { holds := Is_dropout = 0 },
        { tensor := (1 : 𝕜)
          var    := params.p_dropout },
        { tensor := (1 : 𝕜)
          var    := params.rp_dropout },
        { tensor := (255 : ℕ)
          var    := params.p_dropout_in_uint8_t },
        { tensor := (if input.softcap = 0 then input.scale_softmax else input.softcap)
          var    := params.scale_softmax_rp_dropout },
        -- `P` is not specified
        { holds := Return_softmax = 0 ∧ params.p_ptr = 0 },
        { holds := params.rng_state ≠ 0 ∧ params.blockmask = 0 },
        { holds := params.num_splits ≤ 1 ∧ params.oaccum_ptr = 0 ∧ params.softmax_lseaccum_ptr = 0 },
        { holds := params.knew_ptr = 0 ∧ params.vnew_ptr = 0 ∧ params.seqlen_knew = 0 },
        { holds := params.rotary_cos_ptr = 0 ∧ params.rotary_sin_ptr = 0 ∧ params.rotary_dim = 0 ∧
                   params.is_rotary_interleaved = 0 },
        { holds := params.block_table = 0 ∧ params.cache_batch_idx = 0 ∧
                   params.page_block_size ≤ params.seqlen_k },
        { holds := params.is_seqlens_k_cumulative = 1 ∧ params.unpadded_lse ≤ 1 ∧
                   params.seqlenq_ngroups_swapped ≤ 1 },
        -- the LSE unpadded only by `mha_varlen_fwd`, which passes `cu_seqlens_q` (`flash_api.cpp:718`)
        { holds := (if params.unpadded_lse then params.cu_seqlens_q ≠ 0 else 1) },
        -- the kernel is compiled for one element type
        { holds := params.is_bf16 ≤ 1 },
        { holds := params.d ≤ Kernel_traits.kHeadDim ∧
                   (if Is_even_K then params.d = Kernel_traits.kHeadDim else 1) },
        -- the head dimension a multiple of 8 (`mha_fwd`, `mha_varlen_fwd`: `flash_api.cpp:417`, `:635`):
        -- a copy's 8 elements past `d` none where its first is below it
        { holds := params.d % 8 = 0 },
        -- the even kernel without left padding or used lengths: `mha_fwd` and `mha_varlen_fwd`
        -- never pass them to it, and the fixed dispatch (flash-attention#3075,
        -- `benchmarks/BugReports/FA2/3075/issue.md`) never takes it with them; the benchmark's
        -- `is_even_MN` (`flash_fwd_launch_template.h:65`) does, from `mha_fwd_kvcache`, and its
        -- full blocks then read past each sequence
        { holds := (if Is_even_MN then
                      params.cu_seqlens_q = 0 ∧ params.cu_seqlens_k = 0 ∧
                      params.leftpad_k = 0 ∧ params.seqused_k = 0 ∧
                      params.seqlen_k % Kernel_traits.kBlockN = 0 ∧
                      params.seqlen_q % Kernel_traits.kBlockM = 0
                    else 1) },
        { grid := ((params.seqlen_q + Kernel_traits.kBlockM - 1) / Kernel_traits.kBlockM, params.b,
                   params.h) },
        { block := (Kernel_traits.kNWarps * 32, 1, 1) },
        { tensor := input.alibi_slopes.entries[b, h]
          var    := params.alibi_slopes_ptr
          layout := b * params.alibi_slopes_batch_stride + h } ]

      outputs := [
        -- o: the test's `max |out - out_ref| ≤ 2 · max |out_pt - out_ref|` (tests/test_flash_attn.py:704) compares
        -- against a low-precision PyTorch run, which no statement over all inputs can; `scaled` by the values'
        -- magnitudes (`input.scale`, `Magnitude.design.md`), floor `1e-5`; bf16 `5e-2`: the error analysis' worst case
        -- over `Pre` is `4.9%` of the magnitude (its accumulator's weights' errors `2.4%` and its row sum's `1.8%`, the
        -- same weights in both, the bf16 store's `2^-8`), above PyTorch's default `1.6e-2` (the user's choice,
        -- 2026-11-19: the tolerance from the tightened estimate, `Pre` not narrowed); fp16 PyTorch's default `1e-3`,
        -- not yet measured. softmax_lse: no test
        -- compares it; rtol PyTorch's fp32 default (`torch.testing.assert_close`, `1.3e-6`), atol `2e-2`: the error
        -- analysis' worst case over `Pre` (`seqlen_k ≤ 131072`, `scale_softmax ≤ 1`) is `0.0184`, the row sum's `1.8%`
        -- (its scores' errors `· scale / ln 2`, its rounds' rescales), which PyTorch's `1e-5` does not bound (the
        -- user's choice, 2026-11-19: the atol from the tightened estimate)
        { tensor := output.o[b, i, h, d]
          tolerance := (.byFormat [(.bf16, .scaled (5 / 100) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000))])
          scale := input.scale[b, i, h, d]
          var    := params.o_ptr
          layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.o_row_stride
                     else b * params.o_batch_stride)
                    + i * params.o_row_stride + h * params.o_head_stride + d },
        { tensor := output.softmax_lse[b, h, i]
          tolerance := (.allclose (2 / 100) (13 / 10000000))
          var    := params.softmax_lse_ptr
          layout := if params.seqlenq_ngroups_swapped then (h * params.seqlen_q + i) * params.b + b
                    else if params.unpadded_lse then
                      h * params.total_q + i
                      + (if params.cu_seqlens_q then params.cu_seqlens_q[b]
                         else b * params.seqlen_q)
                    else (b * params.h + h) * params.seqlen_q + i } ] }

end

/-! ## `flash_fwd_splitkv_kernel` (`:41`)

`flash_attn_with_kvcache` for a batch of `B` sequences (`Lq = seqlen_q[b]`,
`Lc = cache_seqlens[b]`, `Ln = seqlen_new`, `Cap` the rows of each sequence's cache,
`Ro = seqlen_ro`, `R2 = rotary_dim / 2`, `Nsplit = num_splits`), for each sequence `b` in
PyTorch terms (positions from `leftpad_k[b]`, the cache's rows before them not its keys):

```
k_cache[b, Lc:Lc+Ln] = rotary(knew[b], at Lc + r)   # the state, updated in place
v_cache[b, Lc:Lc+Ln] = vnew[b]
k, v = k_cache[b, :Lc+Ln], v_cache[b, :Lc+Ln]
q = rotary(q[b], at Lc + i if causal or local else Lc)
oaccum[s, b], softmax_lseaccum[s, b] = flash_fwd_kernel over the keys [s·n, (s+1)·n) of split s
```
-/

/-- The KV cache of each sequence, `Cap` keys (`seqlen_k` of `k_cache`; pages times page size when
paged). -/
structure KVCache (𝕜 : Type) (B Hk D Cap : ℕ) where
  k : Tensor 𝕜 [B, Cap, Hk, D]
  v : Tensor 𝕜 [B, Cap, Hk, D]

/-- The queries, the options of the problems and the keys to append. -/
structure flash_fwd_splitkv_kernel_In (𝕜 : Type) (B Hk G D Ln Cap Ro R2 : ℕ) (seqlen_q : Fin B → ℕ)
    where
  /-- the queries of each sequence -/
  q : (b : Fin B) → Tensor 𝕜 [seqlen_q b, Hk * G, D]
  /-- the keys already in each sequence's cache (`Lc`) -/
  cache_seqlens : Tensor ℕ [B]
  /-- the cache rows before each sequence's keys, and its first rotary position -/
  leftpad_k : Tensor ℕ [B]
  /-- the pages of each sequence's cache (a paged cache's `block_table`): entry `q` the page holding its
  rows from `q` pages on; past its pages, and without a table, 0 -/
  block_table : Tensor ℤ [B, Cap]
  scale_softmax : 𝕜
  /-- negative (`-1`) for no bound -/
  window_size_left : ℤ
  /-- negative (`-1`) for no bound -/
  window_size_right : ℤ
  /-- `0` for no softcapping -/
  softcap : 𝕜
  alibi_slopes : Option (Tensor 𝕜 [B, Hk * G])
  knew : Tensor 𝕜 [B, Ln, Hk, D]
  vnew : Tensor 𝕜 [B, Ln, Hk, D]
  rotary : Option (Tensor.RotaryTable 𝕜 Ro R2)
  /-- keys per split (`n`: `n_blocks_per_split * kBlockN`) -/
  splitLen : ℕ

/-- The outputs of each split and sequence. With multiple splits (`Split = true`), each split writes
its partial `softmax_lseaccum` (`WithBot 𝕜`, `-∞` for an empty split); with a single split (`Split = false`),
it writes the final `softmax_lse` (`WithTop 𝕜`, `+∞` for an empty row, `flash_fwd_kernel.h:562`). -/
structure flash_fwd_splitkv_kernel_Out (𝕜 : Type) (B H D Nsplit : ℕ) (seqlen_q : Fin B → ℕ) where
  oaccum : Fin Nsplit → (b : Fin B) → Tensor 𝕜 [H, seqlen_q b, D]
  softmax_lseaccum : Fin Nsplit → (b : Fin B) → Tensor (WithBot 𝕜) [H, seqlen_q b]
  softmax_lse : (b : Fin B) → Tensor (WithTop 𝕜) [H, seqlen_q b]

/-- Each split's and sequence's `o` by its magnitudes (`attentionScale`), its keys and queries as
`flash_fwd_splitkv_kernel_spec`'s `f_math` builds them (the cache's first `Lc` keys, then the new ones rotated; the
queries rotated; split `s` the keys `[s · n, (s + 1) · n)`): `oaccum`'s `scaled` tolerance's scale where it is the
output (one split, at `o_ptr`). -/
def flash_fwd_splitkv_kernel_scale {B Hk G D Ln Cap Ro R2 Nsplit : ℕ} {seqlen_q : Fin B → ℕ}
    (state : KVCache 𝕜 B Hk D Cap) (input : flash_fwd_splitkv_kernel_In 𝕜 B Hk G D Ln Cap Ro R2 seqlen_q) :
    Fin Nsplit → (b : Fin B) → Tensor 𝕜 [Hk * G, seqlen_q b, D] :=
  let { q, cache_seqlens, leftpad_k, scale_softmax, window_size_left, window_size_right,
        softcap, alibi_slopes, knew, vnew, rotary, splitLen, .. } := input
  let rot (b : Fin B) (p : ℕ) (x : Tensor 𝕜 [D]) : Tensor 𝕜 [D] :=
    if let some r := rotary then r.rotate(leftpad_k[b] + p, x) else x
  let causalOrLocal := decide (0 ≤ window_size_left ∨ 0 ≤ window_size_right)
  fun s b =>
    let Lc := cache_seqlens[b]
    let kc : Tensor 𝕜 [Hk, Lc, D] := fun g j d => Tensor.getAtOr(state.k, [b, leftpad_k[b] + j, g, d], 0)
    let vc : Tensor 𝕜 [Hk, Lc, D] := fun g j d => Tensor.getAtOr(state.v, [b, leftpad_k[b] + j, g, d], 0)
    let k : Tensor 𝕜 [Hk, Lc + Ln, D] := fun g =>
      Tensor.cat(kc[g], fun r => rot b (Lc + r) knew[b, r, g])
    let v : Tensor 𝕜 [Hk, Lc + Ln, D] := fun g => Tensor.cat(vc[g], fun r => vnew[b, r, g])
    let pos (i : Fin (seqlen_q b)) : ℕ := if causalOrLocal then Lc + i else Lc
    let q : Tensor 𝕜 [Hk * G, seqlen_q b, D] := fun h i => rot b (pos i) fun d => q[b, i, h, d]
    let attn : Attn 𝕜 Hk G D (seqlen_q b) (Lc + Ln) :=
      { q, k, v, scale_softmax, window_size_left, window_size_right, softcap,
        alibi_slopes := alibi_slopes.map (·[b]) }
    let inSplit : Tensor Bool [Hk * G, seqlen_q b, Lc + Ln] := fun _ _ j =>
      s * splitLen ≤ j ∧ (j : ℕ) < (s + 1) * splitLen
    attentionScale(attn, visible(attn) ⊓ inSplit)

section
variable (B Hk G D : ℕ) (seqlen_q : Fin B → ℕ) (Ln Cap : ℕ) (Ro R2 : ℕ) (Nsplit : ℕ)

local notation "In" => flash_fwd_splitkv_kernel_In 𝕜 B Hk G D Ln Cap Ro R2 seqlen_q
local notation "Out" => flash_fwd_splitkv_kernel_Out 𝕜 B (Hk * G) D Nsplit seqlen_q
local notation "State" => KVCache 𝕜 B Hk D Cap

-- the layout's entries elaborate past the default limit
set_option maxHeartbeats 800000 in
@[kernel "flash::flash_fwd_splitkv_kernel"]
def flash_fwd_splitkv_kernel_spec (appends : Bool) : KernelSpec In Out State where
  -- q, the cache's k, v, knew, vnew: `torch.randn` (flash-attention tests/test_flash_attn.py:1776,
  -- :1944, :1947, :1948, :1952, :1953); `scale_softmax`, `softcap` as `flash_fwd_kernel`'s;
  -- `alibi_slopes`: `torch.rand(…) * 0.3` (:1780, :1998); the rotary table's cos, sin within 1
  Pre (state : State) (input : In) : Prop :=
    (∀ b,
      let Lc := input.cache_seqlens[b]
      input.leftpad_k[b] + Lc + Ln ≤ Cap ∧
      Lc + Ln ≤ Nsplit * input.splitLen ∧
      ∀ r, input.rotary = some r → 0 < Ln
         ∧ 2 * R2 ≤ D ∧ input.leftpad_k[b] + Lc + max Ln (seqlen_q b) ≤ Ro) ∧
    -- (the cache's rows `Cap` (`seqlen_k`), at most 131072 (128K tokens): the theorem's parameter, chosen by the user
    -- (2026-11-10), not FA2's (its host checks only int32 sizes); the row sums' and outputs' rounding grows with the key
    -- blocks, `Cap / 128` of them, so the error bound is proved for every length up to it)
    (0 ≤ Cap ∧ Cap ≤ 131072) ∧
    (∀ b i h d, |input.q b i h d| ≤ sigmaRange) ∧
    (∀ b j h d, |state.k b j h d| ≤ sigmaRange) ∧
    (∀ b j h d, |state.v b j h d| ≤ sigmaRange) ∧
    (∀ b j h d, |input.knew b j h d| ≤ sigmaRange) ∧
    (∀ b j h d, |input.vnew b j h d| ≤ sigmaRange) ∧
    -- (`scale_softmax_log2`, `scale_softmax` or `softcap` over `ln 2`, a normal float: `.ftz` reads a subnormal one as
    -- 0 and a masked score's `-inf · 0` is NaN, benchmarks/BugReports/FA2/unfiled/softmax; `1 / 2^126 ≤ ·` the
    -- rational form, stronger by `ln 2` than `· / ln 2 ≥ 2^-126`)
    (1 / 2 ^ 126 ≤ input.scale_softmax ∧ input.scale_softmax ≤ 1) ∧
    (0 ≤ input.softcap ∧ input.softcap ≤ 50) ∧ (input.softcap = 0 ∨ 1 / 2 ^ 126 ≤ input.softcap) ∧
    (∀ a ∈ input.alibi_slopes, ∀ b h, 0 ≤ a b h ∧ a b h ≤ 3 / 10) ∧
    (∀ r ∈ input.rotary, ∀ p n, |r.cos p n| ≤ 1) ∧
    ∀ r ∈ input.rotary, ∀ p n, |r.sin p n| ≤ 1
  -- the state after the launch: each cache with its new keys at positions `[Lc, Lc + Ln)`, rows
  -- `leftpad_k[b] + Lc + r`
  f_machine (state : State) (input : In) : State :=
    let { knew, vnew, rotary, cache_seqlens, leftpad_k, .. } := input
    -- `x` rotated at position `p` of sequence `b`'s cache (row `leftpad_k[b] + p` of the table)
    let rot (b : Fin B) (p : ℕ) (x : Tensor 𝕜 [D]) : Tensor 𝕜 [D] :=
      if let some r := rotary then r.rotate(leftpad_k[b] + p, x) else x
    let slot (b : Fin B) : Tensor (Option (Fin Cap)) [Ln] := fun r =>
      Tensor.asIndex?(Cap, leftpad_k[b] + cache_seqlens[b] + r)
    let knew : Tensor 𝕜 [B, Ln, Hk, D] := fun b r g => rot b (cache_seqlens[b] + r) knew[b, r, g]
    { k := fun b => Tensor.index_put(state.k[b], slot(b), knew[b])
      v := fun b => Tensor.index_put(state.v[b], slot(b), vnew[b]) }
  -- the outputs: `O` and `LSE` of each split, over the cache's first `Lc` keys and the new keys
  f_math (state : State) (input : In) : Out :=
    let { q, cache_seqlens, leftpad_k, scale_softmax, window_size_left, window_size_right,
          softcap, alibi_slopes, knew, vnew, rotary, splitLen, .. } := input
    -- `x` rotated at position `p` of sequence `b`'s cache (row `leftpad_k[b] + p` of the table)
    let rot (b : Fin B) (p : ℕ) (x : Tensor 𝕜 [D]) : Tensor 𝕜 [D] :=
      if let some r := rotary then r.rotate(leftpad_k[b] + p, x) else x
    let causalOrLocal := decide (0 ≤ window_size_left ∨ 0 ≤ window_size_right)
    -- the outputs of sequence `b`: the keys after appending (the cache's first `Lc`, then the new
    -- ones rotated) and the rotated queries
    let out (b : Fin B) (s : Fin Nsplit) :
        AttnOut 𝕜 (Hk * G) D (seqlen_q b) × Tensor Bool [Hk * G, seqlen_q b, cache_seqlens[b] + Ln] :=
      let Lc := cache_seqlens[b]
      -- position `j` of the sequence: row `leftpad_k[b] + j` of its cache
      let kc : Tensor 𝕜 [Hk, Lc, D] := fun g j d => Tensor.getAtOr(state.k, [b, leftpad_k[b] + j, g, d], 0)
      let vc : Tensor 𝕜 [Hk, Lc, D] := fun g j d => Tensor.getAtOr(state.v, [b, leftpad_k[b] + j, g, d], 0)
      let k : Tensor 𝕜 [Hk, Lc + Ln, D] := fun g =>
        Tensor.cat(kc[g], fun r => rot b (Lc + r) knew[b, r, g])
      let v : Tensor 𝕜 [Hk, Lc + Ln, D] := fun g => Tensor.cat(vc[g], fun r => vnew[b, r, g])
      let pos (i : Fin (seqlen_q b)) : ℕ := if causalOrLocal then Lc + i else Lc
      let q : Tensor 𝕜 [Hk * G, seqlen_q b, D] := fun h i => rot b (pos i) fun d => q[b, i, h, d]
      let attn : Attn 𝕜 Hk G D (seqlen_q b) (Lc + Ln) :=
        { q, k, v, scale_softmax, window_size_left, window_size_right, softcap,
          alibi_slopes := alibi_slopes.map (·[b]) }
      -- split `s` covers the keys `[s · n, (s + 1) · n)`
      let inSplit : Tensor Bool [Hk * G, seqlen_q b, Lc + Ln] := fun _ _ j =>
        s * splitLen ≤ j ∧ (j : ℕ) < (s + 1) * splitLen
      let sees := visible(attn) ⊓ inSplit
      (attention(attn, sees), sees)
    { oaccum := fun s b => (out b s).1.o
      softmax_lseaccum := fun s b => (out b s).1.softmax_lse
      softmax_lse := fun b h i =>
        if h0 : 0 < Nsplit then
          let s0 : Fin Nsplit := ⟨0, h0⟩
          let lse := (out b s0).1.softmax_lse[h, i]
          let keys : Finset (Fin (cache_seqlens[b] + Ln)) := {j | (out b s0).2[h, i, j] = true}
          if keys.Nonempty then ((WithBot.unbotD 0 lse : 𝕜) : WithTop 𝕜) else ⊤
        else ⊤ }
  -- `BlockInfo` with `cu_seqlens_q`, `cu_seqlens_k` given (varlen) or not; the cache row of
  -- sequence `b` (`cache_batch_idx[b]` when given) or its pages (`block_table`); with one split
  -- (`Split`, `num_splits > 1`) the outputs at `o_ptr` and at `softmax_lse_ptr` as
  -- `get_lse_tile` stores it
  -- the cache an output only where the launch appends to it (`appends`, tied to `Append_KV`):
  -- else no keys are appended (`Ln = 0`), the launch leaves it as it was (`f_machine_of_Ln_zero`)
  -- and it is among the inputs only, its cells the frame's
  Layout :=
    let layout (withCache withSplits : Bool) : Option (Spec.Layout State In Out) :=
      with (params, Kernel_traits, Is_causal, Is_local, Has_alibi,
               Is_even_MN, Is_even_K, Is_softcap, Split, Append_KV)
        { inputs := [
            { tensor := input.q[b, i, h, d]
              var    := params.q_ptr
              layout := (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.q_row_stride
                         else b * params.q_batch_stride)
                        + i * params.q_row_stride + h * params.q_head_stride + d },
            { tensor := seqlen_q[b]
              var    := (if params.cu_seqlens_q then
                           params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b]
                         else params.seqlen_q) },
            { tensor := input.cache_seqlens[b]
              var    := ((if params.seqused_k then params.seqused_k[b]
                         else if params.cu_seqlens_k then
                           (if params.is_seqlens_k_cumulative then
                              params.cu_seqlens_k[(b : ℕ) + 1] - params.cu_seqlens_k[b]
                            else params.cu_seqlens_k[b])
                         else params.seqlen_k)
                        - (if params.leftpad_k then params.leftpad_k[b] else 0)) },
            { tensor := input.leftpad_k[b]
              var    := (if params.leftpad_k then params.leftpad_k[b] else 0) },
            -- the pages of each sequence's cache: `mha_fwd_kvcache`'s table (`B` rows of `seqlen_k /
            -- page_block_size` pages, `flash_api.cpp:1306`, `:1337`) or `mha_varlen_fwd`'s (`B` rows
            -- covering `max_seqlen_k` keys, `:649`, `:722`), i.e., `q * page_block_size < seqlen_k`,
            -- 0 past them and without a table
            { tensor := input.block_table[b, q]
              var    := (if params.block_table then
                           (if q * params.page_block_size < params.seqlen_k then
                              params.block_table[b * params.block_table_batch_stride + q]
                            else 0)
                         else 0) },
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
            { tensor := input.knew[b, r, g, d]
              var    := params.knew_ptr
              layout := b * params.knew_batch_stride + r * params.knew_row_stride
                        + g * params.knew_head_stride + d },
            { tensor := input.vnew[b, r, g, d]
              var    := params.vnew_ptr
              layout := b * params.vnew_batch_stride + r * params.vnew_row_stride
                        + g * params.vnew_head_stride + d },
            { tensor := (input.rotary.map Tensor.RotaryTable.cos).entries[p, r]
              var    := params.rotary_cos_ptr
              layout := p * (params.rotary_dim / 2) + r },
            { tensor := (input.rotary.map Tensor.RotaryTable.sin).entries[p, r]
              var    := params.rotary_sin_ptr
              layout := p * (params.rotary_dim / 2) + r },
            { tensor := (input.rotary.map Tensor.RotaryTable.interleaved)
              var    := params.is_rotary_interleaved },
            { tensor := state.k[b, p, g, d]
              var    := params.k_ptr
              layout := if params.block_table then
                          params.block_table[b * params.block_table_batch_stride
                                             + p / params.page_block_size] * params.k_batch_stride
                          + p % params.page_block_size * params.k_row_stride
                          + g * params.k_head_stride + d
                        else
                          (if params.cu_seqlens_k ∧ params.is_seqlens_k_cumulative then
                             params.cu_seqlens_k[b] * params.k_row_stride
                           else
                             (if params.cache_batch_idx then params.cache_batch_idx[b] else b)
                             * params.k_batch_stride)
                          + p * params.k_row_stride + g * params.k_head_stride + d },
            { tensor := state.v[b, p, g, d]
              var    := params.v_ptr
              layout := if params.block_table then
                          params.block_table[b * params.block_table_batch_stride
                                             + p / params.page_block_size] * params.v_batch_stride
                          + p % params.page_block_size * params.v_row_stride
                          + g * params.v_head_stride + d
                        else
                          (if params.cu_seqlens_k ∧ params.is_seqlens_k_cumulative then
                             params.cu_seqlens_k[b] * params.v_row_stride
                           else
                             (if params.cache_batch_idx then params.cache_batch_idx[b] else b)
                             * params.v_batch_stride)
                          + p * params.v_row_stride + g * params.v_head_stride + d },
            -- the problem's shape as `set_params_fprop` sets it (`flash_api.cpp:113`); with GQA
            -- decoding's swap (`seqlenq_ngroups_swapped`) the heads are the key heads and the queries
            -- their groups (`:431`, `:622`, `:1311`)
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
            -- the cache's rows: `k_cache`'s, or its pages times their size (`flash_api.cpp:1306`)
            { tensor := Cap
              var    := params.seqlen_k },
            { holds := params.d_rounded = (if params.d ≤ 128 then (params.d + 31) / 32 * 32
                                           else (params.d + 63) / 64 * 64) },
            { holds := params.seqlen_q_rounded = (params.seqlen_q + 127) / 128 * 128 ∧
                       params.seqlen_k_rounded = (params.seqlen_k + 127) / 128 * 128 },
            { tensor := (input.scale_softmax / log 2)
              var    := params.scale_softmax_log2 },
            { tensor := (decide (input.window_size_left < 0 ∧ input.window_size_right = 0))
              var    := params.is_causal },
            -- the instance's flags as the split dispatch takes them from the launch (`run_mha_fwd_splitkv_dispatch`,
            -- `flash_fwd_launch_template.h:112`-`:116`, `flash_fwd_kernel`'s too): local where a window bounds the
            -- keys and the launch is not causal (else both windows none), ALiBi where its slopes are given,
            -- softcapping where `softcap > 0`
            { holds := (if Is_local then 1
                        else if Is_causal then params.window_size_right = 0
                        else params.window_size_left < 0 ∧ params.window_size_right < 0) },
            { tensor := input.alibi_slopes.isSome
              var    := Has_alibi },
            { tensor := (decide (input.softcap ≠ 0))
              var    := Is_softcap },
            -- rotary only with appended keys (`flash_api.cpp:1463`: its cos and sin need the new keys, whose pointer
            -- `Append_KV` is, `flash_fwd_launch_template.h:114`); when present, `rotary_dim % 16 = 0`
            -- (`flash_api.cpp:1468`) and PyTorch CUDA tensor pointers are 16-byte aligned (`:1481`, `:1482`);
            -- else none, its dimension 0 (`:1485`) and its tables' pointers the zeroed parameters'
            -- (`set_params_fprop`'s `params = {}`)
            { holds := (if Append_KV then
                          params.rotary_dim % 16 = 0 ∧
                          params.rotary_cos_ptr % 16 = 0 ∧ params.rotary_sin_ptr % 16 = 0
                        else params.rotary_dim = 0 ∧ params.rotary_cos_ptr = 0 ∧ params.rotary_sin_ptr = 0) },
            -- splits: `Split` where there are several (`run_flash_splitkv_fwd`'s switch,
            -- `flash_fwd_launch_template.h:113`), each of `n_blocks_per_split` key blocks (`:530`)
            { holds := (if Split then 1 < params.num_splits else params.num_splits ≤ 1) },
            -- at most 128 splits (`set_params_splitkv`'s `TORCH_CHECK(params.num_splits <= 128)`, `flash_api.cpp:343`)
            { holds := params.num_splits ≤ 128 },
            -- the accumulators allocated only for several splits (`set_params_splitkv`, `flash_api.cpp:337`)
            { holds := (if Split then 1 else params.oaccum_ptr = 0 ∧ params.softmax_lseaccum_ptr = 0) },
            -- with several splits the LSE at `softmax_lse_ptr` is the combine kernel's output, not
            -- this kernel's (`mha_fwd_kvcache` allocates it, `flash_api.cpp:1371`)
            { holds := (if Split then params.softmax_lse_ptr ≠ 0 else 1) },
            { tensor := Nsplit
              var    := (if Split then params.num_splits else 1) },
            { tensor := input.splitLen
              var    := (((params.seqlen_k + Kernel_traits.kBlockN - 1) / Kernel_traits.kBlockN
                          + (if Split then params.num_splits else 1) - 1)
                         / (if Split then params.num_splits else 1) * Kernel_traits.kBlockN) },
            -- appended keys (`Append_KV` where `knew_ptr` is given, `:114`) and rotary as
            -- `mha_fwd_kvcache` sets them (`:1414`, `:1455`)
            { holds := (if Append_KV then params.knew_ptr ≠ 0 else params.knew_ptr = 0 ∧ params.seqlen_knew = 0) },
            { tensor := Ln
              var    := params.seqlen_knew },
            { tensor := appends
              var    := Append_KV },
            { tensor := (if input.rotary.isSome then 2 * R2 else 0)
              var    := params.rotary_dim },
            -- pages of a multiple of 256 rows, else rows of size 1 (`:610`, `:1287`)
            { holds := (if params.block_table then 0 < params.page_block_size ∧ params.page_block_size % 256 = 0
                        else params.page_block_size = 1) },
            -- the LSE unpadded only by `mha_varlen_fwd` (`:718`), which passes `cu_seqlens_k`; its queries
            -- then the batch's (`total_q`, `:705`); the flags `bool`s (`flash.h:136`, set at `:169`, `:1451`)
            { holds := params.unpadded_lse ≤ 1 ∧ params.seqlenq_ngroups_swapped ≤ 1 ∧ params.is_bf16 ≤ 1 ∧
                       params.is_seqlens_k_cumulative ≤ 1 },
            { holds := (if params.unpadded_lse then params.cu_seqlens_k ≠ 0 ∧ params.is_seqlens_k_cumulative = 1
                        else 1) },
            -- the lengths not prefix sums only from `mha_fwd_kvcache` given `seqlens_k`, `cu_seqlens_k` then its
            -- pointer (`:1449`, `:1451`; `set_params_fprop` sets the flag, `:169`) and `seqused_k` null (`:1383`);
            -- new keys only with `seqlens_k` (`:1396`)
            { holds := (if params.is_seqlens_k_cumulative then 1 else params.cu_seqlens_k ≠ 0 ∧ params.seqused_k = 0) },
            { holds := (if params.knew_ptr then params.cu_seqlens_k ≠ 0 ∧ params.is_seqlens_k_cumulative = 0 ∧ params.seqused_k = 0 else 1) },
            -- the swap only in `mha_varlen_fwd` too, which then gives no `cu_seqlens_q` (`:627`, `:717`);
            -- `cu_seqlens_q` only from it; one split of an unpadded LSE only with paged KV (`:730`, `:771`)
            { holds := (if params.seqlenq_ngroups_swapped then params.unpadded_lse = 1 ∧ params.cu_seqlens_q = 0
                        else 1) },
            { holds := (if params.cu_seqlens_q then params.unpadded_lse = 1 else 1) },
            { holds := (if params.unpadded_lse ∧ params.seqlenq_ngroups_swapped = 0 then params.cu_seqlens_q ≠ 0
                        else 1) },
            { holds := (if Split then 1 else if params.unpadded_lse then params.block_table ≠ 0 else 1) },
            { holds := 0 ≤ params.seqlen_k ∧ 0 ≤ params.total_q ∧ 0 < params.h_k },
            -- varlen: `cu_seqlens_q`, `cu_seqlens_k` the lengths' prefix sums from 0 (`flash_attn_interface.py:1435`,
            -- `flash_api.cpp:652`, `:653`; `seqlens_k` when not cumulative, `:1432`, `:1449`), `seqused_k` (`:545`,
            -- `:659`), `leftpad_k` (`:746`, `:1458`, `flash_attn_interface.py:1567`), `cache_batch_idx` (`:1563`),
            -- as `flash_fwd_kernel_spec`'s (`:163`-`:191`)
            { tensor := (fun (_ : Fin B) => true)[b]
              var    := (if params.cu_seqlens_q then
                           (if 0 ≤ params.cu_seqlens_q[b] ∧
                               params.cu_seqlens_q[b] ≤ params.cu_seqlens_q[(b : ℕ) + 1] ∧
                               params.cu_seqlens_q[(b : ℕ) + 1] ≤ params.total_q ∧
                               params.cu_seqlens_q[(b : ℕ) + 1] - params.cu_seqlens_q[b] ≤ params.seqlen_q
                            then 1 else 0)
                         else 1) },
            { tensor := (fun (_ : Fin B) => true)[b]
              var    := (if params.cu_seqlens_k then
                           (if params.is_seqlens_k_cumulative then
                              (if 0 ≤ params.cu_seqlens_k[b] ∧
                                  params.cu_seqlens_k[b] ≤ params.cu_seqlens_k[(b : ℕ) + 1] ∧
                                  params.cu_seqlens_k[(b : ℕ) + 1] - params.cu_seqlens_k[b] ≤ params.seqlen_k
                               then 1 else 0)
                            else
                              (if 0 ≤ params.cu_seqlens_k[b] ∧ params.cu_seqlens_k[b] ≤ params.seqlen_k
                               then 1 else 0))
                         else 1) },
            { tensor := (fun (_ : Fin B) => true)[b]
              var    := (if params.seqused_k then
                           (if 0 ≤ params.seqused_k[b] ∧
                               params.seqused_k[b] ≤ (if params.cu_seqlens_k ∧ params.is_seqlens_k_cumulative then
                                                        params.cu_seqlens_k[(b : ℕ) + 1] - params.cu_seqlens_k[b]
                                                      else if params.cu_seqlens_k then params.cu_seqlens_k[b]
                                                      else params.seqlen_k)
                            then 1 else 0)
                         else 1) },
            { tensor := (fun (_ : Fin B) => true)[b]
              var    := (if params.leftpad_k then
                           (if 0 ≤ params.leftpad_k[b] ∧
                               (if params.cu_seqlens_k ∧ params.is_seqlens_k_cumulative then
                                  params.cu_seqlens_k[b] + params.leftpad_k[b] ≤ params.cu_seqlens_k[(b : ℕ) + 1]
                                else 1)
                            then 1 else 0)
                         else 1) },
            { tensor := (fun (_ : Fin B) => true)[b]
              var    := (if params.cache_batch_idx then (if 0 ≤ params.cache_batch_idx[b] then 1 else 0) else 1) },
            { holds := params.d ≤ Kernel_traits.kHeadDim ∧
                       (if Is_even_K then params.d = Kernel_traits.kHeadDim else 1) },
            -- rows aligned to 16 bytes, as the kernel's 128-bit copies of Q, K, V, the new keys and its
            -- stores of O need (as `flash_fwd_kernel_spec`'s)
            { holds := params.q_ptr % 16 = 0 ∧ params.k_ptr % 16 = 0 ∧ params.v_ptr % 16 = 0 ∧
                       params.o_ptr % 16 = 0 ∧ params.oaccum_ptr % 16 = 0 ∧ params.knew_ptr % 16 = 0 ∧
                       params.vnew_ptr % 16 = 0 },
            { holds := params.q_batch_stride % 8 = 0 ∧ params.q_row_stride % 8 = 0 ∧
                       params.q_head_stride % 8 = 0 ∧ params.k_batch_stride % 8 = 0 ∧
                       params.k_row_stride % 8 = 0 ∧ params.k_head_stride % 8 = 0 ∧
                       params.v_batch_stride % 8 = 0 ∧ params.v_row_stride % 8 = 0 ∧
                       params.v_head_stride % 8 = 0 ∧ params.o_batch_stride % 8 = 0 ∧
                       params.o_row_stride % 8 = 0 ∧ params.o_head_stride % 8 = 0 ∧
                       params.knew_batch_stride % 8 = 0 ∧ params.knew_row_stride % 8 = 0 ∧
                       params.knew_head_stride % 8 = 0 ∧ params.vnew_batch_stride % 8 = 0 ∧
                       params.vnew_row_stride % 8 = 0 ∧ params.vnew_head_stride % 8 = 0 },
            -- the strides PyTorch strides, not negative (`flash_api.cpp:83`, `:94`, `:1419`)
            { holds := 0 ≤ params.q_batch_stride ∧ 0 ≤ params.q_row_stride ∧ 0 ≤ params.q_head_stride ∧
                       0 ≤ params.k_batch_stride ∧ 0 ≤ params.k_row_stride ∧ 0 ≤ params.k_head_stride ∧
                       0 ≤ params.v_batch_stride ∧ 0 ≤ params.v_row_stride ∧ 0 ≤ params.v_head_stride ∧
                       0 ≤ params.o_batch_stride ∧ 0 ≤ params.o_row_stride ∧ 0 ≤ params.o_head_stride ∧
                       0 ≤ params.knew_batch_stride ∧ 0 ≤ params.knew_row_stride ∧ 0 ≤ params.knew_head_stride ∧
                       0 ≤ params.vnew_batch_stride ∧ 0 ≤ params.vnew_row_stride ∧ 0 ≤ params.vnew_head_stride },
            -- even blocks only without varlen, left padding or used lengths and of whole blocks: the
            -- split-KV dispatch (`flash_fwd_launch_template.h:108`) as fixed for flash-attention#3075
            -- (`benchmarks/BugReports/FA2/3075/issue.md`), which takes the masked kernel with them
            { holds := (if Is_even_MN then
                          params.cu_seqlens_q = 0 ∧ params.cu_seqlens_k = 0 ∧
                          params.leftpad_k = 0 ∧ params.seqused_k = 0 ∧
                          params.seqlen_k % Kernel_traits.kBlockN = 0 ∧
                          params.seqlen_q % Kernel_traits.kBlockM = 0
                        else 1) },
            -- a paged cache without left padding or a cache index (`flash_api.cpp:1288`, `:1453`,
            -- `:742`); its table's batch stride a PyTorch stride, not negative (`:723`, `:1504`)
            { holds := (if params.block_table then
                          params.leftpad_k = 0 ∧ params.cache_batch_idx = 0 ∧
                          0 ≤ params.block_table_batch_stride
                        else 1) },
            -- the page size a tensor's dimension (`kcache.size(1)` paged, else 1: `flash_api.cpp:1304`, `:612`;
            -- 0 where the launch sets none), not negative
            { holds := 0 ≤ params.page_block_size },
            -- a paged cache's table entries the pages of `K` and `V` (`k_batch_stride` apart from
            -- `k_ptr`), not negative; their values not checked by `mha_fwd_kvcache` (`flash_api.cpp:1285`-
            -- `:1337`: the table's dtype, contiguity and shape). The entry this `∀`'s trigger, and its
            -- definition's (`Spec.trigger`)
            { tensor := (fun (b : Fin B) (q : Fin Cap) => decide (0 ≤ trigger input.block_table[b, q]))[b, q]
              var    := 1 },
            -- the index arrays the views read in the address space, as the tensors the host checks the
            -- shapes of are: `block_table` (`B` rows of `seqlen_k / page_block_size` pages in
            -- `mha_fwd_kvcache`, `seqlen_k` their rows, `:1306`, `:1337`), `cache_batch_idx` (`B`, with the shape check of
            -- `benchmarks/BugReports/FA2/3097/issue.md`), `leftpad_k` (`:746`, `:1458`),
            -- `cu_seqlens_k` as `mha_fwd_kvcache`'s `seqlens_k` (`B`, `:1432`) or `mha_varlen_fwd`'s
            -- (`B + 1`, `:653`), `cu_seqlens_q` (`:652`), `seqused_k` (`:659`)
            { holds := (if params.block_table ∧ (params.cu_seqlens_k = 0 ∨ params.is_seqlens_k_cumulative = 0) then
                          params.seqlen_k % params.page_block_size = 0
                        else 1) },
            { holds := (if params.block_table then
                          params.block_table + ((params.b - 1) * params.block_table_batch_stride
                                                + (params.seqlen_k + params.page_block_size - 1) / params.page_block_size) ≤ 18446744073709551616
                        else 1) },
            { holds := (if params.cache_batch_idx then params.cache_batch_idx + params.b ≤ 18446744073709551616 else 1) },
            { holds := (if params.leftpad_k then params.leftpad_k + params.b ≤ 18446744073709551616 else 1) },
            { holds := (if params.cu_seqlens_k then
                          params.cu_seqlens_k + (if params.is_seqlens_k_cumulative then params.b + 1 else params.b) ≤ 18446744073709551616
                        else 1) },
            { holds := (if params.cu_seqlens_q then params.cu_seqlens_q + (params.b + 1) ≤ 18446744073709551616 else 1) },
            { holds := (if params.seqused_k then params.seqused_k + params.b ≤ 18446744073709551616 else 1) },
            { holds := (if params.cu_seqlens_q then params.cu_seqlens_q[params.b] ≤ params.total_q else 1) },
            -- no dropout: the kernel has none (`:1004`); the callers pass none, but `mha_varlen_fwd` with
            -- paged KV (`:771`) does not check it
            { tensor := (1 : 𝕜)
              var    := params.p_dropout },
            { tensor := (1 : 𝕜)
              var    := params.rp_dropout },
            { tensor := (255 : ℕ)
              var    := params.p_dropout_in_uint8_t },
            { tensor := input.scale_softmax
              var    := params.scale_softmax_rp_dropout },
            -- `P`, the RNG state and block masks are not read
            { holds := params.p_ptr = 0 ∧ params.blockmask = 0 ∧ (params.rng_state = 0 ∨ params.rng_state ≠ 0) },
            { grid := ((params.seqlen_q + Kernel_traits.kBlockM - 1) / Kernel_traits.kBlockM,
                       (if Split then params.num_splits else params.b),
                       (if Split then params.b * params.h else params.h)) },
            { block := (Kernel_traits.kNWarps * 32, 1, 1) } ] ++
          (match withSplits with
           | true => [{ holds := Split ≠ 0 }]
           | false => [{ holds := Split = 0 }])

          -- oaccum: with splits each one's f32 output, combined by `flash_fwd_splitkv_combine_kernel`, an intermediate
          -- result; with one, the output `o` (bf16 or fp16) at `o_ptr`, as `flash_fwd_kernel`'s `o` (`scaled` by its
          -- magnitudes; the kvcache test's `out` against a low-precision run, tests/test_flash_attn.py:2140): bf16 `5e-2`
          -- by the rule `flash_fwd_kernel`'s `o` took (its estimate's worst case over `Pre`, 4.63% of the magnitude on
          -- the one-split instance, 2026-11-20; `Pre` not narrowed), fp16 PyTorch's default of its format. softmax_lseaccum: f32 either way, the output `softmax_lse` with one split
          -- (no test compares it: rtol PyTorch's fp32 default `1.3e-6`, atol `2e-2` as `flash_fwd_kernel`'s
          -- `softmax_lse`, its row sum's worst case), that bound with splits too.
          -- k: the cache's appended keys, rotated (`rotary.h`); the test's `allclose(k_cache, k_cache_ref, rtol=1e-3,
          -- atol=1e-3)` (tests/test_flash_attn.py:2138) compares two results stored in the format (`k_ro =
          -- apply_rotary_emb(…)`, :2035, flash_attn's rotary kernel, f32 then the format), not the exact value, which the
          -- store's own rounding in bf16 (`2^-8`) is past: by format, bf16 PyTorch's default of its format (`rtol 1.6e-2`,
          -- `atol 1e-5`), fp16 the test's (its rounding `2^-11` below it) (the user's choice, 2026-11-20); v: copied,
          -- `torch.equal` (:2139)
          outputs := [
            { tensor := output.oaccum[s, b, h, i, d]
              tolerance := (.byFormat [(.fp32, .intermediate), (.bf16, .scaled (5 / 100) (1 / 100000)),
                                       (.fp16, .scaled (1 / 1000) (1 / 100000))])
              scale := (flash_fwd_splitkv_kernel_scale old(state) input)[s, b, h, i, d]
              var    := (if Split then params.oaccum_ptr else params.o_ptr)
              layout := if Split then
                          (((s * params.b + b) * params.h + h) * params.seqlen_q + i) * params.d_rounded
                          + d
                        else
                          (if params.cu_seqlens_q then params.cu_seqlens_q[b] * params.o_row_stride
                           else b * params.o_batch_stride)
                          + i * params.o_row_stride + h * params.o_head_stride + d } ] ++
          (match withSplits with
           | true => [
            { tensor := output.softmax_lseaccum[s, b, h, i]
              tolerance := (.allclose (2 / 100) (13 / 10000000))
              var    := params.softmax_lseaccum_ptr
              layout := ((s * params.b + b) * params.h + h) * params.seqlen_q + i } ]
           | false => [
            { tensor := output.softmax_lse[b, h, i]
              tolerance := (.allclose (2 / 100) (13 / 10000000))
              var    := params.softmax_lse_ptr
              layout := if params.seqlenq_ngroups_swapped then
                          (h * params.seqlen_q + i) * params.b + b
                        else if params.unpadded_lse then
                          h * params.total_q + i
                          + (if params.cu_seqlens_q then params.cu_seqlens_q[b]
                             else b * params.seqlen_q)
                        else (b * params.h + h) * params.seqlen_q + i } ]) ++
          (match withCache with
           | false => []
           | true => [
            { tensor := state.k[b, p, g, d]
              tolerance := (.byFormat [(.bf16, .allclose (1 / 100000) (16 / 1000)), (.fp16, .allclose (1 / 1000) (1 / 1000))])
              var    := params.k_ptr
              layout := if params.block_table then
                          params.block_table[b * params.block_table_batch_stride
                                             + p / params.page_block_size] * params.k_batch_stride
                          + p % params.page_block_size * params.k_row_stride
                          + g * params.k_head_stride + d
                        else
                          (if params.cu_seqlens_k ∧ params.is_seqlens_k_cumulative then
                             params.cu_seqlens_k[b] * params.k_row_stride
                           else
                             (if params.cache_batch_idx then params.cache_batch_idx[b] else b)
                             * params.k_batch_stride)
                          + p * params.k_row_stride + g * params.k_head_stride + d },
            { tensor := state.v[b, p, g, d]
              var    := params.v_ptr
              layout := if params.block_table then
                          params.block_table[b * params.block_table_batch_stride
                                             + p / params.page_block_size] * params.v_batch_stride
                          + p % params.page_block_size * params.v_row_stride
                          + g * params.v_head_stride + d
                        else
                          (if params.cu_seqlens_k ∧ params.is_seqlens_k_cumulative then
                             params.cu_seqlens_k[b] * params.v_row_stride
                           else
                             (if params.cache_batch_idx then params.cache_batch_idx[b] else b)
                             * params.v_batch_stride)
                          + p * params.v_row_stride + g * params.v_head_stride + d } ]) }
    match appends, decide (1 < Nsplit) with
    | true, true => layout true true
    | true, false => layout true false
    | false, true => layout false true
    | false, false => layout false false

/-- Without appended keys the launch leaves the cache as it was: where the layout lists it among the
inputs only (`Append_KV` false, so `seqlen_knew = 0`), the frame keeping its cells is the state. -/
theorem f_machine_of_Ln_zero (appends : Bool) (hLn : Ln = 0) (state : State) (input : In) :
    (flash_fwd_splitkv_kernel_spec (𝕜 := 𝕜) B Hk G D seqlen_q Ln Cap Ro R2 Nsplit appends).f_machine
      state input = state := by
  subst hLn
  rcases state with ⟨k, v⟩
  simp only [flash_fwd_splitkv_kernel_spec, KVCache.mk.injEq]
  constructor <;> funext b x <;> rfl

end

/-! ## `flash_fwd_splitkv_combine_kernel` (`:49`)

`softmax_lse = logsumexp(lse_s)` and `o = softmax(lse_s) @ o_s` over the splits `s`: the splits
weighted by `exp(lse_s - softmax_lse)`, a split with `lse_s = -∞` having weight `0`. -/

structure flash_fwd_splitkv_combine_kernel_In (𝕜 : Type) (Nsplit B H D Lq : ℕ) where
  oaccum : Tensor 𝕜 [Nsplit, B, H, Lq, D]
  softmax_lseaccum : Tensor (WithBot 𝕜) [Nsplit, B, H, Lq]

structure flash_fwd_splitkv_combine_kernel_Out (𝕜 : Type) (B H D Lq : ℕ) where
  o : Tensor 𝕜 [B, Lq, H, D]
  softmax_lse : Tensor (WithBot 𝕜) [B, H, Lq]

/-- The magnitude `o`'s rounding errors are relative to (`lean/ErrorBound/Magnitude.design.md`): the splits' outputs
weighted as `o` weighs them, each by its magnitude, `softmax(lse_s) @ |o_s|`, which cancellation across the splits does
not shrink; `o`'s `scaled` tolerance's scale, indexed as `o` (as FA3's `FlashAttnFwdCombine_In.scale`). -/
def flash_fwd_splitkv_combine_kernel_In.scale {Nsplit B H D Lq : ℕ}
    (input : flash_fwd_splitkv_combine_kernel_In 𝕜 Nsplit B H D Lq) : Tensor 𝕜 [B, Lq, H, D] :=
  let lse_s : Tensor (WithBot 𝕜) [B, H, Lq, Nsplit] := fun b h i s => input.softmax_lseaccum[s, b, h, i]
  let o_s : Tensor 𝕜 [B, H, Lq, Nsplit, D] := fun b h i s => input.oaccum[s, b, h, i]
  let magnitude : Tensor 𝕜 [B, H, Lq, D] := Tensor.softmax(lse_s) @ |o_s|
  fun b i h => magnitude[b, h, i]

section
variable (Nsplit B H D Lq : ℕ)

local notation "In" => flash_fwd_splitkv_combine_kernel_In 𝕜 Nsplit B H D Lq
local notation "Out" => flash_fwd_splitkv_combine_kernel_Out 𝕜 B H D Lq

@[kernel "flash::flash_fwd_splitkv_combine_kernel"]
def flash_fwd_splitkv_combine_kernel_spec : KernelSpec In Out where
  -- oaccum: each split's output, a convex combination of `v`'s rows (`flash_fwd_splitkv_kernel`);
  -- softmax_lseaccum: each split's logsumexp (`flash_fwd_splitkv_kernel_spec`'s Pre: `|q|, |k| ≤ sigmaRange`,
  -- `scale_softmax ≤ 1`, `alibi_slopes ≤ 0.3`), its finite values within the scores' `D · sigmaRange²` (`D ≤ 256`,
  -- tests/test_flash_attn.py:1885) less the ALiBi bias's `0.3 · (seqlen_q + seqlen_k)` and plus `log(seqlen_k) < 12`
  -- (`seqlen_q ≤ 16` where `seqlen_k = 128 · 1024`, the largest, :1902)
  Pre _ (input : In) : Prop := (∀ s b h i d, |input.oaccum s b h i d| ≤ sigmaRange) ∧
    ∀ s b h i (x : 𝕜), input.softmax_lseaccum s b h i = x →
      -(256 * sigmaRange * sigmaRange + 3 / 10 * (2 ^ 17 + 16)) ≤ x ∧ x ≤ 256 * sigmaRange * sigmaRange + 12
  f_math _ (input : In) : Out :=
    let { oaccum, softmax_lseaccum } := input
    -- the splits last
    let lse_s : Tensor (WithBot 𝕜) [B, H, Lq, Nsplit] := fun b h i s => softmax_lseaccum[s, b, h, i]
    let o_s : Tensor 𝕜 [B, H, Lq, Nsplit, D] := fun b h i s => oaccum[s, b, h, i]
    let o : Tensor 𝕜 [B, H, Lq, D] := Tensor.softmax(lse_s) @ o_s
    { o := fun b i h => o[b, h, i]
      softmax_lse := Tensor.logsumexp(lse_s) }
  -- the output padded (the varlen forward splits only with `seqlenq_ngroups_swapped`); launched
  -- only with splits, `Log_max_splits` the fewest bits holding their count
  -- (`flash_fwd_launch_template.h:136`, `:143`), on `cdiv(b · h · seqlen_q, kBlockM)` CTAs
  -- (`:141`) of `kNThreads = kNWarps * 32` threads (`kernel_traits.h:64`)
  Layout := with (params, Kernel_traits, kBlockM, Log_max_splits, Is_even_K)
    { inputs := [
        { tensor := input.oaccum[s, b, h, i, d]
          var    := params.oaccum_ptr
          layout := (((s * params.b + b) * params.h + h) * params.seqlen_q + i) * params.d_rounded
                    + d },
        { tensor := input.softmax_lseaccum[s, b, h, i]
          var    := params.softmax_lseaccum_ptr
          layout := ((s * params.b + b) * params.h + h) * params.seqlen_q + i },
        { tensor := B
          var    := params.b },
        { tensor := H
          var    := params.h },
        { tensor := D
          var    := params.d },
        { tensor := Lq
          var    := params.seqlen_q },
        { tensor := Nsplit
          var    := params.num_splits },
        { holds := params.d_rounded = (if params.d ≤ 128 then (params.d + 31) / 32 * 32
                                       else (params.d + 63) / 64 * 64) },
        -- `is_even_K` as the split-KV kernel's (`:109`), launched with its params
        { holds := params.d ≤ Kernel_traits.kHeadDim ∧
                   (if Is_even_K then params.d = Kernel_traits.kHeadDim else 1) },
        -- rows aligned to 16 bytes, as `flash_fwd_splitkv_kernel_spec`'s
        { holds := params.o_ptr % 16 = 0 ∧ params.oaccum_ptr % 16 = 0 },
        { holds := params.o_batch_stride % 8 = 0 ∧ params.o_row_stride % 8 = 0 ∧
                   params.o_head_stride % 8 = 0 },
        { holds := params.unpadded_lse ≤ 1 ∧ params.seqlenq_ngroups_swapped ≤ 1 },
        { holds := 1 < params.num_splits ∧ params.num_splits ≤ 2 ^ Log_max_splits },
        { grid := ((params.b * params.h * params.seqlen_q + kBlockM - 1) / kBlockM, 1, 1) },
        { block := (Kernel_traits.kNWarps * 32, 1, 1) } ]

      -- o: the kvcache test's `max |out - out_ref| ≤ mult · max |out_pt - out_ref| + 1e-5` (tests/test_flash_attn.py:2140)
      -- against a low-precision PyTorch run; `scaled` by the splits' magnitudes (`input.scale`), each format PyTorch's
      -- default (bf16 `1.6e-2`, fp16 `1e-3`), floor `1e-5`, as FA3's `FlashAttnFwdCombine`. softmax_lse: no test
      -- compares it, PyTorch's fp32 default (rtol `1.3e-6`, atol `1e-5`)
      outputs := [
        { tensor := output.o[b, i, h, d]
          tolerance := (.byFormat [(.bf16, .scaled (16 / 1000) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000))])
          scale := input.scale[b, i, h, d]
          var    := params.o_ptr
          layout := b * params.o_batch_stride + i * params.o_row_stride
                    + h * params.o_head_stride + d },
        { tensor := output.softmax_lse[b, h, i]
          tolerance := (.allclose (1 / 100000) (13 / 10000000))
          var    := params.softmax_lse_ptr
          layout := if params.seqlenq_ngroups_swapped then (h * params.seqlen_q + i) * params.b + b
                    else if params.unpadded_lse then (h * params.b + b) * params.seqlen_q + i
                    else (b * params.h + h) * params.seqlen_q + i } ] }

end

end CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template
