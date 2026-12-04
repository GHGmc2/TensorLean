import CUDA.flash_attention_3.src.hopper.flash

/-!
# `flash_attention_3/src/hopper/flash_fwd_kernel_sm90.h`

## `FlashAttnFwdSm90` (`:28`)

`forward`: `knew`, `vnew` appended to the cache (`AppendKV`), then the output and log-sum-exp of
every row per split (one split without `Split`).
-/

noncomputable section

namespace CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90

open Spec flash Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

open Layout.Expr in
/-- The split of key `j` in row `i` of head `h` of a problem of `seqlen_q` rows and `seqlen_k` keys
(the appended ones too) among `numSplits`, as `BlockMN::get_n_block_min_max` gives each split its
key blocks (`block.h:14`): the blocks `[n_block_min, n_block_max)` the query block of row `i` sees
(its causal or local window, its chunks), cut into runs of
`cdiv(n_block_max - n_block_min, numSplits)`; a key outside them is masked, its split any (`0`).
With `PackGQA`, query block `m_block` holds the rows `i * qpk + h % qpk` of a group's `qpk` heads. -/
def keySplitOf (Is_causal Is_local PackGQA kBlockM kBlockN qpk window_size_left window_size_right
    attention_chunk seqlen_q seqlen_k numSplits h i j : Layout.Expr) : Layout.Expr :=
  let min (a b : Layout.Expr) := ite (lt a b) a b
  let max (a b : Layout.Expr) := ite (lt a b) b a
  -- `div_floor` (`utils.h`) by a positive `c`
  let divFloor (a c : Layout.Expr) := ite (lt a 0) ((a - c + 1) / c) (a / c)
  let m_block := ite PackGQA (i * qpk + h % qpk) i / kBlockM
  let m_idx_max := ite PackGQA (((m_block + 1) * kBlockM - 1) / qpk + 1) ((m_block + 1) * kBlockM)
  let m_idx_min := ite PackGQA (m_block * kBlockM / qpk) (m_block * kBlockM)
  let n_idx := m_idx_max + seqlen_k - seqlen_q
  let n_idx_right := ite Is_local (n_idx + window_size_right) n_idx
  let n_idx_right := ite (and Is_local (lt 0 attention_chunk))
    (min n_idx_right (divFloor (n_idx - 1) attention_chunk * attention_chunk + attention_chunk))
    n_idx_right
  let n_block_max := ite (or Is_causal Is_local)
    (min ((seqlen_k + kBlockN - 1) / kBlockN) ((n_idx_right + kBlockN - 1) / kBlockN))
    ((seqlen_k + kBlockN - 1) / kBlockN)
  let n_idx := m_idx_min + seqlen_k - seqlen_q
  let n_idx_left := ite (lt 0 attention_chunk)
    (max (n_idx - window_size_left) (divFloor n_idx attention_chunk * attention_chunk))
    (n_idx - window_size_left)
  let n_block_min := ite Is_local (max 0 (n_idx_left / kBlockN)) 0
  let per := ite (le n_block_max n_block_min) 0
    ((n_block_max - n_block_min + numSplits - 1) / numSplits)
  let n_block := j / kBlockN
  ite (and (lt 0 per) (and (le n_block_min n_block) (lt n_block n_block_max)))
    ((n_block - n_block_min) / per) 0

open Layout.Expr in
/-- The blocks of query rows of batch `batch` as the varlen scheduler's metadata holds them
(`get_num_m_blocks`, `flash_prepare_scheduler.cu:81`): `cdiv` by `kBlockM` of its rows `seqused[batch]`,
else `cu_seqlens[batch + 1] - cu_seqlens[batch]`, else `seqlen`; with `PackGQA`, of a group's `qpk`
heads' rows. -/
def varlenBlocksOf (PackGQA kBlockM qpk seqused cu_seqlens seqlen batch : Layout.Expr) : Layout.Expr :=
  let rows := ite seqused (get seqused batch)
    (ite cu_seqlens (get cu_seqlens (batch + 1) - get cu_seqlens batch) seqlen)
  (ite PackGQA (rows * qpk) rows + kBlockM - 1) / kBlockM

section
variable (B Hk G D Dv Ro R2 : ℕ) (seqlen_q seqlen_k seqlen_knew numSplits : Fin B → ℕ)

local notation "In" => BatchFwdIn 𝕜 B Hk G D Dv Ro R2 seqlen_q seqlen_k seqlen_knew numSplits
local notation "State" => FwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k seqlen_knew numSplits

-- the layout's entries elaborate past the default limit (the instance windows' holds took it past 6400000)
set_option maxHeartbeats 12800000 in
@[kernel "flash::FlashAttnFwdSm90"]
def FlashAttnFwdSm90_spec : KernelSpec In Unit State where
  -- q: `torch.randn`, times `softcap / 4` with softcapping (flash-attention
  -- hopper/test_flash_attn.py:193-196), softcap at most 15 (:124); qv, k, v, knew, vnew, the cache:
  -- `torch.randn` (:198, :199, :201, :761-797); softmax_scale_log2: `scale · log₂ e` or
  -- `cap · log₂ e`, below `15 · 1.443 < 22`; softcap_val: `scale / cap`, at most `1 / 15`; the
  -- rotary table's cos, sin within 1
  Pre (state : State) (input : In) : Prop :=
    (∀ b, FwdIn.Valid (input.problem state b)) ∧
    (∀ b i h d, |input.q b i h d| ≤ sigmaRange * 15 / 4) ∧
    (∀ f ∈ input.qv, ∀ b i h e, |f b i h e| ≤ sigmaRange) ∧
    (∀ b j h d, |input.knew b j h d| ≤ sigmaRange) ∧
    (∀ b j h e, |input.vnew b j h e| ≤ sigmaRange) ∧
    (∀ b j h d, |state.k b j h d| ≤ sigmaRange) ∧
    (∀ b j h e, |state.v b j h e| ≤ sigmaRange) ∧
    (1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 22) ∧
    (input.softcap_val = 0 → 1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 1 / 5) ∧
    (0 ≤ input.softcap_val ∧ input.softcap_val ≤ 1 / 15) ∧
    (∀ r ∈ input.rotary, ∀ p n, |r.cos p n| ≤ 1) ∧
    (∀ r ∈ input.rotary, ∀ p n, |r.sin p n| ≤ 1) ∧
    (∀ b, 0 ≤ seqlen_q b ∧ seqlen_q b ≤ 1048576) ∧ ∀ b, 0 ≤ seqlen_k b ∧ seqlen_k b ≤ 1048576
  -- the state after the launch: each problem's cache after appending, and its outputs
  f_machine (state : State) (input : In) : State := batchForward input state
  -- the kernel's own Params (`flash_fwd_kernel_sm90.h`: `mainloop`, `epilogue`, `scheduler`),
  -- filled from the host's (`flash_fwd_launch_template.h:93`, `:134`);
  -- `SeqlenInfo` with `cu_seqlens_q`, `cu_seqlens_k`, `cu_seqlens_knew` given (varlen) or not,
  -- the keys after `leftpad_k[b]` rows; the cache row `kv_batch_idx[b]` or its pages
  -- (`page_table`), the table's row `kv_batch_idx[b]` too where both are given (`mainloop_fwd_sm90_tma_gmma_ws.hpp:646`,
  -- `:699`; `test_flash_attn.py:1022`); `v` row-major (`v_dim_stride = 1`); a problem with one split (`Split`, and
  -- `num_splits_dynamic`, given with varlen) writes `o` and `softmax_lse`; the splits `keySplit`
  -- are the kernel's; fp8 `q`, `k`, `v` their codes times their KV head's scale (`q_descale` …, 1
  -- where not given), as the kernel scales the scores and the output (`mainloop_fwd_sm90_tma_gmma_ws.hpp:1069`)
  Layout := with (mainloop, epilogue, scheduler, hw_info, CollectiveMainloop, kBlockM, Varlen, Split,
                  PackGQA, AppendKV, Is_causal, Is_local, Is_FP8, Has_softcap, HasQv, MaxThreadsPerBlock)
    { inputs := [
        { tensor := input.q[b, i, h, d]
          var    := (mainloop.ptr_Q[((if mainloop.cu_seqlens_q then mainloop.cu_seqlens_q[b] * mainloop.stride_Q[0]
                                     else b * mainloop.stride_Q[3])
                                    + i * mainloop.stride_Q[0] + h * mainloop.stride_Q[2] + d : Layout.Expr)]
                     * (if mainloop.ptr_q_descale then
                          mainloop.ptr_q_descale[(b * mainloop.stride_q_descale[0]
                                                  + h / (mainloop.shape_Q[2] / mainloop.shape_K[2]) * mainloop.stride_q_descale[1] : Layout.Expr)]
                        else 1)) },
        { tensor := input.qv.entries[b, i, h, e]
          var    := mainloop.ptr_Qv
          layout := (if mainloop.cu_seqlens_q then mainloop.cu_seqlens_q[b] * mainloop.stride_Qv[0]
                     else b * mainloop.stride_Qv[3])
                    + i * mainloop.stride_Qv[0] + h * mainloop.stride_Qv[2] + e },
        { tensor := seqlen_q[b]
          var    := (if mainloop.seqused_q then
                       mainloop.seqused_q[b]
                     else if mainloop.cu_seqlens_q then
                       mainloop.cu_seqlens_q[(b : ℕ) + 1] - mainloop.cu_seqlens_q[b]
                     else
                       mainloop.shape_Q[0]) },
        { tensor := seqlen_k[b]
          var    := ((if mainloop.seqused_k then
                        mainloop.seqused_k[b]
                      else if mainloop.cu_seqlens_k then
                        mainloop.cu_seqlens_k[(b : ℕ) + 1] - mainloop.cu_seqlens_k[b]
                      else
                        (if mainloop.ptr_pagetable then
                           mainloop.shape_K[0] * mainloop.shape_pagetable[1]
                         else mainloop.shape_K[0]))
                     - (if mainloop.leftpad_k then mainloop.leftpad_k[b] else 0)) },
        { tensor := seqlen_knew[b]
          var    := (if AppendKV then
                       (if mainloop.cu_seqlens_k_new then
                          mainloop.cu_seqlens_k_new[(b : ℕ) + 1] - mainloop.cu_seqlens_k_new[b]
                        else
                          mainloop.shape_K_new[0])
                     else 0) },
        { tensor := numSplits[b]
          var    := (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                     else mainloop.num_splits) },
        { tensor := input.softmax_scale_log2
          var    := mainloop.softmax_scale_log2 },
        { tensor := input.softcap_val
          var    := mainloop.softcap_val },
        -- softcapping compiled in where `softcap > 0` (`flash_api.cpp:378`), the kernel's `softcap_val`
        -- then `scale / cap > 0`, else `0` (`mainloop_fwd_sm90_tma_gmma_ws.hpp:562`)
        { tensor := (decide (input.softcap_val ≠ 0))
          var    := Has_softcap },
        -- `qv` taken where given (`HasQV_`, `flash_fwd_launch_template.h:213`) in an sm90 instance of
        -- `kHeadDim = 64`, `kHeadDimV ≥ 256`, not fp8 (:214), which the host requires of a given `qv`
        -- (`flash_api.cpp:1029-1032`: `head_size ≤ 64`, `head_size_v ≥ 256`, fp16 or bf16, arch 90)
        { tensor := input.qv.isSome
          var    := HasQv },
        { tensor := input.window_size_left
          var    := mainloop.window_size_left },
        { tensor := input.window_size_right
          var    := mainloop.window_size_right },
        { tensor := input.attention_chunk
          var    := mainloop.attention_chunk_divmod.divisor },
        { tensor := input.knew[b, r, g, d]
          var    := mainloop.ptr_K_new
          layout := (if mainloop.cu_seqlens_k_new then
                       mainloop.cu_seqlens_k_new[b] * mainloop.stride_K_new[0]
                     else
                       b * mainloop.stride_K_new[3])
                    + r * mainloop.stride_K_new[0] + g * mainloop.stride_K_new[2] + d },
        { tensor := input.vnew[b, r, g, e]
          var    := mainloop.ptr_V_new
          layout := (if mainloop.cu_seqlens_k_new then
                       mainloop.cu_seqlens_k_new[b] * mainloop.stride_V_new[0]
                     else
                       b * mainloop.stride_V_new[3])
                    + r * mainloop.stride_V_new[0] + g * mainloop.stride_V_new[2] + e },
        { tensor := input.rotary_cos.entries[p, c]
          var    := mainloop.ptr_rotary_cos
          layout := p * mainloop.stride_rotary_cos[0] + c },
        { tensor := input.rotary_sin.entries[p, c]
          var    := mainloop.ptr_rotary_sin
          layout := p * mainloop.stride_rotary_sin[0] + c },
        { tensor := input.rotary_interleaved
          var    := mainloop.is_rotary_interleaved },
        { tensor := input.rotary_pos.entries[b]
          var    := (if mainloop.seqlens_rotary then
                       mainloop.seqlens_rotary[b]
                     else
                       (if mainloop.seqused_k then
                          mainloop.seqused_k[b]
                        else if mainloop.cu_seqlens_k then
                          mainloop.cu_seqlens_k[(b : ℕ) + 1] - mainloop.cu_seqlens_k[b]
                        else
                          (if mainloop.ptr_pagetable then
                             mainloop.shape_K[0] * mainloop.shape_pagetable[1]
                           else mainloop.shape_K[0]))) },
        { tensor := state.k[b, j, g, d]
          var    := (mainloop.ptr_K[(if mainloop.ptr_pagetable then
                        mainloop.ptr_pagetable[(if mainloop.kv_batch_idx then mainloop.kv_batch_idx[b] else b) * mainloop.stride_pagetable[0]
                                          + (j
                                             + (if mainloop.leftpad_k then mainloop.leftpad_k[b]
                                                else 0))
                                            / mainloop.shape_K[0]]
                        * mainloop.stride_K[3]
                        + (j + (if mainloop.leftpad_k then mainloop.leftpad_k[b] else 0))
                          % mainloop.shape_K[0] * mainloop.stride_K[0]
                        + g * mainloop.stride_K[2] + d
                      else
                        (if mainloop.cu_seqlens_k then
                           mainloop.cu_seqlens_k[b] * mainloop.stride_K[0]
                         else
                           (if mainloop.kv_batch_idx then mainloop.kv_batch_idx[b] else b)
                           * mainloop.stride_K[3])
                        + (if mainloop.leftpad_k then mainloop.leftpad_k[b] * mainloop.stride_K[0]
                           else 0)
                        + j * mainloop.stride_K[0] + g * mainloop.stride_K[2] + d : Layout.Expr)]
                     * (if mainloop.ptr_k_descale then
                          mainloop.ptr_k_descale[(b * mainloop.stride_k_descale[0]
                                                  + g * mainloop.stride_k_descale[1] : Layout.Expr)]
                        else 1)) },
        { tensor := state.v[b, j, g, e]
          var    := (mainloop.ptr_V[(if mainloop.ptr_pagetable then
                        mainloop.ptr_pagetable[(if mainloop.kv_batch_idx then mainloop.kv_batch_idx[b] else b) * mainloop.stride_pagetable[0]
                                          + (j
                                             + (if mainloop.leftpad_k then mainloop.leftpad_k[b]
                                                else 0))
                                            / mainloop.shape_K[0]]
                        * mainloop.stride_V[3]
                        + (j + (if mainloop.leftpad_k then mainloop.leftpad_k[b] else 0))
                          % mainloop.shape_K[0] * mainloop.stride_V[0]
                        + g * mainloop.stride_V[2] + e
                      else
                        (if mainloop.cu_seqlens_k then
                           mainloop.cu_seqlens_k[b] * mainloop.stride_V[0]
                         else
                           (if mainloop.kv_batch_idx then mainloop.kv_batch_idx[b] else b)
                           * mainloop.stride_V[3])
                        + (if mainloop.leftpad_k then mainloop.leftpad_k[b] * mainloop.stride_V[0]
                           else 0)
                        + j * mainloop.stride_V[0] + g * mainloop.stride_V[2] + e : Layout.Expr)]
                     * (if mainloop.ptr_v_descale then
                          mainloop.ptr_v_descale[(b * mainloop.stride_v_descale[0]
                                                  + g * mainloop.stride_v_descale[1] : Layout.Expr)]
                        else 1)) },
        -- a split's partial results where the kernel splits (`is_split`, `epilogue_fwd.hpp:232`), else `o`
        { tensor := state.oaccum[b, s, h, i, e]
          var    := (if Split
                        ∧ (¬ Varlen
                           ∨ (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                               else mainloop.num_splits) > 1) then
                       epilogue.ptr_O_partial
                     else
                       epilogue.ptr_O)
          layout := if Split
                       ∧ (¬ Varlen
                          ∨ (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                              else mainloop.num_splits) > 1) then
                      s * epilogue.stride_O_partial[4]
                      + (if mainloop.cu_seqlens_q then
                           mainloop.cu_seqlens_q[b] * epilogue.stride_O_partial[0]
                         else
                           b * epilogue.stride_O_partial[3])
                      + i * epilogue.stride_O_partial[0] + h * epilogue.stride_O_partial[2] + e
                    else
                      (if mainloop.cu_seqlens_q then mainloop.cu_seqlens_q[b] * epilogue.stride_O[0]
                       else b * epilogue.stride_O[3])
                      + i * epilogue.stride_O[0] + h * epilogue.stride_O[2] + e },
        { tensor := state.softmax_lseaccum[b, s, h, i]
          var    := (if Split
                        ∧ (¬ Varlen
                           ∨ (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                               else mainloop.num_splits) > 1) then
                       epilogue.ptr_LSE_partial
                     else
                       epilogue.ptr_LSE)
          layout := if Split
                       ∧ (¬ Varlen
                          ∨ (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                              else mainloop.num_splits) > 1) then
                      s * epilogue.stride_LSE_partial[3] + h * epilogue.stride_LSE_partial[1] + i
                      + (if mainloop.cu_seqlens_q then mainloop.cu_seqlens_q[b]
                         else b * epilogue.stride_LSE_partial[2])
                    else
                      (if mainloop.cu_seqlens_q then mainloop.cu_seqlens_q[b] + i else i)
                      + h * epilogue.stride_LSE[1] + b * epilogue.stride_LSE[2] },
        { tensor := input.keySplit[b, h, i, j]
          var    := (if Split then
                       keySplitOf Is_causal Is_local PackGQA kBlockM CollectiveMainloop.TileShape_MNK[1]
                         mainloop.qhead_per_khead_divmod.divisor mainloop.window_size_left
                         mainloop.window_size_right mainloop.attention_chunk_divmod.divisor
                         (seqlen_q b) (seqlen_k b + seqlen_knew b) (numSplits b) h i j
                     else 0) },
        { tensor := B
          var    := (if Varlen then scheduler.num_batch else mainloop.shape_Q[3]) },
        { tensor := (Hk * G)
          var    := mainloop.shape_Q[2] },
        { tensor := Hk
          var    := mainloop.shape_K[2] },
        { tensor := G
          var    := (mainloop.shape_Q[2] / mainloop.shape_K[2]) },
        { tensor := D
          var    := mainloop.shape_Q[1] },
        { tensor := Dv
          var    := mainloop.headdim_v },
        { tensor := (if input.rotary.isSome then R2 else 0)
          var    := mainloop.shape_rotary[1] },
        -- the rotary table given only with `k_new` (`flash_api.cpp:1052–1053`), so in an `AppendKV` instance alone
        -- (`APPENDKV_SWITCH(params.knew_ptr)`, `flash_fwd_launch_template.h:215`), its `cos` pointer then set
        -- (`flash_api.cpp:1071`; the params zeroed first, `:80`)
        { tensor := input.rotary.isSome
          var    := (if AppendKV then (if mainloop.ptr_rotary_cos then 1 else 0) else 0) },
        { holds := mainloop.shape_Q[2] % mainloop.shape_K[2] = 0 },
        { holds := (if Varlen then
                      mainloop.shape_Q[3] = (if mainloop.cu_seqlens_q then 1 else scheduler.num_batch)
                    else 1) },
        { holds := mainloop.shape_K[1] = mainloop.shape_Q[1]
                   ∧ mainloop.shape_K_new[1] = mainloop.shape_Q[1]
                   ∧ mainloop.shape_K_new[2] = mainloop.shape_K[2]
                   ∧ mainloop.shape_K_new[3] = (if mainloop.cu_seqlens_k_new then 1 else (if Varlen then scheduler.num_batch else mainloop.shape_Q[3])) },
        { holds := (if mainloop.ptr_pagetable then 0 < mainloop.shape_K[3]
                    else if mainloop.cu_seqlens_k then mainloop.shape_K[3] = 1
                    else if mainloop.kv_batch_idx then 0 < mainloop.shape_K[3]
                    else mainloop.shape_K[3] = (if Varlen then scheduler.num_batch else mainloop.shape_Q[3])) },
        { holds := (if mainloop.kv_batch_idx then 0 < mainloop.shape_pagetable[0]
                    else mainloop.shape_pagetable[0] = (if Varlen then scheduler.num_batch else mainloop.shape_Q[3])) },
        -- the page table the host passes (`(b_k, max_num_pages_per_seq)` of int32, its last dimension contiguous,
        -- `flash_api.cpp:688`, `:733-736`): aligned to an int's 4 bytes, its rows' stride not negative, its last
        -- cell within the address space (as `cu_seqlens`'s in the combine's spec)
        { holds := (if mainloop.ptr_pagetable then
                      mainloop.ptr_pagetable % 4 = 0 ∧ 0 ≤ mainloop.stride_pagetable[0]
                      ∧ mainloop.ptr_pagetable + ((mainloop.shape_pagetable[0] - 1) * mainloop.stride_pagetable[0]
                          + mainloop.shape_pagetable[1]) ≤ 18446744073709551616
                    else 1) },
        -- each problem's cache row one of the cache's (`kv_batch_idx`, int32 and contiguous, `flash_api.cpp:1085-1089`,
        -- an index into the cache's batch, or into the page table's rows where it is paged, `mainloop_fwd_sm90_tma_gmma_ws.hpp:646`,
        -- `:699`): the caller's contract, the host checks no range; FA3's tests take it from a permutation of the
        -- cache's rows (`test_flash_attn.py:829`)
        { holds := ∀ b : Fin B, (if mainloop.kv_batch_idx then
                      0 ≤ mainloop.kv_batch_idx[(b : Layout.Expr)]
                      ∧ mainloop.kv_batch_idx[(b : Layout.Expr)]
                        < (if mainloop.ptr_pagetable then mainloop.shape_pagetable[0] else mainloop.shape_K[3])
                    else 1) },
        -- a paged cache read by TMA (`PagedKVNonTMA` false) in pages of whole key blocks: the host takes this kernel
        -- with a page table only where `page_size % kBlockN == 0` (`flash_api.cpp:415-425`, `get_pagedkv_tma`; `:374`,
        -- `PagedKVNonTMA = page_table && !pagedkv_tma`), a page then `blockN_per_page_size_divmod` key blocks, its
        -- divisor `ceil_div(page_size, kBlockN)` (`mainloop_fwd_sm90_tma_gmma_ws.hpp:556`), the kernel's page of block
        -- `n` its table's entry `n / blockN_per_page` (`paged_kv.h:157-160`)
        { holds := (if CollectiveMainloop.PagedKVNonTMA then 1
                    else if mainloop.ptr_pagetable then
                      mainloop.shape_K[0] = mainloop.blockN_per_page_size_divmod.divisor * CollectiveMainloop.TileShape_MNK[1]
                    else 1) },
        { holds := 0 ≤ mainloop.shape_rotary[0] },
        -- tensors' sizes (`flash_api.cpp:765-768`: `k.size(1)`, `page_table.size(1)`)
        { holds := 0 ≤ mainloop.shape_K[0] ∧ 0 ≤ mainloop.shape_pagetable[1] },
        -- some key: the host launches no kernel where there is none (`flash_api.cpp:1190-1193`, the output 0),
        -- and without causal, local, varlen or split the mainloop has no return for an empty key range
        -- (`mainloop_fwd_sm90_tma_gmma_ws.hpp:612-617`, `:981-983`); the length an `int`
        -- (`flash_api.cpp:768`), its blocks' count `ceil_div(seqlen_k, kBlockN)` an `int` sum (`block.h:23`):
        -- `seqlen_k + kBlockN - 1 < 2^31` (the host allows a length up to `2^31 - 1`, the sum then wraps: a
        -- source bug at lengths within `kBlockN - 1` of `2^31`, a paged cache's `pages * page_size` reaching it
        -- with a table of repeated pages). The host's check is on `total_k`, the page size times the batch where
        -- the KV is paged (`:769`, `:1167`): a page table of no column launches it with none (a host bug)
        { holds := (if Varlen then 1 else if Split then 1 else if Is_causal then 1 else if Is_local then 1
                    else
                      0 < (if mainloop.ptr_pagetable then mainloop.shape_K[0] * mainloop.shape_pagetable[1]
                           else mainloop.shape_K[0]) + (if AppendKV then mainloop.shape_K_new[0] else 0)
                      ∧ (if mainloop.ptr_pagetable then mainloop.shape_K[0] * mainloop.shape_pagetable[1]
                         else mainloop.shape_K[0]) + (if AppendKV then mainloop.shape_K_new[0] else 0)
                        + CollectiveMainloop.TileShape_MNK[1] - 1 < 2147483648) },
        -- the head dimensions within the kernel's tiles: the host picks the kernel of head dimensions (kHeadDim,
        -- kHeadDimV) for `d ≤ kHeadDim` (`run_mha_fwd_constexpr`, `flash_api.cpp:255–290`: bf16 `d ≤ 128` the (128,
        -- 128) one, `:277`) and `dv ≤ kHeadDimV` (`dv` other than `d` only for `d` in (128, 192] with `dv` in (96, 128]
        -- or `d ≤ 64` with `dv ≤ 512`, `:782–786`, each its kernel by `dv`, `:263–266`, `:283`)
        { holds := mainloop.shape_Q[1] ≤ CollectiveMainloop.TileShape_MNK[2]
                   ∧ mainloop.headdim_v ≤ CollectiveMainloop.kHeadDimV },
        { holds := epilogue.shape_O[0] = mainloop.shape_Q[0] ∧ epilogue.shape_O[1] = mainloop.headdim_v
                   ∧ epilogue.shape_O[2] = mainloop.shape_Q[2] ∧ epilogue.shape_O[3] = mainloop.shape_Q[3]
                   ∧ epilogue.shape_O[4] = mainloop.num_splits },
        -- the TMA maps of `q`, `k`, `v` (and `k_new`, `v_new` where appended, else `k`'s, `v`'s), each made of its
        -- tensor's pointer, shape and strides (`mQ = make_tensor(ptr_Q, shape_Q, stride_Q)`, `mK`, `mV` of
        -- `(headdim_v, seqlen_k, h_k, b)` and `select<1, 0, 2, 3>(stride_V)`, `mKnew`, `mVnew`,
        -- `mainloop_fwd_sm90_tma_gmma_ws.hpp:460-497`), the Params keeping them as given (`:546`): dimension 0
        -- the head dimension's (stride 1), 1 the rows', 2 the heads', 3 the batch's (the maps' basis
        -- `(_1@1, _1@0, _1@2, _1@3)` of `mQ`, `mK`, `(_1@0, _1@1, _1@2, _1@3)` of `mV`)
        { holds := mainloop.tma_load_Q = mainloop.ptr_Q
                   ∧ mainloop.tma_load_Q.stride[1] = mainloop.stride_Q[0] ∧ mainloop.tma_load_Q.stride[2] = mainloop.stride_Q[2]
                   ∧ mainloop.tma_load_Q.stride[3] = mainloop.stride_Q[3]
                   ∧ mainloop.tma_load_Q.dim[0] = mainloop.shape_Q[1] ∧ mainloop.tma_load_Q.dim[1] = mainloop.shape_Q[0]
                   ∧ mainloop.tma_load_Q.dim[2] = mainloop.shape_Q[2] ∧ mainloop.tma_load_Q.dim[3] = mainloop.shape_Q[3] },
        { holds := mainloop.tma_load_K = mainloop.ptr_K
                   ∧ mainloop.tma_load_K.stride[1] = mainloop.stride_K[0] ∧ mainloop.tma_load_K.stride[2] = mainloop.stride_K[2]
                   ∧ mainloop.tma_load_K.stride[3] = mainloop.stride_K[3]
                   ∧ mainloop.tma_load_K.dim[0] = mainloop.shape_K[1] ∧ mainloop.tma_load_K.dim[1] = mainloop.shape_K[0]
                   ∧ mainloop.tma_load_K.dim[2] = mainloop.shape_K[2] ∧ mainloop.tma_load_K.dim[3] = mainloop.shape_K[3] },
        { holds := mainloop.tma_load_V = mainloop.ptr_V
                   ∧ mainloop.tma_load_V.stride[1] = mainloop.stride_V[0] ∧ mainloop.tma_load_V.stride[2] = mainloop.stride_V[2]
                   ∧ mainloop.tma_load_V.stride[3] = mainloop.stride_V[3]
                   ∧ mainloop.tma_load_V.dim[0] = mainloop.headdim_v ∧ mainloop.tma_load_V.dim[1] = mainloop.shape_K[0]
                   ∧ mainloop.tma_load_V.dim[2] = mainloop.shape_K[2] ∧ mainloop.tma_load_V.dim[3] = mainloop.shape_K[3] },
        { holds := (if AppendKV then
                      mainloop.tma_load_K_new = mainloop.ptr_K_new
                      ∧ mainloop.tma_load_K_new.stride[1] = mainloop.stride_K_new[0]
                      ∧ mainloop.tma_load_K_new.stride[2] = mainloop.stride_K_new[2]
                      ∧ mainloop.tma_load_K_new.stride[3] = mainloop.stride_K_new[3]
                      ∧ mainloop.tma_load_K_new.dim[0] = mainloop.shape_K_new[1] ∧ mainloop.tma_load_K_new.dim[1] = mainloop.shape_K_new[0]
                      ∧ mainloop.tma_load_K_new.dim[2] = mainloop.shape_K_new[2] ∧ mainloop.tma_load_K_new.dim[3] = mainloop.shape_K_new[3]
                      ∧ mainloop.tma_load_V_new = mainloop.ptr_V_new
                      ∧ mainloop.tma_load_V_new.stride[1] = mainloop.stride_V_new[0]
                      ∧ mainloop.tma_load_V_new.stride[2] = mainloop.stride_V_new[2]
                      ∧ mainloop.tma_load_V_new.stride[3] = mainloop.stride_V_new[3]
                      ∧ mainloop.tma_load_V_new.dim[0] = mainloop.headdim_v ∧ mainloop.tma_load_V_new.dim[1] = mainloop.shape_K_new[0]
                      ∧ mainloop.tma_load_V_new.dim[2] = mainloop.shape_K_new[2] ∧ mainloop.tma_load_V_new.dim[3] = mainloop.shape_K_new[3]
                    else
                      mainloop.tma_load_K_new = mainloop.ptr_K
                      ∧ mainloop.tma_load_K_new.stride[1] = mainloop.stride_K[0] ∧ mainloop.tma_load_K_new.stride[2] = mainloop.stride_K[2]
                      ∧ mainloop.tma_load_K_new.stride[3] = mainloop.stride_K[3]
                      ∧ mainloop.tma_load_K_new.dim[0] = mainloop.shape_K[1] ∧ mainloop.tma_load_K_new.dim[1] = mainloop.shape_K[0]
                      ∧ mainloop.tma_load_K_new.dim[2] = mainloop.shape_K[2] ∧ mainloop.tma_load_K_new.dim[3] = mainloop.shape_K[3]
                      ∧ mainloop.tma_load_V_new = mainloop.ptr_V
                      ∧ mainloop.tma_load_V_new.stride[1] = mainloop.stride_V[0] ∧ mainloop.tma_load_V_new.stride[2] = mainloop.stride_V[2]
                      ∧ mainloop.tma_load_V_new.stride[3] = mainloop.stride_V[3]
                      ∧ mainloop.tma_load_V_new.dim[0] = mainloop.headdim_v ∧ mainloop.tma_load_V_new.dim[1] = mainloop.shape_K[0]
                      ∧ mainloop.tma_load_V_new.dim[2] = mainloop.shape_K[2] ∧ mainloop.tma_load_V_new.dim[3] = mainloop.shape_K[3]) },
        -- the TMA map of `o` where the epilogue stores by TMA (`Use_TMA_O`: not varlen, split nor packed,
        -- `epilogue_fwd.hpp:37`), made of `mO = make_tensor(ptr_O, shape_O, stride_O)` (`:162-165`), the Params
        -- keeping them as given (`:192`): dimension 0 the head dimension's, 1 the rows', 2 the heads', 3 the
        -- batch's, 4 the splits' (the map's basis `(_1@1, _1@0, _1@2, _1@3, _1@4)`)
        { holds := (if Varlen then 1 else if Split then 1 else if PackGQA then 1
                    else
                      epilogue.tma_store_O = epilogue.ptr_O
                      ∧ epilogue.tma_store_O.stride[1] = epilogue.stride_O[0] ∧ epilogue.tma_store_O.stride[2] = epilogue.stride_O[2]
                      ∧ epilogue.tma_store_O.stride[3] = epilogue.stride_O[3] ∧ epilogue.tma_store_O.stride[4] = epilogue.stride_O[4]
                      ∧ epilogue.tma_store_O.dim[0] = epilogue.shape_O[1] ∧ epilogue.tma_store_O.dim[1] = epilogue.shape_O[0]
                      ∧ epilogue.tma_store_O.dim[2] = epilogue.shape_O[2] ∧ epilogue.tma_store_O.dim[3] = epilogue.shape_O[3]
                      ∧ epilogue.tma_store_O.dim[4] = epilogue.shape_O[4]) },
        -- the LSE's strides the host's: a head `seqlen_q` rows, a batch `h` heads (none with varlen, a problem's
        -- rows from `cu_seqlens_q`), a split none (`flash_fwd_launch_template.h:141`; `seqlen_q` and `h` the
        -- output's shape's, `:136`, `:86`; varlen `cu_seqlens_q`, `:83`)
        { holds := epilogue.stride_LSE[1] = epilogue.shape_O[0]
                   ∧ epilogue.stride_LSE[2] = (if mainloop.cu_seqlens_q then 0 else epilogue.shape_O[2] * epilogue.shape_O[0])
                   ∧ epilogue.stride_LSE[3] = 0 },
        { holds := (if PackGQA then 1
                    else
                      mainloop.shape_Q_packed[0] = mainloop.shape_Q[0]
                      ∧ mainloop.shape_Q_packed[1] = mainloop.shape_Q[1]
                      ∧ mainloop.shape_Q_packed[2] = mainloop.shape_Q[2]
                      ∧ mainloop.shape_Q_packed[3] = mainloop.shape_Q[3]
                      ∧ mainloop.shape_Qv_packed[0] = mainloop.shape_Q[0]
                      ∧ mainloop.shape_Qv_packed[1] = mainloop.headdim_v
                      ∧ mainloop.shape_Qv_packed[2] = mainloop.shape_Q[2]
                      ∧ mainloop.shape_Qv_packed[3] = mainloop.shape_Q[3]
                      ∧ epilogue.shape_O_packed[0] = epilogue.shape_O[0]
                      ∧ epilogue.shape_O_packed[1] = epilogue.shape_O[1]
                      ∧ epilogue.shape_O_packed[2] = epilogue.shape_O[2]
                      ∧ epilogue.shape_O_packed[3] = epilogue.shape_O[3]
                      ∧ epilogue.shape_O_packed[4] = epilogue.shape_O[4]
                      ∧ epilogue.shape_LSE_packed[0] = epilogue.shape_O[0]
                      ∧ epilogue.shape_LSE_packed[1] = epilogue.shape_O[2]
                      ∧ epilogue.shape_LSE_packed[2] = epilogue.shape_O[3]
                      ∧ epilogue.shape_LSE_packed[3] = epilogue.shape_O[4]
                      -- the packed strides the unpacked ones without PackGQA (`conditional_return<!PackGQA>(args.stride_O,
                      -- …)`, `epilogue_fwd.hpp:176–179`; `args.stride_LSE`, `:189–192`): the LSE stored through them (`:295`)
                      ∧ epilogue.stride_O_packed[0] = epilogue.stride_O[0]
                      ∧ epilogue.stride_O_packed[2] = epilogue.stride_O[2]
                      ∧ epilogue.stride_O_packed[3] = epilogue.stride_O[3]
                      ∧ epilogue.stride_O_packed[4] = epilogue.stride_O[4]
                      ∧ epilogue.stride_LSE_packed[1] = epilogue.stride_LSE[1]
                      ∧ epilogue.stride_LSE_packed[2] = epilogue.stride_LSE[2]
                      ∧ epilogue.stride_LSE_packed[3] = epilogue.stride_LSE[3]) },
        { holds := mainloop.qhead_per_khead_divmod.divisor = (mainloop.shape_Q[2] + mainloop.shape_K[2] - 1) / mainloop.shape_K[2]
                   ∧ epilogue.qhead_per_khead_divmod.divisor = (if PackGQA then (mainloop.shape_Q[2] + mainloop.shape_K[2] - 1) / mainloop.shape_K[2] else 1)
                   ∧ mainloop.page_size_divmod.divisor
                     = (if mainloop.ptr_pagetable then mainloop.shape_K[0] else 1)
                   ∧ mainloop.blockN_per_page_size_divmod.divisor
                     = (if mainloop.ptr_pagetable then
                          (mainloop.shape_K[0] + CollectiveMainloop.TileShape_MNK[1] - 1)
                          / CollectiveMainloop.TileShape_MNK[1]
                        else 1) },
        { holds := Layout.Expr.fastDivmod mainloop.qhead_per_khead_divmod },
        { holds := Layout.Expr.fastDivmod epilogue.qhead_per_khead_divmod },
        { holds := Layout.Expr.fastDivmod mainloop.page_size_divmod },
        { holds := Layout.Expr.fastDivmod mainloop.blockN_per_page_size_divmod },
        { holds := Layout.Expr.fastDivmod mainloop.attention_chunk_divmod },
        { holds := epilogue.cu_seqlens = mainloop.cu_seqlens_q ∧ epilogue.seqused = mainloop.seqused_q },
        { holds := (if Varlen then 1
                    else
                      mainloop.cu_seqlens_q = 0 ∧ mainloop.cu_seqlens_k = 0 ∧ mainloop.seqused_q = 0
                      ∧ mainloop.seqused_k = 0 ∧ mainloop.leftpad_k = 0) },
        { holds := (if AppendKV then 1
                    else
                      mainloop.ptr_K_new = 0 ∧ mainloop.ptr_V_new = 0 ∧ mainloop.cu_seqlens_k_new = 0
                      ∧ mainloop.shape_K_new[0] = 0
                      ∧ mainloop.ptr_rotary_cos = 0 ∧ mainloop.ptr_rotary_sin = 0
                      ∧ mainloop.shape_rotary[1] = 0 ∧ mainloop.seqlens_rotary = 0) },
        -- the windows and the chunk of a causal instance and of one neither causal nor local, as the host sets them:
        -- `is_causal = wl < 0 ∧ wr = 0 ∧ chunk = 0`, `is_local = (wl ≥ 0 ∨ wr ≥ 0 ∨ chunk ≥ 1) ∧ ¬is_causal`
        -- (`flash_api.cpp:148–149`), a negative window then `seqlen_k - 1`, `seqlen_q - 1` (`:152–153`), the lengths
        -- `q.size(1)` without varlen (`:760`), `k.size(1)` or, paged, the pages a row can have times the page size
        -- (`:768`: `shape_pagetable[1] · shape_K[0]`), the chunk as given (`:160`; its divisor
        -- `attention_chunk`, `mainloop_fwd_sm90_tma_gmma_ws.hpp:541–542`); the kernel's `Is_causal`, `Is_local` the
        -- host's (`CAUSAL_LOCAL_SWITCH`, `flash_fwd_launch_template.h:206`). Every key then visible to every row (no
        -- causal mask), or the causal mask alone; a local instance's windows its own
        { holds := (if Varlen then 1 else if AppendKV then 1
                    else if Is_causal then
                      mainloop.window_size_left
                        = (if mainloop.ptr_pagetable then mainloop.shape_K[0] * mainloop.shape_pagetable[1]
                           else mainloop.shape_K[0]) - 1
                      ∧ mainloop.window_size_right = 0 ∧ mainloop.attention_chunk_divmod.divisor = 0
                    else if Is_local then 1
                    else
                      mainloop.window_size_left
                        = (if mainloop.ptr_pagetable then mainloop.shape_K[0] * mainloop.shape_pagetable[1]
                           else mainloop.shape_K[0]) - 1
                      ∧ mainloop.window_size_right = mainloop.shape_Q[0] - 1
                      ∧ mainloop.attention_chunk_divmod.divisor = 0) },
        -- the instance of the splits: `num_splits ≥ 1` (`TORCH_CHECK(params.num_splits >= 1)`), the kernel of `Split` the one
        -- of `num_splits > 1` (`SPLIT_SWITCH(params.num_splits > 1, Split, …)`, `flash_api.cpp:370–373`); a build without
        -- splits (`FLASHATTENTION_DISABLE_SPLIT`, `static_switch.h:81–86`) calls the kernel of `Split = false`, its
        -- `num_splits` checked `1` (`flash_api.cpp:1154–1156`)
        { holds := (if Split then 1 < mainloop.num_splits else mainloop.num_splits = 1) },
        -- the instance of the head dimension `d` (`shape_Q[1]`, `flash_fwd_launch_template.h:95`): the host's dispatch
        -- calls the one of `kHeadDim` `d` rounded up to 64, 96, 128, 192 or 256 (`run_mha_fwd_constexpr`,
        -- `flash_api.cpp:255–345`, the same thresholds for bf16, fp16 and fp8; no head dimension disabled in the build)
        { holds := CollectiveMainloop.TileShape_MNK[2]
                     = (if mainloop.shape_Q[1] ≤ 64 then 64 else if mainloop.shape_Q[1] ≤ 96 then 96
                        else if mainloop.shape_Q[1] ≤ 128 then 128 else if mainloop.shape_Q[1] ≤ 192 then 192 else 256) },
        -- fp8 without appended keys: the new keys' codes and scales not given
        { holds := (if Is_FP8 then AppendKV = 0
                    else
                      mainloop.ptr_q_descale = 0 ∧ mainloop.ptr_k_descale = 0
                      ∧ mainloop.ptr_v_descale = 0) },
        { holds := 0 ≤ hw_info.device_id ∧ 0 < hw_info.sm_count ∧ hw_info.max_active_clusters = 0
                   ∧ hw_info.cluster_shape.x = 0 ∧ hw_info.cluster_shape.y = 0
                   ∧ hw_info.cluster_shape.z = 0 ∧ hw_info.cluster_shape_fallback.x = 0
                   ∧ hw_info.cluster_shape_fallback.y = 0 ∧ hw_info.cluster_shape_fallback.z = 0 },
        -- the varlen scheduler (`VarlenDynamicPersistentTileScheduler`, `tile_scheduler.hpp:486`, `Prepared`), its
        -- arguments the host's (`flash_fwd_launch_template.h:151`–`:161`): its sequence lengths the mainloop's
        -- (`params.cu_seqlens_q`, `params.seqused_q`, `:145`, `:156`), and the metadata vectors
        -- `prepare_varlen_num_blocks_kernel` fills before the launch (`:163`–`:166`; `flash_prepare_scheduler.lean`):
        -- `num_m_blocks` always, `varlen_batch_idx` with `Sort` (`!Is_local`, `:62`) and `num_nheads_in_l2` with
        -- `LPT` (`Is_causal || Is_local`, `:61`), else null (`flash_api.cpp:1020`–`:1023`)
        { holds := (if Varlen then
                      scheduler.num_head = (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2])
                      ∧ scheduler.qhead_per_khead = mainloop.shape_Q[2] / mainloop.shape_K[2]
                      ∧ scheduler.seqlen = mainloop.shape_Q[0]
                      ∧ scheduler.cu_seqlens = mainloop.cu_seqlens_q ∧ scheduler.seqused = mainloop.seqused_q
                      ∧ scheduler.num_m_blocks_ptr ≠ 0
                      ∧ (if Is_local then scheduler.varlen_batch_idx_ptr = 0 else scheduler.varlen_batch_idx_ptr ≠ 0)
                      ∧ (if Is_causal then scheduler.num_nheads_in_l2_ptr ≠ 0
                         else if Is_local then scheduler.num_nheads_in_l2_ptr ≠ 0
                         else scheduler.num_nheads_in_l2_ptr = 0)
                    else if Split then
                      scheduler.num_blocks
                      = ((mainloop.shape_Q[0] * (if PackGQA then (mainloop.shape_Q[2] + mainloop.shape_K[2] - 1) / mainloop.shape_K[2] else 1) + kBlockM - 1) / kBlockM
                         + CollectiveMainloop.ClusterShape[0] - 1)
                        / CollectiveMainloop.ClusterShape[0] * CollectiveMainloop.ClusterShape[0]
                      ∧ scheduler.num_head = (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2])
                      ∧ scheduler.num_batch = mainloop.shape_Q[3]
                      ∧ scheduler.num_splits = mainloop.num_splits
                      ∧ scheduler.qhead_per_khead = mainloop.shape_Q[2] / mainloop.shape_K[2]
                      ∧ scheduler.seqlen = mainloop.shape_Q[0]
                      ∧ scheduler.nsplits_divmod.divisor = mainloop.num_splits
                      ∧ scheduler.cu_seqlens = 0 ∧ scheduler.seqused = 0
                      ∧ scheduler.num_splits_dynamic_ptr = 0
                    else
                      scheduler.m_block_divmod.divisor
                      = ((mainloop.shape_Q[0] * (if PackGQA then (mainloop.shape_Q[2] + mainloop.shape_K[2] - 1) / mainloop.shape_K[2] else 1) + kBlockM - 1) / kBlockM
                         + CollectiveMainloop.ClusterShape[0] - 1)
                        / CollectiveMainloop.ClusterShape[0] * CollectiveMainloop.ClusterShape[0]
                      ∧ (if Is_causal then
                           scheduler.head_divmod.divisor = (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2])
                           ∧ 1 ≤ scheduler.l2_minor_divmod.divisor
                           ∧ scheduler.l2_major_divmod.divisor
                             = scheduler.l2_minor_divmod.divisor * scheduler.m_block_divmod.divisor
                               * mainloop.num_splits
                           ∧ scheduler.num_hb_quotient
                             = (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2]) * mainloop.shape_Q[3] / scheduler.l2_minor_divmod.divisor
                           ∧ scheduler.l2_minor_residual_divmod.divisor
                             = (if (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2]) * mainloop.shape_Q[3] % scheduler.l2_minor_divmod.divisor = 0
                                then 1
                                else (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2]) * mainloop.shape_Q[3] % scheduler.l2_minor_divmod.divisor)
                           ∧ scheduler.total_blocks
                             = scheduler.m_block_divmod.divisor * mainloop.num_splits * (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2])
                               * mainloop.shape_Q[3]
                         else if Is_local then
                           scheduler.head_divmod.divisor = (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2])
                           ∧ 1 ≤ scheduler.l2_minor_divmod.divisor
                           ∧ scheduler.l2_major_divmod.divisor
                             = scheduler.l2_minor_divmod.divisor * scheduler.m_block_divmod.divisor
                               * mainloop.num_splits
                           ∧ scheduler.num_hb_quotient
                             = (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2]) * mainloop.shape_Q[3] / scheduler.l2_minor_divmod.divisor
                           ∧ scheduler.l2_minor_residual_divmod.divisor
                             = (if (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2]) * mainloop.shape_Q[3] % scheduler.l2_minor_divmod.divisor = 0
                                then 1
                                else (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2]) * mainloop.shape_Q[3] % scheduler.l2_minor_divmod.divisor)
                           ∧ scheduler.total_blocks
                             = scheduler.m_block_divmod.divisor * mainloop.num_splits * (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2])
                               * mainloop.shape_Q[3]
                         else
                           scheduler.head_divmod.divisor = (if PackGQA then mainloop.shape_K[2] else mainloop.shape_Q[2]) * mainloop.num_splits
                           ∧ scheduler.nsplits_divmod.divisor = mainloop.num_splits
                           ∧ scheduler.total_blocks
                             = scheduler.m_block_divmod.divisor * scheduler.head_divmod.divisor
                               * mainloop.shape_Q[3])) },
        -- the metadata at each position `p` (`flash_prepare_scheduler.cu`): the batch there
        -- `varlen_batch_idx_ptr[p]` with `Sort`, one of the batches, else `p` (that the positions' batches are a
        -- permutation of the batches, which the kernel sorts, takes a condition over two positions: not stated
        -- here); its blocks of query rows `num_m_blocks_ptr[p] = cdiv(seqlen_q, kBlockM)` (`get_num_m_blocks`,
        -- `:81`; a group's heads' rows with `PackGQA`); with `LPT` its heads in the L2
        -- `num_nheads_in_l2_ptr[p]`, from 1 to the heads (`get_nheads_in_l2`, `:130`–`:136`)
        { holds := ∀ p : Fin B, (if Varlen then
                      (if scheduler.varlen_batch_idx_ptr then
                         0 ≤ scheduler.varlen_batch_idx_ptr[(p : Layout.Expr)]
                         ∧ scheduler.varlen_batch_idx_ptr[(p : Layout.Expr)] < scheduler.num_batch
                       else 1)
                    else 1) },
        { holds := ∀ p : Fin B, (if Varlen then
                      scheduler.num_m_blocks_ptr[(p : Layout.Expr)]
                      = varlenBlocksOf PackGQA kBlockM (mainloop.shape_Q[2] / mainloop.shape_K[2])
                          mainloop.seqused_q mainloop.cu_seqlens_q mainloop.shape_Q[0]
                          (if scheduler.varlen_batch_idx_ptr then scheduler.varlen_batch_idx_ptr[(p : Layout.Expr)]
                           else (p : Layout.Expr))
                    else 1) },
        { holds := ∀ p : Fin B, (if Varlen then
                      (if scheduler.num_nheads_in_l2_ptr then
                         1 ≤ scheduler.num_nheads_in_l2_ptr[(p : Layout.Expr)]
                         ∧ scheduler.num_nheads_in_l2_ptr[(p : Layout.Expr)] ≤ scheduler.num_head
                       else 1)
                    else 1) },
        { holds := (if Varlen then 1
                    else if Split then Layout.Expr.fastDivmod scheduler.nsplits_divmod
                    else
                      Layout.Expr.fastDivmod scheduler.m_block_divmod
                      ∧ Layout.Expr.fastDivmod scheduler.head_divmod
                      ∧ (if Is_causal then
                           Layout.Expr.fastDivmod scheduler.l2_minor_divmod
                           ∧ Layout.Expr.fastDivmod scheduler.l2_major_divmod
                           ∧ Layout.Expr.fastDivmod scheduler.l2_minor_residual_divmod
                         else if Is_local then
                           Layout.Expr.fastDivmod scheduler.l2_minor_divmod
                           ∧ Layout.Expr.fastDivmod scheduler.l2_major_divmod
                           ∧ Layout.Expr.fastDivmod scheduler.l2_minor_residual_divmod
                         else Layout.Expr.fastDivmod scheduler.nsplits_divmod)) },
        -- the persistent schedulers' tile index an `int` past the last tile too: a CTA's next tile is its tile plus
        -- the grid (`tile_idx + int(gridDim.x)`, `tile_scheduler.hpp:211`; the dynamic one's
        -- `atomicAdd(tile_count_semaphore, 1) + int(gridDim.x)`, `:338`) while it is below `total_blocks`
        -- (`:172`, `:288`), so the last sum is at most `total_blocks - 1 + gridDim.x`, the grid `num_sm` (`:162`,
        -- `:278`). The host checks no such bound (`total_blocks` an `int` product, `:156`, `:268`): past it the
        -- sum overflows, a signed overflow of the kernel's (a source issue, out of reach in practice: ~2^31
        -- tiles of 128 rows, an output of ~70 TB), the kernel's requirement stated here
        { holds := (if Varlen then 1 else if Split then 1
                    else scheduler.total_blocks + hw_info.sm_count ≤ 2147483648) },
        -- the dynamic schedulers' tile counter (`tile_scheduler.hpp:338`): a CTA takes its next tile
        -- by `atomicAdd`, the counter 0 at the launch (`flash_api.cpp:645`; varlen,
        -- `prepare_varlen_num_blocks_kernel`)
        { holds := (if scheduler.tile_count_semaphore then scheduler.tile_count_semaphore[0] = 0 else 1) },
        { grid := ((if Varlen then hw_info.sm_count
                    else if Split then scheduler.num_blocks
                    else hw_info.sm_count),
                   (if Varlen then 1 else if Split then scheduler.num_splits * scheduler.num_head else 1),
                   (if Varlen then 1 else if Split then scheduler.num_batch else 1)) },
        { block := (MaxThreadsPerBlock, 1, 1) } ]

      outputs := [
        -- the tile counter: the kernel's workspace
        { workspace := scheduler.tile_count_semaphore[0] },
        { tensor := state.k[b, j, g, d]
          var    := (mainloop.ptr_K[(if mainloop.ptr_pagetable then
                        mainloop.ptr_pagetable[(if mainloop.kv_batch_idx then mainloop.kv_batch_idx[b] else b) * mainloop.stride_pagetable[0]
                                          + (j
                                             + (if mainloop.leftpad_k then mainloop.leftpad_k[b]
                                                else 0))
                                            / mainloop.shape_K[0]]
                        * mainloop.stride_K[3]
                        + (j + (if mainloop.leftpad_k then mainloop.leftpad_k[b] else 0))
                          % mainloop.shape_K[0] * mainloop.stride_K[0]
                        + g * mainloop.stride_K[2] + d
                      else
                        (if mainloop.cu_seqlens_k then
                           mainloop.cu_seqlens_k[b] * mainloop.stride_K[0]
                         else
                           (if mainloop.kv_batch_idx then mainloop.kv_batch_idx[b] else b)
                           * mainloop.stride_K[3])
                        + (if mainloop.leftpad_k then mainloop.leftpad_k[b] * mainloop.stride_K[0]
                           else 0)
                        + j * mainloop.stride_K[0] + g * mainloop.stride_K[2] + d : Layout.Expr)]
                     * (if mainloop.ptr_k_descale then
                          mainloop.ptr_k_descale[(b * mainloop.stride_k_descale[0]
                                                  + g * mainloop.stride_k_descale[1] : Layout.Expr)]
                        else 1)) },
        { tensor := state.v[b, j, g, e]
          var    := (mainloop.ptr_V[(if mainloop.ptr_pagetable then
                        mainloop.ptr_pagetable[(if mainloop.kv_batch_idx then mainloop.kv_batch_idx[b] else b) * mainloop.stride_pagetable[0]
                                          + (j
                                             + (if mainloop.leftpad_k then mainloop.leftpad_k[b]
                                                else 0))
                                            / mainloop.shape_K[0]]
                        * mainloop.stride_V[3]
                        + (j + (if mainloop.leftpad_k then mainloop.leftpad_k[b] else 0))
                          % mainloop.shape_K[0] * mainloop.stride_V[0]
                        + g * mainloop.stride_V[2] + e
                      else
                        (if mainloop.cu_seqlens_k then
                           mainloop.cu_seqlens_k[b] * mainloop.stride_V[0]
                         else
                           (if mainloop.kv_batch_idx then mainloop.kv_batch_idx[b] else b)
                           * mainloop.stride_V[3])
                        + (if mainloop.leftpad_k then mainloop.leftpad_k[b] * mainloop.stride_V[0]
                           else 0)
                        + j * mainloop.stride_V[0] + g * mainloop.stride_V[2] + e : Layout.Expr)]
                     * (if mainloop.ptr_v_descale then
                          mainloop.ptr_v_descale[(b * mainloop.stride_v_descale[0]
                                                  + g * mainloop.stride_v_descale[1] : Layout.Expr)]
                        else 1)) },
        -- oaccum: `scaled` by the values' magnitudes (`FwdState.scale`, `Magnitude.design.md`), floor `1e-5`;
        -- bf16 `9e-2`: over `Pre` (`seqlen_k ≤ 2^20`, `softmax_scale_log2 ∈ [1/12, 1/5]`), the worst-case
        -- scaled magnitude error across 5957 K-blocks is `8.79%` (accumulator weights `5.62%`, row sum `2.48%`,
        -- bf16 store `2^-8`). softmax_lseaccum: `allclose` with atol `3e-2`, rtol `1.3e-6` (worst-case over
        -- `Pre` is `0.0262`).
        { tensor := state.oaccum[b, s, h, i, e]
          tolerance := (.byFormat [(.bf16, .scaled (9 / 100) (1 / 100000)), (.fp16, .scaled (1 / 1000) (1 / 100000))])
          scale := (FwdState.scale old(state) input).oaccum[b, s, h, i, e]
          var    := (if Split
                        ∧ (¬ Varlen
                           ∨ (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                               else mainloop.num_splits) > 1) then
                       epilogue.ptr_O_partial
                     else
                       epilogue.ptr_O)
          layout := if Split
                       ∧ (¬ Varlen
                          ∨ (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                              else mainloop.num_splits) > 1) then
                      s * epilogue.stride_O_partial[4]
                      + (if mainloop.cu_seqlens_q then
                           mainloop.cu_seqlens_q[b] * epilogue.stride_O_partial[0]
                         else
                           b * epilogue.stride_O_partial[3])
                      + i * epilogue.stride_O_partial[0] + h * epilogue.stride_O_partial[2] + e
                    else
                      (if mainloop.cu_seqlens_q then mainloop.cu_seqlens_q[b] * epilogue.stride_O[0]
                       else b * epilogue.stride_O[3])
                      + i * epilogue.stride_O[0] + h * epilogue.stride_O[2] + e },
        { tensor := state.softmax_lseaccum[b, s, h, i]
          tolerance := (.allclose (3 / 100) (13 / 10000000))
          var    := (if Split
                        ∧ (¬ Varlen
                           ∨ (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                               else mainloop.num_splits) > 1) then
                       epilogue.ptr_LSE_partial
                     else
                       epilogue.ptr_LSE)
          layout := if Split
                       ∧ (¬ Varlen
                          ∨ (if scheduler.num_splits_dynamic_ptr then scheduler.num_splits_dynamic_ptr[b]
                              else mainloop.num_splits) > 1) then
                      s * epilogue.stride_LSE_partial[3] + h * epilogue.stride_LSE_partial[1] + i
                      + (if mainloop.cu_seqlens_q then mainloop.cu_seqlens_q[b]
                         else b * epilogue.stride_LSE_partial[2])
                    else
                      (if mainloop.cu_seqlens_q then mainloop.cu_seqlens_q[b] + i else i)
                      + h * epilogue.stride_LSE[1] + b * epilogue.stride_LSE[2] } ] }

end

end CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90
