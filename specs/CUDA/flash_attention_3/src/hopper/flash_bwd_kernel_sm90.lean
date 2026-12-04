import CUDA.flash_attention_3.src.hopper.flash

/-!
# `flash_attention_3/src/hopper/flash_bwd_kernel_sm90.h`

## `FlashAttnBwdSm90` (`:25`)

`backward`: the state is `dq_accum += dQ / c`, and `dK`, `dV` written, or with grouped-query
attention added to `dk_accum`, `dv_accum`; each problem in its rows. The deterministic kernels order
their additions by semaphores, their workspace.
-/

noncomputable section

namespace CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90

open Spec flash Numerics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [Transcendental 𝕜]

-- the layout's entries elaborate past the default limit (2026-11-09, profiled: 73 s, typeclass inference 16.1 s of it,
-- each operator's instances; the dK/dV alignment entry took it past 3200000)
set_option maxHeartbeats 6400000 in
@[kernel "flash::FlashAttnBwdSm90"]
def FlashAttnBwdSm90_spec (B Hk G D Dv NM NN : ℕ) (seqlen_q seqlen_k : Fin B → ℕ) :
    KernelSpec
      (State := BwdState 𝕜 B Hk G D Dv seqlen_q seqlen_k)
      (In := BatchBwdIn 𝕜 B Hk G D Dv seqlen_q seqlen_k)
      (Out := Unit) :=
  { backward B Hk G D Dv seqlen_q seqlen_k with
    -- q: `torch.randn`, times `softcap / 4` with softcapping (flash-attention
    -- hopper/test_flash_attn.py:193-196, :124); k, v: `torch.randn` (:198, :199); dout:
    -- `torch.randn_like` (:295); softmax_scale: `D ** -0.5` (none passed: flash_attn_interface.py:573-574; the
    -- backward only without qv, :290), D in 64..256 (:49-55), so in [1/16, 1/8] (at most 1 here);
    -- softmax_scale_log2: `softmax_scale · log₂ e`, or `cap · log₂ e` with softcapping (cap 15, :124;
    -- mainloop_bwd_sm90_tma_gmma_ws.hpp:405), so at least `log₂ e / 16 > 1/12`, below `15 · 1.443 < 22`, and
    -- without softcapping (`softcap_val = 0`, :407) at most `log₂ e / 8 < 1/5`; softcap_val as the forward's;
    -- softmax_lse_log2: `log₂ e` (< 3/2) times the scores'
    -- logsumexp, the scores within `sqrt(D) · sigmaRange²` (D ≤ 256) or the cap, plus
    -- `log(seqlen_k) < 9` (seqlen_k ≤ 4224, :163); dsoftmax_sum: `Σ dO · O`
    -- (`FlashAttnBwdPreprocess`), within `Dv · sigmaRange²` (Dv ≤ 256); dq_accum: 0, cleared by
    -- `FlashAttnBwdPreprocess`; dk_accum, dv_accum: `torch.zeros` (flash_api.cpp:1493)
    -- seqlen_q, seqlen_k: no bound of the tests; the kernel's own is its `int32` shapes, the accumulators' rows times
    -- the head dimension (`shape_dQaccum[0]`, `shape_dKaccum[0]`, the layout's holds below), so
    -- `seqlen_q_rounded · kHeadDim` and `seqlen_k_rounded · kHeadDim` below 2^31; the host allows longer sequences and
    -- overflows them (flash-attention #3151)
    -- D, Dv: multiples of 8 (`TORCH_CHECK(head_size % 8 == 0)`, `TORCH_CHECK(head_size_v % 8 == 0)`, flash_api.cpp:1349-1350,
    -- `mha_bwd`): the 16-byte stores of dK and dV (`copy.hpp:59`, eight elements a store) stay within a row
    -- NM * B * H ≤ 2^31: the deterministic kernels' index of `dq_semaphore`, `m_block * num_batch * num_head` in `int`
    -- (mainloop_bwd_sm90_tma_gmma_ws.hpp:638, :640, :657, :664), below 2^31 at its largest `m_block`, `NM - 1`; the host
    -- allocates it `{NM, B, H}` int32 and checks no bound (flash_api.cpp:1536): unchecked, out of reach in practice
    -- (`dq_accum` of `NM * B * H * 2^15` bytes is then 64 TiB); NN * B * Hk ≤ 2^31 the same of `dk_semaphore` and
    -- `dv_semaphore` (grouped-query attention's epilogue), `n_block * num_batch * num_head_kv` in `int`
    -- (epilogue_bwd.hpp:464, :483 and the same of `dk_semaphore` after :491), allocated `{NN, B, Hk}` int32 unchecked
    -- (flash_api.cpp:1541-1542)
    Pre := fun state input =>
      BwdState.Valid state input ∧
      D % 8 = 0 ∧ Dv % 8 = 0 ∧
      NM * B * (Hk * G) ≤ 2 ^ 31 ∧ NN * B * Hk ≤ 2 ^ 31 ∧
      (∀ b i h d, |input.q b i h d| ≤ sigmaRange * 15 / 4) ∧
      (∀ b j h d, |input.k b j h d| ≤ sigmaRange) ∧
      (∀ b j h e, |input.v b j h e| ≤ sigmaRange) ∧
      (1 / 16 ≤ input.softmax_scale ∧ input.softmax_scale ≤ 1) ∧
      (1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 22) ∧
      (input.softcap_val = 0 → 1 / 12 ≤ input.softmax_scale_log2 ∧ input.softmax_scale_log2 ≤ 1 / 5) ∧
      (0 ≤ input.softcap_val ∧ input.softcap_val ≤ 1 / 15) ∧
      (∀ b i h e, |input.dout b i h e| ≤ sigmaRange) ∧
      (∀ b h i, -(3 / 2 * (16 * sigmaRange * sigmaRange)) ≤ input.softmax_lse_log2 b h i ∧
        input.softmax_lse_log2 b h i ≤ 3 / 2 * (16 * sigmaRange * sigmaRange + 9)) ∧
      (∀ b h i, |input.dsoftmax_sum b h i| ≤ 256 * sigmaRange * sigmaRange) ∧
      (∀ b h i d, |state.dq_accum b h i d| ≤ 0) ∧
      (∀ f ∈ state.dk_accum, ∀ b g j d, |f b g j d| ≤ 0) ∧
      (∀ f ∈ state.dv_accum, ∀ b g j e, |f b g j e| ≤ 0) ∧
      -- (each sequence's queries and keys at most 2^20 (1M tokens, an LLM's longest context): the theorem's parameter,
      -- chosen by the user (2026-11-15), as FA2's `seqlen_k ≤ 131072` (`flash_fwd_launch_template.lean`); the design
      -- bounds them by its `int32` shapes alone, and the error bound grows with the query and key blocks a gradient
      -- sums over, so it is proved for every length up to it)
      (∀ b, 0 ≤ seqlen_q b ∧ seqlen_q b ≤ 1048576) ∧ ∀ b, 0 ≤ seqlen_k b ∧ seqlen_k b ≤ 1048576
    -- the kernel's own Params (`flash_bwd_kernel_sm90.h`: `mainloop`, `epilogue`, `scheduler`,
    -- `hw_info`), filled from the host's (`flash_bwd_launch_template.h:107`, `:137`, `:177`); `q`,
    -- `k`, `v`, `dout` are read by TMA, so their addresses and strides are their descriptors'
    -- (`mainloop.tma_load_Q`: dimension 0 the head dimension, `stride[1]` a row's, `stride[2]` a
    -- head's, `stride[3]` a batch's); the log-sum-exp and `softmax_d` at each head's rows rounded
    -- to `kBlockM`; `dq_accum` `(·, h, b)` in tiles of `kBlockM` rows, `dk_accum`, `dv_accum`
    -- `(·, g, b)` in tiles of `kBlockN`, each in the order of its WGMMA accumulators written through
    -- smem by 4 values a thread and added by TMA (`mainloop_bwd_sm90_tma_gmma_ws.hpp:119`, `:196`;
    -- `epilogue_bwd.hpp:441`, `:471`), the order `FlashAttnBwdPostprocessConvertdQ` reads; `dk`, `dv`
    -- without grouped-query attention; the deterministic kernels' semaphores, one a block of rows,
    -- head and problem (`dq_semaphore` of `NM` blocks of queries, `dk_semaphore`, `dv_semaphore` of
    -- `NN` blocks of keys), 0 at the launch (`FlashAttnBwdPreprocess`, `flash_api.cpp:1541`), the
    -- kernel's workspace
    Layout := with (mainloop, epilogue, scheduler, hw_info, CollectiveMainloop, kBlockM, kBlockN,
                    Is_causal, Is_local, Varlen, MaxThreadsPerBlock)
      { inputs := [
          -- `q`, `dout` (`k`, `v`) by TMA, each map as the host builds it (`make_tma_copy_A_sm90`,
          -- `make_tma_copy_B_sm90` of one stage of `SmemLayoutQ`, `SmemLayoutdO`, `SmemLayoutK`,
          -- `SmemLayoutV`, `mainloop_bwd_sm90_tma_gmma_ws.hpp:358-385`): its box `kBlockM`
          -- (`kBlockN`) rows of the width of the layout's swizzle atom, which `ss_smem_selector`
          -- picks by the atom's head-dimension extent (`:140-155`): 64, 32 or 16 two-byte elements
          -- where it divides by them (a swizzle of 128, 64, 32 bytes), else 8 (none)
          { tensor := input.q[b, i, h, d]
            var    := mainloop.tma_load_Q
            box    := ((if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 64 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 32 = 0 then 32 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 16 = 0 then 16 else 8), kBlockM, 1, 1)
            swizzle := (if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 64 = 0 then 128 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 32 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 16 = 0 then 32 else 0)
            layout := b * mainloop.tma_load_Q.stride[3]
                      + i * mainloop.tma_load_Q.stride[1] + h * mainloop.tma_load_Q.stride[2] + d },
          { tensor := input.k[b, j, g, d]
            var    := mainloop.tma_load_K
            box    := ((if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ) % 64 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ) % 32 = 0 then 32 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ) % 16 = 0 then 16 else 8), kBlockN, 1, 1)
            swizzle := (if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ) % 64 = 0 then 128 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ) % 32 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ) % 16 = 0 then 32 else 0)
            layout := b * mainloop.tma_load_K.stride[3]
                      + j * mainloop.tma_load_K.stride[1] + g * mainloop.tma_load_K.stride[2] + d },
          { tensor := input.v[b, j, g, e]
            var    := mainloop.tma_load_V
            box    := ((if CollectiveMainloop.TileShape_MNK[2] % 64 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] % 32 = 0 then 32 else if CollectiveMainloop.TileShape_MNK[2] % 16 = 0 then 16 else 8), kBlockN, 1, 1)
            swizzle := (if CollectiveMainloop.TileShape_MNK[2] % 64 = 0 then 128 else if CollectiveMainloop.TileShape_MNK[2] % 32 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] % 16 = 0 then 32 else 0)
            layout := b * mainloop.tma_load_V.stride[3]
                      + j * mainloop.tma_load_V.stride[1] + g * mainloop.tma_load_V.stride[2] + e },
          { tensor := seqlen_q[b]
            var    := mainloop.shape_Q[0] },
          { tensor := seqlen_k[b]
            var    := mainloop.shape_K[0] },
          { tensor := input.softmax_scale
            var    := mainloop.softmax_scale },
          { tensor := input.softmax_scale_log2
            var    := mainloop.softmax_scale_log2 },
          { tensor := input.softcap_val
            var    := mainloop.softcap_val },
          { tensor := input.window_size_left
            var    := mainloop.window_size_left },
          { tensor := input.window_size_right
            var    := mainloop.window_size_right },
          { tensor := input.dout[b, i, h, e]
            var    := mainloop.tma_load_dO
            box    := ((if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 64 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 32 = 0 then 32 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 16 = 0 then 16 else 8), kBlockM, 1, 1)
            swizzle := (if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 64 = 0 then 128 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 32 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 16 = 0 then 32 else 0)
            layout := b * mainloop.tma_load_dO.stride[3]
                      + i * mainloop.tma_load_dO.stride[1] + h * mainloop.tma_load_dO.stride[2] + e },
          -- the log-sum-exp and `softmax_d` in the tensors the mainloop reads them through, `mLSE`, `mdPsum`
          -- (`ptr_LSE_log2`, `shape_LSE`, `stride_LSE_log2`; `ptr_dPsum`, `shape_LSE`, `stride_dPsum`,
          -- `mainloop_bwd_sm90_tma_gmma_ws.hpp:468-469`): their buffers the host's, rows rounded to `kBlockM`
          -- (`shape_LSE[0]`, below), the last block's rows past `seqlen_q` the padding a tile reads
          { tensor := input.softmax_lse_log2[b, h, i]
            var    := mainloop.mLSE
            layout := i + h * mainloop.stride_LSE_log2[1] + b * mainloop.stride_LSE_log2[2] },
          { tensor := input.dsoftmax_sum[b, h, i]
            var    := mainloop.mdPsum
            layout := i + h * mainloop.stride_dPsum[1] + b * mainloop.stride_dPsum[2] },
        -- `dq_accum` in the tensor the mainloop adds it through, `mdQaccum` (`ptr_dQaccum`, `shape_dQaccum`,
        -- `stride_dQaccum`, `:619-620`, `:803-804`): its buffer the host's, `shape_dQaccum[0]` rows rounded to
        -- `kBlockM` (below), the last block's rows past `seqlen_q` the padding a tile adds to
        { tensor := state.dq_accum[b, h, i, d]
          var    := mainloop.mdQaccum
          layout := h * mainloop.stride_dQaccum[1] + b * mainloop.stride_dQaccum[2]
                    + i / kBlockM * (kBlockM * CollectiveMainloop.TileShape_MNK[2])
                    + (if CollectiveMainloop.dQ_swapAB then d else i % kBlockM) % 64 / 16 * 128 + (if CollectiveMainloop.dQ_swapAB then d else i % kBlockM) % 8 * 16 + (if CollectiveMainloop.dQ_swapAB then i % kBlockM else d) % (if CollectiveMainloop.dQ_swapAB then kBlockM / CollectiveMainloop.AtomLayoutMdQ else CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ)) % 8 / 2 * 4 + (if CollectiveMainloop.dQ_swapAB then d else i % kBlockM) % 16 / 8 * 2
                    + (if CollectiveMainloop.dQ_swapAB then i % kBlockM else d) % (if CollectiveMainloop.dQ_swapAB then kBlockM / CollectiveMainloop.AtomLayoutMdQ else CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ)) % 2 + (if CollectiveMainloop.dQ_swapAB then i % kBlockM else d) % (if CollectiveMainloop.dQ_swapAB then kBlockM / CollectiveMainloop.AtomLayoutMdQ else CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ)) / 8 * 512
                    + ((if CollectiveMainloop.dQ_swapAB then d else i % kBlockM) / 64 + (if CollectiveMainloop.dQ_swapAB then CollectiveMainloop.TileShape_MNK[2] else kBlockM) / 64 * ((if CollectiveMainloop.dQ_swapAB then i % kBlockM else d) / (if CollectiveMainloop.dQ_swapAB then kBlockM / CollectiveMainloop.AtomLayoutMdQ else CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ)))) * (kBlockM * CollectiveMainloop.TileShape_MNK[2] / CollectiveMainloop.NumMmaWarpGroups) },
        { tensor := state.dk_accum.entries[b, g, j, d]
          var    := epilogue.mdKaccum
          layout := g * epilogue.stride_dKaccum[1] + b * epilogue.stride_dKaccum[2]
                    + j / kBlockN * (kBlockN * CollectiveMainloop.TileShape_MNK[2])
                    + j % kBlockN % 64 / 16 * 128 + j % kBlockN % 8 * 16 + d % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) % 8 / 2 * 4 + j % kBlockN % 16 / 8 * 2
                    + d % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) % 2 + d % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) / 8 * 512
                    + (j % kBlockN / 64 + kBlockN / 64 * (d / (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)))) * (kBlockN * CollectiveMainloop.TileShape_MNK[2] / CollectiveMainloop.NumMmaWarpGroups) },
        { tensor := state.dv_accum.entries[b, g, j, e]
          var    := epilogue.mdVaccum
          layout := g * epilogue.stride_dVaccum[1] + b * epilogue.stride_dVaccum[2]
                    + j / kBlockN * (kBlockN * CollectiveMainloop.TileShape_MNK[2])
                    + j % kBlockN % 64 / 16 * 128 + j % kBlockN % 8 * 16 + e % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) % 8 / 2 * 4 + j % kBlockN % 16 / 8 * 2
                    + e % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) % 2 + e % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) / 8 * 512
                    + (j % kBlockN / 64 + kBlockN / 64 * (e / (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)))) * (kBlockN * CollectiveMainloop.TileShape_MNK[2] / CollectiveMainloop.NumMmaWarpGroups) },
        { tensor := state.dk.entries[b, j, g, d]
          var    := epilogue.ptr_dK
          layout := b * epilogue.stride_dK[3] + j * epilogue.stride_dK[0] + g * epilogue.stride_dK[2] + d },
        { tensor := state.dv.entries[b, j, g, e]
          var    := epilogue.ptr_dV
          layout := b * epilogue.stride_dV[3] + j * epilogue.stride_dV[0] + g * epilogue.stride_dV[2] + e },
          -- the semaphores 0 at the launch where the kernel is deterministic
          { holds := ∀ k : Fin (NM * B * (Hk * G)),
                       (if CollectiveMainloop.Deterministic then mainloop.dq_semaphore[(k : Layout.Expr)] = 0
                        else 1) },
          { holds := ∀ k : Fin (NN * B * Hk),
                       (if epilogue.dk_semaphore then
                          epilogue.dk_semaphore[(k : Layout.Expr)] = 0
                          ∧ epilogue.dv_semaphore[(k : Layout.Expr)] = 0
                        else 1) },
          -- the host launches the kernel only on problems not empty (`flash_api.cpp:1554`: `total_q`,
          -- `total_k` and `num_heads_k` positive, `total_q` the problems times `seqlen_q` where not
          -- varlen, `:1342`); for no rows of queries it zeroes `dk`, `dv` instead (`:1558`)
          { holds := 0 < mainloop.shape_Q[0] ∧ 0 < mainloop.shape_Q[3] ∧ 0 < mainloop.shape_K[0]
                     ∧ 0 < mainloop.shape_K[2] },
          -- the orders the layout gives: the accumulators through smem (`dQacc_use_TMA`, `:264`)
          { holds := CollectiveMainloop.TileShape_MNK[2] < 256 ∧ CollectiveMainloop.dKV_swapAB = 0 },
          -- one problem's rows a launch (varlen's accumulators, one buffer for all problems, not
          -- written): the host gives no sequence lengths
          { holds := Varlen = 0
                     ∧ mainloop.cu_seqlens_q = 0 ∧ mainloop.cu_seqlens_k = 0 ∧ mainloop.seqused_q = 0
                     ∧ mainloop.seqused_k = 0 ∧ epilogue.cu_seqlens = 0 ∧ epilogue.seqused = 0
                     ∧ scheduler.cu_seqlens = 0 ∧ scheduler.seqused = 0 },
          -- causal is a window of no bound to the left and 0 to the right, otherwise no window
          -- (`flash_api.cpp`)
          { holds := (if Is_causal then mainloop.window_size_left < 0 ∧ mainloop.window_size_right = 0
                      else if Is_local then 1
                      else mainloop.window_size_left < 0 ∧ mainloop.window_size_right < 0) },
          { tensor := B
            var    := mainloop.num_batch },
          { tensor := Hk
            var    := mainloop.shape_K[2] },
          { tensor := G
            var    := mainloop.qhead_per_khead_divmod.divisor },
          { tensor := D
            var    := mainloop.shape_Q[1] },
          { tensor := Dv
            var    := mainloop.shape_V[1] },
          { tensor := NM
            var    := ((mainloop.shape_Q[0] + kBlockM - 1) / kBlockM) },
          { tensor := NN
            var    := ((mainloop.shape_K[0] + kBlockN - 1) / kBlockN) },
          -- the shapes the host gives (`flash_bwd_launch_template.h:107`): `seqlen_q_rounded` the
          -- queries rounded to `kBlockM`, the head dimension rounded to `kHeadDim`
          { holds := mainloop.shape_Q[2] = mainloop.shape_K[2] * mainloop.qhead_per_khead_divmod.divisor
                     ∧ mainloop.shape_Q[3] = mainloop.num_batch ∧ mainloop.shape_K[1] = mainloop.shape_Q[1]
                     ∧ mainloop.shape_K[3] = mainloop.num_batch
                     ∧ mainloop.shape_V[0] = mainloop.shape_K[0] ∧ mainloop.shape_V[2] = mainloop.shape_K[2]
                     ∧ mainloop.shape_V[3] = mainloop.num_batch
                     ∧ mainloop.shape_dO[0] = mainloop.shape_Q[0] ∧ mainloop.shape_dO[1] = mainloop.shape_V[1]
                     ∧ mainloop.shape_dO[2] = mainloop.shape_Q[2] ∧ mainloop.shape_dO[3] = mainloop.num_batch
                     ∧ mainloop.shape_LSE[0] = (mainloop.shape_Q[0] + kBlockM - 1) / kBlockM * kBlockM
                     ∧ mainloop.shape_LSE[1] = mainloop.shape_Q[2] ∧ mainloop.shape_LSE[2] = mainloop.num_batch
                     ∧ mainloop.shape_dQaccum[0] = mainloop.shape_LSE[0] * CollectiveMainloop.TileShape_MNK[2]
                     ∧ mainloop.shape_dQaccum[1] = mainloop.shape_Q[2]
                     ∧ mainloop.shape_dQaccum[2] = mainloop.num_batch
                     ∧ mainloop.qhead_per_khead_divmod.divisor
                       = (mainloop.shape_Q[2] + mainloop.shape_K[2] - 1) / mainloop.shape_K[2]
                     ∧ mainloop.attention_chunk_divmod.divisor = 0 },
          { holds := (if epilogue.ptr_dKaccum then
                        epilogue.shape_dKaccum[0] = (mainloop.shape_K[0] + kBlockN - 1) / kBlockN * kBlockN * CollectiveMainloop.TileShape_MNK[2]
                        ∧ epilogue.shape_dKaccum[1] = mainloop.shape_K[2]
                        ∧ epilogue.shape_dKaccum[2] = mainloop.num_batch
                        ∧ epilogue.shape_dVaccum[0] = epilogue.shape_dKaccum[0]
                        ∧ epilogue.shape_dVaccum[1] = mainloop.shape_K[2]
                        ∧ epilogue.shape_dVaccum[2] = mainloop.num_batch
                        ∧ epilogue.qhead_per_khead_divmod.divisor = mainloop.qhead_per_khead_divmod.divisor
                        ∧ epilogue.num_batch = mainloop.num_batch
                      else 1) },
          -- (`dk`, `dv` themselves, `CollectiveEpilogueBwd`, only where the query and key heads are as many:
          -- the host's `GQA` is `h != h_k`, `flash_bwd_launch_template.h:300`, the epilogue `!GQA`'s, `:92`)
          { holds := (if epilogue.ptr_dK then
                        mainloop.shape_Q[2] = mainloop.shape_K[2]
                        ∧ epilogue.shape_dK[0] = mainloop.shape_K[0] ∧ epilogue.shape_dK[1] = mainloop.shape_Q[1]
                        ∧ epilogue.shape_dK[2] = mainloop.shape_Q[2] ∧ epilogue.shape_dK[3] = mainloop.num_batch
                        ∧ epilogue.shape_dV[0] = mainloop.shape_K[0] ∧ epilogue.shape_dV[1] = mainloop.shape_V[1]
                        ∧ epilogue.shape_dV[2] = mainloop.shape_Q[2] ∧ epilogue.shape_dV[3] = mainloop.num_batch
                      else 1) },
          -- the epilogue's outputs given: `dk`, `dv` without grouped-query attention, else their
          -- accumulators (`flash_bwd_launch_template.h:138`), each a tensor's data (`flash_api.cpp:229`,
          -- `:1443`–`:1467`; `zeros` where grouped, `:1493`, `:1515`), a problem not empty (`:1554`)
          { holds := (if epilogue.ptr_dK then 1 else if epilogue.ptr_dKaccum then 1 else 0)
                     ∧ (if epilogue.ptr_dV then 1 else if epilogue.ptr_dVaccum then 1 else 0) },
          -- `dk`, `dv`'s rows stored by 128 bits (eight elements a store, `copy.hpp:59`'s `st.global.v2.u64`), aligned
          -- to 16 bytes: the interface allocates them by `torch.empty_like(k)`, `(v)` (`flash_attn_interface.py:424`,
          -- `:614`, `:716`) or splits them from one `dqkv` at multiples of `head_size · 2` bytes (`:519-526`, `head_size`
          -- a multiple of 8, `pre`); `mha_bwd` checks only `dk.stride(-1) == 1`, `dv.stride(-1) == 1`
          -- (`flash_api.cpp:1447`, `:1460`), not the pointers or the other strides
          { holds := (if epilogue.ptr_dK then
                        epilogue.ptr_dK % 16 = 0 ∧ epilogue.stride_dK[0] % 8 = 0 ∧ epilogue.stride_dK[2] % 8 = 0
                        ∧ epilogue.stride_dK[3] % 8 = 0
                        ∧ epilogue.ptr_dV % 16 = 0 ∧ epilogue.stride_dV[0] % 8 = 0 ∧ epilogue.stride_dV[2] % 8 = 0
                        ∧ epilogue.stride_dV[3] % 8 = 0
                      else 1) },
          -- the TMA maps of `dk`, `dv` made of `ptr_dK`, `stride_dK` (`ptr_dV`, `stride_dV`, `epilogue_bwd.hpp:116`)
          -- wherever the epilogue stores them by TMA: `CollectiveEpilogueBwd` (`ptr_dK` given, not null above)
          -- and not `Varlen` (its `Use_TMA = !Varlen`, `epilogue_bwd.hpp:31`), the host building both maps
          -- there (`:137-148`); the instances' kinds, not the maps' own bases, decide it
          { holds := (if epilogue.ptr_dK then (if Varlen then 1 else
                        epilogue.tma_store_dK = epilogue.ptr_dK ∧ epilogue.tma_store_dK.stride[1] = epilogue.stride_dK[0]
                        ∧ epilogue.tma_store_dK.stride[2] = epilogue.stride_dK[2]
                        ∧ epilogue.tma_store_dK.stride[3] = epilogue.stride_dK[3]
                        ∧ epilogue.tma_store_dV = epilogue.ptr_dV ∧ epilogue.tma_store_dV.stride[1] = epilogue.stride_dV[0]
                        ∧ epilogue.tma_store_dV.stride[2] = epilogue.stride_dV[2]
                        ∧ epilogue.tma_store_dV.stride[3] = epilogue.stride_dV[3]
                        -- (and their extents the tensors' shapes, `make_tma_copy` of `mdK = make_tensor(ptr_dK,
                        -- shape_dK, stride_dK)`, `epilogue_bwd.hpp:135-142`: dimension 0 the head dimension's,
                        -- the map's basis `(_1@1, _1@0, _1@2, _1@3)`, as its strides)
                        ∧ epilogue.tma_store_dK.dim[0] = epilogue.shape_dK[1] ∧ epilogue.tma_store_dK.dim[1] = epilogue.shape_dK[0]
                        ∧ epilogue.tma_store_dK.dim[2] = epilogue.shape_dK[2] ∧ epilogue.tma_store_dK.dim[3] = epilogue.shape_dK[3]
                        ∧ epilogue.tma_store_dV.dim[0] = epilogue.shape_dV[1] ∧ epilogue.tma_store_dV.dim[1] = epilogue.shape_dV[0]
                        ∧ epilogue.tma_store_dV.dim[2] = epilogue.shape_dV[2] ∧ epilogue.tma_store_dV.dim[3] = epilogue.shape_dV[3])
                      else 1) },
          -- the TMA maps of `q`, `dout`, `k`, `v`, each of its tensor's shape (`make_tma_copy_A_sm90`,
          -- `make_tma_copy_B_sm90` of `mQ = make_tensor(ptr_Q, shape_Q, stride_Q)`, `mdO`, `mK`, `mV`,
          -- `mainloop_bwd_sm90_tma_gmma_ws.hpp:357-382`): dimension 0 the head dimension's, 1 the rows', 2 the
          -- heads', 3 the batch's (each map's basis `(_1@1, _1@0, _1@2, _1@3)`, as the layouts' strides above)
          { holds := mainloop.tma_load_Q.dim[0] = mainloop.shape_Q[1] ∧ mainloop.tma_load_Q.dim[1] = mainloop.shape_Q[0]
                     ∧ mainloop.tma_load_Q.dim[2] = mainloop.shape_Q[2] ∧ mainloop.tma_load_Q.dim[3] = mainloop.shape_Q[3]
                     ∧ mainloop.tma_load_dO.dim[0] = mainloop.shape_dO[1] ∧ mainloop.tma_load_dO.dim[1] = mainloop.shape_dO[0]
                     ∧ mainloop.tma_load_dO.dim[2] = mainloop.shape_dO[2] ∧ mainloop.tma_load_dO.dim[3] = mainloop.shape_dO[3]
                     ∧ mainloop.tma_load_K.dim[0] = mainloop.shape_K[1] ∧ mainloop.tma_load_K.dim[1] = mainloop.shape_K[0]
                     ∧ mainloop.tma_load_K.dim[2] = mainloop.shape_K[2] ∧ mainloop.tma_load_K.dim[3] = mainloop.shape_K[3]
                     ∧ mainloop.tma_load_V.dim[0] = mainloop.shape_V[1] ∧ mainloop.tma_load_V.dim[1] = mainloop.shape_V[0]
                     ∧ mainloop.tma_load_V.dim[2] = mainloop.shape_V[2] ∧ mainloop.tma_load_V.dim[3] = mainloop.shape_V[3] },
          -- the head dimensions this kernel's `kHeadDim` holds: the host rounds the larger of `d`, `dv` up
          -- (`round_up_headdim(max(head_size, head_size_v))`, `flash_api.cpp:1368`, `:492`) and launches the
          -- kernel of that rounding (`d_rounded == 128`, `:1216`)
          { holds := mainloop.shape_Q[1] ≤ CollectiveMainloop.TileShape_MNK[2]
                     ∧ mainloop.shape_V[1] ≤ CollectiveMainloop.TileShape_MNK[2] },
          { holds := Layout.Expr.fastDivmod mainloop.qhead_per_khead_divmod },
          { holds := Layout.Expr.fastDivmod mainloop.attention_chunk_divmod },
          { holds := (if epilogue.ptr_dKaccum then Layout.Expr.fastDivmod epilogue.qhead_per_khead_divmod
                      else 1) },
          { holds := 0 ≤ hw_info.device_id ∧ 0 < hw_info.sm_count ∧ hw_info.max_active_clusters = 0
                     ∧ hw_info.cluster_shape.x = 0 ∧ hw_info.cluster_shape.y = 0
                     ∧ hw_info.cluster_shape.z = 0 ∧ hw_info.cluster_shape_fallback.x = 0
                     ∧ hw_info.cluster_shape_fallback.y = 0 ∧ hw_info.cluster_shape_fallback.z = 0 },
          -- the scheduler over blocks of `kBlockN` keys (`:173`): causal, longest first
          -- (`SingleTileBwdLPTScheduler`, its heads in sections that fit L2, `tile_scheduler.hpp:387`);
          -- otherwise a block, head and problem each (`SingleTileScheduler`)
          { holds := scheduler.seqlen = mainloop.shape_K[0]
                     ∧ (if Is_causal then
                          scheduler.total_blocks
                            = (mainloop.shape_K[0] + kBlockN - 1) / kBlockN * mainloop.shape_Q[2]
                              * mainloop.num_batch
                          ∧ scheduler.block_divmod.divisor = (mainloop.shape_K[0] + kBlockN - 1) / kBlockN
                          ∧ scheduler.head_divmod.divisor = mainloop.shape_Q[2]
                          ∧ 1 ≤ scheduler.l2_minor_divmod.divisor
                          ∧ scheduler.l2_major_divmod.divisor
                            = scheduler.l2_minor_divmod.divisor * scheduler.block_divmod.divisor
                          ∧ scheduler.num_hb_quotient
                            = mainloop.shape_Q[2] * mainloop.num_batch / scheduler.l2_minor_divmod.divisor
                          ∧ scheduler.l2_minor_residual_divmod.divisor
                            = (if mainloop.shape_Q[2] * mainloop.num_batch % scheduler.l2_minor_divmod.divisor = 0
                               then 1
                               else mainloop.shape_Q[2] * mainloop.num_batch % scheduler.l2_minor_divmod.divisor)
                        else
                          scheduler.num_blocks = (mainloop.shape_K[0] + kBlockN - 1) / kBlockN
                          ∧ scheduler.num_head = mainloop.shape_Q[2] ∧ scheduler.num_batch = mainloop.num_batch
                          ∧ scheduler.num_splits = 1
                          ∧ scheduler.qhead_per_khead = mainloop.qhead_per_khead_divmod.divisor
                          ∧ scheduler.nsplits_divmod.divisor = 1 ∧ scheduler.num_splits_dynamic_ptr = 0) },
          { holds := (if Is_causal then
                        Layout.Expr.fastDivmod scheduler.block_divmod
                        ∧ Layout.Expr.fastDivmod scheduler.head_divmod
                        ∧ Layout.Expr.fastDivmod scheduler.l2_minor_divmod
                        ∧ Layout.Expr.fastDivmod scheduler.l2_major_divmod
                        ∧ Layout.Expr.fastDivmod scheduler.l2_minor_residual_divmod
                      else Layout.Expr.fastDivmod scheduler.nsplits_divmod) },
          -- softcapping compiled in where `softcap > 0` (`flash_api.cpp:1253`), `softcap_val` then `scale / cap > 0`,
          -- else `0` (`mainloop_bwd_sm90_tma_gmma_ws.hpp:407`)
          { tensor := (decide (input.softcap_val ≠ 0))
            var    := CollectiveMainloop.Has_softcap },
          { grid := ((if Is_causal then scheduler.total_blocks
                      else (mainloop.shape_K[0] + kBlockN - 1) / kBlockN),
                     (if Is_causal then 1 else mainloop.shape_Q[2]),
                     (if Is_causal then 1 else mainloop.num_batch)) },
          { block := (MaxThreadsPerBlock, 1, 1) } ]

        -- each output stored to a `scaled` tolerance (`Magnitude.design.md`): `|a − b| ≤ tol · s + floor`, `s` its scale
        -- (`BwdState.scale`), tol `7e-2`, floor `1e-5` (the user's choice, 2026-11-16: the bound proved for dK at
        -- `seqlen ≤ 2^20` is `6.05e-2` of the scale; PyTorch's bf16 default `1.6e-2` held at no sequence length)
        outputs := [
        { tensor := state.dq_accum[b, h, i, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (BwdState.scale old(state) input).dq_accum[b, h, i, d]
          var    := mainloop.mdQaccum
          layout := h * mainloop.stride_dQaccum[1] + b * mainloop.stride_dQaccum[2]
                    + i / kBlockM * (kBlockM * CollectiveMainloop.TileShape_MNK[2])
                    + (if CollectiveMainloop.dQ_swapAB then d else i % kBlockM) % 64 / 16 * 128 + (if CollectiveMainloop.dQ_swapAB then d else i % kBlockM) % 8 * 16 + (if CollectiveMainloop.dQ_swapAB then i % kBlockM else d) % (if CollectiveMainloop.dQ_swapAB then kBlockM / CollectiveMainloop.AtomLayoutMdQ else CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ)) % 8 / 2 * 4 + (if CollectiveMainloop.dQ_swapAB then d else i % kBlockM) % 16 / 8 * 2
                    + (if CollectiveMainloop.dQ_swapAB then i % kBlockM else d) % (if CollectiveMainloop.dQ_swapAB then kBlockM / CollectiveMainloop.AtomLayoutMdQ else CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ)) % 2 + (if CollectiveMainloop.dQ_swapAB then i % kBlockM else d) % (if CollectiveMainloop.dQ_swapAB then kBlockM / CollectiveMainloop.AtomLayoutMdQ else CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ)) / 8 * 512
                    + ((if CollectiveMainloop.dQ_swapAB then d else i % kBlockM) / 64 + (if CollectiveMainloop.dQ_swapAB then CollectiveMainloop.TileShape_MNK[2] else kBlockM) / 64 * ((if CollectiveMainloop.dQ_swapAB then i % kBlockM else d) / (if CollectiveMainloop.dQ_swapAB then kBlockM / CollectiveMainloop.AtomLayoutMdQ else CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutMdQ)))) * (kBlockM * CollectiveMainloop.TileShape_MNK[2] / CollectiveMainloop.NumMmaWarpGroups) },
        { tensor := state.dk_accum.entries[b, g, j, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (BwdState.scale old(state) input).dk_accum.entries[b, g, j, d]
          var    := epilogue.mdKaccum
          layout := g * epilogue.stride_dKaccum[1] + b * epilogue.stride_dKaccum[2]
                    + j / kBlockN * (kBlockN * CollectiveMainloop.TileShape_MNK[2])
                    + j % kBlockN % 64 / 16 * 128 + j % kBlockN % 8 * 16 + d % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) % 8 / 2 * 4 + j % kBlockN % 16 / 8 * 2
                    + d % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) % 2 + d % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) / 8 * 512
                    + (j % kBlockN / 64 + kBlockN / 64 * (d / (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)))) * (kBlockN * CollectiveMainloop.TileShape_MNK[2] / CollectiveMainloop.NumMmaWarpGroups) },
        { tensor := state.dv_accum.entries[b, g, j, e]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (BwdState.scale old(state) input).dv_accum.entries[b, g, j, e]
          var    := epilogue.mdVaccum
          layout := g * epilogue.stride_dVaccum[1] + b * epilogue.stride_dVaccum[2]
                    + j / kBlockN * (kBlockN * CollectiveMainloop.TileShape_MNK[2])
                    + j % kBlockN % 64 / 16 * 128 + j % kBlockN % 8 * 16 + e % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) % 8 / 2 * 4 + j % kBlockN % 16 / 8 * 2
                    + e % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) % 2 + e % (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)) / 8 * 512
                    + (j % kBlockN / 64 + kBlockN / 64 * (e / (CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV)))) * (kBlockN * CollectiveMainloop.TileShape_MNK[2] / CollectiveMainloop.NumMmaWarpGroups) },
        -- `dk`, `dv` by TMA (`Use_TMA`, not varlen), each map as the host builds it (`make_tma_copy` of
        -- `SmemLayoutdKVTMA`, `epilogue_bwd.hpp:116-127`): its box `kBlockN` rows of the width of the
        -- swizzle atom `ss_smem_selector` picks by the head-dimension extent `kHeadDim / AtomLayoutKdKV`
        -- (`:50-53`), `AtomLayoutKdKV` the warpgroups by `AtomLayoutNdKV` (`flash_bwd_launch_template.h:93`),
        -- as the loads'; a tile without queries zeroed through `ptr_dK`, `ptr_dV`
        -- (`store_zero`, `:279`), the map's own pointer and strides (the launch's conditions)
        { tensor := state.dk.entries[b, j, g, d]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (BwdState.scale old(state) input).dk.entries[b, j, g, d]
          var    := epilogue.tma_store_dK
          box    := ((if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 64 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 32 = 0 then 32 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 16 = 0 then 16 else 8), kBlockN, 1, 1)
          swizzle := (if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 64 = 0 then 128 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 32 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 16 = 0 then 32 else 0)
          layout := b * epilogue.tma_store_dK.stride[3] + j * epilogue.tma_store_dK.stride[1]
                    + g * epilogue.tma_store_dK.stride[2] + d },
        { tensor := state.dv.entries[b, j, g, e]
          tolerance := (.scaled (7 / 100) (1 / 100000))
          scale := (BwdState.scale old(state) input).dv.entries[b, j, g, e]
          var    := epilogue.tma_store_dV
          box    := ((if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 64 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 32 = 0 then 32 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 16 = 0 then 16 else 8), kBlockN, 1, 1)
          swizzle := (if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 64 = 0 then 128 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 32 = 0 then 64 else if CollectiveMainloop.TileShape_MNK[2] / (CollectiveMainloop.NumMmaWarpGroups / CollectiveMainloop.AtomLayoutNdKV) % 16 = 0 then 32 else 0)
          layout := b * epilogue.tma_store_dV.stride[3] + j * epilogue.tma_store_dV.stride[1]
                    + g * epilogue.tma_store_dV.stride[2] + e },
          { workspace := ∀ k : Fin (NM * B * (Hk * G)), mainloop.dq_semaphore[(k : Layout.Expr)] },
          { workspace := ∀ k : Fin (NN * B * Hk), epilogue.dk_semaphore[(k : Layout.Expr)] },
          { workspace := ∀ k : Fin (NN * B * Hk), epilogue.dv_semaphore[(k : Layout.Expr)] } ] } }

end CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90
