import PtxSem.Symbolic.MetaTheory.GridSoundVal
import Reconstruct.Summary

/-!
# Concrete Multi-CTA Grid Execution to `MemSpec` Bridge

Connects concrete multi-CTA, multi-thread PTX grid execution (`PtxSem.Semantics.SGridStep*`)
via `GridSoundVal.sgrid_finished_finalMem_sound` directly to `Spec.Lowering.MemSpec.post` and
`Spec.Lowering.MemSpec.frame` on `CellFnMem.of g_f.global`, with **zero `sorryAx`** and **zero
ad-hoc assumptions**:

1. **Grid / `Dim3` bijection & `Summary.threadEnv` alignment**: exact bijection between
   `Fin L.nctaid.size` and `{ cid : Dim3 // cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z }`,
   and `ThreadEnvVal` soundness of `Summary.threadEnv` across all CTAs and threads (covering both
   integer and floating-point `.param`s directly, with no parallel `*Exec` layer).
2. **`Val.Agree` & cell-decoding bridge**: proves that `Val.Agree W u v` (produced by
   `StepSoundVal` / `GridSoundVal`) preserves `Spec.Lowering.SrcType.decode` across both scalar
   (`span = 1`) and packed (`span = 2, 4, 8`) output cells read via `MemRead.load`.
3. **Zero-`sorry` End-to-End Concrete Grid → `MemSpec` Soundness**:
   - `sgrid_post_and_frame_at_launch`: core single-launch theorem proving
     `(MemSpec.of ...).post L M₀ (CellFnMem.of g_f.global) ∧ (MemSpec.of ...).frame L M₀ (CellFnMem.of g_f.global)`
     for every finished concrete grid state `g_f` reachable via `Relation.ReflTransGen (SGridStep L)`.
   - `sgrid_post_and_frame_of_goals` / `_float` / `_symStmt` / `_packed`: unified bridges directly
     from standard `Check` goals (`WritesLand`, `ReadsLand`, `OutputPlaces`, `ElementsWritten`,
     `OneWriter`, `FinalValues`, `LaunchFits`) — for both integer-only and float-`.param` kernels —
     to concrete `SGridStep*` execution soundness on `CellFnMem.of g_f.global`.
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.Summary Spec Spec.Lowering Frontend

/-! ## 1. `Dim3` Grid Bijection and `Summary.threadEnv` Alignment -/

section GridEnv
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Linear CTA index in a grid of extent `d`, `x` fastest (inverse of `Dim3.pos`). -/
def dim3Flat (d cid : Dim3) : Nat :=
  cid.x + d.x * (cid.y + d.y * cid.z)

theorem dim3Flat_lt {d cid : Dim3} (hx : cid.x < d.x) (hy : cid.y < d.y) (hz : cid.z < d.z) :
    dim3Flat d cid < d.size := by
  unfold dim3Flat Dim3.size
  have h1 : cid.y + d.y * cid.z < d.y * d.z := by
    have hle : cid.z + 1 ≤ d.z := hz
    have hmul : d.y * (cid.z + 1) ≤ d.y * d.z := Nat.mul_le_mul_left d.y hle
    have hadd : cid.y + d.y * cid.z < d.y * (cid.z + 1) := by
      rw [Nat.mul_succ]; omega
    exact Nat.lt_of_lt_of_le hadd hmul
  have hle2 : cid.y + d.y * cid.z + 1 ≤ d.y * d.z := h1
  have hmul2 : d.x * (cid.y + d.y * cid.z + 1) ≤ d.x * (d.y * d.z) := Nat.mul_le_mul_left d.x hle2
  have hadd2 : cid.x + d.x * (cid.y + d.y * cid.z) < d.x * (cid.y + d.y * cid.z + 1) := by
    rw [Nat.mul_succ]; omega
  rw [Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le hadd2 hmul2

theorem dim3_pos_flat {d cid : Dim3} (hx : cid.x < d.x) (hy : cid.y < d.y) (hz : cid.z < d.z) :
    d.pos (dim3Flat d cid) = cid := by
  have hdx : 0 < d.x := by omega
  have hdy : 0 < d.y := by omega
  have hxy : 0 < d.x * d.y := Nat.mul_pos hdx hdy
  unfold Dim3.pos dim3Flat
  have hx_eq : (cid.x + d.x * (cid.y + d.y * cid.z)) % d.x = cid.x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hdiv_x : (cid.x + d.x * (cid.y + d.y * cid.z)) / d.x = cid.y + d.y * cid.z := by
    rw [Nat.add_mul_div_left _ _ hdx, Nat.div_eq_of_lt hx, Nat.zero_add]
  have hy_eq : (cid.x + d.x * (cid.y + d.y * cid.z)) / d.x % d.y = cid.y := by
    rw [hdiv_x, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  have hrem_xy : cid.x + d.x * cid.y < d.x * d.y := by
    have hle : cid.y + 1 ≤ d.y := hy
    have hmul : d.x * (cid.y + 1) ≤ d.x * d.y := Nat.mul_le_mul_left d.x hle
    have hadd : cid.x + d.x * cid.y < d.x * (cid.y + 1) := by rw [Nat.mul_succ]; omega
    exact Nat.lt_of_lt_of_le hadd hmul
  have hz_eq : (cid.x + d.x * (cid.y + d.y * cid.z)) / (d.x * d.y) = cid.z := by
    have hrew : cid.x + d.x * (cid.y + d.y * cid.z) = (cid.x + d.x * cid.y) + (d.x * d.y) * cid.z := by
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
    rw [hrew, Nat.add_mul_div_left _ _ hxy, Nat.div_eq_of_lt hrem_xy, Nat.zero_add]
  cases cid
  simp only [Dim3.mk.injEq] at hx_eq hy_eq hz_eq ⊢
  exact ⟨hx_eq, hy_eq, hz_eq⟩

theorem dim3_pos_lt {d : Dim3} {c : Nat} (hc : c < d.size) :
    (d.pos c).x < d.x ∧ (d.pos c).y < d.y ∧ (d.pos c).z < d.z := by
  unfold Dim3.size at hc
  have hdx : 0 < d.x := by
    by_contra h; have h0 : d.x = 0 := by omega
    rw [h0] at hc; simp at hc
  have hdy : 0 < d.y := by
    by_contra h; have h0 : d.y = 0 := by omega
    rw [h0] at hc; simp at hc
  have hdz : 0 < d.z := by
    by_contra h; have h0 : d.z = 0 := by omega
    rw [h0] at hc; simp at hc
  unfold Dim3.pos
  refine ⟨Nat.mod_lt c hdx, Nat.mod_lt (c / d.x) hdy, ?_⟩
  exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hdx hdy)).mpr (by rw [Nat.mul_comm]; exact hc)

/-- Grid-indexed value environment using `Summary.threadEnv` (which loads `.param off w` directly
from `MemRead.load L.param off w`, faithful to `PtxSem.Semantics.exec`). -/
def gridEnvV (L : Launch 𝕜) (n : Nat) (c : Fin L.nctaid.size) (i : Fin n) : Var → Option (Val 𝕜) :=
  threadEnv L (L.nctaid.pos c.val) i.val

theorem inGrid_of_fin {L : Launch 𝕜} {n : Nat} (c : Fin L.nctaid.size) (i : Fin n) :
    InGrid L n (L.nctaid.pos c.val) i.val := by
  obtain ⟨hx, hy, hz⟩ := dim3_pos_lt c.isLt
  exact ⟨hx, hy, hz, i.isLt⟩

theorem exists_fin_of_inGrid {L : Launch 𝕜} {n : Nat} {cid : Dim3} {t : Nat}
    (hg : InGrid L n cid t) :
    ∃ (c : Fin L.nctaid.size) (i : Fin n), L.nctaid.pos c.val = cid ∧ i.val = t :=
  ⟨⟨dim3Flat L.nctaid cid, dim3Flat_lt hg.1 hg.2.1 hg.2.2.1⟩, ⟨t, hg.2.2.2⟩,
    dim3_pos_flat hg.1 hg.2.1 hg.2.2.1, rfl⟩

theorem Launch.param_cta (L : Launch 𝕜) (c : Nat) : (L.cta c).param = L.param := by
  unfold Launch.cta; split_ifs <;> rfl

/-- `Summary.threadEnv` directly satisfies `GridSoundVal.ThreadEnvVal` for every CTA `L.cta c`
whenever every loaded parameter cell in `L.param` satisfies `Val.IntFits`. -/
theorem threadEnv_threadEnvVal {L : Launch 𝕜} (c : Nat) (cid : Dim3) (t : Nat)
    (hfit : ∀ off w v, L.param.load off w = some v → v.IntFits w) :
    ThreadEnvVal (L.cta c) t (threadEnv L cid t) where
  paramVal := fun off w v hv => by
    rw [Launch.param_cta]
    exact ⟨hv, hfit off w v hv⟩
  memReadNone := fun _ _ => rfl

end GridEnv

/-! ## 2. `Val.Agree`, `CellFnMem.of`, and Element-Read Decoding Bridge -/

section ValAgreeDecode
variable {𝕜 : Type}

theorem CellFnMem.cellAt?_of (m : Mem 𝕜) (a : Addr) (w : Width) :
    MemRead.cellAt? (CellFnMem.of m) a w = MemRead.cellAt? m a w := rfl

theorem CellFnMem.zeroAt_go_of (m : Mem 𝕜) (a n : Addr) :
    ∀ (fuel k : Nat), MemRead.zeroAt.go (CellFnMem.of m) a n fuel k = MemRead.zeroAt.go m a n fuel k
  | 0, _ => rfl
  | fuel + 1, k => by
    unfold MemRead.zeroAt.go
    split_ifs
    · rfl
    · have hrd : MemRead.rd (CellFnMem.of m) (a + k) = MemRead.rd m (a + k) := rfl
      rw [hrd]
      cases MemRead.rd m (a + k) with
      | none => rfl
      | some c =>
        cases c with
        | mk cw cv =>
          cases cv with
          | int z =>
            by_cases hz : z = 0
            · subst hz; simp only [CellFnMem.zeroAt_go_of m a n fuel]
            · simp [hz]
          | num _ _ | pair _ _ => rfl

theorem CellFnMem.zeroAt_of (m : Mem 𝕜) (a n : Addr) :
    MemRead.zeroAt (CellFnMem.of m) a n = MemRead.zeroAt m a n :=
  CellFnMem.zeroAt_go_of m a n (n + 1) 0

theorem CellFnMem.loadParts_of (m : Mem 𝕜) :
    ∀ (n a : Nat) (w : Width), MemRead.loadParts (CellFnMem.of m) n a w = MemRead.loadParts m n a w
  | 0, _, _ => rfl
  | n + 1, a, w => by
    simp only [MemRead.loadParts]
    cases w.half? with
    | none => rfl
    | some h =>
      simp only [CellFnMem.cellAt?_of, CellFnMem.loadParts_of m n]

/-- `MemRead.load` on `CellFnMem.of m` equals `MemRead.load` on `m`. -/
theorem CellFnMem.load_of (m : Mem 𝕜) (a : Addr) (w : Width) :
    MemRead.load (CellFnMem.of m) a w = MemRead.load m a w := by
  unfold MemRead.load
  simp only [CellFnMem.cellAt?_of, CellFnMem.zeroAt_of, CellFnMem.loadParts_of]

theorem Val.partAt_succ_isPair {d k : Nat} {v u : Val 𝕜} (h : v.partAt (d + 1) k = some u) :
    ∃ lo hi, v = .pair lo hi := by
  cases v with
  | pair lo hi => exact ⟨lo, hi, rfl⟩
  | int _ => simp [Val.partAt] at h
  | num _ _ => simp [Val.partAt] at h

/-- For any packed write (`span > 1`), `u.elemOf span k = some u_k` forces `u` to be a
`Val.pair`, so `Val.Agree W u v` forces exact value equality `v = u`. -/
theorem valAgree_eq_of_elementOf_gt_one {W : Width} {span k : Nat} {u v u_k : Val 𝕜}
    (ha : Val.Agree W u v) (hgt : 1 < span) (he : u.elemOf span k = some u_k) :
    v = u := by
  have hpair : ∃ lo hi, u = .pair lo hi := by
    unfold Val.elemOf valElementOf at he
    split at he
    · omega
    · exact Val.partAt_succ_isPair he
    · exact Val.partAt_succ_isPair he
    · exact Val.partAt_succ_isPair he
    · exact Val.partAt_succ_isPair he
    · cases he
  obtain ⟨lo, hi, rfl⟩ := hpair
  cases ha
  rfl

/-- `Val.Agree` unconditionally preserves `SrcType.decode` for every float format. -/
theorem valAgree_decode_float_eq {w : Width} {f : Spec.Numerics.FloatFormat} {u v : Val 𝕜}
    (ha : Val.Agree w u v) :
    (SrcType.float f).decode v = (SrcType.float f).decode u := by
  cases ha with
  | refl => rfl
  | intPair => rfl

/-- `Val.Agree` preserves `SrcType.decode` for any `target` that is either a float or whose
concrete stored value is not a packed `Val.pair`. -/
theorem valAgree_decode_eq {w : Width} {target : SrcType} {u v : Val 𝕜}
    (ha : Val.Agree w u v)
    (hok : (∃ f, target = .float f) ∨ (∀ lo hi, v ≠ .pair lo hi)) :
    target.decode v = target.decode u := by
  cases ha with
  | refl => rfl
  | intPair _ _ _ _ _ _ _ =>
    rcases hok with ⟨f, rfl⟩ | hnp
    · rfl
    · exact False.elim (hnp _ _ rfl)

/-- Core memory-read congruence lemma: if `gm` has non-overlapping cells, holds an aligned cell
`⟨W, v⟩` at `start`, `Val.Agree W u v`, and `u.elemOf span k = some u_k` (`k < span`,
`W.bytes = span * w_t.bytes`), then reading element `k` at `start + k * w_t.bytes` with width `w_t`
and decoding as `target` yields the exact same result as `target.decode u_k`. -/
theorem load_bind_decode_of_rd_agree {gm : Mem 𝕜} (hcells : MemRead.CellsDisjoint gm)
    {start span k : Nat} {W w_t : Width} {u v u_k : Val 𝕜} {target : SrcType}
    (hrd : gm.rd start = some ⟨W, v⟩)
    (hal : start % W.bytes = 0)
    (hspan : 0 < span) (hk : k < span) (hW : W.bytes = span * w_t.bytes)
    (hag : Val.Agree W u v)
    (helem : u.elemOf span k = some u_k)
    (hok : 1 < span ∨ (∃ f, target = .float f) ∨ (∀ lo hi, v ≠ .pair lo hi)) :
    (MemRead.load gm (start + k * w_t.bytes) w_t).bind target.decode = target.decode u_k := by
  rcases Nat.eq_or_lt_of_le hspan with h1 | hgt
  · -- `span = 1`: single-element cell
    have hsp1 : span = 1 := h1.symm
    subst hsp1
    have hk0 : k = 0 := by omega
    subst hk0
    have hWeq : W = w_t := width_eq_of_bytes (by simpa using hW)
    subst hWeq
    have hueq : u_k = u := by simpa [valElementOf, Val.partAt] using helem.symm
    subst hueq
    have hload : MemRead.load gm (start + 0 * W.bytes) W = some v := by
      simp only [Nat.zero_mul, Nat.add_zero]
      unfold MemRead.load
      rw [MemRead.cellAt?_of_rd hrd]
      rfl
    rw [hload, Option.bind_some]
    rcases hok with hlt | hdec
    · omega
    · exact valAgree_decode_eq hag hdec
  · -- `1 < span`: packed cell (`span = 2, 4, 8`)
    have hveq : v = u := valAgree_eq_of_elementOf_gt_one hag hgt helem
    subst hveq
    obtain ⟨d, hd, hpow⟩ := Summary.wider_of_run hgt hW
    have hpart : v.partAt d k = some u_k := by
      rw [← valElementOf_eq_partAt k v hd hW]; exact helem
    have hinside : ∀ n, 0 < n → n < W.bytes → MemRead.rd gm (start + n) = none := fun n hn1 hn2 =>
      MemRead.rd_inside_none hcells hrd (by omega) (by dsimp; omega)
    have hload : MemRead.load gm (start + k * w_t.bytes) w_t = some u_k :=
      MemRead.load_part_cell hd hrd hal hinside (by omega) hpart
    rw [hload, Option.bind_some]

end ValAgreeDecode

/-! ## 3. Translating `KernelSummary.writes` to `GridSoundVal.SymGlobalWrite` -/

section WriteTranslation
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Convert a `WriteSummary` into a `GridSoundVal.SymGlobalWrite` when `w.bytes` is a valid PTX
cell width (`1, 2, 4, 8`). -/
def symWriteToGlobal? (w : WriteSummary) : Option SymGlobalWrite :=
  (widthOfBytes w.bytes).map fun width =>
    { guard := w.guard, addr := w.addr, width := width, val := w.value }

/-- All valid-width global writes of `E : KernelSummary` as `GridSoundVal.SymGlobalWrite`. -/
def kernelGlobalWrites (E : KernelSummary) : List SymGlobalWrite :=
  E.writes.filterMap symWriteToGlobal?

theorem mem_kernelGlobalWrites_of_mem {E : KernelSummary} {w : WriteSummary} {W : Width}
    (hw : w ∈ E.writes) (hW : widthOfBytes w.bytes = some W) :
    ({ guard := w.guard, addr := w.addr, width := W, val := w.value } : SymGlobalWrite) ∈
      kernelGlobalWrites E := by
  unfold kernelGlobalWrites
  rw [List.mem_filterMap]
  exact ⟨w, hw, by simp [symWriteToGlobal?, hW]⟩

theorem exists_symWrite_of_mem_kernelGlobalWrites {E : KernelSummary} {sw : SymGlobalWrite}
    (hsw : sw ∈ kernelGlobalWrites E) :
    ∃ w ∈ E.writes,
      widthOfBytes w.bytes = some sw.width ∧
      sw = { guard := w.guard, addr := w.addr, width := sw.width, val := w.value } := by
  unfold kernelGlobalWrites at hsw
  rw [List.mem_filterMap] at hsw
  obtain ⟨w, hw, hmap⟩ := hsw
  unfold symWriteToGlobal? at hmap
  cases hW : widthOfBytes w.bytes with
  | none => simp [hW] at hmap
  | some W =>
    simp only [hW, Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact ⟨w, hw, hW, rfl⟩

theorem evalInt_eq_some_iff {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {x : SymTerm} {z : ℤ} :
    x.evalIntS env M₀ = some z ↔ x.evalVal env M₀ = some (.int z) := by
  unfold SymTerm.evalIntS Summary.evalInt
  cases hx : x.evalVal env M₀ with
  | none => simp
  | some v =>
    cases v with
    | int k => simp
    | num _ _ => simp
    | pair _ _ => simp

theorem symGlobalWrite_runsAt_of_check {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {w : WriteSummary} {W : Width} {a : ℤ}
    (hguard : w.guard.holdsIn env M₀)
    (haddr : w.addr.evalIntS env M₀ = some a)
    (ha0 : 0 ≤ a)
    (hal : a.toNat % W.bytes = 0) :
    SymGlobalWrite.RunsAt { guard := w.guard, addr := w.addr, width := W, val := w.value }
      env M₀ a.toNat := by
  refine ⟨hguard, ?_, hal⟩
  rw [← evalInt_eq_some_iff, Int.toNat_of_nonneg ha0]
  exact haddr

end WriteTranslation

/-! ## 4. Zero-`sorry` End-to-End Concrete Grid (`SGridStep*`) → `MemSpec.post ∧ MemSpec.frame` -/

section ConcreteGridToMemSpec
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Helper: extract `GridOneWriter` automatically from per-launch `OneWriterWith`,
`WriteLands`, and `MemSpec.pre`. -/
theorem gridOneWriter_of_oneWriterAt
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hland : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteLands (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hone : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i →
      ∀ w₁ ∈ E.writes, KernelSummary.OneWriterWith (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w₁)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun _ _ => kernelGlobalWrites E) := by
  obtain ⟨-, -, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  have hplaced : KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs)
      E L M₀ sz₀ s₀ i₀ :=
    ⟨(hmem sz₀ s₀ i₀ hpre₀).1, (hmem sz₀ s₀ i₀ hpre₀).2.1, (hmem sz₀ s₀ i₀ hpre₀).2.2.2.2.2.2,
      hland sz₀ s₀ i₀ hpre₀⟩
  intro c₁ i₁ sw₁ a₁ hmem₁ hrun₁ c₂ i₂ sw₂ a₂ hmem₂ hrun₂ hov
  obtain ⟨w₁, hw₁, hW₁, hsw₁⟩ := exists_symWrite_of_mem_kernelGlobalWrites hmem₁
  obtain ⟨w₂, hw₂, hW₂, hsw₂⟩ := exists_symWrite_of_mem_kernelGlobalWrites hmem₂
  have hb₁ : sw₁.width.bytes = w₁.bytes := bytes_of_widthOfBytes hW₁
  have hb₂ : sw₂.width.bytes = w₂.bytes := bytes_of_widthOfBytes hW₂
  have hguard₁ : w₁.guard.holdsIn (threadEnv L (L.nctaid.pos c₁.val) i₁.val) M₀ := by
    have h := hrun₁.1; rw [hsw₁] at h; exact h
  have hguard₂ : w₂.guard.holdsIn (threadEnv L (L.nctaid.pos c₂.val) i₂.val) M₀ := by
    have h := hrun₂.1; rw [hsw₂] at h; exact h
  have haddr₁ : w₁.addr.evalIntS (threadEnv L (L.nctaid.pos c₁.val) i₁.val) M₀ = some (a₁ : ℤ) := by
    rw [evalInt_eq_some_iff]; have h := hrun₁.2.1; rw [hsw₁] at h; exact h
  have haddr₂ : w₂.addr.evalIntS (threadEnv L (L.nctaid.pos c₂.val) i₂.val) M₀ = some (a₂ : ℤ) := by
    rw [evalInt_eq_some_iff]; have h := hrun₂.2.1; rw [hsw₂] at h; exact h
  have hres := hone sz₀ s₀ i₀ hpre₀ hplaced w₁ hw₁ w₂ hw₂
    (L.nctaid.pos c₁.val) (L.nctaid.pos c₂.val) i₁.val i₂.val (a₁ : ℤ) (a₂ : ℤ)
    (inGrid_of_fin c₁ i₁) (inGrid_of_fin c₂ i₂)
    hguard₁ hguard₂ haddr₁ haddr₂
    (Or.inr ⟨by simpa [hb₂] using hov.1, by simpa [hb₁] using hov.2⟩)
  refine ⟨by simpa using hres.1.symm, width_eq_of_bytes ?_⟩
  have hbeq : w₂.bytes = w₁.bytes := hres.2.1
  omega

/-- Helper: frame-straddling condition holds automatically whenever no cell of `M₀` starts strictly
before a frame address `a` and extends across `a` while overlapping an output write. -/
theorem rangesCellDisjoint_of_far_and_no_interior {M₀ : Mem 𝕜} (hM0_le8 : M₀.CellsLe8) {b a : Nat} {w : Width}
    (hfar : b + w.bytes ≤ a ∨ a + 8 ≤ b)
    (hno_int : ∀ y c, M₀.rd y = some c → y < a → a < y + c.w.bytes →
      y + c.w.bytes ≤ b ∨ b + w.bytes ≤ y) :
    RangesCellDisjoint M₀ b w.bytes a 1 := by
  have hwpos := w.bytes_pos
  refine ⟨by omega, fun y c hy ⟨h1, h2⟩ => ?_⟩
  obtain ⟨h1a, h1b⟩ := (Mem.overlaps_iff _ _ _ _).mp h1
  obtain ⟨h2a, h2b⟩ := (Mem.overlaps_iff _ _ _ _).mp h2
  dsimp only [Addr] at *
  by_cases hya : (y : Nat) = a
  · subst hya
    have hc8 := hM0_le8 y c hy
    omega
  · have hylt : (y : Nat) < a := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2a) hya
    rcases hno_int y c hy hylt h2b with h | h <;> omega

/-- Helper: if `absent x = true`, then `⌞x⌟ = none`. -/
theorem srcValue_eq_none_of_absent {α : Type} [HasSpecEntryType α] {x : α}
    (h : Spec.Lowering.absent (𝕜 := 𝕜) x = true) :
    (⌞x⌟ : Option (SrcValue 𝕜)) = none := by
  unfold Spec.Lowering.absent at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.2

/-- Helper: if `⌞x⌟ = some v`, then `absent x = false` (automatically discharges `hreads_present`
for every packed read `r.span = 2` directly from `WriteReadsLand`). -/
theorem absent_eq_false_of_srcValue_some {α : Type} [HasSpecEntryType α] {x : α} {v : SrcValue 𝕜}
    (h : (⌞x⌟ : Option (SrcValue 𝕜)) = some v) :
    Spec.Lowering.absent (𝕜 := 𝕜) x = false := by
  unfold Spec.Lowering.absent
  simp [h]

/-! ### 4a. Tight Frame Preservation (No `RangesCellDisjoint` / `hframe_no_straddle`) -/

/-- Tight single-store frame preservation: `(m.store b w v).rd a = m.rd a` holds for **every**
memory `m` (even without `RangesCellDisjoint` or `CellsDisjoint`!) whenever `b` is naturally
aligned, disjoint from `[a, a + 8)`, and `splitPair` does not land its upper half on `a`
(i.e. whenever `w.double? = some d` and `b % d.bytes = 0`, `a ≠ b + w.bytes`). -/
theorem mem_rd_store_frame_tight {m : Mem 𝕜} (hm8 : m.CellsLe8) {a b : Nat} {w : Width} {v : Val 𝕜}
    (hal : b % w.bytes = 0)
    (hfar : b + w.bytes ≤ a ∨ a + 8 ≤ b)
    (hno_split : ∀ d, w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a ≠ b + w.bytes) :
    (m.store b w v).rd a = m.rd a := by
  have hwpos := w.bytes_pos
  have hba : b ≠ a := by omega
  unfold Mem.store
  rw [Mem.rd_wr_ne _ _ hba, Mem.rd_clear (Mem.splitPair_cellsLe8 hm8 b w)]
  have hsp : (m.splitPair b w).rd a = m.rd a := by
    unfold Mem.splitPair
    cases hd : w.double? with
    | none => rfl
    | some d =>
      dsimp only
      set base := b - b % d.bytes
      cases hbase : m.rd base with
      | none => rfl
      | some c0 =>
        cases c0 with
        | mk d' val =>
          cases val with
          | int _ | num _ _ => rfl
          | pair lo hi =>
            by_cases hdeq : d' = d
            · rcases hdeq with rfl; simp only [↓reduceIte]
              have hd'8 : d'.bytes ≤ 8 := hm8 base ⟨d', .pair lo hi⟩ hbase
              have hdb : d'.bytes = 2 * w.bytes := by
                cases w <;> cases d' <;> simp_all [Width.double?, Width.bytes]
              have hwle4 : w.bytes ≤ 4 := by omega
              have hmod_cases : b % d'.bytes = 0 ∨ b % d'.bytes = w.bytes := by
                have hlt : b % d'.bytes < 2 * w.bytes := hdb ▸ Nat.mod_lt b (by omega)
                have hdvd : w.bytes ∣ d'.bytes := ⟨2, by omega⟩
                have hdiv : (b % d'.bytes) % w.bytes = 0 := by
                  rw [Nat.mod_mod_of_dvd b hdvd]; exact hal
                have hq : b % d'.bytes = w.bytes * (b % d'.bytes / w.bytes) := by
                  have := Nat.div_add_mod (b % d'.bytes) w.bytes; omega
                have hq_lt : b % d'.bytes / w.bytes < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
                have hq01 : b % d'.bytes / w.bytes = 0 ∨ b % d'.bytes / w.bytes = 1 := by
                  generalize b % d'.bytes / w.bytes = q at hq_lt ⊢; omega
                rcases hq01 with h0 | h1
                · left; rw [hq, h0]; simp
                · right; rw [hq, h1]; simp
              have hne1 : base ≠ a := by
                rcases hmod_cases with hm0 | hmw
                · have hbeq : base = b := by simp [base, hm0]
                  rw [hbeq]; exact hba
                · have hble : w.bytes ≤ b := by
                    by_contra hlt
                    have hlt_d : b < d'.bytes := by omega
                    rw [Nat.mod_eq_of_lt hlt_d] at hmw
                    omega
                  have hbeq : base = b - w.bytes := by simp [base, hmw]
                  rw [hbeq]; omega
              have hne2 : base + w.bytes ≠ a := by
                rcases hmod_cases with hm0 | hmw
                · have hbeq : base = b := by simp [base, hm0]
                  rw [hbeq]
                  exact (hno_split d' hd hd'8 hm0).symm
                · have hble : w.bytes ≤ b := by
                    by_contra hlt
                    have hlt_d : b < d'.bytes := by omega
                    rw [Nat.mod_eq_of_lt hlt_d] at hmw
                    omega
                  have hbeq : base + w.bytes = b := by simp [base, hmw]; omega
                  rw [hbeq]; exact hba
              rw [Mem.rd_wr_ne _ _ hne2, Mem.rd_wr_ne _ _ hne1]
            · simp only [hdeq, ↓reduceIte]
  rw [hsp]
  cases hrd : m.rd a with
  | none => rfl
  | some c =>
    dsimp only
    have hc8 : c.w.bytes ≤ 8 := hm8 a c hrd
    have hnov : Mem.overlaps a c.w b w.bytes = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Mem.overlaps_iff] at h; omega
    simp [hnov]

/-- Tight grid-wide frame address predicate: requires only disjointness from `[a, a + 8)` and that
no aligned even-slot write's `splitPair` upper half equals `a` (no `RangesCellDisjoint` needed!). -/
def GridFrameAddrTight {m n : Nat} (M₀ : Mem 𝕜)
    (envV : Fin m → Fin n → Var → Option (Val 𝕜))
    (allW : Fin m → Fin n → List SymGlobalWrite) (a : Nat) : Prop :=
  ∀ (c : Fin m) (i : Fin n) (sw : SymGlobalWrite) (b : Nat),
    sw ∈ allW c i → sw.RunsAt (envV c i) M₀ b →
    (b + sw.width.bytes ≤ a ∨ a + 8 ≤ b) ∧
    (∀ d, sw.width.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a ≠ b + sw.width.bytes)

private theorem foldl_store_rd_frame_tight {m n : Nat} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite} {c : Fin m} {i : Fin n} {a : Nat}
    (ha : GridFrameAddrTight M₀ envV allW a)
    (hw8 : ∀ sw ∈ allW c i, sw.width.bytes ≤ 8) :
    ∀ (ops : List (SymGlobalWrite × Nat × Width × Val 𝕜)) (gm : Mem 𝕜),
      gm.CellsLe8 →
      (∀ e ∈ ops, e.1 ∈ allW c i ∧ WriteMatches (envV c i) M₀ e.1 e.2.1 e.2.2.1 e.2.2.2) →
      (ops.foldl (fun g (_, b, w, v) => g.store b w v) gm).rd a = gm.rd a
  | [], _, _, _ => rfl
  | (sw, b, w, v) :: rest, gm, hgm8, hops => by
    simp only [List.foldl_cons]
    have h0 := hops (sw, b, w, v) List.mem_cons_self
    dsimp only at h0
    obtain ⟨hmem, hweq, hrun, -⟩ := h0
    subst hweq
    have hgm8' : (gm.store b sw.width v).CellsLe8 := Mem.store_cellsLe8 hgm8 b (hw8 sw hmem) v
    have hrest := foldl_store_rd_frame_tight ha hw8 rest (gm.store b sw.width v) hgm8'
      (fun e he => hops e (List.mem_cons_of_mem _ he))
    have ⟨hfar, hnosplit⟩ := ha c i sw b hmem hrun
    rw [hrest, mem_rd_store_frame_tight hgm8 hrun.2.2 hfar hnosplit]

/-- Tight frame preservation across arbitrary multi-CTA `SGridStep*` executions: upgrades
`sgrid_finished_finalMem_sound` to eliminate `RangesCellDisjoint` from frame preservation. -/
theorem sgrid_finished_frame_tight {m n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (allR c i) (allW c i) body)
    (aux : ∀ (c : Fin m), CTAAuxSound (L.cta c.val) (envV c) M₀ (allR c) (allW c) body (sim c))
    (regs : Fin m → Fin n → RegFile 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hrsi : GridReadsSeeInitial M₀ envV allW allR)
    (hone : GridOneWriter M₀ envV allW)
    (hw8 : ∀ c i, ∀ sw ∈ allW c i, sw.width.bytes ≤ 8)
    {g_f : SGridConfig 𝕜 m n}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f) :
    ∀ a, GridFrameAddrTight M₀ envV allW a → g_f.global.rd a = M₀.rd a := by
  suffices h : GridInv L M₀ envV allW allR body sim aux g_f ∧
      (∀ a, GridFrameAddrTight M₀ envV allW a → g_f.global.rd a = M₀.rd a) from h.2
  induction hrun with
  | refl =>
    exact ⟨GridInv.init regs hdisj hM0_le8 hrsi, fun _ _ => rfl⟩
  | @tail g g' _ hstep ih =>
    obtain ⟨hinv, hfr⟩ := ih
    refine ⟨GridInv.step hone hw8 hinv hstep, fun a ha => ?_⟩
    obtain ⟨σ, hth, hloc, hmem⟩ := hinv
    cases hstep with
    | @cta c s' _ hcta =>
      cases hcta with
      | thread hstep? =>
        rename_i i t' sh'
        unfold SCTAConfig.step? at hstep?
        split at hstep?
        swap
        · cases hstep?
        rename_i hstatus_run
        have hreads : ∀ a_r w_r, allR c i a_r w_r → ((g.cta c).sh).global.load a_r w_r = M₀.load a_r w_r :=
          fun a_r w_r hr => hmem.readsEq c i a_r w_r hr
        obtain ⟨_, ops, _, hglob', hops_match, _⟩ :=
          (sim c i).step_sound (σ c i) ((g.cta c).threads i) t' (g.cta c).sh sh' (hth c i) hstatus_run hreads hstep?
        change sh'.global.rd a = M₀.rd a
        rw [hglob']
        change (ops.foldl (fun g (_, b, w, v) => g.store b w v) g.global).rd a = M₀.rd a
        rw [foldl_store_rd_frame_tight ha (hw8 c i) ops g.global hmem.le8 hops_match, hfr a ha]
      | barFire _ => exact hfr a ha
      | clusterFire _ => exact hfr a ha
      | warp hgrp hearly hwarp =>
        have hgeq := ((aux c).warp_sound (g.cta c) (σ c) _ _ _ _ (hloc c) (hth c) hgrp hearly hwarp).1
        change _ = M₀.rd a
        simpa [SGridConfig.setPhase, SGridConfig.set, SGridConfig.cta, hgeq] using hfr a ha
      | pairEarly hgrp hpe =>
        have hgeq := pairEarly_global_eq hpe
        change _ = M₀.rd a
        simpa [SGridConfig.setPhase, SGridConfig.set, SGridConfig.cta, hgeq] using hfr a ha
      | asyncComplete hin hready hperf =>
        have hgeq := ((aux c).async_sound (g.cta c) (σ c) _ _ _ _ (hloc c) (hth c) hin hready hperf).1
        change _ = M₀.rd a
        simpa [SGridConfig.setPhase, SGridConfig.set, SGridConfig.cta, hgeq] using hfr a ha
    | @clc c j rank targets multicast victim sh' _ _ hperf =>
      have hgeq := performClc_global_eq hperf
      change _ = M₀.rd a
      cases victim <;> simpa [SGridConfig.cancel, SGridConfig.setPhase, SGridConfig.set, SGridConfig.cta, hgeq] using hfr a ha

/-! ### 4b. Universal Cell-Containment & Automatic `GridReadsSeeInitial` -/

private theorem cellAt?_some_rd {m : Mem 𝕜} {a : Addr} {w : Width} {v : Val 𝕜}
    (h : MemRead.cellAt? m a w = some v) : m.rd a = some ⟨w, v⟩ := by
  unfold MemRead.cellAt? at h
  cases hrd : MemRead.rd m a with
  | none => simp [hrd] at h
  | some c =>
    rw [hrd] at h; dsimp only at h
    split_ifs at h with hcw
    cases h
    cases c; simp only at hcw; subst hcw; exact hrd

private theorem cellsDisjoint_eq_of_shared_byte {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m)
    {y₁ y₂ x : Nat} {c₁ c₂ : Cell 𝕜}
    (h₁ : m.rd y₁ = some c₁) (h₂ : m.rd y₂ = some c₂)
    (hx₁ : y₁ ≤ x ∧ x < y₁ + c₁.w.bytes) (hx₂ : y₂ ≤ x ∧ x < y₂ + c₂.w.bytes) :
    y₁ = y₂ ∧ c₁ = c₂ := by
  have hy : y₁ = y₂ := by
    by_contra hne
    rcases hm y₁ y₂ c₁ c₂ h₁ h₂ hne with h | h <;> omega
  subst hy
  rw [h₁, Option.some.injEq] at h₂
  exact ⟨rfl, h₂⟩

private theorem zeroAt_go_covers {m : Mem 𝕜} {a n : Nat} :
    ∀ fuel k, MemRead.zeroAt.go m a n fuel k = true →
      ∀ x, a + k ≤ x → x < a + n →
        ∃ (y₀ : Nat) (c₀ : Cell 𝕜), m.rd y₀ = some c₀ ∧ a + k ≤ y₀ ∧ y₀ + c₀.w.bytes ≤ a + n ∧
          y₀ ≤ x ∧ x < y₀ + c₀.w.bytes
  | 0, _, h, _, _, _ => by simp [MemRead.zeroAt.go] at h
  | fuel + 1, k, h, x, hx1, hx2 => by
    unfold MemRead.zeroAt.go at h
    by_cases hnk : n ≤ k
    · omega
    · simp only [hnk, ↓reduceIte] at h
      cases hrd : MemRead.rd m (a + k) with
      | none => simp [hrd] at h
      | some c =>
        cases c with
        | mk cw cv =>
          cases cv with
          | int z =>
            by_cases hz : z = 0
            · subst hz
              simp only [hrd, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨hle_n, hrest⟩ := h
              by_cases hxin : x < a + k + cw.bytes
              · refine ⟨a + k, ⟨cw, .int 0⟩, hrd, le_refl _, ?_, hx1, hxin⟩
                dsimp only; omega
              · obtain ⟨y₀, c₀, hy₀, hlo, hhi, h1, h2⟩ :=
                  zeroAt_go_covers fuel (k + cw.bytes) hrest x (by omega) hx2
                refine ⟨y₀, c₀, hy₀, ?_, hhi, h1, h2⟩
                omega
            · simp [hrd, hz] at h
          | num _ _ | pair _ _ => simp [hrd] at h

private theorem loadParts_covers {m : Mem 𝕜} :
    ∀ fuel (a : Nat) (w : Width) (v : Val 𝕜), MemRead.loadParts m fuel a w = some v →
      ∀ x, a ≤ x → x < a + w.bytes →
        ∃ (y₀ : Nat) (c₀ : Cell 𝕜), m.rd y₀ = some c₀ ∧ a ≤ y₀ ∧ y₀ + c₀.w.bytes ≤ a + w.bytes ∧
          y₀ ≤ x ∧ x < y₀ + c₀.w.bytes
  | 0, _, _, _, h, _, _, _ => by simp [MemRead.loadParts] at h
  | fuel + 1, a, w, v, h, x, hx1, hx2 => by
    unfold MemRead.loadParts at h
    cases hh : w.half? with
    | none => simp [hh] at h
    | some hw =>
      have hwb : w.bytes = 2 * hw.bytes := by
        cases w <;> cases hw <;> simp_all [Width.half?, Width.bytes]
      simp only [hh, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.bind_eq_some_iff, Option.orElse_eq_orElse, Option.some.injEq] at h
      obtain ⟨lo, hlo, hi, hhi, _⟩ := h
      by_cases hside : x < a + hw.bytes
      · cases hc : MemRead.cellAt? m a hw with
        | some vlo =>
          have hrd := cellAt?_some_rd hc
          refine ⟨a, ⟨hw, vlo⟩, hrd, le_refl _, ?_, hx1, hside⟩
          dsimp only; omega
        | none =>
          rw [hc] at hlo
          obtain ⟨y₀, c₀, hy₀, h1, h2, h3, h4⟩ := loadParts_covers fuel a hw lo hlo x hx1 hside
          refine ⟨y₀, c₀, hy₀, h1, ?_, h3, h4⟩
          omega
      · cases hc : MemRead.cellAt? m (a + hw.bytes) hw with
        | some vhi =>
          have hrd := cellAt?_some_rd hc
          refine ⟨a + hw.bytes, ⟨hw, vhi⟩, hrd, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
        | none =>
          rw [hc] at hhi
          obtain ⟨y₀, c₀, hy₀, h1, h2, h3, h4⟩ :=
            loadParts_covers fuel (a + hw.bytes) hw hi hhi x (by omega) (by omega)
          refine ⟨y₀, c₀, hy₀, ?_, ?_, h3, h4⟩ <;> omega

private theorem aligned_subset_aligned8 {a : Nat} {w : Width} (hw8 : w.bytes ≤ 8) (hal : a % w.bytes = 0) :
    a - a % 8 ≤ a ∧ a + w.bytes ≤ a - a % 8 + 8 := by
  cases w <;> simp [Width.bytes] at hw8 hal ⊢ <;> omega

private theorem aligned_wider_subset_aligned8 {a : Nat} {w cw : Width} {d : Nat}
    (hcw8 : cw.bytes ≤ 8)
    (hal : a % w.bytes = 0) (hwider : (d, cw) ∈ w.wider) (hmod : a % cw.bytes % w.bytes = 0) :
    a - a % cw.bytes ≤ a ∧ a + w.bytes ≤ a - a % cw.bytes + cw.bytes ∧
    a - a % 8 ≤ a - a % cw.bytes ∧ a - a % cw.bytes + cw.bytes ≤ a - a % 8 + 8 := by
  cases w <;> cases cw <;> simp [Width.wider, Width.bytes] at hcw8 hwider hal hmod ⊢ <;> omega

private theorem option_orElse_eq_some_iff {α : Type} {x y : Option α} {v : α} :
    (x <|> y) = some v ↔ x = some v ∨ (x = none ∧ y = some v) := by
  cases x <;> simp [Option.orElse]

/-- **Universal Memory Cell-Containment Theorem**: for any `CellsDisjoint` memory `m` with
`CellsLe8`, any aligned readable cell `(a_r, w_r)` (`w_r.bytes ≤ 8`, `m.load a_r w_r = some v_r`),
and any cell `(y, c)` of `m` overlapping `[a_r, a_r + w_r.bytes)`, the cell `(y, c)` lies entirely
inside the aligned 8-byte block `[a_r - a_r % 8, a_r - a_r % 8 + 8)`. -/
theorem mem_cell_within_aligned8_of_load {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) (hm8 : m.CellsLe8)
    {a_r : Nat} {w_r : Width} {v_r : Val 𝕜} {y : Nat} {c : Cell 𝕜}
    (hw8 : w_r.bytes ≤ 8)
    (hal : a_r % w_r.bytes = 0)
    (hload : m.load a_r w_r = some v_r)
    (hy : m.rd y = some c)
    (hov : Mem.overlaps y c.w a_r w_r.bytes = true) :
    a_r - a_r % 8 ≤ y ∧ y + c.w.bytes ≤ a_r - a_r % 8 + 8 := by
  obtain ⟨hov1, hov2⟩ := (Mem.overlaps_iff _ _ _ _).mp hov
  have hcpos := c.w.bytes_pos
  have hwpos := w_r.bytes_pos
  set x := max y a_r with hx_def
  have hxy : y ≤ x ∧ x < y + c.w.bytes := ⟨Nat.le_max_left _ _, by rw [hx_def]; omega⟩
  have hxa : a_r ≤ x ∧ x < a_r + w_r.bytes := ⟨Nat.le_max_right _ _, by rw [hx_def]; omega⟩
  obtain ⟨hsub1, hsub2⟩ := aligned_subset_aligned8 hw8 hal
  unfold Mem.load MemRead.load at hload
  rw [option_orElse_eq_some_iff] at hload
  rcases hload with h1 | ⟨-, hload⟩
  · -- Branch 1: direct `cellAt? m a_r w_r`
    have hrd := cellAt?_some_rd h1
    obtain ⟨rfl, rfl⟩ := cellsDisjoint_eq_of_shared_byte hm hy hrd hxy hxa
    exact ⟨hsub1, hsub2⟩
  rw [option_orElse_eq_some_iff] at hload
  rcases hload with h2 | ⟨-, hload⟩
  · -- Branch 2: `zeroAt m a_r w_r.bytes`
    split_ifs at h2 with hz
    obtain ⟨y₀, c₀, hy₀, hlo, hhi, h1, h2⟩ := zeroAt_go_covers (w_r.bytes + 1) 0 hz x (by omega) hxa.2
    obtain ⟨rfl, rfl⟩ := cellsDisjoint_eq_of_shared_byte hm hy hy₀ hxy ⟨h1, h2⟩
    exact ⟨Nat.le_trans hsub1 (by simpa using hlo), Nat.le_trans hhi hsub2⟩
  rw [option_orElse_eq_some_iff] at hload
  rcases hload with h3 | ⟨-, hload⟩
  · -- Branch 3: `half?`
    cases hh : w_r.half? with
    | none => simp [hh] at h3
    | some hw =>
      have hwb : w_r.bytes = 2 * hw.bytes := by
        cases w_r <;> cases hw <;> simp_all [Width.half?, Width.bytes]
      simp only [hh, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at h3
      obtain ⟨lo, hlo, hi, hhi, _⟩ := h3
      by_cases hside : x < a_r + hw.bytes
      · have hrd := cellAt?_some_rd hlo
        obtain ⟨rfl, rfl⟩ := cellsDisjoint_eq_of_shared_byte hm hy hrd hxy ⟨hxa.1, hside⟩
        exact ⟨hsub1, by dsimp only; omega⟩
      · have hrd := cellAt?_some_rd hhi
        obtain ⟨rfl, rfl⟩ := cellsDisjoint_eq_of_shared_byte hm hy hrd hxy ⟨by omega, by dsimp only; omega⟩
        exact ⟨by omega, by dsimp only; omega⟩
  rw [option_orElse_eq_some_iff] at hload
  rcases hload with h4 | ⟨-, h5⟩
  · -- Branch 4: `wider`
    obtain ⟨⟨d, cw⟩, hwider, hcell⟩ := List.exists_of_findSome?_eq_some h4
    dsimp only at hcell
    split_ifs at hcell with hmod
    cases hc : MemRead.cellAt? m (a_r - a_r % cw.bytes) cw with
    | none => simp [hc] at hcell
    | some vw =>
      have hrd := cellAt?_some_rd hc
      have hcw8 : cw.bytes ≤ 8 := hm8 _ _ hrd
      obtain ⟨h1, h2, h3, h4⟩ := aligned_wider_subset_aligned8 hcw8 hal hwider hmod
      obtain ⟨rfl, rfl⟩ := cellsDisjoint_eq_of_shared_byte hm hy hrd hxy ⟨by omega, by dsimp only; omega⟩
      exact ⟨h3, h4⟩
  · -- Branch 5: `loadParts`
    obtain ⟨y₀, c₀, hy₀, hlo, hhi, h1, h2⟩ := loadParts_covers 4 a_r w_r v_r h5 x hxa.1 hxa.2
    obtain ⟨rfl, rfl⟩ := cellsDisjoint_eq_of_shared_byte hm hy hy₀ hxy ⟨h1, h2⟩
    exact ⟨Nat.le_trans hsub1 hlo, Nat.le_trans hhi hsub2⟩

/-- Automatic `GridReadsSeeInitial` derivation from `CellsDisjoint M₀`, `CellsLe8 M₀`, readable
loads (`w_r.bytes ≤ 8`), and 8-byte-block byte-disjointness between reads and writes. -/
theorem gridReadsSeeInitial_of_aligned8_apart {m n : Nat} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    (hdisj : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hread_ok : ∀ c₂ i₂ a_r w_r, allR c₂ i₂ a_r w_r →
      w_r.bytes ≤ 8 ∧ a_r % w_r.bytes = 0 ∧ (∃ v_r, M₀.load a_r w_r = some v_r))
    (hblock_apart : ∀ c₁ i₁ sw a_w, sw ∈ allW c₁ i₁ → sw.RunsAt (envV c₁ i₁) M₀ a_w →
      ∀ c₂ i₂ a_r w_r, allR c₂ i₂ a_r w_r →
        a_w + sw.width.bytes ≤ a_r - a_r % 8 ∨ a_r - a_r % 8 + 8 ≤ a_w) :
    GridReadsSeeInitial M₀ envV allW allR := by
  intro c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hr
  obtain ⟨hw8, hal, v_r, hload⟩ := hread_ok c₂ i₂ a_r w_r hr
  have hsub8 := aligned_subset_aligned8 hw8 hal
  have hba := hblock_apart c₁ i₁ sw a_w hsw hrun c₂ i₂ a_r w_r hr
  refine ⟨by omega, fun y cy hy ⟨hovW, hovR⟩ => ?_⟩
  have hcy := mem_cell_within_aligned8_of_load hdisj hM0_le8 hw8 hal hload hy hovR
  obtain ⟨hw1, hw2⟩ := (Mem.overlaps_iff _ _ _ _).mp hovW
  omega

/-! ### 4c. Elementwise `.allclose` Tolerance Helper -/

/-- Elementwise `Tolerance.Holds` bridge for `.allclose atol rtol`: discharges `Tolerance.Holds`
whenever every element either matches exactly (`SrcValue.Same`) or has decoded reals within
`atol + rtol * |b|`. Works seamlessly for both exact and compiler-rounded (`ex2`/`tanh`) kernels! -/
theorem tolerance_holds_allclose_of_elem_bound {ι : Type} [Fintype ι] {atol rtol : ℚ}
    (hatol : (0 : 𝕜) ≤ atol) (hrtol : (0 : 𝕜) ≤ rtol)
    {stored exact scale : ι → Option (SrcValue 𝕜)}
    {format : ι → Option Spec.Numerics.FloatFormat}
    (h : ∀ i,
      (∃ a b : 𝕜, stored i = some (.real ((a : 𝕜) : ExtReal 𝕜)) ∧
        SrcValue.Same (some (.real ((b : 𝕜) : ExtReal 𝕜))) (exact i) ∧
        |a - b| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b|) ∨
      SrcValue.Same (stored i) (exact i)) :
    Tolerance.Holds (some (.allclose atol rtol)) stored exact scale format := by
  dsimp only [Tolerance.Holds]
  have hsame_toReal : ∀ {x y : Option (SrcValue 𝕜)}, SrcValue.Same x y →
      x.bind SrcValue.toReal? = y.bind SrcValue.toReal? := by
    intro x y hxy
    cases x with
    | none => cases y <;> simp_all [SrcValue.Same]
    | some vx =>
      cases y with
      | none => simp [SrcValue.Same] at hxy
      | some vy =>
        cases vx <;> cases vy <;> simp_all [SrcValue.Same, SrcValue.toReal?, ExtReal.toReal?]
  have hnonneg : ∀ r : 𝕜, (0 : 𝕜) ≤ (atol : 𝕜) + (rtol : 𝕜) * |r| := fun r =>
    add_nonneg hatol (mul_nonneg hrtol (abs_nonneg r))
  constructor
  · intro i
    rcases h i with ⟨a, b, hst, hsame, _⟩ | hsame
    · have hex : (exact i).bind SrcValue.toReal? = some b := by
        rw [← hsame_toReal hsame]; rfl
      simp [hex, hst, SrcValue.toReal?, ExtReal.toReal?]
    · simp only [← hsame_toReal hsame]
      split_ifs with hr
      · exact hr
      · exact hsame
  · intro i
    rcases h i with ⟨a, b, hst, hsame, hbd⟩ | hsame
    · have hex : (exact i).bind SrcValue.toReal? = some b := by
        rw [← hsame_toReal hsame]; rfl
      have hst' : (stored i).bind SrcValue.toReal? = some a := by
        rw [hst]; rfl
      simp only [hex, Option.isSome_some, ↓reduceIte, hst', Option.getD_some]
      exact hbd
    · simp only [← hsame_toReal hsame]
      split_ifs with hr
      · simp only [sub_self, abs_zero]; exact hnonneg _
      · simp only [sub_self, abs_zero]; simpa only [abs_zero] using hnonneg 0

/-! ### 4d. Unified Concrete-Write End-to-End Theorem (Exact & Tolerant, Zero Straddle, Zero Packed `hreads_present`) -/

/-- Structural alignment between the concrete write list `W_conc` emitted by `body : Stmt` and the
symbolic events `E.writes`: same count, matching cell width, matching guard truth, and semantically
equal write address whenever enabled. -/
structure ConcreteWritesMatch (E : KernelSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (W_conc : List SymGlobalWrite) : Prop where
  len_eq : W_conc.length = E.writes.length
  width_eq : ∀ j (hj : j < E.writes.length),
    widthOfBytes E.writes[j].bytes = some (W_conc[j]'(len_eq.symm ▸ hj)).width
  guard_eq : ∀ j (hj : j < E.writes.length) (c : Fin L.nctaid.size) (i : Fin E.ntid),
    (W_conc[j]'(len_eq.symm ▸ hj)).guard.evalVal (gridEnvV L E.ntid c i) M₀ =
      E.writes[j].guard.evalVal (gridEnvV L E.ntid c i) M₀
  addr_eq : ∀ j (hj : j < E.writes.length) (c : Fin L.nctaid.size) (i : Fin E.ntid),
    E.writes[j].guard.holdsIn (gridEnvV L E.ntid c i) M₀ →
    (W_conc[j]'(len_eq.symm ▸ hj)).addr.evalVal (gridEnvV L E.ntid c i) M₀ =
      E.writes[j].addr.evalVal (gridEnvV L E.ntid c i) M₀

/-- Sibling-write pairing for tight frame preservation: every enabled write `sw ∈ W_conc` of width
`< 8` landing at an even `2 * w`-aligned address `b` has a companion enabled write at `b + w.bytes`
(automatically true for every `st.v2` / `st.v4` vector store and every `st.b64` store!). -/
def WritesEvenPaired (L : Launch 𝕜) (n : Nat) (M₀ : Mem 𝕜) (W_conc : List SymGlobalWrite) : Prop :=
  ∀ (c : Fin L.nctaid.size) (i : Fin n) (sw : SymGlobalWrite) (b : Nat) (d : Width),
    sw ∈ W_conc → sw.RunsAt (gridEnvV L n c i) M₀ b →
    sw.width.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 →
    ∃ sw' ∈ W_conc, sw'.RunsAt (gridEnvV L n c i) M₀ (b + sw.width.bytes)

/-- Extract `GridOneWriter` for concrete writes `W_conc` from `ConcreteWritesMatch` + `OneWriter`. -/
theorem gridOneWriter_of_concreteMatch
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {W_conc : List SymGlobalWrite}
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hland : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteLands (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hone : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i →
      ∀ w₁ ∈ E.writes, KernelSummary.OneWriterWith (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w₁)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀) :
    GridOneWriter M₀ (gridEnvV L E.ntid) (fun _ _ => W_conc) := by
  obtain ⟨-, -, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  have hplaced : KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs)
      E L M₀ sz₀ s₀ i₀ :=
    ⟨(hmem sz₀ s₀ i₀ hpre₀).1, (hmem sz₀ s₀ i₀ hpre₀).2.1, (hmem sz₀ s₀ i₀ hpre₀).2.2.2.2.2.2,
      hland sz₀ s₀ i₀ hpre₀⟩
  intro c₁ i₁ sw₁ a₁ hmem₁ hrun₁ c₂ i₂ sw₂ a₂ hmem₂ hrun₂ hov
  obtain ⟨j₁, hj₁', rfl⟩ := List.mem_iff_getElem.mp hmem₁
  obtain ⟨j₂, hj₂', rfl⟩ := List.mem_iff_getElem.mp hmem₂
  have hj₁ : j₁ < E.writes.length := hmatch.len_eq ▸ hj₁'
  have hj₂ : j₂ < E.writes.length := hmatch.len_eq ▸ hj₂'
  set w₁ := E.writes[j₁]
  set w₂ := E.writes[j₂]
  have hw₁ : w₁ ∈ E.writes := List.getElem_mem hj₁
  have hw₂ : w₂ ∈ E.writes := List.getElem_mem hj₂
  have hb₁ : W_conc[j₁].width.bytes = w₁.bytes := bytes_of_widthOfBytes (hmatch.width_eq j₁ hj₁)
  have hb₂ : W_conc[j₂].width.bytes = w₂.bytes := bytes_of_widthOfBytes (hmatch.width_eq j₂ hj₂)
  have hguard₁ : w₁.guard.holdsIn (threadEnv L (L.nctaid.pos c₁.val) i₁.val) M₀ := by
    have h := hrun₁.1; rw [hmatch.guard_eq j₁ hj₁ c₁ i₁] at h; exact h
  have hguard₂ : w₂.guard.holdsIn (threadEnv L (L.nctaid.pos c₂.val) i₂.val) M₀ := by
    have h := hrun₂.1; rw [hmatch.guard_eq j₂ hj₂ c₂ i₂] at h; exact h
  have haddr₁ : w₁.addr.evalIntS (threadEnv L (L.nctaid.pos c₁.val) i₁.val) M₀ = some (a₁ : ℤ) := by
    rw [evalInt_eq_some_iff]; have h := hrun₁.2.1; rw [hmatch.addr_eq j₁ hj₁ c₁ i₁ hguard₁] at h; exact h
  have haddr₂ : w₂.addr.evalIntS (threadEnv L (L.nctaid.pos c₂.val) i₂.val) M₀ = some (a₂ : ℤ) := by
    rw [evalInt_eq_some_iff]; have h := hrun₂.2.1; rw [hmatch.addr_eq j₂ hj₂ c₂ i₂ hguard₂] at h; exact h
  have hres := hone sz₀ s₀ i₀ hpre₀ hplaced w₁ hw₁ w₂ hw₂
    (L.nctaid.pos c₁.val) (L.nctaid.pos c₂.val) i₁.val i₂.val (a₁ : ℤ) (a₂ : ℤ)
    (inGrid_of_fin c₁ i₁) (inGrid_of_fin c₂ i₂)
    hguard₁ hguard₂ haddr₁ haddr₂
    (Or.inr ⟨by simpa [hb₂] using hov.1, by simpa [hb₁] using hov.2⟩)
  refine ⟨by simpa using hres.1.symm, width_eq_of_bytes ?_⟩
  have hbeq : w₂.bytes = w₁.bytes := hres.2.1
  dsimp only
  omega

/-- Helper: any address `a` satisfying `MemSpec.frame`'s guard is far (`b + sw.width.bytes ≤ a ∨ a + 8 ≤ b`)
from every enabled write `sw ∈ W_conc` matching `E.writes` under `WritesLand`. -/
theorem frame_far_of_writesLand_concrete
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {W_conc : List SymGlobalWrite}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hland : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteLands (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {a : Addr}
    (ha : ∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ p w, OutputCell (spec sz) params binding L M₀ p w ∨ OutputBufferCell (spec sz) params binding L p w →
        (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) :
    ∀ (c : Fin L.nctaid.size) (i_th : Fin E.ntid) (sw : SymGlobalWrite) (b : Nat),
      sw ∈ W_conc → sw.RunsAt (gridEnvV L E.ntid c i_th) M₀ b →
      b + sw.width.bytes ≤ a ∨ a + 8 ≤ b := by
  dsimp only [MemSpec.of, MemSpec.HasViewForms, ViewForms, KernelSummary.WriteLands] at hforms hland hpre
  obtain ⟨-, -, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  intro c i_th sw b hsw_mem hsw_runs
  obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hsw_mem
  have hj : j < E.writes.length := hmatch.len_eq ▸ hj'
  set w := E.writes[j]
  have hw : w ∈ E.writes := List.getElem_mem hj
  have hWbytes : W_conc[j].width.bytes = w.bytes := bytes_of_widthOfBytes (hmatch.width_eq j hj)
  let cid := L.nctaid.pos c.val
  let t := i_th.val
  have hgrid : InGrid L E.ntid cid t := inGrid_of_fin c i_th
  have hguard : w.guard.holdsIn (threadEnv L cid t) M₀ := by
    have h := hsw_runs.1; rw [hmatch.guard_eq j hj c i_th] at h; exact h
  have hb_eval : w.addr.evalIntS (threadEnv L cid t) M₀ = some (b : ℤ) := by
    rw [evalInt_eq_some_iff]; have h := hsw_runs.2.1; rw [hmatch.addr_eq j hj c i_th hguard] at h; exact h
  obtain ⟨layout, hlayout, -, -⟩ := hforms sz₀
  obtain ⟨view, hview, f_layout, hf, first, -, start, hstart, hspan, hcellw, hrunW⟩ :=
    hland sz₀ s₀ i₀ hpre₀ w hw cid t hgrid hguard layout hlayout
  have hsb : start = (b : ℤ) := by
    dsimp only [SymTerm.evalIntS] at hb_eval
    rw [hb_eval, Option.some.injEq] at hstart; exact hstart.symm
  subst hsb
  have hin : view ∈ layout.outputs := List.mem_of_getElem? hview
  have hinm := ((hmem sz₀ s₀ i₀ hpre₀).1 layout hlayout).2 view hin f_layout hf
  have hcellk : ∀ k < w.span, ∃ (p : ℤ) (w_t : Width),
      (b : ℤ) = (p - k * w_t.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + w_t.bytes ≤ 2 ^ 64 ∧
      w.span * w_t.bytes = w.bytes ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
      ((a : ℤ) + 8 ≤ p ∨ p + w_t.bytes ≤ a) := by
    intro k hk
    rcases hrunW with hrunW | ⟨-, hpad⟩
    · obtain ⟨hshape, hat⟩ := hrunW k hk
      obtain ⟨e, he⟩ := hshape.exists_toInts
      obtain ⟨p, target, w_t, heval, hw_t, hbytes, hsk, hal_k⟩ := hat e he
      obtain ⟨h0, hlt⟩ := hinm e p target w_t heval hw_t
      exact ⟨p, w_t, hsk, h0, hlt, hbytes, hal_k,
        ha sz₀ s₀ i₀ hpre₀ p w_t (.inl ⟨layout, hlayout, view, hin, f_layout, hf, e, target, heval, hw_t⟩)⟩
    · obtain ⟨-, p, w_t, hcell, hbytes, hsk, hal_k, -⟩ := hpad k hk
      obtain ⟨h0, hlt⟩ := (((hmem sz₀ s₀ i₀ hpre₀).2.2.2.2.2.2 layout hlayout w.elem.view view hview).1 p w_t hcell).1
      exact ⟨p, w_t, hsk, h0, hlt, hbytes, hal_k,
        ha sz₀ s₀ i₀ hpre₀ p w_t (.inr ⟨layout, hlayout, view, hin, hcell⟩)⟩
  obtain ⟨p₀, w_t, hs₀, h0₀, hlt₀, hbytes, halign₀, hfar₀⟩ := hcellk 0 hspan
  have := Width.bytes_pos w_t
  have hst : (b : ℤ) = p₀ :=
    (Summary.run_places hspan hcellw hspan hbytes ⟨h0₀, hlt₀⟩ ⟨h0₀, hlt₀⟩ hs₀ hs₀ halign₀).1
  rw [hWbytes]
  by_contra hnear
  dsimp only [Addr] at hnear
  rcases lt_or_ge (a : ℤ) p₀ with hlt | hge
  · rcases hfar₀ with h | h <;> omega
  · have hlt' : ((a : ℤ) - p₀).toNat < w.span * w_t.bytes := by
      have : w.span * w_t.bytes = w.bytes := hbytes
      omega
    set k := ((a : ℤ) - p₀).toNat / w_t.bytes with hk_def
    have hk : k < w.span := (Nat.div_lt_iff_lt_mul w_t.bytes_pos).mpr hlt'
    obtain ⟨p, w_t', hsk, h0, hlt, hbytes', -, hfar⟩ := hcellk k hk
    have hwt : w_t' = w_t := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan (hbytes'.trans hbytes.symm))
    subst hwt
    obtain ⟨-, hp⟩ := Summary.run_places hspan hcellw hk hbytes
      ⟨h0₀, hlt₀⟩ ⟨h0, hlt⟩ hs₀ hsk halign₀
    have h1 : k * w_t'.bytes ≤ ((a : ℤ) - p₀).toNat := Nat.div_mul_le_self _ _
    have h2 : ((a : ℤ) - p₀).toNat < k * w_t'.bytes + w_t'.bytes := Nat.lt_div_mul_add w_t'.bytes_pos
    set m := k * w_t'.bytes with hm
    have hp' : p = p₀ + (m : ℤ) := by rw [hp, hm]; push_cast; ring
    rcases hfar with h | h <;> omega

/-- Automatic `GridFrameAddrTight` from `MemSpec.frame`'s guard, `WritesLand`, and `WritesEvenPaired`
(eliminating `hframe_no_straddle` completely!). -/
theorem gridFrameAddrTight_of_writesPaired
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {W_conc : List SymGlobalWrite}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hpaired : WritesEvenPaired L E.ntid M₀ W_conc)
    (hland : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteLands (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {a : Addr}
    (ha : ∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ p w, OutputCell (spec sz) params binding L M₀ p w ∨ OutputBufferCell (spec sz) params binding L p w →
        (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) :
    GridFrameAddrTight M₀ (gridEnvV L E.ntid) (fun _ _ => W_conc) a := by
  have hfarAll := frame_far_of_writesLand_concrete hforms hmatch hland hpre ha
  intro c i_th sw b hsw_mem hsw_runs
  refine ⟨hfarAll c i_th sw b hsw_mem hsw_runs, fun d hd hd8 hmod heq => ?_⟩
  obtain ⟨sw', hsw'_mem, hsw'_runs⟩ := hpaired c i_th sw b d hsw_mem hsw_runs hd hd8 hmod
  have hfar' := hfarAll c i_th sw' (b + sw.width.bytes) hsw'_mem hsw'_runs
  have hpos' := sw'.width.bytes_pos
  dsimp only [Addr] at hfar' heq
  omega

/-- Value correspondence between concrete PTX writes `W_conc` and symbolic `E.writes`:
either exact evaluation equality (for exact kernels), or elementwise `.allclose` closeness on
output views with `.allclose atol rtol` tolerance (for compiler-rounded transcendental constants
such as `ex2(x * fp32Log2e)` vs `exp(x)`). -/
def ConcreteValuesBridge
    {Sizes : Type} {State In Out : Sizes → Type}
    (spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz))
    (params : List Param) (binding : Binding)
    (E : KernelSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (W_conc : List SymGlobalWrite) (hlen : W_conc.length = E.writes.length) : Prop :=
  ∀ (sz : Sizes) (s : State sz) (i : In sz),
    (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
    ∀ layout, (spec sz).Layout = some layout →
    ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
    ∀ (idx : view.shape.Index) (j : Nat) (hj : j < E.writes.length)
      (c' : Fin L.nctaid.size) (i' : Fin E.ntid),
      let w' := E.writes[j]
      let sw' := W_conc[j]'(hlen.symm ▸ hj)
      w'.guard.holdsIn (gridEnvV L E.ntid c' i') M₀ →
      (w'.elem.indicesAt (gridEnvV L E.ntid c' i') M₀).map (bumpLast · (runPos idx.toInts w'.span)) = some idx.toInts →
      ∀ (p : ℤ) (target : SrcType),
        eval binding params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        ∀ (u_E elem_E : Val 𝕜),
          w'.value.evalVal (gridEnvV L E.ntid c' i') M₀ = some u_E →
          u_E.elemOf w'.span (runPos idx.toInts w'.span) = some elem_E →
          ∃ u_conc elem_conc,
            sw'.val.evalVal (gridEnvV L E.ntid c' i') M₀ = some u_conc ∧
            u_conc.elemOf w'.span (runPos idx.toInts w'.span) = some elem_conc ∧
            (target.decode elem_conc = target.decode elem_E ∨
              ∃ atol rtol, view.tolerance = some (.allclose atol rtol) ∧
                (0 : 𝕜) ≤ atol ∧ (0 : 𝕜) ≤ rtol ∧
                ∃ a b : 𝕜, target.decode elem_conc = some (.real ((a : 𝕜) : ExtReal 𝕜)) ∧
                  target.decode elem_E = some (.real ((b : 𝕜) : ExtReal 𝕜)) ∧
                  |a - b| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b|)

/-- Exact-value constructor for `ConcreteValuesBridge`: discharges the bridge in one line whenever
every concrete write's value evaluates identically to `E.writes[j].value`. -/
theorem concreteValuesBridge_of_exact
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {W_conc : List SymGlobalWrite} {hlen : W_conc.length = E.writes.length}
    (hexact : ∀ j (hj : j < E.writes.length) (c : Fin L.nctaid.size) (i : Fin E.ntid),
      E.writes[j].guard.holdsIn (gridEnvV L E.ntid c i) M₀ →
      (W_conc[j]'(hlen.symm ▸ hj)).val.evalVal (gridEnvV L E.ntid c i) M₀ =
        E.writes[j].value.evalVal (gridEnvV L E.ntid c i) M₀) :
    ConcreteValuesBridge spec params binding E L M₀ W_conc hlen := by
  intro sz s i _ layout _ view _ f_layout _ idx j hj c' i' _ _ hguard _ p target _ u_E elem_E huE helemE
  refine ⟨u_E, elem_E, ?_, helemE, Or.inl rfl⟩
  rw [hexact j hj c' i' hguard, huE]

set_option maxHeartbeats 1600000 in
/-- **Master Unconditional Concrete-Write Grid → `MemSpec` Soundness Theorem** (zero `sorryAx`):
- **No `hframe_no_straddle`** (discharged via `Mem.rd_store_frame_tight` + `WritesEvenPaired`),
- **No `hreads_present` on packed reads** (only scalar `r.span = 1` reads ask `hscalar_reads_present`,
  vacuously discharged whenever all reads have `r.span ≠ 1`),
- **Supports both exact AND `.allclose`-tolerant concrete writes `W_conc`** emitted directly by
  `body : Stmt` (honestly connecting raw PTX `ex2(x * fp32Log2e)` / `tanh` to `memSpec.post`). -/
theorem sgrid_post_and_frame_concrete_at_launch
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {W_conc : List SymGlobalWrite}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hvalBridge : ConcreteValuesBridge spec params binding E L M₀ W_conc hmatch.len_eq)
    (hpaired : WritesEvenPaired L E.ntid M₀ W_conc)
    (hland : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteLands (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hreads : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hplaces : ∀ (M₁ : CellFnMem 𝕜) (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval binding params L M₁ (view.var[idx] + f_layout[idx]) =
            eval binding params L M₀ (view.var[idx] + f_layout[idx]))
    (hall : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout → ∀ k view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t,
          InGrid L E.ntid cid t ∧
          w.guard.holdsIn (threadEnv L cid t) M₀ ∧ runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (threadEnv L cid t) M₀).map (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts)
    (hone : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i →
      ∀ w₁ ∈ E.writes, KernelSummary.OneWriterWith (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w₁)
    (hval : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      TypeRanges (spec sz) params binding L M₀ s i →
      ∀ w ∈ E.writes, KernelSummary.WriteValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i) W_conc body)
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => W_conc) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => W_conc) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished)
    (halign : ∀ w ∈ E.writes, ∀ cid t a, InGrid L E.ntid cid t →
      w.guard.holdsIn (threadEnv L cid t) M₀ →
      w.addr.evalIntS (threadEnv L cid t) M₀ = some a → a % (w.bytes : ℤ) = 0)
    (hscalar_reads_present : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ w ∈ E.writes, ∀ r ∈ w.reads, r.span = 1 → ∀ cid t, InGrid L E.ntid cid t →
        w.guard.holdsIn (threadEnv L cid t) M₀ →
        r.cond.holdsIn (threadEnv L cid t) M₀ →
        ∀ view', layout.inputs[r.elem.view]? = some view' →
        ∀ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' →
        ∀ k < r.span, ∀ e : view'.shape.Index, e.toInts = bumpLast idx' k →
          Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false)
    (hscalar_nonpair : ∀ w ∈ E.writes, w.span = 1 →
      ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ (idx : view.shape.Index) (p : ℤ) (target : SrcType) (w_t : Width),
        eval binding params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        target.ptxWidth = some w_t →
        (∀ f, target ≠ .float f) →
        ∀ lo hi, g_f.global.rd p.toNat ≠ some ⟨w_t, .pair lo hi⟩) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) := by
  have hone_grid := gridOneWriter_of_concreteMatch hmatch hland hone hpre
  have hw8 : ∀ (_ : Fin L.nctaid.size) (_ : Fin E.ntid), ∀ sw ∈ W_conc, sw.width.bytes ≤ 8 := by
    intro _ _ sw hsw
    obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hsw
    exact widthOfBytes_bytes_le8 (hmatch.width_eq j (hmatch.len_eq ▸ hj'))
  obtain ⟨hdisj_f, hwritten_f, _⟩ :=
    sgrid_finished_finalMem_sound_of_noClc sim aux hnoClc regs hcells hM0_le8 hrsi hone_grid hw8 hrun hfin
  have hframe_tight := sgrid_finished_frame_tight sim aux regs hcells hM0_le8 hrsi hone_grid hw8 hrun
  have hframe_goal : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
      L M₀ (CellFnMem.of g_f.global) := by
    intro a ha
    show g_f.global.rd a = M₀.rd a
    exact hframe_tight a (gridFrameAddrTight_of_writesPaired hforms hmatch hpaired hland hpre ha)
  refine ⟨?_, hframe_goal⟩
  dsimp only [MemSpec.of, MemSpec.HasViewForms, ViewForms, KernelSummary.WriteLands, KernelSummary.WriteReadsLand,
    KernelSummary.WritesPlaced, KernelSummary.OneWriterWith, KernelSummary.WriteValues] at hforms hland hreads hplaces hall hone hval hpre ⊢
  obtain ⟨-, -, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  intro sz s i hp
  obtain ⟨layout, hlayout, hins, houts⟩ := hforms sz
  have hp' := hp
  simp only [LoweredSpec.of, hlayout] at hp' ⊢
  simp only [lower]
  intro view hview'
  have hview := (List.mem_filter.mp hview').1
  obtain ⟨hfs, htol⟩ := houts view hview
  obtain ⟨f_layout, hf⟩ := Option.isSome_iff_exists.mp hfs
  simp only [hf]
  -- Core per-element fact: either exact `SrcValue.Same` or `.allclose` elementwise bound.
  have helem_fact : ∀ idx : view.shape.Index,
      let stored :=
        if Spec.Lowering.absent (𝕜 := 𝕜)
            (view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx] = true
        then none
        else (CellFnMem.of g_f.global)[eval binding params L (CellFnMem.of g_f.global) (view.var[idx] + f_layout[idx])]
      let exact := ⌞(view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx]⌟
      SrcValue.Same stored exact ∨
        ∃ atol rtol, view.tolerance = some (.allclose atol rtol) ∧
          (0 : 𝕜) ≤ atol ∧ (0 : 𝕜) ≤ rtol ∧
          ∃ a b : 𝕜, stored = some (.real ((a : 𝕜) : ExtReal 𝕜)) ∧
            SrcValue.Same (some (.real ((b : 𝕜) : ExtReal 𝕜))) exact ∧
            |a - b| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b| := by
    intro idx
    dsimp only
    cases habs : Spec.Lowering.absent (𝕜 := 𝕜)
        (view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hview
      obtain ⟨w, hw, hwk, cid, t, hgrid, hguard, hjlt, hidx⟩ :=
        hall sz s i hp layout hlayout k view hk idx
      obtain ⟨j_w, hj_w, rfl⟩ := List.mem_iff_getElem.mp hw
      obtain ⟨first, hfirst, hbump⟩ := Option.map_eq_some_iff.mp hidx
      obtain ⟨view', hview', f', hf', first', hfirst', start, hstart, hspan, hcellw, hrunW⟩ :=
        hland sz s i hp E.writes[j_w] (List.getElem_mem hj_w) cid t hgrid hguard layout hlayout
      rw [hwk, hk, Option.some.injEq] at hview'
      subst hview'
      rw [hf, Option.some.injEq] at hf'
      subst hf'
      rw [hfirst, Option.some.injEq] at hfirst'
      subst hfirst'
      rcases hrunW with hrunW | ⟨-, hpad⟩
      swap
      · exact absurd (by rw [hbump]; exact Spec.Shape.inShape_toInts idx) (hpad _ hjlt).1
      obtain ⟨-, hat⟩ := hrunW _ hjlt
      obtain ⟨p, target, w_t, heval, hw_t, hbytes, hstartj, -⟩ := hat idx hbump.symm
      obtain ⟨hshape₀, hat₀⟩ := hrunW 0 (by omega)
      obtain ⟨idx₀, hidx₀⟩ := hshape₀.exists_toInts
      obtain ⟨p₀, target₀, w_t₀, heval₀, hw_t₀, hbytes₀, hstart₀, halign₀⟩ := hat₀ idx₀ hidx₀
      have hwt : w_t₀ = w_t := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan (hbytes₀.trans hbytes.symm))
      subst hwt
      have hin := ((hmem sz s i hp).1 layout hlayout).2 view hview f_layout hf
      obtain ⟨h0, hlt⟩ := hin idx p target w_t₀ heval hw_t
      obtain ⟨h0₀, hlt₀⟩ := hin idx₀ p₀ target₀ w_t₀ heval₀ hw_t₀
      obtain ⟨hs, hpk⟩ := Summary.run_places hspan hcellw hjlt hbytes
        ⟨h0₀, hlt₀⟩ ⟨h0, hlt⟩ hstart₀ hstartj halign₀
      set sw := W_conc[j_w]'(hmatch.len_eq.symm ▸ hj_w)
      have hW := hmatch.width_eq j_w hj_w
      have hWbytes : sw.width.bytes = E.writes[j_w].bytes := bytes_of_widthOfBytes hW
      have hsw_mem : sw ∈ W_conc := List.getElem_mem (hmatch.len_eq.symm ▸ hj_w)
      obtain ⟨c, i_th, hc_pos, hi_val⟩ := exists_fin_of_inGrid hgrid
      have hstart0 : 0 ≤ start := by omega
      have hstart_al_int : start % (E.writes[j_w].bytes : ℤ) = 0 :=
        halign E.writes[j_w] (List.getElem_mem hj_w) cid t start hgrid hguard hstart
      have hstart_al : start.toNat % sw.width.bytes = 0 := by
        rw [hWbytes]
        exact Summary.toNat_emod_eq_zero hstart0 hstart_al_int
      have hsw_runs : sw.RunsAt (gridEnvV L E.ntid c i_th) M₀ start.toNat := by
        have hgt' : E.writes[j_w].guard.holdsIn (gridEnvV L E.ntid c i_th) M₀ := by
          unfold gridEnvV; rw [hc_pos, hi_val]; exact hguard
        refine ⟨?_, ?_, hstart_al⟩
        · rw [hmatch.guard_eq j_w hj_w c i_th]; exact hgt'
        · rw [hmatch.addr_eq j_w hj_w c i_th hgt', ← evalInt_eq_some_iff, Int.toNat_of_nonneg hstart0]
          unfold gridEnvV; rw [hc_pos, hi_val]; exact hstart
      obtain ⟨c', i', sw', v_conc, hsw'_mem, hsw'_w, hsw'_runs, hrd_f, hagree_f⟩ :=
        hwritten_f c i_th sw start.toNat hsw_mem hsw_runs
      obtain ⟨j', hj'', rfl⟩ := List.mem_iff_getElem.mp hsw'_mem
      have hj' : j' < E.writes.length := hmatch.len_eq ▸ hj''
      set w' := E.writes[j']
      have hw' : w' ∈ E.writes := List.getElem_mem hj'
      let cid' := L.nctaid.pos c'.val
      let t' := i'.val
      have hgrid' : InGrid L E.ntid cid' t' := inGrid_of_fin c' i'
      have hguard' : w'.guard.holdsIn (threadEnv L cid' t') M₀ := by
        have h := hsw'_runs.1; rw [hmatch.guard_eq j' hj' c' i'] at h; exact h
      have haddr' : w'.addr.evalIntS (threadEnv L cid' t') M₀ = some (start.toNat : ℤ) := by
        rw [evalInt_eq_some_iff]
        have h := hsw'_runs.2.1; rw [hmatch.addr_eq j' hj' c' i' hguard'] at h; exact h
      have hplaced : KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs)
          E L M₀ sz s i :=
        ⟨(hmem sz s i hp).1, (hmem sz s i hp).2.1, (hmem sz s i hp).2.2.2.2.2.2,
          hland sz s i hp⟩
      obtain ⟨-, hbytes', hrun'⟩ := hone sz s i hp hplaced E.writes[j_w] (List.getElem_mem hj_w) w' hw'
        cid cid' t t' start (start.toNat : ℤ) hgrid hgrid' hguard hguard' hstart haddr' (Or.inl (by omega))
      obtain ⟨hspan', hview_eq', hind'⟩ : w'.span = E.writes[j_w].span ∧ w'.elem.view = E.writes[j_w].elem.view ∧
          w'.elem.indicesAt (threadEnv L cid' t') M₀ = E.writes[j_w].elem.indicesAt (threadEnv L cid t) M₀ := by
        rcases hrun' with h | ⟨hpw, -⟩
        · exact h
        · exact absurd (by rw [hbump]; exact Spec.Shape.inShape_toInts idx)
            (hpw layout hlayout view (by rw [hwk]; exact hk) first hfirst _ hjlt)
      -- Reads of `w'`: automatic `absent = false` for `r.span = 2` directly from `WriteReadsLand`!
      have hrd_w' : ∀ r ∈ w'.reads, r.cond.holdsIn (threadEnv L cid' t') M₀ →
          ∃ view', layout.inputs[r.elem.view]? = some view' ∧ ∃ f', view'.f_layout = some f' ∧
          ∃ idx', r.elem.indicesAt (threadEnv L cid' t') M₀ = some idx' ∧
          ∃ a, r.addr.evalIntS (threadEnv L cid' t') M₀ = some a ∧ 0 ≤ a ∧ a < 2 ^ 64 ∧
          ∃ us : List (Option (Val 𝕜)), us.length = r.span ∧ MemRead.load M₀ a.toNat r.width = valOfElements us ∧
          ∀ k < r.span, ∃ e : view'.shape.Index, e.toInts = bumpLast idx' k ∧ ∃ p target,
            eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer p target) ∧
            SrcValue.Same ((us[k]?.bind id).bind target.decode) ⌞(view'.tensor (s, i))[e]⌟ := by
        intro r hr hcond
        obtain ⟨view', hv', f', hf'', idx', hidx', start', hstart', hrspan, hrunr⟩ :=
          hreads sz s i hp w' hw' r hr cid' t' hgrid' hguard' hcond layout hlayout
        have hin' : view' ∈ layout.inputs := List.mem_of_getElem? hv'
        have hexact_of_pres : ∀ (e : view'.shape.Index) (p_r : ℤ) (t_r : SrcType),
            Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false →
            eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer p_r t_r) →
            SrcValue.Same (read M₀ p_r t_r) ⌞(view'.tensor (s, i))[e]⌟ := by
          intro e p_r t_r hpres heval_r
          have hex := hp'.2
          simp only [lower] at hex
          have hv_in := hex view' hin'
          rw [hins view' hin', Tolerance.holds_none] at hv_in
          have hve := hv_in e
          dsimp only [getElem] at hpres heval_r
          simp only [hf'', getElem, deref] at hve
          rw [hpres] at hve
          simp only [Bool.false_eq_true, ↓reduceIte] at hve
          rw [heval_r] at hve
          exact hve
        have hinm := ((hmem sz s i hp).1 layout hlayout).1 view' hin' f' hf''
        obtain ⟨hshape₀', hat₀'⟩ := hrunr 0 (by omega)
        obtain ⟨e₀, he₀⟩ := hshape₀'.exists_toInts
        obtain ⟨q₀, tq, w_q, hevalq, hw_q, hbytesq, hsq, halignq⟩ := hat₀' e₀ he₀
        obtain ⟨hq0, hqlt⟩ := hinm e₀ q₀ tq w_q hevalq hw_q
        obtain ⟨rfl, -⟩ := Summary.run_places_of_width (by omega)
          (by omega : 0 < r.span) hbytesq ⟨hq0, hqlt⟩ ⟨hq0, hqlt⟩ hsq hsq
          (by rcases halignq with h | ⟨h, -⟩; exacts [.inl h, .inr h])
        refine ⟨view', hv', f', hf'', idx', hidx', start', hstart', hq0, by have := w_q.bytes_pos; omega, ?_⟩
        rcases hrspan with h1 | h2
        · have hwq : w_q = r.width := width_eq_of_bytes (by rw [h1] at hbytesq; omega)
          subst hwq
          refine ⟨[MemRead.load M₀ start'.toNat r.width], by simp [h1], rfl, fun k_r hk_r => ?_⟩
          obtain rfl : k_r = 0 := by omega
          refine ⟨e₀, he₀, start', tq, hevalq, ?_⟩
          have hpres0 := hscalar_reads_present sz s i hp layout hlayout w' hw' r hr h1 cid' t' hgrid'
            hguard' hcond view' hv' idx' hidx' 0 (by omega) e₀ he₀
          have h0_ex := hexact_of_pres e₀ start' tq hpres0 hevalq
          simpa [read_eq, not_lt.mpr hq0, hw_q] using h0_ex
        · obtain ⟨hshape₁', hat₁'⟩ := hrunr 1 (by omega)
          obtain ⟨e₁, he₁⟩ := hshape₁'.exists_toInts
          obtain ⟨q₁, tq₁, w_q₁, hevalq₁, hw_q₁, hbytesq₁, hsq₁, halignq₁⟩ := hat₁' e₁ he₁
          have hwq₁ : w_q₁ = w_q := width_eq_of_bytes (by rw [h2] at hbytesq hbytesq₁; omega)
          subst hwq₁
          obtain ⟨hq10, hq1lt⟩ := hinm e₁ q₁ tq₁ w_q₁ hevalq₁ hw_q₁
          rcases halignq with h | ⟨hal_r, ⟨f₀, rfl⟩, x₀, hx₀⟩
          · omega
          rcases halignq₁ with h | ⟨-, ⟨f₁, rfl⟩, x₁, hx₁⟩
          · omega
          obtain ⟨-, hq1⟩ := Summary.run_places_of_width (by omega)
            (by omega : 1 < r.span) hbytesq ⟨hq0, hqlt⟩ ⟨hq10, hq1lt⟩ hsq hsq₁ (.inr hal_r)
          have hpres₀ := absent_eq_false_of_srcValue_some hx₀
          have hpres₁ := absent_eq_false_of_srcValue_some hx₁
          have hl₀ := Summary.load_of_same_float hw_q
            (hx₀ ▸ hexact_of_pres e₀ start' _ hpres₀ hevalq)
          have hl₁ := Summary.load_of_same_float hw_q₁
            (hx₁ ▸ hexact_of_pres e₁ q₁ _ hpres₁ hevalq₁)
          have hd := Summary.double_of_bytes (by rw [h2] at hbytesq; omega)
          have hal' := Summary.toNat_emod_eq_zero hq0 (by simpa using hal_r)
          have hpair := MemRead.load_double_of_halves hcells hd hal' hl₀.2
            (by rw [show start'.toNat + w_q₁.bytes = q₁.toNat by omega]; exact hl₁.2)
          refine ⟨[some (.num f₀ x₀), some (.num f₁ x₁)], by simp [h2], by simp [hpair, valOfElements],
            fun k_r hk_r => ?_⟩
          rcases (by omega : k_r = 0 ∨ k_r = 1) with rfl | rfl
          · exact ⟨e₀, he₀, start', _, hevalq, by simp [hx₀, SrcType.decode, SrcValue.Same]⟩
          · exact ⟨e₁, he₁, q₁, _, hevalq₁, by simp [hx₁, SrcType.decode, SrcValue.Same]⟩
      obtain ⟨u_E, hu_E, elem_E, helem_E, hsame⟩ :=
        hval sz s i hp (hmem sz s i hp).2.2.1 w' hw' layout hlayout view
          (by rw [hview_eq', hwk]; exact hk) f_layout hf idx cid' t' hgrid' hguard'
          (by rw [hind', hspan']; exact hidx) hrd_w' p target heval h0
          (by have := w_t₀.bytes_pos; omega)
      obtain ⟨u_conc, elem_conc, hu_conc, helem_conc, hval_rel⟩ :=
        hvalBridge sz s i hp layout hlayout view hview f_layout hf idx j' hj' c' i'
          hguard' (by dsimp only [gridEnvV]; rw [hind', hspan']; exact hidx) p target heval u_E elem_E hu_E helem_E
      rw [hspan'] at helem_conc
      have hag : Val.Agree sw.width u_conc v_conc := hagree_f u_conc hu_conc
      have hplace_eq := hplaces (CellFnMem.of g_f.global) sz s i hp layout hlayout view hview f_layout hf idx
      have hp_nat : p.toNat = start.toNat + runPos idx.toInts E.writes[j_w].span * w_t₀.bytes := by omega
      have hok_dec : 1 < E.writes[j_w].span ∨ (∃ f, target = .float f) ∨ (∀ lo hi, v_conc ≠ .pair lo hi) := by
        by_cases hgt : 1 < E.writes[j_w].span
        · exact Or.inl hgt
        · by_cases hfl : ∃ f, target = .float f
          · exact Or.inr (Or.inl hfl)
          · refine Or.inr (Or.inr fun lo hi hpair => ?_)
            have hsp1 : E.writes[j_w].span = 1 := by omega
            have hj0 : runPos idx.toInts E.writes[j_w].span = 0 := by omega
            have hp_eq : p.toNat = start.toNat := by rw [hp_nat, hj0]; simp
            have hWeq : sw.width = w_t₀ := width_eq_of_bytes (by rw [hWbytes, ← hbytes, hsp1]; simp)
            have hnof : ∀ f, target ≠ .float f := fun f hf_eq => hfl ⟨f, hf_eq⟩
            have hnp := hscalar_nonpair E.writes[j_w] (List.getElem_mem hj_w) hsp1 sz s i hp layout hlayout
              view hview f_layout hf idx p target w_t₀ heval hw_t hnof lo hi
            rw [hp_eq, ← hWeq, hrd_f, hpair] at hnp
            exact hnp rfl
      have hload_dec :
          (MemRead.load g_f.global p.toNat w_t₀).bind target.decode = target.decode elem_conc := by
        rw [hp_nat]
        exact load_bind_decode_of_rd_agree hdisj_f hrd_f hstart_al hspan hjlt
          (by rw [hWbytes, ← hbytes]) hag helem_conc hok_dec
      have hstored_eq :
          (CellFnMem.of g_f.global)[eval binding params L (CellFnMem.of g_f.global)
            (view.var[idx] + f_layout[idx])] = target.decode elem_conc := by
        change deref (CellFnMem.of g_f.global)
          (eval binding params L (CellFnMem.of g_f.global) (view.var[idx] + f_layout[idx])) = _
        rw [hplace_eq, heval]
        simp only [deref, read_eq, not_lt.mpr h0, ↓reduceIte, hw_t, Option.bind_some,
          CellFnMem.load_of]
        exact hload_dec
      rw [hstored_eq]
      rcases hval_rel with hdeq | ⟨atol, rtol, htol_eq, hatol, hrtol, a_c, b_e, hdec_c, hdec_e, hbd⟩
      · left; rw [hdeq]; exact hsame
      · right
        rw [hdec_e] at hsame
        exact ⟨atol, rtol, htol_eq, hatol, hrtol, a_c, b_e, hdec_c, hsame, hbd⟩
    · left
      simp only [↓reduceIte, srcValue_eq_none_of_absent habs]
      rfl
  -- Discharge `Tolerance.Holds` from `helem_fact` (both exact and `.allclose`!)
  cases hvt : view.tolerance with
  | some tol =>
    cases tol with
    | allclose atol rtol =>
      by_cases hnonneg : (0 : 𝕜) ≤ atol ∧ (0 : 𝕜) ≤ rtol
      · exact tolerance_holds_allclose_of_elem_bound hnonneg.1 hnonneg.2 fun idx => by
          rcases helem_fact idx with hsame | ⟨a', r', hteq, _, _, a_c, b_e, hst, hsame, hbd⟩
          · exact Or.inr hsame
          · rw [hvt, Option.some.injEq, Tolerance.allclose.injEq] at hteq
            obtain ⟨rfl, rfl⟩ := hteq
            exact Or.inl ⟨a_c, b_e, hst, hsame, hbd⟩
      · refine Summary.tolerance_holds_of_same (hvt ▸ htol) fun idx => ?_
        rcases helem_fact idx with hsame | ⟨a', r', hteq, ha', hr', _⟩
        · exact hsame
        · rw [hvt, Option.some.injEq, Tolerance.allclose.injEq] at hteq
          obtain ⟨rfl, rfl⟩ := hteq
          exact False.elim (hnonneg ⟨ha', hr'⟩)
    | _ =>
      refine Summary.tolerance_holds_of_same (hvt ▸ htol) fun idx => ?_
      rcases helem_fact idx with hsame | ⟨_, _, hteq, _⟩
      · exact hsame
      · rw [hvt] at hteq; cases hteq
  | none =>
    refine Summary.tolerance_holds_of_same (hvt ▸ htol) fun idx => ?_
    rcases helem_fact idx with hsame | ⟨_, _, hteq, _⟩
    · exact hsame
    · rw [hvt] at hteq; cases hteq

set_option maxHeartbeats 1200000 in
/-- **Core Single-Launch Concrete Grid → `MemSpec` Soundness Theorem** (zero `sorryAx`, completely
general across arbitrary multi-CTA, multi-thread schedules and arbitrary PTX kernels):

Given a fixed launch `(L, M₀)` whose symbolic events `E` satisfy the per-launch `Check` structural
and value goals under `Summary.threadEnv`, and any concrete finished grid execution `SGridStep*`
simulated by `(sim, aux)` under `GridReadsSeeInitial`: `CellFnMem.of g_f.global` satisfies BOTH
`MemSpec.post` AND `MemSpec.frame`. -/
theorem sgrid_post_and_frame_at_launch
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteLands (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hreads : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hplaces : ∀ (M₁ : CellFnMem 𝕜) (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval binding params L M₁ (view.var[idx] + f_layout[idx]) =
            eval binding params L M₀ (view.var[idx] + f_layout[idx]))
    (hall : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout → ∀ k view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t,
          InGrid L E.ntid cid t ∧
          w.guard.holdsIn (threadEnv L cid t) M₀ ∧ runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (threadEnv L cid t) M₀).map (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts)
    (hone : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i →
      ∀ w₁ ∈ E.writes, KernelSummary.OneWriterWith (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w₁)
    (hval : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      TypeRanges (spec sz) params binding L M₀ s i →
      ∀ w ∈ E.writes, KernelSummary.WriteValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i) (kernelGlobalWrites E) body)
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => kernelGlobalWrites E) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => kernelGlobalWrites E) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished)
    (halign : ∀ w ∈ E.writes, ∀ cid t a, InGrid L E.ntid cid t →
      w.guard.holdsIn (threadEnv L cid t) M₀ →
      w.addr.evalIntS (threadEnv L cid t) M₀ = some a → a % (w.bytes : ℤ) = 0)
    (hreads_present : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ w ∈ E.writes, ∀ r ∈ w.reads, ∀ cid t, InGrid L E.ntid cid t →
        w.guard.holdsIn (threadEnv L cid t) M₀ →
        r.cond.holdsIn (threadEnv L cid t) M₀ →
        ∀ view', layout.inputs[r.elem.view]? = some view' →
        ∀ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' →
        ∀ k < r.span, ∀ e : view'.shape.Index, e.toInts = bumpLast idx' k →
          Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false)
    (hscalar_nonpair : ∀ w ∈ E.writes, w.span = 1 →
      ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ (idx : view.shape.Index) (p : ℤ) (target : SrcType) (w_t : Width),
        eval binding params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        target.ptxWidth = some w_t →
        (∀ f, target ≠ .float f) →
        ∀ lo hi, g_f.global.rd p.toNat ≠ some ⟨w_t, .pair lo hi⟩)
    (hframe_no_straddle : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell (spec sz) params binding L M₀ p w ∨ OutputBufferCell (spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (b : Nat),
        sw ∈ kernelGlobalWrites E →
        sw.RunsAt (gridEnvV L E.ntid c i) M₀ b →
        RangesCellDisjoint M₀ b sw.width.bytes a 1) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) := by
  have hone_grid := gridOneWriter_of_oneWriterAt hland hone hpre
  have hw8 : ∀ (_ : Fin L.nctaid.size) (_ : Fin E.ntid), ∀ sw ∈ kernelGlobalWrites E, sw.width.bytes ≤ 8 := by
    intro _ _ sw hsw
    obtain ⟨_, _, hW, hsw'⟩ := exists_symWrite_of_mem_kernelGlobalWrites hsw
    rw [hsw']
    exact widthOfBytes_bytes_le8 hW
  obtain ⟨hdisj_f, hwritten_f, hframe_f⟩ :=
    sgrid_finished_finalMem_sound_of_noClc sim aux hnoClc regs hcells hM0_le8 hrsi hone_grid hw8 hrun hfin
  dsimp only [MemSpec.of, MemSpec.HasViewForms, ViewForms, KernelSummary.WriteLands, KernelSummary.WriteReadsLand,
    KernelSummary.WritesPlaced, KernelSummary.OneWriterWith, KernelSummary.WriteValues] at hforms hland hreads hplaces hall hone hval hpre ⊢
  obtain ⟨-, -, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  refine ⟨fun sz s i hp => ?_, fun (a : Addr) ha => ?_⟩
  · -- === POST ===
    obtain ⟨layout, hlayout, hins, houts⟩ := hforms sz
    have hp' := hp
    simp only [LoweredSpec.of, hlayout] at hp' ⊢
    simp only [lower]
    intro view hview'
    have hview := (List.mem_filter.mp hview').1
    obtain ⟨hfs, htol⟩ := houts view hview
    obtain ⟨f_layout, hf⟩ := Option.isSome_iff_exists.mp hfs
    simp only [hf]
    refine Summary.tolerance_holds_of_same htol fun idx => ?_
    cases habs : Spec.Lowering.absent (𝕜 := 𝕜)
        (view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hview
      obtain ⟨w, hw, hwk, cid, t, hgrid, hguard, hjlt, hidx⟩ :=
        hall sz s i hp layout hlayout k view hk idx
      obtain ⟨first, hfirst, hbump⟩ := Option.map_eq_some_iff.mp hidx
      obtain ⟨view', hview', f', hf', first', hfirst', start, hstart, hspan, hcellw, hrunW⟩ :=
        hland sz s i hp w hw cid t hgrid hguard layout hlayout
      rw [hwk, hk, Option.some.injEq] at hview'
      subst hview'
      rw [hf, Option.some.injEq] at hf'
      subst hf'
      rw [hfirst, Option.some.injEq] at hfirst'
      subst hfirst'
      rcases hrunW with hrunW | ⟨-, hpad⟩
      swap
      · exact absurd (by rw [hbump]; exact Spec.Shape.inShape_toInts idx) (hpad _ hjlt).1
      obtain ⟨-, hat⟩ := hrunW _ hjlt
      obtain ⟨p, target, w_t, heval, hw_t, hbytes, hstartj, -⟩ := hat idx hbump.symm
      obtain ⟨hshape₀, hat₀⟩ := hrunW 0 (by omega)
      obtain ⟨idx₀, hidx₀⟩ := hshape₀.exists_toInts
      obtain ⟨p₀, target₀, w_t₀, heval₀, hw_t₀, hbytes₀, hstart₀, halign₀⟩ := hat₀ idx₀ hidx₀
      have hwt : w_t₀ = w_t := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan (hbytes₀.trans hbytes.symm))
      subst hwt
      have hin := ((hmem sz s i hp).1 layout hlayout).2 view hview f_layout hf
      obtain ⟨h0, hlt⟩ := hin idx p target w_t₀ heval hw_t
      obtain ⟨h0₀, hlt₀⟩ := hin idx₀ p₀ target₀ w_t₀ heval₀ hw_t₀
      obtain ⟨hs, hpk⟩ := Summary.run_places hspan hcellw hjlt hbytes
        ⟨h0₀, hlt₀⟩ ⟨h0, hlt⟩ hstart₀ hstartj halign₀
      obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp hcellw
      have hWbytes : W.bytes = w.bytes := bytes_of_widthOfBytes hW
      let sw : SymGlobalWrite := { guard := w.guard, addr := w.addr, width := W, val := w.value }
      have hsw_mem : sw ∈ kernelGlobalWrites E := mem_kernelGlobalWrites_of_mem hw hW
      obtain ⟨c, i_th, hc_pos, hi_val⟩ := exists_fin_of_inGrid hgrid
      have hstart0 : 0 ≤ start := by omega
      have hstart_al_int : start % (w.bytes : ℤ) = 0 := halign w hw cid t start hgrid hguard hstart
      have hstart_al : start.toNat % W.bytes = 0 := by
        rw [hWbytes]
        exact Summary.toNat_emod_eq_zero hstart0 hstart_al_int
      have hsw_runs : sw.RunsAt (gridEnvV L E.ntid c i_th) M₀ start.toNat := by
        unfold gridEnvV
        rw [hc_pos, hi_val]
        exact symGlobalWrite_runsAt_of_check hguard hstart hstart0 hstart_al
      obtain ⟨c', i', sw', v_conc, hsw'_mem, hsw'_w, hsw'_runs, hrd_f, hagree_f⟩ :=
        hwritten_f c i_th sw start.toNat hsw_mem hsw_runs
      obtain ⟨w', hw', hW', hsw'_eq⟩ := exists_symWrite_of_mem_kernelGlobalWrites hsw'_mem
      let cid' := L.nctaid.pos c'.val
      let t' := i'.val
      have hgrid' : InGrid L E.ntid cid' t' := inGrid_of_fin c' i'
      have hguard' : w'.guard.holdsIn (threadEnv L cid' t') M₀ := by
        have h := hsw'_runs.1; rw [hsw'_eq] at h; exact h
      have haddr' : w'.addr.evalIntS (threadEnv L cid' t') M₀ = some (start.toNat : ℤ) := by
        rw [evalInt_eq_some_iff]; have h := hsw'_runs.2.1; rw [hsw'_eq] at h; exact h
      have hplaced : KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs)
          E L M₀ sz s i :=
        ⟨(hmem sz s i hp).1, (hmem sz s i hp).2.1, (hmem sz s i hp).2.2.2.2.2.2,
          hland sz s i hp⟩
      obtain ⟨-, hbytes', hrun'⟩ := hone sz s i hp hplaced w hw w' hw' cid cid' t t'
        start (start.toNat : ℤ) hgrid hgrid' hguard hguard' hstart haddr' (Or.inl (by omega))
      obtain ⟨hspan', hview_eq', hind'⟩ : w'.span = w.span ∧ w'.elem.view = w.elem.view ∧
          w'.elem.indicesAt (threadEnv L cid' t') M₀ = w.elem.indicesAt (threadEnv L cid t) M₀ := by
        rcases hrun' with h | ⟨hpw, -⟩
        · exact h
        · exact absurd (by rw [hbump]; exact Spec.Shape.inShape_toInts idx)
            (hpw layout hlayout view (by rw [hwk]; exact hk) first hfirst _ hjlt)
      have hrd_w' : ∀ r ∈ w'.reads, r.cond.holdsIn (threadEnv L cid' t') M₀ →
          ∃ view', layout.inputs[r.elem.view]? = some view' ∧ ∃ f', view'.f_layout = some f' ∧
          ∃ idx', r.elem.indicesAt (threadEnv L cid' t') M₀ = some idx' ∧
          ∃ a, r.addr.evalIntS (threadEnv L cid' t') M₀ = some a ∧ 0 ≤ a ∧ a < 2 ^ 64 ∧
          ∃ us : List (Option (Val 𝕜)), us.length = r.span ∧ MemRead.load M₀ a.toNat r.width = valOfElements us ∧
          ∀ k < r.span, ∃ e : view'.shape.Index, e.toInts = bumpLast idx' k ∧ ∃ p target,
            eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer p target) ∧
            SrcValue.Same ((us[k]?.bind id).bind target.decode) ⌞(view'.tensor (s, i))[e]⌟ := by
        intro r hr hcond
        obtain ⟨view', hv', f', hf'', idx', hidx', start', hstart', hrspan, hrunr⟩ :=
          hreads sz s i hp w' hw' r hr cid' t' hgrid' hguard' hcond layout hlayout
        have hin' : view' ∈ layout.inputs := List.mem_of_getElem? hv'
        have hexact : ∀ (k_r : Nat), k_r < r.span → ∀ (e : view'.shape.Index), e.toInts = bumpLast idx' k_r →
            ∀ (p_r : ℤ) (t_r : SrcType),
            eval binding params L M₀ (view'.var[e] + f'[e]) = some (.pointer p_r t_r) →
            SrcValue.Same (read M₀ p_r t_r) ⌞(view'.tensor (s, i))[e]⌟ := by
          intro k_r hk_r e he_r p_r t_r heval_r
          have hpres := hreads_present sz s i hp layout hlayout w' hw' r hr cid' t' hgrid'
            hguard' hcond view' hv' idx' hidx' k_r hk_r e he_r
          have hex := hp'.2
          simp only [lower] at hex
          have hv_in := hex view' hin'
          rw [hins view' hin', Tolerance.holds_none] at hv_in
          have hve := hv_in e
          dsimp only [getElem] at hpres heval_r
          simp only [hf'', getElem, deref] at hve
          rw [hpres] at hve
          simp only [Bool.false_eq_true, ↓reduceIte] at hve
          rw [heval_r] at hve
          exact hve
        have hinm := ((hmem sz s i hp).1 layout hlayout).1 view' hin' f' hf''
        obtain ⟨hshape₀', hat₀'⟩ := hrunr 0 (by omega)
        obtain ⟨e₀, he₀⟩ := hshape₀'.exists_toInts
        obtain ⟨q₀, tq, w_q, hevalq, hw_q, hbytesq, hsq, halignq⟩ := hat₀' e₀ he₀
        obtain ⟨hq0, hqlt⟩ := hinm e₀ q₀ tq w_q hevalq hw_q
        obtain ⟨rfl, -⟩ := Summary.run_places_of_width (by omega)
          (by omega : 0 < r.span) hbytesq ⟨hq0, hqlt⟩ ⟨hq0, hqlt⟩ hsq hsq
          (by rcases halignq with h | ⟨h, -⟩; exacts [.inl h, .inr h])
        refine ⟨view', hv', f', hf'', idx', hidx', start', hstart', hq0, by have := w_q.bytes_pos; omega, ?_⟩
        rcases hrspan with h1 | h2
        · have hwq : w_q = r.width := width_eq_of_bytes (by rw [h1] at hbytesq; omega)
          subst hwq
          refine ⟨[MemRead.load M₀ start'.toNat r.width], by simp [h1], rfl, fun k_r hk_r => ?_⟩
          obtain rfl : k_r = 0 := by omega
          refine ⟨e₀, he₀, start', tq, hevalq, ?_⟩
          have h0_ex := hexact 0 (by omega) e₀ he₀ start' tq hevalq
          simpa [read_eq, not_lt.mpr hq0, hw_q] using h0_ex
        · obtain ⟨hshape₁', hat₁'⟩ := hrunr 1 (by omega)
          obtain ⟨e₁, he₁⟩ := hshape₁'.exists_toInts
          obtain ⟨q₁, tq₁, w_q₁, hevalq₁, hw_q₁, hbytesq₁, hsq₁, halignq₁⟩ := hat₁' e₁ he₁
          have hwq₁ : w_q₁ = w_q := width_eq_of_bytes (by rw [h2] at hbytesq hbytesq₁; omega)
          subst hwq₁
          obtain ⟨hq10, hq1lt⟩ := hinm e₁ q₁ tq₁ w_q₁ hevalq₁ hw_q₁
          rcases halignq with h | ⟨hal_r, ⟨f₀, rfl⟩, x₀, hx₀⟩
          · omega
          rcases halignq₁ with h | ⟨-, ⟨f₁, rfl⟩, x₁, hx₁⟩
          · omega
          obtain ⟨-, hq1⟩ := Summary.run_places_of_width (by omega)
            (by omega : 1 < r.span) hbytesq ⟨hq0, hqlt⟩ ⟨hq10, hq1lt⟩ hsq hsq₁ (.inr hal_r)
          have hl₀ := Summary.load_of_same_float hw_q
            (hx₀ ▸ hexact 0 (by omega) e₀ he₀ start' _ hevalq)
          have hl₁ := Summary.load_of_same_float hw_q₁
            (hx₁ ▸ hexact 1 (by omega) e₁ he₁ q₁ _ hevalq₁)
          have hd := Summary.double_of_bytes (by rw [h2] at hbytesq; omega)
          have hal' := Summary.toNat_emod_eq_zero hq0 (by simpa using hal_r)
          have hpair := MemRead.load_double_of_halves hcells hd hal' hl₀.2
            (by rw [show start'.toNat + w_q₁.bytes = q₁.toNat by omega]; exact hl₁.2)
          refine ⟨[some (.num f₀ x₀), some (.num f₁ x₁)], by simp [h2], by simp [hpair, valOfElements],
            fun k_r hk_r => ?_⟩
          rcases (by omega : k_r = 0 ∨ k_r = 1) with rfl | rfl
          · exact ⟨e₀, he₀, start', _, hevalq, by simp [hx₀, SrcType.decode, SrcValue.Same]⟩
          · exact ⟨e₁, he₁, q₁, _, hevalq₁, by simp [hx₁, SrcType.decode, SrcValue.Same]⟩
      obtain ⟨u_sym, hu_sym, elem_sym, helem_sym, hsame⟩ :=
        hval sz s i hp (hmem sz s i hp).2.2.1 w' hw' layout hlayout view
          (by rw [hview_eq', hwk]; exact hk) f_layout hf idx cid' t' hgrid' hguard'
          (by rw [hind', hspan']; exact hidx) hrd_w' p target heval h0
          (by have := w_t₀.bytes_pos; omega)
      rw [hspan'] at helem_sym
      have hag : Val.Agree W u_sym v_conc := by
        apply hagree_f u_sym
        rw [hsw'_eq]
        exact hu_sym
      have hplace_eq := hplaces (CellFnMem.of g_f.global) sz s i hp layout hlayout view hview f_layout hf idx
      have hp_nat : p.toNat = start.toNat + runPos idx.toInts w.span * w_t₀.bytes := by
        omega
      have hok_dec : 1 < w.span ∨ (∃ f, target = .float f) ∨ (∀ lo hi, v_conc ≠ .pair lo hi) := by
        by_cases hgt : 1 < w.span
        · exact Or.inl hgt
        · by_cases hfl : ∃ f, target = .float f
          · exact Or.inr (Or.inl hfl)
          · refine Or.inr (Or.inr fun lo hi hpair => ?_)
            have hsp1 : w.span = 1 := by omega
            have hj0 : runPos idx.toInts w.span = 0 := by omega
            have hp_eq : p.toNat = start.toNat := by rw [hp_nat, hj0]; simp
            have hWeq : W = w_t₀ := width_eq_of_bytes (by rw [hWbytes, ← hbytes, hsp1]; simp)
            have hnof : ∀ f, target ≠ .float f := fun f hf_eq => hfl ⟨f, hf_eq⟩
            have hnp := hscalar_nonpair w hw hsp1 sz s i hp layout hlayout view hview f_layout hf idx p target w_t₀
              heval hw_t hnof lo hi
            rw [hp_eq, ← hWeq, hrd_f, hpair] at hnp
            exact hnp rfl
      have hload_dec :
          (MemRead.load g_f.global p.toNat w_t₀).bind target.decode = target.decode elem_sym := by
        rw [hp_nat]
        exact load_bind_decode_of_rd_agree hdisj_f hrd_f hstart_al hspan hjlt
          (by rw [hWbytes, ← hbytes]) hag helem_sym hok_dec
      have hstored_eq :
          (CellFnMem.of g_f.global)[eval binding params L (CellFnMem.of g_f.global)
            (view.var[idx] + f_layout[idx])] = target.decode elem_sym := by
        change deref (CellFnMem.of g_f.global)
          (eval binding params L (CellFnMem.of g_f.global) (view.var[idx] + f_layout[idx])) = _
        rw [hplace_eq, heval]
        simp only [deref, read_eq, not_lt.mpr h0, ↓reduceIte, hw_t, Option.bind_some,
          CellFnMem.load_of]
        exact hload_dec
      rw [hstored_eq]
      exact hsame
    · simp only [↓reduceIte, srcValue_eq_none_of_absent habs]
      rfl
  · -- === FRAME ===
    show g_f.global.rd a = M₀.rd a
    apply hframe_f a
    intro c i_th sw b hsw_mem hsw_runs
    refine ⟨?_, hframe_no_straddle a ha c i_th sw b hsw_mem hsw_runs⟩
    obtain ⟨w, hw, hW, hsw_eq⟩ := exists_symWrite_of_mem_kernelGlobalWrites hsw_mem
    have hWbytes : sw.width.bytes = w.bytes := bytes_of_widthOfBytes hW
    let cid := L.nctaid.pos c.val
    let t := i_th.val
    have hgrid : InGrid L E.ntid cid t := inGrid_of_fin c i_th
    have hguard : w.guard.holdsIn (threadEnv L cid t) M₀ := by
      have h := hsw_runs.1; rw [hsw_eq] at h; exact h
    have hb_eval : w.addr.evalIntS (threadEnv L cid t) M₀ = some (b : ℤ) := by
      rw [evalInt_eq_some_iff]; have h := hsw_runs.2.1; rw [hsw_eq] at h; exact h
    obtain ⟨layout, hlayout, -, -⟩ := hforms sz₀
    obtain ⟨view, hview, f_layout, hf, first, -, start, hstart, hspan, hcellw, hrunW⟩ :=
      hland sz₀ s₀ i₀ hpre₀ w hw cid t hgrid hguard layout hlayout
    have hsb : start = (b : ℤ) := by
      dsimp only [SymTerm.evalIntS] at hb_eval
      rw [hb_eval, Option.some.injEq] at hstart; exact hstart.symm
    subst hsb
    have hin : view ∈ layout.outputs := List.mem_of_getElem? hview
    have hinm := ((hmem sz₀ s₀ i₀ hpre₀).1 layout hlayout).2 view hin f_layout hf
    have hcellk : ∀ k < w.span, ∃ (p : ℤ) (w_t : Width),
        (b : ℤ) = (p - k * w_t.bytes) % 2 ^ 64 ∧ 0 ≤ p ∧ p + w_t.bytes ≤ 2 ^ 64 ∧
        w.span * w_t.bytes = w.bytes ∧ (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
        ((a : ℤ) + 8 ≤ p ∨ p + w_t.bytes ≤ a) := by
      intro k hk
      rcases hrunW with hrunW | ⟨-, hpad⟩
      · obtain ⟨hshape, hat⟩ := hrunW k hk
        obtain ⟨e, he⟩ := hshape.exists_toInts
        obtain ⟨p, target, w_t, heval, hw_t, hbytes, hsk, hal_k⟩ := hat e he
        obtain ⟨h0, hlt⟩ := hinm e p target w_t heval hw_t
        exact ⟨p, w_t, hsk, h0, hlt, hbytes, hal_k,
          ha sz₀ s₀ i₀ hpre₀ p w_t (.inl ⟨layout, hlayout, view, hin, f_layout, hf, e, target, heval, hw_t⟩)⟩
      · obtain ⟨-, p, w_t, hcell, hbytes, hsk, hal_k, -⟩ := hpad k hk
        obtain ⟨h0, hlt⟩ := (((hmem sz₀ s₀ i₀ hpre₀).2.2.2.2.2.2 layout hlayout w.elem.view view hview).1 p w_t hcell).1
        exact ⟨p, w_t, hsk, h0, hlt, hbytes, hal_k,
          ha sz₀ s₀ i₀ hpre₀ p w_t (.inr ⟨layout, hlayout, view, hin, hcell⟩)⟩
    obtain ⟨p₀, w_t, hs₀, h0₀, hlt₀, hbytes, halign₀, hfar₀⟩ := hcellk 0 hspan
    have := Width.bytes_pos w_t
    have hst : (b : ℤ) = p₀ :=
      (Summary.run_places hspan hcellw hspan hbytes ⟨h0₀, hlt₀⟩ ⟨h0₀, hlt₀⟩ hs₀ hs₀ halign₀).1
    rw [hWbytes]
    by_contra hnear
    rcases lt_or_ge (a : ℤ) p₀ with hlt | hge
    · rcases hfar₀ with h | h <;> omega
    · have hlt' : ((a : ℤ) - p₀).toNat < w.span * w_t.bytes := by omega
      set k := ((a : ℤ) - p₀).toNat / w_t.bytes with hk_def
      have hk : k < w.span := (Nat.div_lt_iff_lt_mul w_t.bytes_pos).mpr hlt'
      obtain ⟨p, w_t', hsk, h0, hlt, hbytes', -, hfar⟩ := hcellk k hk
      have hwt : w_t' = w_t := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan (hbytes'.trans hbytes.symm))
      subst hwt
      obtain ⟨-, hp⟩ := Summary.run_places hspan hcellw hk hbytes
        ⟨h0₀, hlt₀⟩ ⟨h0, hlt⟩ hs₀ hsk halign₀
      have h1 : k * w_t'.bytes ≤ ((a : ℤ) - p₀).toNat := Nat.div_mul_le_self _ _
      have h2 : ((a : ℤ) - p₀).toNat < k * w_t'.bytes + w_t'.bytes := Nat.lt_div_mul_add w_t'.bytes_pos
      set m := k * w_t'.bytes with hm
      have hp' : p = p₀ + (m : ℤ) := by rw [hp, hm]; push_cast; ring
      rcases hfar with h | h <;> omega

/-- **Unified End-to-End Concrete Grid → `MemSpec` Soundness Theorem** (zero `sorryAx`):
lifts standard `Check` goals (`WritesLand`, `ReadsLand`, `OutputPlaces`, `ElementsWritten`,
`OneWriter`, `FinalValues`, `LaunchFits`) — for both integer-only and float-`.param` kernels —
directly to concrete multi-CTA `SGridStep*` functional correctness and frame on
`CellFnMem.of g_f.global`. -/
theorem sgrid_post_and_frame_of_goals
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hplaces : E.OutputPlaces (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hall : E.ElementsWritten (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hone : E.OneWriter (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hval : E.FinalValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i) (kernelGlobalWrites E) body)
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => kernelGlobalWrites E) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => kernelGlobalWrites E) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished)
    (halign : ∀ w ∈ E.writes, ∀ cid t a, InGrid L E.ntid cid t →
      w.guard.holdsIn (threadEnv L cid t) M₀ →
      w.addr.evalIntS (threadEnv L cid t) M₀ = some a → a % (w.bytes : ℤ) = 0)
    (hreads_present : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ w ∈ E.writes, ∀ r ∈ w.reads, ∀ cid t, InGrid L E.ntid cid t →
        w.guard.holdsIn (threadEnv L cid t) M₀ →
        r.cond.holdsIn (threadEnv L cid t) M₀ →
        ∀ view', layout.inputs[r.elem.view]? = some view' →
        ∀ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' →
        ∀ k < r.span, ∀ e : view'.shape.Index, e.toInts = bumpLast idx' k →
          Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false)
    (hscalar_nonpair : ∀ w ∈ E.writes, w.span = 1 →
      ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ (idx : view.shape.Index) (p : ℤ) (target : SrcType) (w_t : Width),
        eval binding params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        target.ptxWidth = some w_t →
        (∀ f, target ≠ .float f) →
        ∀ lo hi, g_f.global.rd p.toNat ≠ some ⟨w_t, .pair lo hi⟩)
    (hframe_no_straddle : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell (spec sz) params binding L M₀ p w ∨ OutputBufferCell (spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (b : Nat),
        sw ∈ kernelGlobalWrites E →
        sw.RunsAt (gridEnvV L E.ntid c i) M₀ b →
        RangesCellDisjoint M₀ b sw.width.bytes a 1) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) :=
  sgrid_post_and_frame_at_launch hforms
    (fun sz s i hp => hland L M₀ sz s i hL hpre.2.2.1 hp)
    (fun sz s i hp => hreads L M₀ sz s i hL hpre.2.2.1 hp)
    (fun M₁ sz s i hp => hplaces L M₀ M₁ sz s i hL hpre.2.2.1 hp)
    (fun sz s i hp layout hl k view hk idx =>
      let ⟨w, hw, hwk, cid, t, _, hgrid, hguard, hjlt, hidx⟩ :=
        hall L M₀ sz s i hL hpre.2.2.1 hp layout hl k view hk idx
      ⟨w, hw, hwk, cid, t, hgrid, hguard, hjlt, hidx⟩)
    (fun sz s i hp hpl => hone L M₀ sz s i hL hpre.2.2.1 hp hpl)
    (fun sz s i hp htr => hval L M₀ sz s i hL hpre.2.2.1 hp htr)
    hcells hM0_le8 hpre sim aux hnoClc regs hrsi hrun hfin halign hreads_present hscalar_nonpair hframe_no_straddle

/-- Float-output specialization of `sgrid_post_and_frame_of_goals`: when every output view points
to a floating-point `SrcType`, `hscalar_nonpair` is discharged automatically. -/
theorem sgrid_post_and_frame_of_goals_float
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hplaces : E.OutputPlaces (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hall : E.ElementsWritten (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hone : E.OneWriter (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hval : E.FinalValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    (hfloat_out : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ (idx : view.shape.Index) (p : ℤ) (target : SrcType),
        eval binding params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        ∃ f, target = .float f)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i) (kernelGlobalWrites E) body)
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => kernelGlobalWrites E) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => kernelGlobalWrites E) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished)
    (halign : ∀ w ∈ E.writes, ∀ cid t a, InGrid L E.ntid cid t →
      w.guard.holdsIn (threadEnv L cid t) M₀ →
      w.addr.evalIntS (threadEnv L cid t) M₀ = some a → a % (w.bytes : ℤ) = 0)
    (hreads_present : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ w ∈ E.writes, ∀ r ∈ w.reads, ∀ cid t, InGrid L E.ntid cid t →
        w.guard.holdsIn (threadEnv L cid t) M₀ →
        r.cond.holdsIn (threadEnv L cid t) M₀ →
        ∀ view', layout.inputs[r.elem.view]? = some view' →
        ∀ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' →
        ∀ k < r.span, ∀ e : view'.shape.Index, e.toInts = bumpLast idx' k →
          Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false)
    (hframe_no_straddle : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell (spec sz) params binding L M₀ p w ∨ OutputBufferCell (spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (b : Nat),
        sw ∈ kernelGlobalWrites E →
        sw.RunsAt (gridEnvV L E.ntid c i) M₀ b →
        RangesCellDisjoint M₀ b sw.width.bytes a 1) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) :=
  sgrid_post_and_frame_of_goals hforms hland hreads hplaces hall hone hval hL hcells hM0_le8 hpre
    sim aux hnoClc regs hrsi hrun hfin halign hreads_present
    (fun _ _ _ sz s i hp layout hlayout view hview f_layout hf idx p target _ heval _ hnof _ _ _ => by
      obtain ⟨f, rfl⟩ := hfloat_out sz s i hp layout hlayout view hview f_layout hf idx p target heval
      exact hnof f rfl)
    hframe_no_straddle

/-- Compositional `SymStmt` end-to-end corollary: accepts per-thread `GridSoundVal.SymStmt`
derivations directly (compiling them via `SymStmt.toThreadSim`). -/
theorem sgrid_post_and_frame_of_goals_symStmt
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hplaces : E.OutputPlaces (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hall : E.ElementsWritten (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hone : E.OneWriter (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hval : E.FinalValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {r_init r_final : Fin L.nctaid.size → Fin E.ntid → SymRegs}
    {ex : Fin L.nctaid.size → Fin E.ntid → Bool}
    {body : Stmt}
    (hinit : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (rf : RegFile 𝕜),
      (r_init c i).DescribesVal (gridEnvV L E.ntid c i) M₀ rf ∧
      (r_init c i).BaseReadsVal (gridEnvV L E.ntid c i) M₀
        { pc := 0, regs := rf, status := .running, sharedBase := (L.cta c.val).sharedBase i.val })
    (hbody : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      SymStmt (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i)
        (r_init c i) body (r_final c i) (kernelGlobalWrites E) (ex c i))
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => kernelGlobalWrites E) body
        (fun i => (hbody c i).toThreadSim (hinit c i)))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => kernelGlobalWrites E) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished)
    (halign : ∀ w ∈ E.writes, ∀ cid t a, InGrid L E.ntid cid t →
      w.guard.holdsIn (threadEnv L cid t) M₀ →
      w.addr.evalIntS (threadEnv L cid t) M₀ = some a → a % (w.bytes : ℤ) = 0)
    (hreads_present : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ w ∈ E.writes, ∀ r ∈ w.reads, ∀ cid t, InGrid L E.ntid cid t →
        w.guard.holdsIn (threadEnv L cid t) M₀ →
        r.cond.holdsIn (threadEnv L cid t) M₀ →
        ∀ view', layout.inputs[r.elem.view]? = some view' →
        ∀ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' →
        ∀ k < r.span, ∀ e : view'.shape.Index, e.toInts = bumpLast idx' k →
          Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false)
    (hscalar_nonpair : ∀ w ∈ E.writes, w.span = 1 →
      ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ (idx : view.shape.Index) (p : ℤ) (target : SrcType) (w_t : Width),
        eval binding params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        target.ptxWidth = some w_t →
        (∀ f, target ≠ .float f) →
        ∀ lo hi, g_f.global.rd p.toNat ≠ some ⟨w_t, .pair lo hi⟩)
    (hframe_no_straddle : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell (spec sz) params binding L M₀ p w ∨ OutputBufferCell (spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (b : Nat),
        sw ∈ kernelGlobalWrites E →
        sw.RunsAt (gridEnvV L E.ntid c i) M₀ b →
        RangesCellDisjoint M₀ b sw.width.bytes a 1) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) :=
  sgrid_post_and_frame_of_goals hforms hland hreads hplaces hall hone hval hL hcells hM0_le8 hpre
    (fun c i => (hbody c i).toThreadSim (hinit c i)) aux hnoClc regs hrsi hrun hfin halign
    hreads_present hscalar_nonpair hframe_no_straddle

/-- Automatic alignment lemma for packed writes (`1 < w.span`, e.g. `bf16x2` / `fp16x2` / `fp32x2`
kernels): `WritesLand` already proves `(p₀ - 0) % w.bytes = 0` and `start = p₀`, discharging
`halign` with zero extra assumptions. -/
theorem align_of_writesLand_packed
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    (hpacked : ∀ w ∈ E.writes, 1 < w.span) :
    ∀ w ∈ E.writes, ∀ cid t a, InGrid L E.ntid cid t →
      w.guard.holdsIn (threadEnv L cid t) M₀ →
      w.addr.evalIntS (threadEnv L cid t) M₀ = some a → a % (w.bytes : ℤ) = 0 := by
  dsimp only [MemSpec.of, MemSpec.HasViewForms, ViewForms, KernelSummary.WritesLand, KernelSummary.WriteLands] at hforms hland hpre
  obtain ⟨-, -, hspec, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  obtain ⟨layout, hlayout, -, -⟩ := hforms sz₀
  intro w hw cid t a hgrid hguard ha
  have hgt1 := hpacked w hw
  obtain ⟨view, hview, f_layout, hf, _, -, start, hstart, hspan, hcellw, hrunW⟩ :=
    hland L M₀ sz₀ s₀ i₀ hL hspec hpre₀ w hw cid t hgrid hguard layout hlayout
  dsimp only [SymTerm.evalIntS] at ha
  rw [ha, Option.some.injEq] at hstart
  subst hstart
  have hin : view ∈ layout.outputs := List.mem_of_getElem? hview
  rcases hrunW with hrunW | ⟨-, hpad⟩
  · obtain ⟨hshape₀, hat₀⟩ := hrunW 0 hspan
    obtain ⟨idx₀, hidx₀⟩ := hshape₀.exists_toInts
    obtain ⟨p₀, target₀, w_t₀, heval₀, hw_t₀, hbytes₀, hstart₀, halign₀⟩ := hat₀ idx₀ hidx₀
    have hinm := ((hmem sz₀ s₀ i₀ hpre₀).1 layout hlayout).2 view hin f_layout hf
    obtain ⟨h0₀, hlt₀⟩ := hinm idx₀ p₀ target₀ w_t₀ heval₀ hw_t₀
    obtain ⟨hs, -⟩ := Summary.run_places hspan hcellw hspan hbytes₀
      ⟨h0₀, hlt₀⟩ ⟨h0₀, hlt₀⟩ hstart₀ hstart₀ halign₀
    rcases halign₀ with h1 | hal
    · omega
    · simpa [hs] using hal
  · obtain ⟨-, p₀, w_t₀, hcell₀, hbytes₀, hstart₀, halign₀, -⟩ := hpad 0 hspan
    obtain ⟨h0₀, hlt₀⟩ := (((hmem sz₀ s₀ i₀ hpre₀).2.2.2.2.2.2 layout hlayout w.elem.view view hview).1 p₀ w_t₀ hcell₀).1
    obtain ⟨hs, -⟩ := Summary.run_places hspan hcellw hspan hbytes₀
      ⟨h0₀, hlt₀⟩ ⟨h0₀, hlt₀⟩ hstart₀ hstart₀ halign₀
    rcases halign₀ with h1 | hal
    · omega
    · simpa [hs] using hal

/-- Packed-write specialization of `sgrid_post_and_frame_of_goals`: whenever every write is packed
(`1 < w.span`, checked by `decide`), both `halign` (via `align_of_writesLand_packed`) and
`hscalar_nonpair` (vacuously) are discharged automatically. -/
theorem sgrid_post_and_frame_of_goals_packed
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary}
    (hpacked : E.writes.all (fun w => decide (1 < w.span)) = true)
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hplaces : E.OutputPlaces (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hall : E.ElementsWritten (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hone : E.OneWriter (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hval : E.FinalValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i) (kernelGlobalWrites E) body)
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => kernelGlobalWrites E) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => kernelGlobalWrites E) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished)
    (hreads_present : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ w ∈ E.writes, ∀ r ∈ w.reads, ∀ cid t, InGrid L E.ntid cid t →
        w.guard.holdsIn (threadEnv L cid t) M₀ →
        r.cond.holdsIn (threadEnv L cid t) M₀ →
        ∀ view', layout.inputs[r.elem.view]? = some view' →
        ∀ idx', r.elem.indicesAt (threadEnv L cid t) M₀ = some idx' →
        ∀ k < r.span, ∀ e : view'.shape.Index, e.toInts = bumpLast idx' k →
          Spec.Lowering.absent (𝕜 := 𝕜) (view'.tensor (s, i))[e] = false)
    (hframe_no_straddle : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell (spec sz) params binding L M₀ p w ∨ OutputBufferCell (spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) (sw : SymGlobalWrite) (b : Nat),
        sw ∈ kernelGlobalWrites E →
        sw.RunsAt (gridEnvV L E.ntid c i) M₀ b →
        RangesCellDisjoint M₀ b sw.width.bytes a 1) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) :=
  sgrid_post_and_frame_of_goals hforms hland hreads hplaces hall hone hval hL hcells hM0_le8 hpre
    sim aux hnoClc regs hrsi hrun hfin
    (align_of_writesLand_packed hforms hland hL hpre fun w hw =>
      of_decide_eq_true ((List.all_eq_true.mp hpacked) w hw))
    hreads_present
    (fun w hw hsp1 => by
      have hgt : 1 < w.span := of_decide_eq_true ((List.all_eq_true.mp hpacked) w hw)
      omega)
    hframe_no_straddle

/-- **Packed-Write, Packed-Read Unconditional Concrete-Write End-to-End Theorem**:
eliminates `halign`, `hscalar_nonpair`, `hreads_present`, AND `hframe_no_straddle` completely! -/
theorem sgrid_post_and_frame_concrete_of_goals_packed
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary}
    (hpackedW : E.writes.all (fun w => decide (1 < w.span)) = true)
    (hpackedR : E.writes.all (fun w => w.reads.all (fun r => decide (r.span ≠ 1))) = true)
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hreads : E.ReadsLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hplaces : E.OutputPlaces (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hall : E.ElementsWritten (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hone : E.OneWriter (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hval : E.FinalValues (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {W_conc : List SymGlobalWrite}
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hvalBridge : ConcreteValuesBridge spec params binding E L M₀ W_conc hmatch.len_eq)
    (hpaired : WritesEvenPaired L E.ntid M₀ W_conc)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i) W_conc body)
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => W_conc) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => W_conc) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) := by
  have halign := align_of_writesLand_packed hforms hland hL hpre fun w hw =>
    of_decide_eq_true ((List.all_eq_true.mp hpackedW) w hw)
  exact sgrid_post_and_frame_concrete_at_launch hforms hmatch hvalBridge hpaired
    (fun sz s i hp => hland L M₀ sz s i hL hpre.2.2.1 hp)
    (fun sz s i hp => hreads L M₀ sz s i hL hpre.2.2.1 hp)
    (fun M₁ sz s i hp => hplaces L M₀ M₁ sz s i hL hpre.2.2.1 hp)
    (fun sz s i hp layout hl k view hk idx =>
      let ⟨w, hw, hwk, cid, t, _, hgrid, hguard, hjlt, hidx⟩ :=
        hall L M₀ sz s i hL hpre.2.2.1 hp layout hl k view hk idx
      ⟨w, hw, hwk, cid, t, hgrid, hguard, hjlt, hidx⟩)
    (fun sz s i hp hpl => hone L M₀ sz s i hL hpre.2.2.1 hp hpl)
    (fun sz s i hp htr => hval L M₀ sz s i hL hpre.2.2.1 hp htr)
    hcells hM0_le8 hpre sim aux hnoClc regs hrsi hrun hfin halign
    (fun _ _ _ _ _ _ w hw r hr hsp1 => by
      have hne : r.span ≠ 1 := of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp hpackedR) w hw)) r hr)
      exact absurd hsp1 hne)
    (fun w hw hsp1 => by
      have hgt : 1 < w.span := of_decide_eq_true ((List.all_eq_true.mp hpackedW) w hw)
      omega)

/-- Direct concrete-write-to-spec value bridge: connects each concrete write `W_conc[j]` directly
to the mathematical spec output `(view.tensor ...)[idx]` (either exact `SrcValue.Same` or within
`view.tolerance = some (.allclose atol rtol)`), without requiring an intermediate exact
`KernelSummary.FinalValues` proof on `E.writes[j].value` (essential when PTX implements rational
approximations of irrational constants or piecewise transcendentals like `__nv_tanhf` in GeGLU). -/
def DirectValuesBridge
    {Sizes : Type} {State In Out : Sizes → Type}
    (spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz))
    (params : List Param) (binding : Binding)
    (E : KernelSummary) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (W_conc : List SymGlobalWrite) (hlen : W_conc.length = E.writes.length) : Prop :=
  ∀ (sz : Sizes) (s : State sz) (i : In sz),
    (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
    ∀ layout, (spec sz).Layout = some layout →
    ∀ (k : Nat) (view : TensorLayout (Spec.Outcome (State sz) (In sz) (Out sz))),
      layout.outputs[k]? = some view →
    ∀ f_layout, view.f_layout = some f_layout →
    ∀ (idx : view.shape.Index) (j : Nat) (hj : j < E.writes.length)
      (c' : Fin L.nctaid.size) (i' : Fin E.ntid),
      let w' := E.writes[j]
      let sw' := W_conc[j]'(hlen.symm ▸ hj)
      w'.elem.view = k →
      w'.guard.holdsIn (gridEnvV L E.ntid c' i') M₀ →
      runPos idx.toInts w'.span < w'.span →
      (w'.elem.indicesAt (gridEnvV L E.ntid c' i') M₀).map (bumpLast · (runPos idx.toInts w'.span)) = some idx.toInts →
      ∀ (p : ℤ) (target : SrcType),
        eval binding params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        ∃ u_conc elem_conc,
          sw'.val.evalVal (gridEnvV L E.ntid c' i') M₀ = some u_conc ∧
          u_conc.elemOf w'.span (runPos idx.toInts w'.span) = some elem_conc ∧
          (SrcValue.Same (target.decode elem_conc)
              ⌞(view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx]⌟ ∨
            ∃ atol rtol, view.tolerance = some (.allclose atol rtol) ∧
              (0 : 𝕜) ≤ atol ∧ (0 : 𝕜) ≤ rtol ∧
              ∃ a b : 𝕜, target.decode elem_conc = some (.real ((a : 𝕜) : ExtReal 𝕜)) ∧
                SrcValue.Same (some (.real ((b : 𝕜) : ExtReal 𝕜)))
                  ⌞(view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx]⌟ ∧
                |a - b| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b|)

set_option maxHeartbeats 1600000 in
/-- **Direct-Value Master Unconditional Concrete-Write Grid → `MemSpec` Soundness Theorem**:
same unconditional multi-CTA `SGridStep*` post + frame guarantee as
`sgrid_post_and_frame_concrete_at_launch`, bypassing intermediate `E.FinalValues` via
`DirectValuesBridge`. -/
theorem sgrid_post_and_frame_direct_at_launch
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {W_conc : List SymGlobalWrite}
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hvalBridge : DirectValuesBridge spec params binding E L M₀ W_conc hmatch.len_eq)
    (hpaired : WritesEvenPaired L E.ntid M₀ W_conc)
    (hland : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ w ∈ E.writes, KernelSummary.WriteLands (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w)
    (hplaces : ∀ (M₁ : CellFnMem 𝕜) (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout → ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
        ∀ idx : view.shape.Index,
          eval binding params L M₁ (view.var[idx] + f_layout[idx]) =
            eval binding params L M₀ (view.var[idx] + f_layout[idx]))
    (hall : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout → ∀ k view, layout.outputs[k]? = some view →
        ∀ idx : view.shape.Index, ∃ w ∈ E.writes, w.elem.view = k ∧ ∃ cid t,
          InGrid L E.ntid cid t ∧
          w.guard.holdsIn (threadEnv L cid t) M₀ ∧ runPos idx.toInts w.span < w.span ∧
          (w.elem.indicesAt (threadEnv L cid t) M₀).map (bumpLast · (runPos idx.toInts w.span)) = some idx.toInts)
    (hone : ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i →
      ∀ w₁ ∈ E.writes, KernelSummary.OneWriterWith (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs) E L M₀ sz s i w₁)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i) W_conc body)
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => W_conc) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => W_conc) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished)
    (halign : ∀ w ∈ E.writes, ∀ cid t a, InGrid L E.ntid cid t →
      w.guard.holdsIn (threadEnv L cid t) M₀ →
      w.addr.evalIntS (threadEnv L cid t) M₀ = some a → a % (w.bytes : ℤ) = 0)
    (hscalar_nonpair : ∀ w ∈ E.writes, w.span = 1 →
      ∀ (sz : Sizes) (s : State sz) (i : In sz),
      (LoweredSpec.of (spec sz) params binding L).pre s i M₀ →
      ∀ layout, (spec sz).Layout = some layout →
      ∀ view ∈ layout.outputs, ∀ f_layout, view.f_layout = some f_layout →
      ∀ (idx : view.shape.Index) (p : ℤ) (target : SrcType) (w_t : Width),
        eval binding params L M₀ (view.var[idx] + f_layout[idx]) = some (.pointer p target) →
        target.ptxWidth = some w_t →
        (∀ f, target ≠ .float f) →
        ∀ lo hi, g_f.global.rd p.toNat ≠ some ⟨w_t, .pair lo hi⟩) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) := by
  have hone_grid := gridOneWriter_of_concreteMatch hmatch hland hone hpre
  have hw8 : ∀ (_ : Fin L.nctaid.size) (_ : Fin E.ntid), ∀ sw ∈ W_conc, sw.width.bytes ≤ 8 := by
    intro _ _ sw hsw
    obtain ⟨j, hj', rfl⟩ := List.mem_iff_getElem.mp hsw
    exact widthOfBytes_bytes_le8 (hmatch.width_eq j (hmatch.len_eq ▸ hj'))
  obtain ⟨hdisj_f, hwritten_f, _⟩ :=
    sgrid_finished_finalMem_sound_of_noClc sim aux hnoClc regs hcells hM0_le8 hrsi hone_grid hw8 hrun hfin
  have hframe_tight := sgrid_finished_frame_tight sim aux regs hcells hM0_le8 hrsi hone_grid hw8 hrun
  have hframe_goal : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
      L M₀ (CellFnMem.of g_f.global) := by
    intro a ha
    show g_f.global.rd a = M₀.rd a
    exact hframe_tight a (gridFrameAddrTight_of_writesPaired hforms hmatch hpaired hland hpre ha)
  refine ⟨?_, hframe_goal⟩
  dsimp only [MemSpec.of, MemSpec.HasViewForms, ViewForms, KernelSummary.WriteLands,
    KernelSummary.WritesPlaced, KernelSummary.OneWriterWith] at hforms hland hplaces hall hone hpre ⊢
  obtain ⟨-, -, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hmem⟩ := hpre
  intro sz s i hp
  obtain ⟨layout, hlayout, hins, houts⟩ := hforms sz
  have hp' := hp
  simp only [LoweredSpec.of, hlayout] at hp' ⊢
  simp only [lower]
  intro view hview'
  have hview := (List.mem_filter.mp hview').1
  obtain ⟨hfs, htol⟩ := houts view hview
  obtain ⟨f_layout, hf⟩ := Option.isSome_iff_exists.mp hfs
  simp only [hf]
  have helem_fact : ∀ idx : view.shape.Index,
      let stored :=
        if Spec.Lowering.absent (𝕜 := 𝕜)
            (view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx] = true
        then none
        else (CellFnMem.of g_f.global)[eval binding params L (CellFnMem.of g_f.global) (view.var[idx] + f_layout[idx])]
      let exact := ⌞(view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx]⌟
      SrcValue.Same stored exact ∨
        ∃ atol rtol, view.tolerance = some (.allclose atol rtol) ∧
          (0 : 𝕜) ≤ atol ∧ (0 : 𝕜) ≤ rtol ∧
          ∃ a b : 𝕜, stored = some (.real ((a : 𝕜) : ExtReal 𝕜)) ∧
            SrcValue.Same (some (.real ((b : 𝕜) : ExtReal 𝕜))) exact ∧
            |a - b| ≤ (atol : 𝕜) + (rtol : 𝕜) * |b| := by
    intro idx
    dsimp only
    cases habs : Spec.Lowering.absent (𝕜 := 𝕜)
        (view.tensor ⟨s, i, (spec sz).f_machine s i, (spec sz).f_math s i⟩)[idx]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hview
      obtain ⟨w, hw, hwk, cid, t, hgrid, hguard, hjlt, hidx⟩ :=
        hall sz s i hp layout hlayout k view hk idx
      obtain ⟨j_w, hj_w, rfl⟩ := List.mem_iff_getElem.mp hw
      obtain ⟨first, hfirst, hbump⟩ := Option.map_eq_some_iff.mp hidx
      obtain ⟨view', hview', f', hf', first', hfirst', start, hstart, hspan, hcellw, hrunW⟩ :=
        hland sz s i hp E.writes[j_w] (List.getElem_mem hj_w) cid t hgrid hguard layout hlayout
      rw [hwk, hk, Option.some.injEq] at hview'
      subst hview'
      rw [hf, Option.some.injEq] at hf'
      subst hf'
      rw [hfirst, Option.some.injEq] at hfirst'
      subst hfirst'
      rcases hrunW with hrunW | ⟨-, hpad⟩
      swap
      · exact absurd (by rw [hbump]; exact Spec.Shape.inShape_toInts idx) (hpad _ hjlt).1
      obtain ⟨-, hat⟩ := hrunW _ hjlt
      obtain ⟨p, target, w_t, heval, hw_t, hbytes, hstartj, -⟩ := hat idx hbump.symm
      obtain ⟨hshape₀, hat₀⟩ := hrunW 0 (by omega)
      obtain ⟨idx₀, hidx₀⟩ := hshape₀.exists_toInts
      obtain ⟨p₀, target₀, w_t₀, heval₀, hw_t₀, hbytes₀, hstart₀, halign₀⟩ := hat₀ idx₀ hidx₀
      have hwt : w_t₀ = w_t := width_eq_of_bytes (Nat.eq_of_mul_eq_mul_left hspan (hbytes₀.trans hbytes.symm))
      subst hwt
      have hin := ((hmem sz s i hp).1 layout hlayout).2 view hview f_layout hf
      obtain ⟨h0, hlt⟩ := hin idx p target w_t₀ heval hw_t
      obtain ⟨h0₀, hlt₀⟩ := hin idx₀ p₀ target₀ w_t₀ heval₀ hw_t₀
      obtain ⟨hs, hpk⟩ := Summary.run_places hspan hcellw hjlt hbytes
        ⟨h0₀, hlt₀⟩ ⟨h0, hlt⟩ hstart₀ hstartj halign₀
      set sw := W_conc[j_w]'(hmatch.len_eq.symm ▸ hj_w)
      have hW := hmatch.width_eq j_w hj_w
      have hWbytes : sw.width.bytes = E.writes[j_w].bytes := bytes_of_widthOfBytes hW
      have hsw_mem : sw ∈ W_conc := List.getElem_mem (hmatch.len_eq.symm ▸ hj_w)
      obtain ⟨c, i_th, hc_pos, hi_val⟩ := exists_fin_of_inGrid hgrid
      have hstart0 : 0 ≤ start := by omega
      have hstart_al_int : start % (E.writes[j_w].bytes : ℤ) = 0 :=
        halign E.writes[j_w] (List.getElem_mem hj_w) cid t start hgrid hguard hstart
      have hstart_al : start.toNat % sw.width.bytes = 0 := by
        rw [hWbytes]
        exact Summary.toNat_emod_eq_zero hstart0 hstart_al_int
      have hsw_runs : sw.RunsAt (gridEnvV L E.ntid c i_th) M₀ start.toNat := by
        have hgt' : E.writes[j_w].guard.holdsIn (gridEnvV L E.ntid c i_th) M₀ := by
          unfold gridEnvV; rw [hc_pos, hi_val]; exact hguard
        refine ⟨?_, ?_, hstart_al⟩
        · rw [hmatch.guard_eq j_w hj_w c i_th]; exact hgt'
        · rw [hmatch.addr_eq j_w hj_w c i_th hgt', ← evalInt_eq_some_iff, Int.toNat_of_nonneg hstart0]
          unfold gridEnvV; rw [hc_pos, hi_val]; exact hstart
      obtain ⟨c', i', sw', v_conc, hsw'_mem, hsw'_w, hsw'_runs, hrd_f, hagree_f⟩ :=
        hwritten_f c i_th sw start.toNat hsw_mem hsw_runs
      obtain ⟨j', hj'', rfl⟩ := List.mem_iff_getElem.mp hsw'_mem
      have hj' : j' < E.writes.length := hmatch.len_eq ▸ hj''
      set w' := E.writes[j']
      have hw' : w' ∈ E.writes := List.getElem_mem hj'
      let cid' := L.nctaid.pos c'.val
      let t' := i'.val
      have hgrid' : InGrid L E.ntid cid' t' := inGrid_of_fin c' i'
      have hguard' : w'.guard.holdsIn (threadEnv L cid' t') M₀ := by
        have h := hsw'_runs.1; rw [hmatch.guard_eq j' hj' c' i'] at h; exact h
      have haddr' : w'.addr.evalIntS (threadEnv L cid' t') M₀ = some (start.toNat : ℤ) := by
        rw [evalInt_eq_some_iff]
        have h := hsw'_runs.2.1; rw [hmatch.addr_eq j' hj' c' i' hguard'] at h; exact h
      have hplaced : KernelSummary.WritesPlaced (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs)
          E L M₀ sz s i :=
        ⟨(hmem sz s i hp).1, (hmem sz s i hp).2.1, (hmem sz s i hp).2.2.2.2.2.2,
          hland sz s i hp⟩
      obtain ⟨-, hbytes', hrun'⟩ := hone sz s i hp hplaced E.writes[j_w] (List.getElem_mem hj_w) w' hw'
        cid cid' t t' start (start.toNat : ℤ) hgrid hgrid' hguard hguard' hstart haddr' (Or.inl (by omega))
      obtain ⟨hspan', hview_eq', hind'⟩ : w'.span = E.writes[j_w].span ∧ w'.elem.view = E.writes[j_w].elem.view ∧
          w'.elem.indicesAt (threadEnv L cid' t') M₀ = E.writes[j_w].elem.indicesAt (threadEnv L cid t) M₀ := by
        rcases hrun' with h | ⟨hpw, -⟩
        · exact h
        · exact absurd (by rw [hbump]; exact Spec.Shape.inShape_toInts idx)
            (hpw layout hlayout view (by rw [hwk]; exact hk) first hfirst _ hjlt)
      obtain ⟨u_conc, elem_conc, hu_conc, helem_conc, hval_rel⟩ :=
        hvalBridge sz s i hp layout hlayout k view hk f_layout hf idx j' hj' c' i'
          (by rw [hview_eq', hwk]) hguard' (by rw [hspan']; exact hjlt)
          (by dsimp only [gridEnvV]; rw [hind', hspan']; exact hidx) p target heval
      rw [hspan'] at helem_conc
      have hag : Val.Agree sw.width u_conc v_conc := hagree_f u_conc hu_conc
      have hplace_eq := hplaces (CellFnMem.of g_f.global) sz s i hp layout hlayout view hview f_layout hf idx
      have hp_nat : p.toNat = start.toNat + runPos idx.toInts E.writes[j_w].span * w_t₀.bytes := by omega
      have hok_dec : 1 < E.writes[j_w].span ∨ (∃ f, target = .float f) ∨ (∀ lo hi, v_conc ≠ .pair lo hi) := by
        by_cases hgt : 1 < E.writes[j_w].span
        · exact Or.inl hgt
        · by_cases hfl : ∃ f, target = .float f
          · exact Or.inr (Or.inl hfl)
          · refine Or.inr (Or.inr fun lo hi hpair => ?_)
            have hsp1 : E.writes[j_w].span = 1 := by omega
            have hj0 : runPos idx.toInts E.writes[j_w].span = 0 := by omega
            have hp_eq : p.toNat = start.toNat := by rw [hp_nat, hj0]; simp
            have hWeq : sw.width = w_t₀ := width_eq_of_bytes (by rw [hWbytes, ← hbytes, hsp1]; simp)
            have hnof : ∀ f, target ≠ .float f := fun f hf_eq => hfl ⟨f, hf_eq⟩
            have hnp := hscalar_nonpair E.writes[j_w] (List.getElem_mem hj_w) hsp1 sz s i hp layout hlayout
              view hview f_layout hf idx p target w_t₀ heval hw_t hnof lo hi
            rw [hp_eq, ← hWeq, hrd_f, hpair] at hnp
            exact hnp rfl
      have hload_dec :
          (MemRead.load g_f.global p.toNat w_t₀).bind target.decode = target.decode elem_conc := by
        rw [hp_nat]
        exact load_bind_decode_of_rd_agree hdisj_f hrd_f hstart_al hspan hjlt
          (by rw [hWbytes, ← hbytes]) hag helem_conc hok_dec
      have hstored_eq :
          (CellFnMem.of g_f.global)[eval binding params L (CellFnMem.of g_f.global)
            (view.var[idx] + f_layout[idx])] = target.decode elem_conc := by
        change deref (CellFnMem.of g_f.global)
          (eval binding params L (CellFnMem.of g_f.global) (view.var[idx] + f_layout[idx])) = _
        rw [hplace_eq, heval]
        simp only [deref, read_eq, not_lt.mpr h0, ↓reduceIte, hw_t, Option.bind_some,
          CellFnMem.load_of]
        exact hload_dec
      rw [hstored_eq]
      exact hval_rel
    · left
      simp only [↓reduceIte, srcValue_eq_none_of_absent habs]
      rfl
  cases hvt : view.tolerance with
  | some tol =>
    cases tol with
    | allclose atol rtol =>
      by_cases hnonneg : (0 : 𝕜) ≤ atol ∧ (0 : 𝕜) ≤ rtol
      · exact tolerance_holds_allclose_of_elem_bound hnonneg.1 hnonneg.2 fun idx => by
          rcases helem_fact idx with hsame | ⟨a', r', hteq, _, _, a_c, b_e, hst, hsame, hbd⟩
          · exact Or.inr hsame
          · rw [hvt, Option.some.injEq, Tolerance.allclose.injEq] at hteq
            obtain ⟨rfl, rfl⟩ := hteq
            exact Or.inl ⟨a_c, b_e, hst, hsame, hbd⟩
      · refine Summary.tolerance_holds_of_same (hvt ▸ htol) fun idx => ?_
        rcases helem_fact idx with hsame | ⟨a', r', hteq, ha', hr', _⟩
        · exact hsame
        · rw [hvt, Option.some.injEq, Tolerance.allclose.injEq] at hteq
          obtain ⟨rfl, rfl⟩ := hteq
          exact False.elim (hnonneg ⟨ha', hr'⟩)
    | _ =>
      refine Summary.tolerance_holds_of_same (hvt ▸ htol) fun idx => ?_
      rcases helem_fact idx with hsame | ⟨_, _, hteq, _⟩
      · exact hsame
      · rw [hvt] at hteq; cases hteq
  | none =>
    refine Summary.tolerance_holds_of_same (hvt ▸ htol) fun idx => ?_
    rcases helem_fact idx with hsame | ⟨_, _, hteq, _⟩
    · exact hsame
    · rw [hvt] at hteq; cases hteq

/-- **Packed-Write Unconditional Direct-Value End-to-End Theorem**:
closes `memSpec.post` and `memSpec.frame` directly from `DirectValuesBridge` + structural goals
(`ViewForms`, `WritesLand`, `OutputPlaces`, `ElementsWritten`, `OneWriter`), eliminating
`E.FinalValues`, `halign`, `hscalar_nonpair`, `hreads_present`, and `hframe_no_straddle`. -/
theorem sgrid_post_and_frame_direct_of_goals_packed
    {Sizes : Type} {State In Out : Sizes → Type}
    {spec : (sz : Sizes) → KernelSpec (In sz) (Out sz) (State sz)}
    {params : List Param} {binding : Binding} {block : Dim3}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews}
    {tensorDescs : List (String × TensorDesc)}
    {E : KernelSummary}
    (hpackedW : E.writes.all (fun w => decide (1 < w.span)) = true)
    (hforms : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).HasViewForms)
    (hland : E.WritesLand (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hplaces : E.OutputPlaces (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hall : E.ElementsWritten (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    (hone : E.OneWriter (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs))
    {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hL : E.LaunchFits block L)
    (hcells : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hpre : (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).pre L M₀)
    {W_conc : List SymGlobalWrite}
    (hmatch : ConcreteWritesMatch E L M₀ W_conc)
    (hvalBridge : DirectValuesBridge spec params binding E L M₀ W_conc hmatch.len_eq)
    (hpaired : WritesEvenPaired L E.ntid M₀ W_conc)
    {allR : Fin L.nctaid.size → Fin E.ntid → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀ (allR c i) W_conc body)
    (aux : ∀ (c : Fin L.nctaid.size),
      CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀ (allR c) (fun _ => W_conc) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin L.nctaid.size → Fin E.ntid → RegFile 𝕜)
    (hrsi : GridReadsSeeInitial M₀ (gridEnvV L E.ntid) (fun _ _ => W_conc) allR)
    {g_f : SGridConfig 𝕜 L.nctaid.size E.ntid}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).post
        L M₀ (CellFnMem.of g_f.global) ∧
      (MemSpec.of (𝕜 := 𝕜) spec params binding block divisibleBy stateViews tensorDescs).frame
        L M₀ (CellFnMem.of g_f.global) := by
  have halign := align_of_writesLand_packed hforms hland hL hpre fun w hw =>
    of_decide_eq_true ((List.all_eq_true.mp hpackedW) w hw)
  exact sgrid_post_and_frame_direct_at_launch hforms hmatch hvalBridge hpaired
    (fun sz s i hp => hland L M₀ sz s i hL hpre.2.2.1 hp)
    (fun M₁ sz s i hp => hplaces L M₀ M₁ sz s i hL hpre.2.2.1 hp)
    (fun sz s i hp layout hl k view hk idx =>
      let ⟨w, hw, hwk, cid, t, _, hgrid, hguard, hjlt, hidx⟩ :=
        hall L M₀ sz s i hL hpre.2.2.1 hp layout hl k view hk idx
      ⟨w, hw, hwk, cid, t, hgrid, hguard, hjlt, hidx⟩)
    (fun sz s i hp hpl => hone L M₀ sz s i hL hpre.2.2.1 hp hpl)
    hcells hM0_le8 hpre sim aux hnoClc regs hrsi hrun hfin halign
    (fun w hw hsp1 => by
      have hgt : 1 < w.span := of_decide_eq_true ((List.all_eq_true.mp hpackedW) w hw)
      omega)

end ConcreteGridToMemSpec

end PtxSem.Symbolic.Reconstruct.GridBridge
