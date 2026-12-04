import PtxSem.Symbolic.MetaTheory.GridSoundVal
import Reconstruct.StructuralCert
import Reconstruct.PureCert
import Reconstruct.GridBridge

/-!
# General Concrete PTX Global-Memory Footprint & Frame Certifier (`Reconstruct.FootprintCert`)

Bridges concrete compiled PTX (`stmt_of% ptx`, `PtxSem.Semantics.SGridStep*`) directly to
`Spec.Lowering.MemSpec.frame` and concrete TMA / global-memory read/write footprint bounds for
multi-CTA, multi-warp GPU kernels with **loops (`Stmt.doWhile`)**, **asynchronous TMA loads/stores
(`cp.async.bulk.tensor` G2S/S2G/reduceAdd)**, **mbarriers**, **barriers**, **`shfl`/`elect`**,
**`wgmma`**, and **`tcgen05`** — with **zero `sorryAx`**, **zero `Check`**, **zero SMT/cvc5**, and
**zero `native_decide`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PtxSem.Symbolic.Reconstruct.FootprintCert

open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.GridBridge
open Spec Spec.Lowering Frontend

/-! ## 1. Tight Global-Memory & TMA Frame Preservation -/

section MemFrame
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- `Mem.clear` preserves `m.rd a` whenever `[b, b + n)` is disjoint from `[a, a + 8)`. -/
theorem Mem.rd_clear_frame {m : Mem 𝕜} (hm8 : m.CellsLe8) {a b n : Nat}
    (hfar : b + n ≤ a ∨ a + 8 ≤ b) :
    (m.clear b n).rd a = m.rd a := by
  rw [Mem.rd_clear hm8]
  cases hrd : m.rd a with
  | none => rfl
  | some c =>
    dsimp only
    have hc8 := hm8 a c hrd
    have hnov : Mem.overlaps a c.w b n = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Mem.overlaps_iff] at h; omega
    simp [hnov]

/-- Tight frame invariant at a target global address `a` with respect to an allowed write set
`AllowWrite`: preserves `g.rd a = M₀.rd a` whenever every allowed write is disjoint from `[a, a + 8)`
and either cannot split a doubled cell onto `a` (`a ≠ b + w.bytes`) or `g` holds no `.pair` cell
strictly straddling the boundary `b + w.bytes`. -/
structure FrameMemInv (M₀ : Mem 𝕜) (AllowWrite : Addr → Width → Prop) (a : Addr) (g : Mem 𝕜) : Prop where
  le8 : g.CellsLe8
  far : ∀ b w, AllowWrite b w → b + w.bytes ≤ a ∨ a + 8 ≤ b
  no_split : ∀ b w, AllowWrite b w →
    ∀ d, w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 →
      a ≠ b + w.bytes ∨
      (∀ base d' lo hi, base ≤ b → b + w.bytes < base + d'.bytes → g.rd base ≠ some ⟨d', .pair lo hi⟩)
  rd_eq : g.rd a = M₀.rd a

private theorem rd_store_eq_of_noSplit {m : Mem 𝕜} (hm8 : m.CellsLe8) {a b : Nat} {w : Width} {v : Val 𝕜}
    (hal : b % w.bytes = 0)
    (hfar : b + w.bytes ≤ a ∨ a + 8 ≤ b)
    (hno : ∀ d, w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 →
      a ≠ b + w.bytes ∨
      (∀ base d' lo hi, base ≤ b → b + w.bytes < base + d'.bytes → m.rd base ≠ some ⟨d', .pair lo hi⟩)) :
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
              have hmod_cases : b % d'.bytes = 0 ∨ b % d'.bytes = w.bytes := by
                have hlt : b % d'.bytes < 2 * w.bytes := hdb ▸ Nat.mod_lt b (by omega)
                have hdvd : w.bytes ∣ d'.bytes := ⟨2, by omega⟩
                have hdiv : (b % d'.bytes) % w.bytes = 0 := by
                  rw [Nat.mod_mod_of_dvd b hdvd]; exact hal
                have hq := Nat.div_add_mod (b % d'.bytes) w.bytes
                match hqv : b % d'.bytes / w.bytes with
                | 0 => left; rw [hqv] at hq; omega
                | 1 => right; rw [hqv] at hq; omega
                | k + 2 =>
                  exfalso; rw [hqv] at hq
                  change w.bytes * (k + 2) + b % d'.bytes % w.bytes = b % d'.bytes at hq
                  have : 2 * w.bytes ≤ w.bytes * (k + 2) := by
                    calc 2 * w.bytes = w.bytes * 2 := Nat.mul_comm 2 w.bytes
                      _ ≤ w.bytes * (k + 2) := Nat.mul_le_mul_left _ (by omega)
                  omega
              have hne1 : base ≠ a := by
                rcases hmod_cases with hm0 | hmw
                · have : base = b := by simp [base, hm0]
                  rw [this]; exact hba
                · have hble : w.bytes ≤ b := by
                    by_contra hlt
                    have hlt_d : b < d'.bytes := by omega
                    rw [Nat.mod_eq_of_lt hlt_d] at hmw; omega
                  have : base = b - w.bytes := by simp [base, hmw]
                  rw [this]; omega
              have hne2 : base + w.bytes ≠ a := by
                rcases hmod_cases with hm0 | hmw
                · have hbeq : base = b := by simp [base, hm0]
                  rw [hbeq]
                  rcases hno d' hd hd'8 hm0 with hne | hnp
                  · exact hne.symm
                  · exfalso
                    exact hnp b d' lo hi (le_refl b) (by omega) (hbeq ▸ hbase)
                · have hble : w.bytes ≤ b := by
                    by_contra hlt
                    have hlt_d : b < d'.bytes := by omega
                    rw [Nat.mod_eq_of_lt hlt_d] at hmw; omega
                  have : base + w.bytes = b := by simp [base, hmw]; omega
                  rw [this]; exact hba
              rw [Mem.rd_wr_ne _ _ hne2, Mem.rd_wr_ne _ _ hne1]
            · simp only [hdeq, ↓reduceIte]
  rw [hsp]
  cases hrd : m.rd a with
  | none => rfl
  | some c =>
    dsimp only
    have hc8 := hm8 a c hrd
    have hnov : Mem.overlaps a c.w b w.bytes = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Mem.overlaps_iff] at h; omega
    simp [hnov]

private theorem rd_splitPair_pair_straddle {m : Mem 𝕜} {b base b₀ : Nat} {w w₀ d' : Width} {lo hi : Val 𝕜}
    (hbase : base ≤ b₀) (hlt : b₀ + w₀.bytes < base + d'.bytes)
    (hno : ∀ p d lo' hi', p ≤ b₀ → b₀ + w₀.bytes < p + d.bytes → m.rd p ≠ some ⟨d, .pair lo' hi'⟩)
    (hrd : (m.splitPair b w).rd base = some ⟨d', .pair lo hi⟩) : False := by
  unfold Mem.splitPair at hrd
  cases hd : w.double? with
  | none => rw [hd] at hrd; exact hno base d' lo hi hbase hlt hrd
  | some dsp =>
    rw [hd] at hrd; dsimp only at hrd
    set bsp := b - b % dsp.bytes
    cases hbsp : m.rd bsp with
    | none => rw [hbsp] at hrd; exact hno base d' lo hi hbase hlt hrd
    | some c0 =>
      rw [hbsp] at hrd
      cases c0 with
      | mk d0 val =>
        cases val with
        | int _ | num _ _ => exact hno base d' lo hi hbase hlt hrd
        | pair lo0 hi0 =>
          by_cases hdeq : d0 = dsp
          · subst hdeq; simp only [↓reduceIte] at hrd
            have hdb : d0.bytes = 2 * w.bytes := by
              cases w <;> cases d0 <;> simp_all [Width.double?, Width.bytes]
            by_cases h2 : base = bsp + w.bytes
            · subst h2
              rw [Mem.rd_wr_eq] at hrd
              injection hrd with hc; injection hc with hwEq
              subst hwEq
              exact hno bsp d0 lo0 hi0 (by omega) (by omega) hbsp
            · rw [Mem.rd_wr_ne _ _ (Ne.symm h2)] at hrd
              by_cases h1 : base = bsp
              · subst h1
                rw [Mem.rd_wr_eq] at hrd
                injection hrd with hc; injection hc with hwEq
                subst hwEq
                exact hno bsp d0 lo0 hi0 (by omega) (by omega) hbsp
              · rw [Mem.rd_wr_ne _ _ (Ne.symm h1)] at hrd
                exact hno base d' lo hi hbase hlt hrd
          · simp only [hdeq, ↓reduceIte] at hrd
            exact hno base d' lo hi hbase hlt hrd

theorem FrameMemInv.store {M₀ g : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a b : Addr} {w : Width}
    {v : Val 𝕜} (hinv : FrameMemInv M₀ AllowWrite a g)
    (hb : AllowWrite b w) (hw8 : w.bytes ≤ 8) (hal : b % w.bytes = 0) :
    FrameMemInv M₀ AllowWrite a (g.store b w v) where
  le8 := Mem.store_cellsLe8 hinv.le8 b hw8 v
  far := hinv.far
  no_split := by
    intro b₀ w₀ hb₀ d₀ hd₀ hd₀8 hal₀
    by_cases ha_eq : a = b₀ + w₀.bytes
    · rcases hinv.no_split b₀ w₀ hb₀ d₀ hd₀ hd₀8 hal₀ with hne | hno
      · exact Or.inl hne
      · right
        intro base d' lo hi hbase hlt hrd
        unfold Mem.store at hrd
        by_cases hbb : base = b
        · have hfar := hinv.far b w hb
          subst hbb
          rw [Mem.rd_wr_eq] at hrd
          injection hrd with hc; injection hc with hwEq
          subst hwEq
          have hw₀pos := w₀.bytes_pos
          dsimp only [Addr] at hbase hlt ha_eq hfar
          omega
        · rw [Mem.rd_wr_ne _ _ (Ne.symm hbb)] at hrd
          rw [Mem.rd_clear (Mem.splitPair_cellsLe8 hinv.le8 b w)] at hrd
          cases hsp : (g.splitPair b w).rd base with
          | none => simp [hsp] at hrd
          | some c =>
            rw [hsp] at hrd; dsimp only at hrd
            by_cases hov : Mem.overlaps base c.w b w.bytes = true
            · simp [hov] at hrd
            · simp [hov] at hrd
              rw [hrd] at hsp
              exact rd_splitPair_pair_straddle hbase hlt hno hsp
    · exact Or.inl ha_eq
  rd_eq := by
    rw [rd_store_eq_of_noSplit hinv.le8 hal (hinv.far b w hb) (hinv.no_split b w hb), hinv.rd_eq]

theorem FrameMemInv.clear {M₀ g : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a b : Addr} {w : Width}
    (hinv : FrameMemInv M₀ AllowWrite a g) (hb : AllowWrite b w) :
    FrameMemInv M₀ AllowWrite a (g.clear b w.bytes) where
  le8 := Mem.clear_cellsLe8 hinv.le8 b w.bytes
  far := hinv.far
  no_split := by
    intro b₀ w₀ hb₀ d₀ hd₀ hd₀8 hal₀
    rcases hinv.no_split b₀ w₀ hb₀ d₀ hd₀ hd₀8 hal₀ with hne | hno
    · exact Or.inl hne
    · right
      intro base d' lo hi hbase hlt hrd
      rw [Mem.rd_clear hinv.le8] at hrd
      cases hg : g.rd base with
      | none => simp [hg] at hrd
      | some c =>
        rw [hg] at hrd; dsimp only at hrd
        by_cases hov : Mem.overlaps base c.w b w.bytes = true
        · simp [hov] at hrd
        · simp [hov] at hrd
          rw [hrd] at hg
          exact hno base d' lo hi hbase hlt hg
  rd_eq := by
    rw [Mem.rd_clear_frame hinv.le8 (hinv.far b w hb), hinv.rd_eq]

/-- `(m.place xs src i).1` does not depend on the shared-memory address `src`. -/
theorem TensorMap.place_fst_eq (m : TensorMap) (xs : List Int) (src₁ src₂ : Addr) (i : Nat) :
    (m.place xs src₁ i).1 = (m.place xs src₂ i).1 := rfl

/-- `TensorMap.store` preserves `FrameMemInv` whenever every in-bounds box element is in `AllowWrite`. -/
theorem FrameMemInv.tmaStore {M₀ g sm : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a src : Addr}
    {m : TensorMap} {xs : List Int}
    (hinv : FrameMemInv M₀ AllowWrite a g)
    (hw8 : m.elem.bytes ≤ 8)
    (hall : ∀ i < m.boxElems, ∀ b, (m.place xs 0 i).1 = some b → AllowWrite b m.elem ∧ b % m.elem.bytes = 0) :
    FrameMemInv M₀ AllowWrite a (m.store xs src sm g) := by
  unfold TensorMap.store
  suffices ∀ (is : List Nat) (g0 : Mem 𝕜),
      (∀ i ∈ is, i < m.boxElems) →
      FrameMemInv M₀ AllowWrite a g0 →
      FrameMemInv M₀ AllowWrite a (is.foldl (fun g i =>
        let (ga, sa) := m.place xs src i
        match ga with
        | some b =>
          match sm.load sa m.elem with
          | some v => g.store b m.elem v
          | none => g.clear b m.elem.bytes
        | none => g) g0) by
    exact this (List.range m.boxElems) g (fun i hi => List.mem_range.mp hi) hinv
  intro is
  induction is with
  | nil => intro g0 _ h0; exact h0
  | cons i rest ih =>
    intro g0 hmem h0
    simp only [List.foldl_cons]
    apply ih _ (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
    have hi : i < m.boxElems := hmem i List.mem_cons_self
    cases hpl : (m.place xs src i).1 with
    | none => simp [hpl]; exact h0
    | some b =>
      simp only [hpl]
      have ⟨hallow, hal⟩ := hall i hi b (by rw [TensorMap.place_fst_eq m xs 0 src i]; exact hpl)
      cases sm.load (m.place xs src i).2 m.elem with
      | some v => exact h0.store hallow hw8 hal
      | none => exact h0.clear hallow

/-- `TensorMap.reduceAdd` preserves `FrameMemInv` whenever every in-bounds box element is in `AllowWrite`. -/
theorem FrameMemInv.tmaReduceAdd {M₀ g sm : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a src : Addr}
    {m : TensorMap} {xs : List Int}
    (hinv : FrameMemInv M₀ AllowWrite a g)
    (hw8 : m.elem.bytes ≤ 8)
    (hall : ∀ i < m.boxElems, ∀ b, (m.place xs 0 i).1 = some b → AllowWrite b m.elem ∧ b % m.elem.bytes = 0) :
    FrameMemInv M₀ AllowWrite a (m.reduceAdd xs src sm g) := by
  unfold TensorMap.reduceAdd
  suffices ∀ (is : List Nat) (g0 : Mem 𝕜),
      (∀ i ∈ is, i < m.boxElems) →
      FrameMemInv M₀ AllowWrite a g0 →
      FrameMemInv M₀ AllowWrite a (is.foldl (fun g i =>
        let (ga, sa) := m.place xs src i
        match ga with
        | some b =>
          let sum : Option (Val 𝕜) := match g.load b m.elem, sm.load sa m.elem with
            | some (.int x), some (.int y) => some (.int ((x + y) % 2 ^ m.elem.bits))
            | some (.num f x), some (.num f' y) => if f = f' then (FP.add x y).map (.num f) else none
            | _, _ => none
          match sum with
          | some v => g.store b m.elem v
          | none => g.clear b m.elem.bytes
        | none => g) g0) by
    exact this (List.range m.boxElems) g (fun i hi => List.mem_range.mp hi) hinv
  intro is
  induction is with
  | nil => intro g0 _ h0; exact h0
  | cons i rest ih =>
    intro g0 hmem h0
    simp only [List.foldl_cons]
    apply ih _ (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
    have hi : i < m.boxElems := hmem i List.mem_cons_self
    cases hpl : (m.place xs src i).1 with
    | none => simp [hpl]; exact h0
    | some b =>
      simp only [hpl]
      have ⟨hallow, hal⟩ := hall i hi b (by rw [TensorMap.place_fst_eq m xs 0 src i]; exact hpl)
      split
      · exact h0.store hallow hw8 hal
      · exact h0.clear hallow

/-- `FrameMemInv` is preserved by `cp.reduce.async.bulk` (`AsyncOp.bulkReduce`). -/
theorem FrameMemInv.bulkReduce {M₀ : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a : Addr}
    {op : AtomOp} {t : ITy} {dst src : Addr} {size : Nat} {sm g g' : Mem 𝕜}
    (hinv : FrameMemInv M₀ AllowWrite a g)
    (hw8 : t.width.bytes ≤ 8) (hal : dst % t.width.bytes = 0)
    (hall : ∀ i < size / t.width.bytes, AllowWrite (dst + i * t.width.bytes) t.width)
    (hfold : (List.range (size / t.width.bytes)).foldlM (init := g) (fun g i => do
        pure (g.store (dst + i * t.width.bytes) t.width
          (← atomNew op t.atomTy (← g.load (dst + i * t.width.bytes) t.width)
            (← sm.load (src + i * t.width.bytes) t.width) none))) = some g') :
    FrameMemInv M₀ AllowWrite a g' := by
  suffices ∀ (is : List Nat) (g0 g1 : Mem 𝕜),
      (∀ i ∈ is, i < size / t.width.bytes) →
      FrameMemInv M₀ AllowWrite a g0 →
      is.foldlM (init := g0) (fun g i => do
        pure (g.store (dst + i * t.width.bytes) t.width
          (← atomNew op t.atomTy (← g.load (dst + i * t.width.bytes) t.width)
            (← sm.load (src + i * t.width.bytes) t.width) none))) = some g1 →
      FrameMemInv M₀ AllowWrite a g1 by
    exact this (List.range (size / t.width.bytes)) g g' (fun i hi => List.mem_range.mp hi) hinv hfold
  intro is
  induction is with
  | nil =>
    intro g0 g1 _ h0 hf
    simp only [List.foldlM_nil, pure, Option.pure_def, Option.some.injEq] at hf
    subst hf; exact h0
  | cons i rest ih =>
    intro g0 g1 hmem h0 hf
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
    obtain ⟨g2, hstep, hrest⟩ := hf
    simp only [Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hstep
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hstep
    have hi : i < size / t.width.bytes := hmem i List.mem_cons_self
    have hali : (dst + i * t.width.bytes) % t.width.bytes = 0 := by
      rw [Nat.add_mul_mod_self_right]; exact hal
    exact ih _ g1 (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
      (h0.store (hall i hi) hw8 hali) hrest

/-- Exact 2D coordinate and global-address characterization of `TensorMap.place`. -/
theorem TensorMap.place_fst_eq_2d {m : TensorMap} {d0 d1 s1 b0 b1 : Nat} {x0 x1 : Int}
    {src : Addr} {i : Nat} {a : Addr}
    (hdims : m.dims = [d0, d1]) (hstr : m.strides = [s1]) (hbox : m.box = [b0, b1])
    (hpl : (m.place [x0, x1] src i).1 = some a) :
    0 ≤ x0 + (i % b0 : Nat) ∧ x0 + (i % b0 : Nat) < d0 ∧
    0 ≤ x1 + (i / b0 % b1 : Nat) ∧ x1 + (i / b0 % b1 : Nat) < d1 ∧
    a = m.base + (x0 + (i % b0 : Nat)).toNat * m.elem.bytes +
        (x1 + (i / b0 % b1 : Nat)).toNat * s1 := by
  simp only [TensorMap.place, TensorMap.unflatten, TensorMap.gaddr?, hdims, hstr, hbox,
    List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.headD_cons, List.drop_succ_cons, List.drop_zero, zero_add] at hpl
  split_ifs at hpl with hcond
  injection hpl with ha
  exact ⟨hcond.2.1.1, hcond.2.1.2, hcond.2.2.1, hcond.2.2.2, ha.symm⟩

/-- Exact 3D coordinate and global-address characterization of `TensorMap.place`. -/
theorem TensorMap.place_fst_eq_3d {m : TensorMap} {d0 d1 d2 s1 s2 b0 b1 b2 : Nat} {x0 x1 x2 : Int}
    {src : Addr} {i : Nat} {a : Addr}
    (hdims : m.dims = [d0, d1, d2]) (hstr : m.strides = [s1, s2]) (hbox : m.box = [b0, b1, b2])
    (hpl : (m.place [x0, x1, x2] src i).1 = some a) :
    0 ≤ x0 + (i % b0 : Nat) ∧ x0 + (i % b0 : Nat) < d0 ∧
    0 ≤ x1 + (i / b0 % b1 : Nat) ∧ x1 + (i / b0 % b1 : Nat) < d1 ∧
    0 ≤ x2 + (i / b0 / b1 % b2 : Nat) ∧ x2 + (i / b0 / b1 % b2 : Nat) < d2 ∧
    a = m.base + (x0 + (i % b0 : Nat)).toNat * m.elem.bytes +
        ((x1 + (i / b0 % b1 : Nat)).toNat * s1 +
         (x2 + (i / b0 / b1 % b2 : Nat)).toNat * s2) := by
  simp only [TensorMap.place, TensorMap.unflatten, TensorMap.gaddr?, hdims, hstr, hbox,
    List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.headD_cons, List.drop_succ_cons, List.drop_zero, zero_add] at hpl
  split_ifs at hpl with hcond
  injection hpl with ha
  rcases hcond with ⟨_, ⟨h0l, h0h⟩, ⟨h1l, h1h⟩, ⟨h2l, h2h⟩⟩
  exact ⟨h0l, h0h, h1l, h1h, h2l, h2h, ha.symm⟩

/-- Exact 4D coordinate and global-address characterization of `TensorMap.place`. -/
theorem TensorMap.place_fst_eq_4d {m : TensorMap} {d0 d1 d2 d3 s1 s2 s3 b0 b1 b2 b3 : Nat}
    {x0 x1 x2 x3 : Int} {src : Addr} {i : Nat} {a : Addr}
    (hdims : m.dims = [d0, d1, d2, d3]) (hstr : m.strides = [s1, s2, s3])
    (hbox : m.box = [b0, b1, b2, b3])
    (hpl : (m.place [x0, x1, x2, x3] src i).1 = some a) :
    0 ≤ x0 + (i % b0 : Nat) ∧ x0 + (i % b0 : Nat) < d0 ∧
    0 ≤ x1 + (i / b0 % b1 : Nat) ∧ x1 + (i / b0 % b1 : Nat) < d1 ∧
    0 ≤ x2 + (i / b0 / b1 % b2 : Nat) ∧ x2 + (i / b0 / b1 % b2 : Nat) < d2 ∧
    0 ≤ x3 + (i / b0 / b1 / b2 % b3 : Nat) ∧ x3 + (i / b0 / b1 / b2 % b3 : Nat) < d3 ∧
    a = m.base + (x0 + (i % b0 : Nat)).toNat * m.elem.bytes +
        ((x1 + (i / b0 % b1 : Nat)).toNat * s1 +
         (x2 + (i / b0 / b1 % b2 : Nat)).toNat * s2 +
         (x3 + (i / b0 / b1 / b2 % b3 : Nat)).toNat * s3) := by
  simp only [TensorMap.place, TensorMap.unflatten, TensorMap.gaddr?, hdims, hstr, hbox,
    List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.headD_cons, List.drop_succ_cons, List.drop_zero, zero_add] at hpl
  split_ifs at hpl with hcond
  injection hpl with ha
  rcases hcond with ⟨_, ⟨h0l, h0h⟩, ⟨h1l, h1h⟩, ⟨h2l, h2h⟩, ⟨h3l, h3h⟩⟩
  exact ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, ha.symm⟩

end MemFrame

/-! ## 2. Operational Frame Lemmas for `AsyncOp`, `exec`, `execWarp`, `pairEarly`, `performClc` -/

section OpFrame
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Predicate characterizing when an in-flight `AsyncOp` respects the global write/read footprint
and only writes thread registers belonging to `asyncDsts`. -/
def AsyncOpAllowed (AllowWrite AllowRead : Addr → Width → Prop)
    (asyncDsts : List (Ty × Nat)) : AsyncOp → Prop
  | .tensorStore m xs _ _ _ _ =>
      m.elem.bytes ≤ 8 ∧
      ∀ i < m.boxElems, ∀ b, (m.place xs 0 i).1 = some b → AllowWrite b m.elem ∧ b % m.elem.bytes = 0
  | .tensorLoad m xs _ _ gather4 =>
      if gather4 then
        ∀ i < m.gather4Elems, ∀ b, (m.placeGather4 xs 0 i).1 = some b → AllowRead b m.elem
      else
        ∀ i < m.boxElems, ∀ b, (m.place xs 0 i).1 = some b → AllowRead b m.elem
  | .bulkReduce _ t dst _ size _ _ =>
      t.width.bytes ≤ 8 ∧ dst % t.width.bytes = 0 ∧
      ∀ i < size / t.width.bytes, AllowWrite (dst + i * t.width.bytes) t.width
  | .bulkStore .. => False
  | .bulkCopy .. | .asyncCopy .. => True
  | .tcLd _ _ _ _ ds _ => ∀ r ∈ ds, (B32, r) ∈ asyncDsts
  | .wgmma _ _ spec _ => ∀ r ∈ spec.d, (B32, r) ∈ asyncDsts
  | .tcMma .. | .tcCp .. | .clcCancel .. | .smemCopy ..
  | .cpAsyncArrive .. | .tcCommit .. | .tcSt .. => True

/-- Instructions that neither write global memory nor enqueue global-touching async ops.
(Pure synchronous `.ld`/`.ldv` instructions never modify `sh.global` or `sh.inflight`, and their
destination registers are havoced by `fpStepInstr`.) -/
def isFootprintNonGlobal : Instr → Bool
  | .st .global .. | .st .generic .. | .stv .global .. | .stv .generic ..
  | .atom .global .. | .atom .generic ..
  | .stBulk .. | .tmaLoad .. | .tmaStore ..
  | .bulkStore .. | .bulkReduce .. => false
  | _ => true

theorem mayWriteGlobal_of_isFootprintNonGlobal {i : Instr}
    (h : isFootprintNonGlobal i = true) : i.mayWriteGlobal = false := by
  cases i with
  | st sp _ _ _ _ => cases sp <;> simp_all [isFootprintNonGlobal, Instr.mayWriteGlobal]
  | stv sp _ _ _ _ => cases sp <;> simp_all [isFootprintNonGlobal, Instr.mayWriteGlobal]
  | atom sp _ _ _ _ _ _ => cases sp <;> simp_all [isFootprintNonGlobal, Instr.mayWriteGlobal]
  | _ => simp_all [isFootprintNonGlobal, Instr.mayWriteGlobal]

/-- Collect all `(B32, r)` destination registers written by `.tcLd` or `.wgmma` in a `Stmt`. -/
def stmtAsyncDsts : Stmt → List (Ty × Nat)
  | .skip => []
  | .instr g => match g.instr with
    | .tcLd _ ds .. => ds.map fun r => (B32, r.idx)
    | .wgmma _ _ ds .. => ds.map fun r => (B32, r.idx)
    | _ => []
  | .seq a b => stmtAsyncDsts a ++ stmtAsyncDsts b
  | .ite _ a b => stmtAsyncDsts a ++ stmtAsyncDsts b
  | .doWhile a _ => stmtAsyncDsts a

theorem stmtAsyncDsts_all_b32 : ∀ s p, p ∈ stmtAsyncDsts s → p.1 = B32
  | .skip, _, h => by simp [stmtAsyncDsts] at h
  | .instr g, p, h => by
    unfold stmtAsyncDsts at h
    cases hi : g.instr <;> simp [hi] at h
    · rcases h with ⟨r, _, rfl⟩; rfl
    · rcases h with ⟨r, _, rfl⟩; rfl
  | .seq a b, p, h => by
    simp only [stmtAsyncDsts, List.mem_append] at h
    rcases h with h | h
    · exact stmtAsyncDsts_all_b32 a p h
    · exact stmtAsyncDsts_all_b32 b p h
  | .ite _ a b, p, h => by
    simp only [stmtAsyncDsts, List.mem_append] at h
    rcases h with h | h
    · exact stmtAsyncDsts_all_b32 a p h
    · exact stmtAsyncDsts_all_b32 b p h
  | .doWhile a _, p, h => stmtAsyncDsts_all_b32 a p h

/-- Collect all registers written by any instruction inside a `Stmt`. -/
def stmtDsts : Stmt → List (Ty × Nat)
  | .skip => []
  | .instr g => g.instr.dsts
  | .seq a b => stmtDsts a ++ stmtDsts b
  | .ite _ a b => stmtDsts a ++ stmtDsts b
  | .doWhile a _ => stmtDsts a

/-- Check that every instruction in a `Stmt` is footprint-non-global. -/
def stmtIsFootprintNonGlobal : Stmt → Bool
  | .skip => true
  | .instr g => isFootprintNonGlobal g.instr
  | .seq a b => stmtIsFootprintNonGlobal a && stmtIsFootprintNonGlobal b
  | .ite _ a b => stmtIsFootprintNonGlobal a && stmtIsFootprintNonGlobal b
  | .doWhile a _ => stmtIsFootprintNonGlobal a

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α]
    {k : α} {v : β} {l : List (α × β)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    simp only [List.lookup] at h
    cases hk : (k == p.1) with
    | true =>
      rw [hk] at h; injection h with hv
      have hke : k = p.1 := beq_iff_eq.mp hk
      rcases p with ⟨k0, v0⟩; dsimp only at hke hv; subst hke; subst hv
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem foldl_rf_set_b32_ne (vs : List (Nat × Val 𝕜)) (rf : RegFile 𝕜)
    {τ : Ty} (r : Reg τ) (hr : ∀ p ∈ vs, (B32, p.1) ≠ (τ, r.idx)) :
    (vs.foldl (fun rf (idx, v) => rf.set (⟨idx⟩ : Reg B32) v) rf).get r = rf.get r := by
  induction vs generalizing rf with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun q hq => hr q (List.mem_cons_of_mem _ hq))]
    have hne : (B32, p.1) ≠ (τ, r.idx) := hr p List.mem_cons_self
    exact RegFile.get_set_ne rf (⟨p.1⟩ : Reg B32) p.2 r (fun h => hne (by
      have h1 : τ = B32 := congrArg Prod.fst h
      have h2 : r.idx = p.1 := congrArg Prod.snd h
      exact Prod.ext h1.symm h2.symm))

private theorem forIn_except_preserves {α σ : Type} {P : σ → Prop}
    {f : α → σ → Except String (ForInStep σ)}
    (hstep : ∀ a s s', P s → f a s = .ok (.yield s') → P s')
    (hdone : ∀ a s s', P s → f a s = .ok (.done s') → P s') :
    ∀ (l : List α) (s0 s1 : σ), P s0 → forIn (m := Except String) l s0 f = .ok s1 → P s1
  | [], s0, s1, h0, h => by
    simp [forIn, List.forIn', pure, Except.pure] at h
    subst h; exact h0
  | a :: rest, s0, s1, h0, h => by
    simp only [forIn, List.forIn'_cons, bind, Except.bind] at h
    cases hfa : f a s0 with
    | error e => rw [hfa] at h; cases h
    | ok st =>
      rw [hfa] at h; dsimp only at h
      cases st with
      | done s' =>
        simp [pure, Except.pure] at h; subst h
        exact hdone a s0 s' h0 hfa
      | yield s' =>
        exact forIn_except_preserves hstep hdone rest s' s1 (hstep a s0 s' h0 hfa) h

private theorem mapM_loop_ok {α β : Type} {f : α → Except String β} {P : α → β → Prop}
    (hf : ∀ a b, f a = .ok b → P a b)
    (ls : List α) (acc : List β) (res : List β)
    (hacc : ∀ b ∈ acc, ∃ a, P a b) :
    ∀ (h : List.mapM.loop f ls acc = .ok res),
      ∀ b ∈ res, (∃ a ∈ ls, P a b) ∨ b ∈ acc := by
  induction ls generalizing acc with
  | nil =>
    intro h b hb
    simp [List.mapM.loop, pure, Except.pure] at h
    subst h
    exact Or.inr (List.mem_reverse.mp hb)
  | cons a rest ih =>
    intro h b hb
    simp only [List.mapM.loop, bind, Except.bind] at h
    cases hfa : f a with
    | error e => simp [hfa] at h
    | ok b0 =>
      rw [hfa] at h; dsimp only at h
      rcases ih (b0 :: acc) (fun x hx => by
        rcases List.mem_cons.mp hx with hxb | hx'
        · rw [hxb]; exact ⟨a, hf a b0 hfa⟩
        · exact hacc x hx') h b hb with ⟨a', ha', hp⟩ | hmem
      · exact Or.inl ⟨a', List.mem_cons_of_mem _ ha', hp⟩
      · rcases List.mem_cons.mp hmem with hbb | hmem'
        · rw [hbb]; exact Or.inl ⟨a, List.mem_cons_self, hf a b0 hfa⟩
        · exact Or.inr hmem'

private theorem mapM_ok {α β : Type} {f : α → Except String β} {P : α → β → Prop}
    (hf : ∀ a b, f a = .ok b → P a b)
    {ls : List α} {res : List β} (h : ls.mapM f = .ok res) :
    ∀ b ∈ res, ∃ a ∈ ls, P a b := by
  intro b hb
  rcases mapM_loop_ok hf ls [] res (by simp) h b hb with h1 | h2
  · exact h1
  · simp at h2

private theorem mem_of_mem_zipIdx {α : Type} {a : α} {k j : Nat} {ls : List α}
    (h : (a, j) ∈ ls.zipIdx k) : a ∈ ls := by
  induction ls generalizing k with
  | nil => simp [List.zipIdx] at h
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h')

private theorem mapM_zipIdx_keys {α : Type} {f : Nat × Nat → Except String (Nat × α)}
    {ds : List Nat} {vs : List (Nat × α)}
    (hf : ∀ p q, f p = .ok q → q.1 = p.1)
    (h : ds.zipIdx.mapM f = .ok vs) :
    ∀ q ∈ vs, q.1 ∈ ds := by
  intro q hq
  obtain ⟨p, hp, hpeq⟩ := mapM_ok hf h q hq
  rw [hpeq]
  exact mem_of_mem_zipIdx hp

private theorem filterMapM_loop_ok {α β : Type} {f : α → Except String (Option β)}
    {P : β → Prop}
    (hf : ∀ a b, f a = .ok (some b) → P b)
    (ls : List α) (acc : List β) (res : List β)
    (hacc : ∀ b ∈ acc, P b)
    (h : List.filterMapM.loop f ls acc = .ok res) :
    ∀ b ∈ res, P b := by
  induction ls generalizing acc with
  | nil =>
    simp [List.filterMapM.loop, pure, Except.pure] at h
    subst h
    intro b hb
    exact hacc b (List.mem_reverse.mp hb)
  | cons a rest ih =>
    simp only [List.filterMapM.loop, bind, Except.bind] at h
    cases hfa : f a with
    | error e => simp [hfa] at h
    | ok o =>
      rw [hfa] at h; dsimp only at h
      cases o with
      | none => exact ih acc hacc h
      | some b0 =>
        exact ih (b0 :: acc) (by
          intro x hx
          rcases List.mem_cons.mp hx with hxb | hx'
          · rw [hxb]; exact hf a b0 hfa
          · exact hacc x hx') h

/-- `Tc.performLd` only modifies registers in `(B32, r)` for `r ∈ ds`. -/
theorem performLd_regs_frame {warp : Nat} {shape : TcShape} {taddr split : Nat} {ds : List Nat}
    {rank : Nat} {regs : Nat → Option (RegFile 𝕜)} {sh : CTAShared 𝕜}
    {rs : List (Nat × RegFile 𝕜)}
    (h : Tc.performLd warp shape taddr split ds rank regs sh = .ok rs) :
    ∀ t rf', rs.lookup t = some rf' →
      ∃ rf, regs t = some rf ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ ds.map (B32, ·) →
        rf'.get r = rf.get r := by
  unfold Tc.performLd at h
  intro t rf' hlook
  have hmem := mem_of_lookup_some hlook
  have hok := filterMapM_loop_ok (P := fun p =>
      ∃ rf, regs p.1 = some rf ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ ds.map (B32, ·) →
        p.2.get r = rf.get r)
    (fun l p hp => by
      dsimp only at hp
      cases hrg : regs (32 * warp + l) with
      | none => simp [hrg, pure, Except.pure] at hp
      | some rf =>
        rw [hrg] at hp; dsimp only [bind, Except.bind] at hp
        cases hvs : List.mapM (m := Except String) _ ds.zipIdx with
        | error e => rw [hvs] at hp; cases hp
        | ok vs =>
          rw [hvs] at hp; simp [pure, Except.pure] at hp; subst hp
          refine ⟨rf, hrg, fun τ r hr => foldl_rf_set_b32_ne vs rf r fun q hq heq => ?_⟩
          have hqin : q.1 ∈ ds := mapM_zipIdx_keys (fun x y hxy => by
            rcases x with ⟨rx, jx⟩
            dsimp only at hxy
            split at hxy
            · simp [throw, throwThe, MonadExceptOf.throw] at hxy
            · cases hcell : sh.tmem[Tc.cellOf rank (Tc.fragAt shape taddr split l jx).1 (Tc.fragAt shape taddr split l jx).2]? with
              | none => simp [hcell, throw, throwThe, MonadExceptOf.throw] at hxy
              | some v => simp [hcell, pure, Except.pure] at hxy; rw [← hxy]) hvs q hq
          exact hr (List.mem_map.mpr ⟨q.1, hqin, heq⟩))
    (List.range 32) [] rs (by simp) h
  exact hok (t, rf') hmem

private theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = Except.ok b) :
    ∃ a, x = Except.ok a ∧ f a = Except.ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_if_throw_ok {α : Type} {c : Prop} [Decidable c] {msg : String}
    {k : Unit → Except String α} {b : α}
    (h : (if c then (do let __r ← throw msg; k __r) else k ()) = Except.ok b) :
    ¬c ∧ k () = Except.ok b := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem except_if_throw_ok' {α : Type} {c : Prop} [Decidable c] {msg : String}
    {x : Except String α} {b : α}
    (h : (if c then throw msg else x) = Except.ok b) :
    ¬c ∧ x = Except.ok b := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem except_map_ok {α β : Type} {f : α → β} {x : Except String α} {b : β}
    (h : Except.map f x = Except.ok b) : ∃ a, x = Except.ok a ∧ f a = b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

/-- `performWgmma` only modifies registers in `(B32, r)` for `r ∈ spec.d`. -/
theorem performWgmma_regs_frame {spec : WgSpec} {p : WgPart} {wg : Nat}
    {regs : Nat → Option (RegFile 𝕜)} {m : Mem 𝕜} {rs : List (Nat × RegFile 𝕜)}
    (h : performWgmma spec p wg regs m = .ok rs) :
    ∀ t rf', rs.lookup t = some rf' →
      ∃ rf, regs t = some rf ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ spec.d.map (B32, ·) →
        rf'.get r = rf.get r := by
  unfold performWgmma at h
  by_cases hbase : (WgDesc.ofBits p.aDesc).base ≠ 0 ∨ (WgDesc.ofBits p.bDesc).base ≠ 0
  · simp [hbase, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hbase, ↓reduceIte] at h
    obtain ⟨files, hfiles, h⟩ := except_bind_ok h
    have hfiles_ok : ∀ f ∈ files, regs f.1 = some f.2.2 := by
      intro f hf
      obtain ⟨t, _, ht⟩ := mapM_ok (P := fun t f => regs f.1 = some f.2.2) (fun t f hft => by
        cases hrt : regs (128 * wg + t) with
        | none => simp [hrt, throw, throwThe, MonadExceptOf.throw] at hft
        | some rf => simp [hrt, pure, Except.pure] at hft; subst hft; exact hrt) hfiles f hf
      exact ht
    intro t rf' hlook
    have hmem := mem_of_lookup_some hlook
    cases hty : spec.ty.d with
    | f32 =>
      rw [hty] at h
      cases hA : (if spec.aRegs.isEmpty then _ else _ : Option (Array (Array (ExtReal 𝕜)))) with
      | none => rw [hA] at h; cases h
      | some A =>
        rw [hA] at h; dsimp only at h
        cases hB : wgMatrix (fun x => wgFloatAt m x spec.ty.b) (WgDesc.ofBits p.bDesc) (!spec.transB) spec.ty.b.bytes spec.shape.n spec.shape.k with
        | none => rw [hB] at h; cases h
        | some B =>
          rw [hB] at h; dsimp only at h
          obtain ⟨f, hf, hres⟩ := mapM_ok (P := fun f q =>
              q.1 = f.1 ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ spec.d.map (B32, ·) →
                q.2.get r = f.2.2.get r)
            (fun f q hq => by
              obtain ⟨vs, hvs, hq⟩ := except_bind_ok hq
              simp [pure, Except.pure] at hq; subst hq
              refine ⟨rfl, fun τ r hr => foldl_rf_set_b32_ne vs f.2.2 r fun x hx heq => ?_⟩
              have hxin : x.1 ∈ spec.d := mapM_zipIdx_keys (fun a b hab => by
                have hfin : ∀ (mo : Option (ExtReal 𝕜)),
                    (match mo with
                      | some s => pure (a.1, Val.num .fp32 s)
                      | _ => throw "wgmma: an infinite or NaN product or sum" : Except String _) = .ok b →
                    b.1 = a.1 := by
                  intro mo hmo
                  cases mo with
                  | none => cases hmo
                  | some s => simp [pure, Except.pure] at hmo; rw [← hmo]
                cases hsd : p.scaleD with
                | false =>
                  rw [hsd] at hab
                  obtain ⟨acc, _, hab⟩ := except_bind_ok hab
                  exact hfin _ hab
                | true =>
                  rw [hsd] at hab
                  cases hof : FP.ofVal .fp32 (f.2.2.b32 a.1) with
                  | none => rw [hof] at hab; obtain ⟨_, hbad, _⟩ := except_bind_ok hab; cases hbad
                  | some v0 => rw [hof] at hab; obtain ⟨acc, _, hab⟩ := except_bind_ok hab; exact hfin _ hab) hvs x hx
              exact hr (List.mem_map.mpr ⟨x.1, hxin, heq⟩))
            h (t, rf') hmem
          exact ⟨f.2.2, by rw [show t = f.1 from hres.1]; exact hfiles_ok f hf, hres.2⟩
    | s32 =>
      rw [hty] at h
      cases hA : (if spec.aRegs.isEmpty then _ else _ : Option (Array (Array Int))) with
      | none => rw [hA] at h; cases h
      | some A =>
        rw [hA] at h; dsimp only at h
        cases hB : wgMatrix (fun x => wgIntAt m x spec.ty.b) (WgDesc.ofBits p.bDesc) (!spec.transB) spec.ty.b.bytes spec.shape.n spec.shape.k with
        | none => rw [hB] at h; cases h
        | some B =>
          rw [hB] at h; dsimp only at h
          obtain ⟨f, hf, hres⟩ := mapM_ok (P := fun f q =>
              q.1 = f.1 ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ spec.d.map (B32, ·) →
                q.2.get r = f.2.2.get r)
            (fun f q hq => by
              obtain ⟨vs, hvs, hq⟩ := except_bind_ok hq
              simp [pure, Except.pure] at hq; subst hq
              refine ⟨rfl, fun τ r hr => foldl_rf_set_b32_ne vs f.2.2 r fun x hx heq => ?_⟩
              have hxin : x.1 ∈ spec.d := mapM_zipIdx_keys (fun a b hab => by
                cases hsd : p.scaleD with
                | false =>
                  rw [hsd] at hab
                  obtain ⟨acc, _, hab⟩ := except_bind_ok hab
                  simp [pure, Except.pure] at hab; rw [← hab]
                | true =>
                  rw [hsd] at hab
                  cases hof : (f.2.2.b32 a.1).bits? .w32 with
                  | none => rw [hof] at hab; obtain ⟨_, hbad, _⟩ := except_bind_ok hab; cases hbad
                  | some v0 => rw [hof] at hab; obtain ⟨acc, _, hab⟩ := except_bind_ok hab; simp [pure, Except.pure] at hab; rw [← hab]) hvs x hx
              exact hr (List.mem_map.mpr ⟨x.1, hxin, heq⟩))
            h (t, rf') hmem
          exact ⟨f.2.2, by rw [show t = f.1 from hres.1]; exact hfiles_ok f hf, hres.2⟩

private theorem performMma_frame {k : TcKind} {d a : Nat} {aTmem : Bool} {bDesc idesc : Nat}
    {enableD : Bool} {disable : Nat} {pair : Bool} {rank : Nat} {scales : Option (Nat × Nat)}
    {sh sh1 : CTAShared 𝕜}
    (h : Tc.performMma k d a aTmem bDesc idesc enableD disable pair rank sh scales = .ok sh1) :
    sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
  unfold Tc.performMma at h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  cases hdb : Tc.smemDesc? bDesc with
  | none => rw [hdb] at h; cases h
  | some db =>
    rw [hdb] at h; dsimp only at h
    obtain ⟨_, h⟩ := except_if_throw_ok h
    cases hBs : List.mapM (m := Option) _ _ with
    | none => rw [hBs] at h; cases h
    | some Bs =>
      rw [hBs] at h; dsimp only at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

private theorem performMmaWs_frame {k : TcKind} {d a : Nat} {aTmem : Bool} {bDesc idesc : Nat}
    {enableD : Bool} {rank : Nat} {sh sh1 : CTAShared 𝕜}
    (h : Tc.performMmaWs k d a aTmem bDesc idesc enableD rank sh = .ok sh1) :
    sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
  unfold Tc.performMmaWs at h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  cases hdb : Tc.smemDesc? bDesc with
  | none => rw [hdb] at h; cases h
  | some db =>
    rw [hdb] at h; dsimp only at h
    obtain ⟨_, h⟩ := except_if_throw_ok h
    cases hB : wgMatrix _ _ _ _ _ _ with
    | none => rw [hB] at h; cases h
    | some B =>
      rw [hB] at h; dsimp only at h
      cases aTmem with
      | true =>
        obtain ⟨_, _, h⟩ := except_bind_ok h
        obtain ⟨_, _, h⟩ := except_bind_ok h
        simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩
      | false =>
        cases hda : Tc.smemDesc? a with
        | none => rw [hda] at h; obtain ⟨_, hbad, _⟩ := except_bind_ok h; cases hbad
        | some da =>
          rw [hda] at h; dsimp only at h
          by_cases hdab : da.base ≠ 0
          · simp [hdab, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · simp only [hdab, ↓reduceIte] at h
            cases hA : wgMatrix _ _ _ _ _ _ with
            | none => rw [hA] at h; obtain ⟨_, hbad, _⟩ := except_bind_ok h; cases hbad
            | some A =>
              rw [hA] at h; dsimp only at h
              obtain ⟨_, _, h⟩ := except_bind_ok h
              obtain ⟨_, _, h⟩ := except_bind_ok h
              simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

private theorem performCp_frame {shape : TcCpShape} {taddr desc rank : Nat}
    {sh sh1 : CTAShared 𝕜}
    (h : Tc.performCp shape taddr desc rank sh = .ok sh1) :
    sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
  unfold Tc.performCp at h
  cases hd : Tc.smemDesc? desc with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h; dsimp only at h
    obtain ⟨_, h⟩ := except_if_throw_ok h
    obtain ⟨_, h⟩ := except_if_throw_ok h
    cases hM : wgMatrix _ _ _ _ _ _ with
    | none => rw [hM] at h; cases h
    | some M =>
      rw [hM] at h; dsimp only at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

private theorem performSt_frame {w : Nat} {shape : TcShape} {a' split : Nat} {ss : List Nat}
    {r : Nat} {regs? : Nat → Option (RegFile 𝕜)} {sh sh1 : CTAShared 𝕜}
    (h : Tc.performSt w shape a' split ss r regs? sh = .ok sh1) :
    sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
  unfold Tc.performSt at h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

/-- `performAsync` preserves `FrameMemInv` on `sh.global`, preserves `AsyncOpAllowed` on remaining
in-flight ops, and modifies thread registers ONLY within `asyncDsts`. -/
theorem performAsync_frame {M₀ : Mem 𝕜} {AllowWrite AllowRead : Addr → Width → Prop}
    {asyncDsts : List (Ty × Nat)} {a : Addr}
    {op : AsyncOp} {regs? : Nat → Option (RegFile 𝕜)} {sh sh' : CTAShared 𝕜}
    {rs : List (Nat × RegFile 𝕜)}
    (hop : AsyncOpAllowed AllowWrite AllowRead asyncDsts op)
    (hmem : FrameMemInv M₀ AllowWrite a sh.global)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (h : performAsync op regs? sh = .ok (rs, sh')) :
    FrameMemInv M₀ AllowWrite a sh'.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    (∀ t rf', rs.lookup t = some rf' →
      ∃ rf, regs? t = some rf ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ asyncDsts →
        rf'.get r = rf.get r) := by
  cases op with
  | tensorStore m xs src add tid grp =>
    simp only [performAsync, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨?_, hinf, fun _ _ hl => by simp at hl⟩
    rcases hop with ⟨hw8, hall⟩
    cases add with
    | false => simpa using hmem.tmaStore hw8 hall
    | true => simpa using hmem.tmaReduceAdd hw8 hall
  | tensorLoad m xs dst bar gather4 =>
    simp only [performAsync] at h
    cases hmb : sh.mbar bar with
    | none => simp [hmb] at h
    | some mb =>
      rw [hmb] at h; dsimp only at h
      split_ifs at h
      · injection h with h'; cases h'; exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
      · injection h with h'; cases h'; exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | bulkCopy src dst size bar =>
    simp only [performAsync] at h
    cases hmb : sh.mbar bar with
    | none => simp [hmb] at h
    | some mb =>
      rw [hmb] at h; dsimp only at h
      split_ifs at h; injection h with h'; cases h'
      exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | bulkReduce op t dst src size _ _ =>
    simp only [performAsync] at h
    cases hfl : (List.range (size / t.width.bytes)).foldlM (init := sh.global) (fun g i => do
        pure (g.store (dst + i * t.width.bytes) t.width
          (← atomNew op t.atomTy (← g.load (dst + i * t.width.bytes) t.width)
            (← sh.shared.load (src + i * t.width.bytes) t.width) none))) with
    | none => rw [hfl] at h; cases h
    | some g' =>
      rw [hfl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hmem.bulkReduce hop.1 hop.2.1 hop.2.2 hfl, hinf, fun _ _ hl => by simp at hl⟩
  | bulkStore _ _ _ _ _ => exact False.elim hop
  | asyncCopy src dst size n _ _ =>
    simp only [performAsync, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | tcMma _ k d a' aTmem b idesc en dis pair r scales ws =>
    simp only [performAsync, Except.map] at h
    cases ws with
    | false =>
      cases hm : Tc.performMma k d a' aTmem b idesc en dis pair r sh scales with
      | error e => rw [hm] at h; cases h
      | ok sh1 =>
        rw [hm] at h; injection h with h'; cases h'
        have hgl := performMma_frame hm
        rw [hgl.1, hgl.2]
        exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
    | true =>
      cases hm : Tc.performMmaWs k d a' aTmem b idesc en r sh with
      | error e => rw [hm] at h; cases h
      | ok sh1 =>
        rw [hm] at h; injection h with h'; cases h'
        have hgl := performMmaWs_frame hm
        rw [hgl.1, hgl.2]
        exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | tcCp _ shape t' d r =>
    simp only [performAsync, Except.map] at h
    cases hm : Tc.performCp shape t' d r sh with
    | error e => rw [hm] at h; cases h
    | ok sh1 =>
      rw [hm] at h; injection h with h'; cases h'
      have hgl := performCp_frame hm
      rw [hgl.1, hgl.2]
      exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | clcCancel _ _ _ => simp [performAsync] at h
  | smemCopy src dst size bar =>
    simp only [performAsync] at h
    cases hmb : sh.mbar bar with
    | none => simp [hmb] at h
    | some mb =>
      rw [hmb] at h; dsimp only at h
      split_ifs at h; injection h with h'; cases h'
      exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | cpAsyncArrive _ p =>
    simp only [performAsync] at h
    cases hmb : sh.mbar p with
    | none => simp [hmb] at h
    | some mb =>
      rw [hmb] at h; dsimp only at h
      split_ifs at h; injection h with h'; cases h'
      exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | tcCommit _ ps =>
    unfold performAsync at h
    obtain ⟨sh1, hres, heq⟩ := except_map_ok h
    cases heq
    have hfold_gen : ∀ (l : List Nat) (s0 s1 : CTAShared 𝕜),
        l.foldlM (m := Except String) (init := s0) (fun s p => match s.mbar p with
          | none => .error "tcgen05.commit on an uninitialized mbarrier"
          | some m => if m.pending < 1 then .error "tcgen05.commit: too many arrivals"
            else .ok { s with mbar := upd s.mbar p (some m.arrive) }) = .ok s1 →
        s1.global = s0.global ∧ s1.inflight = s0.inflight := by
      intro l
      induction l with
      | nil => intro s0 s1 hl; simp [pure, Except.pure] at hl; subst hl; exact ⟨rfl, rfl⟩
      | cons p rest ih =>
        intro s0 s1 hl
        simp only [List.foldlM_cons, bind, Except.bind] at hl
        cases hmp : s0.mbar p with
        | none => simp [hmp] at hl
        | some m =>
          rw [hmp] at hl; dsimp only at hl
          by_cases hlt : m.pending < 1
          · simp [hlt] at hl
          · simp only [hlt, ↓reduceIte] at hl
            exact ih { s0 with mbar := upd s0.mbar p (some m.arrive) } s1 hl
    have hgl := hfold_gen ps sh sh' hres
    rw [hgl.1, hgl.2]
    exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | tcLd w shape a' split ds r =>
    simp only [performAsync, Except.map] at h
    cases hm : Tc.performLd w shape a' split ds r regs? sh with
    | error e => rw [hm] at h; cases h
    | ok rs1 =>
      rw [hm] at h; injection h with h'; cases h'
      refine ⟨hmem, hinf, fun t rf' hl => ?_⟩
      obtain ⟨rf, hrf, hget⟩ := performLd_regs_frame hm t rf' hl
      exact ⟨rf, hrf, fun τ reg hreg => hget τ reg fun hmem_ds => by
        obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem_ds
        exact hreg (heq ▸ hop x hx)⟩
  | tcSt w shape a' split ss r =>
    simp only [performAsync, Except.map] at h
    cases hm : Tc.performSt w shape a' split ss r regs? sh with
    | error e => rw [hm] at h; cases h
    | ok sh1 =>
      rw [hm] at h; injection h with h'; cases h'
      have hgl := performSt_frame hm
      rw [hgl.1, hgl.2]
      exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | wgmma wg _ spec parts =>
    simp only [performAsync] at h
    cases hp : parts.head? with
    | none => simp [hp] at h
    | some p =>
      rw [hp] at h; dsimp only [Except.map] at h
      cases hm : performWgmma spec p wg regs? sh.shared with
      | error e => rw [hm] at h; cases h
      | ok rs1 =>
        rw [hm] at h; injection h with h'; cases h'
        refine ⟨hmem, hinf, fun t rf' hl => ?_⟩
        obtain ⟨rf, hrf, hget⟩ := performWgmma_regs_frame hm t rf' hl
        exact ⟨rf, hrf, fun τ reg hreg => hget τ reg fun hmem_d => by
          obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem_d
          exact hreg (heq ▸ hop x hx)⟩

/-- `performClc` preserves `sh.global` and `sh.inflight`. -/
theorem performClc_frame {z : Nat} {targets : List (Addr × Addr)} {sh sh' : CTAShared 𝕜}
    (h : performClc z targets sh = .ok sh') :
    sh'.global = sh.global ∧ sh'.inflight = sh.inflight := by
  unfold performClc at h
  induction targets generalizing sh with
  | nil => simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hmb : sh.mbar p.2 with
    | none => simp [hmb] at h
    | some m =>
      rw [hmb] at h; dsimp only at h
      by_cases hgt : MBar.countMax < (m.completeTx 16).tx.natAbs
      · simp [hgt] at h
      · simp only [hgt, ↓reduceIte] at h
        exact ih (sh := { sh with
          shared := (sh.shared.store p.1 .w64 (.int (z % 2 ^ 64 : Nat))).store (p.1 + 8) .w64 (.int (z / 2 ^ 64 % 2 ^ 64 : Nat))
          mbar := upd sh.mbar p.2 (some (m.completeTx 16)) }) h

private theorem withAddr_next {w : Width} {th th' : Thread 𝕜} {a : Address (.bits w)}
    {k : Addr → Outcome 𝕜} {sh' : CTAShared 𝕜} (h : withAddr th a k = .next th' sh') :
    ∃ p, th.addr? a = some p ∧ k p = .next th' sh' :=
  withSome_next h

private theorem withCell_next {L : Launch 𝕜} {tid : Nat} {cl : Bool} {p : Addr}
    {k : Addr → Outcome 𝕜} {th' : Thread 𝕜} {sh' : CTAShared 𝕜}
    (h : withCell L tid cl p k = .next th' sh') :
    ∃ c, L.sharedCell tid cl p = some c ∧ k c = .next th' sh' :=
  withSome_next h

private theorem outcome_if_wrong_next {c : Prop} [Decidable c] {why : String} {o : Outcome 𝕜}
    {th' : Thread 𝕜} {sh' : CTAShared 𝕜}
    (h : (if c then Outcome.wrong why else o) = Outcome.next th' sh') :
    ¬c ∧ o = Outcome.next th' sh' := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem exec_nonGlobal_inflight {L : Launch 𝕜} {tid : Nat} {i : Instr}
    {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hng : isFootprintNonGlobal i = true)
    (hnc : StepVal.instrIsNoCollAsync i = false)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (h : exec L tid i th sh = .next th' sh') :
    ∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x := by
  cases i
  all_goals try (simp [StepVal.instrIsNoCollAsync] at hnc; done)
  all_goals try (simp [isFootprintNonGlobal] at hng; done)
  case cpAsync d s size ss =>
    unfold exec at h
    obtain ⟨dst, _, h⟩ := withAddr_next h
    obtain ⟨dstC, _, h⟩ := withCell_next h
    obtain ⟨src, _, h⟩ := withAddr_next h
    have hissue : ∀ (n : ℕ),
        (if size ∉ [4, 8, 16] then Outcome.wrong "cp.async: size not 4, 8 or 16"
         else if dstC % size ≠ 0 ∨ src % size ≠ 0 then .wrong "cp.async: misaligned address"
         else if size < n then .wrong "cp.async: src-size above the copy's size"
         else if sh.mbarIn dstC size then .wrong "cp.async: destination overlaps an mbarrier object"
         else .next th.next { sh with inflight := sh.inflight ++ [.asyncCopy src dstC size n tid none] }) = .next th' sh' →
        ∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x := by
      intro n hn
      obtain ⟨_, hn⟩ := outcome_if_wrong_next hn
      obtain ⟨_, hn⟩ := outcome_if_wrong_next hn
      obtain ⟨_, hn⟩ := outcome_if_wrong_next hn
      obtain ⟨_, hn⟩ := outcome_if_wrong_next hn
      cases hn; intro x hx; rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hinf x hx; trivial
    cases ss with
    | none => exact hissue size h
    | some o => obtain ⟨z, _, h⟩ := withInt_next h; exact hissue z.toNat h
  case cpAsyncBulk d s n b =>
    unfold exec at h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withInt_next h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    cases h; intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl; exact hinf x hx; trivial
  case cpAsyncArrive noinc _ =>
    unfold exec at h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    cases hm : sh.mbar _ with
    | none => rw [hm] at h; cases h
    | some m =>
      rw [hm] at h; dsimp only at h
      obtain ⟨_, h⟩ := outcome_if_wrong_next h
      cases h; intro x hx; rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hinf x hx; trivial
  case cpAsyncCommit =>
    unfold exec at h; cases h
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := hinf y hy
    cases y with
    | asyncCopy _ _ _ _ _ grp => cases grp <;> trivial
    | _ => exact hy'
  case bulkCommit =>
    unfold exec at h; cases h
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := hinf y hy
    cases y with
    | tensorStore m xs s add t grp => cases grp <;> exact hy'
    | bulkReduce _ _ _ _ _ _ grp => cases grp <;> exact hy'
    | bulkStore _ _ _ _ _ => exact False.elim hy'
    | _ => exact hy'
  case tcMma pair k d a b idesc en dis sc ws =>
    unfold exec at h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨pd, _, h⟩ := withAddr_next h
    obtain ⟨zb, _, h⟩ := withInt_next h
    obtain ⟨zi, _, h⟩ := withInt_next h
    obtain ⟨ms, _, h⟩ := withSome_next h
    have hbody : ∀ scales, (match a with
        | .desc o => withInt th o fun za => .next th.next { sh with inflight := sh.inflight ++
            [AsyncOp.tcMma tid k pd za.toNat false zb.toNat zi.toNat (th.eval en)
              ((ms.zipIdx.map fun (z, j) => bitsOf .w32 z * 2 ^ (32 * j)).sum) pair (L.rankOf tid) scales ws] }
        | .tmem x => withAddr th x fun pa => .next th.next { sh with inflight := sh.inflight ++
            [AsyncOp.tcMma tid k pd pa true zb.toNat zi.toNat (th.eval en)
              ((ms.zipIdx.map fun (z, j) => bitsOf .w32 z * 2 ^ (32 * j)).sum) pair (L.rankOf tid) scales ws] }) = .next th' sh' →
        ∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x := by
      intro scales ha
      cases a with
      | desc o =>
        obtain ⟨_, _, ha⟩ := withInt_next ha; cases ha
        intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hinf x hx; trivial
      | tmem x =>
        obtain ⟨_, _, ha⟩ := withAddr_next ha; cases ha
        intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hinf x hx; trivial
    cases sc with
    | none => exact hbody none h
    | some p =>
      obtain ⟨_, _, h⟩ := withAddr_next h
      obtain ⟨_, _, h⟩ := withAddr_next h
      exact hbody (some _) h
  case tcCp pair _ _ _ =>
    unfold exec at h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withInt_next h
    cases h; intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl; exact hinf x hx; trivial
  case tcCommit pair _ mask =>
    unfold exec at h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    cases mask with
    | none =>
      cases h; intro x hx; rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hinf x hx; trivial
    | some k =>
      obtain ⟨_, _, h⟩ := withInt_next h; cases h
      intro x hx; rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl; exact hinf x hx; trivial
  case cpAsyncBulkCluster _ _ _ _ =>
    unfold exec at h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    obtain ⟨_, _, h⟩ := withInt_next h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    cases h
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl; exact hinf x hx; trivial
  case clcTryCancel _ _ _ =>
    unfold exec at h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    obtain ⟨_, _, h⟩ := withAddr_next h
    obtain ⟨_, _, h⟩ := withCell_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    obtain ⟨_, h⟩ := outcome_if_wrong_next h
    cases h
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl; exact hinf x hx; trivial
  case shfl _ _ _ _ _ _ _ | elect _ _ _ | warpSync _ | vote _ _ _ _ | ballot _ _ _ | redux _ _ _ _ _ _ =>
    unfold exec at h; obtain ⟨_, _, h⟩ := withInt_next h; split_ifs at h <;> cases h
  case ldmatrix _ _ _ | stmatrix _ _ _ _ | bar _ _ _ | wgmma _ _ _ _ _ _ _ _ _ _ | wgmmaFence
     | wgmmaCommit | wgmmaWait _ | mmaSync _ _ _ _ _ _ _ | tcAlloc _ _ _ | tcDealloc _ _ _
     | tcRelinquish _ | tcLd _ _ _ _ | tcSt _ _ _ _ | tcWait _ | clusterArrive _ | clusterWait =>
    unfold exec at h; cases h

/-- Every footprint-non-global instruction preserves `sh.global` and `AsyncOpAllowed` on `sh.inflight`. -/
theorem exec_nonGlobal_frame {L : Launch 𝕜} {tid : Nat} {i : Instr}
    {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hng : isFootprintNonGlobal i = true)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (h : exec L tid i th sh = .next th' sh') :
    sh'.global = sh.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) := by
  refine ⟨exec_global_frame (mayWriteGlobal_of_isFootprintNonGlobal hng) h, ?_⟩
  cases hnc : StepVal.instrIsNoCollAsync i with
  | true => rw [StepVal.exec_inflight_eq_of_isNoCollAsync hnc h]; exact hinf
  | false => exact exec_nonGlobal_inflight hng hnc hinf h

/-- Every `(t, w)` returned by `group ls t₀` satisfies `ls t = .waiting w`. -/
theorem group_mem_waiting {ls : Nat → LaneState 𝕜} {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)}
    (h : group ls t₀ = .ok (some ws)) :
    ∀ p ∈ ws, ls p.1 = .waiting p.2 := by
  unfold group at h
  cases hl0 : ls t₀ with
  | absent | exited | busy => simp [hl0, pure, Except.pure] at h
  | waiting w₀ =>
    rw [hl0] at h; dsimp only at h
    cases hc : w₀.instr.collective? with
    | none => simp [hc, pure, Except.pure] at h
    | some aligned =>
      rw [hc] at h
      cases aligned with
      | true =>
        dsimp only at h
        have hopt : ∀ (l : List Nat) (res : List (Nat × Waiting 𝕜)),
            l.mapM (fun t => match ls t with
              | .waiting w => if w.inst = w₀.inst then some (t, w) else none
              | _ => none) = some res →
            ∀ p ∈ res, ls p.1 = .waiting p.2 := by
          intro l
          induction l with
          | nil => intro res hr p hp; simp at hr; subst hr; simp at hp
          | cons t rest ih =>
            intro res hr p hp
            simp only [List.mapM_cons, bind, Option.bind] at hr
            cases hlt : ls t with
            | absent | exited | busy => simp [hlt] at hr
            | waiting w =>
              rw [hlt] at hr; dsimp only at hr
              split_ifs at hr with hi
              cases hrest : rest.mapM (m := Option) _ with
              | none => rw [hrest] at hr; cases hr
              | some rs =>
                rw [hrest] at hr; simp [pure] at hr; subst hr
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hlt
                · exact ih rs hrest p hp'
        have hfin : ∀ (lanes : List Nat),
            (if (lanes.any fun t => match ls t with
                | .waiting w => decide (w.inst ≠ w₀.inst ∧ w.instr.collective? = some true)
                | _ => false) = true then do
              throw "a diverged warp at an aligned warp collective"
              pure (lanes.mapM (m := Option) fun t => match ls t with
                | .waiting w => if w.inst = w₀.inst then some (t, w) else none
                | _ => none)
            else pure (lanes.mapM (m := Option) fun t => match ls t with
                | .waiting w => if w.inst = w₀.inst then some (t, w) else none
                | _ => none) : Except String _) = .ok (some ws) →
            ∀ p ∈ ws, ls p.1 = .waiting p.2 := by
          intro lanes h1
          obtain ⟨_, h1⟩ := except_if_throw_ok h1
          simp only [pure, Except.pure, Except.ok.injEq] at h1
          exact hopt lanes ws h1
        split_ifs at h
        · obtain ⟨lanes, _, h⟩ := except_bind_ok h; exact hfin lanes h
        · obtain ⟨_, hbad, _⟩ := except_bind_ok h; cases hbad
        · obtain ⟨lanes, _, h⟩ := except_bind_ok h; exact hfin lanes h
      | false =>
        cases hm : w₀.mask with
        | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
        | some m =>
          rw [hm] at h; dsimp only at h
          obtain ⟨_, h⟩ := except_if_throw_ok h
          obtain ⟨r, hr, hfin⟩ := except_bind_ok h
          have hinv : (∀ p ∈ r.2, ls p.1 = .waiting p.2) ∧ (∀ x, r.1 = some x → x = none) := by
            refine forIn_except_preserves
              (P := fun s : Option (Option (List (Nat × Waiting 𝕜))) × List (Nat × Waiting 𝕜) =>
                (∀ p ∈ s.2, ls p.1 = .waiting p.2) ∧ (∀ x, s.1 = some x → x = none))
              ?_ ?_ (List.range 32) (none, []) r ⟨by simp, by simp⟩ hr
            · intro l s s' ⟨hs1, _⟩ hf
              cases hb : m.testBit l with
              | false =>
                rw [hb] at hf; simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
              | true =>
                simp only [hb, ↓reduceIte] at hf
                cases hlt : ls (t₀ / 32 * 32 + l) with
                | absent => rw [hlt] at hf; dsimp only at hf; obtain ⟨_, hbad, _⟩ := except_bind_ok hf; cases hbad
                | exited =>
                  rw [hlt] at hf; dsimp only at hf; split_ifs at hf
                  · simp [pure, Except.pure] at hf
                  · simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
                | busy => rw [hlt] at hf; simp [pure, Except.pure] at hf
                | waiting w =>
                  rw [hlt] at hf; dsimp only at hf; split_ifs at hf
                  · simp [pure, Except.pure] at hf
                  · obtain ⟨_, hbad, _⟩ := except_bind_ok hf; cases hbad
                  · simp [pure, Except.pure] at hf; rw [← hf]
                    refine ⟨fun p hp' => ?_, by simp⟩
                    rw [List.mem_append, List.mem_singleton] at hp'
                    rcases hp' with hp' | rfl; exact hs1 p hp'; exact hlt
            · intro l s s' ⟨hs1, _⟩ hf
              cases hb : m.testBit l with
              | false => rw [hb] at hf; simp [pure, Except.pure] at hf
              | true =>
                simp only [hb, ↓reduceIte] at hf
                cases hlt : ls (t₀ / 32 * 32 + l) with
                | absent => rw [hlt] at hf; dsimp only at hf; obtain ⟨_, hbad, _⟩ := except_bind_ok hf; cases hbad
                | exited =>
                  rw [hlt] at hf; dsimp only at hf; split_ifs at hf
                  · simp [pure, Except.pure] at hf; rw [← hf]
                    exact ⟨hs1, fun x hx => by injection hx; symm; assumption⟩
                  · simp [pure, Except.pure] at hf
                | busy =>
                  rw [hlt] at hf; simp [pure, Except.pure] at hf; rw [← hf]
                  exact ⟨hs1, fun x hx => by injection hx; symm; assumption⟩
                | waiting w =>
                  rw [hlt] at hf; dsimp only at hf; split_ifs at hf
                  · simp [pure, Except.pure] at hf; rw [← hf]
                    exact ⟨hs1, fun x hx => by injection hx; symm; assumption⟩
                  · obtain ⟨_, hbad, _⟩ := except_bind_ok hf; cases hbad
                  · simp [pure, Except.pure] at hf
          cases hr1 : r.1 with
          | none =>
            rw [hr1] at hfin; simp [pure, Except.pure] at hfin; subst hfin; exact hinv.1
          | some ret =>
            have hrn := hinv.2 ret hr1
            subst hrn; rw [hr1] at hfin; simp [pure, Except.pure] at hfin

private theorem ctashared_write_shared_frame {sh sh' : CTAShared 𝕜} {p : Addr} {w : Width} {v : Val 𝕜}
    (h : sh.write .shared p w v = some sh') :
    sh'.global = sh.global ∧ sh'.inflight = sh.inflight := by
  unfold CTAShared.write at h
  simp only [Option.some.injEq] at h
  rw [← h]; exact ⟨rfl, rfl⟩

private theorem performCollective_frame {L : Launch 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {sh sh' : CTAShared 𝕜} {ths : List (Nat × Thread 𝕜)}
    (h : performCollective L ws sh = .ok (ths, sh')) :
    sh'.global = sh.global ∧ sh'.inflight = sh.inflight ∧
    (∀ t th', (t, th') ∈ ths →
      ∃ w, (t, w) ∈ ws ∧
        ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ w.instr.dsts → th'.regs.get r = w.th.regs.get r) := by
  unfold performCollective at h
  cases hhd : ws.head? with
  | none =>
    rw [hhd] at h; simp [pure, Except.pure] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun _ _ hl => by simp at hl⟩
  | some p0 =>
    rw [hhd] at h; dsimp only at h
    rcases p0 with ⟨t₀, w₀⟩
    cases hi : w₀.instr with
    | shfl mode _ _ _ _ _ _ =>
      rw [hi] at h
      obtain ⟨ths1, hths, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, hres⟩ := mapM_ok (P := fun p q =>
          q.1 = p.1 ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ p.2.instr.dsts → q.2.regs.get r = p.2.th.regs.get r)
        (fun p q hq => by
          cases hw : p.2.instr with
          | shfl _ d pr _ b c _ =>
            rw [hw] at hq; dsimp only at hq
            cases hb : p.2.th.int? b with
            | none => rw [hb] at hq; cases hq
            | some bv =>
              rw [hb] at hq; dsimp only at hq
              cases hc : p.2.th.int? c with
              | none => rw [hc] at hq; cases hq
              | some cv =>
                rw [hc] at hq; dsimp only at hq
                cases hl' : List.lookup (α := Nat) _ _ with
                | none => rw [hl'] at hq; cases hq
                | some v =>
                  rw [hl'] at hq; simp only [pure, Except.pure, Except.ok.injEq] at hq; subst hq
                  refine ⟨rfl, fun τ r hr => ?_⟩
                  simp only [Instr.dsts, List.mem_cons, List.mem_map, not_or] at hr
                  rw [Thread.setOpt_get _ pr _ r (by simpa using hr.2)]
                  exact RegFile.get_set_ne _ d _ r hr.1
          | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq)
        hths (t, th') hl
      exact ⟨w1, by rw [show t = t1 from hres.1]; exact hmem, hres.2⟩
    | elect _ _ _ =>
      rw [hi] at h
      cases hm : w₀.mask with
      | none => rw [hm] at h; cases h
      | some m =>
        rw [hm] at h
        obtain ⟨_, h⟩ := except_if_throw_ok h
        obtain ⟨ths1, hths, h⟩ := except_bind_ok h
        simp [pure, Except.pure] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨rfl, rfl, fun t th' hl => ?_⟩
        obtain ⟨⟨t1, w1⟩, hmem, hres⟩ := mapM_ok (P := fun p q =>
            q.1 = p.1 ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ p.2.instr.dsts → q.2.regs.get r = p.2.th.regs.get r)
          (fun p q hq => by
            cases hw : p.2.instr with
            | elect d pr _ =>
              rw [hw] at hq; simp [pure, Except.pure] at hq; subst hq
              refine ⟨rfl, fun τ r hr => ?_⟩
              simp only [Instr.dsts, List.mem_cons, not_or] at hr
              simp only [Thread.set]
              rw [RegFile.get_set_ne _ pr _ r hr.1]
              exact Thread.setOpt_get _ d _ r hr.2
            | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq)
          hths (t, th') hl
        exact ⟨w1, by rw [show t = t1 from hres.1]; exact hmem, hres.2⟩
    | ldmatrix tr _ _ =>
      rw [hi] at h
      obtain ⟨ths1, hths, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, hres⟩ := mapM_ok (P := fun p q =>
          q.1 = p.1 ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ p.2.instr.dsts → q.2.regs.get r = p.2.th.regs.get r)
        (fun p q hq => by
          cases hw : p.2.instr with
          | ldmatrix _ ds _ =>
            rw [hw] at hq
            obtain ⟨vs, _, hq⟩ := except_bind_ok hq
            simp [pure, Except.pure] at hq; subst hq
            exact ⟨rfl, fun τ r hr => Thread.foldl_set_get ds vs p.2.th r hr⟩
          | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq)
        hths (t, th') hl
      exact ⟨w1, by rw [show t = t1 from hres.1]; exact hmem, hres.2⟩
    | stmatrix tr _ _ _ =>
      rw [hi] at h
      obtain ⟨sh1, hsh1, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      have hgl : sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
        refine forIn_except_preserves (P := fun s : CTAShared 𝕜 => s.global = sh.global ∧ s.inflight = sh.inflight)
          ?_ ?_ ws sh sh1 ⟨rfl, rfl⟩ hsh1
        · intro p a0 a' ha0 hfa
          cases hp : p.2.instr with
          | stmatrix _ src _ _ =>
            rw [hp] at hfa
            obtain ⟨a2, ha2, hfa⟩ := except_bind_ok hfa
            simp [pure, Except.pure] at hfa; subst hfa
            refine forIn_except_preserves (P := fun s : CTAShared 𝕜 => s.global = sh.global ∧ s.inflight = sh.inflight)
              ?_ ?_ src.zipIdx a0 a2 ha0 ha2
            · intro rk b0 b' hb0 hfb
              obtain ⟨b2, hb2, hfb⟩ := except_bind_ok hfb
              simp [pure, Except.pure] at hfb; subst hfb
              refine forIn_except_preserves (P := fun s : CTAShared 𝕜 => s.global = sh.global ∧ s.inflight = sh.inflight)
                ?_ ?_ [0, 1] b0 b2 hb0 hb2
              · intro hv c0 c' hc0 hfc
                cases hvh : (p.2.th.eval (.reg rk.1)).half .w16 (hv == 1) with
                | none => rw [hvh] at hfc; dsimp only at hfc; obtain ⟨_, hbad, _⟩ := except_bind_ok hfc; cases hbad
                | some v =>
                  rw [hvh] at hfc; dsimp only at hfc
                  cases tr <;> (
                    obtain ⟨_, _, hfc⟩ := except_bind_ok hfc
                    obtain ⟨pos, _, hfc⟩ := except_bind_ok hfc
                    cases hwr : c0.write .shared pos .w16 v with
                    | none => rw [hwr] at hfc; dsimp only at hfc; obtain ⟨_, hbad, _⟩ := except_bind_ok hfc; cases hbad
                    | some c1 =>
                      rw [hwr] at hfc; simp [pure, Except.pure] at hfc; subst hfc
                      have hcf := ctashared_write_shared_frame hwr
                      exact ⟨hcf.1.trans hc0.1, hcf.2.trans hc0.2⟩)
              · intro hv c0 c' _ hfc
                cases hvh : (p.2.th.eval (.reg rk.1)).half .w16 (hv == 1) with
                | none => rw [hvh] at hfc; dsimp only at hfc; obtain ⟨_, hbad, _⟩ := except_bind_ok hfc; cases hbad
                | some v =>
                  rw [hvh] at hfc; dsimp only at hfc
                  cases tr <;> (
                    obtain ⟨_, _, hfc⟩ := except_bind_ok hfc
                    obtain ⟨pos, _, hfc⟩ := except_bind_ok hfc
                    cases hwr : c0.write .shared pos .w16 v with
                    | none => rw [hwr] at hfc; dsimp only at hfc; obtain ⟨_, hbad, _⟩ := except_bind_ok hfc; cases hbad
                    | some c1 => rw [hwr] at hfc; simp [pure, Except.pure] at hfc)
            · intro rk b0 b' _ hfb
              obtain ⟨_, _, hfb⟩ := except_bind_ok hfb
              simp [pure, Except.pure] at hfb
          | _ => rw [hp] at hfa; simp [throw, throwThe, MonadExceptOf.throw] at hfa
        · intro p a0 a' _ hfa
          cases hp : p.2.instr with
          | stmatrix _ src _ _ =>
            rw [hp] at hfa
            obtain ⟨_, _, hfa⟩ := except_bind_ok hfa
            simp [pure, Except.pure] at hfa
          | _ => rw [hp] at hfa; simp [throw, throwThe, MonadExceptOf.throw] at hfa
      refine ⟨hgl.1, hgl.2, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp hl
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact ⟨w1, hmem, fun _ _ _ => rfl⟩
    | warpSync _ =>
      rw [hi] at h; simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp hl
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact ⟨w1, hmem, fun _ _ _ => rfl⟩
    | vote mode _ _ _ =>
      rw [hi] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨ths1, hths, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, hres⟩ := mapM_ok (P := fun p q =>
          q.1 = p.1 ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ p.2.instr.dsts → q.2.regs.get r = p.2.th.regs.get r)
        (fun p q hq => by
          cases hw : p.2.instr with
          | vote _ d _ _ =>
            rw [hw] at hq; simp [pure, Except.pure] at hq; subst hq
            exact ⟨rfl, fun τ r hr => RegFile.get_set_ne _ d _ r (by simpa [Instr.dsts] using hr)⟩
          | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq)
        hths (t, th') hl
      exact ⟨w1, by rw [show t = t1 from hres.1]; exact hmem, hres.2⟩
    | ballot _ _ _ =>
      rw [hi] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨ths1, hths, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, hres⟩ := mapM_ok (P := fun p q =>
          q.1 = p.1 ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ p.2.instr.dsts → q.2.regs.get r = p.2.th.regs.get r)
        (fun p q hq => by
          cases hw : p.2.instr with
          | ballot d _ _ =>
            rw [hw] at hq; simp [pure, Except.pure] at hq; subst hq
            exact ⟨rfl, fun τ r hr => RegFile.get_set_ne _ d _ r (by simpa [Instr.dsts] using hr)⟩
          | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq)
        hths (t, th') hl
      exact ⟨w1, by rw [show t = t1 from hres.1]; exact hmem, hres.2⟩
    | redux op abs ty _ _ _ =>
      rw [hi] at h
      obtain ⟨vals, _, h⟩ := except_bind_ok h
      have hredux_r : ∃ rv, (do
            let ths ← ws.mapM (m := Except String) (fun (p : Nat × Waiting 𝕜) => do
              let .redux _ _ _ d _ _ := p.2.instr | throw "mixed warp collective"
              pure (p.1, p.2.th.set d rv))
            pure (ths, sh)) = .ok (ths, sh') := by
        by_cases htb : ty.basic = .f
        · simp only [htb, ↓reduceIte] at h
          cases h1 : List.mapM (FP.scalar .f32) vals with
          | none => rw [h1] at h; obtain ⟨_, hb, _⟩ := except_bind_ok h; cases hb
          | some xs =>
            rw [h1] at h; dsimp only at h
            cases h2 : (if abs = true then List.mapM (FP.un .abs) xs else some xs) with
            | none => rw [h2] at h; obtain ⟨_, hb, _⟩ := except_bind_ok h; cases hb
            | some xs2 =>
              rw [h2] at h; dsimp only at h
              split at h
              · obtain ⟨rv, _, h⟩ := except_bind_ok h; exact ⟨rv, h⟩
              · obtain ⟨_, hb, _⟩ := except_bind_ok h; cases hb
        · simp only [htb, ↓reduceIte] at h
          cases h1 : List.mapM (fun x => Val.bits? .w32 x) vals with
          | none => rw [h1] at h; obtain ⟨_, hb, _⟩ := except_bind_ok h; cases hb
          | some zs =>
            rw [h1] at h; dsimp only at h
            split at h
            · obtain ⟨rv, _, h⟩ := except_bind_ok h; exact ⟨rv, h⟩
            · obtain ⟨_, hb, _⟩ := except_bind_ok h; cases hb
      obtain ⟨rv, h⟩ := hredux_r
      obtain ⟨ths1, hths, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, hres⟩ := mapM_ok (P := fun p q =>
          q.1 = p.1 ∧ ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ p.2.instr.dsts → q.2.regs.get r = p.2.th.regs.get r)
        (fun p q hq => by
          cases hw : p.2.instr with
          | redux _ _ _ d _ _ =>
            rw [hw] at hq; simp [pure, Except.pure] at hq; subst hq
            exact ⟨rfl, fun τ r hr => RegFile.get_set_ne _ d _ r (by simpa [Instr.dsts] using hr)⟩
          | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq)
        hths (t, th') hl
      exact ⟨w1, by rw [show t = t1 from hres.1]; exact hmem, hres.2⟩
    | bar sync _ _ =>
      rw [hi] at h
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      cases hba : w₀.barId? with
      | none => rw [hba] at h; cases h
      | some a =>
        rw [hba] at h; dsimp only at h
        obtain ⟨_, h⟩ := except_if_throw_ok h
        obtain ⟨_, h⟩ := except_if_throw_ok h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨rfl, rfl, fun t th' hl => ?_⟩
        obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp hl
        injection heq with ht1 hth1; subst ht1; subst hth1
        exact ⟨w1, hmem, fun _ _ _ => by cases sync <;> rfl⟩
    | clusterArrive _ =>
      rw [hi] at h; dsimp only at h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp hl
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact ⟨w1, hmem, fun _ _ _ => rfl⟩
    | clusterWait =>
      rw [hi] at h; dsimp only at h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp hl
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact ⟨w1, hmem, fun _ _ _ => rfl⟩
    | mmaSync shape ty _ _ _ _ f16Acc =>
      rw [hi] at h
      obtain ⟨lanes, hlanes, h⟩ := except_bind_ok h
      have hlanes_ok : ∀ ln ∈ lanes, (t₀ / 32 * 32 + ln.1, ln.2.1) ∈ ws ∧
          ln.2.1.instr.dsts = ln.2.2.1.map fun d => (B32, d.idx) := by
        intro ln hln
        obtain ⟨l, _, hres⟩ := mapM_ok (P := fun l ln =>
            (t₀ / 32 * 32 + l, ln.2.1) ∈ ws ∧ ln.1 = l ∧
            ln.2.1.instr.dsts = ln.2.2.1.map fun d => (B32, d.idx))
          (fun l ln hq => by
            cases hfind : ws.find? (·.1 = t₀ / 32 * 32 + l) with
            | none => simp [hfind, throw, throwThe, MonadExceptOf.throw] at hq
            | some p =>
              rw [hfind] at hq; dsimp only at hq
              have hpmem := List.mem_of_find?_eq_some hfind
              have hpeq : p.1 = t₀ / 32 * 32 + l :=
                of_decide_eq_true (List.find?_some (p := fun x : Nat × Waiting 𝕜 => decide (x.1 = t₀ / 32 * 32 + l)) hfind)
              cases hw : p.2.instr with
              | mmaSync _ _ d _ _ _ _ =>
                rw [hw] at hq; simp [pure, Except.pure] at hq; subst hq
                exact ⟨by rw [← hpeq]; exact hpmem, rfl, by simp [hw, Instr.dsts]⟩
              | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq)
          hlanes ln hln
        exact ⟨by rw [show ln.1 = l from hres.2.1]; exact hres.1, hres.2.2⟩
      obtain ⟨_, _, h⟩ := except_bind_ok h
      obtain ⟨ths1, hths, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, rfl, fun t th' hl => ?_⟩
      obtain ⟨ln, hln, hres⟩ := mapM_ok (P := fun ln q =>
          q.1 = t₀ / 32 * 32 + ln.1 ∧
          ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ ln.2.2.1.map (fun d => (B32, d.idx)) →
            q.2.regs.get r = ln.2.1.th.regs.get r)
        (fun ln q hq => by
          obtain ⟨sums, _, hq⟩ := except_bind_ok hq
          have hvs_ex : ∃ vs, (if f16Acc then
              (List.range 2).mapM (m := Except String) fun j => do
                let some dr := ln.2.2.1[j]? | throw "mma.sync: an accumulator is missing"
                pure (dr, Val.pair (.num .fp16 sums[2 * j]!) (.num .fp16 sums[2 * j + 1]!))
            else (List.range 4).mapM (m := Except String) fun i => do
                let some dr := ln.2.2.1[i]? | throw "mma.sync: an accumulator is missing"
                pure (dr, Val.num .fp32 sums[i]!)) = .ok vs ∧
              (pure (t₀ / 32 * 32 + ln.1, vs.foldl (fun th (r, v) => th.set r v) ln.2.1.th) : Except String _) = .ok q := by
            cases f16Acc <;> exact except_bind_ok hq
          obtain ⟨vs, hvs, hq⟩ := hvs_ex
          simp [pure, Except.pure] at hq; subst hq
          have hvs_in : ∀ p ∈ vs, p.1 ∈ ln.2.2.1 := by
            intro p hp
            cases f16Acc with
            | true =>
              obtain ⟨j, _, hj⟩ := mapM_ok (P := fun j p => p.1 ∈ ln.2.2.1) (fun j p hjp => by
                cases hd : ln.2.2.1[j]? with
                | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at hjp
                | some dr =>
                  simp [hd, pure, Except.pure] at hjp; subst hjp
                  exact List.mem_of_getElem? hd) hvs p hp
              exact hj
            | false =>
              obtain ⟨i, _, hi⟩ := mapM_ok (P := fun i p => p.1 ∈ ln.2.2.1) (fun i p hip => by
                cases hd : ln.2.2.1[i]? with
                | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at hip
                | some dr =>
                  simp [hd, pure, Except.pure] at hip; subst hip
                  exact List.mem_of_getElem? hd) hvs p hp
              exact hi
          refine ⟨rfl, fun τ r hr => ?_⟩
          have hfold : ∀ (l : List (Reg B32 × Val 𝕜)) (th0 : Thread 𝕜),
              (∀ p ∈ l, p.1 ∈ ln.2.2.1) →
              (l.foldl (fun th x => th.set x.1 x.2) th0).regs.get r = th0.regs.get r := by
            intro l
            induction l with
            | nil => intro th0 _; rfl
            | cons x xs ih =>
              intro th0 hx
              simp only [List.foldl_cons]
              rw [ih _ (fun q hq => hx q (List.mem_cons_of_mem _ hq))]
              exact RegFile.get_set_ne _ x.1 x.2 r fun heq =>
                hr (List.mem_map.mpr ⟨x.1, hx x List.mem_cons_self, heq.symm⟩)
          exact hfold vs ln.2.1.th hvs_in)
        hths (t, th') hl
      have ⟨hmem, hdsts⟩ := hlanes_ok ln hln
      exact ⟨ln.2.1, by rw [show t = t₀ / 32 * 32 + ln.1 from hres.1]; exact hmem, fun τ r hr => hres.2 τ r (hdsts ▸ hr)⟩
    | _ => rw [hi] at h; simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem execWgmma_frame {AllowWrite AllowRead : Addr → Width → Prop}
    {asyncDsts : List (Ty × Nat)} {ws : List (Nat × Waiting 𝕜)}
    {sh sh' : CTAShared 𝕜} {ths : List (Nat × Thread 𝕜)}
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hwg : ∀ p ∈ ws, match p.2.instr with
      | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ asyncDsts
      | _ => True)
    (h : execWgmma ws sh = .ok (ths, sh')) :
    sh'.global = sh.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    (∀ t th', ths.lookup t = some th' →
      ∃ w, (t, w) ∈ ws ∧ th'.regs = w.th.regs) := by
  unfold execWgmma at h
  cases hhd : ws.head? with
  | none =>
    rw [hhd] at h; simp [pure, Except.pure] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hinf, fun _ _ hl => by simp at hl⟩
  | some p0 =>
    rw [hhd] at h; dsimp only at h
    have hp0mem : p0 ∈ ws := List.mem_of_head? hhd
    rcases p0 with ⟨t₀, w₀⟩
    cases hi : w₀.instr with
    | wgmmaFence =>
      rw [hi] at h; simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, hinf, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact ⟨w1, hmem, rfl⟩
    | wgmmaCommit =>
      rw [hi] at h; simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_, fun t th' hl => ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hy' := hinf y hy
        cases y <;> exact hy'
      · obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
        injection heq with ht1 hth1; subst ht1; subst hth1
        exact ⟨w1, hmem, rfl⟩
    | wgmmaWait n =>
      rw [hi] at h; simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, hinf, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact ⟨w1, hmem, rfl⟩
    | wgmma shape ty d a b sc negA negB transA transB =>
      rw [hi] at h
      have hd_in : ∀ r ∈ d.map (·.idx), (B32, r) ∈ asyncDsts := by
        have h0 := hwg (t₀, w₀) hp0mem
        rw [hi] at h0
        intro r hr; obtain ⟨reg, hreg, rfl⟩ := List.mem_map.mp hr; exact h0 reg hreg
      obtain ⟨vals, _, h⟩ := except_bind_ok h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      obtain ⟨ths1, hths, h⟩ := except_bind_ok h
      have hths_regs : ∀ t th', ths1.lookup t = some th' →
          ∃ w, (t, w) ∈ ws ∧ th'.regs = w.th.regs := by
        intro t th' hl
        obtain ⟨⟨t1, w1⟩, hmem, hres⟩ := mapM_ok (P := fun p q =>
            q.1 = p.1 ∧ q.2.regs = p.2.th.regs)
          (fun p q hq => by
            obtain ⟨_, hq⟩ := except_if_throw_ok hq
            obtain ⟨_, hq⟩ := except_if_throw_ok hq
            obtain ⟨_, hq⟩ := except_if_throw_ok hq
            obtain ⟨_, hq⟩ := except_if_throw_ok hq
            simp [pure, Except.pure] at hq; subst hq; exact ⟨rfl, rfl⟩)
          hths (t, th') (mem_of_lookup_some hl)
        exact ⟨w1, by rw [show t = t1 from hres.1]; exact hmem, hres.2⟩
      cases hf : sh.inflight.findIdx? _ with
      | none =>
        rw [hf] at h; simp [pure, Except.pure, bind, Except.bind] at h; rcases h with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_, hths_regs⟩
        intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hinf x hx; exact hd_in
      | some j =>
        rw [hf] at h; dsimp only at h
        cases hj : sh.inflight[j]? with
        | none =>
          rw [hj] at h; simp [pure, Except.pure, bind, Except.bind] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, hinf, hths_regs⟩
        | some opj =>
          rw [hj] at h
          cases opj with
          | wgmma _ _ spec' parts =>
            obtain ⟨_, h⟩ := except_if_throw_ok h
            obtain ⟨_, h⟩ := except_if_throw_ok h
            simp [pure, Except.pure, bind, Except.bind] at h; rcases h with ⟨rfl, rfl⟩
            refine ⟨rfl, ?_, hths_regs⟩
            intro x hx
            rcases List.mem_or_eq_of_mem_set hx with hx | rfl
            · exact hinf x hx
            · exact hd_in
          | _ =>
            simp [pure, Except.pure, bind, Except.bind] at h; rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, hinf, hths_regs⟩
    | _ => rw [hi] at h; simp [throw, throwThe, MonadExceptOf.throw] at h

private theorem allocOp_frame {op : PairOp} {rs dsts : List Nat} {sh sh' : CTAShared 𝕜}
    (h : allocOp op rs dsts sh = .ok sh') :
    sh'.global = sh.global ∧ sh'.inflight = sh.inflight := by
  unfold allocOp at h
  cases op with
  | alloc _ n =>
    dsimp only at h
    obtain ⟨_, h⟩ := except_if_throw_ok h
    obtain ⟨_, h⟩ := except_if_throw_ok h
    obtain ⟨_, h⟩ := except_if_throw_ok h
    cases hf : freeRangeIn sh rs n with
    | none => rw [hf] at h; cases h
    | some c => rw [hf] at h; simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩
  | dealloc a n =>
    dsimp only at h
    obtain ⟨_, h⟩ := except_if_throw_ok h
    simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩
  | relinquish =>
    simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

private theorem execTc_frame {L : Launch 𝕜} {AllowWrite AllowRead : Addr → Width → Prop}
    {asyncDsts : List (Ty × Nat)} {ws : List (Nat × Waiting 𝕜)}
    {sh sh' : CTAShared 𝕜} {ths : List (Nat × Thread 𝕜)}
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (htc : ∀ p ∈ ws, match p.2.instr with
      | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ asyncDsts
      | _ => True)
    (h : execTc L ws sh = .ok (ths, sh')) :
    sh'.global = sh.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    (∀ t th', ths.lookup t = some th' →
      ∃ w, (t, w) ∈ ws ∧ th'.regs = w.th.regs) := by
  unfold execTc at h
  cases hhd : ws.head? with
  | none =>
    rw [hhd] at h; simp [pure, Except.pure] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hinf, fun _ _ hl => by simp at hl⟩
  | some p0 =>
    rw [hhd] at h; dsimp only at h
    have hp0mem : p0 ∈ ws := List.mem_of_head? hhd
    rcases p0 with ⟨t₀, w₀⟩
    have hmap_ths : ∀ t th', (ws.map fun (t, w) => (t, w.th)).lookup t = some th' →
        ∃ w, (t, w) ∈ ws ∧ th'.regs = w.th.regs := by
      intro t th' hl
      obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact ⟨w1, hmem, rfl⟩
    cases hi : w₀.instr with
    | tcAlloc pair _ _ | tcDealloc pair _ _ | tcRelinquish pair =>
      rw [hi] at h
      cases pair with
      | false =>
        obtain ⟨op, _, h⟩ := except_bind_ok h
        obtain ⟨sh1, hal, h⟩ := except_bind_ok h
        simp [pure, Except.pure] at h
        rcases h with ⟨rfl, rfl⟩
        have hgl := allocOp_frame hal
        exact ⟨hgl.1, hgl.2 ▸ hinf, hmap_ths⟩
      | true =>
        obtain ⟨_, h⟩ := except_if_throw_ok h
        obtain ⟨op, _, h⟩ := except_bind_ok h
        cases hp1 : pairHalfIdx sh _ _ with
        | some j =>
          rw [hp1] at h; dsimp only at h
          cases hj : sh.pairHalves[j]? with
          | none => rw [hj] at h; cases h
          | some ph =>
            rw [hj] at h; dsimp only at h
            obtain ⟨_, h⟩ := except_if_throw_ok h
            simp [pure, Except.pure] at h; rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, hinf, hmap_ths⟩
        | none =>
          rw [hp1] at h; dsimp only at h
          cases hp2 : pairHalfIdx sh _ _ with
          | none =>
            rw [hp2] at h; simp [pure, Except.pure] at h; rcases h with ⟨rfl, rfl⟩
            exact ⟨rfl, hinf, fun _ _ hl => by simp at hl⟩
          | some j =>
            rw [hp2] at h; dsimp only at h
            cases hj : sh.pairHalves[j]? with
            | none => rw [hj] at h; cases h
            | some ph =>
              rw [hj] at h; dsimp only at h
              obtain ⟨_, h⟩ := except_if_throw_ok h
              obtain ⟨sh1, hal, h⟩ := except_bind_ok h
              simp [pure, Except.pure] at h
              rcases h with ⟨rfl, rfl⟩
              have hgl := allocOp_frame hal
              exact ⟨hgl.1, hgl.2 ▸ hinf, hmap_ths⟩
    | tcLd shape d _ split =>
      rw [hi] at h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      obtain ⟨pos, _, h⟩ := except_bind_ok h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      simp [pure, Except.pure] at h; rcases h with ⟨rfl, rfl⟩
      have hd_in : ∀ r ∈ d.map (·.idx), (B32, r) ∈ asyncDsts := by
        have h0 := htc (t₀, w₀) hp0mem
        rw [hi] at h0
        intro r hr; obtain ⟨reg, hreg, rfl⟩ := List.mem_map.mp hr; exact h0 reg hreg
      refine ⟨rfl, ?_, fun t th' hl => ?_⟩
      · intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hinf x hx
        · exact hd_in
      · obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
        injection heq with ht1 hth1; subst ht1; subst hth1
        exact ⟨w1, hmem, rfl⟩
    | tcSt shape _ split ss =>
      rw [hi] at h
      obtain ⟨pos, _, h⟩ := except_bind_ok h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      simp [pure, Except.pure] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_, fun t th' hl => ?_⟩
      · intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hinf x hx
        · trivial
      · obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
        injection heq with ht1 hth1; subst ht1; subst hth1
        exact ⟨w1, hmem, rfl⟩
    | tcWait ld =>
      rw [hi] at h; simp [pure, Except.pure] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, hinf, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, w1⟩, hmem, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact ⟨w1, hmem, rfl⟩
    | _ => rw [hi] at h; simp [throw, throwThe, MonadExceptOf.throw] at h

/-- `execWarp` never modifies `sh.global`, preserves `AsyncOpAllowed` on `sh.inflight`,
and modifies each participating lane's registers only within its instruction's `dsts`. -/
theorem execWarp_frame {L : Launch 𝕜} {AllowWrite AllowRead : Addr → Width → Prop}
    {asyncDsts : List (Ty × Nat)} {ws : List (Nat × Waiting 𝕜)}
    {sh sh' : CTAShared 𝕜} {ths : List (Nat × Thread 𝕜)}
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hasync : ∀ p ∈ ws, match p.2.instr with
      | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ asyncDsts
      | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ asyncDsts
      | _ => True)
    (h : execWarp L ws sh = .ok (ths, sh')) :
    sh'.global = sh.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    (∀ t th', ths.lookup t = some th' →
      ∃ w, (t, w) ∈ ws ∧
        ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ w.instr.dsts → th'.regs.get r = w.th.regs.get r) := by
  have hwg : ∀ p ∈ ws, match p.2.instr with
      | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ asyncDsts
      | _ => True := fun p hp => by
    have hp' := hasync p hp
    cases hw : p.2.instr <;> rw [hw] at hp' <;> first | exact hp' | trivial
  have htc : ∀ p ∈ ws, match p.2.instr with
      | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ asyncDsts
      | _ => True := fun p hp => by
    have hp' := hasync p hp
    cases hw : p.2.instr <;> rw [hw] at hp' <;> first | exact hp' | trivial
  unfold execWarp at h
  cases hhd : ws.head? with
  | none =>
    rw [hhd] at h; simp [pure, Except.pure] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, hinf, fun _ _ hl => by simp at hl⟩
  | some p0 =>
    rw [hhd] at h; dsimp only at h
    rcases p0 with ⟨t₀, w₀⟩
    cases hi : w₀.instr with
    | wgmma _ _ _ _ _ _ _ _ _ _ =>
      rw [hi] at h; dsimp only at h
      obtain ⟨_, h⟩ := except_if_throw_ok' h
      obtain ⟨hgl, hinf', hreg⟩ := execWgmma_frame hinf hwg h
      exact ⟨hgl, hinf', fun t th' hl => by
        obtain ⟨w, hm, hr⟩ := hreg t th' hl; exact ⟨w, hm, fun _ _ _ => by rw [hr]⟩⟩
    | wgmmaFence | wgmmaCommit | wgmmaWait _ =>
      rw [hi] at h
      obtain ⟨hgl, hinf', hreg⟩ := execWgmma_frame hinf hwg h
      exact ⟨hgl, hinf', fun t th' hl => by
        obtain ⟨w, hm, hr⟩ := hreg t th' hl; exact ⟨w, hm, fun _ _ _ => by rw [hr]⟩⟩
    | tcAlloc _ _ _ | tcDealloc _ _ _ | tcRelinquish _ | tcLd _ _ _ _ | tcSt _ _ _ _ | tcWait _ =>
      rw [hi] at h
      obtain ⟨hgl, hinf', hreg⟩ := execTc_frame hinf htc h
      exact ⟨hgl, hinf', fun t th' hl => by
        obtain ⟨w, hm, hr⟩ := hreg t th' hl; exact ⟨w, hm, fun _ _ _ => by rw [hr]⟩⟩
    | _ =>
      rw [hi] at h; dsimp only at h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      obtain ⟨_, h⟩ := except_if_throw_ok h
      obtain ⟨res, hpc, h⟩ := except_bind_ok h
      simp [pure, Except.pure] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hgl, hinf', hreg⟩ := performCollective_frame hpc
      refine ⟨hgl, hinf' ▸ hinf, fun t th' hl => ?_⟩
      obtain ⟨⟨t1, th1⟩, hmem, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
      injection heq with ht1 hth1; subst ht1; subst hth1
      exact hreg t1 th1 hmem

/-- `Semantics.pairEarly` preserves `sh.global` and `sh.inflight`. -/
theorem pairEarly_frame {L : Launch 𝕜} {ws : List (Nat × Waiting 𝕜)} {sh sh' : CTAShared 𝕜}
    (h : Semantics.pairEarly L ws sh = some sh') :
    sh'.global = sh.global ∧ sh'.inflight = sh.inflight := by
  unfold Semantics.pairEarly at h
  cases hhd : ws.head? with
  | none => simp [hhd] at h
  | some p0 =>
    rw [hhd] at h
    simp only [bind, Option.bind_eq_some_iff, guard, Option.pure_def] at h
    rcases h with ⟨_, _, _, _, h0, _, _, heq⟩
    by_cases hc : (!h0.done && !h0.early) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at heq; rcases heq with ⟨_, heq⟩; rw [← heq]; exact ⟨rfl, rfl⟩
    · simp [hc] at heq

end OpFrame

/-! ## 3. Small-Step Hoare Soundness over `SGridStep*` -/

section HoareGrid
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A register-file predicate is invariant under updates to `asyncDsts`. -/
def RegInv (asyncDsts : List (Ty × Nat)) (P : RegFile 𝕜 → Prop) : Prop :=
  ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ asyncDsts → rf'.get r = rf.get r) → P rf → P rf'

theorem RegInv.and_guard {asyncDsts : List (Ty × Nat)} {P : RegFile 𝕜 → Prop}
    (hb32 : ∀ p ∈ asyncDsts, p.1 = B32) (hP : RegInv asyncDsts P) (c : Guard) (b : Bool) :
    RegInv asyncDsts (fun rf => P rf ∧ c.holds rf = b) := by
  intro rf rf' hagree ⟨h1, h2⟩
  refine ⟨hP rf rf' hagree h1, ?_⟩
  have hpred : rf'.get c.pred = rf.get c.pred :=
    hagree .pred c.pred fun hmem => by
      have hty := hb32 (.pred, c.pred.idx) hmem
      cases hty
  unfold Guard.holds at h2 ⊢
  rw [hpred]; exact h2

/-- Small-step Hoare triple for a structured PTX statement with loops, warp collectives, and
asynchronous operations (TMA / mbarrier / wgmma / tcgen05). -/
inductive SafeStmt (L : Launch 𝕜) (tid : Nat)
    (AllowWrite AllowRead : Addr → Width → Prop) (asyncDsts : List (Ty × Nat)) :
    (RegFile 𝕜 → Prop) → Stmt → (RegFile 𝕜 → Prop) → Prop where
  | skip {P} :
      RegInv asyncDsts P →
      SafeStmt L tid AllowWrite AllowRead asyncDsts P .skip P
  | seq {P M Q s₁ s₂} :
      SafeStmt L tid AllowWrite AllowRead asyncDsts P s₁ M →
      SafeStmt L tid AllowWrite AllowRead asyncDsts M s₂ Q →
      SafeStmt L tid AllowWrite AllowRead asyncDsts P (.seq s₁ s₂) Q
  | ite {P Q c s₁ s₂} :
      RegInv asyncDsts P →
      SafeStmt L tid AllowWrite AllowRead asyncDsts (fun rf => P rf ∧ c.holds rf = true) s₁ Q →
      SafeStmt L tid AllowWrite AllowRead asyncDsts (fun rf => P rf ∧ c.holds rf = false) s₂ Q →
      SafeStmt L tid AllowWrite AllowRead asyncDsts P (.ite c s₁ s₂) Q
  | doWhile {P I I' Q b c} :
      RegInv asyncDsts P →
      RegInv asyncDsts I →
      RegInv asyncDsts I' →
      RegInv asyncDsts Q →
      (∀ rf, P rf → I rf) →
      SafeStmt L tid AllowWrite AllowRead asyncDsts I b I' →
      (∀ rf, I' rf → c.holds rf = true → I rf) →
      (∀ rf, I' rf → c.holds rf = false → Q rf) →
      SafeStmt L tid AllowWrite AllowRead asyncDsts P (.doWhile b c) Q
  | instr {P Q g} :
      RegInv asyncDsts P →
      RegInv asyncDsts Q →
      (∀ (M₀ : Mem 𝕜) (a : Addr) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
        P th.regs →
        FrameMemInv M₀ AllowWrite a sh.global →
        (∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) →
        execG L tid g th sh = .next th' sh' →
        FrameMemInv M₀ AllowWrite a sh'.global ∧
        (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
        (th'.status ≠ .exited → Q th'.regs)) →
      (g.instr.collective?.isSome = true →
        (∀ rf rf', P rf →
          (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = rf.get r) → Q rf') ∧
        (∀ rf, P rf →
          match g.instr with
          | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ asyncDsts
          | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ asyncDsts
          | _ => True)) →
      SafeStmt L tid AllowWrite AllowRead asyncDsts P (.instr g) Q
  | conseq {P P' Q Q' s} :
      RegInv asyncDsts P →
      RegInv asyncDsts Q →
      (∀ rf, P rf → P' rf) →
      SafeStmt L tid AllowWrite AllowRead asyncDsts P' s Q' →
      (∀ rf, Q' rf → Q rf) →
      SafeStmt L tid AllowWrite AllowRead asyncDsts P s Q
  | existsPre {α : Type} {P Q : α → RegFile 𝕜 → Prop} {s} :
      (∀ x, SafeStmt L tid AllowWrite AllowRead asyncDsts (P x) s (Q x)) →
      SafeStmt L tid AllowWrite AllowRead asyncDsts (fun rf => ∃ x, P x rf) s (fun rf => ∃ x, Q x rf)

theorem SafeStmt.regInv_pre {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {P Q : RegFile 𝕜 → Prop} {s : Stmt}
    (h : SafeStmt L tid AW AR ad P s Q) : RegInv ad P := by
  induction h with
  | skip hP => exact hP
  | seq _ _ ih1 _ => exact ih1
  | ite hP _ _ _ _ => exact hP
  | doWhile hP _ _ _ _ _ _ _ _ => exact hP
  | instr hP _ _ _ => exact hP
  | conseq hP _ _ _ _ _ => exact hP
  | existsPre _ ih =>
    intro rf rf' hagree ⟨x, hx⟩
    exact ⟨x, ih x rf rf' hagree hx⟩

theorem SafeStmt.regInv_post {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {P Q : RegFile 𝕜 → Prop} {s : Stmt}
    (h : SafeStmt L tid AW AR ad P s Q) : RegInv ad Q := by
  induction h with
  | skip hP => exact hP
  | seq _ _ _ ih2 => exact ih2
  | ite _ _ _ ih1 _ => exact ih1
  | doWhile _ _ _ hQ _ _ _ _ _ => exact hQ
  | instr _ hQ _ _ => exact hQ
  | conseq _ hQ _ _ _ _ => exact hQ
  | existsPre _ ih =>
    intro rf rf' hagree ⟨x, hx⟩
    exact ⟨x, ih x rf rf' hagree hx⟩

/-- Pure proposition elimination in preconditions (`φ ∧ P`). -/
theorem SafeStmt.purePre {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {φ : Prop} {P Q : RegFile 𝕜 → Prop} {s : Stmt}
    (hP : RegInv ad P) (hQ : RegInv ad Q)
    (h : φ → SafeStmt L tid AW AR ad P s Q) :
    SafeStmt L tid AW AR ad (fun rf => φ ∧ P rf) s (fun rf => φ ∧ Q rf) := by
  have h1 : SafeStmt L tid AW AR ad (fun rf => ∃ _ : PLift φ, P rf) s (fun rf => ∃ _ : PLift φ, Q rf) :=
    .existsPre (fun x => h x.down)
  exact .conseq
    (fun rf rf' hag ⟨hf, hp⟩ => ⟨hf, hP rf rf' hag hp⟩)
    (fun rf rf' hag ⟨hf, hq⟩ => ⟨hf, hQ rf rf' hag hq⟩)
    (fun _ ⟨hf, hp⟩ => ⟨⟨hf⟩, hp⟩) h1 (fun _ ⟨⟨hf⟩, hq⟩ => ⟨hf, hq⟩)

/-- Unreachable statement (false precondition) satisfies any `RegInv` postcondition. -/
theorem SafeStmt.of_false {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {Q : RegFile 𝕜 → Prop} (hQ : RegInv ad Q) (s : Stmt) :
    SafeStmt L tid AW AR ad (fun _ => False) s Q := by
  have h1 : SafeStmt L tid AW AR ad (fun _ => ∃ _ : Empty, False) s (fun _ => ∃ _ : Empty, False) :=
    .existsPre (fun x => x.elim)
  exact .conseq (fun _ _ _ h => h) hQ (fun _ h => h.elim) h1 (fun _ ⟨x, _⟩ => x.elim)

/-- Continuation safety: every remaining statement in `cont` satisfies its Hoare contract. -/
def SafeCont (L : Launch 𝕜) (tid : Nat) (AW AR : Addr → Width → Prop)
    (ad : List (Ty × Nat)) : List Stmt → RegFile 𝕜 → Prop
  | [], _ => True
  | s :: k, rf =>
      ∃ P Q, P rf ∧ SafeStmt L tid AW AR ad P s Q ∧ ∀ rf', Q rf' → SafeCont L tid AW AR ad k rf'

theorem SafeCont.regInv {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {k : List Stmt} {rf rf' : RegFile 𝕜}
    (hagree : ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ ad → rf'.get r = rf.get r)
    (hk : SafeCont L tid AW AR ad k rf) : SafeCont L tid AW AR ad k rf' := by
  cases k with
  | nil => trivial
  | cons s rest =>
    obtain ⟨P, Q, hP, hs, hcont⟩ := hk
    exact ⟨P, Q, hs.regInv_pre rf rf' hagree hP, hs, hcont⟩

/-- Inversion lemmas for `SafeStmt` modulo `conseq`. -/
theorem SafeStmt.inv_skip {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {P Q : RegFile 𝕜 → Prop}
    (h : SafeStmt L tid AW AR ad P .skip Q) : ∀ rf, P rf → Q rf := by
  generalize hs : Stmt.skip = s at h
  induction h with
  | skip _ => exact fun _ hp => hp
  | conseq _ _ h1 _ h2 ih => exact fun rf hp => h2 rf (ih hs rf (h1 rf hp))
  | existsPre _ ih => exact fun rf ⟨x, hx⟩ => ⟨x, ih x hs rf hx⟩
  | _ => cases hs

theorem SafeStmt.inv_seq {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {P Q : RegFile 𝕜 → Prop} {s₁ s₂ : Stmt}
    (h : SafeStmt L tid AW AR ad P (.seq s₁ s₂) Q) :
    ∃ M, SafeStmt L tid AW AR ad P s₁ M ∧ SafeStmt L tid AW AR ad M s₂ Q := by
  generalize hs : Stmt.seq s₁ s₂ = s at h
  induction h with
  | seq h1 h2 _ _ => cases hs; exact ⟨_, h1, h2⟩
  | conseq hP hQ h1 _ h2 ih =>
    obtain ⟨M, hm1, hm2⟩ := ih hs
    exact ⟨M, .conseq hP hm1.regInv_post h1 hm1 (fun _ h => h),
      .conseq hm2.regInv_pre hQ (fun _ h => h) hm2 h2⟩
  | existsPre _ ih =>
    have hch := fun x => ih x hs
    exact ⟨fun rf => ∃ x, (hch x).choose rf,
      .existsPre (fun x => (hch x).choose_spec.1),
      .existsPre (fun x => (hch x).choose_spec.2)⟩
  | _ => cases hs

theorem SafeStmt.inv_ite {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} (hb32 : ∀ p ∈ ad, p.1 = B32)
    {P Q : RegFile 𝕜 → Prop} {c : Guard} {s₁ s₂ : Stmt}
    (h : SafeStmt L tid AW AR ad P (.ite c s₁ s₂) Q) :
    SafeStmt L tid AW AR ad (fun rf => P rf ∧ c.holds rf = true) s₁ Q ∧
    SafeStmt L tid AW AR ad (fun rf => P rf ∧ c.holds rf = false) s₂ Q := by
  generalize hs : Stmt.ite c s₁ s₂ = s at h
  induction h with
  | ite _ h1 h2 _ _ => cases hs; exact ⟨h1, h2⟩
  | conseq hP hQ h1 _ h2 ih =>
    obtain ⟨ht, hf⟩ := ih hs
    exact ⟨.conseq (hP.and_guard hb32 c true) hQ (fun rf ⟨hp, hc⟩ => ⟨h1 rf hp, hc⟩) ht h2,
      .conseq (hP.and_guard hb32 c false) hQ (fun rf ⟨hp, hc⟩ => ⟨h1 rf hp, hc⟩) hf h2⟩
  | @existsPre _ P' Q' _ hxs ih =>
    have hP : RegInv ad (fun rf => ∃ x, P' x rf) := (SafeStmt.existsPre hxs).regInv_pre
    have hQ : RegInv ad (fun rf => ∃ x, Q' x rf) := (SafeStmt.existsPre hxs).regInv_post
    exact ⟨.conseq (hP.and_guard hb32 c true) hQ (fun rf ⟨⟨x, hx⟩, hc⟩ => ⟨x, hx, hc⟩)
        (.existsPre (fun x => (ih x hs).1)) (fun _ hx => hx),
      .conseq (hP.and_guard hb32 c false) hQ (fun rf ⟨⟨x, hx⟩, hc⟩ => ⟨x, hx, hc⟩)
        (.existsPre (fun x => (ih x hs).2)) (fun _ hx => hx)⟩
  | _ => cases hs

theorem SafeStmt.inv_doWhile {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} (hb32 : ∀ p ∈ ad, p.1 = B32)
    {P Q : RegFile 𝕜 → Prop} {b : Stmt} {c : Guard}
    (h : SafeStmt L tid AW AR ad P (.doWhile b c) Q) :
    ∃ M, SafeStmt L tid AW AR ad P b M ∧
      SafeStmt L tid AW AR ad M (.ite c (.doWhile b c) .skip) Q := by
  generalize hs : Stmt.doWhile b c = s at h
  induction h with
  | doWhile hP hI hI' hQ hPI hb hback hexit _ =>
    cases hs
    refine ⟨_, .conseq hP hI' hPI hb (fun _ x => x),
      .ite hI'
        (.conseq (hI'.and_guard hb32 c true) hQ (fun rf ⟨hi, hc⟩ => hback rf hi hc)
          (.doWhile hI hI hI' hQ (fun _ x => x) hb hback hexit) (fun _ x => x))
        (.conseq (hI'.and_guard hb32 c false) hQ (fun rf ⟨hi, hc⟩ => hexit rf hi hc)
          (.skip hQ) (fun _ x => x))⟩
  | conseq hP hQ h1 _ h2 ih =>
    obtain ⟨M, hm1, hm2⟩ := ih hs
    exact ⟨M, .conseq hP hm1.regInv_post h1 hm1 (fun _ x => x),
      .conseq hm2.regInv_pre hQ (fun _ x => x) hm2 h2⟩
  | existsPre _ ih =>
    have hch := fun x => ih x hs
    exact ⟨fun rf => ∃ x, (hch x).choose rf,
      .existsPre (fun x => (hch x).choose_spec.1),
      .existsPre (fun x => (hch x).choose_spec.2)⟩
  | _ => cases hs

theorem SafeStmt.inv_instr {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {P Q : RegFile 𝕜 → Prop} {g : GInstr}
    (h : SafeStmt L tid AW AR ad P (.instr g) Q) :
    (∀ (M₀ : Mem 𝕜) (a : Addr) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
      P th.regs →
      FrameMemInv M₀ AW a sh.global →
      (∀ x ∈ sh.inflight, AsyncOpAllowed AW AR ad x) →
      execG L tid g th sh = .next th' sh' →
      FrameMemInv M₀ AW a sh'.global ∧
      (∀ x ∈ sh'.inflight, AsyncOpAllowed AW AR ad x) ∧
      (th'.status ≠ .exited → Q th'.regs)) ∧
    (g.instr.collective?.isSome = true →
      (∀ rf rf', P rf →
        (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = rf.get r) → Q rf') ∧
      (∀ rf, P rf →
        match g.instr with
        | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | _ => True)) := by
  generalize hs : Stmt.instr g = s at h
  induction h with
  | instr _ _ hseq hcol => cases hs; exact ⟨hseq, hcol⟩
  | conseq _ _ h1 _ h2 ih =>
    obtain ⟨hseq, hcol⟩ := ih hs
    refine ⟨fun M₀ a th th' sh sh' hP hmem hinf hex => ?_, fun hc => ?_⟩
    · obtain ⟨hm', hi', hq'⟩ := hseq M₀ a th th' sh sh' (h1 _ hP) hmem hinf hex
      exact ⟨hm', hi', fun hne => h2 _ (hq' hne)⟩
    · obtain ⟨hreg, ha⟩ := hcol hc
      exact ⟨fun rf rf' hP hag => h2 _ (hreg rf rf' (h1 _ hP) hag), fun rf hP => ha rf (h1 _ hP)⟩
  | existsPre _ ih =>
    refine ⟨fun M₀ a th th' sh sh' ⟨x, hx⟩ hmem hinf hex => ?_, fun hc => ?_⟩
    · obtain ⟨hm', hi', hq'⟩ := (ih x hs).1 M₀ a th th' sh sh' hx hmem hinf hex
      exact ⟨hm', hi', fun hne => ⟨x, hq' hne⟩⟩
    · exact ⟨fun rf rf' ⟨x, hx⟩ hag => ⟨x, ((ih x hs).2 hc).1 rf rf' hx hag⟩,
        fun rf ⟨x, hx⟩ => ((ih x hs).2 hc).2 rf hx⟩
  | _ => cases hs

/-- Global-free `Stmt` rule: ANY footprint-non-global `Stmt` whose async destinations are in `ad`
satisfies `SafeStmt` for `RegInv` predicates preserving all registers outside `stmtDsts s`. -/
theorem SafeStmt.of_nonGlobal {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} (hb32 : ∀ p ∈ ad, p.1 = B32)
    (s : Stmt) (hng : stmtIsFootprintNonGlobal s = true)
    (had : ∀ p ∈ stmtAsyncDsts s, p ∈ ad)
    {P : RegFile 𝕜 → Prop} (hP : RegInv ad P)
    (hinv : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s → rf'.get r = rf.get r) → P rf → P rf') :
    SafeStmt L tid AW AR ad P s P := by
  induction s with
  | skip => exact .skip hP
  | seq s₁ s₂ ih1 ih2 =>
    simp only [stmtIsFootprintNonGlobal, Bool.and_eq_true] at hng
    have had1 : ∀ p ∈ stmtAsyncDsts s₁, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s₂, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    have hinv1 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s₁ → rf'.get r = rf.get r) → P rf → P rf' :=
      fun rf rf' h => hinv rf rf' fun τ r hr => h τ r fun h1 => hr (List.mem_append_left _ h1)
    have hinv2 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s₂ → rf'.get r = rf.get r) → P rf → P rf' :=
      fun rf rf' h => hinv rf rf' fun τ r hr => h τ r fun h2 => hr (List.mem_append_right _ h2)
    exact .seq (ih1 hng.1 had1 hinv1) (ih2 hng.2 had2 hinv2)
  | ite c s₁ s₂ ih1 ih2 =>
    simp only [stmtIsFootprintNonGlobal, Bool.and_eq_true] at hng
    have had1 : ∀ p ∈ stmtAsyncDsts s₁, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s₂, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    have hinv1 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s₁ → rf'.get r = rf.get r) → P rf → P rf' :=
      fun rf rf' h => hinv rf rf' fun τ r hr => h τ r fun h1 => hr (List.mem_append_left _ h1)
    have hinv2 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s₂ → rf'.get r = rf.get r) → P rf → P rf' :=
      fun rf rf' h => hinv rf rf' fun τ r hr => h τ r fun h2 => hr (List.mem_append_right _ h2)
    exact .ite hP
      (.conseq (hP.and_guard hb32 c true) hP (fun _ h => h.1) (ih1 hng.1 had1 hinv1) (fun _ h => h))
      (.conseq (hP.and_guard hb32 c false) hP (fun _ h => h.1) (ih2 hng.2 had2 hinv2) (fun _ h => h))
  | doWhile b c ih =>
    exact .doWhile hP hP hP hP (fun _ h => h) (ih hng had hinv) (fun _ h _ => h) (fun _ h _ => h)
  | instr g =>
    refine .instr hP hP ?_ ?_
    · intro M₀ a th th' sh sh' hPre hmem hinf hex
      have hex_cases : (∃ th1, exec L tid g.instr th sh = .next th1 sh' ∧ th'.regs = th1.regs) ∨
          (sh' = sh ∧ th'.regs = th.regs) := by
        rcases SymRegs.execG_next hex with ⟨_, th1, hex', hregs⟩ | ⟨hgf, hregs⟩
        · exact Or.inl ⟨th1, hex', hregs⟩
        · unfold execG at hex
          cases hg : g.guard with
          | none => simp [hg] at hgf
          | some gd =>
            rw [hg] at hgf hex
            simp only [Option.all_some] at hgf
            simp only [hgf, Bool.false_eq_true, ↓reduceIte, Outcome.next.injEq] at hex
            exact Or.inr ⟨hex.2.symm, hregs⟩
      rcases hex_cases with ⟨th1, hex', hregs⟩ | ⟨hsh', hregs⟩
      · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
        refine ⟨hgl ▸ hmem, hinf', fun _ => hinv th.regs th'.regs (fun τ r hr => by
          rw [hregs]; exact exec_frame hex' r hr) hPre⟩
      · subst hsh'; exact ⟨hmem, hinf, fun _ => by rw [hregs]; exact hPre⟩
    · intro _
      refine ⟨fun rf rf' hPre hag => hinv rf rf' hag hPre, fun _ _ => ?_⟩
      cases hi : g.instr <;> simp only [stmtAsyncDsts, hi] at had ⊢ <;> try trivial
      · intro r hr; exact had (B32, r.idx) (List.mem_map.mpr ⟨r, hr, rfl⟩)
      · intro r hr; exact had (B32, r.idx) (List.mem_map.mpr ⟨r, hr, rfl⟩)

/-- Grid-level invariant preserved by every `SGridStep`:
1. `FrameMemInv M₀ AllowWrite a g.global` (hence `g.global.rd a = M₀.rd a`),
2. every in-flight `AsyncOp` in every CTA satisfies `AsyncOpAllowed AllowWrite AllowRead asyncDsts`,
3. every non-exited thread of every CTA satisfies `SafeCont`. -/
structure GridFootprintInv {m n : Nat} (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (AllowWrite AllowRead : Addr → Width → Prop) (asyncDsts : List (Ty × Nat))
    (a : Addr) (g : SGridConfig 𝕜 m n) : Prop where
  mem : FrameMemInv M₀ AllowWrite a g.global
  inflight : ∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts op
  threads : ∀ (c : Fin m) (i : Fin n),
    ((g.ctas c).threads i).th.status ≠ .exited →
    SafeCont (L.cta c.val) i.val AllowWrite AllowRead asyncDsts
      ((g.ctas c).threads i).cont ((g.ctas c).threads i).th.regs

/-- One `SCTAStep` preserves `FrameMemInv`, `AsyncOpAllowed`, and `SafeCont` for all threads in the CTA. -/
theorem sctaStep_preserves_footprint {n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)} {a : Addr}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    {s s' : SCTAConfig 𝕜 n} (hstep : SCTAStep L s s')
    (hmem : FrameMemInv M₀ AW a s.sh.global)
    (hinf : ∀ op ∈ s.sh.inflight, AsyncOpAllowed AW AR ad op)
    (hth : ∀ i : Fin n, (s.threads i).th.status ≠ .exited →
      SafeCont L i.val AW AR ad (s.threads i).cont (s.threads i).th.regs) :
    FrameMemInv M₀ AW a s'.sh.global ∧
    (∀ op ∈ s'.sh.inflight, AsyncOpAllowed AW AR ad op) ∧
    (∀ i : Fin n, (s'.threads i).th.status ≠ .exited →
      SafeCont L i.val AW AR ad (s'.threads i).cont (s'.threads i).th.regs) := by
  cases hstep with
  | thread hstep =>
    rename_i i t' sh'
    unfold SCTAConfig.step? at hstep
    split_ifs at hstep with hrun
    have hne : (s.threads i).th.status ≠ .exited := by rw [hrun]; decide
    have hci := hth i hne
    cases hc : (s.threads i).cont with
    | nil => simp [sexec, hc] at hstep
    | cons st k =>
      rw [hc] at hci
      obtain ⟨P, Q, hP, hst, hk⟩ := hci
      unfold sexec at hstep; rw [hc] at hstep; dsimp only at hstep
      cases st with
      | skip =>
        simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨hmem, hinf, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp only [upd, ↓reduceIte]; exact hk _ (hst.inv_skip _ hP)
        · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
      | seq s₁ s₂ =>
        simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        obtain ⟨M, hs1, hs2⟩ := hst.inv_seq
        refine ⟨hmem, hinf, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp only [upd, ↓reduceIte]
          exact ⟨P, M, hP, hs1, fun rf' hM => ⟨M, Q, hM, hs2, hk⟩⟩
        · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
      | ite cond s₁ s₂ =>
        simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        obtain ⟨ht, hf⟩ := hst.inv_ite hb32
        refine ⟨hmem, hinf, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp only [upd, ↓reduceIte]
          cases hcond : cond.holds (s.threads j).th.regs with
          | true => simp only [hcond, ↓reduceIte]; exact ⟨_, Q, ⟨hP, hcond⟩, ht, hk⟩
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, Q, ⟨hP, hcond⟩, hf, hk⟩
        · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
      | doWhile b cond =>
        simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        obtain ⟨M, hb, hite⟩ := hst.inv_doWhile hb32
        refine ⟨hmem, hinf, fun j hj => ?_⟩
        by_cases hji : j = i
        · subst hji; simp only [upd, ↓reduceIte]
          exact ⟨P, M, hP, hb, fun rf' hM => ⟨M, Q, hM, hite, hk⟩⟩
        · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
      | instr g =>
        cases hi : g.instr with
        | bra _ => simp [hi] at hstep
        | _ =>
          cases hex : execG L i.val g (s.threads i).th s.sh with
          | block | wrong _ => simp [hi, hex] at hstep
          | next th1 sh1 =>
            have hstep' : (match g.instr with
                | .bra _ => some (SOutcome.wrong "bra in structured code")
                | _ => match execG L i.val g (s.threads i).th s.sh with
                  | .next th sh' => some (SOutcome.next { th := th, cont := k } sh')
                  | .block => none
                  | .wrong w => some (SOutcome.wrong w)) = some (SOutcome.next t' sh') := hstep
            rw [hi] at hstep'
            have hstep'' : some (SOutcome.next { th := th1, cont := k } sh1) = some (SOutcome.next t' sh') := by
              simpa [hi, hex] using hstep'
            injection hstep'' with ho; injection ho with ht1 hsh1; subst ht1; subst hsh1
            obtain ⟨hseq, _⟩ := hst.inv_instr
            obtain ⟨hmem', hinf', hq'⟩ := hseq M₀ a (s.threads i).th th1 s.sh sh1 hP hmem hinf hex
            refine ⟨hmem', hinf', fun j hj => ?_⟩
            by_cases hji : j = i
            · subst hji; simp only [upd, ↓reduceIte] at hj ⊢
              exact hk _ (hq' hj)
            · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
  | barFire hbar =>
    refine ⟨hmem, hinf, fun j hj => ?_⟩
    simp only [SCTAConfig.releaseBar, SCTAConfig.setStatus] at hj ⊢
    split_ifs at hj ⊢ with hcond
    · exact hth j (by rw [hcond.1]; intro h; cases h)
    · exact hth j hj
  | clusterFire _ =>
    exact ⟨hmem, hinf, hth⟩
  | @asyncComplete j op rs sh' hget _ hperf =>
    have hop : AsyncOpAllowed AW AR ad op := hinf op (List.mem_of_getElem? hget)
    have hinf_er : ∀ x ∈ ({ s.sh with inflight := s.sh.inflight.eraseIdx j } : CTAShared 𝕜).inflight,
        AsyncOpAllowed AW AR ad x :=
      fun x hx => hinf x (List.mem_of_mem_eraseIdx hx)
    obtain ⟨hmem', hinf', hregs⟩ :=
      performAsync_frame (sh := { s.sh with inflight := s.sh.inflight.eraseIdx j }) hop hmem hinf_er hperf
    refine ⟨hmem', hinf', fun i hi => ?_⟩
    simp only [SCTAConfig.setRegs] at hi ⊢
    cases hl : rs.lookup i.val with
    | none => rw [hl] at hi; dsimp only at hi ⊢; exact hth i hi
    | some rf' =>
      rw [hl] at hi; dsimp only at hi ⊢
      obtain ⟨rf, hrf, hagree⟩ := hregs i.val rf' hl
      simp only [SCTAConfig.regs?, i.isLt, ↓reduceDIte, Option.some.injEq] at hrf
      subst hrf
      exact (hth i hi).regInv hagree
  | @warp t₀ ws ths sh' hgrp _ hwp =>
    have hwait := group_mem_waiting hgrp
    have hlane : ∀ p ∈ ws, ∃ (ht : p.1 < n) (g : GInstr) (k : List Stmt) (P Q : RegFile 𝕜 → Prop),
        (s.threads ⟨p.1, ht⟩).th = p.2.th ∧
        (s.threads ⟨p.1, ht⟩).cont = .instr g :: k ∧
        g.instr = p.2.instr ∧ g.instr.collective?.isSome = true ∧
        P p.2.th.regs ∧ SafeStmt L p.1 AW AR ad P (.instr g) Q ∧
        ∀ rf', Q rf' → SafeCont L p.1 AW AR ad k rf' := by
      intro p hp
      have hls := hwait p hp
      simp only [SCTAConfig.laneState] at hls
      split_ifs at hls with hlt hex
      cases hc : (s.threads ⟨p.1, hlt⟩).cont with
      | nil => rw [hc] at hls; cases hls
      | cons st k =>
        rw [hc] at hls
        cases st with
        | instr g =>
          dsimp only at hls; split_ifs at hls with hg
          injection hls with hw
          have hne : (s.threads ⟨p.1, hlt⟩).th.status ≠ .exited := by rw [hg.1]; decide
          have hci := hth ⟨p.1, hlt⟩ hne
          rw [hc] at hci
          obtain ⟨P, Q, hP, hst, hk⟩ := hci
          exact ⟨hlt, g, k, P, Q, by rw [← hw], hc, by rw [← hw], hg.2.1, by rw [← hw]; exact hP, hst, hk⟩
        | _ => cases hls
    have hasync : ∀ p ∈ ws, match p.2.instr with
        | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | _ => True := by
      intro p hp
      obtain ⟨_, g, _, _, _, _, _, hgi, hcol, hP, hst, _⟩ := hlane p hp
      rw [← hgi]
      exact (hst.inv_instr.2 hcol).2 p.2.th.regs hP
    obtain ⟨hgl, hinf', hreg⟩ := execWarp_frame hinf hasync hwp
    refine ⟨hgl ▸ hmem, hinf', fun i hi => ?_⟩
    simp only at hi ⊢
    cases hl : ths.lookup i.val with
    | none => rw [hl] at hi; dsimp only at hi ⊢; exact hth i hi
    | some th' =>
      rw [hl] at hi; dsimp only at hi ⊢
      obtain ⟨w, hmem, hagree⟩ := hreg i.val th' hl
      obtain ⟨ht, g, k, P, Q, hth_eq, hc, hgi, hcol, hP, hst, hk⟩ := hlane (i.val, w) hmem
      have hfin : (⟨i.val, ht⟩ : Fin n) = i := Fin.ext rfl
      rw [hfin] at hc
      rw [hc]; dsimp only [List.tail_cons]
      exact hk th'.regs ((hst.inv_instr.2 hcol).1 w.th.regs th'.regs hP (hgi ▸ hagree))
  | @pairEarly t₀ ws sh' hgrp hpe =>
    have hwait := group_mem_waiting hgrp
    obtain ⟨hgl, hinf'⟩ := pairEarly_frame hpe
    refine ⟨hgl ▸ hmem, hinf' ▸ hinf, fun i hi => ?_⟩
    simp only at hi ⊢
    by_cases hany : ws.any (·.1 = i.val)
    · simp only [hany, ↓reduceIte] at hi ⊢
      obtain ⟨p, hpmem, hpi⟩ := List.any_eq_true.mp hany
      have hpeq : p.1 = i.val := of_decide_eq_true hpi
      have hls := hwait p hpmem
      rw [hpeq] at hls
      simp only [SCTAConfig.laneState] at hls
      split_ifs at hls with hlt hex
      cases hc : (s.threads ⟨i.val, hlt⟩).cont with
      | nil => rw [hc] at hls; cases hls
      | cons st k =>
        rw [hc] at hls
        cases st with
        | instr g =>
          dsimp only at hls; split_ifs at hls with hg
          have hfin : (⟨i.val, hlt⟩ : Fin n) = i := Fin.ext rfl
          rw [hfin] at hc hg
          have hne : (s.threads i).th.status ≠ .exited := by rw [hg.1]; decide
          have hci := hth i hne
          rw [hc] at hci
          dsimp only [List.tail_cons, Thread.next]
          obtain ⟨P, Q, hP, hst, hk⟩ := hci
          exact hk _ ((hst.inv_instr.2 hg.2.1).1 _ _ hP fun _ _ _ => rfl)
        | _ => cases hls
    · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hi ⊢
      exact hth i hi

/-- Main grid-level concrete operational soundness theorem:
if every thread `(c, i)`'s body satisfies `SafeStmt` from the true initial precondition, then EVERY
reachable `SGridStep*` state `g` preserves `g.global.rd a = M₀.rd a` AND every in-flight `AsyncOp`
across all CTAs satisfies `AsyncOpAllowed AllowWrite AllowRead asyncDsts`. -/
theorem sgrid_footprint_and_frame_sound {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)} {a : Addr}
    (hb32 : ∀ p ∈ asyncDsts, p.1 = B32)
    (hM0 : FrameMemInv M₀ AllowWrite a M₀)
    (hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmt (L.cta c.val) i.val AllowWrite AllowRead asyncDsts (fun _ => True) body (fun _ => True)) :
    ∀ g, Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g →
      GridFootprintInv L M₀ AllowWrite AllowRead asyncDsts a g := by
  intro g hreach
  induction hreach with
  | refl =>
    refine ⟨hM0, fun c op hop => by simp [SGridConfig.init, SCTAConfig.init, CTAConfig.init] at hop,
      fun c i _ => ?_⟩
    exact ⟨fun _ => True, fun _ => True, trivial, hsafe c i, fun _ _ => trivial⟩
  | @tail g1 _ _ hstep ih =>
    cases hstep with
    | @cta c s' _ hscta =>
      obtain ⟨hmem', hinf', hth'⟩ :=
        sctaStep_preserves_footprint hb32 hscta ih.mem (ih.inflight c) (ih.threads c)
      refine ⟨hmem', fun c' op hop => ?_, fun c' i hi => ?_⟩
      · simp only [SGridConfig.setPhase, SGridConfig.set, upd] at hop
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hop; exact hinf' op hop
        · simp only [hcc, ↓reduceIte] at hop; exact ih.inflight c' op hop
      · simp only [SGridConfig.setPhase, SGridConfig.set, upd] at hi ⊢
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hi ⊢; exact hth' i hi
        · simp only [hcc, ↓reduceIte] at hi ⊢; exact ih.threads c' i hi
    | @clc c j rank targets multicast victim sh' hget _ hclc =>
      have hgl_inf := performClc_frame hclc
      have hcancel_mem : ∀ (g2 : SGridConfig 𝕜 m n) (v : Option (Fin m)),
          (g2.cancel v).global = g2.global := fun g2 v => by cases v <;> rfl
      have hcancel_inf : ∀ (g2 : SGridConfig 𝕜 m n) (v : Option (Fin m)) (c' : Fin m),
          ((g2.cancel v).ctas c').sh = (g2.ctas c').sh := fun g2 v c' => by
        cases v with
        | none => rfl
        | some v' => simp only [SGridConfig.cancel, SGridConfig.setPhase, upd]; split_ifs with h <;> (try subst h) <;> rfl
      have hcancel_th : ∀ (g2 : SGridConfig 𝕜 m n) (v : Option (Fin m)) (c' : Fin m),
          ((g2.cancel v).ctas c').threads = (g2.ctas c').threads := fun g2 v c' => by
        cases v with
        | none => rfl
        | some v' => simp only [SGridConfig.cancel, SGridConfig.setPhase, upd]; split_ifs with h <;> (try subst h) <;> rfl
      refine ⟨?_, fun c' op hop => ?_, fun c' i hi => ?_⟩
      · rw [hcancel_mem]; dsimp only [SGridConfig.set]; rw [hgl_inf.1]; exact ih.mem
      · rw [hcancel_inf] at hop
        simp only [SGridConfig.set, upd] at hop
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hop
          have h2 : sh'.inflight = (g1.cta c').sh.inflight.eraseIdx j := hgl_inf.2
          have hmem_er : op ∈ (g1.cta c').sh.inflight.eraseIdx j := h2 ▸ hop
          exact ih.inflight c' op (List.mem_of_mem_eraseIdx hmem_er)
        · simp only [hcc, ↓reduceIte] at hop; exact ih.inflight c' op hop
      · rw [hcancel_th] at hi ⊢
        simp only [SGridConfig.set, upd] at hi ⊢
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hi ⊢; exact ih.threads c' i hi
        · simp only [hcc, ↓reduceIte] at hi ⊢; exact ih.threads c' i hi

end HoareGrid

/-! ## 4. Kernel-Reducible Symbolic Footprint Checker (`FpRegs`, `fpExecStmt`) -/

section FpSym
open PtxSem.Symbolic.SymRegs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ### 4.1 Pure Association-List Symbolic Registers (`FpRegs`) -/

/-- Pure kernel-reducible register map; missing keys default to `SymTerm.unknown`. -/
abbrev FpRegs := List (RegKey × SymTerm)

/-- Erase all entries for key `k` from an association list. -/
def assocErase : FpRegs → RegKey → FpRegs
  | [], _ => []
  | (k', v') :: rest, k =>
    if k' == k then assocErase rest k else (k', v') :: assocErase rest k

theorem lookup_assocErase (l : FpRegs) (k k' : RegKey) :
    (assocErase l k).lookup k' = if k' == k then none else l.lookup k' := by
  induction l with
  | nil => simp only [assocErase, List.lookup]; cases k' == k <;> rfl
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    simp only [assocErase]
    by_cases h0 : k0 == k
    · have hk0 : k0 = k := beq_iff_eq.mp h0
      subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, ih, List.lookup]
      cases h' : (k' == k0) <;> simp [h']
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.lookup]
      by_cases h'0 : k' == k0
      · have hk' : k' = k0 := beq_iff_eq.mp h'0
        subst hk'
        have hne : (k' == k) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp at h0
        simp [hne]
      · simp only [h'0, ih]

/-- Membership test for a `RegKey` against a list of typed register destinations. -/
def keyInDsts (ad : List (Ty × Nat)) (k : RegKey) : Bool :=
  ad.any fun p => tyCode p.1 == k.1 && p.2 == k.2

theorem keyInDsts_iff (ad : List (Ty × Nat)) (τ : Ty) (i : Nat) :
    keyInDsts ad (tyCode τ, i) = true ↔ (τ, i) ∈ ad := by
  simp only [keyInDsts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨τ', j⟩, hmem, h1, h2⟩
    have hτ := SymRegs.tyCode_inj h1; subst hτ; subst h2; exact hmem
  · intro hmem; exact ⟨(τ, i), hmem, rfl, rfl⟩

namespace FpRegs

def get (r : FpRegs) (τ : Ty) (i : Nat) : SymTerm :=
  (r.lookup (tyCode τ, i)).getD .unknown

def set (ad : List (Ty × Nat)) (r : FpRegs) (τ : Ty) (i : Nat) (v : SymTerm) : FpRegs :=
  if isUnknownTerm v || keyInDsts ad (tyCode τ, i) then
    assocErase r (tyCode τ, i)
  else
    assocSet r (tyCode τ, i) v

def setKey (ad : List (Ty × Nat)) (r : FpRegs) (k : RegKey) (v : SymTerm) : FpRegs :=
  if isUnknownTerm v || keyInDsts ad k then assocErase r k else assocSet r k v

def havoc (r : FpRegs) (ds : List (Ty × Nat)) : FpRegs :=
  ds.foldl (fun r' p => assocErase r' (tyCode p.1, p.2)) r

def havocKeys (r : FpRegs) (ks : List RegKey) : FpRegs :=
  ks.foldl assocErase r

def setMany (ad : List (Ty × Nat)) (r : FpRegs) (kvs : List (RegKey × SymTerm)) : FpRegs :=
  kvs.foldr (fun kv r' => setKey ad r' kv.1 kv.2) r

def opnd (r : FpRegs) : {τ : Ty} → Operand τ → SymTerm
  | τ, .reg x => r.get τ x.idx
  | .pred, .imm b => .const (if b then 1 else 0)
  | .bits w, .imm z => .const (z % 2 ^ w.bits)
  | _, .shared _ => .unknown

def addr (r : FpRegs) : {τ : Ty} → Address τ → SymTerm
  | .bits w, .reg x off =>
    if off == 0 then r.get (.bits w) x.idx
    else pureMk2 (.ibin .add ⟨.b, w⟩) (r.get (.bits w) x.idx) (.const off)
  | .bits w, .imm a => .const (a % 2 ^ w.bits)
  | .bits w, .wide x off =>
    let a := if off == 0 then r.get (.bits .w64) x.idx
             else pureMk2 (.ibin .add ⟨.b, .w64⟩) (r.get (.bits .w64) x.idx) (.const off)
    pureMk1 (.cvt false .w64 false w w) a
  | _, _ => .unknown

def guard (r : FpRegs) (g : Guard) : SymTerm :=
  let p := r.get .pred g.pred.idx
  if g.neg then pureMk1 .pnot p else p

/-- Pure join of two register maps under branch condition `c`.
Only keys known in both arms are retained (via `mkSelpPure`); keys missing in either arm
become `.unknown` (dropped), keeping the association list small. -/
def merge (ad : List (Ty × Nat)) (c : SymTerm) (r1 r2 : FpRegs) : FpRegs :=
  match c with
  | .const 1 => r1
  | .const 0 => r2
  | _ =>
    r1.foldr (fun kv acc =>
      match r1.lookup kv.1, r2.lookup kv.1 with
      | some v1, some v2 =>
        let v := mkSelpPure c v1 v2
        if isUnknownTerm v then acc
        else (kv.1, v) :: acc
      | _, _ => acc) []

/-- Fast selective join of two register maps under branch condition `c` when `r1` only modifies
keys in `ks` relative to `r2` (e.g., a single guarded instruction's `i.dsts`, typically 1–2 keys).
Leaves all untouched registers in `r2` verbatim in `O(1)` instead of scanning all live registers. -/
def mergeOnKeys (ad : List (Ty × Nat)) (ks : List (Ty × Nat)) (c : SymTerm)
    (r1 r2 : FpRegs) : FpRegs :=
  match c with
  | .const 1 => r1
  | .const 0 => r2
  | _ =>
    ks.foldl (fun acc p =>
      setKey ad acc (tyCode p.1, p.2) (mkSelpPure c (r1.get p.1 p.2) (r2.get p.1 p.2))) r2

/-- Every stored register key in `r` is disjoint from `ad` (`asyncDsts`). -/
def Disjoint (ad : List (Ty × Nat)) (r : FpRegs) : Prop :=
  ∀ k v, r.lookup k = some v → keyInDsts ad k = false

theorem disjoint_nil (ad : List (Ty × Nat)) : Disjoint ad [] := fun _ _ h => by cases h

theorem disjoint_assocErase {ad : List (Ty × Nat)} {r : FpRegs} (h : Disjoint ad r) (k : RegKey) :
    Disjoint ad (assocErase r k) := by
  intro k' v hlk
  rw [lookup_assocErase] at hlk
  split_ifs at hlk with heq
  exact h k' v hlk

theorem disjoint_setKey {ad : List (Ty × Nat)} {r : FpRegs} (h : Disjoint ad r) (k : RegKey) (v : SymTerm) :
    Disjoint ad (setKey ad r k v) := by
  unfold setKey
  split_ifs with hdrop
  · exact disjoint_assocErase h k
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hdrop
    intro k' v' hlk
    rw [lookup_assocSet] at hlk
    split_ifs at hlk with heq
    · have hk := beq_iff_eq.mp heq; subst hk; exact hdrop.2
    · exact h k' v' hlk

theorem disjoint_set {ad : List (Ty × Nat)} {r : FpRegs} (h : Disjoint ad r) (τ : Ty) (i : Nat) (v : SymTerm) :
    Disjoint ad (r.set ad τ i v) := disjoint_setKey h (tyCode τ, i) v

theorem disjoint_havoc {ad : List (Ty × Nat)} {r : FpRegs} (h : Disjoint ad r) (ds : List (Ty × Nat)) :
    Disjoint ad (r.havoc ds) := by
  unfold havoc
  induction ds generalizing r with
  | nil => exact h
  | cons p rest ih => exact ih (disjoint_assocErase h _)

theorem disjoint_havocKeys {ad : List (Ty × Nat)} {r : FpRegs} (h : Disjoint ad r) (ks : List RegKey) :
    Disjoint ad (r.havocKeys ks) := by
  unfold havocKeys
  induction ks generalizing r with
  | nil => exact h
  | cons k rest ih => exact ih (disjoint_assocErase h k)

theorem disjoint_setMany {ad : List (Ty × Nat)} {r : FpRegs} (h : Disjoint ad r)
    (kvs : List (RegKey × SymTerm)) : Disjoint ad (r.setMany ad kvs) := by
  unfold setMany
  induction kvs with
  | nil => exact h
  | cons kv rest ih => exact disjoint_setKey ih kv.1 kv.2

theorem disjoint_merge {ad : List (Ty × Nat)} {c : SymTerm} {r1 r2 : FpRegs}
    (h1 : Disjoint ad r1) (h2 : Disjoint ad r2) : Disjoint ad (merge ad c r1 r2) := by
  unfold merge
  split
  · exact h1
  · exact h2
  · have hfold : ∀ (l : FpRegs), Disjoint ad (l.foldr (fun kv acc =>
        match r1.lookup kv.1, r2.lookup kv.1 with
        | some v1, some v2 =>
          let v := mkSelpPure c v1 v2
          if isUnknownTerm v then acc
          else (kv.1, v) :: acc
        | _, _ => acc) []) := by
      intro l
      induction l with
      | nil => exact disjoint_nil ad
      | cons kv rest ih =>
        dsimp only [List.foldr_cons]
        cases hr1 : r1.lookup kv.1 with
        | none => exact ih
        | some v1 =>
          cases r2.lookup kv.1 with
          | none => exact ih
          | some v2 =>
            dsimp only
            split_ifs with hdrop
            · exact ih
            · intro k' v' hlk
              simp only [List.lookup] at hlk
              cases hkq : (k' == kv.1) with
              | true => have hk := beq_iff_eq.mp hkq; subst hk; exact h1 kv.1 v1 hr1
              | false => rw [hkq] at hlk; exact ih k' v' hlk
    exact hfold r1

theorem disjoint_mergeOnKeys {ad ks : List (Ty × Nat)} {c : SymTerm} {r1 r2 : FpRegs}
    (h1 : Disjoint ad r1) (h2 : Disjoint ad r2) : Disjoint ad (mergeOnKeys ad ks c r1 r2) := by
  unfold mergeOnKeys
  split
  · exact h1
  · exact h2
  · have hfold : ∀ (l : List (Ty × Nat)) (acc : FpRegs),
        Disjoint ad acc →
        Disjoint ad (l.foldl (fun acc p =>
          setKey ad acc (tyCode p.1, p.2) (mkSelpPure c (r1.get p.1 p.2) (r2.get p.1 p.2))) acc) := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons p rest ih => intro acc hacc; exact ih _ (disjoint_setKey hacc _ _)
    exact hfold ks r2 h2

theorem get_setKey (ad : List (Ty × Nat)) (r : FpRegs) (k : RegKey) (v : SymTerm) (τ : Ty) (i : Nat) :
    (setKey ad r k v).get τ i =
      if (tyCode τ, i) == k then
        (if keyInDsts ad k || isUnknownTerm v then .unknown else v)
      else r.get τ i := by
  unfold setKey get
  by_cases hdrop : (isUnknownTerm v || keyInDsts ad k) = true
  · have hdrop' : (keyInDsts ad k || isUnknownTerm v) = true := by rw [Bool.or_comm]; exact hdrop
    simp only [hdrop, hdrop', ↓reduceIte]
    rw [lookup_assocErase]
    cases h : ((tyCode τ, i) == k) <;> simp [h]
  · have hdrop' : (keyInDsts ad k || isUnknownTerm v) = false := by
      rw [Bool.or_comm]; exact Bool.eq_false_iff.mpr hdrop
    simp only [hdrop, hdrop', Bool.false_eq_true, ↓reduceIte]
    rw [lookup_assocSet]
    cases h : ((tyCode τ, i) == k) <;> simp [h]

theorem get_set (ad : List (Ty × Nat)) (r : FpRegs) (τ : Ty) (i : Nat) (v : SymTerm) (τ' : Ty) (j : Nat) :
    (r.set ad τ i v).get τ' j =
      if τ' = τ ∧ j = i then
        (if keyInDsts ad (tyCode τ, i) || isUnknownTerm v then .unknown else v)
      else r.get τ' j := by
  rw [show r.set ad τ i v = setKey ad r (tyCode τ, i) v from rfl, get_setKey]
  by_cases h : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have hne : ((tyCode τ', j) == (tyCode τ, i)) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      injection heq with h1 h2; exact h ⟨SymRegs.tyCode_inj h1, h2⟩
    simp [h, hne]

theorem get_havoc (r : FpRegs) (ds : List (Ty × Nat)) (τ : Ty) (i : Nat) :
    (r.havoc ds).get τ i = if (τ, i) ∈ ds then .unknown else r.get τ i := by
  unfold havoc
  induction ds generalizing r with
  | nil => simp [get]
  | cons p rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hrest : (τ, i) ∈ rest
    · simp [hrest]
    · simp only [hrest, or_false]
      unfold get
      rw [lookup_assocErase]
      by_cases hp : (τ, i) = p
      · subst hp; simp
      · have hne : ((tyCode τ, i) == (tyCode p.1, p.2)) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          injection heq with h1 h2
          exact hp (Prod.ext (SymRegs.tyCode_inj h1) h2)
        simp [hp, hne]

theorem get_havocKeys (r : FpRegs) (ks : List RegKey) (τ : Ty) (i : Nat) :
    (r.havocKeys ks).get τ i = if (tyCode τ, i) ∈ ks then .unknown else r.get τ i := by
  unfold havocKeys
  induction ks generalizing r with
  | nil => simp [get]
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hrest : (tyCode τ, i) ∈ rest
    · simp [hrest]
    · simp only [hrest, or_false]
      unfold get
      rw [lookup_assocErase]
      by_cases hk : (tyCode τ, i) = k
      · subst hk; simp
      · have hne : ((tyCode τ, i) == k) = false := beq_eq_false_iff_ne.mpr hk
        simp [hk, hne]

/-- Propositional projection from `FpRegs` to `SymRegs` (base `.unknown`). -/
def toSymRegs (r : FpRegs) : SymRegs :=
  { map := r.foldr (fun kv m => m.insert kv.1 kv.2) {}, base := .unknown }

private theorem foldr_insert_lookup (l : FpRegs) (k : RegKey) :
    (l.foldr (fun kv (m : Std.HashMap RegKey SymTerm) => m.insert kv.1 kv.2) {})[k]? = l.lookup k := by
  induction l with
  | nil => simp [List.lookup]
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    simp only [List.foldr_cons, List.lookup, Std.HashMap.getElem?_insert]
    by_cases h : k == k0
    · have hk : k = k0 := beq_iff_eq.mp h; subst hk; simp
    · have h' : (k0 == k) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp at h
      simp [h, h', ih]

theorem toSymRegs_baseReads (r : FpRegs) (env : Var → Option ℤ) (th : Thread 𝕜) :
    r.toSymRegs.BaseReads env th := by
  intro z hz; simp [toSymRegs, SymTerm.eval] at hz

/-- Semantic relation: every register in `rf` matches the term stored in `r`. -/
def Describes (env : Var → Option ℤ) (r : FpRegs) (rf : RegFile 𝕜) : Prop :=
  ∀ (τ : Ty) (k : Nat), Reads env τ (r.get τ k) (rf.get (⟨k⟩ : Reg τ))

theorem Describes.nil (env : Var → Option ℤ) (rf : RegFile 𝕜) :
    Describes env ([] : FpRegs) rf :=
  fun τ k => Reads.unknown env τ (rf.get ⟨k⟩)

theorem Describes.regInv {ad : List (Ty × Nat)} {env : Var → Option ℤ} {r : FpRegs}
    (hdisj : Disjoint ad r) : RegInv (𝕜 := 𝕜) ad (Describes env r) := by
  intro rf rf' hagree hr τ k
  cases hlk : r.lookup (tyCode τ, k) with
  | none => simp only [get, hlk, Option.getD_none]; exact Reads.unknown env τ _
  | some v =>
    have hnot : (τ, k) ∉ ad := by
      intro hmem
      have ht := (keyInDsts_iff ad τ k).mpr hmem
      have hf := hdisj (tyCode τ, k) v hlk
      rw [ht] at hf; cases hf
    have hget : rf'.get (⟨k⟩ : Reg τ) = rf.get (⟨k⟩ : Reg τ) := hagree τ ⟨k⟩ hnot
    rw [hget]
    exact hr τ k

theorem eval_get_toSymRegs {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    (r : FpRegs) (τ : Ty) (k : Nat) :
    (r.get τ k).eval env = (r.toSymRegs.get τ k).eval env := by
  simp only [get, SymRegs.get, toSymRegs, Std.HashMap.getD_eq_getD_getElem?, foldr_insert_lookup]
  cases r.lookup (tyCode τ, k) with
  | none => simp [SymTerm.eval, hnoinit]
  | some v => rfl

theorem eval_opnd_toSymRegs {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    (r : FpRegs) {τ : Ty} (o : Operand τ) :
    (r.opnd o).eval env = (r.toSymRegs.opnd o).eval env := by
  cases o with
  | reg x => exact eval_get_toSymRegs hnoinit r τ x.idx
  | imm _ => cases τ <;> rfl
  | shared off =>
    cases τ with
    | pred => rfl
    | bits w =>
      simp only [opnd, SymRegs.opnd, SymRegs.sharedAddr, toSymRegs]
      rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)]
      simp [SymTerm.eval]

theorem eval_addr_toSymRegs {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    (r : FpRegs) {τ : Ty} (a : Address τ) :
    (r.addr a).eval env = (r.toSymRegs.addr a).eval env := by
  cases a with
  | reg x off =>
    cases τ with
    | pred => rfl
    | bits w =>
      simp only [addr, SymRegs.addr, beq_iff_eq]
      split_ifs with hoff
      · exact eval_get_toSymRegs hnoinit r (.bits w) x.idx
      · rw [pureMk2_eq, SymTerm.eval_mk2_of_not_pbin _ (by simp), SymTerm.eval_mk2_of_not_pbin _ (by simp)]
        simp [SymTerm.eval, eval_get_toSymRegs hnoinit r (.bits w) x.idx]
  | imm c => cases τ <;> rfl
  | wide x off =>
    cases τ with
    | pred => rfl
    | bits w =>
      simp only [addr, SymRegs.addr, beq_iff_eq]
      rw [pureMk1_eq, SymTerm.eval_mk1, SymTerm.eval_mk1]
      simp only [SymTerm.eval]
      split_ifs with hoff
      · rw [eval_get_toSymRegs hnoinit r (.bits .w64) x.idx]
      · rw [pureMk2_eq, SymTerm.eval_mk2_of_not_pbin _ (by simp), SymTerm.eval_mk2_of_not_pbin _ (by simp)]
        simp [SymTerm.eval, eval_get_toSymRegs hnoinit r (.bits .w64) x.idx]
  | shared off =>
    cases τ with
    | pred => rfl
    | bits w =>
      simp only [addr, SymRegs.addr, SymRegs.sharedAddr, toSymRegs]
      rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)]
      simp [SymTerm.eval]

theorem eval_guard_toSymRegs {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    (r : FpRegs) (g : Guard) :
    (r.guard g).eval env = (r.toSymRegs.guard g).eval env := by
  simp only [guard, SymRegs.guard]
  split_ifs with hneg
  · rw [pureMk1_eq, SymTerm.eval_mk1, SymTerm.eval_mk1]
    simp [SymTerm.eval, eval_get_toSymRegs hnoinit r .pred g.pred.idx]
  · exact eval_get_toSymRegs hnoinit r .pred g.pred.idx

theorem Reads.of_eval_eq {env : Var → Option ℤ} {τ : Ty} {x y : SymTerm} {v : τ.Holds 𝕜}
    (hxy : y.eval env = x.eval env) (hx : Reads env τ x v) : Reads env τ y v := by
  cases τ <;> (intro z hz; exact hx z (hxy ▸ hz))

theorem Describes.toSymRegs {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    {r : FpRegs} {rf : RegFile 𝕜} (hr : Describes env r rf) :
    r.toSymRegs.Describes env rf :=
  fun τ k => Reads.of_eval_eq (eval_get_toSymRegs hnoinit r τ k).symm (hr τ k)

theorem Describes.opnd {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    {r : FpRegs} {th : Thread 𝕜} (hr : Describes env r th.regs) {τ : Ty} (o : Operand τ) :
    Reads env τ (r.opnd o) (th.eval o) :=
  Reads.of_eval_eq (eval_opnd_toSymRegs hnoinit r o)
    ((hr.toSymRegs hnoinit).opnd (r.toSymRegs_baseReads env th) o)

theorem Describes.reads_guard {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    {r : FpRegs} {rf : RegFile 𝕜} (hr : Describes env r rf) (g : Guard) :
    Reads (𝕜 := 𝕜) env .pred (r.guard g) (g.holds rf) :=
  Reads.of_eval_eq (eval_guard_toSymRegs hnoinit r g) (SymRegs.reads_guard (hr.toSymRegs hnoinit) g)

theorem Describes.set {ad : List (Ty × Nat)} {env : Var → Option ℤ} {r : FpRegs} {rf : RegFile 𝕜}
    (hr : Describes env r rf) {τ : Ty} (d : Reg τ) {x : SymTerm} {v : τ.Holds 𝕜}
    (hx : Reads env τ x v) :
    Describes env (r.set ad τ d.idx x) (rf.set d v) := by
  intro τ' j
  rw [get_set]
  split_ifs with heq hdrop
  · obtain ⟨rfl, rfl⟩ := heq
    exact Reads.unknown env τ' _
  · obtain ⟨rfl, rfl⟩ := heq
    have hd : (⟨d.idx⟩ : Reg τ') = d := rfl
    rw [hd, RegFile.get_set_self]
    exact hx
  · rw [RegFile.get_set_ne _ _ _ _ (fun h => heq (by injection h with h1 h2; exact ⟨h1, h2⟩))]
    exact hr τ' j

theorem Describes.havoc {env : Var → Option ℤ} {r : FpRegs} {rf rf' : RegFile 𝕜}
    {ds : List (Ty × Nat)} (hr : Describes env r rf)
    (hagree : ∀ (τ : Ty) (x : Reg τ), (τ, x.idx) ∉ ds → rf'.get x = rf.get x) :
    Describes env (r.havoc ds) rf' := by
  intro τ k
  rw [get_havoc]
  split_ifs with hmem
  · exact Reads.unknown env τ _
  · rw [hagree τ ⟨k⟩ hmem]
    exact hr τ k

theorem reads_mkSelpPure {env : Var → Option ℤ} {τ : Ty} {c a b : SymTerm} {p : Bool} {u v : τ.Holds 𝕜}
    (hc : Reads (𝕜 := 𝕜) env .pred c p)
    (ha : p = true → Reads env τ a u) (hb : p = false → Reads env τ b v) :
    Reads env τ (mkSelpPure c a b) (if p then u else v) := by
  cases τ
  all_goals
    intro z hz
    unfold mkSelpPure at hz
    split at hz
    · have hp : p = true := by have h := hc 1 rfl; cases p <;> simp at h ⊢
      subst hp; exact ha rfl z hz
    · have hp : p = false := by have h := hc 0 rfl; cases p <;> simp at h ⊢
      subst hp; exact hb rfl z hz
    · split_ifs at hz with hab
      · have heq := (symTermEq_iff a b).mp hab; subst heq
        cases p with
        | true => exact ha rfl z hz
        | false => exact hb rfl z hz
      · obtain ⟨x, hcx, hz⟩ := SymRegs.eval_selp_some hz
        have hx := hc x hcx
        split_ifs at hz with h1
        · cases p with
          | true => exact ha rfl z hz
          | false => simp [h1] at hx
        · cases p with
          | true => simp at hx; exact absurd hx h1
          | false => exact hb rfl z hz

theorem Describes.merge {ad : List (Ty × Nat)} {env : Var → Option ℤ} {c : SymTerm} {p : Bool}
    {r1 r2 : FpRegs} {rf : RegFile 𝕜}
    (hc : Reads (𝕜 := 𝕜) env .pred c p)
    (h1 : p = true → Describes env r1 rf)
    (h2 : p = false → Describes env r2 rf) :
    Describes env (merge ad c r1 r2) rf := by
  unfold FpRegs.merge
  split
  · have hp : p = true := by have h := hc 1 rfl; cases p <;> simp at h ⊢
    exact h1 hp
  · have hp : p = false := by have h := hc 0 rfl; cases p <;> simp at h ⊢
    exact h2 hp
  · intro τ k
    have hmem_lookup : ∀ (l : FpRegs) (v : SymTerm),
        (l.foldr (fun kv acc =>
          match r1.lookup kv.1, r2.lookup kv.1 with
          | some v1, some v2 =>
            let v := mkSelpPure c v1 v2
            if isUnknownTerm v then acc
            else (kv.1, v) :: acc
          | _, _ => acc) []).lookup (tyCode τ, k) = some v →
        ∃ v1 v2, r1.lookup (tyCode τ, k) = some v1 ∧ r2.lookup (tyCode τ, k) = some v2 ∧
          v = mkSelpPure c v1 v2 := by
      intro l
      induction l with
      | nil => intro v hv; cases hv
      | cons kv rest ih =>
        intro v hv
        dsimp only [List.foldr_cons] at hv
        cases h1l : r1.lookup kv.1 with
        | none => rw [h1l] at hv; exact ih v hv
        | some v1 =>
          rw [h1l] at hv
          cases h2l : r2.lookup kv.1 with
          | none => rw [h2l] at hv; exact ih v hv
          | some v2 =>
            rw [h2l] at hv; dsimp only at hv
            split_ifs at hv with hdrop
            · exact ih v hv
            · simp only [List.lookup] at hv
              cases hkq : ((tyCode τ, k) == kv.1) with
              | true =>
                rw [hkq] at hv; injection hv with hv; subst hv
                have hk : (tyCode τ, k) = kv.1 := beq_iff_eq.mp hkq
                exact ⟨v1, v2, hk ▸ h1l, hk ▸ h2l, rfl⟩
              | false => rw [hkq] at hv; exact ih v hv
    unfold get
    cases hlk : (r1.foldr _ []).lookup (tyCode τ, k) with
    | none => exact Reads.unknown env τ _
    | some v =>
      obtain ⟨v1, v2, hr1, hr2, rfl⟩ := hmem_lookup r1 v hlk
      have hsel := reads_mkSelpPure (u := rf.get (⟨k⟩ : Reg τ)) (v := rf.get (⟨k⟩ : Reg τ)) hc
        (fun hp => by have := h1 hp τ k; simp only [get, hr1, Option.getD_some] at this; exact this)
        (fun hp => by have := h2 hp τ k; simp only [get, hr2, Option.getD_some] at this; exact this)
      cases p <;> exact hsel

theorem Describes.mergeOnKeys {ad ks : List (Ty × Nat)} {env : Var → Option ℤ} {c : SymTerm}
    {p : Bool} {r1 r2 : FpRegs} {rf : RegFile 𝕜}
    (hc : Reads (𝕜 := 𝕜) env .pred c p)
    (h1 : p = true → Describes env r1 rf)
    (h2 : p = false → Describes env r2 rf)
    (hnon : p = true → ∀ (τ : Ty) (k : Nat), (τ, k) ∉ ks → Reads env τ (r2.get τ k) (rf.get (⟨k⟩ : Reg τ))) :
    Describes env (mergeOnKeys ad ks c r1 r2) rf := by
  unfold FpRegs.mergeOnKeys
  split
  · have hp : p = true := by have h := hc 1 rfl; cases p <;> simp at h ⊢
    exact h1 hp
  · have hp : p = false := by have h := hc 0 rfl; cases p <;> simp at h ⊢
    exact h2 hp
  · have hfold : ∀ (l : List (Ty × Nat)) (acc : FpRegs),
        (∀ (τ : Ty) (k : Nat), (τ, k) ∉ l → Reads env τ (acc.get τ k) (rf.get (⟨k⟩ : Reg τ))) →
        Describes env (l.foldl (fun acc q =>
          setKey ad acc (tyCode q.1, q.2) (mkSelpPure c (r1.get q.1 q.2) (r2.get q.1 q.2))) acc) rf := by
      intro l
      induction l with
      | nil => intro acc hacc τ k; exact hacc τ k (by simp)
      | cons q rest ih =>
        intro acc hacc
        apply ih
        intro τ k hnot
        rw [get_setKey]
        split_ifs with heq hdrop
        · exact Reads.unknown env τ _
        · have hpair : (tyCode τ, k) = (tyCode q.1, q.2) := beq_iff_eq.mp heq
          injection hpair with hτ hk
          have hτ' : τ = q.1 := SymRegs.tyCode_inj hτ
          subst hτ'; subst hk
          have hsel := reads_mkSelpPure (u := rf.get (⟨q.2⟩ : Reg q.1)) (v := rf.get (⟨q.2⟩ : Reg q.1)) hc
            (fun hp => h1 hp q.1 q.2) (fun hp => h2 hp q.1 q.2)
          cases p <;> exact hsel
        · exact hacc τ k (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hrest
            · simp at heq
            · exact hnot hrest)
    apply hfold ks r2
    intro τ k hnot
    cases hp : p with
    | true => exact hnon hp τ k hnot
    | false => exact h2 hp τ k

end FpRegs

/-! ### 4.2 Environment Validity & Pure Symbolic Instruction Step (`fpStepInstr`) -/

/-- Minimal, `sorry`-free soundness assumptions on `env` for a CTA launch `L` and thread `tid`.
Works for both clustered and non-clustered launches, and is automatically preserved when updating
loop iteration variables (`Var.iter`). -/
structure FpEnvOk (L : Launch 𝕜) (tid : Nat) (env : Var → Option ℤ) : Prop where
  noInit : ∀ c i, env (.initReg c i) = none
  sreg32 : ∀ sr, sr.width = .w32 → ∀ v, L.sreg tid sr = some v →
    ∀ z, env (.sreg sr) = some z → z = (v : ℤ) ∧ v < 2 ^ 32
  sreg64 : ∀ sr, sr.width = .w64 → ∀ v, L.sreg tid sr = some v →
    ∀ z, env (.sreg sr) = some z → z = (v : ℤ) ∧ v < 2 ^ 64
  param  : ∀ off w v, L.param.load off w = some v → ∀ z, env (.param off w) = some z →
    v.bits? w = some z ∧ v.Fits w

/-- Update `env` at a single variable. -/
def updEnv (env : Var → Option ℤ) (v : Var) (val : Option ℤ) : Var → Option ℤ :=
  fun x => if x = v then val else env x

theorem FpEnvOk.updIter {L : Launch 𝕜} {tid : Nat} {env : Var → Option ℤ}
    (h : FpEnvOk L tid env) (idx : Nat) (val : Option ℤ) :
    FpEnvOk L tid (updEnv env (.iter idx) val) where
  noInit c i := by simp [updEnv, h.noInit]
  sreg32 sr hw v hv z hz := by simp [updEnv] at hz; exact h.sreg32 sr hw v hv z hz
  sreg64 sr hw v hv z hz := by simp [updEnv] at hz; exact h.sreg64 sr hw v hv z hz
  param off w v hv z hz := by simp [updEnv] at hz; exact h.param off w v hv z hz

private theorem option_mapM_length {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → xs.length = ys.length
  | [], ys, h => by simp [pure] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, _, ys', hys', rfl⟩ := h
    simp [option_mapM_length hys']

private theorem option_mapM_getElem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} (h : xs.mapM f = some ys) (k : Nat)
      (hkx : k < xs.length) (hky : k < ys.length),
      f (xs[k]'hkx) = some (ys[k]'hky)
  | [], _, _, _, hkx, _ => by cases hkx
  | x :: xs, ys, h, 0, _, hky => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys', _, rfl⟩ := h
    simpa using hy
  | x :: xs, ys, h, k + 1, hkx, hky => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, _, ys', hys', rfl⟩ := h
    exact option_mapM_getElem hys' k (Nat.lt_of_succ_lt_succ hkx) (Nat.lt_of_succ_lt_succ hky)

/-- Update `r` with vector `.ldv .param` lanes `ds` starting at lane index `j` from constant param offset `off`. -/
def fpSetLdvParam (ad : List (Ty × Nat)) (t : ITy) (w : Width) (off : ℤ) :
    Nat → FpRegs → List (Reg (.bits w)) → FpRegs
  | _, r, [] => r
  | j, r, d :: ds =>
    fpSetLdvParam ad t w off (j + 1) (r.set ad (.bits w) d.idx (pureParamValue t w (.const off) j)) ds

private theorem fpSetLdvParam_disjoint {ad : List (Ty × Nat)} {t : ITy} {w : Width} {off : ℤ} :
    ∀ (j : Nat) {r : FpRegs} (ds : List (Reg (.bits w))),
      r.Disjoint ad → (fpSetLdvParam ad t w off j r ds).Disjoint ad
  | _, _, [], h => h
  | j, _, _ :: ds, h => fpSetLdvParam_disjoint (j + 1) ds (FpRegs.disjoint_set h _ _ _)

private theorem fpSetLdvParam_sound {ad : List (Ty × Nat)} {t : ITy} {w : Width} {off : ℤ}
    {env : Var → Option ℤ} :
    ∀ (j : Nat) {r : FpRegs} {th : Thread 𝕜} (ds : List (Reg (.bits w))) (vs : List (Val 𝕜))
      (hlen : ds.length = vs.length),
      r.Describes env th.regs →
      (∀ (k : Nat) (hk : k < ds.length),
        Reads env (.bits w) (pureParamValue t w (.const off) (j + k)) (vs[k]'(hlen ▸ hk))) →
      (fpSetLdvParam ad t w off j r ds).Describes env
        ((ds.zip vs).foldl (fun th (p : Reg (.bits w) × Val 𝕜) => th.set p.1 p.2) th).regs
  | _, _, _, [], [], _, hr, _ => hr
  | _, _, _, [], _ :: _, hlen, _, _ => by cases hlen
  | _, _, _, _ :: _, [], hlen, _, _ => by cases hlen
  | j, r, th, d :: ds, v :: vs, hlen, hr, hreads => by
    simp only [fpSetLdvParam, List.zip_cons_cons, List.foldl_cons]
    have hlen' : ds.length = vs.length := by simpa using hlen
    have h0 : Reads env (.bits w) (pureParamValue t w (.const off) j) v := by
      simpa using hreads 0 (Nat.zero_lt_succ _)
    have hr' : (r.set ad (.bits w) d.idx (pureParamValue t w (.const off) j)).Describes env (th.set d v).regs :=
      hr.set d h0
    refine fpSetLdvParam_sound (j + 1) ds vs hlen' hr' (fun k hk => ?_)
    have hk' := hreads (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk'

/-- Single-instruction symbolic step on `FpRegs`.
Tracks all integer, predicate, param-load (scalar and vector), sreg, and address-conversion instructions needed for
TMA/global footprint reasoning, and havocs destinations of all other instructions. -/
def fpStepInstr (ad : List (Ty × Nat)) (r : FpRegs) : Instr → FpRegs
  | .movSReg d s => r.set ad B32 d.idx (.var (.sreg s))
  | .movSReg64 d s => r.set ad B64 d.idx (.var (.sreg s))
  | .mov τ d s => r.set ad τ d.idx (r.opnd s)
  | .cvtaToGlobal d s | .cvtaParam d s => r.set ad B64 d.idx (r.opnd s)
  | .ld .param t w d a =>
    match r.addr a with
    | .const off => r.set ad (.bits w) d.idx (pureParamValue t w (.const off) 0)
    | _ => r.havoc [(.bits w, d.idx)]
  | .ldv .param t w ds a =>
    match r.addr a with
    | .const off => fpSetLdvParam ad t w off 0 r ds
    | _ => r.havoc (ds.map fun d => (.bits w, d.idx))
  | .ibin op t d a b => r.set ad (.bits t.width) d.idx (pureMk2 (.ibin op t) (r.opnd a) (r.opnd b))
  | .iun op t d a => r.set ad (.bits t.width) d.idx (pureMk1 (.iun op t) (r.opnd a))
  | .shl t d a n => r.set ad (.bits t.width) d.idx (pureMk2 (.shl t) (r.opnd a) (r.opnd n))
  | .shr t d a n => r.set ad (.bits t.width) d.idx (pureMk2 (.shr t) (r.opnd a) (r.opnd n))
  | .mulWide t d a b => r.set ad (.bits t.width.dbl) d.idx (pureMk2 (.mulWide t) (r.opnd a) (r.opnd b))
  | .madLo t d a b c => r.set ad (.bits t.width) d.idx (pureMk3 (.madLo t) (r.opnd a) (r.opnd b) (r.opnd c))
  | .madWide t d a b c => r.set ad (.bits t.width.dbl) d.idx (pureMk3 (.madWide t) (r.opnd a) (r.opnd b) (r.opnd c))
  | .bfe t d a p n => r.set ad (.bits t.width) d.idx (pureMk3 (.bfe t) (r.opnd a) (r.opnd p) (r.opnd n))
  | .popc t d a => r.set ad B32 d.idx (pureMk1 (.popc t) (r.opnd a))
  | .setp c t d a b => r.set ad .pred d.idx (pureMk2 (.setp c t) (r.opnd a) (r.opnd b))
  | .pbin op d a b => r.set ad .pred d.idx (pureMk2 (.pbin op) (r.opnd a) (r.opnd b))
  | .pnot d a => r.set ad .pred d.idx (pureMk1 .pnot (r.opnd a))
  | .selp t d a b c => r.set ad (.bits t.width) d.idx (mkSelpPure (r.opnd c) (r.opnd a) (r.opnd b))
  | .cvt _ m (.int sd dt) (.int ss st) dw sw d a =>
    if !m.sat && decide (st.bits ≤ sw.bits) && !(r.opnd a).dependsOnRun then
      r.set ad (.bits dw) d.idx (pureMk1 (.cvt ss st sd dt dw) (r.opnd a))
    else r.havoc [(.bits dw, d.idx)]
  | i => r.havoc i.dsts

theorem fpStepInstr_disjoint {ad : List (Ty × Nat)} {r : FpRegs}
    (h : r.Disjoint ad) (i : Instr) : (fpStepInstr ad r i).Disjoint ad := by
  unfold fpStepInstr
  split
  all_goals first
    | exact FpRegs.disjoint_set h _ _ _
    | exact FpRegs.disjoint_havoc h _
    | (split <;> first | exact FpRegs.disjoint_set h _ _ _ | exact fpSetLdvParam_disjoint 0 _ h | exact FpRegs.disjoint_havoc h _)
    | (split_ifs <;> first | exact FpRegs.disjoint_set h _ _ _ | exact FpRegs.disjoint_havoc h _)

private theorem fpDescribes_of_symSet {ad : List (Ty × Nat)} {L : Launch 𝕜} {tid : Nat}
    {env : Var → Option ℤ} {r : FpRegs} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {τ : Ty} {d : Reg τ} {tFp tSym : SymTerm}
    (hr : r.Describes env th.regs)
    (hdst : i.dsts = [(τ, d.idx)])
    (hex : exec L tid i th sh = .next th' sh')
    (hsym : Reads env τ tSym (th'.regs.get d))
    (heval : tFp.eval env = tSym.eval env) :
    (r.set ad τ d.idx tFp).Describes env th'.regs := by
  intro τ' k
  rw [FpRegs.get_set]
  split_ifs with heq hdrop
  · exact Reads.unknown env τ' _
  · obtain ⟨rfl, rfl⟩ := heq
    exact FpRegs.Reads.of_eval_eq heval hsym
  · have hne : (τ', k) ∉ i.dsts := by
      rw [hdst, List.mem_singleton]
      intro h; injection h with h1 h2; exact heq ⟨h1, h2⟩
    rw [exec_frame hex (⟨k⟩ : Reg τ') hne]
    exact hr τ' k

private theorem eval_pureMk1_opnd {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    (r : FpRegs) (f : Fn1) {τ : Ty} (a : Operand τ) :
    (pureMk1 f (r.opnd a)).eval env = (SymTerm.mk1 f (r.toSymRegs.opnd a)).eval env := by
  rw [pureMk1_eq, SymTerm.eval_mk1, SymTerm.eval_mk1]
  simp [SymTerm.eval, FpRegs.eval_opnd_toSymRegs hnoinit]

private theorem eval_pureMk2_opnd {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    (r : FpRegs) {f : Fn2} (hf : ∀ op, f ≠ .pbin op) {τ₁ τ₂ : Ty} (a : Operand τ₁) (b : Operand τ₂) :
    (pureMk2 f (r.opnd a) (r.opnd b)).eval env =
      (SymTerm.mk2 f (r.toSymRegs.opnd a) (r.toSymRegs.opnd b)).eval env := by
  rw [pureMk2_eq, SymTerm.eval_mk2_of_not_pbin _ hf, SymTerm.eval_mk2_of_not_pbin _ hf]
  simp [SymTerm.eval, FpRegs.eval_opnd_toSymRegs hnoinit]

private theorem eval_pureMk3_opnd {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    (r : FpRegs) {f : Fn3} (hf : f ≠ .selp) {τ₁ τ₂ τ₃ : Ty}
    (a : Operand τ₁) (b : Operand τ₂) (c : Operand τ₃) :
    (pureMk3 f (r.opnd a) (r.opnd b) (r.opnd c)).eval env =
      (SymTerm.mk3 f (r.toSymRegs.opnd a) (r.toSymRegs.opnd b) (r.toSymRegs.opnd c)).eval env := by
  rw [pureMk3_eq hf, SymTerm.eval_mk3_of_ne_selp _ hf, SymTerm.eval_mk3_of_ne_selp _ hf]
  simp [SymTerm.eval, FpRegs.eval_opnd_toSymRegs hnoinit]

/-- Soundness of `fpStepInstr` for EVERY PTX instruction (100% `sorry`-free). -/
theorem fpStepInstr_sound {ad : List (Ty × Nat)} {L : Launch 𝕜} {tid : Nat}
    {env : Var → Option ℤ} {r : FpRegs} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (henv : FpEnvOk L tid env)
    (hr : r.Describes env th.regs)
    (hex : exec L tid i th sh = .next th' sh') :
    (fpStepInstr ad r i).Describes env th'.regs := by
  have hsym := hr.toSymRegs henv.noInit
  have hbase := r.toSymRegs_baseReads env th
  cases i with
  | movSReg d s =>
    simp only [fpStepInstr]
    simp only [exec] at hex
    split_ifs at hex with hw32
    obtain ⟨v, hv, hex⟩ := withSome_next hex
    cases hex
    refine hr.set d ?_
    intro z hz
    simp only [SymTerm.eval] at hz
    obtain ⟨rfl, hlt⟩ := henv.sreg32 s hw32 v hv z hz
    have hv_mod : (v : ℤ) % 2 ^ 32 = (v : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg v) (by exact_mod_cast hlt)
    simp only [Val.bits?, Val.Fits, Width.bits]
    rw [hv_mod]
    exact ⟨rfl, Int.natCast_nonneg v, by exact_mod_cast hlt⟩
  | movSReg64 d s =>
    simp only [fpStepInstr]
    simp only [exec] at hex
    split_ifs at hex with hw64
    obtain ⟨v, hv, hex⟩ := withSome_next hex
    cases hex
    refine hr.set d ?_
    intro z hz
    simp only [SymTerm.eval] at hz
    obtain ⟨rfl, hlt⟩ := henv.sreg64 s hw64 v hv z hz
    have hv_mod : (v : ℤ) % 2 ^ 64 = (v : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg v) (by exact_mod_cast hlt)
    simp only [Val.bits?, Val.Fits, Width.bits]
    rw [hv_mod]
    exact ⟨rfl, Int.natCast_nonneg v, by exact_mod_cast hlt⟩
  | mov τ d s =>
    have hst := step_mov (site := 0) hsym hbase hex
    have hget := hst τ d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (FpRegs.eval_opnd_toSymRegs henv.noInit r s)
  | cvtaToGlobal d s =>
    have hst := step_cvtaToGlobal (site := 0) hsym hbase hex
    have hget := hst B64 d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (FpRegs.eval_opnd_toSymRegs henv.noInit r s)
  | cvtaParam d s =>
    have hst := step_cvtaParam (site := 0) hsym hbase hex
    have hget := hst B64 d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (FpRegs.eval_opnd_toSymRegs henv.noInit r s)
  | ibin op t d a b =>
    have hst := step_ibin (site := 0) hsym hbase hex
    have hget := hst (.bits t.width) d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk2_opnd henv.noInit r (by simp) a b)
  | iun op t d a =>
    have hst := step_iun (site := 0) hsym hbase hex
    have hget := hst (.bits t.width) d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk1_opnd henv.noInit r _ a)
  | shl t d a n =>
    have hst := step_shl (site := 0) hsym hbase hex
    have hget := hst (.bits t.width) d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk2_opnd henv.noInit r (by simp) a n)
  | shr t d a n =>
    have hst := step_shr (site := 0) hsym hbase hex
    have hget := hst (.bits t.width) d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk2_opnd henv.noInit r (by simp) a n)
  | mulWide t d a b =>
    have hst := step_mulWide (site := 0) hsym hbase hex
    have hget := hst (.bits t.width.dbl) d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk2_opnd henv.noInit r (by simp) a b)
  | madLo t d a b c =>
    have hst := step_madLo (site := 0) hsym hbase hex
    have hget := hst (.bits t.width) d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk3_opnd henv.noInit r (by simp) a b c)
  | madWide t d a b c =>
    have hst := step_madWide (site := 0) hsym hbase hex
    have hget := hst (.bits t.width.dbl) d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk3_opnd henv.noInit r (by simp) a b c)
  | bfe t d a p n =>
    have hst := step_bfe (site := 0) hsym hbase hex
    have hget := hst (.bits t.width) d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk3_opnd henv.noInit r (by simp) a p n)
  | popc t d a =>
    have hst := step_popc (site := 0) hsym hbase hex
    have hget := hst B32 d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk1_opnd henv.noInit r _ a)
  | setp c t d a b =>
    have hst := step_setp (site := 0) hsym hbase hex
    have hget := hst .pred d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk2_opnd henv.noInit r (by simp) a b)
  | pbin op d a b =>
    simp only [fpStepInstr]
    unfold exec at hex; cases hex
    rw [pureMk2_eq]
    exact hr.set d (reads_pbin (hr.opnd henv.noInit a) (hr.opnd henv.noInit b))
  | pnot d a =>
    have hst := step_pnot (site := 0) hsym hbase hex
    have hget := hst .pred d.idx
    simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
    exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk1_opnd henv.noInit r _ a)
  | selp t d a b c =>
    simp only [fpStepInstr]
    unfold exec at hex; cases hex
    exact hr.set d (FpRegs.reads_mkSelpPure (hr.opnd henv.noInit c)
      (fun _ => hr.opnd henv.noInit a) (fun _ => hr.opnd henv.noInit b))
  | cvt irnd m dt st dw sw d a =>
    cases dt with
    | int sd dtW =>
      cases st with
      | int ss stW =>
        simp only [fpStepInstr]
        split_ifs with hcond
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          cases a with
          | shared off =>
            exact fpDescribes_of_symSet hr rfl hex (Reads.unknown env (.bits dw) _) rfl
          | reg x =>
            have hst := step_cvt_int (site := 0) hsym hbase hex
            have hget := hst (.bits dw) d.idx
            simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
            have hnorun : (r.toSymRegs.opnd (.reg x)).dependsOnRun = false := by
              simp only [FpRegs.opnd, FpRegs.get, SymRegs.opnd, SymRegs.get, FpRegs.toSymRegs,
                Std.HashMap.getD_eq_getD_getElem?, FpRegs.foldr_insert_lookup] at hcond ⊢
              cases hlk : r.lookup (tyCode (.bits sw), x.idx) with
              | none => rfl
              | some v => simp [hlk] at hcond; exact hcond.2
            simp only [hnorun, Bool.false_eq_true, ↓reduceIte, hcond.1.2] at hget
            exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk1_opnd henv.noInit r _ (.reg x))
          | imm v =>
            have hst := step_cvt_int (site := 0) hsym hbase hex
            have hget := hst (.bits dw) d.idx
            simp only [SymRegs.step, SymRegs.get_set, and_self, ↓reduceIte] at hget
            have hnorun : (r.toSymRegs.opnd (.imm v)).dependsOnRun = false := rfl
            simp only [hnorun, Bool.false_eq_true, ↓reduceIte, hcond.1.2] at hget
            exact fpDescribes_of_symSet hr rfl hex hget (eval_pureMk1_opnd henv.noInit r _ (.imm v))
        · exact hr.havoc (fun τ x hx => exec_frame hex x hx)
      | _ => exact hr.havoc (fun τ x hx => exec_frame hex x hx)
    | _ => exact hr.havoc (fun τ x hx => exec_frame hex x hx)
  | ld sp t w d a =>
    cases sp with
    | param =>
      simp only [fpStepInstr]
      cases haddr : r.addr a with
      | const off =>
        simp only [exec] at hex
        cases ha : th.addrIn? .param a with
        | none => rw [ha] at hex; cases hex
        | some p =>
          rw [ha] at hex
          simp only [Launch.placeOf, withSome, Launch.spaceAt, Launch.read, reduceCtorEq,
            false_and, ↓reduceIte] at hex
          obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
          cases hld : L.param.load p t.width with
          | none => rw [hld] at hex; cases hex
          | some v =>
            rw [hld] at hex
            obtain ⟨vw, hvw, hex⟩ := withSome_next hex
            cases hex
            have hp_eq : (p : ℤ) = off := by
              have ha_eq : (r.toSymRegs.addr a).eval env = some off := by
                rw [← FpRegs.eval_addr_toSymRegs henv.noInit, haddr]; rfl
              have haddr' : th.addr? a = some p := by simpa [Thread.addrIn?] using ha
              exact addr_reads hsym hbase a ha_eq haddr'
            have hoff_nat : off.toNat = p := by omega
            refine hr.set d ?_
            have hreads_v : Reads env (.bits t.width) (.var (.param p t.width)) v := by
              intro z hz
              simp only [SymTerm.eval] at hz
              exact henv.param p t.width v hld z hz
            rw [pureParamValue_eq]
            simp only [SymRegs.paramValue, hoff_nat, Nat.zero_mul, Nat.add_zero]
            by_cases hw : w = t.width
            · subst hw
              simp only [↓reduceIte]
              simp only [ITy.widen, ↓reduceIte, Option.some.injEq] at hvw
              subst hvw; exact hreads_v
            · simp only [hw, ↓reduceIte]
              exact reads_widen hw hreads_v hvw
      | _ => exact hr.havoc (fun τ x hx => exec_frame hex x hx)
    | _ => exact hr.havoc (fun τ x hx => exec_frame hex x hx)
  | ldv sp t w ds a =>
    cases sp with
    | param =>
      simp only [fpStepInstr]
      cases haddr : r.addr a with
      | const off =>
        simp only [exec] at hex
        cases ha : th.addrIn? .param a with
        | none => rw [ha] at hex; cases hex
        | some p =>
          rw [ha] at hex
          simp only [Launch.placeOf, withSome, Launch.spaceAt, Launch.read, reduceCtorEq,
            false_and, ↓reduceIte] at hex
          obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
          cases hld : (List.range ds.length).mapM
              (fun j => L.param.load (p + j * t.width.bytes) t.width) with
          | none => rw [hld] at hex; cases hex
          | some rawVs =>
            rw [hld] at hex
            obtain ⟨vs, hvs, hex⟩ := withSome_next hex
            cases hex
            have hp_eq : (p : ℤ) = off := by
              have ha_eq : (r.toSymRegs.addr a).eval env = some off := by
                rw [← FpRegs.eval_addr_toSymRegs henv.noInit, haddr]; rfl
              have haddr' : th.addr? a = some p := by simpa [Thread.addrIn?] using ha
              exact addr_reads hsym hbase a ha_eq haddr'
            have hoff_nat : off.toNat = p := by omega
            have hrawLen : rawVs.length = ds.length := by
              have := option_mapM_length hld
              simpa [List.length_range] using this.symm
            have hvsLen : ds.length = vs.length := by
              have := option_mapM_length hvs
              omega
            refine fpSetLdvParam_sound 0 ds vs hvsLen hr (fun k hk => ?_)
            have hraw_k : L.param.load (p + k * t.width.bytes) t.width = some (rawVs[k]'(hrawLen.symm ▸ hk)) := by
              have := option_mapM_getElem hld k (by simp [hk]) (by omega)
              simpa [List.getElem_range] using this
            have hvw_k : t.widen w (rawVs[k]'(hrawLen.symm ▸ hk)) = some (vs[k]'(hvsLen ▸ hk)) := by
              exact option_mapM_getElem hvs k (by omega) (by omega)
            have hreads_v : Reads env (.bits t.width) (.var (.param (p + k * t.width.bytes) t.width))
                (rawVs[k]'(hrawLen.symm ▸ hk)) := by
              intro z hz
              simp only [SymTerm.eval] at hz
              exact henv.param (p + k * t.width.bytes) t.width _ hraw_k z hz
            rw [pureParamValue_eq]
            simp only [SymRegs.paramValue, Nat.zero_add, hoff_nat]
            by_cases hw : w = t.width
            · subst hw
              simp only [↓reduceIte]
              simp only [ITy.widen, ↓reduceIte, Option.some.injEq] at hvw_k
              rw [← hvw_k]; exact hreads_v
            · simp only [hw, ↓reduceIte]
              exact reads_widen hw hreads_v hvw_k
      | _ => exact hr.havoc (fun τ x hx => exec_frame hex x hx)
    | _ => exact hr.havoc (fun τ x hx => exec_frame hex x hx)
  | _ => exact hr.havoc (fun τ x hx => exec_frame hex x hx)

/-! ### 4.3 Symbolic TMA Obligations & Concrete Soundness -/

/-- A symbolic TMA or global memory store operation collected by `fpExecStmt`. -/
inductive SymTmaOp where
  | store    (site : Nat) (pc : List SymTerm) (tmap : SymTerm) (coords : List SymTerm) (add : Bool)
  | load     (site : Nat) (pc : List SymTerm) (tmap : SymTerm) (coords : List SymTerm) (gather4 : Bool)
  | memStore (site : Nat) (pc : List SymTerm) (addr : SymTerm) (w : Width) (count : Nat)
  deriving Repr

/-- Path-condition satisfaction under `env`: every guard term in `pc` evaluates to `some 1`
(or fails to evaluate to `some 0`; using `∀ g ∈ pc, g.eval env ≠ some 0` handles unknown guards
soundly while still giving `g.eval env = some 1` whenever `g` is known!). -/
def pcHolds (env : Var → Option ℤ) (pc : List SymTerm) : Prop :=
  ∀ g ∈ pc, g.eval env ≠ some 0

theorem pcHolds_nil (env : Var → Option ℤ) : pcHolds env [] := fun _ h => by cases h

theorem pcHolds_cons {env : Var → Option ℤ} {g : SymTerm} {pc : List SymTerm}
    (hg : g.eval env ≠ some 0) (hpc : pcHolds env pc) : pcHolds env (g :: pc) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hg; exact hpc x hx'

theorem pcHolds_of_reads_true {env : Var → Option ℤ} {g : SymTerm}
    (hr : Reads (𝕜 := 𝕜) env .pred g true) : g.eval env ≠ some 0 := by
  intro h0; have := hr 0 h0; cases this

theorem pcHolds_not_of_reads_false {env : Var → Option ℤ} {g : SymTerm}
    (hr : Reads (𝕜 := 𝕜) env .pred g false) : (pureMk1 .pnot g).eval env ≠ some 0 := by
  intro h0
  rw [pureMk1_eq, SymTerm.eval_mk1] at h0
  obtain ⟨z, hz, heq⟩ := eval_app1_some h0
  have hzf := hr z hz
  simp only [Bool.false_eq_true, ↓reduceIte] at hzf
  subst hzf
  simp [Fn1.evalIn, Fn1.eval] at heq

/-- Validity of a collected `SymTmaOp` under `env`, `L`, `AllowWrite`, `AllowRead`:
whenever the path condition holds (`pcHolds env pc`), the tensor map (or global store) address
evaluates cleanly and every placed global cell satisfies `AllowWrite` / `AllowRead`.
For TMA ops, `xs` ranges over all concrete coordinate lists of length `cs.length` agreeing with
every known symbolic coordinate in `cs`; when the full TMA tensor-map extent already lands in
`AllowWrite` / `AllowRead` (by hardware OOB-clipping), no coordinate invariant is needed at all. -/
def SymTmaOp.Valid (env : Var → Option ℤ) (L : Launch 𝕜)
    (AllowWrite AllowRead : Addr → Width → Prop) : SymTmaOp → Prop
  | .store _ pc tm cs _ =>
    pcHolds env pc →
    ∃ pZ, tm.eval env = some pZ ∧
    ∀ xs : List ℤ, xs.length = cs.length →
      (∀ p ∈ cs.zip xs, ∀ z, p.1.eval env = some z → p.2 = toSigned .w32 z) →
      ∀ m, L.tmaps pZ.toNat = some m → m.wellFormed → xs.length = m.dims.length →
        m.elem.bytes ≤ 8 ∧
        ∀ idx < m.boxElems, ∀ a, (m.place xs 0 idx).1 = some a →
          AllowWrite a m.elem ∧ a % m.elem.bytes = 0
  | .load _ pc tm cs gather4 =>
    pcHolds env pc →
    ∃ pZ, tm.eval env = some pZ ∧
    ∀ xs : List ℤ, xs.length = cs.length →
      (∀ p ∈ cs.zip xs, ∀ z, p.1.eval env = some z → p.2 = toSigned .w32 z) →
      ∀ m, L.tmaps pZ.toNat = some m →
        (if gather4 then m.wellFormedGather4 ∧ xs.length = 5 else m.wellFormed ∧ xs.length = m.dims.length) →
        if gather4 then
          ∀ idx < m.gather4Elems, ∀ a, (m.placeGather4 xs 0 idx).1 = some a →
            AllowRead a m.elem
        else
          ∀ idx < m.boxElems, ∀ a, (m.place xs 0 idx).1 = some a →
            AllowRead a m.elem
  | .memStore _ pc addr w count =>
    pcHolds env pc →
    w.bytes ≤ 8 ∧
    ∃ pZ, addr.eval env = some pZ ∧
    ∀ i < count, AllowWrite (pZ.toNat + i * w.bytes) w

/-- Helper relating concrete `cs.mapM (fun c => (th.int? c).map (toSigned .w32))` to every known
symbolic coordinate in `cs.map r.opnd`. -/
private theorem tma_coords_zip {env : Var → Option ℤ} (hnoinit : ∀ c i, env (.initReg c i) = none)
    {r : FpRegs} {th : Thread 𝕜} (hr : r.Describes env th.regs)
    (cs : List (Operand B32)) (xs : List ℤ)
    (hcon : cs.mapM (fun c => (th.int? c).map (toSigned .w32)) = some xs) :
    xs.length = (cs.map r.opnd).length ∧
    ∀ p ∈ (cs.map r.opnd).zip xs, ∀ z, p.1.eval env = some z → p.2 = toSigned .w32 z := by
  induction cs generalizing xs with
  | nil =>
    simp only [List.mapM_nil, pure, Option.pure_def, Option.some.injEq] at hcon
    subst hcon; simp
  | cons c rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at hcon
    obtain ⟨x, hx, xs', hxs', rfl⟩ := hcon
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨zc, hzc, rfl⟩ := hx
    obtain ⟨hlen, hzip⟩ := ih xs' hxs'
    refine ⟨by simp [hlen], ?_⟩
    intro p hp z hz
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · have hreads := hr.opnd hnoinit c z hz
      simp only [Thread.int?] at hzc
      cases hev : th.eval c with
      | int z0 =>
        rw [hev] at hzc hreads
        simp only [Option.some.injEq] at hzc; subst hzc
        simp only [Val.bits?, Option.some.injEq] at hreads
        rw [hreads.1]
      | num _ _ | pair _ _ => rw [hev] at hzc; cases hzc
    · exact hzip p hp' z hz

/-- Concrete soundness of `Instr.tmaStore` from `SymTmaOp.Valid`. -/
theorem exec_tmaStore_frame {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {tm : Operand B64} {cs : List (Operand B32)}
    {s : Address Space.shared.addrTy} {add : Bool}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymTmaOp.store site pc (r.opnd tm) (cs.map r.opnd) add).Valid env L AllowWrite AllowRead)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.tmaStore tm cs s add) th sh = .next th' sh') :
    sh'.global = sh.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    th'.regs = th.regs := by
  simp only [exec] at hex
  obtain ⟨p, hp, hex⟩ := withInt_next hex
  obtain ⟨src, _, hex⟩ := withAddr_next hex
  obtain ⟨srcC, _, hex⟩ := withCell_next hex
  obtain ⟨xs, hxs, hex⟩ := withSome_next hex
  cases htm : L.tmaps p.toNat with
  | none => rw [htm] at hex; cases hex
  | some m =>
    rw [htm] at hex
    obtain ⟨hwf, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    cases hex
    refine ⟨rfl, ?_, rfl⟩
    obtain ⟨pZ, hpZ, hbound⟩ := hvalid hpc
    have hp_eq : pZ = p := by
      have hreads := hr.opnd hnoinit tm pZ hpZ
      rw [hp] at hreads; injection hreads.1 with h; exact h.symm
    subst hp_eq
    obtain ⟨hlen, hzip⟩ := tma_coords_zip hnoinit hr cs xs hxs
    have hmwf : m.wellFormed = true := by
      simp only [not_or, Bool.not_eq_true'] at hwf
      cases h1 : m.wellFormed <;> simp [h1] at hwf ⊢
    have hxs_len : xs.length = m.dims.length := by
      simp only [not_or, Decidable.not_not] at hwf; exact hwf.2
    obtain ⟨hle8, hpl_ok⟩ := hbound xs hlen hzip m htm hmwf hxs_len
    intro op hop
    rw [List.mem_append, List.mem_singleton] at hop
    rcases hop with hop | rfl
    · exact hinf op hop
    · exact ⟨hle8, fun idx hidx dst hpl => hpl_ok idx hidx dst hpl⟩

/-- Concrete soundness of `Instr.tmaLoad` from `SymTmaOp.Valid`. -/
theorem exec_tmaLoad_frame {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {d : Address Space.shared.addrTy} {tm : Operand B64}
    {cs : List (Operand B32)} {b : Address Space.shared.addrTy} {pair : Bool}
    {mask : Option (Operand (.bits .w16))} {gather4 : Bool}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymTmaOp.load site pc (r.opnd tm) (cs.map r.opnd) gather4).Valid env L AllowWrite AllowRead)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.tmaLoad d tm cs b pair mask gather4) th sh = .next th' sh') :
    sh'.global = sh.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    th'.regs = th.regs := by
  simp only [exec] at hex
  obtain ⟨dst, _, hex⟩ := withAddr_next hex
  obtain ⟨dstC, _, hex⟩ := withCell_next hex
  obtain ⟨p, hp, hex⟩ := withInt_next hex
  obtain ⟨bar, _, hex⟩ := withAddr_next hex
  obtain ⟨barC, _, hex⟩ := withCell_next hex
  have hbody : ∀ targets : List (Nat × Nat),
      (withSome (cs.mapM fun c => (th.int? c).map (toSigned .w32))
          "integer operand holds a non-integer value" fun xs =>
        match L.tmaps p.toNat with
        | none => .wrong "cp.async.bulk.tensor: no tensor map at this address"
        | some m =>
          let ok := if gather4 then m.wellFormedGather4 ∧ xs.length = 5 else m.wellFormed ∧ xs.length = m.dims.length
          let bytes := if gather4 then m.gather4Bytes else m.boxBytes
          if !ok then .wrong "cp.async.bulk.tensor: tensor map does not fit"
          else if dstC % m.swizzle.align ≠ 0 then .wrong "cp.async.bulk.tensor: misaligned shared address"
          else if targets.any fun (_, bar) => (sh.mbar bar).isNone then .wrong "cp.async.bulk.tensor: no live mbarrier"
          else if targets.any fun (dst, _) => sh.mbarIn dst bytes then .wrong "cp.async.bulk.tensor: box overlaps an mbarrier object"
          else .next th.next { sh with inflight := sh.inflight ++ targets.map fun (dst, bar) => .tensorLoad m xs dst bar gather4 }) =
        .next th' sh' →
      sh'.global = sh.global ∧
      (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
      th'.regs = th.regs := by
    intro targets h
    obtain ⟨xs, hxs, h⟩ := withSome_next h
    cases htm : L.tmaps p.toNat with
    | none => rw [htm] at h; cases h
    | some m =>
      rw [htm] at h
      obtain ⟨hok, h⟩ := outcome_if_wrong_next h
      obtain ⟨_, h⟩ := outcome_if_wrong_next h
      obtain ⟨_, h⟩ := outcome_if_wrong_next h
      obtain ⟨_, h⟩ := outcome_if_wrong_next h
      cases h
      refine ⟨rfl, ?_, rfl⟩
      obtain ⟨pZ, hpZ, hbound⟩ := hvalid hpc
      have hp_eq : pZ = p := by
        have hreads := hr.opnd hnoinit tm pZ hpZ
        rw [hp] at hreads; injection hreads.1 with h; exact h.symm
      subst hp_eq
      obtain ⟨hlen, hzip⟩ := tma_coords_zip hnoinit hr cs xs hxs
      have hok' : (if gather4 then m.wellFormedGather4 ∧ xs.length = 5 else m.wellFormed ∧ xs.length = m.dims.length) := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not] at hok
        exact hok
      have hres := hbound xs hlen hzip m htm hok'
      intro op hop
      rw [List.mem_append] at hop
      rcases hop with hop | hop
      · exact hinf op hop
      · obtain ⟨tb, _, rfl⟩ := List.mem_map.mp hop
        simp only [AsyncOpAllowed]
        cases gather4 with
        | true =>
          simp only [↓reduceIte] at hres ⊢
          intro idx hidx a hpl; exact hres idx hidx a hpl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hres ⊢
          intro idx hidx a hpl; exact hres idx hidx a hpl
  cases mask with
  | none =>
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    exact hbody [(dstC, barC)] hex
  | some mk =>
    obtain ⟨z, _, hex⟩ := withInt_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    exact hbody _ hex

/-- Concrete soundness of `Instr.bulkReduce` from `SymTmaOp.memStore.Valid`. -/
theorem exec_bulkReduce_frame {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {op : AtomOp} {t : ITy}
    {d : Address Space.global.addrTy} {s : Address Space.shared.addrTy}
    {n : Operand B32} {sZ : ℤ}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hn : r.opnd n = .const sZ)
    (hvalid : (SymTmaOp.memStore site pc (r.addr d) t.width ((sZ % 2 ^ 32).toNat / t.width.bytes)).Valid env L AllowWrite AllowRead)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.bulkReduce op t d s n) th sh = .next th' sh') :
    sh'.global = sh.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    th'.regs = th.regs := by
  simp only [exec] at hex
  obtain ⟨dst, hdst, hex⟩ := withAddr_next hex
  obtain ⟨src, _, hex⟩ := withAddr_next hex
  obtain ⟨_, _, hex⟩ := withCell_next hex
  obtain ⟨z, hz, hex⟩ := withInt_next hex
  obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
  obtain ⟨hal16_n, hex⟩ := outcome_if_wrong_next hex
  obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
  cases hex
  refine ⟨rfl, ?_, rfl⟩
  have hz_eq : z = sZ := by
    have hreads := hr.opnd hnoinit n sZ (by rw [hn]; rfl)
    rw [hz] at hreads; injection hreads.1
  subst hz_eq
  obtain ⟨hw8, pZ, hpZ, hallow⟩ := hvalid hpc
  have hp_eq : (dst : ℤ) = pZ := by
    have ha_sym : (r.toSymRegs.addr d).eval env = some pZ := by
      rw [← FpRegs.eval_addr_toSymRegs hnoinit]; exact hpZ
    exact addr_reads (hr.toSymRegs hnoinit) (r.toSymRegs_baseReads env th) d ha_sym hdst
  have hpt : pZ.toNat = dst := by omega
  have hal16 : dst % 16 = 0 := by simp only [not_or, Decidable.not_not] at hal16_n; exact hal16_n.1
  have hal : dst % t.width.bytes = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by cases t.width <;> decide) (Nat.dvd_of_mod_eq_zero hal16))
  intro x hx
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hinf x hx
  · exact ⟨hw8, hal, fun i hi => by rw [← hpt]; exact hallow i hi⟩

private theorem mapM_option_length {α β : Type} {f : α → Option β} :
    ∀ {ls : List α} {rs : List β}, ls.mapM f = some rs → rs.length = ls.length
  | [], _, h => by simp [List.mapM_nil, pure] at h; subst h; rfl
  | _ :: rest, _, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, _, rs', hrs', rfl⟩ := h
    simp [mapM_option_length hrs']

private theorem foldlM_write_global_frame {M₀ : Mem 𝕜} {AllowWrite AllowRead : Addr → Width → Prop}
    {asyncDsts : List (Ty × Nat)} {a p : Addr} {w : Width} {sp : Space}
    (hw8 : w.bytes ≤ 8) (hal : p % w.bytes = 0)
    (hsp : sp = .global ∨ sp = .generic) :
    ∀ (ixs : List (Nat × Val 𝕜)) (sh sh' : CTAShared 𝕜),
      (∀ ix ∈ ixs, AllowWrite (p + ix.1 * w.bytes) w) →
      FrameMemInv M₀ AllowWrite a sh.global →
      (∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) →
      ixs.foldlM (fun sh (i, x) => sh.write sp (p + i * w.bytes) w x) sh = some sh' →
      FrameMemInv M₀ AllowWrite a sh'.global ∧
      (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
  | [], sh, sh', _, hmem, hinf, h => by
    simp only [List.foldlM_nil, pure, Option.pure_def, Option.some.injEq] at h
    subst h; exact ⟨hmem, hinf⟩
  | (i, x) :: rest, sh, sh', hallow, hmem, hinf, h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨sh1, hwr, hrest⟩ := h
    have hsh1 : sh1 = { sh with global := sh.global.store (p + i * w.bytes) w x } := by
      rcases hsp with rfl | rfl <;> (simp only [CTAShared.write, Option.some.injEq] at hwr; exact hwr.symm)
    subst hsh1
    have hali : (p + i * w.bytes) % w.bytes = 0 := by
      rw [Nat.add_mul_mod_self_right]; exact hal
    exact foldlM_write_global_frame hw8 hal hsp rest
      { sh with global := sh.global.store (p + i * w.bytes) w x } sh'
      (fun ix hix => hallow ix (List.mem_cons_of_mem _ hix))
      (hmem.store (hallow (i, x) List.mem_cons_self) hw8 hali)
      hinf hrest

/-- Concrete soundness of `Instr.st` in `.global`/`.generic` space from `SymTmaOp.Valid`. -/
theorem exec_stGlobal_frame {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {a0 : Addr} {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {sp : Space} {t : ITy} {w : Width}
    {a : Address sp.addrTy} {v : Operand (.bits w)}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hsp : sp = .global ∨ sp = .generic)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymTmaOp.memStore site pc (r.addr a) t.width 1).Valid env L AllowWrite AllowRead)
    (hmem : FrameMemInv M₀ AllowWrite a0 sh.global)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.st sp t w a v) th sh = .next th' sh') :
    FrameMemInv M₀ AllowWrite a0 sh'.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    th'.regs = th.regs := by
  simp only [exec] at hex
  cases ha : th.addrIn? sp a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    have hsp_ne : sp ≠ .shared := by rcases hsp with rfl | rfl <;> decide
    rw [Launch.placeOf_ne_shared hsp_ne] at hex
    simp only [withSome] at hex
    obtain ⟨hal_n, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨x, _, hex⟩ := withSome_next hex
    have hal : p % t.width.bytes = 0 := by simp only [ne_eq, Decidable.not_not] at hal_n; exact hal_n
    have hsp_gl : L.spaceAt sp p t.width.bytes = .global := by
      rcases hsp with rfl | rfl
      · rfl
      · simp only [Launch.spaceAt] at hex ⊢
        split_ifs at hex ⊢ with hpb
        · simp [CTAShared.write] at hex
        · rfl
    rw [hsp_gl] at hex
    simp only [CTAShared.write] at hex
    cases hex
    obtain ⟨hw8, pZ, hpZ, hallow⟩ := hvalid hpc
    have hp_eq : (p : ℤ) = pZ := by
      rcases hsp with rfl | rfl
      · have ha_sym : (r.toSymRegs.addr a).eval env = some pZ := by
          rw [← FpRegs.eval_addr_toSymRegs hnoinit]; exact hpZ
        exact addr_reads (hr.toSymRegs hnoinit) (r.toSymRegs_baseReads env th) a ha_sym ha
      · have ha_sym : (r.toSymRegs.addr a).eval env = some pZ := by
          rw [← FpRegs.eval_addr_toSymRegs hnoinit]; exact hpZ
        exact addr_reads (hr.toSymRegs hnoinit) (r.toSymRegs_baseReads env th) a ha_sym ha
    have hpt : pZ.toNat = p := by omega
    have hallow0 : AllowWrite p t.width := by
      have h0 := hallow 0 (by decide)
      rw [hpt, Nat.zero_mul, Nat.add_zero] at h0; exact h0
    exact ⟨hmem.store hallow0 hw8 hal, hinf, rfl⟩

/-- Concrete soundness of `Instr.stv` in `.global`/`.generic` space from `SymTmaOp.Valid`. -/
theorem exec_stvGlobal_frame {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {a0 : Addr} {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {sp : Space} {t : ITy} {w : Width}
    {a : Address sp.addrTy} {src : List (Operand (.bits w))}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hsp : sp = .global ∨ sp = .generic)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymTmaOp.memStore site pc (r.addr a) t.width src.length).Valid env L AllowWrite AllowRead)
    (hmem : FrameMemInv M₀ AllowWrite a0 sh.global)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.stv sp t w a src) th sh = .next th' sh') :
    FrameMemInv M₀ AllowWrite a0 sh'.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    th'.regs = th.regs := by
  simp only [exec] at hex
  cases ha : th.addrIn? sp a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    have hsp_ne : sp ≠ .shared := by rcases hsp with rfl | rfl <;> decide
    rw [Launch.placeOf_ne_shared hsp_ne] at hex
    simp only [withSome] at hex
    obtain ⟨hal_n, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨xs, hxs, hex⟩ := withSome_next hex
    cases hfl : ((List.range xs.length).zip xs).foldlM
        (fun sh (i, x) => sh.write (L.spaceAt sp p (src.length * t.width.bytes)) (p + i * t.width.bytes) t.width x) sh with
    | none => rw [hfl] at hex; cases hex
    | some sh1 =>
      rw [hfl] at hex; cases hex
      have hlen : xs.length = src.length := mapM_option_length hxs
      cases xs with
      | nil =>
        simp only [List.length_nil, List.range_zero, List.zip_nil_left, List.foldlM_nil,
          pure, Option.pure_def, Option.some.injEq] at hfl
        subst hfl; exact ⟨hmem, hinf, rfl⟩
      | cons x0 xs' =>
        have hsp_gl : L.spaceAt sp p (src.length * t.width.bytes) = .global := by
          rcases hsp with rfl | rfl
          · rfl
          · simp only [Launch.spaceAt] at hfl ⊢
            split_ifs at hfl ⊢ with hpb
            · simp only [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons,
                List.foldlM_cons, CTAShared.write, bind, Option.bind_none] at hfl
              cases hfl
            · rfl
        have hal_full : p % (src.length * t.width.bytes) = 0 := by
          simp only [ne_eq, Decidable.not_not] at hal_n; exact hal_n
        have hal : p % t.width.bytes = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero hal_full))
        obtain ⟨hw8, pZ, hpZ, hallow⟩ := hvalid hpc
        have hp_eq : (p : ℤ) = pZ := by
          rcases hsp with rfl | rfl
          · have ha_sym : (r.toSymRegs.addr a).eval env = some pZ := by
              rw [← FpRegs.eval_addr_toSymRegs hnoinit]; exact hpZ
            exact addr_reads (hr.toSymRegs hnoinit) (r.toSymRegs_baseReads env th) a ha_sym ha
          · have ha_sym : (r.toSymRegs.addr a).eval env = some pZ := by
              rw [← FpRegs.eval_addr_toSymRegs hnoinit]; exact hpZ
            exact addr_reads (hr.toSymRegs hnoinit) (r.toSymRegs_baseReads env th) a ha_sym ha
        have hpt : pZ.toNat = p := by omega
        rw [hsp_gl] at hfl
        have hres := foldlM_write_global_frame hw8 hal (Or.inl rfl) _ sh sh' (fun ix hix => by
          have hi : ix.1 < src.length := by
            rw [← hlen]; exact List.mem_range.mp (List.of_mem_zip hix).1
          rw [← hpt]; exact hallow ix.1 hi) hmem hinf hfl
        exact ⟨hres.1, hres.2, rfl⟩

/-- Concrete soundness of `Instr.atom` in `.global`/`.generic` space from `SymTmaOp.Valid`. -/
theorem exec_atomGlobal_frame {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {a0 : Addr} {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {sp : Space} {op : AtomOp} {t : AtomTy}
    {d : List (Reg (.bits t.width))} {a : Address sp.addrTy}
    {vs : List (Operand (.bits t.width))} {u : Option (Operand (.bits t.width))}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hsp : sp = .global ∨ sp = .generic)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymTmaOp.memStore site pc (r.addr a) t.width vs.length).Valid env L AllowWrite AllowRead)
    (hmem : FrameMemInv M₀ AllowWrite a0 sh.global)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.atom sp op t d a vs u) th sh = .next th' sh') :
    FrameMemInv M₀ AllowWrite a0 sh'.global ∧
    (∀ x ∈ sh'.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) ∧
    (r.havoc (d.map fun x => (.bits t.width, x.idx))).Describes env th'.regs := by
  have hregs : (r.havoc (d.map fun x => (.bits t.width, x.idx))).Describes env th'.regs :=
    hr.havoc (fun τ x hx => exec_frame hex x hx)
  simp only [exec] at hex
  cases ha : th.addrIn? sp a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    have hsp_ne : sp ≠ .shared := by rcases hsp with rfl | rfl <;> decide
    rw [Launch.placeOf_ne_shared hsp_ne] at hex
    simp only [withSome] at hex
    obtain ⟨hal_n, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
    cases hrs : (List.range vs.length).mapM (fun i => (L.read sh (L.spaceAt sp p (vs.length * t.width.bytes))).load (p + i * t.width.bytes) t.width) with
    | none => rw [hrs] at hex; cases hex
    | some rs =>
      rw [hrs] at hex
      obtain ⟨xs, hxs, hex⟩ := withSome_next hex
      cases hfl : ((List.range xs.length).zip xs).foldlM
          (fun sh (i, x) => sh.write (L.spaceAt sp p (vs.length * t.width.bytes)) (p + i * t.width.bytes) t.width x) sh with
      | none => rw [hfl] at hex; cases hex
      | some sh1 =>
        rw [hfl] at hex; cases hex
        have hrs_len : rs.length = vs.length := by
          have := mapM_option_length hrs; simp at this; exact this
        have hlen : xs.length = vs.length := by
          have := mapM_option_length hxs; simp [hrs_len] at this; exact this
        cases xs with
        | nil =>
          simp only [List.length_nil, List.range_zero, List.zip_nil_left, List.foldlM_nil,
            pure, Option.pure_def, Option.some.injEq] at hfl
          subst hfl; exact ⟨hmem, hinf, hregs⟩
        | cons x0 xs' =>
          have hsp_gl : L.spaceAt sp p (vs.length * t.width.bytes) = .global := by
            rcases hsp with rfl | rfl
            · rfl
            · simp only [Launch.spaceAt] at hfl ⊢
              split_ifs at hfl ⊢ with hpb
              · simp only [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons,
                  List.foldlM_cons, CTAShared.write, bind, Option.bind_none] at hfl
                cases hfl
              · rfl
          have hal_full : p % (vs.length * t.width.bytes) = 0 := by
            simp only [ne_eq, Decidable.not_not] at hal_n; exact hal_n
          have hal : p % t.width.bytes = 0 :=
            Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero hal_full))
          obtain ⟨hw8, pZ, hpZ, hallow⟩ := hvalid hpc
          have hp_eq : (p : ℤ) = pZ := by
            rcases hsp with rfl | rfl
            · have ha_sym : (r.toSymRegs.addr a).eval env = some pZ := by
                rw [← FpRegs.eval_addr_toSymRegs hnoinit]; exact hpZ
              exact addr_reads (hr.toSymRegs hnoinit) (r.toSymRegs_baseReads env th) a ha_sym ha
            · have ha_sym : (r.toSymRegs.addr a).eval env = some pZ := by
                rw [← FpRegs.eval_addr_toSymRegs hnoinit]; exact hpZ
              exact addr_reads (hr.toSymRegs hnoinit) (r.toSymRegs_baseReads env th) a ha_sym ha
          have hpt : pZ.toNat = p := by omega
          rw [hsp_gl] at hfl
          have hres := foldlM_write_global_frame hw8 hal (Or.inl rfl) _ sh sh' (fun ix hix => by
            have hi : ix.1 < vs.length := by
              rw [← hlen]; exact List.mem_range.mp (List.of_mem_zip hix).1
            rw [← hpt]; exact hallow ix.1 hi) hmem hinf hfl
          exact ⟨hres.1, hres.2, hregs⟩

/-! ### 4.4 Statement Symbolic Executor (`fpExecStmt`) & Explicit Loop VCs -/

/-- Decidable check whether `SymTerm` mentions variable `v`. -/
def symTermHasVar (v : Var) : SymTerm → Bool
  | .const _ | .unknown => false
  | .var w => w == v
  | .app1 _ a => symTermHasVar v a
  | .app2 _ a b => symTermHasVar v a || symTermHasVar v b
  | .app3 _ a b c => symTermHasVar v a || symTermHasVar v b || symTermHasVar v c

theorem symTerm_eval_updEnv_of_not_hasVar {env : Var → Option ℤ} {v : Var} {val : Option ℤ}
    (hni : ∀ x w, v ≠ .initCell x w) :
    ∀ t : SymTerm, symTermHasVar v t = false → t.eval (updEnv env v val) = t.eval env
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var w, h => by
    simp only [symTermHasVar, beq_eq_false_iff_ne] at h
    simp [SymTerm.eval, updEnv, h]
  | .app1 f a, h => by
    simp only [symTermHasVar] at h
    simp only [SymTerm.eval, symTerm_eval_updEnv_of_not_hasVar hni a h]
    cases f with
    | initCell w =>
      congr 1; funext x
      have hne : Var.initCell x w ≠ v := fun heq => hni x w heq.symm
      simp [updEnv, hne]
    | _ => rfl
  | .app2 f a b, h => by
    simp only [symTermHasVar, Bool.or_eq_false_iff] at h
    simp [SymTerm.eval, symTerm_eval_updEnv_of_not_hasVar hni a h.1, symTerm_eval_updEnv_of_not_hasVar hni b h.2]
  | .app3 f a b c, h => by
    simp only [symTermHasVar, Bool.or_eq_false_iff] at h
    cases f <;> simp only [SymTerm.eval, symTerm_eval_updEnv_of_not_hasVar hni a h.1.1,
      symTerm_eval_updEnv_of_not_hasVar hni b h.1.2, symTerm_eval_updEnv_of_not_hasVar hni c h.2]

/-- First instruction site in a structured `Stmt` (used to identify explicit loop hints). -/
def stmtFirstSite : Stmt → Option Nat
  | .skip => none
  | .instr g => some g.site
  | .seq s1 s2 => stmtFirstSite s1 <|> stmtFirstSite s2
  | .ite _ s1 s2 => stmtFirstSite s1 <|> stmtFirstSite s2
  | .doWhile b _ => stmtFirstSite b

/-- Explicit Verus-style loop invariant hint for a global-touching `doWhile` loop.
Lists ONLY the loop-carried modified registers in terms of `Var.iter iterVar`; all unmodified
registers are carried across the loop automatically. -/
structure FpLoopHint where
  site        : Nat
  iterVar     : Nat
  invModified : List (RegKey × SymTerm)
  deriving Repr

/-- Collected verification conditions for a global-touching `doWhile` loop. -/
inductive SymLoopVC where
  | mk
      (site : Nat)
      (iterVar : Nat)
      (entryPc : List SymTerm)
      (entryRegs : FpRegs)
      (invModified : List (RegKey × SymTerm))
      (bodyRegs : FpRegs)
      (condTerm : SymTerm)
      (bodyExited : Bool)
      (bodyOps : List SymTmaOp)
      (subLoops : List SymLoopVC)
  deriving Repr

/-- Output of running `fpExecStmt` on a `Stmt`. -/
structure FpExecOut where
  regs   : FpRegs
  pc     : List SymTerm
  exited : Bool
  ops    : List SymTmaOp
  loops  : List SymLoopVC
  deriving Repr

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons kv rest ih =>
    simp only [List.lookup] at h
    cases hkq : (k == kv.1) with
    | true =>
      rw [hkq] at h; injection h with hveq
      rw [show (k, v) = kv from Prod.ext (beq_iff_eq.mp hkq) hveq.symm]
      exact List.mem_cons_self
    | false =>
      rw [hkq] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Check that every entry in `rBase` is preserved with an identical `SymTerm` in `rAfter`. -/
def fpCheckBasePreserved (rBase rAfter : FpRegs) : Bool :=
  rBase.all fun kv =>
    match rAfter.lookup kv.1 with
    | some v => symTermEq v kv.2
    | none => false

theorem fpCheckBasePreserved_lookup {rBase rAfter : FpRegs}
    (h : fpCheckBasePreserved rBase rAfter = true) {k : RegKey} {v : SymTerm}
    (hlk : rBase.lookup k = some v) :
    rAfter.lookup k = some v := by
  have hall := List.all_eq_true.mp h (k, v) (mem_of_lookup_eq_some hlk)
  cases h2 : rAfter.lookup k with
  | none => rw [h2] at hall; cases hall
  | some v' =>
    rw [h2] at hall
    have heq := (symTermEq_iff v' v).mp hall
    subst heq; rfl

/-- Check that no term in `r` mentions variable `v`. -/
def fpRegsNoVar (v : Var) (r : FpRegs) : Bool :=
  r.all fun kv => !symTermHasVar v kv.2

theorem fpRegsNoVar_lookup {v : Var} {r : FpRegs} (h : fpRegsNoVar v r = true)
    {k : RegKey} {t : SymTerm} (hlk : r.lookup k = some t) :
    symTermHasVar v t = false := by
  have hall := List.all_eq_true.mp h (k, t) (mem_of_lookup_eq_some hlk)
  simpa using hall

/-- Look up a symbolic predicate guard `g` in a list of statically assumed boolean facts
`(t, b)` (meaning `t.eval env = some (if b then 1 else 0)`), matching both `t` and
`pureMk1 .pnot t`. -/
def lookupAssume (assumes : List (SymTerm × Bool)) (g : SymTerm) : Option Bool :=
  match assumes with
  | [] => none
  | (t, b) :: rest =>
    if symTermEq g t then some b
    else if symTermEq g (pureMk1 .pnot t) then some (!b)
    else lookupAssume rest g

theorem lookupAssume_sound {env : Var → Option ℤ} {assumes : List (SymTerm × Bool)}
    {g : SymTerm} {b : Bool}
    (hassumes : ∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0))
    (hlk : lookupAssume assumes g = some b) :
    g.eval env = some (if b then 1 else 0) := by
  induction assumes with
  | nil => simp [lookupAssume] at hlk
  | cons hd rest ih =>
    rcases hd with ⟨t, tb⟩
    simp only [lookupAssume] at hlk
    have htd : t.eval env = some (if tb then 1 else 0) := hassumes (t, tb) List.mem_cons_self
    split_ifs at hlk with h1 h2
    · injection hlk with hlk; subst hlk
      have heq : g = t := (symTermEq_iff g t).mp h1
      subst heq; exact htd
    · injection hlk with hlk; subst hlk
      have heq : g = pureMk1 .pnot t := (symTermEq_iff g (pureMk1 .pnot t)).mp h2
      subst heq
      rw [pureMk1_eq, SymTerm.eval_mk1]
      cases tb <;> simp [SymTerm.eval, htd, Fn1.evalIn, Fn1.eval]
    · exact ih (fun p hp => hassumes p (List.mem_cons_of_mem _ hp)) hlk

/-- Pure kernel-reducible symbolic footprint executor with static branch assumptions `assumes`.
- When an `.ite` condition (or non-collective instruction guard) matches `lookupAssume assumes`,
  the unreachable branch / dead guarded instruction is skipped soundly without havocing registers.
- Global-free `doWhile` loops are auto-havoced with zero hints (`SafeStmt.of_nonGlobal`).
- Global-touching `doWhile` loops use explicit Verus-style `FpLoopHint`s and emit `SymLoopVC`s. -/
def fpExecStmtA (ad : List (Ty × Nat)) (hints : List FpLoopHint)
    (assumes : List (SymTerm × Bool))
    (r : FpRegs) (pc : List SymTerm) : Stmt → Option FpExecOut
  | .skip => some { regs := r, pc := pc, exited := false, ops := [], loops := [] }
  | .seq s1 s2 => do
    let o1 ← fpExecStmtA ad hints assumes r pc s1
    if o1.exited then
      some o1
    else
      let o2 ← fpExecStmtA ad hints assumes o1.regs o1.pc s2
      some { regs := o2.regs, pc := o2.pc, exited := o2.exited,
             ops := o1.ops ++ o2.ops, loops := o1.loops ++ o2.loops }
  | .ite c s1 s2 => do
    let cg := r.guard c
    match lookupAssume assumes cg with
    | some true =>
      fpExecStmtA ad hints assumes r (cg :: pc) s1
    | some false =>
      fpExecStmtA ad hints assumes r (pureMk1 .pnot cg :: pc) s2
    | none =>
      let o1 ← fpExecStmtA ad hints assumes r (cg :: pc) s1
      let o2 ← fpExecStmtA ad hints assumes r (pureMk1 .pnot cg :: pc) s2
      let ops := o1.ops ++ o2.ops
      let loops := o1.loops ++ o2.loops
      if o1.exited && o2.exited then
        some { regs := [], pc := pc, exited := true, ops := ops, loops := loops }
      else if o1.exited then
        some { regs := o2.regs, pc := o2.pc, exited := false, ops := ops, loops := loops }
      else if o2.exited then
        some { regs := o1.regs, pc := o1.pc, exited := false, ops := ops, loops := loops }
      else
        some { regs := FpRegs.merge ad cg o1.regs o2.regs, pc := pc, exited := false,
               ops := ops, loops := loops }
  | .instr gi =>
    if gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
       gi.instr.collective?.isNone then
      some { regs := r, pc := pc, exited := false, ops := [], loops := [] }
    else
    let gPc := match gi.guard with
      | none => pc
      | some g => r.guard g :: pc
    match gi.instr with
    | .ret =>
      match gi.guard with
      | none => some { regs := [], pc := pc, exited := true, ops := [], loops := [] }
      | some g => some { regs := r, pc := pureMk1 .pnot (r.guard g) :: pc, exited := false, ops := [], loops := [] }
    | .tmaStore tm cs _ add =>
      some { regs := r, pc := pc, exited := false,
             ops := [.store gi.site gPc (r.opnd tm) (cs.map r.opnd) add], loops := [] }
    | .tmaLoad _ tm cs _ _ _ gather4 =>
      some { regs := r, pc := pc, exited := false,
             ops := [.load gi.site gPc (r.opnd tm) (cs.map r.opnd) gather4], loops := [] }
    | .bulkReduce _ t d _ sz =>
      match r.opnd sz with
      | .const sZ =>
        some { regs := r, pc := pc, exited := false,
               ops := [.memStore gi.site gPc (r.addr d) t.width ((sZ % 2 ^ 32).toNat / t.width.bytes)], loops := [] }
      | _ => none
    | .st sp t _ a _ =>
      if sp == .global || sp == .generic then
        some { regs := r, pc := pc, exited := false,
               ops := [.memStore gi.site gPc (r.addr a) t.width 1], loops := [] }
      else
        some { regs := r, pc := pc, exited := false, ops := [], loops := [] }
    | .stv sp t _ a vs =>
      if sp == .global || sp == .generic then
        some { regs := r, pc := pc, exited := false,
               ops := [.memStore gi.site gPc (r.addr a) t.width vs.length], loops := [] }
      else
        some { regs := r, pc := pc, exited := false, ops := [], loops := [] }
    | .atom sp _ t d a vs _ =>
      let r' := r.havoc (d.map fun x => (.bits t.width, x.idx))
      if sp == .global || sp == .generic then
        some { regs := r', pc := pc, exited := false,
               ops := [.memStore gi.site gPc (r.addr a) t.width vs.length], loops := [] }
      else
        some { regs := r', pc := pc, exited := false, ops := [], loops := [] }
    | i =>
      if isFootprintNonGlobal i then
        let r' :=
          if i.collective?.isSome then r.havoc i.dsts
          else
            let rTrue := fpStepInstr ad r i
            match gi.guard with
            | none => rTrue
            | some g => FpRegs.mergeOnKeys ad i.dsts (r.guard g) rTrue r
        some { regs := r', pc := pc, exited := false, ops := [], loops := [] }
      else none
  | .doWhile body c =>
    if stmtIsFootprintNonGlobal body then
      some { regs := r.havoc (stmtDsts body), pc := pc, exited := false, ops := [], loops := [] }
    else do
      let site ← stmtFirstSite body
      let hint ← hints.find? (·.site == site)
      let rBase := (r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)
      if !fpRegsNoVar (.iter hint.iterVar) rBase then none
      else if !(pc.all fun g => !symTermHasVar (.iter hint.iterVar) g) then none
      else if !(assumes.all fun p => !symTermHasVar (.iter hint.iterVar) p.1) then none
      else
        let rInv := rBase.setMany ad hint.invModified
        let oBody ← fpExecStmtA ad hints assumes rInv pc body
        if !oBody.exited && !fpCheckBasePreserved rBase oBody.regs then none
        else
          let vc := SymLoopVC.mk site hint.iterVar pc r hint.invModified oBody.regs
                      (oBody.regs.guard c) oBody.exited oBody.ops oBody.loops
          some { regs := rBase, pc := pc, exited := oBody.exited, ops := [], loops := [vc] }

/-- Pure kernel-reducible symbolic footprint executor for structured PTX statements
(specialization of `fpExecStmtA` with no static branch assumptions). -/
def fpExecStmt (ad : List (Ty × Nat)) (hints : List FpLoopHint)
    (r : FpRegs) (pc : List SymTerm) (s : Stmt) : Option FpExecOut :=
  fpExecStmtA ad hints [] r pc s

/-- Floyd-Hoare validity of a collected `SymLoopVC` (supports nested loops recursively).
The caller provides an iteration invariant `Inv : Nat → Prop` and proves:
1. Entry (`k = 0`): `Inv 0` and every `invModified` key matches `entryRegs`,
2. Body: for every `k` with `Inv k`, all `bodyOps` and `subLoops` are valid under `env[iter := k]`,
3. Back-edge (`k → k + 1`, when `!bodyExited`): if `Inv k` and `condTerm` is not false (`≠ some 0`),
   then `Inv (k + 1)` and every `invModified` key at `k + 1` matches `bodyRegs` at `k`. -/
def SymLoopVC.Valid (env : Var → Option ℤ) (L : Launch 𝕜)
    (AW AR : Addr → Width → Prop) : SymLoopVC → Prop
  | .mk _ iterVar entryPc entryRegs invModified bodyRegs condTerm bodyExited bodyOps subLoops =>
    pcHolds env entryPc →
    ∃ Inv : Nat → Prop,
      Inv 0 ∧
      (∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
        invModified.lookup (tyCode τ, i) = some tInv →
        ∀ z, tInv.eval (updEnv env (.iter iterVar) (some 0)) = some z →
          (entryRegs.get τ i).eval env = some z) ∧
      (∀ k : Nat, Inv k →
        let envK := updEnv env (.iter iterVar) (some (k : ℤ))
        (∀ op ∈ bodyOps, op.Valid envK L AW AR) ∧
        (∀ sl ∈ subLoops, sl.Valid envK L AW AR) ∧
        (bodyExited = false →
          condTerm.eval envK ≠ some 0 →
          Inv (k + 1) ∧
          ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
            invModified.lookup (tyCode τ, i) = some tInv →
            ∀ z, tInv.eval (updEnv env (.iter iterVar) (some ((k + 1 : Nat) : ℤ))) = some z →
              (bodyRegs.get τ i).eval envK = some z))

theorem fpExecStmtA_disjoint {ad : List (Ty × Nat)} {hints : List FpLoopHint}
    {assumes : List (SymTerm × Bool)}
    {s : Stmt} : ∀ {r : FpRegs} {pc : List SymTerm} {out : FpExecOut},
    r.Disjoint ad → fpExecStmtA ad hints assumes r pc s = some out → out.regs.Disjoint ad := by
  induction s with
  | skip =>
    intro r pc out hr h; simp [fpExecStmtA] at h; subst h; exact hr
  | seq s1 s2 ih1 ih2 =>
    intro r pc out hr h
    simp only [fpExecStmtA, bind, Option.bind_eq_some_iff] at h
    obtain ⟨o1, ho1, h⟩ := h
    have hd1 := ih1 hr ho1
    split_ifs at h with hex1
    · injection h with h; subst h; exact hd1
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨o2, ho2, rfl⟩ := h
      dsimp only; exact ih2 hd1 ho2
  | ite c s1 s2 ih1 ih2 =>
    intro r pc out hr h
    simp only [fpExecStmtA] at h
    cases hlk : lookupAssume assumes (r.guard c) with
    | some b =>
      cases b with
      | true =>
        simp only [hlk] at h; exact ih1 hr h
      | false =>
        simp only [hlk] at h; exact ih2 hr h
    | none =>
      simp only [hlk, bind, Option.bind_eq_some_iff] at h
      obtain ⟨o1, ho1, o2, ho2, h⟩ := h
      have hd1 := ih1 hr ho1
      have hd2 := ih2 hr ho2
      split_ifs at h <;> (injection h with h; subst h)
      · exact FpRegs.disjoint_nil ad
      · exact hd2
      · exact hd1
      · exact FpRegs.disjoint_merge hd1 hd2
  | instr gi =>
    intro r pc out hr h
    simp only [fpExecStmtA] at h
    by_cases hskip : (gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
        gi.instr.collective?.isNone) = true
    · simp only [hskip, ↓reduceIte, Option.some.injEq] at h; subst h; exact hr
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases hg : gi.guard <;> (rw [hg] at h; simp only [Option.some.injEq] at h; subst h; first | exact FpRegs.disjoint_nil ad | exact hr)
      · injection h with h; subst h; exact hr
      · injection h with h; subst h; exact hr
      · split at h
        · injection h with h; subst h; exact hr
        · cases h
      · split_ifs at h <;> (injection h with h; subst h; exact hr)
      · split_ifs at h <;> (injection h with h; subst h; exact hr)
      · split_ifs at h <;> (injection h with h; subst h; exact FpRegs.disjoint_havoc hr _)
      · by_cases hng : isFootprintNonGlobal gi.instr = true
        · simp only [hng, ↓reduceIte, Option.some.injEq] at h; subst h
          dsimp only
          by_cases hcol : gi.instr.collective?.isSome = true
          · simp only [hcol, ↓reduceIte]; exact FpRegs.disjoint_havoc hr _
          · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
            cases gi.guard with
            | none => exact fpStepInstr_disjoint hr _
            | some g => exact FpRegs.disjoint_mergeOnKeys (fpStepInstr_disjoint hr _) hr
        · simp only [hng, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | doWhile body c ih =>
    intro r pc out hr h
    simp only [fpExecStmtA] at h
    by_cases hng : stmtIsFootprintNonGlobal body = true
    · simp only [hng, ↓reduceIte, Option.some.injEq] at h; subst h; exact FpRegs.disjoint_havoc hr _
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at h
      obtain ⟨site, _, hint, _, h⟩ := h
      by_cases hnv : (!fpRegsNoVar (.iter hint.iterVar) ((r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst))) = true
      · simp only [hnv, ↓reduceIte] at h; cases h
      · simp only [hnv, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hpc : (!(pc.all fun g => !symTermHasVar (.iter hint.iterVar) g)) = true
        · simp only [hpc, ↓reduceIte] at h; cases h
        · simp only [hpc, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hass : (!(assumes.all fun p => !symTermHasVar (.iter hint.iterVar) p.1)) = true
          · simp only [hass, ↓reduceIte] at h; cases h
          · simp only [hass, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
            obtain ⟨oBody, _, h⟩ := h
            by_cases hbp : (!oBody.exited && !fpCheckBasePreserved ((r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)) oBody.regs) = true
            · simp only [hbp, ↓reduceIte] at h; cases h
            · simp only [hbp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
              exact FpRegs.disjoint_havocKeys (FpRegs.disjoint_havoc hr _) _

theorem fpExecStmt_disjoint {ad : List (Ty × Nat)} {hints : List FpLoopHint}
    {s : Stmt} : ∀ {r : FpRegs} {pc : List SymTerm} {out : FpExecOut},
    r.Disjoint ad → fpExecStmt ad hints r pc s = some out → out.regs.Disjoint ad :=
  fpExecStmtA_disjoint

private theorem lookup_setMany_cases {ad : List (Ty × Nat)} {r : FpRegs}
    (kvs : List (RegKey × SymTerm)) (τ : Ty) (i : Nat) :
    (r.setMany ad kvs).get τ i = .unknown ∨
    (kvs.lookup (tyCode τ, i) = none ∧ (r.setMany ad kvs).get τ i = r.get τ i) ∨
    ∃ v, kvs.lookup (tyCode τ, i) = some v ∧ (r.setMany ad kvs).get τ i = v := by
  unfold FpRegs.setMany
  induction kvs with
  | nil => exact .inr (.inl ⟨rfl, rfl⟩)
  | cons kv rest ih =>
    simp only [List.foldr_cons, List.lookup]
    rw [FpRegs.get_setKey]
    cases hkq : ((tyCode τ, i) == kv.1) with
    | true =>
      simp only [↓reduceIte]
      split_ifs with hdrop
      · exact .inl rfl
      · exact .inr (.inr ⟨kv.2, rfl, rfl⟩)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem reads_of_eval_imp {env₁ env₂ : Var → Option ℤ} {τ : Ty} {x y : SymTerm} {v : τ.Holds 𝕜}
    (himp : ∀ z, x.eval env₁ = some z → y.eval env₂ = some z) (hy : Reads env₂ τ y v) :
    Reads env₁ τ x v := by
  cases τ <;> (intro z hz; exact hy z (himp z hz))

set_option maxHeartbeats 800000 in
/-- Main symbolic-to-concrete Hoare bridge with static branch assumptions: any successful
`fpExecStmtA` run whose assumptions hold under `env` and whose collected ops and loop VCs
are valid produces a concrete `SafeStmt` derivation! -/
theorem fpExecStmtA_sound {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {hints : List FpLoopHint} {assumes : List (SymTerm × Bool)}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (s : Stmt) :
    ∀ {env : Var → Option ℤ} {r : FpRegs} {pc : List SymTerm} {out : FpExecOut},
      FpEnvOk L tid env →
      (∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0)) →
      r.Disjoint ad →
      (∀ p ∈ stmtAsyncDsts s, p ∈ ad) →
      fpExecStmtA ad hints assumes r pc s = some out →
      (∀ op ∈ out.ops, op.Valid env L AW AR) →
      (∀ vc ∈ out.loops, vc.Valid env L AW AR) →
      SafeStmt L tid AW AR ad
        (fun rf => pcHolds env pc ∧ r.Describes env rf) s
        (fun rf => if out.exited then False else pcHolds env out.pc ∧ out.regs.Describes env rf) := by
  induction s with
  | skip =>
    intro env r pc out henv _ hdisj had hfp hops hloops
    simp only [fpExecStmtA, Option.some.injEq] at hfp; subst hfp
    exact .skip (fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpRegs.Describes.regInv hdisj) rf rf' hag hd⟩)
  | seq s1 s2 ih1 ih2 =>
    intro env r pc out henv hassumes hdisj had hfp hops hloops
    simp only [fpExecStmtA, bind, Option.bind_eq_some_iff] at hfp
    obtain ⟨o1, ho1, hfp⟩ := hfp
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    have hd1 := fpExecStmtA_disjoint hdisj ho1
    split_ifs at hfp with hex1
    · injection hfp with hfp; subst hfp
      have hs1 := ih1 henv hassumes hdisj had1 ho1 hops hloops
      simp only [hex1, ↓reduceIte] at hs1 ⊢
      exact .seq hs1 (.of_false (fun _ _ _ h => h) s2)
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hfp
      obtain ⟨o2, ho2, rfl⟩ := hfp
      have hs1 := ih1 henv hassumes hdisj had1 ho1
        (fun op hop => hops op (List.mem_append_left _ hop))
        (fun vc hvc => hloops vc (List.mem_append_left _ hvc))
      have hs2 := ih2 henv hassumes hd1 had2 ho2
        (fun op hop => hops op (List.mem_append_right _ hop))
        (fun vc hvc => hloops vc (List.mem_append_right _ hvc))
      simp only [hex1, Bool.false_eq_true, ↓reduceIte] at hs1
      exact .seq hs1 hs2
  | ite c s1 s2 ih1 ih2 =>
    intro env r pc out henv hassumes hdisj had hfp hops hloops
    have hdout : out.regs.Disjoint ad := fpExecStmtA_disjoint hdisj hfp
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    have hPre : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ r.Describes env rf) :=
      fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpRegs.Describes.regInv hdisj) rf rf' hag hd⟩
    have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => if out.exited then False else pcHolds env out.pc ∧ out.regs.Describes env rf) := by
      intro rf rf' hag h; split_ifs at h ⊢
      exact ⟨h.1, (FpRegs.Describes.regInv hdout) rf rf' hag h.2⟩
    have hT_pre : ∀ rf : RegFile 𝕜, (pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = true →
        pcHolds env (r.guard c :: pc) ∧ r.Describes env rf := by
      intro rf ⟨⟨hpc, hd⟩, hc⟩
      have hrg := hd.reads_guard henv.noInit c
      rw [hc] at hrg
      exact ⟨pcHolds_cons (pcHolds_of_reads_true hrg) hpc, hd⟩
    have hF_pre : ∀ rf : RegFile 𝕜, (pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = false →
        pcHolds env (pureMk1 .pnot (r.guard c) :: pc) ∧ r.Describes env rf := by
      intro rf ⟨⟨hpc, hd⟩, hc⟩
      have hrg := hd.reads_guard henv.noInit c
      rw [hc] at hrg
      exact ⟨pcHolds_cons (pcHolds_not_of_reads_false hrg) hpc, hd⟩
    simp only [fpExecStmtA] at hfp
    cases hlk : lookupAssume assumes (r.guard c) with
    | some b =>
      have hcg := lookupAssume_sound hassumes hlk
      cases b with
      | true =>
        simp only [hlk] at hfp
        have hs1 := ih1 henv hassumes hdisj had1 hfp hops hloops
        have hF_false : ∀ rf : RegFile 𝕜, (pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = false → False := by
          intro rf ⟨⟨_, hd⟩, hc⟩
          have hrg := hd.reads_guard henv.noInit c
          rw [hc] at hrg
          have h10 := hrg 1 (by simpa using hcg)
          simp at h10
        exact .ite hPre
          (.conseq (hPre.and_guard hb32 c true) hPost hT_pre hs1 (fun _ h => h))
          (.conseq (hPre.and_guard hb32 c false) hPost hF_false (.of_false hPost s2) (fun _ h => h))
      | false =>
        simp only [hlk] at hfp
        have hs2 := ih2 henv hassumes hdisj had2 hfp hops hloops
        have hT_false : ∀ rf : RegFile 𝕜, (pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = true → False := by
          intro rf ⟨⟨_, hd⟩, hc⟩
          have hrg := hd.reads_guard henv.noInit c
          rw [hc] at hrg
          have h01 := hrg 0 (by simpa using hcg)
          simp at h01
        exact .ite hPre
          (.conseq (hPre.and_guard hb32 c true) hPost hT_false (.of_false hPost s1) (fun _ h => h))
          (.conseq (hPre.and_guard hb32 c false) hPost hF_pre hs2 (fun _ h => h))
    | none =>
      simp only [hlk, bind, Option.bind_eq_some_iff] at hfp
      obtain ⟨o1, ho1, o2, ho2, hfp⟩ := hfp
      have hd1 := fpExecStmtA_disjoint hdisj ho1
      have hd2 := fpExecStmtA_disjoint hdisj ho2
      have hs1 := ih1 henv hassumes hdisj had1 ho1
        (fun op hop => hops op (by split_ifs at hfp <;> (injection hfp with h; subst h; exact List.mem_append_left _ hop)))
        (fun vc hvc => hloops vc (by split_ifs at hfp <;> (injection hfp with h; subst h; exact List.mem_append_left _ hvc)))
      have hs2 := ih2 henv hassumes hdisj had2 ho2
        (fun op hop => hops op (by split_ifs at hfp <;> (injection hfp with h; subst h; exact List.mem_append_right _ hop)))
        (fun vc hvc => hloops vc (by split_ifs at hfp <;> (injection hfp with h; subst h; exact List.mem_append_right _ hvc)))
      split_ifs at hfp with h12 h1e h2e
      · injection hfp with hfp; subst hfp
        simp only [Bool.and_eq_true] at h12
        simp only [h12.1, ↓reduceIte] at hs1
        simp only [h12.2, ↓reduceIte] at hs2
        exact .ite hPre
          (.conseq (hPre.and_guard hb32 c true) hPost hT_pre hs1 (fun _ h => h))
          (.conseq (hPre.and_guard hb32 c false) hPost hF_pre hs2 (fun _ h => h))
      · injection hfp with hfp; subst hfp
        have h2f : o2.exited = false := by cases h2 : o2.exited <;> simp [h1e, h2] at h12 ⊢
        simp only [h1e, ↓reduceIte] at hs1
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hs2
        exact .ite hPre
          (.conseq (hPre.and_guard hb32 c true) hPost hT_pre hs1 (fun _ h => h.elim))
          (.conseq (hPre.and_guard hb32 c false) hPost hF_pre hs2 (fun _ h => h))
      · injection hfp with hfp; subst hfp
        have h1f : o1.exited = false := by cases h1 : o1.exited <;> simp [h1] at h1e ⊢
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hs1
        simp only [h2e, ↓reduceIte] at hs2
        exact .ite hPre
          (.conseq (hPre.and_guard hb32 c true) hPost hT_pre hs1 (fun _ h => h))
          (.conseq (hPre.and_guard hb32 c false) hPost hF_pre hs2 (fun _ h => h.elim))
      · injection hfp with hfp; subst hfp
        have h1f : o1.exited = false := by cases h1 : o1.exited <;> simp [h1] at h1e ⊢
        have h2f : o2.exited = false := by cases h2 : o2.exited <;> simp [h2] at h2e ⊢
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hs1
        simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hs2
        have hT : SafeStmt L tid AW AR ad
            (fun rf => (pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = true) s1
            (fun rf => pcHolds env pc ∧ (FpRegs.merge ad (r.guard c) o1.regs o2.regs).Describes env rf) := by
          have hP1 := SafeStmt.purePre (φ := pcHolds env pc ∧ Reads (𝕜 := 𝕜) env .pred (r.guard c) true)
            hs1.regInv_pre hs1.regInv_post (fun _ => hs1)
          exact .conseq (hPre.and_guard hb32 c true) hPost
            (fun rf ⟨⟨hpc, hd⟩, hc⟩ =>
              let hrg := hc ▸ hd.reads_guard henv.noInit c
              ⟨⟨hpc, hrg⟩, pcHolds_cons (pcHolds_of_reads_true hrg) hpc, hd⟩)
            hP1
            (fun rf ⟨⟨hpc, hrg⟩, _, hd1'⟩ =>
              ⟨hpc, FpRegs.Describes.merge hrg (fun _ => hd1') (fun h => by cases h)⟩)
        have hF : SafeStmt L tid AW AR ad
            (fun rf => (pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = false) s2
            (fun rf => pcHolds env pc ∧ (FpRegs.merge ad (r.guard c) o1.regs o2.regs).Describes env rf) := by
          have hP2 := SafeStmt.purePre (φ := pcHolds env pc ∧ Reads (𝕜 := 𝕜) env .pred (r.guard c) false)
            hs2.regInv_pre hs2.regInv_post (fun _ => hs2)
          exact .conseq (hPre.and_guard hb32 c false) hPost
            (fun rf ⟨⟨hpc, hd⟩, hc⟩ =>
              let hrg := hc ▸ hd.reads_guard henv.noInit c
              ⟨⟨hpc, hrg⟩, pcHolds_cons (pcHolds_not_of_reads_false hrg) hpc, hd⟩)
            hP2
            (fun rf ⟨⟨hpc, hrg⟩, _, hd2'⟩ =>
              ⟨hpc, FpRegs.Describes.merge hrg (fun h => by cases h) (fun _ => hd2')⟩)
        exact .ite hPre hT hF
  | instr gi =>
    intro env r pc out henv hassumes hdisj had hfp hops hloops
    have hPre : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ r.Describes env rf) :=
      fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpRegs.Describes.regInv hdisj) rf rf' hag hd⟩
    have hdout := fpExecStmtA_disjoint hdisj hfp
    have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => if out.exited then False else pcHolds env out.pc ∧ out.regs.Describes env rf) := by
      intro rf rf' hag h; split_ifs at h ⊢
      exact ⟨h.1, (FpRegs.Describes.regInv hdout) rf rf' hag h.2⟩
    -- Helper to split `execG` into guard-true and guard-false cases (including `status`).
    have hexecG : ∀ {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜},
        execG L tid gi th sh = .next th' sh' →
        (gi.guard.all (·.holds th.regs) = true ∧
          ∃ th1, exec L tid gi.instr th sh = .next th1 sh' ∧ th'.regs = th1.regs ∧ th'.status = th1.status) ∨
        (∃ g, gi.guard = some g ∧ g.holds th.regs = false ∧ th' = th.next ∧ sh' = sh) := by
      have hexAcc : ∀ {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜},
          execAccess L tid gi.instr th sh = .next th' sh' →
          ∃ th1, exec L tid gi.instr th sh = .next th1 sh' ∧ th'.regs = th1.regs ∧ th'.status = th1.status := by
        intro th th' sh sh' h
        unfold execAccess at h
        obtain ⟨_, h⟩ := outcome_if_wrong_next h
        obtain ⟨_, h⟩ := outcome_if_wrong_next h
        by_cases haw : th.tc.awaits tid gi.instr sh.inflight = true
        · simp only [haw, ↓reduceIte] at h; cases h
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
          cases h0 : exec L tid gi.instr th sh with
          | wrong _ | block => rw [h0] at h; cases h
          | next th1 sh1 =>
            rw [h0] at h; injection h with h1 h2; subst h1; subst h2
            exact ⟨th1, rfl, rfl, rfl⟩
      intro th th' sh sh' hex
      unfold execG at hex
      cases hg : gi.guard with
      | none => simp only [hg] at hex; exact .inl ⟨rfl, hexAcc hex⟩
      | some g =>
        simp only [hg] at hex
        cases hhold : g.holds th.regs with
        | true => simp only [hhold, ↓reduceIte] at hex; exact .inl ⟨by simp [hhold], hexAcc hex⟩
        | false =>
          simp only [hhold, Bool.false_eq_true, ↓reduceIte, Outcome.next.injEq] at hex
          rcases hex with ⟨rfl, rfl⟩
          exact .inr ⟨g, rfl, hhold, rfl, rfl⟩
    -- Helper for async destinations when `gi.instr` is a collective.
    have hasync_col : ∀ rf : RegFile 𝕜, (pcHolds env pc ∧ r.Describes env rf) →
        match gi.instr with
        | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | _ => True := by
      intro _ _
      cases hi : gi.instr <;> simp only [stmtAsyncDsts, hi] at had ⊢ <;> try trivial
      · intro x hx; exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · intro x hx; exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    simp only [fpExecStmtA] at hfp
    by_cases hskip : (gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
        gi.instr.collective?.isNone) = true
    · simp only [hskip, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      simp only [Bool.and_eq_true] at hskip
      obtain ⟨hgany, hnone⟩ := hskip
      cases hg : gi.guard with
      | none => simp [hg] at hgany
      | some g =>
        simp only [hg, Option.any_some, beq_iff_eq] at hgany
        have hcg0 := lookupAssume_sound hassumes hgany
        refine .instr hPre hPost ?_ (fun hcol => by
          simp only [Option.isNone_iff_eq_none] at hnone
          rw [hnone] at hcol; cases hcol)
        intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨hgall, _⟩ | ⟨g', hgeq, _, rfl, rfl⟩
        · simp only [hg, Option.all_some] at hgall
          have hrg := hd.reads_guard henv.noInit g
          rw [hgall] at hrg
          have h01 := hrg 0 (by simpa using hcg0)
          simp at h01
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
    simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hfp
    split at hfp
    · rename_i hret
      cases hg : gi.guard with
      | none =>
        simp only [hg, Option.some.injEq] at hfp; subst hfp
        refine .instr hPre hPost ?_ (fun hcol => by rw [hret] at hcol; cases hcol)
        intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨_, th1, hex', _, hst1⟩ | ⟨_, hbad, _⟩
        · rw [hret] at hex'; simp only [exec] at hex'; cases hex'
          exact ⟨hmem, hinf, fun hne => absurd hst1 hne⟩
        · rw [hg] at hbad; cases hbad
      | some g =>
        simp only [hg, Option.some.injEq] at hfp; subst hfp
        refine .instr hPre hPost ?_ (fun hcol => by rw [hret] at hcol; cases hcol)
        intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨_, th1, hex', _, hst1⟩ | ⟨g', hg', hgf, rfl, rfl⟩
        · rw [hret] at hex'; simp only [exec] at hex'; cases hex'
          exact ⟨hmem, hinf, fun hne => absurd hst1 hne⟩
        · rw [hg] at hg'; injection hg' with hg'; subst hg'
          have hrg := hd.reads_guard henv.noInit g
          rw [hgf] at hrg
          exact ⟨hmem, hinf, fun _ => ⟨pcHolds_cons (pcHolds_not_of_reads_false hrg) hpc, hd⟩⟩
    · rename_i tm cs s add hst
      simp only [Option.some.injEq] at hfp; subst hfp
      have hop : (SymTmaOp.store gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
          (r.opnd tm) (cs.map r.opnd) add).Valid env L AW AR :=
        hops _ List.mem_cons_self
      refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
      intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
      rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
      · rw [hst] at hex'
        have hgpc : pcHolds env (match gi.guard with | none => pc | some g => r.guard g :: pc) := by
          cases hg : gi.guard with
          | none => exact hpc
          | some g =>
            simp only [hg, Option.all_some] at hgd
            have hrg := hd.reads_guard henv.noInit g; rw [hgd] at hrg
            exact pcHolds_cons (pcHolds_of_reads_true hrg) hpc
        obtain ⟨hgl, hinf', hreg⟩ := exec_tmaStore_frame henv.noInit hd hgpc hop hinf hex'
        exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
      · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
    · rename_i d tm cs b pair mask gather4 hld
      simp only [Option.some.injEq] at hfp; subst hfp
      have hop : (SymTmaOp.load gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
          (r.opnd tm) (cs.map r.opnd) gather4).Valid env L AW AR :=
        hops _ List.mem_cons_self
      refine .instr hPre hPost ?_ (fun hcol => by rw [hld] at hcol; cases hcol)
      intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
      rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
      · rw [hld] at hex'
        have hgpc : pcHolds env (match gi.guard with | none => pc | some g => r.guard g :: pc) := by
          cases hg : gi.guard with
          | none => exact hpc
          | some g =>
            simp only [hg, Option.all_some] at hgd
            have hrg := hd.reads_guard henv.noInit g; rw [hgd] at hrg
            exact pcHolds_cons (pcHolds_of_reads_true hrg) hpc
        obtain ⟨hgl, hinf', hreg⟩ := exec_tmaLoad_frame henv.noInit hd hgpc hop hinf hex'
        exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
      · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
    · rename_i op t d s sz hbr
      cases hsz : r.opnd sz with
      | const sZ =>
        simp only [hsz, Option.some.injEq] at hfp; subst hfp
        have hop : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
            (r.addr d) t.width ((sZ % 2 ^ 32).toNat / t.width.bytes)).Valid env L AW AR :=
          hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hbr] at hcol; cases hcol)
        intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · rw [hbr] at hex'
          have hgpc : pcHolds env (match gi.guard with | none => pc | some g => r.guard g :: pc) := by
            cases hg : gi.guard with
            | none => exact hpc
            | some g =>
              simp only [hg, Option.all_some] at hgd
              have hrg := hd.reads_guard henv.noInit g; rw [hgd] at hrg
              exact pcHolds_cons (pcHolds_of_reads_true hrg) hpc
          obtain ⟨hgl, hinf', hreg⟩ := exec_bulkReduce_frame henv.noInit hd hgpc hsz hop hinf hex'
          exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
      | _ => simp [hsz] at hfp
    · rename_i sp t w a v hst
      by_cases hsp : (sp == .global || sp == .generic) = true
      · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        have hsp' : sp = .global ∨ sp = .generic := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsp; exact hsp
        have hop : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
            (r.addr a) t.width 1).Valid env L AW AR := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · rw [hst] at hex'
          have hgpc : pcHolds env (match gi.guard with | none => pc | some g => r.guard g :: pc) := by
            cases hg : gi.guard with
            | none => exact hpc
            | some g =>
              simp only [hg, Option.all_some] at hgd
              have hrg := hd.reads_guard henv.noInit g; rw [hgd] at hrg
              exact pcHolds_cons (pcHolds_of_reads_true hrg) hpc
          obtain ⟨hmem', hinf', hreg⟩ := exec_stGlobal_frame hsp' henv.noInit hd hgpc hop hmem hinf hex'
          exact ⟨hmem', hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        have hng : isFootprintNonGlobal gi.instr = true := by
          rw [hst]; cases sp <;> simp_all [isFootprintNonGlobal]
        refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨_, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
          have hreg : r.Describes env th1.regs := by
            rw [hst] at hex'
            intro τ k; rw [exec_frame hex' (⟨k⟩ : Reg τ) (by simp [Instr.dsts])]; exact hd τ k
          exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1]; exact hreg⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
    · rename_i sp t w a vs hstv
      by_cases hsp : (sp == .global || sp == .generic) = true
      · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        have hsp' : sp = .global ∨ sp = .generic := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsp; exact hsp
        have hop : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
            (r.addr a) t.width vs.length).Valid env L AW AR := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hstv] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · rw [hstv] at hex'
          have hgpc : pcHolds env (match gi.guard with | none => pc | some g => r.guard g :: pc) := by
            cases hg : gi.guard with
            | none => exact hpc
            | some g =>
              simp only [hg, Option.all_some] at hgd
              have hrg := hd.reads_guard henv.noInit g; rw [hgd] at hrg
              exact pcHolds_cons (pcHolds_of_reads_true hrg) hpc
          obtain ⟨hmem', hinf', hreg⟩ := exec_stvGlobal_frame hsp' henv.noInit hd hgpc hop hmem hinf hex'
          exact ⟨hmem', hinf', fun _ => ⟨hpc, by rw [hreg1, hreg]; exact hd⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        have hng : isFootprintNonGlobal gi.instr = true := by
          rw [hstv]; cases sp <;> simp_all [isFootprintNonGlobal]
        refine .instr hPre hPost ?_ (fun hcol => by rw [hstv] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨_, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
          have hreg : r.Describes env th1.regs := by
            rw [hstv] at hex'
            intro τ k; rw [exec_frame hex' (⟨k⟩ : Reg τ) (by simp [Instr.dsts])]; exact hd τ k
          exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1]; exact hreg⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd⟩⟩
    · rename_i sp op t d a vs u hatom
      by_cases hsp : (sp == .global || sp == .generic) = true
      · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        have hsp' : sp = .global ∨ sp = .generic := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hsp; exact hsp
        have hop : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
            (r.addr a) t.width vs.length).Valid env L AW AR := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hatom] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · rw [hatom] at hex'
          have hgpc : pcHolds env (match gi.guard with | none => pc | some g => r.guard g :: pc) := by
            cases hg : gi.guard with
            | none => exact hpc
            | some g =>
              simp only [hg, Option.all_some] at hgd
              have hrg := hd.reads_guard henv.noInit g; rw [hgd] at hrg
              exact pcHolds_cons (pcHolds_of_reads_true hrg) hpc
          obtain ⟨hmem', hinf', hreg⟩ := exec_atomGlobal_frame hsp' henv.noInit hd hgpc hop hmem hinf hex'
          exact ⟨hmem', hinf', fun _ => ⟨hpc, by rw [hreg1]; exact hreg⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        have hng : isFootprintNonGlobal gi.instr = true := by
          rw [hatom]; cases sp <;> simp_all [isFootprintNonGlobal]
        refine .instr hPre hPost ?_ (fun hcol => by rw [hatom] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
        rcases hexecG hex with ⟨_, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, rfl⟩
        · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
          have hreg : (r.havoc (d.map fun x => (.bits t.width, x.idx))).Describes env th1.regs := by
            rw [hatom] at hex'
            exact hd.havoc (fun τ x hx => exec_frame hex' x hx)
          exact ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, by rw [hreg1]; exact hreg⟩⟩
        · exact ⟨hmem, hinf, fun _ => ⟨hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
    · rename_i instr_i _ _ _ _ _ _ _
      by_cases hng : isFootprintNonGlobal gi.instr = true
      · simp only [hng, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        refine .instr hPre hPost ?_ ?_
        · intro M₀ a th th' sh sh' ⟨hpc, hd⟩ hmem hinf hex
          rcases hexecG hex with ⟨hgd, th1, hex', hreg1, _⟩ | ⟨g, hg, hgf, rfl, rfl⟩
          · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            refine ⟨hgl ▸ hmem, hinf', fun _ => ⟨hpc, ?_⟩⟩
            dsimp only
            rw [hreg1]
            by_cases hcol : gi.instr.collective?.isSome = true
            · simp only [hcol, ↓reduceIte]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)
            · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
              cases hg : gi.guard with
              | none => exact fpStepInstr_sound henv hd hex'
              | some g =>
                simp only [hg, Option.all_some] at hgd
                have hrg := hd.reads_guard henv.noInit g; rw [hgd] at hrg
                exact FpRegs.Describes.mergeOnKeys hrg (fun _ => fpStepInstr_sound henv hd hex') (fun h => by cases h)
                  (fun _ τ k hnot => by rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot]; exact hd τ k)
          · refine ⟨hmem, hinf, fun _ => ⟨hpc, ?_⟩⟩
            dsimp only
            by_cases hcol : gi.instr.collective?.isSome = true
            · simp only [hcol, ↓reduceIte]; exact hd.havoc (fun _ _ _ => rfl)
            · simp only [hcol, Bool.false_eq_true, ↓reduceIte, hg]
              have hrg := hd.reads_guard henv.noInit g; rw [hgf] at hrg
              exact FpRegs.Describes.mergeOnKeys hrg (fun h => by cases h) (fun _ => hd) (fun h => by cases h)
        · intro hcol
          refine ⟨fun rf rf' ⟨hpc, hd⟩ hag => ⟨hpc, ?_⟩, hasync_col⟩
          dsimp only
          simp only [hcol, ↓reduceIte]
          exact hd.havoc hag
      · simp only [hng, Bool.false_eq_true, ↓reduceIte] at hfp; cases hfp
  | doWhile body c ih =>
    intro env r pc out henv hassumes hdisj had hfp hops hloops
    have hPre : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ r.Describes env rf) :=
      fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpRegs.Describes.regInv hdisj) rf rf' hag hd⟩
    simp only [fpExecStmtA] at hfp
    by_cases hng : stmtIsFootprintNonGlobal body = true
    · simp only [hng, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      have hdisj' := FpRegs.disjoint_havoc hdisj (stmtDsts body)
      have hP' : RegInv (𝕜 := 𝕜) ad (fun rf => pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf) :=
        fun rf rf' hag ⟨hp, hd⟩ => ⟨hp, (FpRegs.Describes.regInv hdisj') rf rf' hag hd⟩
      have hbody_safe : SafeStmt L tid AW AR ad
          (fun rf => pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf)
          (.doWhile body c)
          (fun rf => pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf) :=
        SafeStmt.of_nonGlobal hb32 (.doWhile body c) hng had hP' fun rf rf' hag ⟨hp, hd⟩ =>
          ⟨hp, fun τ k => by
            rw [FpRegs.get_havoc]
            split_ifs with hmem
            · exact Reads.unknown env τ _
            · rw [hag τ ⟨k⟩ hmem]; have := hd τ k; simp only [FpRegs.get_havoc, hmem, ↓reduceIte] at this; exact this⟩
      exact .conseq hPre hP' (fun rf ⟨hp, hd⟩ => ⟨hp, hd.havoc fun _ _ _ => rfl⟩) hbody_safe (fun _ h => h)
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hfp
      obtain ⟨site, _, hint, _, hfp⟩ := hfp
      have hnv : (!fpRegsNoVar (.iter hint.iterVar) ((r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst))) = false := by
        cases h1 : (!fpRegsNoVar (.iter hint.iterVar) _) <;> simp [h1] at hfp ⊢
      simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hfp
      have hpcv : (!(pc.all fun g => !symTermHasVar (.iter hint.iterVar) g)) = false := by
        cases h1 : (!(pc.all _)) <;> simp [h1] at hfp ⊢
      simp only [hpcv, Bool.false_eq_true, ↓reduceIte] at hfp
      have hassv : (!(assumes.all fun p => !symTermHasVar (.iter hint.iterVar) p.1)) = false := by
        cases h1 : (!(assumes.all _)) <;> simp [h1] at hfp ⊢
      simp only [hassv, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hfp
      obtain ⟨oBody, hoBody, hfp⟩ := hfp
      have hbp : (!oBody.exited && !fpCheckBasePreserved ((r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)) oBody.regs) = false := by
        cases h1 : (!oBody.exited && !fpCheckBasePreserved _ oBody.regs) <;> simp [h1] at hfp ⊢
      simp only [hbp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      have hnvT : fpRegsNoVar (.iter hint.iterVar) ((r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)) = true := by
        simpa using hnv
      have hpcT : (pc.all fun g => !symTermHasVar (.iter hint.iterVar) g) = true := by
        simpa using hpcv
      have hassT : (assumes.all fun p => !symTermHasVar (.iter hint.iterVar) p.1) = true := by
        simpa using hassv
      let rBase := (r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)
      let rInv := rBase.setMany ad hint.invModified
      have hdBase : rBase.Disjoint ad := FpRegs.disjoint_havocKeys (FpRegs.disjoint_havoc hdisj _) _
      have hdInv : rInv.Disjoint ad := FpRegs.disjoint_setMany hdBase _
      have hdBody := fpExecStmtA_disjoint hdInv hoBody
      have hvc : (SymLoopVC.mk site hint.iterVar pc r hint.invModified oBody.regs
          (oBody.regs.guard c) oBody.exited oBody.ops oBody.loops).Valid env L AW AR :=
        hloops _ List.mem_cons_self
      -- Use `purePre` on `pcHolds env pc` so we can unpack `Inv : Nat → Prop` from `hvc`!
      have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => if oBody.exited then False else pcHolds env pc ∧ rBase.Describes env rf) := by
        intro rf rf' hag h; split_ifs at h ⊢
        exact ⟨h.1, (FpRegs.Describes.regInv hdBase) rf rf' hag h.2⟩
      have hMain : pcHolds env pc →
          SafeStmt L tid AW AR ad (fun rf => r.Describes env rf) (.doWhile body c)
            (fun rf => if oBody.exited then False else rBase.Describes env rf) := by
        intro hpc_holds
        unfold SymLoopVC.Valid at hvc
        obtain ⟨Inv, hInv0, hEntry, hStep⟩ := hvc hpc_holds
        have hpc_upd : ∀ (k : Nat), pcHolds (updEnv env (.iter hint.iterVar) (some (k : ℤ))) pc := by
          intro k g hg
          have hgv : symTermHasVar (.iter hint.iterVar) g = false := by
            have := List.all_eq_true.mp hpcT g hg; simpa using this
          rw [symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) g hgv]
          exact hpc_holds g hg
        have hass_upd : ∀ (k : Nat), ∀ p ∈ assumes,
            p.1.eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) = some (if p.2 then 1 else 0) := by
          intro k p hp
          have hpv : symTermHasVar (.iter hint.iterVar) p.1 = false := by
            have := List.all_eq_true.mp hassT p hp; simpa using this
          rw [symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) p.1 hpv]
          exact hassumes p hp
        let I : RegFile 𝕜 → Prop := fun rf =>
          ∃ k : Nat, Inv k ∧ rInv.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf
        let I' : RegFile 𝕜 → Prop := fun rf =>
          if oBody.exited then False else
            ∃ k : Nat, Inv k ∧ oBody.regs.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf
        have hI_reg : RegInv ad I := by
          intro rf rf' hag ⟨k, hk, hd⟩
          exact ⟨k, hk, (FpRegs.Describes.regInv hdInv) rf rf' hag hd⟩
        have hI'_reg : RegInv ad I' := by
          intro rf rf' hag h
          dsimp only [I'] at h ⊢; split_ifs at h ⊢
          obtain ⟨k, hk, hd⟩ := h
          exact ⟨k, hk, (FpRegs.Describes.regInv hdBody) rf rf' hag hd⟩
        have hbody_k : ∀ k : Nat, SafeStmt L tid AW AR ad
            (fun rf => Inv k ∧ rInv.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf) body
            (fun rf => if oBody.exited then False else Inv k ∧ oBody.regs.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf) := by
          intro k
          have hRegBody : RegInv (𝕜 := 𝕜) ad
              (fun rf => if oBody.exited then False else oBody.regs.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf) := by
            intro rf rf' hag h
            cases he : oBody.exited with
            | false =>
              simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact (FpRegs.Describes.regInv hdBody) rf rf' hag h
            | true =>
              simp only [he, ↓reduceIte] at h ⊢
          have hRegBodyK : RegInv (𝕜 := 𝕜) ad
              (fun rf => if oBody.exited then False else Inv k ∧ oBody.regs.Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf) := by
            intro rf rf' hag h
            cases he : oBody.exited with
            | false =>
              simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact ⟨h.1, (FpRegs.Describes.regInv hdBody) rf rf' hag h.2⟩
            | true =>
              simp only [he, ↓reduceIte] at h ⊢
          refine .conseq
            (fun rf rf' hag ⟨hk, hd⟩ => ⟨hk, (FpRegs.Describes.regInv hdInv) rf rf' hag hd⟩)
            hRegBodyK
            (fun _ h => h)
            (SafeStmt.purePre (FpRegs.Describes.regInv hdInv) hRegBody
              fun hk => by
                obtain ⟨hOpsK, hSubK, _⟩ := hStep k hk
                have hs := ih (henv.updIter hint.iterVar (some (k : ℤ))) (hass_upd k) hdInv had hoBody hOpsK hSubK
                exact .conseq (FpRegs.Describes.regInv hdInv) hRegBody
                  (fun rf hd => ⟨hpc_upd k, hd⟩) hs
                  (fun rf h => by
                    cases he : oBody.exited with
                    | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h.2
                    | true => simp only [he, ↓reduceIte] at h ⊢))
            (fun rf ⟨hk, h⟩ => by
              cases he : oBody.exited with
              | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ⟨hk, h⟩
              | true => simp only [he, ↓reduceIte] at h ⊢)
        have hbody_ex : SafeStmt L tid AW AR ad I body I' := by
          have hex := SafeStmt.existsPre hbody_k
          exact .conseq hI_reg hI'_reg (fun _ h => h) hex (fun rf ⟨k, hk⟩ => by
            dsimp only [I']
            cases he : oBody.exited with
            | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at hk ⊢; exact ⟨k, hk⟩
            | true => simp only [he, ↓reduceIte] at hk ⊢)
        have hRegBase : RegInv (𝕜 := 𝕜) ad
            (fun rf => if oBody.exited then False else rBase.Describes env rf) := by
          intro rf rf' hag h
          cases he : oBody.exited with
          | false =>
            simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
            exact (FpRegs.Describes.regInv hdBase) rf rf' hag h
          | true =>
            simp only [he, ↓reduceIte] at h ⊢
        refine .doWhile (FpRegs.Describes.regInv hdisj) hI_reg hI'_reg hRegBase ?_ hbody_ex ?_ ?_
        · -- Entry (`k = 0`)
          intro rf hr
          refine ⟨0, hInv0, fun τ i => ?_⟩
          rcases lookup_setMany_cases (ad := ad) (r := rBase) hint.invModified τ i with hu | ⟨_, hbase⟩ | ⟨tInv, hlk, hget⟩
          · rw [hu]; exact Reads.unknown _ _ _
          · rw [hbase]
            cases hbl : rBase.lookup (tyCode τ, i) with
            | none => simp only [FpRegs.get, hbl, Option.getD_none]; exact Reads.unknown _ _ _
            | some tb =>
              have hnv_b := fpRegsNoVar_lookup hnvT hbl
              have hev : tb.eval (updEnv env (.iter hint.iterVar) (some 0)) = tb.eval env :=
                symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) tb hnv_b
              have heq : (rBase.get τ i).eval (updEnv env (.iter hint.iterVar) (some 0)) = (rBase.get τ i).eval env := by
                simp only [FpRegs.get, hbl, Option.getD_some]; exact hev
              have hrb : Reads env τ (rBase.get τ i) (rf.get ⟨i⟩) := by
                simp only [rBase, FpRegs.get_havocKeys, FpRegs.get_havoc]
                split_ifs
                · exact Reads.unknown _ _ _
                · exact Reads.unknown _ _ _
                · exact hr τ i
              exact reads_of_eval_imp (fun z hz => heq ▸ hz) hrb
          · rw [hget]
            have h0 := hEntry τ i tInv hlk
            exact reads_of_eval_imp h0 (hr τ i)
        · -- Back-edge (`k → k + 1`)
          intro rf hI' hct
          dsimp only [I'] at hI'
          cases hex_b : oBody.exited with
          | true => simp [hex_b] at hI'
          | false =>
            simp only [hex_b, Bool.false_eq_true, ↓reduceIte] at hI'
            obtain ⟨k, hk, hbd⟩ := hI'
            have hbpT : fpCheckBasePreserved rBase oBody.regs = true := by
              simpa [hex_b] using hbp
            have hrg := hbd.reads_guard (henv.updIter hint.iterVar (some (k : ℤ))).noInit c
            rw [hct] at hrg
            have hne0 : (oBody.regs.guard c).eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) ≠ some 0 :=
              pcHolds_of_reads_true hrg
            obtain ⟨hInvS, hBack⟩ := (hStep k hk).2.2 hex_b hne0
            refine ⟨k + 1, hInvS, fun τ i => ?_⟩
            rcases lookup_setMany_cases (ad := ad) (r := rBase) hint.invModified τ i with hu | ⟨_, hbase⟩ | ⟨tInv, hlk, hget⟩
            · rw [hu]; exact Reads.unknown _ _ _
            · rw [hbase]
              cases hbl : rBase.lookup (tyCode τ, i) with
              | none => simp only [FpRegs.get, hbl, Option.getD_none]; exact Reads.unknown _ _ _
              | some tb =>
                have hnv_b := fpRegsNoVar_lookup hnvT hbl
                have hob := fpCheckBasePreserved_lookup hbpT hbl
                have heq : (rBase.get τ i).eval (updEnv env (.iter hint.iterVar) (some ((k + 1 : Nat) : ℤ))) =
                    (oBody.regs.get τ i).eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) := by
                  simp only [FpRegs.get, hbl, hob, Option.getD_some]
                  rw [symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) tb hnv_b,
                    symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) tb hnv_b]
                exact reads_of_eval_imp (fun z hz => heq ▸ hz) (hbd τ i)
            · rw [hget]
              have hb := hBack τ i tInv hlk
              exact reads_of_eval_imp hb (hbd τ i)
        · -- Exit (`c.holds rf = false`)
          intro rf hI' _
          dsimp only [I'] at hI'
          cases hex_b : oBody.exited with
          | true => simp [hex_b] at hI'
          | false =>
            simp only [hex_b, Bool.false_eq_true, ↓reduceIte] at hI' ⊢
            obtain ⟨k, _, hbd⟩ := hI'
            have hbpT : fpCheckBasePreserved rBase oBody.regs = true := by
              simpa [hex_b] using hbp
            intro τ i
            cases hbl : rBase.lookup (tyCode τ, i) with
            | none => simp only [FpRegs.get, hbl, Option.getD_none]; exact Reads.unknown _ _ _
            | some tb =>
              have hnv_b := fpRegsNoVar_lookup hnvT hbl
              have hob := fpCheckBasePreserved_lookup hbpT hbl
              have heq : (rBase.get τ i).eval env =
                  (oBody.regs.get τ i).eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) := by
                simp only [FpRegs.get, hbl, hob, Option.getD_some]
                rw [symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) tb hnv_b]
              exact reads_of_eval_imp (fun z hz => heq ▸ hz) (hbd τ i)
      have hRegBaseOuter : RegInv (𝕜 := 𝕜) ad
          (fun rf => if oBody.exited then False else rBase.Describes env rf) := by
        intro rf rf' hag h
        cases he : oBody.exited with
        | false =>
          simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact (FpRegs.Describes.regInv hdBase) rf rf' hag h
        | true =>
          simp only [he, ↓reduceIte] at h ⊢
      exact .conseq hPre hPost (fun _ h => h)
        (SafeStmt.purePre (FpRegs.Describes.regInv hdisj) hRegBaseOuter hMain)
        (fun rf ⟨hpc, h⟩ => by
          dsimp only
          cases he : oBody.exited with
          | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ⟨hpc, h⟩
          | true => simp only [he, ↓reduceIte] at h ⊢)

/-- Specialization of `fpExecStmtA_sound` to `fpExecStmt` (no static branch assumptions). -/
theorem fpExecStmt_sound {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {hints : List FpLoopHint}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (s : Stmt) :
    ∀ {env : Var → Option ℤ} {r : FpRegs} {pc : List SymTerm} {out : FpExecOut},
      FpEnvOk L tid env →
      r.Disjoint ad →
      (∀ p ∈ stmtAsyncDsts s, p ∈ ad) →
      fpExecStmt ad hints r pc s = some out →
      (∀ op ∈ out.ops, op.Valid env L AW AR) →
      (∀ vc ∈ out.loops, vc.Valid env L AW AR) →
      SafeStmt L tid AW AR ad
        (fun rf => pcHolds env pc ∧ r.Describes env rf) s
        (fun rf => if out.exited then False else pcHolds env out.pc ∧ out.regs.Describes env rf) :=
  fun henv => fpExecStmtA_sound hb32 s henv (fun _ h => by cases h)

/-- Top-level concrete grid-execution footprint & frame soundness theorem from `fpExecStmtA`
(supporting static branch assumptions `assumes` proven true under every thread's `env`). -/
theorem sgrid_footprint_of_fpExecA_noPairStraddle {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {hints : List FpLoopHint}
    {assumes : List (SymTerm × Bool)} {out : FpExecOut}
    (hfp : fpExecStmtA (stmtAsyncDsts body) hints assumes [] [] body = some out)
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      FpEnvOk (L.cta c.val) i.val env ∧
      (∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
      (∀ op ∈ out.ops, op.Valid env (L.cta c.val) AW AR) ∧
      (∀ vc ∈ out.loops, vc.Valid env (L.cta c.val) AW AR))
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) (fun _ => True) body (fun _ => True) := by
    intro c i
    obtain ⟨env, hok, hass, hops, hloops⟩ := henv c i
    have hs := fpExecStmtA_sound hb32 body hok hass (FpRegs.disjoint_nil _) (fun _ h => h) hfp hops hloops
    exact .conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun rf _ => ⟨pcHolds_nil env, FpRegs.Describes.nil env rf⟩) hs (fun _ _ => trivial)
  refine ⟨fun a hfar hnp => ?_, ?_⟩
  · refine (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar, ?_, rfl⟩ hsafe g hsteps).mem.rd_eq
    intro b w _ d _ _ _
    by_cases ha : a = b + w.bytes
    · right
      intro base d' lo hi hbase hlt
      exact hnp base d' lo hi (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos)) (ha ▸ hlt)
    · exact Or.inl ha
  · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
    exact (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps).inflight

/-- Top-level concrete grid-execution footprint & frame soundness theorem from `fpExecStmt`:
given a single kernel-reducible `fpExecStmt (stmtAsyncDsts body) hints [] [] body = some out`
and proofs of `out.ops` and `out.loops` under a per-(CTA, thread) environment satisfying `FpEnvOk`,
EVERY reachable `SGridStep*` state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. `FrameMemInv M₀ AW a g.global` (hence `g.global.rd a = M₀.rd a` for every non-output cell `a`), AND
2. Every in-flight `AsyncOp` in every CTA satisfies `AsyncOpAllowed AW AR (stmtAsyncDsts body)`. -/
theorem sgrid_footprint_of_fpExec {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {hints : List FpLoopHint} {out : FpExecOut}
    (hfp : fpExecStmt (stmtAsyncDsts body) hints [] [] body = some out)
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      FpEnvOk (L.cta c.val) i.val env ∧
      (∀ op ∈ out.ops, op.Valid env (L.cta c.val) AW AR) ∧
      (∀ vc ∈ out.loops, vc.Valid env (L.cta c.val) AW AR))
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a ≠ b + w.bytes) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) (fun _ => True) body (fun _ => True) := by
    intro c i
    obtain ⟨env, hok, hops, hloops⟩ := henv c i
    have hs := fpExecStmt_sound hb32 body hok (FpRegs.disjoint_nil _) (fun _ h => h) hfp hops hloops
    exact .conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun rf _ => ⟨pcHolds_nil env, FpRegs.Describes.nil env rf⟩) hs (fun _ _ => trivial)
  refine ⟨fun a hfar hno => (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar, fun b w haw d hd hd8 hal => Or.inl (hno b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps).mem.rd_eq, ?_⟩
  obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
  exact (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps).inflight

/-- Companion to `sgrid_footprint_of_fpExec` for arbitrary (even or odd) output extents: instead of
requiring `a ≠ b + w.bytes` for every even-aligned output cell, it suffices that `M₀` has no
`.pair` cell strictly straddling `a` (e.g. scalar/uninitialized initial memory). -/
theorem sgrid_footprint_of_fpExec_noPairStraddle {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {hints : List FpLoopHint} {out : FpExecOut}
    (hfp : fpExecStmt (stmtAsyncDsts body) hints [] [] body = some out)
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      FpEnvOk (L.cta c.val) i.val env ∧
      (∀ op ∈ out.ops, op.Valid env (L.cta c.val) AW AR) ∧
      (∀ vc ∈ out.loops, vc.Valid env (L.cta c.val) AW AR))
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) (fun _ => True) body (fun _ => True) := by
    intro c i
    obtain ⟨env, hok, hops, hloops⟩ := henv c i
    have hs := fpExecStmt_sound hb32 body hok (FpRegs.disjoint_nil _) (fun _ h => h) hfp hops hloops
    exact .conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun rf _ => ⟨pcHolds_nil env, FpRegs.Describes.nil env rf⟩) hs (fun _ _ => trivial)
  refine ⟨fun a hfar hnp => ?_, ?_⟩
  · refine (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar, ?_, rfl⟩ hsafe g hsteps).mem.rd_eq
    intro b w _ d _ _ _
    by_cases ha : a = b + w.bytes
    · right
      intro base d' lo hi hbase hlt
      exact hnp base d' lo hi (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos)) (ha ▸ hlt)
    · exact Or.inl ha
  · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
    exact (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps).inflight

/-! ### 4.5 Fast B64-Only Symbolic Footprint Checker (`fpExecB64`)

For TMA kernels whose tensor-map pointers are 64-bit parameter/constant addresses and whose
full tensor-map extents already land inside `InputCell`/`OutputCell` (via TMA hardware
OOB-clipping), tracking only `B64` address registers avoids allocating B32/predicate `SymTerm`s
and scanning `stmtAsyncDsts` (which only contains `B32` registers by `stmtAsyncDsts_all_b32`).
This makes kernel `rfl` checking orders of magnitude faster and lower memory while proving the
exact same multi-CTA `SGridStep*` frame and `AsyncOpAllowed` theorem. -/

/-- Predicate stating that an `FpRegs` map only stores `B64` keys. -/
def FpRegs.OnlyB64 (r : FpRegs) : Prop :=
  ∀ k v, r.lookup k = some v → k.1 = tyCode B64

theorem FpRegs.onlyB64_nil : FpRegs.OnlyB64 [] := fun _ _ h => by cases h

theorem FpRegs.onlyB64_assocErase {r : FpRegs} (h : r.OnlyB64) (k : RegKey) :
    (assocErase r k).OnlyB64 := by
  intro k' v hlk
  rw [lookup_assocErase] at hlk
  split_ifs at hlk with heq
  exact h k' v hlk

theorem FpRegs.onlyB64_disjoint {ad : List (Ty × Nat)} (hb32 : ∀ p ∈ ad, p.1 = B32)
    {r : FpRegs} (h : r.OnlyB64) : r.Disjoint ad := by
  intro k v hlk
  have hk4 := h k v hlk
  rw [Bool.eq_false_iff]
  intro hmem
  simp only [keyInDsts, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
  obtain ⟨p, hp, h1, _⟩ := hmem
  have hp32 := hb32 p hp
  rw [hp32, hk4] at h1
  exact absurd h1 (by decide)

def b64Set (r : FpRegs) (i : Nat) (v : SymTerm) : FpRegs :=
  if isUnknownTerm v then assocErase r (tyCode B64, i)
  else assocSet r (tyCode B64, i) v

theorem b64Set_onlyB64 {r : FpRegs} (h : r.OnlyB64) (i : Nat) (v : SymTerm) :
    (b64Set r i v).OnlyB64 := by
  unfold b64Set
  split_ifs
  · exact FpRegs.onlyB64_assocErase h _
  · intro k' v' hlk
    rw [lookup_assocSet] at hlk
    split_ifs at hlk with heq
    · have hk := beq_iff_eq.mp heq; subst hk; rfl
    · exact h k' v' hlk

theorem b64Set_eq_set_nil (r : FpRegs) (i : Nat) (v : SymTerm) :
    b64Set r i v = r.set [] B64 i v := by
  simp [b64Set, FpRegs.set, keyInDsts]

def havocB64 (r : FpRegs) : List (Ty × Nat) → FpRegs
  | [] => r
  | p :: rest =>
    match r with
    | [] => []
    | _ :: _ =>
      if p.1 == B64 then havocB64 (assocErase r (tyCode B64, p.2)) rest
      else havocB64 r rest

theorem havocB64_onlyB64 : ∀ (ds : List (Ty × Nat)) {r : FpRegs}, r.OnlyB64 → (havocB64 r ds).OnlyB64
  | [], _, h => h
  | p :: rest, [], _ => FpRegs.onlyB64_nil
  | p :: rest, kv :: rs, h => by
    simp only [havocB64]
    split_ifs
    · exact havocB64_onlyB64 rest (FpRegs.onlyB64_assocErase h _)
    · exact havocB64_onlyB64 rest h

theorem lookup_havocB64 : ∀ (ds : List (Ty × Nat)) {r : FpRegs} (h : r.OnlyB64) {k : RegKey} {v : SymTerm},
    (havocB64 r ds).lookup k = some v →
    r.lookup k = some v ∧ ∀ p ∈ ds, (tyCode p.1, p.2) ≠ k
  | [], _, _, _, _, hlk => ⟨hlk, fun _ hp => by cases hp⟩
  | p :: rest, [], _, _, _, hlk => by simp [havocB64] at hlk
  | p :: rest, kv :: rs, h, k, v, hlk => by
    simp only [havocB64] at hlk
    by_cases hp64 : (p.1 == B64) = true
    · simp only [hp64, ↓reduceIte] at hlk
      have hp1 : p.1 = B64 := beq_iff_eq.mp hp64
      obtain ⟨her, hrest⟩ := lookup_havocB64 rest (FpRegs.onlyB64_assocErase h _) hlk
      rw [lookup_assocErase] at her
      split_ifs at her with heq
      have hne : (tyCode p.1, p.2) ≠ k := by
        rw [hp1]; intro he; exact heq (beq_iff_eq.mpr he.symm)
      refine ⟨her, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hne
      · exact hrest q hq'
    · simp only [hp64, Bool.false_eq_true, ↓reduceIte] at hlk
      obtain ⟨her, hrest⟩ := lookup_havocB64 rest h hlk
      have hk4 := h k v her
      have hne : (tyCode p.1, p.2) ≠ k := by
        intro he
        have h1 : tyCode p.1 = tyCode B64 := by rw [← hk4]; exact congrArg Prod.fst he
        have h2 : p.1 = B64 := SymRegs.tyCode_inj h1
        exact hp64 (beq_iff_eq.mpr h2)
      refine ⟨her, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hne
      · exact hrest q hq'

def stmtHavocB64 (r : FpRegs) : Stmt → FpRegs
  | .skip => r
  | .instr g => havocB64 r g.instr.dsts
  | .seq s1 s2 => stmtHavocB64 (stmtHavocB64 r s1) s2
  | .ite _ s1 s2 => stmtHavocB64 (stmtHavocB64 r s1) s2
  | .doWhile b _ => stmtHavocB64 r b

theorem stmtHavocB64_onlyB64 : ∀ (s : Stmt) {r : FpRegs}, r.OnlyB64 → (stmtHavocB64 r s).OnlyB64
  | .skip, _, h => h
  | .instr g, _, h => havocB64_onlyB64 g.instr.dsts h
  | .seq s1 s2, _, h => stmtHavocB64_onlyB64 s2 (stmtHavocB64_onlyB64 s1 h)
  | .ite _ s1 s2, _, h => stmtHavocB64_onlyB64 s2 (stmtHavocB64_onlyB64 s1 h)
  | .doWhile b _, _, h => stmtHavocB64_onlyB64 b h

theorem lookup_stmtHavocB64 : ∀ (s : Stmt) {r : FpRegs} (h : r.OnlyB64) {k : RegKey} {v : SymTerm},
    (stmtHavocB64 r s).lookup k = some v →
    r.lookup k = some v ∧ ∀ p ∈ stmtDsts s, (tyCode p.1, p.2) ≠ k
  | .skip, _, _, _, _, hlk => ⟨hlk, fun _ hp => by cases hp⟩
  | .instr g, _, h, _, _, hlk => lookup_havocB64 g.instr.dsts h hlk
  | .seq s1 s2, _, h, _, _, hlk => by
    obtain ⟨h1, hd2⟩ := lookup_stmtHavocB64 s2 (stmtHavocB64_onlyB64 s1 h) hlk
    obtain ⟨h0, hd1⟩ := lookup_stmtHavocB64 s1 h h1
    refine ⟨h0, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact hd1 p hp1
    · exact hd2 p hp2
  | .ite _ s1 s2, _, h, _, _, hlk => by
    obtain ⟨h1, hd2⟩ := lookup_stmtHavocB64 s2 (stmtHavocB64_onlyB64 s1 h) hlk
    obtain ⟨h0, hd1⟩ := lookup_stmtHavocB64 s1 h h1
    refine ⟨h0, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact hd1 p hp1
    · exact hd2 p hp2
  | .doWhile b _, _, h, _, _, hlk => lookup_stmtHavocB64 b h hlk

def b64Merge (r1 r2 : FpRegs) : FpRegs :=
  r1.foldr (fun kv acc =>
    match r1.lookup kv.1, r2.lookup kv.1 with
    | some v1, some v2 => if symTermEq v1 v2 then (kv.1, v1) :: acc else acc
    | _, _ => acc) []

private theorem b64Merge_lookup_aux (r1 r2 : FpRegs) :
    ∀ (l : FpRegs) (k : RegKey) (v : SymTerm),
      (l.foldr (fun kv acc =>
        match r1.lookup kv.1, r2.lookup kv.1 with
        | some v1, some v2 => if symTermEq v1 v2 then (kv.1, v1) :: acc else acc
        | _, _ => acc) []).lookup k = some v →
      r1.lookup k = some v ∧ r2.lookup k = some v := by
  intro l
  induction l with
  | nil => intro k v h; cases h
  | cons kv rest ih =>
    intro k v h
    simp only [List.foldr_cons] at h
    cases h1 : r1.lookup kv.1 with
    | none => rw [h1] at h; exact ih k v h
    | some v1 =>
      rw [h1] at h
      cases h2 : r2.lookup kv.1 with
      | none => rw [h2] at h; exact ih k v h
      | some v2 =>
        rw [h2] at h; dsimp only at h
        split_ifs at h with heq
        · simp only [List.lookup] at h
          cases hk : (k == kv.1) with
          | true =>
            rw [hk] at h; injection h with hv; subst hv
            have hk' := beq_iff_eq.mp hk; subst hk'
            have hv12 : v1 = v2 := by
              have := symTermEq_eq_beq v1 v2; rw [heq] at this; exact beq_iff_eq.mp this.symm
            exact ⟨h1, hv12 ▸ h2⟩
          | false => rw [hk] at h; exact ih k v h
        · exact ih k v h

theorem b64Merge_onlyB64 {r1 r2 : FpRegs} (h1 : r1.OnlyB64) : (b64Merge r1 r2).OnlyB64 := by
  intro k v hlk
  exact h1 k v (b64Merge_lookup_aux r1 r2 r1 k v hlk).1

theorem b64Merge_describes_left {env : Var → Option ℤ} {r1 r2 : FpRegs} {rf : RegFile 𝕜}
    (h1 : r1.Describes env rf) : (b64Merge r1 r2).Describes env rf := by
  intro τ k
  simp only [FpRegs.get]
  cases hlk : (b64Merge r1 r2).lookup (tyCode τ, k) with
  | none => exact Reads.unknown _ _ _
  | some v =>
    have h1l := (b64Merge_lookup_aux r1 r2 r1 _ v hlk).1
    have h := h1 τ k
    simp only [FpRegs.get, h1l, Option.getD_some] at h
    exact h

theorem b64Merge_describes_right {env : Var → Option ℤ} {r1 r2 : FpRegs} {rf : RegFile 𝕜}
    (h2 : r2.Describes env rf) : (b64Merge r1 r2).Describes env rf := by
  intro τ k
  simp only [FpRegs.get]
  cases hlk : (b64Merge r1 r2).lookup (tyCode τ, k) with
  | none => exact Reads.unknown _ _ _
  | some v =>
    have h2l := (b64Merge_lookup_aux r1 r2 r1 _ v hlk).2
    have h := h2 τ k
    simp only [FpRegs.get, h2l, Option.getD_some] at h
    exact h

/-- Fast B64-only single-instruction step: tracks `B64` `mov`, `cvta`, and `.ld .param .w64`,
and havocs `B64` destinations of all other instructions in O(|r|). -/
def fpStepB64 (r : FpRegs) : Instr → FpRegs
  | .mov (.bits .w64) d s => b64Set r d.idx (r.opnd s)
  | .cvtaToGlobal d s | .cvtaParam d s => b64Set r d.idx (r.opnd s)
  | .ld .param t .w64 d a =>
    match r.addr a with
    | .const off => b64Set r d.idx (pureParamValue t .w64 (.const off) 0)
    | _ => assocErase r (tyCode B64, d.idx)
  | i => havocB64 r i.dsts

theorem fpStepB64_onlyB64 {r : FpRegs} (h : r.OnlyB64) (i : Instr) : (fpStepB64 r i).OnlyB64 := by
  unfold fpStepB64
  split
  · exact b64Set_onlyB64 h _ _
  · exact b64Set_onlyB64 h _ _
  · exact b64Set_onlyB64 h _ _
  · split
    · exact b64Set_onlyB64 h _ _
    · exact FpRegs.onlyB64_assocErase h _
  · exact havocB64_onlyB64 _ h

theorem fpStepB64_sound {L : Launch 𝕜} {tid : Nat} {env : Var → Option ℤ}
    {r : FpRegs} {i : Instr} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hb64 : r.OnlyB64) (henv : FpEnvOk L tid env) (hr : r.Describes env th.regs)
    (hex : exec L tid i th sh = .next th' sh') :
    (fpStepB64 r i).Describes env th'.regs := by
  have hhavoc : (havocB64 r i.dsts).Describes env th'.regs := by
    intro τ k
    simp only [FpRegs.get]
    cases hlk : (havocB64 r i.dsts).lookup (tyCode τ, k) with
    | none => exact Reads.unknown _ _ _
    | some v =>
      obtain ⟨hrl, hne⟩ := lookup_havocB64 i.dsts hb64 hlk
      have hnot : (τ, k) ∉ i.dsts := fun hmem => hne (τ, k) hmem rfl
      rw [exec_frame hex (⟨k⟩ : Reg τ) hnot]
      have h := hr τ k
      simp only [FpRegs.get, hrl, Option.getD_some] at h
      exact h
  cases i with
  | mov τ d s =>
    cases τ with
    | pred => simpa [fpStepB64] using hhavoc
    | bits w =>
      cases w with
      | w64 =>
        have hstep := fpStepInstr_sound (ad := []) henv hr hex
        simpa [fpStepB64, fpStepInstr, b64Set_eq_set_nil] using hstep
      | w8 | w16 | w32 | w128 => simpa [fpStepB64] using hhavoc
  | cvtaToGlobal d s =>
    have hstep := fpStepInstr_sound (ad := []) henv hr hex
    simpa [fpStepB64, fpStepInstr, b64Set_eq_set_nil] using hstep
  | cvtaParam d s =>
    have hstep := fpStepInstr_sound (ad := []) henv hr hex
    simpa [fpStepB64, fpStepInstr, b64Set_eq_set_nil] using hstep
  | ld sp t w d a =>
    cases sp with
    | param =>
      cases w with
      | w64 =>
        have hstep := fpStepInstr_sound (ad := []) henv hr hex
        simp only [fpStepInstr] at hstep
        simp only [fpStepB64]
        cases ha : r.addr a with
        | const off =>
          rw [ha] at hstep; simpa [b64Set_eq_set_nil] using hstep
        | _ =>
          rw [ha] at hstep
          simpa [FpRegs.havoc] using hstep
      | w8 | w16 | w32 | w128 => exact hhavoc
    | _ => exact hhavoc
  | _ => exact hhavoc

/-- Fast B64-only statement symbolic footprint checker (zero `ad` scans, zero `pc`, zero
`SymLoopVC`, zero `loopHints`). Collects a flat list of `SymTmaOp`s across all loops and branches. -/
def fpExecB64 (r : FpRegs) : Stmt → Option (FpRegs × Bool × List SymTmaOp)
  | .skip => some (r, false, [])
  | .seq s1 s2 => do
    let (r1, ex1, ops1) ← fpExecB64 r s1
    if ex1 then some (r1, true, ops1)
    else
      let (r2, ex2, ops2) ← fpExecB64 r1 s2
      some (r2, ex2, ops1 ++ ops2)
  | .ite _ s1 s2 => do
    let (r1, ex1, ops1) ← fpExecB64 r s1
    let (r2, ex2, ops2) ← fpExecB64 r s2
    let ops := ops1 ++ ops2
    if ex1 && ex2 then some ([], true, ops)
    else if ex1 then some (r2, false, ops)
    else if ex2 then some (r1, false, ops)
    else some (b64Merge r1 r2, false, ops)
  | .instr gi =>
    match gi.instr with
    | .ret =>
      match gi.guard with
      | none => some ([], true, [])
      | some _ => some (r, false, [])
    | .tmaStore tm cs _ add =>
      some (r, false, [.store gi.site [] (r.opnd tm) (cs.map r.opnd) add])
    | .tmaLoad _ tm cs _ _ _ gather4 =>
      some (r, false, [.load gi.site [] (r.opnd tm) (cs.map r.opnd) gather4])
    | .bulkReduce _ t d _ sz =>
      match r.opnd sz with
      | .const sZ =>
        some (r, false, [.memStore gi.site [] (r.addr d) t.width ((sZ % 2 ^ 32).toNat / t.width.bytes)])
      | _ => none
    | .st sp t _ a _ =>
      if sp == .global || sp == .generic then
        some (r, false, [.memStore gi.site [] (r.addr a) t.width 1])
      else some (r, false, [])
    | .stv sp t _ a vs =>
      if sp == .global || sp == .generic then
        some (r, false, [.memStore gi.site [] (r.addr a) t.width vs.length])
      else some (r, false, [])
    | .atom sp _ t d a vs _ =>
      let r' := havocB64 r (d.map fun x => (.bits t.width, x.idx))
      if sp == .global || sp == .generic then
        some (r', false, [.memStore gi.site [] (r.addr a) t.width vs.length])
      else some (r', false, [])
    | i =>
      if isFootprintNonGlobal i then
        let r' :=
          if i.collective?.isSome then havocB64 r i.dsts
          else
            let rTrue := fpStepB64 r i
            match gi.guard with
            | none => rTrue
            | some _ => b64Merge rTrue r
        some (r', false, [])
      else none
  | .doWhile body _ =>
    let rBase := stmtHavocB64 r body
    if stmtIsFootprintNonGlobal body then
      some (rBase, false, [])
    else do
      let (rBody, bEx, bOps) ← fpExecB64 rBase body
      if !bEx && !fpCheckBasePreserved rBase rBody then none
      else some (rBase, bEx, bOps)

theorem fpExecB64_onlyB64 {s : Stmt} : ∀ {r r' : FpRegs} {ex : Bool} {ops : List SymTmaOp},
    r.OnlyB64 → fpExecB64 r s = some (r', ex, ops) → r'.OnlyB64 := by
  induction s with
  | skip => intro r r' ex ops hr h; simp [fpExecB64] at h; rcases h with ⟨rfl, _, _⟩; exact hr
  | seq s1 s2 ih1 ih2 =>
    intro r r' ex ops hr h
    simp only [fpExecB64, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, ex1, ops1⟩, h1, h⟩ := h
    have hr1 := ih1 hr h1
    split_ifs at h with hex1
    · injection h with h; injection h with h _; subst h; exact hr1
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨r2, ex2, ops2⟩, h2, h⟩ := h
      injection h with h; injection h with h _; subst h; exact ih2 hr1 h2
  | ite c s1 s2 ih1 ih2 =>
    intro r r' ex ops hr h
    simp only [fpExecB64, bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, ex1, ops1⟩, h1, ⟨r2, ex2, ops2⟩, h2, h⟩ := h
    have hr1 := ih1 hr h1
    have hr2 := ih2 hr h2
    split_ifs at h
    · injection h with h; injection h with h _; subst h; exact FpRegs.onlyB64_nil
    · injection h with h; injection h with h _; subst h; exact hr2
    · injection h with h; injection h with h _; subst h; exact hr1
    · injection h with h; injection h with h _; subst h; exact b64Merge_onlyB64 hr1
  | instr gi =>
    intro r r' ex ops hr h
    simp only [fpExecB64] at h
    split at h
    · cases hg : gi.guard <;> (rw [hg] at h; injection h with h; injection h with h _; subst h; first | exact FpRegs.onlyB64_nil | exact hr)
    · injection h with h; injection h with h _; subst h; exact hr
    · injection h with h; injection h with h _; subst h; exact hr
    · split at h
      · injection h with h; injection h with h _; subst h; exact hr
      · cases h
    · split_ifs at h <;> (injection h with h; injection h with h _; subst h; exact hr)
    · split_ifs at h <;> (injection h with h; injection h with h _; subst h; exact hr)
    · split_ifs at h <;> (injection h with h; injection h with h _; subst h; exact havocB64_onlyB64 _ hr)
    · by_cases hng : isFootprintNonGlobal gi.instr = true
      · simp only [hng, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _, _⟩
        by_cases hcol : gi.instr.collective?.isSome = true
        · simp only [hcol, ↓reduceIte]; exact havocB64_onlyB64 _ hr
        · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
          cases gi.guard with
          | none => exact fpStepB64_onlyB64 hr _
          | some _ => exact b64Merge_onlyB64 (fpStepB64_onlyB64 hr _)
      · simp only [hng, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | doWhile body c _ =>
    intro r r' ex ops hr h
    simp only [fpExecB64] at h
    by_cases hng : stmtIsFootprintNonGlobal body = true
    · simp only [hng, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, _⟩; exact stmtHavocB64_onlyB64 body hr
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨rBody, bEx, bOps⟩, _, h⟩ := h
      split_ifs at h
      injection h with h; injection h with h _; subst h
      exact stmtHavocB64_onlyB64 body hr

set_option maxHeartbeats 800000 in
theorem fpExecB64_sound {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} (hb32 : ∀ p ∈ ad, p.1 = B32) (s : Stmt) :
    ∀ {env : Var → Option ℤ} {r r' : FpRegs} {ex : Bool} {ops : List SymTmaOp},
      FpEnvOk L tid env →
      r.OnlyB64 →
      (∀ p ∈ stmtAsyncDsts s, p ∈ ad) →
      fpExecB64 r s = some (r', ex, ops) →
      (∀ op ∈ ops, op.Valid env L AW AR) →
      SafeStmt L tid AW AR ad
        (fun rf => r.Describes env rf)
        s
        (fun rf => if ex then False else r'.Describes env rf) := by
  induction s with
  | skip =>
    intro env r r' ex ops _ hb64 _ hfp _
    simp only [fpExecB64, Option.some.injEq, Prod.mk.injEq] at hfp
    rcases hfp with ⟨rfl, rfl, _⟩
    exact .skip (FpRegs.Describes.regInv (FpRegs.onlyB64_disjoint hb32 hb64))
  | seq s1 s2 ih1 ih2 =>
    intro env r r' ex ops henv hb64 had hfp hops
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    simp only [fpExecB64, bind, Option.bind_eq_some_iff] at hfp
    obtain ⟨⟨r1, ex1, ops1⟩, h1, h2⟩ := hfp
    have hb1 := fpExecB64_onlyB64 hb64 h1
    by_cases hex1 : ex1 = true
    · simp only [hex1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl, rfl⟩
      have hs1 := ih1 henv hb64 had1 h1 hops
      rw [hex1] at hs1
      exact .seq hs1 (.of_false (fun _ _ _ h => h) s2)
    · simp only [hex1, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h2
      obtain ⟨⟨r2, ex2, ops2⟩, h2', hres⟩ := h2
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      rcases hres with ⟨rfl, rfl, rfl⟩
      have hs1 := ih1 henv hb64 had1 h1 (fun op hop => hops op (List.mem_append_left _ hop))
      have hs2 := ih2 henv hb1 had2 h2' (fun op hop => hops op (List.mem_append_right _ hop))
      simp only [hex1, Bool.false_eq_true, ↓reduceIte] at hs1
      exact .seq hs1 hs2
  | ite c s1 s2 ih1 ih2 =>
    intro env r r' ex ops henv hb64 had hfp hops
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    simp only [fpExecB64, bind, Option.bind_eq_some_iff] at hfp
    obtain ⟨⟨r1, ex1, ops1⟩, h1, ⟨r2, ex2, ops2⟩, h2, hres⟩ := hfp
    dsimp only at hres
    have hb1 := fpExecB64_onlyB64 hb64 h1
    have hb2 := fpExecB64_onlyB64 hb64 h2
    have hPre : RegInv (𝕜 := 𝕜) ad (fun rf => r.Describes env rf) :=
      FpRegs.Describes.regInv (FpRegs.onlyB64_disjoint hb32 hb64)
    have hops_eq : ops = ops1 ++ ops2 := by
      split_ifs at hres <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hres; exact hres.2.2.symm)
    have hs1 := ih1 henv hb64 had1 h1 (fun op hop => hops op (hops_eq ▸ List.mem_append_left _ hop))
    have hs2 := ih2 henv hb64 had2 h2 (fun op hop => hops op (hops_eq ▸ List.mem_append_right _ hop))
    have hb' : r'.OnlyB64 := by
      split_ifs at hres <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hres; rcases hres with ⟨rfl, _, _⟩)
      · exact FpRegs.onlyB64_nil
      · exact hb2
      · exact hb1
      · exact b64Merge_onlyB64 hb1
    have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => if ex then False else r'.Describes env rf) := by
      cases ex with
      | true => exact fun _ _ _ h => h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact FpRegs.Describes.regInv (FpRegs.onlyB64_disjoint hb32 hb')
    refine .ite hPre (.conseq (hPre.and_guard hb32 c true) hPost (fun _ h => h.1) hs1 ?_)
      (.conseq (hPre.and_guard hb32 c false) hPost (fun _ h => h.1) hs2 ?_)
    · intro rf h
      cases ex1 <;> cases ex2 <;> simp only [Bool.and_self, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres h ⊢
      · rcases hres with ⟨rfl, rfl, _⟩; exact b64Merge_describes_left h
      · rcases hres with ⟨rfl, rfl, _⟩; exact h
    · intro rf h
      cases ex1 <;> cases ex2 <;> simp only [Bool.and_self, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres h ⊢
      · rcases hres with ⟨rfl, rfl, _⟩; exact b64Merge_describes_right h
      · rcases hres with ⟨rfl, rfl, _⟩; exact h
  | instr gi =>
    intro env r r' ex ops henv hb64 had hfp hops
    have hb' := fpExecB64_onlyB64 hb64 hfp
    have hPre : RegInv (𝕜 := 𝕜) ad (fun rf => r.Describes env rf) :=
      FpRegs.Describes.regInv (FpRegs.onlyB64_disjoint hb32 hb64)
    have hPost : RegInv (𝕜 := 𝕜) ad (fun rf => if ex then False else r'.Describes env rf) := by
      cases ex with
      | true => exact fun _ _ _ h => h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact FpRegs.Describes.regInv (FpRegs.onlyB64_disjoint hb32 hb')
    have hexecG : ∀ {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜},
        execG L tid gi th sh = .next th' sh' →
        (∃ th1, exec L tid gi.instr th sh = .next th1 sh' ∧ th'.regs = th1.regs ∧ th'.status = th1.status) ∨
        (gi.guard.isSome = true ∧ sh' = sh ∧ th'.regs = th.regs) := by
      have hexAcc : ∀ {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜},
          execAccess L tid gi.instr th sh = .next th' sh' →
          ∃ th1, exec L tid gi.instr th sh = .next th1 sh' ∧ th'.regs = th1.regs ∧ th'.status = th1.status := by
        intro th th' sh sh' h
        unfold execAccess at h
        obtain ⟨_, h⟩ := outcome_if_wrong_next h
        obtain ⟨_, h⟩ := outcome_if_wrong_next h
        by_cases haw : th.tc.awaits tid gi.instr sh.inflight = true
        · simp only [haw, ↓reduceIte] at h; cases h
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
          cases h0 : exec L tid gi.instr th sh with
          | wrong _ | block => rw [h0] at h; cases h
          | next th1 sh1 => rw [h0] at h; injection h with h1 h2; subst h1; subst h2; exact ⟨th1, rfl, rfl, rfl⟩
      intro th th' sh sh' hex
      unfold execG at hex
      cases hg : gi.guard with
      | none => simp only [hg] at hex; exact .inl (hexAcc hex)
      | some g =>
        simp only [hg] at hex
        cases hhold : g.holds th.regs with
        | true => simp only [hhold, ↓reduceIte] at hex; exact .inl (hexAcc hex)
        | false =>
          simp only [hhold, Bool.false_eq_true, ↓reduceIte, Outcome.next.injEq] at hex
          rcases hex with ⟨rfl, rfl⟩; exact .inr ⟨by simp [hg], rfl, rfl⟩
    have hasync_col : ∀ rf : RegFile 𝕜, r.Describes env rf →
        match gi.instr with
        | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | _ => True := by
      intro _ _
      cases hi : gi.instr <;> simp only [stmtAsyncDsts, hi] at had ⊢ <;> try trivial
      · intro x hx; exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · intro x hx; exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    simp only [fpExecB64] at hfp
    split at hfp
    · rename_i hret
      cases hg : gi.guard with
      | none =>
        simp only [hg, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, _⟩
        refine .instr hPre hPost ?_ (fun hcol => by rw [hret] at hcol; cases hcol)
        intro M₀ a th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', _, hst1⟩ | ⟨hgs, _, _⟩
        · rw [hret] at hex'; simp only [exec] at hex'; cases hex'
          exact ⟨hmem, hinf, fun hne => absurd hst1 hne⟩
        · rw [hg] at hgs; cases hgs
      | some _ =>
        simp only [hg, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, _⟩
        refine .instr hPre hPost ?_ (fun hcol => by rw [hret] at hcol; cases hcol)
        intro M₀ a th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', _, hst1⟩ | ⟨_, rfl, hregs⟩
        · rw [hret] at hex'; simp only [exec] at hex'; cases hex'
          exact ⟨hmem, hinf, fun hne => absurd hst1 hne⟩
        · exact ⟨hmem, hinf, fun _ => hregs ▸ hd⟩
    · rename_i tm cs s add hst
      simp only [Option.some.injEq, Prod.mk.injEq] at hfp
      rcases hfp with ⟨rfl, rfl, rfl⟩
      have hop := hops _ List.mem_cons_self
      refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
      intro M₀ a th th' sh sh' hd hmem hinf hex
      rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
      · rw [hst] at hex'
        obtain ⟨hgl, hinf', hreg⟩ := exec_tmaStore_frame henv.noInit hd (pcHolds_nil env) hop hinf hex'
        exact ⟨hgl ▸ hmem, hinf', fun _ => by rw [hreg1, hreg]; exact hd⟩
      · exact ⟨hmem, hinf, fun _ => hregs ▸ hd⟩
    · rename_i d tm cs b pair mask gather4 hld
      simp only [Option.some.injEq, Prod.mk.injEq] at hfp
      rcases hfp with ⟨rfl, rfl, rfl⟩
      have hop := hops _ List.mem_cons_self
      refine .instr hPre hPost ?_ (fun hcol => by rw [hld] at hcol; cases hcol)
      intro M₀ a th th' sh sh' hd hmem hinf hex
      rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
      · rw [hld] at hex'
        obtain ⟨hgl, hinf', hreg⟩ := exec_tmaLoad_frame henv.noInit hd (pcHolds_nil env) hop hinf hex'
        exact ⟨hgl ▸ hmem, hinf', fun _ => by rw [hreg1, hreg]; exact hd⟩
      · exact ⟨hmem, hinf, fun _ => hregs ▸ hd⟩
    · rename_i op t d s sz hbr
      cases hsz : r.opnd sz with
      | const sZ =>
        simp only [hsz, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        have hop := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hbr] at hcol; cases hcol)
        intro M₀ a th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
        · rw [hbr] at hex'
          obtain ⟨hgl, hinf', hreg⟩ := exec_bulkReduce_frame henv.noInit hd (pcHolds_nil env) hsz hop hinf hex'
          exact ⟨hgl ▸ hmem, hinf', fun _ => by rw [hreg1, hreg]; exact hd⟩
        · exact ⟨hmem, hinf, fun _ => hregs ▸ hd⟩
      | _ => simp [hsz] at hfp
    · rename_i sp t w a v hst
      by_cases hsp : (sp == .global || sp == .generic) = true
      · simp only [hsp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        have hsp' : sp = .global ∨ sp = .generic := by simp only [Bool.or_eq_true, beq_iff_eq] at hsp; exact hsp
        have hop := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
        · rw [hst] at hex'
          obtain ⟨hmem', hinf', hreg⟩ := exec_stGlobal_frame hsp' henv.noInit hd (pcHolds_nil env) hop hmem hinf hex'
          exact ⟨hmem', hinf', fun _ => by rw [hreg1, hreg]; exact hd⟩
        · exact ⟨hmem, hinf, fun _ => hregs ▸ hd⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        have hng : isFootprintNonGlobal gi.instr = true := by rw [hst]; cases sp <;> simp_all [isFootprintNonGlobal]
        refine .instr hPre hPost ?_ (fun hcol => by rw [hst] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
        · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
          have hreg : r.Describes env th1.regs := by
            rw [hst] at hex'
            intro τ k; rw [exec_frame hex' (⟨k⟩ : Reg τ) (by simp [Instr.dsts])]; exact hd τ k
          exact ⟨hgl ▸ hmem, hinf', fun _ => by rw [hreg1]; exact hreg⟩
        · exact ⟨hmem, hinf, fun _ => hregs ▸ hd⟩
    · rename_i sp t w a vs hstv
      by_cases hsp : (sp == .global || sp == .generic) = true
      · simp only [hsp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        have hsp' : sp = .global ∨ sp = .generic := by simp only [Bool.or_eq_true, beq_iff_eq] at hsp; exact hsp
        have hop := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hstv] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
        · rw [hstv] at hex'
          obtain ⟨hmem', hinf', hreg⟩ := exec_stvGlobal_frame hsp' henv.noInit hd (pcHolds_nil env) hop hmem hinf hex'
          exact ⟨hmem', hinf', fun _ => by rw [hreg1, hreg]; exact hd⟩
        · exact ⟨hmem, hinf, fun _ => hregs ▸ hd⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        have hng : isFootprintNonGlobal gi.instr = true := by rw [hstv]; cases sp <;> simp_all [isFootprintNonGlobal]
        refine .instr hPre hPost ?_ (fun hcol => by rw [hstv] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
        · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
          have hreg : r.Describes env th1.regs := by
            rw [hstv] at hex'
            intro τ k; rw [exec_frame hex' (⟨k⟩ : Reg τ) (by simp [Instr.dsts])]; exact hd τ k
          exact ⟨hgl ▸ hmem, hinf', fun _ => by rw [hreg1]; exact hreg⟩
        · exact ⟨hmem, hinf, fun _ => hregs ▸ hd⟩
    · rename_i sp op t d a vs u hatom
      have hhav_self : ∀ {rf : RegFile 𝕜}, r.Describes env rf →
          (havocB64 r (d.map fun x => (.bits t.width, x.idx))).Describes env rf := by
        intro rf hd τ k
        simp only [FpRegs.get]
        cases hlk : (havocB64 r _).lookup (tyCode τ, k) with
        | none => exact Reads.unknown _ _ _
        | some v =>
          obtain ⟨hrl, _⟩ := lookup_havocB64 _ hb64 hlk
          have h := hd τ k; simp only [FpRegs.get, hrl, Option.getD_some] at h; exact h
      by_cases hsp : (sp == .global || sp == .generic) = true
      · simp only [hsp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        have hsp' : sp = .global ∨ sp = .generic := by simp only [Bool.or_eq_true, beq_iff_eq] at hsp; exact hsp
        have hop := hops _ List.mem_cons_self
        refine .instr hPre hPost ?_ (fun hcol => by rw [hatom] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
        · rw [hatom] at hex'
          obtain ⟨hmem', hinf', _⟩ := exec_atomGlobal_frame hsp' henv.noInit hd (pcHolds_nil env) hop hmem hinf hex'
          refine ⟨hmem', hinf', fun _ => ?_⟩
          rw [hreg1]
          intro τ k
          simp only [FpRegs.get]
          cases hlk : (havocB64 r _).lookup (tyCode τ, k) with
          | none => exact Reads.unknown _ _ _
          | some v =>
            obtain ⟨hrl, hne⟩ := lookup_havocB64 _ hb64 hlk
            have hnot : (τ, k) ∉ (Instr.atom sp op t d a vs u).dsts := fun hmem => hne (τ, k) hmem rfl
            rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot]
            have h := hd τ k; simp only [FpRegs.get, hrl, Option.getD_some] at h; exact h
        · exact ⟨hmem, hinf, fun _ => hregs ▸ hhav_self hd⟩
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        have hng : isFootprintNonGlobal gi.instr = true := by rw [hatom]; cases sp <;> simp_all [isFootprintNonGlobal]
        refine .instr hPre hPost ?_ (fun hcol => by rw [hatom] at hcol; cases hcol)
        intro M₀ a0 th th' sh sh' hd hmem hinf hex
        rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨_, rfl, hregs⟩
        · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
          refine ⟨hgl ▸ hmem, hinf', fun _ => ?_⟩
          rw [hreg1]; rw [hatom] at hex'
          intro τ k
          simp only [FpRegs.get]
          cases hlk : (havocB64 r _).lookup (tyCode τ, k) with
          | none => exact Reads.unknown _ _ _
          | some v =>
            obtain ⟨hrl, hne⟩ := lookup_havocB64 _ hb64 hlk
            have hnot : (τ, k) ∉ (Instr.atom sp op t d a vs u).dsts := fun hmem => hne (τ, k) hmem rfl
            rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot]
            have h := hd τ k; simp only [FpRegs.get, hrl, Option.getD_some] at h; exact h
        · exact ⟨hmem, hinf, fun _ => hregs ▸ hhav_self hd⟩
    · rename_i instr_i _ _ _ _ _ _ _
      by_cases hng : isFootprintNonGlobal gi.instr = true
      · simp only [hng, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        refine .instr hPre hPost ?_ ?_
        · intro M₀ a0 th th' sh sh' hd hmem hinf hex
          rcases hexecG hex with ⟨th1, hex', hreg1, _⟩ | ⟨hgs, rfl, hregs⟩
          · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            refine ⟨hgl ▸ hmem, hinf', fun _ => ?_⟩
            rw [hreg1]
            by_cases hcol : gi.instr.collective?.isSome = true
            · simp only [hcol, ↓reduceIte]
              intro τ k
              simp only [FpRegs.get]
              cases hlk : (havocB64 r gi.instr.dsts).lookup (tyCode τ, k) with
              | none => exact Reads.unknown _ _ _
              | some v =>
                obtain ⟨hrl, hne⟩ := lookup_havocB64 gi.instr.dsts hb64 hlk
                have hnot : (τ, k) ∉ gi.instr.dsts := fun hmem => hne (τ, k) hmem rfl
                rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot]
                have h := hd τ k; simp only [FpRegs.get, hrl, Option.getD_some] at h; exact h
            · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
              have hstep := fpStepB64_sound hb64 henv hd hex'
              cases gi.guard with
              | none => exact hstep
              | some _ => exact b64Merge_describes_left hstep
          · refine ⟨hmem, hinf, fun _ => ?_⟩
            rw [hregs]
            by_cases hcol : gi.instr.collective?.isSome = true
            · simp only [hcol, ↓reduceIte]
              intro τ k
              simp only [FpRegs.get]
              cases hlk : (havocB64 r gi.instr.dsts).lookup (tyCode τ, k) with
              | none => exact Reads.unknown _ _ _
              | some v =>
                obtain ⟨hrl, _⟩ := lookup_havocB64 gi.instr.dsts hb64 hlk
                have h := hd τ k; simp only [FpRegs.get, hrl, Option.getD_some] at h; exact h
            · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
              cases hg : gi.guard with
              | none => rw [hg] at hgs; cases hgs
              | some _ => exact b64Merge_describes_right hd
        · intro hcol
          refine ⟨fun rf rf' hd hag => ?_, hasync_col⟩
          simp only [hcol, ↓reduceIte]
          intro τ k
          simp only [FpRegs.get]
          cases hlk : (havocB64 r gi.instr.dsts).lookup (tyCode τ, k) with
          | none => exact Reads.unknown _ _ _
          | some v =>
            obtain ⟨hrl, hne⟩ := lookup_havocB64 gi.instr.dsts hb64 hlk
            have hnot : (τ, k) ∉ gi.instr.dsts := fun hmem => hne (τ, k) hmem rfl
            rw [hag τ ⟨k⟩ hnot]
            have h := hd τ k; simp only [FpRegs.get, hrl, Option.getD_some] at h; exact h
      · simp only [hng, Bool.false_eq_true, ↓reduceIte] at hfp; cases hfp
  | doWhile body c ih =>
    intro env r r' ex ops henv hb64 had hfp hops
    simp only [fpExecB64] at hfp
    set rBase := stmtHavocB64 r body
    have hbBase : rBase.OnlyB64 := stmtHavocB64_onlyB64 body hb64
    have hRegPre : RegInv (𝕜 := 𝕜) ad (fun rf => r.Describes env rf) :=
      FpRegs.Describes.regInv (FpRegs.onlyB64_disjoint hb32 hb64)
    have hRegBase : RegInv (𝕜 := 𝕜) ad (fun rf => rBase.Describes env rf) :=
      FpRegs.Describes.regInv (FpRegs.onlyB64_disjoint hb32 hbBase)
    have hEntry : ∀ rf : RegFile 𝕜, r.Describes env rf → rBase.Describes env rf := by
      intro rf hd τ k
      simp only [FpRegs.get]
      cases hlk : rBase.lookup (tyCode τ, k) with
      | none => exact Reads.unknown _ _ _
      | some v =>
        obtain ⟨hrl, _⟩ := lookup_stmtHavocB64 body hb64 hlk
        have h := hd τ k; simp only [FpRegs.get, hrl, Option.getD_some] at h; exact h
    by_cases hng : stmtIsFootprintNonGlobal body = true
    · simp only [hng, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
      rcases hfp with ⟨rfl, rfl, _⟩
      have hbody := SafeStmt.of_nonGlobal (L := L) (tid := tid) (AW := AW) (AR := AR) hb32 body hng had hRegBase
        (fun rf rf' hag hd τ k => by
          simp only [FpRegs.get]
          cases hlk : rBase.lookup (tyCode τ, k) with
          | none => exact Reads.unknown _ _ _
          | some v =>
            obtain ⟨_, hne⟩ := lookup_stmtHavocB64 body hb64 hlk
            have hnot : (τ, k) ∉ stmtDsts body := fun hmem => hne (τ, k) hmem rfl
            rw [hag τ ⟨k⟩ hnot]
            have h := hd τ k; simp only [FpRegs.get, hlk, Option.getD_some] at h; exact h)
      exact .doWhile hRegPre hRegBase hRegBase hRegBase hEntry hbody (fun _ h _ => h) (fun _ h _ => h)
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hfp
      obtain ⟨⟨rBody, bEx, bOps⟩, hbody_fp, hfp⟩ := hfp
      by_cases hbp : (!bEx && !fpCheckBasePreserved rBase rBody) = true
      · simp only [hbp, ↓reduceIte] at hfp; cases hfp
      · simp only [hbp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl⟩
        have hbBody := fpExecB64_onlyB64 hbBase hbody_fp
        have hSafeBody := ih henv hbBase had hbody_fp hops
        have hRegI' : RegInv (𝕜 := 𝕜) ad (fun rf => if bEx then False else rBody.Describes env rf) := by
          cases bEx with
          | true => exact fun _ _ _ h => h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact FpRegs.Describes.regInv (FpRegs.onlyB64_disjoint hb32 hbBody)
        have hRegPost : RegInv (𝕜 := 𝕜) ad (fun rf => if bEx then False else rBase.Describes env rf) := by
          cases bEx with
          | true => exact fun _ _ _ h => h
          | false => exact hRegBase
        have hPres : ∀ rf : RegFile 𝕜, (if bEx then False else rBody.Describes env rf) →
            (if bEx then False else rBase.Describes env rf) := by
          intro rf h
          cases hbex : bEx with
          | true => simp [hbex] at h
          | false =>
            simp only [hbex, Bool.false_eq_true, ↓reduceIte] at h ⊢
            have hbpT : fpCheckBasePreserved rBase rBody = true := by simpa [hbex] using hbp
            intro τ k
            simp only [FpRegs.get]
            cases hbl : rBase.lookup (tyCode τ, k) with
            | none => exact Reads.unknown _ _ _
            | some tb =>
              have hob := fpCheckBasePreserved_lookup hbpT hbl
              have h1 := h τ k
              simp only [FpRegs.get, hob, Option.getD_some] at h1
              exact h1
        refine .doWhile hRegPre hRegBase hRegI' hRegPost hEntry hSafeBody ?_ (fun rf h _ => hPres rf h)
        intro rf h _
        have hp := hPres rf h
        cases hbex : bEx with
        | true => simp [hbex] at hp
        | false => simpa [hbex] using hp

/-- Top-level concrete multi-CTA `SGridStep*` frame & footprint soundness theorem from the fast
B64-only checker `fpExecB64`: requires zero `loopHints`, zero `SymLoopVC`, and zero `stmtAsyncDsts`
reduction during kernel `rfl`. -/
theorem sgrid_footprint_of_fpExecB64 {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {rOut : FpRegs} {exOut : Bool} {ops : List SymTmaOp}
    (hfp : fpExecB64 [] body = some (rOut, exOut, ops))
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      FpEnvOk (L.cta c.val) i.val env ∧
      ∀ op ∈ ops, op.Valid env (L.cta c.val) AW AR)
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a ≠ b + w.bytes) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) (fun _ => True) body (fun _ => True) := by
    intro c i
    obtain ⟨env, hok, hops⟩ := henv c i
    have hs := fpExecB64_sound hb32 body hok FpRegs.onlyB64_nil (fun _ h => h) hfp hops
    exact .conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun rf _ => FpRegs.Describes.nil env rf) hs (fun _ _ => trivial)
  refine ⟨fun a hfar hno => (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar, fun b w haw d hd hd8 hal => Or.inl (hno b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps).mem.rd_eq, ?_⟩
  obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
  exact (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps).inflight

/-- Companion to `sgrid_footprint_of_fpExecB64` for arbitrary (even or odd) output extents. -/
theorem sgrid_footprint_of_fpExecB64_noPairStraddle {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {rOut : FpRegs} {exOut : Bool} {ops : List SymTmaOp}
    (hfp : fpExecB64 [] body = some (rOut, exOut, ops))
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      FpEnvOk (L.cta c.val) i.val env ∧
      ∀ op ∈ ops, op.Valid env (L.cta c.val) AW AR)
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) (fun _ => True) body (fun _ => True) := by
    intro c i
    obtain ⟨env, hok, hops⟩ := henv c i
    have hs := fpExecB64_sound hb32 body hok FpRegs.onlyB64_nil (fun _ h => h) hfp hops
    exact .conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
      (fun rf _ => FpRegs.Describes.nil env rf) hs (fun _ _ => trivial)
  refine ⟨fun a hfar hnp => ?_, ?_⟩
  · refine (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar, ?_, rfl⟩ hsafe g hsteps).mem.rd_eq
    intro b w _ d _ _ _
    by_cases ha : a = b + w.bytes
    · right
      intro base d' lo hi hbase hlt
      exact hnp base d' lo hi (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos)) (ha ▸ hlt)
    · exact Or.inl ha
  · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
    exact (sgrid_footprint_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps).inflight

end FpSym

/-! ## 5. Warp-Lockstep Straight-Line Prefix `shfl.sync.idx` Preservation

Many CUTLASS / CuTe kernels begin with an unbranched, unguarded straight-line prefix containing
full-mask (`0xFFFFFFFF`) `shfl.sync.idx.b32` broadcasts (e.g., broadcasting warp-uniform
`tid.x >> 5` or shared-memory base pointers). Because every lane in a warp executes those leading
`shfl.sync.idx` instructions in lockstep without intervening branches or exits, any warp-uniform
source term is preserved across each prefix `shfl.sync.idx` before handing off to the general
`SafeStmt` / `fpExecStmt` engine. -/

section ShflPrefix
open PtxSem.Symbolic.SymRegs
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem foldl_set_status {τ : Ty} (l : List (Reg τ × τ.Holds 𝕜)) (th : Thread 𝕜) :
    (l.foldl (fun t (x : Reg τ × τ.Holds 𝕜) => { t with regs := t.regs.set x.1 x.2 }) th).status = th.status := by
  induction l generalizing th with
  | nil => rfl
  | cons x xs ih => exact ih _

set_option maxHeartbeats 800000 in
private theorem exec_status_eq_of_ne_ret {L : Launch 𝕜} {tid : Nat} {i : Instr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hne : i ≠ .ret) (h : exec L tid i th sh = .next th' sh') :
    th'.status = th.status := by
  cases i
  case ret => exact absurd rfl hne
  all_goals
    simp only [exec, withInt, withIntOr, withAddr, withSome, withCell,
      Thread.next, Thread.set, Thread.setInt, Thread.setOpt] at h
    (repeat' split at h) <;> (cases h; try (first | rfl | exact foldl_set_status _ _))

private theorem forIn_except_preserves_mem {α σ : Type} {P : σ → Prop}
    {f : α → σ → Except String (ForInStep σ)} :
    ∀ (l : List α) (s0 s1 : σ),
      (∀ a ∈ l, ∀ s s', P s → f a s = .ok (.yield s') → P s') →
      (∀ a ∈ l, ∀ s s', P s → f a s = .ok (.done s') → P s') →
      P s0 → forIn (m := Except String) l s0 f = .ok s1 → P s1
  | [], s0, s1, _, _, h0, h => by
    simp [forIn, List.forIn', pure, Except.pure] at h
    subst h; exact h0
  | a :: rest, s0, s1, hstep, hdone, h0, h => by
    simp only [forIn, List.forIn'_cons, bind, Except.bind] at h
    cases hfa : f a s0 with
    | error e => rw [hfa] at h; cases h
    | ok st =>
      rw [hfa] at h; dsimp only at h
      cases st with
      | done s' =>
        simp [pure, Except.pure] at h; subst h
        exact hdone a List.mem_cons_self s0 s' h0 hfa
      | yield s' =>
        exact forIn_except_preserves_mem rest s' s1
          (fun b hb => hstep b (List.mem_cons_of_mem _ hb))
          (fun b hb => hdone b (List.mem_cons_of_mem _ hb))
          (hstep a List.mem_cons_self s0 s' h0 hfa) h

/-- Every `(t, w)` returned by `group ls t₀` lies in warp `t₀ / 32`. -/
theorem group_mem_sameWarp {ls : Nat → LaneState 𝕜} {t₀ : Nat} {ws : List (Nat × Waiting 𝕜)}
    (h : group ls t₀ = .ok (some ws)) :
    ∀ p ∈ ws, p.1 / 32 = t₀ / 32 := by
  unfold group at h
  cases hl0 : ls t₀ with
  | absent | exited | busy => simp [hl0, pure, Except.pure] at h
  | waiting w₀ =>
    rw [hl0] at h; dsimp only at h
    cases hc : w₀.instr.collective? with
    | none => simp [hc, pure, Except.pure] at h
    | some aligned =>
      rw [hc] at h
      cases aligned with
      | true =>
        dsimp only at h
        have hopt : ∀ (l : List Nat) (res : List (Nat × Waiting 𝕜)),
            (∀ t ∈ l, t / 32 = t₀ / 32) →
            l.mapM (fun t => match ls t with
              | .waiting w => if w.inst = w₀.inst then some (t, w) else none
              | _ => none) = some res →
            ∀ p ∈ res, p.1 / 32 = t₀ / 32 := by
          intro l
          induction l with
          | nil => intro res _ hr p hp; simp at hr; subst hr; simp at hp
          | cons t rest ih =>
            intro res hlw hr p hp
            simp only [List.mapM_cons, bind, Option.bind] at hr
            cases hlt : ls t with
            | absent | exited | busy => simp [hlt] at hr
            | waiting w =>
              rw [hlt] at hr; dsimp only at hr
              split_ifs at hr with hi
              cases hrest : rest.mapM (m := Option) _ with
              | none => rw [hrest] at hr; cases hr
              | some rs =>
                rw [hrest] at hr; simp [pure] at hr; subst hr
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hlw t List.mem_cons_self
                · exact ih rs (fun x hx => hlw x (List.mem_cons_of_mem _ hx)) hrest p hp'
        have hfin : ∀ (lanes : List Nat),
            (∀ t ∈ lanes, t / 32 = t₀ / 32) →
            (if (lanes.any fun t => match ls t with
                | .waiting w => decide (w.inst ≠ w₀.inst ∧ w.instr.collective? = some true)
                | _ => false) = true then do
              throw "a diverged warp at an aligned warp collective"
              pure (lanes.mapM (m := Option) fun t => match ls t with
                | .waiting w => if w.inst = w₀.inst then some (t, w) else none
                | _ => none)
            else pure (lanes.mapM (m := Option) fun t => match ls t with
                | .waiting w => if w.inst = w₀.inst then some (t, w) else none
                | _ => none) : Except String _) = .ok (some ws) →
            ∀ p ∈ ws, p.1 / 32 = t₀ / 32 := by
          intro lanes hlw h1
          obtain ⟨_, h1⟩ := except_if_throw_ok h1
          simp only [pure, Except.pure, Except.ok.injEq] at h1
          exact hopt lanes ws hlw h1
        have hbase_warp : ∀ t ∈ ((List.range 32).map (t₀ / 32 * 32 + ·)).filter
            (fun t => !(ls t matches .absent)), t / 32 = t₀ / 32 := by
          intro t ht
          have hmem := (List.mem_filter.mp ht).1
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hmem
          have hl32 : l < 32 := List.mem_range.mp hl
          omega
        split_ifs at h
        · obtain ⟨lanes, hlanes, h⟩ := except_bind_ok h
          simp only [pure, Except.pure, Except.ok.injEq] at hlanes; subst hlanes
          exact hfin _ (fun t ht => hbase_warp t (List.mem_filter.mp ht).1) h
        · obtain ⟨_, hbad, _⟩ := except_bind_ok h; cases hbad
        · obtain ⟨lanes, hlanes, h⟩ := except_bind_ok h
          simp only [pure, Except.pure, Except.ok.injEq] at hlanes; subst hlanes
          exact hfin _ hbase_warp h
      | false =>
        cases hm : w₀.mask with
        | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at h
        | some m =>
          rw [hm] at h; dsimp only at h
          obtain ⟨_, h⟩ := except_if_throw_ok h
          obtain ⟨r, hr, hfin⟩ := except_bind_ok h
          have hinv : (∀ p ∈ r.2, p.1 / 32 = t₀ / 32) ∧ (∀ x, r.1 = some x → x = none) := by
            refine forIn_except_preserves_mem
              (P := fun s : Option (Option (List (Nat × Waiting 𝕜))) × List (Nat × Waiting 𝕜) =>
                (∀ p ∈ s.2, p.1 / 32 = t₀ / 32) ∧ (∀ x, s.1 = some x → x = none))
              (List.range 32) (none, []) r ?_ ?_ ⟨by simp, by simp⟩ hr
            · intro l hl s s' ⟨hs1, _⟩ hf
              have hl32 : l < 32 := List.mem_range.mp hl
              cases hb : m.testBit l with
              | false =>
                rw [hb] at hf; simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
              | true =>
                simp only [hb, ↓reduceIte] at hf
                cases hlt : ls (t₀ / 32 * 32 + l) with
                | absent => rw [hlt] at hf; dsimp only at hf; obtain ⟨_, hbad, _⟩ := except_bind_ok hf; cases hbad
                | exited =>
                  rw [hlt] at hf; dsimp only at hf; split_ifs at hf
                  · simp [pure, Except.pure] at hf
                  · simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
                | busy => rw [hlt] at hf; simp [pure, Except.pure] at hf
                | waiting w =>
                  rw [hlt] at hf; dsimp only at hf; split_ifs at hf
                  · simp [pure, Except.pure] at hf
                  · obtain ⟨_, hbad, _⟩ := except_bind_ok hf; cases hbad
                  · simp [pure, Except.pure] at hf; rw [← hf]
                    refine ⟨fun p hp' => ?_, by simp⟩
                    rw [List.mem_append, List.mem_singleton] at hp'
                    rcases hp' with hp' | rfl
                    · exact hs1 p hp'
                    · dsimp only; omega
            · intro l _ s s' ⟨hs1, _⟩ hf
              cases hb : m.testBit l with
              | false => rw [hb] at hf; simp [pure, Except.pure] at hf
              | true =>
                simp only [hb, ↓reduceIte] at hf
                cases hlt : ls (t₀ / 32 * 32 + l) with
                | absent => rw [hlt] at hf; dsimp only at hf; obtain ⟨_, hbad, _⟩ := except_bind_ok hf; cases hbad
                | exited =>
                  rw [hlt] at hf; dsimp only at hf; split_ifs at hf
                  · simp [pure, Except.pure] at hf; rw [← hf]
                    exact ⟨hs1, fun x hx => by injection hx; symm; assumption⟩
                  · simp [pure, Except.pure] at hf
                | busy =>
                  rw [hlt] at hf; simp [pure, Except.pure] at hf; rw [← hf]
                  exact ⟨hs1, fun x hx => by injection hx; symm; assumption⟩
                | waiting w =>
                  rw [hlt] at hf; dsimp only at hf; split_ifs at hf
                  · simp [pure, Except.pure] at hf; rw [← hf]
                    exact ⟨hs1, fun x hx => by injection hx; symm; assumption⟩
                  · obtain ⟨_, hbad, _⟩ := except_bind_ok hf; cases hbad
                  · simp [pure, Except.pure] at hf
          cases hr1 : r.1 with
          | none =>
            rw [hr1] at hfin; simp [pure, Except.pure] at hfin; subst hfin; exact hinv.1
          | some ret =>
            have hrn := hinv.2 ret hr1
            subst hrn; rw [hr1] at hfin; simp [pure, Except.pure] at hfin

/-- Helper for `forIn` over a list when every step either yields an extended list containing a
witness for the current element or terminates with `.done (some none, _)`. -/
private theorem forIn_collect_ex {α β : Type} {f : α → Option (Option (List β)) × List β →
      Except String (ForInStep (Option (Option (List β)) × List β))}
    {P : α → β → Prop} :
    ∀ (ls : List α) (acc : List β) (res : Option (Option (List β)) × List β),
      (∀ a ∈ ls, ∀ acc0 st,
        f a (none, acc0) = .ok st →
        (∀ res0, st = .done res0 → ∃ x, res0.1 = some x ∧ x = none) ∧
        (∀ s', st = .yield s' → s'.1 = none ∧ (∀ q ∈ acc0, q ∈ s'.2) ∧ ∃ b ∈ s'.2, P a b)) →
      forIn (m := Except String) ls (none, acc) f = .ok res →
      (∀ x, res.1 = some x → x = none) ∧
      (res.1 = none → (∀ q ∈ acc, q ∈ res.2) ∧ ∀ a ∈ ls, ∃ b ∈ res.2, P a b)
  | [], acc, res, _, hf => by
    simp [forIn, List.forIn', pure, Except.pure] at hf; subst hf
    exact ⟨by simp, fun _ => ⟨fun q hq => hq, by simp⟩⟩
  | a :: rest, acc, res, hstep, hf => by
    simp only [forIn, List.forIn'_cons, bind, Except.bind] at hf
    cases hfa : f a (none, acc) with
    | error e => rw [hfa] at hf; cases hf
    | ok st =>
      rw [hfa] at hf; dsimp only at hf
      have ⟨hd, hy⟩ := hstep a List.mem_cons_self acc st hfa
      cases st with
      | done s' =>
        simp [pure, Except.pure] at hf; subst hf
        obtain ⟨x0, hx0, hxn⟩ := hd s' rfl
        exact ⟨fun x hx => by rw [hx0] at hx; injection hx with hx'; exact hx' ▸ hxn,
          fun h => by rw [hx0] at h; cases h⟩
      | yield s' =>
        obtain ⟨hs1, hsub, b0, hb0, hp0⟩ := hy s' rfl
        have hs'eq : s' = (none, s'.2) := Prod.ext hs1 rfl
        rw [hs'eq] at hf
        obtain ⟨h1, h2⟩ := forIn_collect_ex rest s'.2 res
          (fun x hx => hstep x (List.mem_cons_of_mem _ hx)) hf
        refine ⟨h1, fun hr1 => ?_⟩
        obtain ⟨hsub2, hrest⟩ := h2 hr1
        refine ⟨fun q hq => hsub2 q (hsub q hq), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b0, hsub2 b0 hb0, hp0⟩
        · exact hrest x hx'

/-- When `group ls t₀ = .ok (some ws)` succeeds at a full-mask `.shfl` with no exited lanes in
warp `t₀ / 32`, EVERY lane `l < 32` of that warp is included in `ws`. -/
theorem group_shfl_fullMask {ls : Nat → LaneState 𝕜} {t₀ : Nat} {w₀ : Waiting 𝕜}
    {ws : List (Nat × Waiting 𝕜)} {m : Nat}
    {mode : ShflMode} {d : Reg B32} {p : Option (Reg .pred)} {a b c mk : Operand B32}
    (h : group ls t₀ = .ok (some ws))
    (hl0 : ls t₀ = .waiting w₀)
    (hsh : w₀.instr = .shfl mode d p a b c mk)
    (hm : w₀.mask = some m)
    (hfull : ∀ l < 32, m.testBit l = true)
    (hnoex : ∀ l < 32, ls (t₀ / 32 * 32 + l) ≠ .exited) :
    ∀ l < 32, ∃ w, (t₀ / 32 * 32 + l, w) ∈ ws := by
  unfold group at h
  rw [hl0] at h; dsimp only at h
  have hcol : w₀.instr.collective? = some false := by rw [hsh]; rfl
  rw [hcol, hm] at h; dsimp only at h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  obtain ⟨r, hr, hfin⟩ := except_bind_ok h
  have hinv := forIn_collect_ex (P := fun (l : Nat) (q : Nat × Waiting 𝕜) => q.1 = t₀ / 32 * 32 + l)
    (List.range 32) [] r ?_ hr
  · cases hr1 : r.1 with
    | none =>
      rw [hr1] at hfin; simp [pure, Except.pure] at hfin; subst hfin
      intro l hl
      obtain ⟨⟨t', w'⟩, hmem, heq⟩ := (hinv.2 hr1).2 l (List.mem_range.mpr hl)
      have hteq : t' = t₀ / 32 * 32 + l := heq
      subst hteq
      exact ⟨w', hmem⟩
    | some ret =>
      have hrn := hinv.1 ret hr1
      subst hrn; rw [hr1] at hfin; simp [pure, Except.pure] at hfin
  · intro l hl acc st hst
    have hl32 : l < 32 := List.mem_range.mp hl
    have hbit : m.testBit l = true := hfull l hl32
    simp only [hbit, ↓reduceIte] at hst
    cases hls : ls (t₀ / 32 * 32 + l) with
    | absent => rw [hls] at hst; dsimp only at hst; obtain ⟨_, hb, _⟩ := except_bind_ok hst; cases hb
    | exited => exact absurd hls (hnoex l hl32)
    | busy =>
      rw [hls] at hst; simp [pure, Except.pure] at hst; subst hst
      exact ⟨fun _ h => by injection h with h; subst h; exact ⟨none, rfl, rfl⟩, fun _ h => by cases h⟩
    | waiting w =>
      rw [hls] at hst; dsimp only at hst
      split_ifs at hst
      · simp [pure, Except.pure] at hst; subst hst
        exact ⟨fun _ h => by injection h with h; subst h; exact ⟨none, rfl, rfl⟩, fun _ h => by cases h⟩
      · obtain ⟨_, hb, _⟩ := except_bind_ok hst; cases hb
      · simp [pure, Except.pure] at hst; subst hst
        refine ⟨(fun _ h => by cases h), fun s' h => ?_⟩
        injection h with h; subst h
        exact ⟨rfl, fun q hq => List.mem_append_left _ hq,
          (t₀ / 32 * 32 + l, w), List.mem_append_right _ List.mem_cons_self, rfl⟩

private theorem lookup_isSome_of_mem {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : (k, v) ∈ l) : ∃ v', l.lookup k = some v' := by
  induction l with
  | nil => cases h
  | cons kv rest ih =>
    simp only [List.lookup]
    cases hkq : (k == kv.1) with
    | true => exact ⟨kv.2, rfl⟩
    | false =>
      rcases List.mem_cons.mp h with heq | hrest
      · subst heq; simp at hkq
      · exact ih hrest

private theorem mapM_loop_mem_ex {α β : Type} {f : α → Except String β} {P : α → β → Prop}
    (hf : ∀ a b, f a = .ok b → P a b)
    (ls : List α) (acc res : List β)
    (h : List.mapM.loop f ls acc = .ok res) :
    (∀ b ∈ acc, b ∈ res) ∧ ∀ a ∈ ls, ∃ b ∈ res, P a b := by
  induction ls generalizing acc with
  | nil =>
    simp [List.mapM.loop, pure, Except.pure] at h
    subst h
    exact ⟨fun b hb => List.mem_reverse.mpr hb, by simp⟩
  | cons a rest ih =>
    simp only [List.mapM.loop, bind, Except.bind] at h
    cases hfa : f a with
    | error e => simp [hfa] at h
    | ok b0 =>
      rw [hfa] at h; dsimp only at h
      obtain ⟨hacc, hrest⟩ := ih (b0 :: acc) h
      refine ⟨fun b hb => hacc b (List.mem_cons_of_mem _ hb), fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨b0, hacc b0 List.mem_cons_self, hf x b0 hfa⟩
      · exact hrest x hx'

private theorem mapM_mem_ex {α β : Type} {f : α → Except String β} {P : α → β → Prop}
    (hf : ∀ a b, f a = .ok b → P a b)
    {ls : List α} {res : List β} (h : ls.mapM f = .ok res) :
    ∀ a ∈ ls, ∃ b ∈ res, P a b :=
  (mapM_loop_mem_ex hf ls [] res h).2

private theorem shfl_filterMap_some {t' : Nat} {w' : Waiting 𝕜} {j : Nat} {v : Val 𝕜}
    (h : (match w'.instr with
      | .shfl _ _ _ a _ _ _ => some (t' % 32, w'.th.eval a)
      | _ => none) = some (j, v)) :
    ∃ m' d' p' a' b' c' mk', w'.instr = .shfl m' d' p' a' b' c' mk' ∧ v = w'.th.eval a' := by
  cases hw : w'.instr <;> simp [hw] at h
  exact ⟨_, _, _, _, _, _, _, rfl, h.2.symm⟩

/-- Exact frame & value-transfer lemma for `execWarp` on a `.shfl` collective:
every lane in `ws` gets an output entry in `ths`, keeps its `status` and non-`dsts` registers,
and receives in `d` the evaluated source operand `a'` of some participating lane `(t', w') ∈ ws`. -/
theorem execWarp_shfl_frame {L : Launch 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {t₀ : Nat} {w₀ : Waiting 𝕜} {mode₀ : ShflMode} {d₀ : Reg B32} {p₀ : Option (Reg .pred)}
    {a₀ b₀ c₀ mk₀ : Operand B32}
    {sh sh' : CTAShared 𝕜} {ths : List (Nat × Thread 𝕜)}
    (hhd : ws.head? = some (t₀, w₀))
    (hsh : w₀.instr = .shfl mode₀ d₀ p₀ a₀ b₀ c₀ mk₀)
    (h : execWarp L ws sh = .ok (ths, sh')) :
    sh'.global = sh.global ∧
    sh'.inflight = sh.inflight ∧
    (∀ p ∈ ws, ∃ th', ths.lookup p.1 = some th') ∧
    (∀ t th', ths.lookup t = some th' →
      ∃ w, (t, w) ∈ ws ∧
        th'.status = w.th.status ∧
        (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ w.instr.dsts → th'.regs.get r = w.th.regs.get r) ∧
        (∀ mode d p a b c mk, w.instr = .shfl mode d p a b c mk →
          ∃ t' w' m' d' p' a' b' c' mk',
            (t', w') ∈ ws ∧ w'.instr = .shfl m' d' p' a' b' c' mk' ∧
            th'.regs.get d = w'.th.eval a')) := by
  unfold execWarp at h
  rw [hhd] at h; dsimp only at h
  rw [hsh] at h; dsimp only at h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  obtain ⟨_, h⟩ := except_if_throw_ok h
  obtain ⟨res, hpc, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  unfold performCollective at hpc
  rw [hhd] at hpc; dsimp only at hpc
  rw [hsh] at hpc; dsimp only at hpc
  obtain ⟨ths1, hths, hpc⟩ := except_bind_ok hpc
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc
  rcases hpc with ⟨rfl, rfl⟩
  have hres_all : ∀ q ∈ ths1, ∃ p ∈ ws,
      q.1 = p.1 ∧ q.2.status = p.2.th.status ∧
      (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ p.2.instr.dsts → q.2.regs.get r = p.2.th.regs.get r) ∧
      (∀ mode d pr a b c mk, p.2.instr = .shfl mode d pr a b c mk →
        ∃ t' w' m' d' p' a' b' c' mk',
          (t', w') ∈ ws ∧ w'.instr = .shfl m' d' p' a' b' c' mk' ∧
          q.2.regs.get d = w'.th.eval a') :=
    mapM_ok (fun p q hq => by
      cases hw : p.2.instr with
      | shfl mode1 d1 pr1 a1 b1 c1 mk1 =>
        rw [hw] at hq; dsimp only at hq
        cases hb : p.2.th.int? b1 with
        | none => rw [hb] at hq; cases hq
        | some bv =>
          rw [hb] at hq; dsimp only at hq
          cases hc : p.2.th.int? c1 with
          | none => rw [hc] at hq; cases hq
          | some cv =>
            rw [hc] at hq; dsimp only at hq
            cases hlk : List.lookup (α := Nat) _ _ with
            | none => rw [hlk] at hq; cases hq
            | some v =>
              rw [hlk] at hq; simp only [pure, Except.pure, Except.ok.injEq] at hq; subst hq
              have hmem_src := List.mem_filterMap.mp (mem_of_lookup_some hlk)
              obtain ⟨⟨t', w'⟩, htw', hfm⟩ := hmem_src
              refine ⟨rfl, ?_, fun τ r hr => ?_, fun mode d pr a b c mk heq => ?_⟩
              · cases pr1 <;> rfl
              · simp only [Instr.dsts, List.mem_cons, List.mem_map, not_or] at hr
                rw [Thread.setOpt_get _ pr1 _ r (by simpa using hr.2)]
                exact RegFile.get_set_ne _ d1 _ r hr.1
              · injection heq with _ hd1 _ _ _ _ _; subst hd1
                obtain ⟨m', d', p', a', b', c', mk', hw', hv'⟩ := shfl_filterMap_some hfm
                refine ⟨t', w', m', d', p', a', b', c', mk', htw', hw', ?_⟩
                rw [Thread.setOpt_get _ pr1 _ d1 (by cases pr1 <;> simp)]
                simp [Thread.set, RegFile.get_set_self, hv']
      | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq) hths
  have hmem_all : ∀ p ∈ ws, ∃ q ∈ ths1, q.1 = p.1 :=
    mapM_mem_ex (fun p q hq => by
      cases hw : p.2.instr with
      | shfl mode1 d1 pr1 a1 b1 c1 mk1 =>
        rw [hw] at hq; dsimp only at hq
        cases hb : p.2.th.int? b1 with
        | none => rw [hb] at hq; cases hq
        | some bv =>
          rw [hb] at hq; dsimp only at hq
          cases hc : p.2.th.int? c1 with
          | none => rw [hc] at hq; cases hq
          | some cv =>
            rw [hc] at hq; dsimp only at hq
            cases hlk : List.lookup (α := Nat) _ _ with
            | none => rw [hlk] at hq; cases hq
            | some v => rw [hlk] at hq; simp only [pure, Except.pure, Except.ok.injEq] at hq; subst hq; rfl
      | _ => rw [hw] at hq; simp [throw, throwThe, MonadExceptOf.throw] at hq) hths
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hq1⟩ := hmem_all p hp
    have hmem_map : (p.1, { q.2 with wg := q.2.wg.note ((Option.map Waiting.instr (ws.lookup q.1)).getD .ret) }) ∈
        ths1.map (fun (t, th) => (t, { th with wg := th.wg.note ((Option.map Waiting.instr (ws.lookup t)).getD .ret) })) := by
      rw [← hq1]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact lookup_isSome_of_mem hmem_map
  · intro t th' hl
    obtain ⟨⟨t1, th1⟩, hmem1, heq⟩ := List.mem_map.mp (mem_of_lookup_some hl)
    injection heq with ht1 hth1; subst ht1; subst hth1
    obtain ⟨⟨t2, w2⟩, hmem2, hres⟩ := hres_all (t1, th1) hmem1
    have hteq : t1 = t2 := hres.1
    subst hteq
    exact ⟨w2, hmem2, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Small-step Hoare judgment for a straight-line prefix of `K` lockstep full-mask `.shfl .idx`
broadcasts followed by any post-prefix `SafeStmt`. -/
inductive PrefixStmt (L : Launch 𝕜) (tid : Nat)
    (AW AR : Addr → Width → Prop) (ad : List (Ty × Nat))
    (K : Nat) (shflPred : Nat → Val 𝕜 → Prop) :
    (Nat → RegFile 𝕜 → Prop) → Stmt → (Nat → RegFile 𝕜 → Prop) → Prop where
  | skip {P} :
      (∀ φ, RegInv ad (P φ)) →
      PrefixStmt L tid AW AR ad K shflPred P .skip P
  | seq {P M Q s₁ s₂} :
      PrefixStmt L tid AW AR ad K shflPred P s₁ M →
      PrefixStmt L tid AW AR ad K shflPred M s₂ Q →
      PrefixStmt L tid AW AR ad K shflPred P (.seq s₁ s₂) Q
  | step {P Q g} :
      (∀ φ, RegInv ad (P φ)) →
      (∀ φ, RegInv ad (Q φ)) →
      g.guard = none →
      g.instr ≠ .ret →
      g.instr.collective? = none →
      (∀ (M₀ : Mem 𝕜) (a : Addr) (φ : Nat) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
        P φ th.regs →
        FrameMemInv M₀ AW a sh.global →
        (∀ x ∈ sh.inflight, AsyncOpAllowed AW AR ad x) →
        execG L tid g th sh = .next th' sh' →
        FrameMemInv M₀ AW a sh'.global ∧
        (∀ x ∈ sh'.inflight, AsyncOpAllowed AW AR ad x) ∧
        Q φ th'.regs) →
      PrefixStmt L tid AW AR ad K shflPred P (.instr g) Q
  | shfl {P Q g d pr a b c mask} :
      (∀ φ, RegInv ad (P φ)) →
      (∀ φ, RegInv ad (Q φ)) →
      g.guard = none →
      g.instr = .shfl .idx d pr a b c mask →
      (∀ φ rf, P φ rf → φ < K) →
      (∀ φ (th : Thread 𝕜), P φ th.regs →
        (∀ mv, (th.int? mask).map Int.toNat = some mv → ∀ l < 32, mv.testBit l = true) ∧
        shflPred φ (th.eval a)) →
      (∀ φ rf rf', P φ rf →
        (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = rf.get r) →
        shflPred φ (rf'.get d) →
        Q (φ + 1) rf') →
      PrefixStmt L tid AW AR ad K shflPred P (.instr g) Q
  | done {P Q s} :
      SafeStmt L tid AW AR ad P s Q →
      PrefixStmt L tid AW AR ad K shflPred (fun φ rf => K ≤ φ ∧ P rf) s (fun φ rf => K ≤ φ ∧ Q rf)
  | conseq {P P' Q Q' s} :
      (∀ φ, RegInv ad (P φ)) →
      (∀ φ, RegInv ad (Q φ)) →
      (∀ φ rf, P φ rf → P' φ rf) →
      PrefixStmt L tid AW AR ad K shflPred P' s Q' →
      (∀ φ rf, Q' φ rf → Q φ rf) →
      PrefixStmt L tid AW AR ad K shflPred P s Q

theorem PrefixStmt.regInv_pre {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (h : PrefixStmt L tid AW AR ad K sp P s Q) : ∀ φ, RegInv ad (P φ) := by
  induction h with
  | skip hP => exact hP
  | seq _ _ ih1 _ => exact ih1
  | step hP _ _ _ _ _ => exact hP
  | shfl hP _ _ _ _ _ _ => exact hP
  | done hs => exact fun _ rf rf' hag ⟨hle, hp⟩ => ⟨hle, hs.regInv_pre rf rf' hag hp⟩
  | conseq hP _ _ _ _ _ => exact hP

theorem PrefixStmt.regInv_post {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (h : PrefixStmt L tid AW AR ad K sp P s Q) : ∀ φ, RegInv ad (Q φ) := by
  induction h with
  | skip hP => exact hP
  | seq _ _ _ ih2 => exact ih2
  | step _ hQ _ _ _ _ => exact hQ
  | shfl _ hQ _ _ _ _ _ => exact hQ
  | done hs => exact fun _ rf rf' hag ⟨hle, hq⟩ => ⟨hle, hs.regInv_post rf rf' hag hq⟩
  | conseq _ hQ _ _ _ _ => exact hQ

/-- Once `K ≤ φ`, any `PrefixStmt` reduces to a standard `SafeStmt`. -/
theorem PrefixStmt.toSafeStmt {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (h : PrefixStmt L tid AW AR ad K sp P s Q) :
    SafeStmt L tid AW AR ad (fun rf => ∃ φ, K ≤ φ ∧ P φ rf) s (fun rf => ∃ φ, K ≤ φ ∧ Q φ rf) := by
  have hReg : ∀ R : Nat → RegFile 𝕜 → Prop, (∀ φ, RegInv ad (R φ)) →
      RegInv ad (fun rf => ∃ φ, K ≤ φ ∧ R φ rf) :=
    fun R hR rf rf' hag ⟨φ, hle, hr⟩ => ⟨φ, hle, hR φ rf rf' hag hr⟩
  induction h with
  | skip hP => exact .skip (hReg _ hP)
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | @step P Q g hP hQ _ _ hcol hstep =>
    refine .instr (hReg P hP) (hReg Q hQ) ?_ (fun hc => by rw [hcol] at hc; cases hc)
    intro M₀ a th th' sh sh' ⟨φ, hle, hp⟩ hmem hinf hex
    obtain ⟨hmem', hinf', hq⟩ := hstep M₀ a φ th th' sh sh' hp hmem hinf hex
    exact ⟨hmem', hinf', fun _ => ⟨φ, hle, hq⟩⟩
  | @shfl P Q g _ _ _ _ _ _ hP hQ _ _ hlt _ _ =>
    exact .conseq (hReg P hP) (hReg Q hQ)
      (fun rf ⟨φ, hle, hp⟩ => absurd (hlt φ rf hp) (Nat.not_lt.mpr hle))
      (.of_false (hReg Q hQ) (.instr g)) (fun _ h => h)
  | @done P Q s hs =>
    exact .conseq (fun rf rf' hag ⟨φ, hle, _, hp⟩ => ⟨φ, hle, hle, hs.regInv_pre rf rf' hag hp⟩)
      (fun rf rf' hag ⟨φ, hle, _, hq⟩ => ⟨φ, hle, hle, hs.regInv_post rf rf' hag hq⟩)
      (fun _ ⟨_, _, _, hp⟩ => hp) hs (fun _ hq => ⟨K, Nat.le_refl K, Nat.le_refl K, hq⟩)
  | conseq hP hQ h1 _ h2 ih =>
    exact .conseq (hReg _ hP) (hReg _ hQ)
      (fun rf ⟨φ, hle, hp⟩ => ⟨φ, hle, h1 φ rf hp⟩) ih
      (fun rf ⟨φ, hle, hq⟩ => ⟨φ, hle, h2 φ rf hq⟩)

theorem PrefixStmt.inv_skip {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop}
    (h : PrefixStmt L tid AW AR ad K sp P .skip Q) :
    ∀ φ rf, φ < K → P φ rf → Q φ rf := by
  generalize hs : Stmt.skip = s at h
  induction h with
  | skip _ => exact fun _ _ _ hp => hp
  | done _ => exact fun _ _ hlt ⟨hle, _⟩ => absurd hlt (Nat.not_lt.mpr hle)
  | conseq _ _ h1 _ h2 ih => exact fun φ rf hlt hp => h2 φ rf (ih hs φ rf hlt (h1 φ rf hp))
  | _ => cases hs

theorem PrefixStmt.inv_seq {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s₁ s₂ : Stmt}
    (h : PrefixStmt L tid AW AR ad K sp P (.seq s₁ s₂) Q) :
    ∃ M, PrefixStmt L tid AW AR ad K sp P s₁ M ∧ PrefixStmt L tid AW AR ad K sp M s₂ Q := by
  generalize hs : Stmt.seq s₁ s₂ = s at h
  induction h with
  | seq h1 h2 _ _ => cases hs; exact ⟨_, h1, h2⟩
  | done hsafe =>
    cases hs
    obtain ⟨M, hm1, hm2⟩ := hsafe.inv_seq
    exact ⟨fun φ rf => K ≤ φ ∧ M rf, .done hm1, .done hm2⟩
  | conseq hP hQ h1 _ h2 ih =>
    obtain ⟨M, hm1, hm2⟩ := ih hs
    exact ⟨M, .conseq hP hm1.regInv_post h1 hm1 (fun _ _ h => h),
      .conseq hm2.regInv_pre hQ (fun _ _ h => h) hm2 h2⟩
  | _ => cases hs

theorem PrefixStmt.not_ite_lt {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {c : Guard} {s₁ s₂ : Stmt}
    (h : PrefixStmt L tid AW AR ad K sp P (.ite c s₁ s₂) Q) :
    ∀ {φ : Nat} {rf : RegFile 𝕜}, φ < K → P φ rf → False := by
  generalize hs : Stmt.ite c s₁ s₂ = s at h
  induction h with
  | done _ => exact fun hlt hP => absurd hlt (Nat.not_lt.mpr hP.1)
  | conseq _ _ h1 _ _ ih => exact fun hlt hP => ih hs hlt (h1 _ _ hP)
  | _ => cases hs

theorem PrefixStmt.not_doWhile_lt {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {b : Stmt} {c : Guard}
    (h : PrefixStmt L tid AW AR ad K sp P (.doWhile b c) Q) :
    ∀ {φ : Nat} {rf : RegFile 𝕜}, φ < K → P φ rf → False := by
  generalize hs : Stmt.doWhile b c = s at h
  induction h with
  | done _ => exact fun hlt hP => absurd hlt (Nat.not_lt.mpr hP.1)
  | conseq _ _ h1 _ _ ih => exact fun hlt hP => ih hs hlt (h1 _ _ hP)
  | _ => cases hs

theorem PrefixStmt.inv_instr_lt {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {g : GInstr}
    (h : PrefixStmt L tid AW AR ad K sp P (.instr g) Q) :
    ∀ {φ : Nat} {rf : RegFile 𝕜}, φ < K → P φ rf →
    (g.guard = none ∧ g.instr ≠ .ret ∧ g.instr.collective? = none ∧
      ∀ (M₀ : Mem 𝕜) (a : Addr) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
        th.regs = rf →
        FrameMemInv M₀ AW a sh.global →
        (∀ x ∈ sh.inflight, AsyncOpAllowed AW AR ad x) →
        execG L tid g th sh = .next th' sh' →
        FrameMemInv M₀ AW a sh'.global ∧
        (∀ x ∈ sh'.inflight, AsyncOpAllowed AW AR ad x) ∧
        Q φ th'.regs) ∨
    (∃ d pr a b c mask,
      g.guard = none ∧ g.instr = .shfl .idx d pr a b c mask ∧
      (∀ (th : Thread 𝕜), th.regs = rf →
        (∀ mv, (th.int? mask).map Int.toNat = some mv → ∀ l < 32, mv.testBit l = true) ∧
        sp φ (th.eval a)) ∧
      (∀ rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = rf.get r) →
        sp φ (rf'.get d) → Q (φ + 1) rf')) := by
  generalize hs : Stmt.instr g = s at h
  induction h with
  | @step _ _ _ _ _ hg hnr hcol hstep =>
    cases hs
    exact fun hlt hP => .inl ⟨hg, hnr, hcol, fun M₀ a th th' sh sh' hr hmem hinf hex =>
      hstep M₀ a _ th th' sh sh' (hr ▸ hP) hmem hinf hex⟩
  | @shfl _ _ _ d pr a b c mask _ _ hg hi _ hsend hrecv =>
    cases hs
    exact fun hlt hP => .inr ⟨d, pr, a, b, c, mask, hg, hi, fun th hr => hsend _ th (hr ▸ hP),
      fun rf' hag hsp => hrecv _ _ rf' hP hag hsp⟩
  | done _ => exact fun hlt hP => absurd hlt (Nat.not_lt.mpr hP.1)
  | conseq _ _ h1 _ h2 ih =>
    intro φ rf hlt hP
    rcases ih hs hlt (h1 φ rf hP) with ⟨hg, hnr, hcol, hstep⟩ | ⟨d, pr, a, b, c, mask, hg, hi, hsend, hrecv⟩
    · exact .inl ⟨hg, hnr, hcol, fun M₀ a th th' sh sh' hr hmem hinf hex =>
        let ⟨hm', hi', hq'⟩ := hstep M₀ a th th' sh sh' hr hmem hinf hex
        ⟨hm', hi', h2 φ _ hq'⟩⟩
    · exact .inr ⟨d, pr, a, b, c, mask, hg, hi, hsend, fun rf' hag hsp => h2 (φ + 1) rf' (hrecv rf' hag hsp)⟩
  | _ => cases hs

/-- Phase-indexed continuation safety: while `φ < K` the thread executes a `PrefixStmt`
straight-line prefix; once `K ≤ φ` it hands off seamlessly to `SafeCont`. -/
def PrefixCont (L : Launch 𝕜) (tid : Nat) (AW AR : Addr → Width → Prop)
    (ad : List (Ty × Nat)) (K : Nat) (sp : Nat → Val 𝕜 → Prop)
    (φ : Nat) (k : List Stmt) (rf : RegFile 𝕜) : Prop :=
  if φ < K then
    match k with
    | [] => False
    | s :: rest =>
      ∃ (P Q : Nat → RegFile 𝕜 → Prop),
        P φ rf ∧ PrefixStmt L tid AW AR ad K sp P s Q ∧
        ∀ φ' rf', Q φ' rf' → PrefixCont L tid AW AR ad K sp φ' rest rf'
  else
    SafeCont L tid AW AR ad k rf

theorem PrefixCont.regInv {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {sp : Nat → Val 𝕜 → Prop}
    {φ : Nat} {k : List Stmt} {rf rf' : RegFile 𝕜}
    (hagree : ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ ad → rf'.get r = rf.get r)
    (hk : PrefixCont L tid AW AR ad K sp φ k rf) :
    PrefixCont L tid AW AR ad K sp φ k rf' := by
  unfold PrefixCont at hk ⊢
  split_ifs at hk ⊢ with hlt
  · cases k with
    | nil => exact hk
    | cons s rest =>
      obtain ⟨P, Q, hP, hs, hcont⟩ := hk
      exact ⟨P, Q, hs.regInv_pre φ rf rf' hagree hP, hs, hcont⟩
  · exact hk.regInv hagree

/-- Helper: single-thread `SCTAStep.thread` step preserves `SafeCont` for the stepping thread
without requiring `SafeCont` on other threads. -/
private theorem sctaStep_thread_safeCont {n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)} {a : Addr}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    {s : SCTAConfig 𝕜 n} {i : Fin n} {t' : SThread 𝕜} {sh' : CTAShared 𝕜}
    (hstep : s.step? L i = some (.next t' sh'))
    (hmem : FrameMemInv M₀ AW a s.sh.global)
    (hinf : ∀ op ∈ s.sh.inflight, AsyncOpAllowed AW AR ad op)
    (hci : SafeCont L i.val AW AR ad (s.threads i).cont (s.threads i).th.regs) :
    FrameMemInv M₀ AW a sh'.global ∧
    (∀ op ∈ sh'.inflight, AsyncOpAllowed AW AR ad op) ∧
    (t'.th.status ≠ .exited → SafeCont L i.val AW AR ad t'.cont t'.th.regs) := by
  unfold SCTAConfig.step? at hstep
  split_ifs at hstep with hrun
  cases hc : (s.threads i).cont with
  | nil => simp [sexec, hc] at hstep
  | cons st k =>
    rw [hc] at hci
    obtain ⟨P, Q, hP, hst, hk⟩ := hci
    unfold sexec at hstep; rw [hc] at hstep; dsimp only at hstep
    cases st with
    | skip =>
      simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      exact ⟨hmem, hinf, fun _ => hk _ (hst.inv_skip _ hP)⟩
    | seq s₁ s₂ =>
      simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      obtain ⟨M, hs1, hs2⟩ := hst.inv_seq
      exact ⟨hmem, hinf, fun _ => ⟨P, M, hP, hs1, fun rf' hM => ⟨M, Q, hM, hs2, hk⟩⟩⟩
    | ite cond s₁ s₂ =>
      simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      obtain ⟨ht, hf⟩ := hst.inv_ite hb32
      refine ⟨hmem, hinf, fun _ => ?_⟩
      cases hcond : cond.holds (s.threads i).th.regs with
      | true => simp only [hcond, ↓reduceIte]; exact ⟨_, Q, ⟨hP, hcond⟩, ht, hk⟩
      | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, Q, ⟨hP, hcond⟩, hf, hk⟩
    | doWhile b cond =>
      simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      obtain ⟨M, hb, hite⟩ := hst.inv_doWhile hb32
      exact ⟨hmem, hinf, fun _ => ⟨P, M, hP, hb, fun rf' hM => ⟨M, Q, hM, hite, hk⟩⟩⟩
    | instr g =>
      cases hi : g.instr with
      | bra _ => simp [hi] at hstep
      | _ =>
        cases hex : execG L i.val g (s.threads i).th s.sh with
        | block | wrong _ => simp [hi, hex] at hstep
        | next th1 sh1 =>
          have hstep' : (match g.instr with
              | .bra _ => some (SOutcome.wrong "bra in structured code")
              | _ => match execG L i.val g (s.threads i).th s.sh with
                | .next th sh' => some (SOutcome.next { th := th, cont := k } sh')
                | .block => none
                | .wrong w => some (SOutcome.wrong w)) = some (SOutcome.next t' sh') := hstep
          rw [hi] at hstep'
          have hstep'' : some (SOutcome.next { th := th1, cont := k } sh1) = some (SOutcome.next t' sh') := by
            simpa [hi, hex] using hstep'
          injection hstep'' with ho; injection ho with ht1 hsh1; subst ht1; subst hsh1
          obtain ⟨hseq, _⟩ := hst.inv_instr
          obtain ⟨hmem', hinf', hq'⟩ := hseq M₀ a (s.threads i).th th1 s.sh sh1 hP hmem hinf hex
          exact ⟨hmem', hinf', fun hne => hk _ (hq' hne)⟩

/-- One `SCTAStep` preserves `FrameMemInv`, `AsyncOpAllowed`, the warp-lockstep phase map
`phase : Fin n → Nat`, `noExit` (`status = .exited → K ≤ phase i`), and `PrefixCont`. -/
theorem sctaStep_preserves_prefix {n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)} {a : Addr}
    {K : Nat} {shflPred : Nat → Nat → Val 𝕜 → Prop}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    {s s' : SCTAConfig 𝕜 n} (hstep : SCTAStep L s s')
    (phase : Fin n → Nat)
    (hmem : FrameMemInv M₀ AW a s.sh.global)
    (hinf : ∀ op ∈ s.sh.inflight, AsyncOpAllowed AW AR ad op)
    (hlock : ∀ i j : Fin n, i.val / 32 = j.val / 32 → (phase i < K ∨ phase j < K) → phase i = phase j)
    (hnoex : ∀ i : Fin n, (s.threads i).th.status = .exited → K ≤ phase i)
    (hth : ∀ i : Fin n, (s.threads i).th.status ≠ .exited →
      PrefixCont L i.val AW AR ad K (shflPred (i.val / 32)) (phase i) (s.threads i).cont (s.threads i).th.regs) :
    ∃ phase' : Fin n → Nat,
      FrameMemInv M₀ AW a s'.sh.global ∧
      (∀ op ∈ s'.sh.inflight, AsyncOpAllowed AW AR ad op) ∧
      (∀ i j : Fin n, i.val / 32 = j.val / 32 → (phase' i < K ∨ phase' j < K) → phase' i = phase' j) ∧
      (∀ i : Fin n, (s'.threads i).th.status = .exited → K ≤ phase' i) ∧
      (∀ i : Fin n, (s'.threads i).th.status ≠ .exited →
        PrefixCont L i.val AW AR ad K (shflPred (i.val / 32)) (phase' i) (s'.threads i).cont (s'.threads i).th.regs) := by
  cases hstep with
  | thread hstep =>
    rename_i i t' sh'
    by_cases hlt : phase i < K
    · -- Thread `i` is inside the straight-line prefix (`phase i < K`): `phase` is unchanged.
      unfold SCTAConfig.step? at hstep
      split_ifs at hstep with hrun
      have hne : (s.threads i).th.status ≠ .exited := by rw [hrun]; decide
      have hci := hth i hne
      unfold PrefixCont at hci; rw [if_pos hlt] at hci
      cases hc : (s.threads i).cont with
      | nil => rw [hc] at hci; exact False.elim hci
      | cons st k =>
        rw [hc] at hci
        obtain ⟨P, Q, hP, hst, hk⟩ := hci
        unfold sexec at hstep; rw [hc] at hstep; dsimp only at hstep
        cases st with
        | skip =>
          simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
          · intro j hj; by_cases hji : j = i
            · subst hji; simp only [upd, ↓reduceIte] at hj; exact absurd hj hne
            · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
          · intro j hj; by_cases hji : j = i
            · subst hji; simp only [upd, ↓reduceIte]; exact hk _ _ (hst.inv_skip _ _ hlt hP)
            · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
        | seq s₁ s₂ =>
          simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          obtain ⟨M, hs1, hs2⟩ := hst.inv_seq
          refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
          · intro j hj; by_cases hji : j = i
            · subst hji; simp only [upd, ↓reduceIte] at hj; exact absurd hj hne
            · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
          · intro j hj; by_cases hji : j = i
            · subst hji; simp only [upd, ↓reduceIte]
              simp only [PrefixCont, hlt, ↓reduceIte]
              refine ⟨P, M, hP, hs1, fun φ' rf' hM => ?_⟩
              by_cases hlt' : φ' < K
              · unfold PrefixCont; rw [if_pos hlt']
                exact ⟨M, Q, hM, hs2, fun φ'' rf'' hQ => by have h := hk φ'' rf'' hQ; unfold PrefixCont at h; exact h⟩
              · unfold PrefixCont; rw [if_neg hlt']
                have hge' : K ≤ φ' := Nat.le_of_not_lt hlt'
                refine ⟨fun rf => ∃ φ, K ≤ φ ∧ M φ rf, fun rf => ∃ φ, K ≤ φ ∧ Q φ rf,
                  ⟨φ', hge', hM⟩, hs2.toSafeStmt, fun rf'' ⟨φ'', hge'', hQ⟩ => ?_⟩
                have hk' := hk φ'' rf'' hQ
                unfold PrefixCont at hk'; rw [if_neg (Nat.not_lt.mpr hge'')] at hk'
                exact hk'
            · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
        | ite _ _ _ => exact False.elim (hst.not_ite_lt hlt hP)
        | doWhile _ _ => exact False.elim (hst.not_doWhile_lt hlt hP)
        | instr g =>
          rcases hst.inv_instr_lt hlt hP with ⟨hg, hnr, _, hstep_ok⟩ | ⟨_, _, _, _, _, _, hg, hsh, _, _⟩
          · cases hi : g.instr with
            | bra _ => simp [hi] at hstep
            | _ =>
              cases hex : execG L i.val g (s.threads i).th s.sh with
              | block | wrong _ => simp [hi, hex] at hstep
              | next th1 sh1 =>
                have hstep' : (match g.instr with
                    | .bra _ => some (SOutcome.wrong "bra in structured code")
                    | _ => match execG L i.val g (s.threads i).th s.sh with
                      | .next th sh' => some (SOutcome.next { th := th, cont := k } sh')
                      | .block => none
                      | .wrong w => some (SOutcome.wrong w)) = some (SOutcome.next t' sh') := hstep
                rw [hi] at hstep'
                have hstep'' : some (SOutcome.next { th := th1, cont := k } sh1) = some (SOutcome.next t' sh') := by
                  simpa [hi, hex] using hstep'
                injection hstep'' with ho; injection ho with ht1 hsh1; subst ht1; subst hsh1
                have hst1 : th1.status = (s.threads i).th.status :=
                  execG_status_eq (fun _ _ he => exec_status_eq_of_ne_ret hnr he) hex
                have hne1 : th1.status ≠ .exited := hst1 ▸ hne
                obtain ⟨hmem', hinf', hq'⟩ := hstep_ok M₀ a (s.threads i).th th1 s.sh sh1 rfl hmem hinf hex
                refine ⟨phase, hmem', hinf', hlock, ?_, ?_⟩
                · intro j hj; by_cases hji : j = i
                  · subst hji; simp only [upd, ↓reduceIte] at hj; exact absurd hj hne1
                  · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
                · intro j hj; by_cases hji : j = i
                  · subst hji; simp only [upd, ↓reduceIte]; exact hk _ _ hq'
                  · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
          · -- `g.instr = .shfl .idx ...` with `g.guard = none` never returns `.next` in `execG`!
            dsimp only at hstep; rw [hsh] at hstep
            have hno_next : ∀ th1 sh1, execG L i.val g (s.threads i).th s.sh ≠ .next th1 sh1 := by
              intro th1 sh1 hex
              unfold execG at hex; rw [hg] at hex; dsimp only at hex
              unfold execAccess at hex
              obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
              obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
              split_ifs at hex
              rw [hsh] at hex
              cases h0 : exec L i.val (.shfl .idx _ _ _ _ _ _) (s.threads i).th s.sh with
              | wrong _ | block => rw [h0] at hex; cases hex
              | next _ _ =>
                unfold exec at h0; obtain ⟨_, _, h0⟩ := withInt_next h0; split_ifs at h0 <;> cases h0
            cases hex : execG L i.val g (s.threads i).th s.sh with
            | block | wrong _ => simp [hex] at hstep
            | next th1 sh1 => exact False.elim (hno_next th1 sh1 hex)
    · -- Thread `i` is post-prefix (`K ≤ phase i`): delegate directly to `sctaStep_thread_safeCont`.
      have hge : K ≤ phase i := Nat.le_of_not_lt hlt
      have hne : (s.threads i).th.status ≠ .exited := by
        unfold SCTAConfig.step? at hstep; split_ifs at hstep with hrun; rw [hrun]; decide
      have hci := hth i hne
      unfold PrefixCont at hci; rw [if_neg hlt] at hci
      obtain ⟨hmem', hinf', hsc'⟩ := sctaStep_thread_safeCont hb32 hstep hmem hinf hci
      refine ⟨phase, hmem', hinf', hlock, ?_, ?_⟩
      · intro j hj; by_cases hji : j = i
        · subst hji; exact hge
        · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
      · intro j hj; by_cases hji : j = i
        · subst hji; simp only [upd, ↓reduceIte] at hj ⊢
          unfold PrefixCont; rw [if_neg hlt]; exact hsc' hj
        · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
  | barFire hbar =>
    refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
    · intro j hj
      simp only [SCTAConfig.releaseBar, SCTAConfig.setStatus] at hj
      split_ifs at hj with hcond
      exact hnoex j hj
    · intro j hj
      simp only [SCTAConfig.releaseBar, SCTAConfig.setStatus] at hj ⊢
      split_ifs at hj ⊢ with hcond
      · exact hth j (by rw [hcond.1]; intro h; cases h)
      · exact hth j hj
  | clusterFire _ =>
    exact ⟨phase, hmem, hinf, hlock, hnoex, hth⟩
  | @asyncComplete j op rs sh' hget _ hperf =>
    have hop : AsyncOpAllowed AW AR ad op := hinf op (List.mem_of_getElem? hget)
    have hinf_er : ∀ x ∈ ({ s.sh with inflight := s.sh.inflight.eraseIdx j } : CTAShared 𝕜).inflight,
        AsyncOpAllowed AW AR ad x :=
      fun x hx => hinf x (List.mem_of_mem_eraseIdx hx)
    obtain ⟨hmem', hinf', hregs⟩ :=
      performAsync_frame (sh := { s.sh with inflight := s.sh.inflight.eraseIdx j }) hop hmem hinf_er hperf
    refine ⟨phase, hmem', hinf', hlock, ?_, ?_⟩
    · intro i hi
      simp only [SCTAConfig.setRegs] at hi
      cases hl : rs.lookup i.val <;> (rw [hl] at hi; exact hnoex i hi)
    · intro i hi
      simp only [SCTAConfig.setRegs] at hi ⊢
      cases hl : rs.lookup i.val with
      | none => rw [hl] at hi; dsimp only at hi ⊢; exact hth i hi
      | some rf' =>
        rw [hl] at hi; dsimp only at hi ⊢
        obtain ⟨rf, hrf, hagree⟩ := hregs i.val rf' hl
        simp only [SCTAConfig.regs?, i.isLt, ↓reduceDIte, Option.some.injEq] at hrf
        subst hrf
        exact (hth i hi).regInv hagree
  | @warp t₀ ws ths sh' hgrp _ hwp =>
    have hwait := group_mem_waiting hgrp
    have hsame := group_mem_sameWarp hgrp
    by_cases hpreWarp : ∃ i₀ : Fin n, i₀.val / 32 = t₀ / 32 ∧ phase i₀ < K
    · -- Warp `t₀ / 32` is in the prefix (`φ < K`): all 32 lanes advance `φ → φ + 1` in lockstep!
      obtain ⟨i₀, hi₀w, hφlt⟩ := hpreWarp
      set φ := phase i₀
      have hall_phase : ∀ j : Fin n, j.val / 32 = t₀ / 32 → phase j = φ := fun j hjw =>
        hlock j i₀ (hjw.trans hi₀w.symm) (Or.inr hφlt)
      have hall_noex : ∀ j : Fin n, j.val / 32 = t₀ / 32 → (s.threads j).th.status ≠ .exited :=
        fun j hjw hex => absurd (hall_phase j hjw ▸ hφlt) (Nat.not_lt.mpr (hnoex j hex))
      -- Helper extracting the `.shfl .idx` contract for any waiting lane in warp `t₀ / 32`.
      have hlane_shfl : ∀ (t : Nat) (w : Waiting 𝕜), s.laneState t = .waiting w → t / 32 = t₀ / 32 →
          ∃ (ht : t < n) (g : GInstr) (k : List Stmt) (P Q : Nat → RegFile 𝕜 → Prop)
            (d : Reg B32) (pr : Option (Reg .pred)) (a b c mask : Operand B32),
            (s.threads ⟨t, ht⟩).th = w.th ∧
            (s.threads ⟨t, ht⟩).th.status ≠ .exited ∧
            (s.threads ⟨t, ht⟩).cont = .instr g :: k ∧
            g.instr = w.instr ∧
            g.instr = .shfl .idx d pr a b c mask ∧
            (∀ mv, (w.th.int? mask).map Int.toNat = some mv → ∀ l < 32, mv.testBit l = true) ∧
            shflPred (t₀ / 32) φ (w.th.eval a) ∧
            (∀ rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = w.th.regs.get r) →
              shflPred (t₀ / 32) φ (rf'.get d) → Q (φ + 1) rf') ∧
            (∀ φ' rf', Q φ' rf' → PrefixCont L t AW AR ad K (shflPred (t / 32)) φ' k rf') := by
        intro t w hls htw
        simp only [SCTAConfig.laneState] at hls
        split_ifs at hls with hlt hex
        cases hc : (s.threads ⟨t, hlt⟩).cont with
        | nil => rw [hc] at hls; cases hls
        | cons st k =>
          rw [hc] at hls
          cases st with
          | instr g =>
            dsimp only at hls; split_ifs at hls with hg
            injection hls with hw
            have hne : (s.threads ⟨t, hlt⟩).th.status ≠ .exited := by rw [hg.1]; decide
            have hph : phase ⟨t, hlt⟩ = φ := hall_phase ⟨t, hlt⟩ htw
            have hci := hth ⟨t, hlt⟩ hne
            rw [hph, hc] at hci
            simp only [PrefixCont, hφlt, ↓reduceIte] at hci
            obtain ⟨P, Q, hP, hst, hk⟩ := hci
            rcases hst.inv_instr_lt hφlt hP with ⟨_, _, hcol, _⟩ | ⟨d, pr, a, b, c, mask, _, hsh, hsend, hrecv⟩
            · have hc2 := hg.2.1; rw [hcol] at hc2; cases hc2
            · have hth_w : (s.threads ⟨t, hlt⟩).th = w.th := congrArg Waiting.th hw
              have hgi_w : g.instr = w.instr := congrArg Waiting.instr hw
              have ⟨hmk, hsp⟩ := hsend w.th (congrArg Thread.regs hth_w.symm)
              rw [htw] at hsp
              exact ⟨hlt, g, k, P, Q, d, pr, a, b, c, mask, hth_w, hne, hc, hgi_w,
                hsh, hmk, hsp,
                fun rf' hag hsp' => hrecv rf' (by rw [hth_w]; exact hag) (by rw [htw]; exact hsp'),
                hk⟩
          | _ => cases hls
      -- `t₀` must be waiting at a full-mask `.shfl .idx`.
      have ht0_wait : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
        unfold group at hgrp
        cases hl0 : s.laneState t₀ with
        | absent | exited | busy => simp [hl0, pure, Except.pure] at hgrp
        | waiting w₀ => exact ⟨w₀, rfl⟩
      obtain ⟨w₀, hlt0⟩ := ht0_wait
      obtain ⟨ht0, g0, k0, P0, Q0, d0, pr0, a0, b0, c0, mask0, _, _, _, hgi0, hsh0, hmk0, _, _, _⟩ :=
        hlane_shfl t₀ w₀ hlt0 rfl
      have hw0_sh : w₀.instr = .shfl .idx d0 pr0 a0 b0 c0 mask0 := hgi0 ▸ hsh0
      have hw0_mask : ∃ m, w₀.mask = some m ∧ ∀ l < 32, m.testBit l = true := by
        have hcol0 : w₀.instr.collective? = some false := by rw [hw0_sh]; rfl
        unfold group at hgrp; rw [hlt0] at hgrp; dsimp only at hgrp; rw [hcol0] at hgrp
        cases hm : w₀.mask with
        | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hgrp
        | some m =>
          refine ⟨m, rfl, hmk0 m ?_⟩
          simpa [Waiting.mask, hw0_sh] using hm
      obtain ⟨m, hm0, hfull⟩ := hw0_mask
      have hnoex_ls : ∀ l < 32, s.laneState (t₀ / 32 * 32 + l) ≠ .exited := by
        intro l hl heq
        simp only [SCTAConfig.laneState] at heq
        split_ifs at heq with hlt_n hex_n
        · have hw_l : (⟨t₀ / 32 * 32 + l, hlt_n⟩ : Fin n).val / 32 = t₀ / 32 := by dsimp only; omega
          rcases hex_n with hex_st | hex_emp
          · exact hall_noex ⟨t₀ / 32 * 32 + l, hlt_n⟩ hw_l hex_st
          · have hci_l := hth ⟨t₀ / 32 * 32 + l, hlt_n⟩ (hall_noex _ hw_l)
            rw [hall_phase _ hw_l] at hci_l
            unfold PrefixCont at hci_l; rw [if_pos hφlt] at hci_l
            cases hc_l : (s.threads ⟨t₀ / 32 * 32 + l, hlt_n⟩).cont with
            | nil => rw [hc_l] at hci_l; exact hci_l
            | cons _ _ => simp [hc_l] at hex_emp
        · cases hc_l : (s.threads ⟨t₀ / 32 * 32 + l, hlt_n⟩).cont with
          | nil => rw [hc_l] at heq; cases heq
          | cons st_l _ => rw [hc_l] at heq; cases st_l <;> (try cases heq); dsimp only at heq; split_ifs at heq <;> cases heq
      -- Every lane `l < 32` of warp `t₀ / 32` is in `ws`!
      have hall_in_ws := group_shfl_fullMask hgrp hlt0 hw0_sh hm0 hfull hnoex_ls
      -- Since `ws` is nonempty (`l = 0`), its head `(t1, w1)` is in warp `t₀ / 32`, hence a `.shfl .idx`!
      cases hhd : ws.head? with
      | none =>
        have hnil : ws = [] := List.head?_eq_none_iff.mp hhd
        obtain ⟨w, hw⟩ := hall_in_ws 0 (by decide)
        rw [hnil] at hw; cases hw
      | some p1 =>
        rcases p1 with ⟨t1, w1⟩
        have hp1_mem : (t1, w1) ∈ ws := List.mem_of_head? hhd
        obtain ⟨_, _, _, _, _, d1, pr1, a1, b1, c1, mask1, _, _, _, hgi1, hsh1, _, _, _, _⟩ :=
          hlane_shfl t1 w1 (hwait _ hp1_mem) (hsame _ hp1_mem)
        have hw1_sh : w1.instr = .shfl .idx d1 pr1 a1 b1 c1 mask1 := hgi1 ▸ hsh1
        obtain ⟨hgl, hinf_eq, hall_ths, hreg_sh⟩ := execWarp_shfl_frame hhd hw1_sh hwp
        -- Define updated lockstep phase: warp `t₀ / 32` advances `φ → φ + 1`, all other warps unchanged.
        let phase' : Fin n → Nat := fun j => if j.val / 32 = t₀ / 32 then φ + 1 else phase j
        refine ⟨phase', hgl ▸ hmem, hinf_eq ▸ hinf, ?_, ?_, ?_⟩
        · -- `lockstep`
          intro i j hij hlt_or
          dsimp only [phase'] at hlt_or ⊢
          by_cases hw : i.val / 32 = t₀ / 32
          · have hjw : j.val / 32 = t₀ / 32 := hij.symm.trans hw
            simp [hw, hjw]
          · have hjw : j.val / 32 ≠ t₀ / 32 := fun h => hw (hij.trans h)
            simp only [hw, hjw, ↓reduceIte] at hlt_or ⊢
            exact hlock i j hij hlt_or
        · -- `noExit`
          intro j hj
          dsimp only [phase']
          by_cases hjw : j.val / 32 = t₀ / 32
          · -- Lane `j` is in `ws`, hence updated by `ths` with `th'.status = w.th.status ≠ .exited`!
            obtain ⟨w, hw⟩ := hall_in_ws (j.val % 32) (Nat.mod_lt _ (by decide))
            have hjeq : t₀ / 32 * 32 + j.val % 32 = j.val := by omega
            rw [hjeq] at hw
            obtain ⟨th', hl⟩ := hall_ths (j.val, w) hw
            simp only [hl] at hj
            obtain ⟨w', hw', hst', _, _⟩ := hreg_sh j.val th' hl
            obtain ⟨htj', _, _, _, _, _, _, _, _, _, _, hth_eq', hne', _, _, _, _, _, _, _⟩ :=
              hlane_shfl j.val w' (hwait _ hw') (hsame _ hw')
            have hst_ex : w'.th.status = .exited := hst'.symm.trans hj
            rw [← hth_eq'] at hst_ex
            exact absurd hst_ex hne'
          · -- Lane `j` is NOT in warp `t₀ / 32`, hence NOT in `ws`, hence `ths.lookup j.val = none`.
            have hnone : ths.lookup j.val = none := by
              cases hl : ths.lookup j.val with
              | none => rfl
              | some th' =>
                obtain ⟨w, hw, _, _, _⟩ := hreg_sh j.val th' hl
                exact absurd (hsame (j.val, w) hw) hjw
            simp only [hnone, hjw, ↓reduceIte] at hj ⊢
            exact hnoex j hj
        · -- `threads`
          intro j hj
          dsimp only [phase']
          by_cases hjw : j.val / 32 = t₀ / 32
          · simp only [hjw, ↓reduceIte]
            obtain ⟨w, hw⟩ := hall_in_ws (j.val % 32) (Nat.mod_lt _ (by decide))
            have hjeq : t₀ / 32 * 32 + j.val % 32 = j.val := by omega
            rw [hjeq] at hw
            obtain ⟨th', hl⟩ := hall_ths (j.val, w) hw
            simp only [hl] at hj ⊢
            obtain ⟨w', hw', _, hagree, hsh_val⟩ := hreg_sh j.val th' hl
            obtain ⟨htj, gj, kj, Pj, Qj, dj, prj, aj, bj, cj, maskj, _, _, hcj, hgij, hshj, _, _, hrecvj, hkj⟩ :=
              hlane_shfl j.val w' (hwait _ hw') (hsame _ hw')
            have hfin : (⟨j.val, htj⟩ : Fin n) = j := Fin.ext rfl
            rw [hfin] at hcj
            rw [hcj]; dsimp only [List.tail_cons, Thread.next]
            have hwj_sh : w'.instr = .shfl .idx dj prj aj bj cj maskj := hgij ▸ hshj
            obtain ⟨t', w'', m', d', p', a', b', c', mk', htw'', hw''_sh, hget_d⟩ :=
              hsh_val .idx dj prj aj bj cj maskj hwj_sh
            obtain ⟨_, _, _, _, _, d2, pr2, a2, b2, c2, mask2, _, _, _, hgi2, hsh2, _, hsp2, _, _⟩ :=
              hlane_shfl t' w'' (hwait _ htw'') (hsame _ htw'')
            have ha_eq : a' = a2 := by
              have h1 := hgi2 ▸ hsh2
              rw [hw''_sh] at h1
              injection h1
            have hsp_d : shflPred (t₀ / 32) φ (th'.regs.get dj) := by
              rw [hget_d, ha_eq]; exact hsp2
            have hres := hkj (φ + 1) th'.regs (hrecvj th'.regs (hgij ▸ hagree) hsp_d)
            rwa [hjw] at hres
          · have hnone : ths.lookup j.val = none := by
              cases hl : ths.lookup j.val with
              | none => rfl
              | some th' =>
                obtain ⟨w, hw, _, _, _⟩ := hreg_sh j.val th' hl
                exact absurd (hsame (j.val, w) hw) hjw
            simp only [hnone, hjw, ↓reduceIte] at hj ⊢
            exact hth j hj
    · -- Warp `t₀ / 32` is post-prefix (`K ≤ phase i` for all lanes in warp `t₀ / 32`): unchanged `phase`!
      have hge_warp : ∀ i : Fin n, i.val / 32 = t₀ / 32 → K ≤ phase i := by
        intro i hiw; exact Nat.le_of_not_lt fun hlt => hpreWarp ⟨i, hiw, hlt⟩
      have hlane : ∀ p ∈ ws, ∃ (ht : p.1 < n) (g : GInstr) (k : List Stmt) (P Q : RegFile 𝕜 → Prop),
          (s.threads ⟨p.1, ht⟩).th = p.2.th ∧
          (s.threads ⟨p.1, ht⟩).cont = .instr g :: k ∧
          g.instr = p.2.instr ∧ g.instr.collective?.isSome = true ∧
          P p.2.th.regs ∧ SafeStmt L p.1 AW AR ad P (.instr g) Q ∧
          ∀ rf', Q rf' → SafeCont L p.1 AW AR ad k rf' := by
        intro p hp
        have hls := hwait p hp
        simp only [SCTAConfig.laneState] at hls
        split_ifs at hls with hlt hex
        cases hc : (s.threads ⟨p.1, hlt⟩).cont with
        | nil => rw [hc] at hls; cases hls
        | cons st k =>
          rw [hc] at hls
          cases st with
          | instr g =>
            dsimp only at hls; split_ifs at hls with hg
            injection hls with hw
            have hne : (s.threads ⟨p.1, hlt⟩).th.status ≠ .exited := by rw [hg.1]; decide
            have hge := hge_warp ⟨p.1, hlt⟩ (hsame p hp)
            have hci := hth ⟨p.1, hlt⟩ hne
            simp only [PrefixCont, Nat.not_lt.mpr hge, ↓reduceIte, hc] at hci
            obtain ⟨P, Q, hP, hst, hk⟩ := hci
            exact ⟨hlt, g, k, P, Q, by rw [← hw], hc, by rw [← hw], hg.2.1, by rw [← hw]; exact hP, hst, hk⟩
          | _ => cases hls
      have hasync : ∀ p ∈ ws, match p.2.instr with
          | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
          | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
          | _ => True := by
        intro p hp
        obtain ⟨_, g, _, _, _, _, _, hgi, hcol, hP, hst, _⟩ := hlane p hp
        rw [← hgi]
        exact (hst.inv_instr.2 hcol).2 p.2.th.regs hP
      obtain ⟨hgl, hinf', hreg⟩ := execWarp_frame hinf hasync hwp
      refine ⟨phase, hgl ▸ hmem, hinf', hlock, ?_, ?_⟩
      · intro i hi
        simp only at hi
        cases hl : ths.lookup i.val with
        | none => rw [hl] at hi; exact hnoex i hi
        | some th' =>
          obtain ⟨w, hw, _⟩ := hreg i.val th' hl
          exact hge_warp i (hsame (i.val, w) hw)
      · intro i hi
        simp only at hi ⊢
        cases hl : ths.lookup i.val with
        | none => rw [hl] at hi; dsimp only at hi ⊢; exact hth i hi
        | some th' =>
          rw [hl] at hi; dsimp only at hi ⊢
          obtain ⟨w, hw, hagree⟩ := hreg i.val th' hl
          obtain ⟨ht, g, k, P, Q, _, hc, hgi, hcol, hP, hst, hk⟩ := hlane (i.val, w) hw
          have hfin : (⟨i.val, ht⟩ : Fin n) = i := Fin.ext rfl
          rw [hfin] at hc
          rw [hc]; dsimp only [List.tail_cons]
          have hge := hge_warp i (hsame (i.val, w) hw)
          unfold PrefixCont; rw [if_neg (Nat.not_lt.mpr hge)]
          exact hk th'.regs ((hst.inv_instr.2 hcol).1 w.th.regs th'.regs hP (hgi ▸ hagree))
  | @pairEarly t₀ ws sh' hgrp hpe =>
    have hwait := group_mem_waiting hgrp
    have hsame := group_mem_sameWarp hgrp
    obtain ⟨hgl, hinf'⟩ := pairEarly_frame hpe
    -- `pairEarly` requires `pairAt ws = true`, so its head is `tcAlloc`/`tcDealloc`/`tcRelinquish`,
    -- which is impossible if warp `t₀ / 32` is still in the prefix (`< K`)!
    have hge_warp : ∀ i : Fin n, i.val / 32 = t₀ / 32 → K ≤ phase i := by
      intro i hiw
      refine Nat.le_of_not_lt fun hlt => ?_
      unfold Semantics.pairEarly at hpe
      cases hhd : ws.head? with
      | none => simp [hhd] at hpe
      | some p0 =>
        rw [hhd] at hpe
        simp only [bind, Option.bind_eq_some_iff, _root_.guard, Option.pure_def] at hpe
        rcases hpe with ⟨_, hpa, _⟩
        have hpat : Semantics.pairAt ws = true := by
          cases hpa_b : Semantics.pairAt ws with
          | true => rfl
          | false => simp [hpa_b] at hpa
        have hp0mem := List.mem_of_head? hhd
        have hls := hwait p0 hp0mem
        simp only [SCTAConfig.laneState] at hls
        split_ifs at hls with hlt0 _
        cases hc : (s.threads ⟨p0.1, hlt0⟩).cont with
        | nil => rw [hc] at hls; cases hls
        | cons st k =>
          rw [hc] at hls
          cases st with
          | instr g =>
            dsimp only at hls; split_ifs at hls with hg
            injection hls with hw
            have hne : (s.threads ⟨p0.1, hlt0⟩).th.status ≠ .exited := by rw [hg.1]; decide
            have hph : phase ⟨p0.1, hlt0⟩ = phase i := hlock ⟨p0.1, hlt0⟩ i ((hsame p0 hp0mem).trans hiw.symm) (Or.inr hlt)
            have hci := hth ⟨p0.1, hlt0⟩ hne
            rw [hph, hc] at hci
            unfold PrefixCont at hci; rw [if_pos hlt] at hci
            obtain ⟨P, Q, hP, hst, _⟩ := hci
            rcases hst.inv_instr_lt hlt hP with ⟨_, _, hcol, _⟩ | ⟨_, _, _, _, _, _, _, hsh, _, _⟩
            · have hc2 := hg.2.1; rw [hcol] at hc2; cases hc2
            · unfold Semantics.pairAt at hpat; rw [hhd] at hpat
              have hp0i : p0.2.instr = .shfl .idx _ _ _ _ _ _ := (congrArg Waiting.instr hw).symm.trans hsh
              rcases p0 with ⟨_, w0p⟩
              dsimp only at hpat hp0i
              rw [hp0i] at hpat; simp at hpat
          | _ => cases hls
    refine ⟨phase, hgl ▸ hmem, hinf' ▸ hinf, hlock, ?_, ?_⟩
    · intro i hi
      simp only at hi
      by_cases hany : ws.any (·.1 = i.val)
      · obtain ⟨p, hpmem, hpi⟩ := List.any_eq_true.mp hany
        have hpeq : p.1 = i.val := of_decide_eq_true hpi
        exact hge_warp i (hpeq ▸ hsame p hpmem)
      · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hi
        exact hnoex i hi
    · intro i hi
      simp only at hi ⊢
      by_cases hany : ws.any (·.1 = i.val)
      · simp only [hany, ↓reduceIte] at hi ⊢
        obtain ⟨p, hpmem, hpi⟩ := List.any_eq_true.mp hany
        have hpeq : p.1 = i.val := of_decide_eq_true hpi
        have hls := hwait p hpmem
        rw [hpeq] at hls
        simp only [SCTAConfig.laneState] at hls
        split_ifs at hls with hlt hex
        cases hc : (s.threads ⟨i.val, hlt⟩).cont with
        | nil => rw [hc] at hls; cases hls
        | cons st k =>
          rw [hc] at hls
          cases st with
          | instr g =>
            dsimp only at hls; split_ifs at hls with hg
            have hfin : (⟨i.val, hlt⟩ : Fin n) = i := Fin.ext rfl
            rw [hfin] at hc hg
            have hne : (s.threads i).th.status ≠ .exited := by rw [hg.1]; decide
            have hge := hge_warp i (hpeq ▸ hsame p hpmem)
            have hci := hth i hne
            unfold PrefixCont at hci ⊢
            rw [if_neg (Nat.not_lt.mpr hge)] at hci ⊢
            rw [hc] at hci
            dsimp only [List.tail_cons, Thread.next]
            obtain ⟨P, Q, hP, hst, hk⟩ := hci
            exact hk _ ((hst.inv_instr.2 hg.2.1).1 _ _ hP fun _ _ _ => rfl)
          | _ => cases hls
      · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        exact hth i hi

/-- Grid-level invariant with per-CTA warp-lockstep phase tracking for straight-line prefix
`shfl.sync.idx` preservation. -/
structure GridPrefixInv {m n : Nat} (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (AW AR : Addr → Width → Prop) (ad : List (Ty × Nat))
    (K : Nat) (shflPred : Fin m → Nat → Nat → Val 𝕜 → Prop)
    (a : Addr) (phase : Fin m → Fin n → Nat) (g : SGridConfig 𝕜 m n) : Prop where
  mem : FrameMemInv M₀ AW a g.global
  inflight : ∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR ad op
  lockstep : ∀ (c : Fin m) (i j : Fin n),
    i.val / 32 = j.val / 32 → (phase c i < K ∨ phase c j < K) → phase c i = phase c j
  noExit : ∀ (c : Fin m) (i : Fin n), ((g.ctas c).threads i).th.status = .exited → K ≤ phase c i
  threads : ∀ (c : Fin m) (i : Fin n),
    ((g.ctas c).threads i).th.status ≠ .exited →
    PrefixCont (L.cta c.val) i.val AW AR ad K (shflPred c (i.val / 32))
      (phase c i) ((g.ctas c).threads i).cont ((g.ctas c).threads i).th.regs

/-- Grid-level concrete operational soundness for `PrefixStmt` over `SGridStep*`. -/
theorem sgrid_prefix_and_frame_sound {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)} {a : Addr}
    {K : Nat} {shflPred : Fin m → Nat → Nat → Val 𝕜 → Prop}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (hM0 : FrameMemInv M₀ AW a M₀)
    (hsafe : ∀ (c : Fin m) (i : Fin n),
      PrefixStmt (L.cta c.val) i.val AW AR ad K (shflPred c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => K ≤ φ)) :
    ∀ g, Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g →
      ∃ phase, GridPrefixInv L M₀ AW AR ad K shflPred a phase g := by
  intro g hreach
  induction hreach with
  | refl =>
    refine ⟨fun _ _ => 0, hM0,
      fun c op hop => by simp [SGridConfig.init, SCTAConfig.init, CTAConfig.init] at hop,
      fun _ _ _ _ _ => rfl,
      fun c i h => by simp [SGridConfig.init, SCTAConfig.init, CTAConfig.init] at h,
      fun c i _ => ?_⟩
    simp only [SGridConfig.init, SCTAConfig.init, PrefixCont]
    split_ifs with h0
    · exact ⟨fun φ _ => φ = 0, fun φ _ => K ≤ φ, rfl, hsafe c i,
        fun φ' _ hge => by rw [if_neg (Nat.not_lt.mpr hge)]; trivial⟩
    · have hge0 : K ≤ 0 := Nat.le_of_not_lt h0
      exact ⟨fun _ => ∃ φ, K ≤ φ ∧ φ = 0, fun _ => ∃ φ, K ≤ φ ∧ K ≤ φ,
        ⟨0, hge0, rfl⟩, (hsafe c i).toSafeStmt, fun _ _ => trivial⟩
  | @tail g1 _ _ hstep ih =>
    obtain ⟨phase, ih⟩ := ih
    cases hstep with
    | @cta c s' _ hscta =>
      obtain ⟨phase', hmem', hinf', hlock', hnoex', hth'⟩ :=
        sctaStep_preserves_prefix hb32 hscta (phase c) ih.mem (ih.inflight c)
          (ih.lockstep c) (ih.noExit c) (ih.threads c)
      refine ⟨upd phase c phase', hmem', fun c' op hop => ?_, fun c' i j hij hlt => ?_,
        fun c' i hi => ?_, fun c' i hi => ?_⟩
      · simp only [SGridConfig.setPhase, SGridConfig.set, upd] at hop
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hop; exact hinf' op hop
        · simp only [hcc, ↓reduceIte] at hop; exact ih.inflight c' op hop
      · simp only [upd] at hlt ⊢
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hlt ⊢; exact hlock' i j hij hlt
        · simp only [hcc, ↓reduceIte] at hlt ⊢; exact ih.lockstep c' i j hij hlt
      · simp only [SGridConfig.setPhase, SGridConfig.set, upd] at hi ⊢
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hi ⊢; exact hnoex' i hi
        · simp only [hcc, ↓reduceIte] at hi ⊢; exact ih.noExit c' i hi
      · simp only [SGridConfig.setPhase, SGridConfig.set, upd] at hi ⊢
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hi ⊢; exact hth' i hi
        · simp only [hcc, ↓reduceIte] at hi ⊢; exact ih.threads c' i hi
    | @clc c j rank targets multicast victim sh' hget _ hclc =>
      have hgl_inf := performClc_frame hclc
      have hcancel_mem : ∀ (g2 : SGridConfig 𝕜 m n) (v : Option (Fin m)),
          (g2.cancel v).global = g2.global := fun g2 v => by cases v <;> rfl
      have hcancel_inf : ∀ (g2 : SGridConfig 𝕜 m n) (v : Option (Fin m)) (c' : Fin m),
          ((g2.cancel v).ctas c').sh = (g2.ctas c').sh := fun g2 v c' => by
        cases v with
        | none => rfl
        | some v' => simp only [SGridConfig.cancel, SGridConfig.setPhase, upd]; split_ifs with h <;> (try subst h) <;> rfl
      have hcancel_th : ∀ (g2 : SGridConfig 𝕜 m n) (v : Option (Fin m)) (c' : Fin m),
          ((g2.cancel v).ctas c').threads = (g2.ctas c').threads := fun g2 v c' => by
        cases v with
        | none => rfl
        | some v' => simp only [SGridConfig.cancel, SGridConfig.setPhase, upd]; split_ifs with h <;> (try subst h) <;> rfl
      refine ⟨phase, ?_, fun c' op hop => ?_, ih.lockstep, fun c' i hi => ?_, fun c' i hi => ?_⟩
      · rw [hcancel_mem]; dsimp only [SGridConfig.set]; rw [hgl_inf.1]; exact ih.mem
      · rw [hcancel_inf] at hop
        simp only [SGridConfig.set, upd] at hop
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hop
          have h2 : sh'.inflight = (g1.cta c').sh.inflight.eraseIdx j := hgl_inf.2
          have hmem_er : op ∈ (g1.cta c').sh.inflight.eraseIdx j := h2 ▸ hop
          exact ih.inflight c' op (List.mem_of_mem_eraseIdx hmem_er)
        · simp only [hcc, ↓reduceIte] at hop; exact ih.inflight c' op hop
      · rw [hcancel_th] at hi
        simp only [SGridConfig.set, upd] at hi
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hi; exact ih.noExit c' i hi
        · simp only [hcc, ↓reduceIte] at hi; exact ih.noExit c' i hi
      · rw [hcancel_th] at hi ⊢
        simp only [SGridConfig.set, upd] at hi ⊢
        by_cases hcc : c' = c
        · subst hcc; simp only [↓reduceIte] at hi ⊢; exact ih.threads c' i hi
        · simp only [hcc, ↓reduceIte] at hi ⊢; exact ih.threads c' i hi

/-- Pure kernel-reducible straight-line prefix executor that peels leading unguarded non-`ret`
non-global non-collective instructions AND full-mask (`0xFFFFFFFF`) `.shfl .idx` broadcasts.
Returns `(r', ts', stopped, rest)` where `ts'` records the symbolic source operand of each
prefix `.shfl .idx` in execution order, and `rest` is the remaining post-prefix statement. -/
def fpExecPrefix (ad : List (Ty × Nat)) (r : FpRegs) (ts : List SymTerm) :
    Stmt → FpRegs × List SymTerm × Bool × Stmt
  | .skip => (r, ts, false, .skip)
  | .seq s1 s2 =>
    let (r1, ts1, stop1, rest1) := fpExecPrefix ad r ts s1
    if stop1 then (r1, ts1, true, .seq rest1 s2)
    else fpExecPrefix ad r1 ts1 s2
  | .instr gi =>
    match gi.guard, gi.instr with
    | none, .shfl .idx d pr a _ _ mask =>
      match r.opnd mask with
      | .const m =>
        if m == 4294967295 then
          let src := r.opnd a
          let r1 := r.set ad B32 d.idx src
          let r2 := match pr with | none => r1 | some p => r1.havoc [(.pred, p.idx)]
          (r2, ts ++ [src], false, .skip)
        else (r, ts, true, .instr gi)
      | _ => (r, ts, true, .instr gi)
    | none, .ret => (r, ts, true, .instr gi)
    | none, i =>
      if isFootprintNonGlobal i && !i.collective?.isSome then
        (fpStepInstr ad r i, ts, false, .skip)
      else (r, ts, true, .instr gi)
    | some _, _ => (r, ts, true, .instr gi)
  | s => (r, ts, true, s)

theorem fpExecPrefix_disjoint {ad : List (Ty × Nat)} {s : Stmt} :
    ∀ {r r' : FpRegs} {ts ts' : List SymTerm} {stop : Bool} {rest : Stmt},
      r.Disjoint ad → fpExecPrefix ad r ts s = (r', ts', stop, rest) → r'.Disjoint ad := by
  induction s with
  | skip => intro r r' ts ts' stop rest hr h; simp [fpExecPrefix] at h; rcases h with ⟨rfl, _⟩; exact hr
  | seq s1 s2 ih1 ih2 =>
    intro r r' ts ts' stop rest hr h
    simp only [fpExecPrefix] at h
    split_ifs at h with hstop
    · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact ih1 hr rfl
    · exact ih2 (ih1 hr rfl) h
  | ite _ _ _ => intro r r' ts ts' stop rest hr h; simp [fpExecPrefix] at h; rcases h with ⟨rfl, _⟩; exact hr
  | doWhile _ _ => intro r r' ts ts' stop rest hr h; simp [fpExecPrefix] at h; rcases h with ⟨rfl, _⟩; exact hr
  | instr gi =>
    intro r r' ts ts' stop rest hr h
    simp only [fpExecPrefix] at h
    split at h
    · split at h
      · split_ifs at h
        · rcases Prod.mk.inj h with ⟨rfl, _⟩
          split
          · exact FpRegs.disjoint_set hr _ _ _
          · exact FpRegs.disjoint_havoc (FpRegs.disjoint_set hr _ _ _) _
        · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact hr
      · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact hr
    · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact hr
    · split_ifs at h
      · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact fpStepInstr_disjoint hr _
      · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact hr
    · rcases Prod.mk.inj h with ⟨rfl, _⟩; exact hr

theorem fpExecPrefix_asyncDsts_rest {ad : List (Ty × Nat)} {s : Stmt} :
    ∀ {r r' : FpRegs} {ts ts' : List SymTerm} {stop : Bool} {rest : Stmt},
      (∀ p ∈ stmtAsyncDsts s, p ∈ ad) →
      fpExecPrefix ad r ts s = (r', ts', stop, rest) →
      ∀ p ∈ stmtAsyncDsts rest, p ∈ ad := by
  induction s with
  | skip => intro r r' ts ts' stop rest had h; simp [fpExecPrefix] at h; rcases h with ⟨_, _, _, rfl⟩; exact had
  | seq s1 s2 ih1 ih2 =>
    intro r r' ts ts' stop rest had h
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    simp only [fpExecPrefix] at h
    split_ifs at h with hstop
    · rcases Prod.mk.inj h with ⟨_, _, _, rfl⟩
      intro p hp
      simp only [stmtAsyncDsts, List.mem_append] at hp
      rcases hp with hp | hp
      · exact ih1 had1 rfl p hp
      · exact had2 p hp
    · exact ih2 had2 h
  | ite _ _ _ => intro r r' ts ts' stop rest had h; simp [fpExecPrefix] at h; rcases h with ⟨_, _, _, rfl⟩; exact had
  | doWhile _ _ => intro r r' ts ts' stop rest had h; simp [fpExecPrefix] at h; rcases h with ⟨_, _, _, rfl⟩; exact had
  | instr gi =>
    intro r r' ts ts' stop rest had h
    simp only [fpExecPrefix] at h
    split at h
    · split at h
      · split_ifs at h
        · rcases Prod.mk.inj h with ⟨_, _, _, rfl⟩; intro p hp; simp [stmtAsyncDsts] at hp
        · rcases Prod.mk.inj h with ⟨_, _, _, rfl⟩; exact had
      · rcases Prod.mk.inj h with ⟨_, _, _, rfl⟩; exact had
    · rcases Prod.mk.inj h with ⟨_, _, _, rfl⟩; exact had
    · split_ifs at h
      · rcases Prod.mk.inj h with ⟨_, _, _, rfl⟩; intro p hp; simp [stmtAsyncDsts] at hp
      · rcases Prod.mk.inj h with ⟨_, _, _, rfl⟩; exact had
    · rcases Prod.mk.inj h with ⟨_, _, _, rfl⟩; exact had

private theorem fpExecPrefix_ts_ext {ad : List (Ty × Nat)} {s : Stmt} :
    ∀ {r r' : FpRegs} {ts ts' : List SymTerm} {stop : Bool} {rest : Stmt},
      fpExecPrefix ad r ts s = (r', ts', stop, rest) → ∃ ext, ts' = ts ++ ext := by
  induction s with
  | skip => intro r r' ts ts' stop rest h; simp [fpExecPrefix] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩
  | seq s1 s2 ih1 ih2 =>
    intro r r' ts ts' stop rest h
    simp only [fpExecPrefix] at h
    split_ifs at h with hstop
    · rcases Prod.mk.inj h with ⟨_, rfl, _⟩; exact ih1 rfl
    · obtain ⟨e1, he1⟩ := ih1 rfl
      obtain ⟨e2, he2⟩ := ih2 h
      exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
  | ite _ _ _ => intro r r' ts ts' stop rest h; simp [fpExecPrefix] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩
  | doWhile _ _ => intro r r' ts ts' stop rest h; simp [fpExecPrefix] at h; rcases h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩
  | instr gi =>
    intro r r' ts ts' stop rest h
    simp only [fpExecPrefix] at h
    split at h
    · split at h
      · split_ifs at h
        · rcases Prod.mk.inj h with ⟨_, rfl, _⟩; exact ⟨_, rfl⟩
        · rcases Prod.mk.inj h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩
      · rcases Prod.mk.inj h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩
    · rcases Prod.mk.inj h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩
    · split_ifs at h <;> (rcases Prod.mk.inj h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩)
    · rcases Prod.mk.inj h with ⟨_, rfl, _⟩; exact ⟨[], by simp⟩

private theorem fullMask_testBit : ∀ l < 32, (4294967295 : Nat).testBit l = true := by
  have hall : ∀ l : Fin 32, (4294967295 : Nat).testBit l.val = true := by decide
  intro l hl; exact hall ⟨l, hl⟩

/-- Inductive soundness of `fpExecPrefix`:
- when `stop = false`, the entire statement `s` is consumed in the prefix (`φ = ts.length → φ = ts'.length`);
- when `stop = true`, combining with any post-prefix `SafeStmt` for `rest` yields a `PrefixStmt`
  for `s` (`φ = ts.length → K ≤ φ ∧ Q`). -/
theorem fpExecPrefix_sound {L : Launch 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {tsFinal : List SymTerm} {sp : Nat → Val 𝕜 → Prop}
    {env : Var → Option ℤ}
    (henv : FpEnvOk L tid env)
    (hsend : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
      tsFinal[φ]? = some t → Reads env B32 t v → sp φ v)
    (hrecv : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
      tsFinal[φ]? = some t → sp φ v → Reads env B32 t v)
    (s : Stmt) :
    ∀ {r r' : FpRegs} {ts ts' : List SymTerm} {stop : Bool} {rest : Stmt},
      r.Disjoint ad →
      fpExecPrefix ad r ts s = (r', ts', stop, rest) →
      (stop = false → (∃ suf, tsFinal = ts' ++ suf) →
        PrefixStmt L tid AW AR ad tsFinal.length sp
          (fun φ rf => φ = ts.length ∧ r.Describes env rf)
          s
          (fun φ rf => φ = ts'.length ∧ r'.Describes env rf)) ∧
      (stop = true → tsFinal = ts' →
        ∀ {Q : RegFile 𝕜 → Prop},
          SafeStmt L tid AW AR ad (fun rf => r'.Describes env rf) rest Q →
          PrefixStmt L tid AW AR ad tsFinal.length sp
            (fun φ rf => φ = ts.length ∧ r.Describes env rf)
            s
            (fun φ rf => tsFinal.length ≤ φ ∧ Q rf)) := by
  have hRegEq : ∀ (k : Nat) (r0 : FpRegs), r0.Disjoint ad →
      ∀ φ, RegInv (𝕜 := 𝕜) ad (fun rf => φ = k ∧ r0.Describes env rf) :=
    fun k r0 hd0 φ rf rf' hag ⟨heq, hdesc⟩ => ⟨heq, (FpRegs.Describes.regInv hd0) rf rf' hag hdesc⟩
  induction s with
  | skip =>
    intro r r' ts ts' stop rest hdisj hfp
    simp only [fpExecPrefix, Prod.mk.injEq] at hfp
    rcases hfp with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨fun _ _ => .skip (hRegEq ts.length r hdisj), fun h => by cases h⟩
  | ite c s1 s2 =>
    intro r r' ts ts' stop rest hdisj hfp
    simp only [fpExecPrefix, Prod.mk.injEq] at hfp
    rcases hfp with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨(fun h => by cases h), fun _ hts Q hsafe => ?_⟩
    subst hts
    exact .conseq (hRegEq tsFinal.length r hdisj)
      (fun _ rf rf' hag ⟨hle, hq⟩ => ⟨hle, hsafe.regInv_post rf rf' hag hq⟩)
      (fun φ rf ⟨hφ, hd⟩ => ⟨by omega, hd⟩)
      (.done hsafe) (fun _ _ h => h)
  | doWhile b c =>
    intro r r' ts ts' stop rest hdisj hfp
    simp only [fpExecPrefix, Prod.mk.injEq] at hfp
    rcases hfp with ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨(fun h => by cases h), fun _ hts Q hsafe => ?_⟩
    subst hts
    exact .conseq (hRegEq tsFinal.length r hdisj)
      (fun _ rf rf' hag ⟨hle, hq⟩ => ⟨hle, hsafe.regInv_post rf rf' hag hq⟩)
      (fun φ rf ⟨hφ, hd⟩ => ⟨by omega, hd⟩)
      (.done hsafe) (fun _ _ h => h)
  | seq s1 s2 ih1 ih2 =>
    intro r r' ts ts' stop rest hdisj hfp
    simp only [fpExecPrefix] at hfp
    cases h1 : fpExecPrefix ad r ts s1 with
    | mk r1 p1 =>
      rcases p1 with ⟨ts1, stop1, rest1⟩
      rw [h1] at hfp; dsimp only at hfp
      have hd1 := fpExecPrefix_disjoint hdisj h1
      cases stop1 with
      | true =>
        simp only [↓reduceIte, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨(fun h => by cases h), fun _ hts Q hsafe => ?_⟩
        obtain ⟨M, hs1, hs2⟩ := hsafe.inv_seq
        exact .seq ((ih1 hdisj h1).2 rfl hts hs1) (.done hs2)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hfp
        obtain ⟨e2, he2⟩ := fpExecPrefix_ts_ext hfp
        refine ⟨fun hstop ⟨suf, hsuf⟩ => ?_, fun hstop hts Q hsafe => ?_⟩
        · have hs1 := (ih1 hdisj h1).1 rfl ⟨e2 ++ suf, by rw [hsuf, he2, List.append_assoc]⟩
          have hs2 := (ih2 hd1 hfp).1 hstop ⟨suf, hsuf⟩
          exact .seq hs1 hs2
        · have hs1 := (ih1 hdisj h1).1 rfl ⟨e2, by rw [hts, he2]⟩
          have hs2 := (ih2 hd1 hfp).2 hstop hts hsafe
          exact .seq hs1 hs2
  | instr gi =>
    intro r r' ts ts' stop rest hdisj hfp
    have hstopCase : r' = r → ts' = ts → stop = true → rest = .instr gi →
        (stop = false → (∃ suf, tsFinal = ts' ++ suf) →
          PrefixStmt L tid AW AR ad tsFinal.length sp
            (fun φ rf => φ = ts.length ∧ r.Describes env rf) (.instr gi)
            (fun φ rf => φ = ts'.length ∧ r'.Describes env rf)) ∧
        (stop = true → tsFinal = ts' →
          ∀ {Q : RegFile 𝕜 → Prop},
            SafeStmt L tid AW AR ad (fun rf => r'.Describes env rf) rest Q →
            PrefixStmt L tid AW AR ad tsFinal.length sp
              (fun φ rf => φ = ts.length ∧ r.Describes env rf) (.instr gi)
              (fun φ rf => tsFinal.length ≤ φ ∧ Q rf)) := by
      rintro rfl rfl rfl rfl
      refine ⟨(fun h => by cases h), fun _ hts Q hsafe => ?_⟩
      subst hts
      exact .conseq (hRegEq tsFinal.length r' hdisj)
        (fun _ rf rf' hag ⟨hle, hq⟩ => ⟨hle, hsafe.regInv_post rf rf' hag hq⟩)
        (fun φ rf ⟨hφ, hd⟩ => ⟨by omega, hd⟩)
        (.done hsafe) (fun _ _ h => h)
    have hstepCase : gi.guard = none → gi.instr ≠ .ret →
        isFootprintNonGlobal gi.instr = true → gi.instr.collective? = none →
        r' = fpStepInstr ad r gi.instr → ts' = ts → stop = false → rest = .skip →
        (stop = false → (∃ suf, tsFinal = ts' ++ suf) →
          PrefixStmt L tid AW AR ad tsFinal.length sp
            (fun φ rf => φ = ts.length ∧ r.Describes env rf) (.instr gi)
            (fun φ rf => φ = ts'.length ∧ r'.Describes env rf)) ∧
        (stop = true → tsFinal = ts' →
          ∀ {Q : RegFile 𝕜 → Prop},
            SafeStmt L tid AW AR ad (fun rf => r'.Describes env rf) rest Q →
            PrefixStmt L tid AW AR ad tsFinal.length sp
              (fun φ rf => φ = ts.length ∧ r.Describes env rf) (.instr gi)
              (fun φ rf => tsFinal.length ≤ φ ∧ Q rf)) := by
      rintro hg hnr hng hcol rfl rfl rfl rfl
      refine ⟨fun _ _ => ?_, fun h => by cases h⟩
      refine .step (hRegEq ts'.length r hdisj) (hRegEq ts'.length _ (fpStepInstr_disjoint hdisj _))
        hg hnr hcol ?_
      intro M₀ a φ th th' sh sh' ⟨hφ, hd⟩ hmem hinf hex
      unfold execG at hex; rw [hg] at hex; dsimp only at hex
      unfold execAccess at hex
      obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
      obtain ⟨_, hex⟩ := outcome_if_wrong_next hex
      split_ifs at hex
      cases h0 : exec L tid gi.instr th sh with
      | wrong _ | block => rw [h0] at hex; cases hex
      | next th1 sh1 =>
        rw [h0] at hex; injection hex with h1 h2; subst h1; subst h2
        obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf h0
        exact ⟨hgl ▸ hmem, hinf', hφ, by simpa using fpStepInstr_sound henv hd h0⟩
    simp only [fpExecPrefix] at hfp
    split at hfp
    · rename_i d pr a b c mask hg hi
      cases hm : r.opnd mask with
      | const m =>
        rw [hm] at hfp; dsimp only at hfp
        by_cases hfull : (m == 4294967295) = true
        · simp only [hfull, ↓reduceIte, Prod.mk.injEq] at hfp
          rcases hfp with ⟨rfl, rfl, rfl, rfl⟩
          have hm_eq : m = 4294967295 := beq_iff_eq.mp hfull
          refine ⟨fun _ ⟨suf, hsuf⟩ => ?_, fun h => by cases h⟩
          have hts_idx : tsFinal[ts.length]? = some (r.opnd a) := by
            rw [hsuf, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
            simp
          have hd_r1 : (r.set ad B32 d.idx (r.opnd a)).Disjoint ad := FpRegs.disjoint_set hdisj _ _ _
          have hd_r2 : (match pr with
              | none => r.set ad B32 d.idx (r.opnd a)
              | some p => (r.set ad B32 d.idx (r.opnd a)).havoc [(.pred, p.idx)]).Disjoint ad := by
            cases pr with
            | none => exact hd_r1
            | some p => exact FpRegs.disjoint_havoc hd_r1 _
          refine .shfl (hRegEq ts.length r hdisj)
            (hRegEq (ts ++ [r.opnd a]).length _ hd_r2) hg hi
            (fun φ _ ⟨hφ, _⟩ => by rw [hsuf, hφ]; simp) ?_ ?_
          · intro φ th ⟨hφ, hd⟩
            subst hφ
            refine ⟨fun mv hmv => ?_, hsend ts.length (r.opnd a) (th.eval a) hts_idx (hd.opnd henv.noInit a)⟩
            simp only [Option.map_eq_some_iff] at hmv
            obtain ⟨z, hz, rfl⟩ := hmv
            have hreads := hd.opnd henv.noInit mask m (by rw [hm]; rfl)
            simp only [Thread.int?] at hz
            cases hev : th.eval mask with
            | int z0 =>
              rw [hev] at hz hreads
              simp only [Option.some.injEq] at hz; subst hz
              simp only [Val.bits?, Option.some.injEq] at hreads
              rw [hreads.1, hm_eq]
              exact fullMask_testBit
            | num _ _ | pair _ _ => rw [hev] at hz; cases hz
          · intro φ rf rf' ⟨hφ, hd⟩ hagree hsp_d
            subst hφ
            refine ⟨by simp, ?_⟩
            have hreads_d : Reads env B32 (r.opnd a) (rf'.get d) :=
              hrecv ts.length (r.opnd a) (rf'.get d) hts_idx hsp_d
            cases pr with
            | none =>
              intro τ k
              rw [FpRegs.get_set]
              split_ifs with heq hdrop
              · exact Reads.unknown _ _ _
              · obtain ⟨rfl, rfl⟩ := heq; exact hreads_d
              · have hnot : (τ, k) ∉ gi.instr.dsts := by
                  rw [hi]; simp [Instr.dsts]; intro h1 h2; exact heq ⟨h1, h2⟩
                rw [hagree τ ⟨k⟩ hnot]; exact hd τ k
            | some p =>
              intro τ k
              rw [FpRegs.get_havoc]
              split_ifs with hp
              · exact Reads.unknown _ _ _
              · rw [FpRegs.get_set]
                split_ifs with heq hdrop
                · exact Reads.unknown _ _ _
                · obtain ⟨rfl, rfl⟩ := heq; exact hreads_d
                · have hnot : (τ, k) ∉ gi.instr.dsts := by
                    rw [hi]; simp only [Instr.dsts, List.mem_cons, List.mem_map, Option.mem_toList,
                      Option.mem_def, Option.some.injEq, Prod.mk.injEq, not_or]
                    refine ⟨fun ⟨h1, h2⟩ => heq ⟨h1, h2⟩, ?_⟩
                    rintro ⟨q, rfl, h1, h2⟩
                    exact hp (by simp [h1, h2])
                  rw [hagree τ ⟨k⟩ hnot]; exact hd τ k
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hfp
          rcases hfp with ⟨rfl, rfl, rfl, rfl⟩
          exact hstopCase rfl rfl rfl rfl
      | _ =>
        rw [hm] at hfp; rcases Prod.mk.inj hfp with ⟨rfl, rfl, rfl, rfl⟩
        exact hstopCase rfl rfl rfl rfl
    · rcases Prod.mk.inj hfp with ⟨rfl, rfl, rfl, rfl⟩
      exact hstopCase rfl rfl rfl rfl
    · rename_i i hg _ hnr
      by_cases hcond : (isFootprintNonGlobal gi.instr && !gi.instr.collective?.isSome) = true
      · simp only [hcond, ↓reduceIte, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hcond
        exact hstepCase hg hnr hcond.1 hcond.2 rfl rfl rfl rfl
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hfp
        rcases hfp with ⟨rfl, rfl, rfl, rfl⟩
        exact hstopCase rfl rfl rfl rfl
    · rcases Prod.mk.inj hfp with ⟨rfl, rfl, rfl, rfl⟩
      exact hstopCase rfl rfl rfl rfl

/-- Top-level concrete multi-CTA `SGridStep*` frame & footprint soundness theorem combining
straight-line prefix `shfl.sync.idx` preservation (`fpExecPrefix`) with `fpExecStmt`.
The ONLY extra obligation beyond `sgrid_footprint_of_fpExec` is `hshfl`: every collected prefix
`shfl.sync.idx` source term evaluates uniformly across lanes of the same warp. -/
theorem sgrid_footprint_of_fpExec_shfl {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {hints : List FpLoopHint}
    {rPre : FpRegs} {ts : List SymTerm} {stop : Bool} {rest : Stmt} {out : FpExecOut}
    (hpre : fpExecPrefix (stmtAsyncDsts body) [] [] body = (rPre, ts, stop, rest))
    (hfp : fpExecStmt (stmtAsyncDsts body) hints rPre [] rest = some out)
    (env : Fin m → Fin n → Var → Option ℤ)
    (henv : ∀ (c : Fin m) (i : Fin n),
      FpEnvOk (L.cta c.val) i.val (env c i) ∧
      (∀ op ∈ out.ops, op.Valid (env c i) (L.cta c.val) AW AR) ∧
      (∀ vc ∈ out.loops, vc.Valid (env c i) (L.cta c.val) AW AR))
    (hshfl : ∀ (c : Fin m) (i j : Fin n), i.val / 32 = j.val / 32 →
      ∀ t ∈ ts, t.eval (env c i) = t.eval (env c j))
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a ≠ b + w.bytes) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  let sp : Fin m → Nat → Nat → Val 𝕜 → Prop := fun c w φ v =>
    ∀ j : Fin n, j.val / 32 = w → Reads (env c j) B32 (ts[φ]?.getD .unknown) v
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      PrefixStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) ts.length (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => ts.length ≤ φ) := by
    intro c i
    obtain ⟨hok, hops, hloops⟩ := henv c i
    have hdPre := fpExecPrefix_disjoint (FpRegs.disjoint_nil _) hpre
    have hadRest := fpExecPrefix_asyncDsts_rest (fun _ h => h) hpre
    have hsend : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
        ts[φ]? = some t → Reads (env c i) B32 t v → sp c (i.val / 32) φ v := by
      intro φ t v hget hr j hjw
      simp only [hget, Option.getD_some]
      exact reads_of_eval_imp (fun z hz => (hshfl c j i hjw t (List.mem_of_getElem? hget)) ▸ hz) hr
    have hrecv : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
        ts[φ]? = some t → sp c (i.val / 32) φ v → Reads (env c i) B32 t v := by
      intro φ t v hget hsp
      have := hsp i rfl
      simpa [hget] using this
    have hpre_s := fpExecPrefix_sound (AW := AW) (AR := AR) hok hsend hrecv body (FpRegs.disjoint_nil _) hpre
    cases hst : stop with
    | false =>
      have hp1 := hpre_s.1 hst ⟨[], by simp⟩
      exact .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun φ rf hφ => ⟨hφ, FpRegs.Describes.nil _ rf⟩)
        hp1 (fun φ _ ⟨hφ, _⟩ => by omega)
    | true =>
      have hsRest := fpExecStmt_sound hb32 rest hok hdPre hadRest hfp hops hloops
      have hsRest' : SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body)
          (fun rf => rPre.Describes (env c i) rf) rest (fun _ => True) :=
        .conseq (FpRegs.Describes.regInv hdPre) (fun _ _ _ h => h)
          (fun rf hd => ⟨pcHolds_nil _, hd⟩) hsRest (fun _ _ => trivial)
      have hp1 := hpre_s.2 hst rfl hsRest'
      exact .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun φ rf hφ => ⟨hφ, FpRegs.Describes.nil _ rf⟩)
        hp1 (fun _ _ h => h.1)
  refine ⟨fun a hfar hno => ?_, ?_⟩
  · obtain ⟨_, hinv⟩ := sgrid_prefix_and_frame_sound hb32 ⟨hm8, hfar, fun b w haw d hd hd8 hal => Or.inl (hno b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps
    exact hinv.mem.rd_eq
  · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
    obtain ⟨_, hinv⟩ := sgrid_prefix_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps
    exact hinv.inflight

/-- Companion to `sgrid_footprint_of_fpExec_shfl` for arbitrary (even or odd) output extents. -/
theorem sgrid_footprint_of_fpExec_shfl_noPairStraddle {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {hints : List FpLoopHint}
    {rPre : FpRegs} {ts : List SymTerm} {stop : Bool} {rest : Stmt} {out : FpExecOut}
    (hpre : fpExecPrefix (stmtAsyncDsts body) [] [] body = (rPre, ts, stop, rest))
    (hfp : fpExecStmt (stmtAsyncDsts body) hints rPre [] rest = some out)
    (env : Fin m → Fin n → Var → Option ℤ)
    (henv : ∀ (c : Fin m) (i : Fin n),
      FpEnvOk (L.cta c.val) i.val (env c i) ∧
      (∀ op ∈ out.ops, op.Valid (env c i) (L.cta c.val) AW AR) ∧
      (∀ vc ∈ out.loops, vc.Valid (env c i) (L.cta c.val) AW AR))
    (hshfl : ∀ (c : Fin m) (i j : Fin n), i.val / 32 = j.val / 32 →
      ∀ t ∈ ts, t.eval (env c i) = t.eval (env c j))
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  let sp : Fin m → Nat → Nat → Val 𝕜 → Prop := fun c w φ v =>
    ∀ j : Fin n, j.val / 32 = w → Reads (env c j) B32 (ts[φ]?.getD .unknown) v
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      PrefixStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) ts.length (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => ts.length ≤ φ) := by
    intro c i
    obtain ⟨hok, hops, hloops⟩ := henv c i
    have hdPre := fpExecPrefix_disjoint (FpRegs.disjoint_nil _) hpre
    have hadRest := fpExecPrefix_asyncDsts_rest (fun _ h => h) hpre
    have hsend : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
        ts[φ]? = some t → Reads (env c i) B32 t v → sp c (i.val / 32) φ v := by
      intro φ t v hget hr j hjw
      simp only [hget, Option.getD_some]
      exact reads_of_eval_imp (fun z hz => (hshfl c j i hjw t (List.mem_of_getElem? hget)) ▸ hz) hr
    have hrecv : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
        ts[φ]? = some t → sp c (i.val / 32) φ v → Reads (env c i) B32 t v := by
      intro φ t v hget hsp
      have := hsp i rfl
      simpa [hget] using this
    have hpre_s := fpExecPrefix_sound (AW := AW) (AR := AR) hok hsend hrecv body (FpRegs.disjoint_nil _) hpre
    cases hst : stop with
    | false =>
      have hp1 := hpre_s.1 hst ⟨[], by simp⟩
      exact .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun φ rf hφ => ⟨hφ, FpRegs.Describes.nil _ rf⟩)
        hp1 (fun φ _ ⟨hφ, _⟩ => by omega)
    | true =>
      have hsRest := fpExecStmt_sound hb32 rest hok hdPre hadRest hfp hops hloops
      have hsRest' : SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body)
          (fun rf => rPre.Describes (env c i) rf) rest (fun _ => True) :=
        .conseq (FpRegs.Describes.regInv hdPre) (fun _ _ _ h => h)
          (fun rf hd => ⟨pcHolds_nil _, hd⟩) hsRest (fun _ _ => trivial)
      have hp1 := hpre_s.2 hst rfl hsRest'
      exact .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun φ rf hφ => ⟨hφ, FpRegs.Describes.nil _ rf⟩)
        hp1 (fun _ _ h => h.1)
  refine ⟨fun a hfar hnp => ?_, ?_⟩
  · have hM0 : FrameMemInv M₀ AW a M₀ := ⟨hm8, hfar, fun b w _ d _ _ _ => by
      by_cases ha : a = b + w.bytes
      · right
        intro base d' lo hi hbase hlt
        exact hnp base d' lo hi (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos)) (ha ▸ hlt)
      · exact Or.inl ha, rfl⟩
    obtain ⟨_, hinv⟩ := sgrid_prefix_and_frame_sound hb32 hM0 hsafe g hsteps
    exact hinv.mem.rd_eq
  · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
    obtain ⟨_, hinv⟩ := sgrid_prefix_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps
    exact hinv.inflight

/-- Companion to `sgrid_footprint_of_fpExec_shfl_noPairStraddle` with static branch assumptions
`assumes` passed to `fpExecStmtA`. -/
theorem sgrid_footprint_of_fpExecA_shfl_noPairStraddle {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {hints : List FpLoopHint}
    {assumes : List (SymTerm × Bool)}
    {rPre : FpRegs} {ts : List SymTerm} {stop : Bool} {rest : Stmt} {out : FpExecOut}
    (hpre : fpExecPrefix (stmtAsyncDsts body) [] [] body = (rPre, ts, stop, rest))
    (hfp : fpExecStmtA (stmtAsyncDsts body) hints assumes rPre [] rest = some out)
    (env : Fin m → Fin n → Var → Option ℤ)
    (henv : ∀ (c : Fin m) (i : Fin n),
      FpEnvOk (L.cta c.val) i.val (env c i) ∧
      (∀ p ∈ assumes, p.1.eval (env c i) = some (if p.2 then 1 else 0)) ∧
      (∀ op ∈ out.ops, op.Valid (env c i) (L.cta c.val) AW AR) ∧
      (∀ vc ∈ out.loops, vc.Valid (env c i) (L.cta c.val) AW AR))
    (hshfl : ∀ (c : Fin m) (i j : Fin n), i.val / 32 = j.val / 32 →
      ∀ t ∈ ts, t.eval (env c i) = t.eval (env c j))
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  have hb32 := stmtAsyncDsts_all_b32 body
  let sp : Fin m → Nat → Nat → Val 𝕜 → Prop := fun c w φ v =>
    ∀ j : Fin n, j.val / 32 = w → Reads (env c j) B32 (ts[φ]?.getD .unknown) v
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      PrefixStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body) ts.length (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => ts.length ≤ φ) := by
    intro c i
    obtain ⟨hok, hass, hops, hloops⟩ := henv c i
    have hdPre := fpExecPrefix_disjoint (FpRegs.disjoint_nil _) hpre
    have hadRest := fpExecPrefix_asyncDsts_rest (fun _ h => h) hpre
    have hsend : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
        ts[φ]? = some t → Reads (env c i) B32 t v → sp c (i.val / 32) φ v := by
      intro φ t v hget hr j hjw
      simp only [hget, Option.getD_some]
      exact reads_of_eval_imp (fun z hz => (hshfl c j i hjw t (List.mem_of_getElem? hget)) ▸ hz) hr
    have hrecv : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
        ts[φ]? = some t → sp c (i.val / 32) φ v → Reads (env c i) B32 t v := by
      intro φ t v hget hsp
      have := hsp i rfl
      simpa [hget] using this
    have hpre_s := fpExecPrefix_sound (AW := AW) (AR := AR) hok hsend hrecv body (FpRegs.disjoint_nil _) hpre
    cases hst : stop with
    | false =>
      have hp1 := hpre_s.1 hst ⟨[], by simp⟩
      exact .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun φ rf hφ => ⟨hφ, FpRegs.Describes.nil _ rf⟩)
        hp1 (fun φ _ ⟨hφ, _⟩ => by omega)
    | true =>
      have hsRest := fpExecStmtA_sound hb32 rest hok hass hdPre hadRest hfp hops hloops
      have hsRest' : SafeStmt (L.cta c.val) i.val AW AR (stmtAsyncDsts body)
          (fun rf => rPre.Describes (env c i) rf) rest (fun _ => True) :=
        .conseq (FpRegs.Describes.regInv hdPre) (fun _ _ _ h => h)
          (fun rf hd => ⟨pcHolds_nil _, hd⟩) hsRest (fun _ _ => trivial)
      have hp1 := hpre_s.2 hst rfl hsRest'
      exact .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun φ rf hφ => ⟨hφ, FpRegs.Describes.nil _ rf⟩)
        hp1 (fun _ _ h => h.1)
  refine ⟨fun a hfar hnp => ?_, ?_⟩
  · have hM0 : FrameMemInv M₀ AW a M₀ := ⟨hm8, hfar, fun b w _ d _ _ _ => by
      by_cases ha : a = b + w.bytes
      · right
        intro base d' lo hi hbase hlt
        exact hnp base d' lo hi (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos)) (ha ▸ hlt)
      · exact Or.inl ha, rfl⟩
    obtain ⟨_, hinv⟩ := sgrid_prefix_and_frame_sound hb32 hM0 hsafe g hsteps
    exact hinv.mem.rd_eq
  · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
    obtain ⟨_, hinv⟩ := sgrid_prefix_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps
    exact hinv.inflight

theorem asyncOpAllowed_mono {AW AR : Addr → Width → Prop} {ad1 ad2 : List (Ty × Nat)}
    (h : ∀ p ∈ ad1, p ∈ ad2) : ∀ {op}, AsyncOpAllowed AW AR ad1 op → AsyncOpAllowed AW AR ad2 op
  | .tensorStore .., hop => hop
  | .tensorLoad .., hop => hop
  | .bulkReduce .., hop => hop
  | .bulkStore .., hop => hop
  | .bulkCopy .., hop => hop
  | .asyncCopy .., hop => hop
  | .tcLd .., hop => fun r hr => h _ (hop r hr)
  | .wgmma .., hop => fun r hr => h _ (hop r hr)
  | .tcMma .., hop => hop
  | .tcCp .., hop => hop
  | .clcCancel .., hop => hop
  | .smemCopy .., hop => hop
  | .cpAsyncArrive .., hop => hop
  | .tcCommit .., hop => hop
  | .tcSt .., hop => hop

/-- Deduplicated-`asyncDsts` companion to `sgrid_footprint_of_fpExec_shfl_noPairStraddle`.
Runs `fpExecPrefix` and `fpExecStmt` against `(stmtAsyncDsts body).eraseDups` to avoid
repeated membership scans over duplicate `wgmma`/`tcgen05` accumulator destinations,
while concluding the exact same `AsyncOpAllowed AW AR (stmtAsyncDsts body)` postcondition. -/
theorem sgrid_footprint_of_fpExec_shfl_noPairStraddle_dedup {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {hints : List FpLoopHint}
    {rPre : FpRegs} {ts : List SymTerm} {stop : Bool} {rest : Stmt} {out : FpExecOut}
    (hpre : fpExecPrefix (stmtAsyncDsts body).eraseDups [] [] body = (rPre, ts, stop, rest))
    (hfp : fpExecStmt (stmtAsyncDsts body).eraseDups hints rPre [] rest = some out)
    (env : Fin m → Fin n → Var → Option ℤ)
    (henv : ∀ (c : Fin m) (i : Fin n),
      FpEnvOk (L.cta c.val) i.val (env c i) ∧
      (∀ op ∈ out.ops, op.Valid (env c i) (L.cta c.val) AW AR) ∧
      (∀ vc ∈ out.loops, vc.Valid (env c i) (L.cta c.val) AW AR))
    (hshfl : ∀ (c : Fin m) (i j : Fin n), i.val / 32 = j.val / 32 →
      ∀ t ∈ ts, t.eval (env c i) = t.eval (env c j))
    (hm8 : M₀.CellsLe8)
    (hexOut : ∃ a₀ : Addr,
      (∀ b w, AW b w → b + w.bytes ≤ a₀ ∨ a₀ + 8 ≤ b) ∧
      (∀ b w d, AW b w → w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 → a₀ ≠ b + w.bytes))
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  let ad := (stmtAsyncDsts body).eraseDups
  have hmem_iff : ∀ p, p ∈ ad ↔ p ∈ stmtAsyncDsts body := fun p => List.mem_eraseDups
  have hb32 : ∀ p ∈ ad, p.1 = B32 := fun p hp => stmtAsyncDsts_all_b32 body p ((hmem_iff p).mp hp)
  let sp : Fin m → Nat → Nat → Val 𝕜 → Prop := fun c w φ v =>
    ∀ j : Fin n, j.val / 32 = w → Reads (env c j) B32 (ts[φ]?.getD .unknown) v
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      PrefixStmt (L.cta c.val) i.val AW AR ad ts.length (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => ts.length ≤ φ) := by
    intro c i
    obtain ⟨hok, hops, hloops⟩ := henv c i
    have hdPre := fpExecPrefix_disjoint (FpRegs.disjoint_nil _) hpre
    have hadRest := fpExecPrefix_asyncDsts_rest (fun p h => (hmem_iff p).mpr h) hpre
    have hsend : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
        ts[φ]? = some t → Reads (env c i) B32 t v → sp c (i.val / 32) φ v := by
      intro φ t v hget hr j hjw
      simp only [hget, Option.getD_some]
      exact reads_of_eval_imp (fun z hz => (hshfl c j i hjw t (List.mem_of_getElem? hget)) ▸ hz) hr
    have hrecv : ∀ (φ : Nat) (t : SymTerm) (v : Val 𝕜),
        ts[φ]? = some t → sp c (i.val / 32) φ v → Reads (env c i) B32 t v := by
      intro φ t v hget hsp
      have := hsp i rfl
      simpa [hget] using this
    have hpre_s := fpExecPrefix_sound (AW := AW) (AR := AR) hok hsend hrecv body (FpRegs.disjoint_nil _) hpre
    cases hst : stop with
    | false =>
      have hp1 := hpre_s.1 hst ⟨[], by simp⟩
      exact .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun φ rf hφ => ⟨hφ, FpRegs.Describes.nil _ rf⟩)
        hp1 (fun φ _ ⟨hφ, _⟩ => by omega)
    | true =>
      have hsRest := fpExecStmt_sound hb32 rest hok hdPre hadRest hfp hops hloops
      have hsRest' : SafeStmt (L.cta c.val) i.val AW AR ad
          (fun rf => rPre.Describes (env c i) rf) rest (fun _ => True) :=
        .conseq (FpRegs.Describes.regInv hdPre) (fun _ _ _ h => h)
          (fun rf hd => ⟨pcHolds_nil _, hd⟩) hsRest (fun _ _ => trivial)
      have hp1 := hpre_s.2 hst rfl hsRest'
      exact .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun φ rf hφ => ⟨hφ, FpRegs.Describes.nil _ rf⟩)
        hp1 (fun _ _ h => h.1)
  refine ⟨fun a hfar hnp => ?_, ?_⟩
  · have hM0 : FrameMemInv M₀ AW a M₀ := ⟨hm8, hfar, fun b w _ d _ _ _ => by
      by_cases ha : a = b + w.bytes
      · right
        intro base d' lo hi hbase hlt
        exact hnp base d' lo hi (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos)) (ha ▸ hlt)
      · exact Or.inl ha, rfl⟩
    obtain ⟨_, hinv⟩ := sgrid_prefix_and_frame_sound hb32 hM0 hsafe g hsteps
    exact hinv.mem.rd_eq
  · obtain ⟨a₀, hfar₀, hno₀⟩ := hexOut
    obtain ⟨_, hinv⟩ := sgrid_prefix_and_frame_sound hb32 ⟨hm8, hfar₀, fun b w haw d hd hd8 hal => Or.inl (hno₀ b w d haw hd hd8 hal), rfl⟩ hsafe g hsteps
    exact fun c op hop => asyncOpAllowed_mono (fun p hp => (hmem_iff p).mp hp) (hinv.inflight c op hop)

end ShflPrefix

end PtxSem.Symbolic.Reconstruct.FootprintCert
