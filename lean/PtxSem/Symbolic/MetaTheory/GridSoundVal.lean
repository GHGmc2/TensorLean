import PtxSem.Symbolic.MetaTheory.StepSoundVal
import PtxSem.Semantics.MemoryCells
import PtxSem.Semantics.Structured.GridStep

/-!
# Multi-Step, Structured, CTA, and Grid Value-Level Soundness

Extends single-step value soundness (`PtxSem.Symbolic.MetaTheory.StepSoundVal`) to:
1. **Algebraic `Mem.store` / `Mem.load` / `CellsDisjoint` laws**: exact cell-level
   characterizations of `Mem.clear`, `Mem.splitPair`, and `Mem.store`, preservation of
   `CellsDisjoint`, disjoint-store load preservation (`ReadsSeeInitial`), disjoint-store
   written-cell preservation (`OneWriter`), and untouched-cell frame preservation.
2. **Single-step global-memory & value soundness**: value-level thread environment
   (`ThreadEnvVal`, supporting both integer and floating-point `.param`s), missing load
   soundness (`ld.param`, `ld.v*.param`, `ld.v*.global`, `ld.generic`, `ld.v*.generic`),
   global-memory frame (`exec_global_frame`), and exact `st`/`stv` global-store semantics
   (`exec_st_global_val`, `exec_stv_global_val`, `execG_global_effect_val`).
3. **Structured `Stmt`, CTA (`SCTAStep`), and Grid (`SGridStep`) interleaving soundness**:
   rely-guarantee invariant across arbitrary multi-CTA, multi-thread schedules establishing
   that every finished concrete grid run's final global memory agrees with the kernel's
   symbolic write events on written cells and preserves `M₀` on frame cells.

Zero `sorryAx`, zero `Check/` dependency, completely general across PTX kernels.
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.GridSoundVal
open PtxSem.Semantics PtxSem.Symbolic

/-! ## 1. Algebraic `Mem` Store, Load, Disjointness, and Frame Laws -/

section MemLaws
variable {𝕜 : Type}

/-- Every cell present in `m` is at most 8 bytes wide (matching `Mem.clear`'s `[a - 7, a + n)` sweep). -/
def _root_.PtxSem.Semantics.Mem.CellsLe8 (m : Mem 𝕜) : Prop :=
  ∀ y c, m.rd y = some c → c.w.bytes ≤ 8

theorem Mem.overlaps_iff (y : Nat) (w : Width) (a n : Nat) :
    Mem.overlaps y w a n = true ↔ y < a + n ∧ a < y + w.bytes := by
  simp [Mem.overlaps]

/-- One step of `Mem.clear`. -/
private def clearStep (a n : Nat) (m : Mem 𝕜) (k : Nat) : Mem 𝕜 :=
  let y := a + k - 7
  match m.rd y with
  | some c => if Mem.overlaps y c.w a n then m.wr y none else m
  | none => m

private theorem rd_clearStep (a n : Nat) (m : Mem 𝕜) (k y : Nat) :
    (clearStep a n m k).rd y =
      match m.rd y with
      | some c => if a + k - 7 = y ∧ Mem.overlaps y c.w a n = true then none else some c
      | none => none := by
  unfold clearStep; dsimp only
  by_cases hky : a + k - 7 = y
  · rw [hky]
    cases hrd : m.rd y with
    | none => simp [hrd]
    | some c =>
      by_cases hov : Mem.overlaps y c.w a n = true
      · simp [hov, Mem.rd_wr_eq]
      · simp [hov, hrd]
  · cases hrd' : m.rd (a + k - 7) with
    | none =>
      cases hrd : m.rd y <;> simp [hky]
    | some c' =>
      by_cases hov' : Mem.overlaps (a + k - 7) c'.w a n = true
      · simp only [hov', ↓reduceIte, Mem.rd_wr_ne _ _ hky]
        cases hrd : m.rd y <;> simp [hky]
      · simp only [hov', Bool.false_eq_true, ↓reduceIte]
        cases hrd : m.rd y <;> simp [hky]

private theorem rd_foldl_clearStep (a n : Nat) (ks : List Nat) (m : Mem 𝕜) (y : Nat) :
    (ks.foldl (clearStep a n) m).rd y =
      match m.rd y with
      | some c => if (∃ k ∈ ks, a + k - 7 = y) ∧ Mem.overlaps y c.w a n = true then none else some c
      | none => none := by
  induction ks generalizing m with
  | nil =>
    cases hrd : m.rd y <;> simp [hrd]
  | cons k ks ih =>
    simp only [List.foldl_cons, ih, rd_clearStep]
    cases hrd : m.rd y with
    | none => rfl
    | some c =>
      dsimp only
      by_cases h1 : a + k - 7 = y ∧ Mem.overlaps y c.w a n = true
      · have hex : (∃ k' ∈ k :: ks, a + k' - 7 = y) ∧ Mem.overlaps y c.w a n = true :=
          ⟨⟨k, List.mem_cons_self, h1.1⟩, h1.2⟩
        simp only [h1, hex, and_self, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (∃ k' ∈ ks, a + k' - 7 = y) ∧ Mem.overlaps y c.w a n = true
        · have hex : (∃ k' ∈ k :: ks, a + k' - 7 = y) ∧ Mem.overlaps y c.w a n = true :=
            let ⟨⟨k', hk', heq⟩, hov⟩ := h2
            ⟨⟨k', List.mem_cons_of_mem _ hk', heq⟩, hov⟩
          simp only [h2, hex, and_self, ↓reduceIte]
        · have hnot : ¬ ((∃ k' ∈ k :: ks, a + k' - 7 = y) ∧ Mem.overlaps y c.w a n = true) := by
            rintro ⟨⟨k', hk', heq⟩, hov⟩
            rcases List.mem_cons.mp hk' with rfl | hmem
            · exact h1 ⟨heq, hov⟩
            · exact h2 ⟨⟨k', hmem, heq⟩, hov⟩
          simp only [h2, hnot, ↓reduceIte]

/-- Exact cell-level characterization of `Mem.clear`: every cell overlapping `[a, a + n)` is erased,
and every other cell is untouched (assuming all cells in `m` are at most 8 bytes wide). -/
theorem Mem.rd_clear {m : Mem 𝕜} (hm8 : m.CellsLe8) (a n y : Nat) :
    (m.clear a n).rd y =
      match m.rd y with
      | some c => if Mem.overlaps y c.w a n = true then none else some c
      | none => none := by
  change ((List.range (n + 7)).foldl (clearStep a n) m).rd y = _
  rw [rd_foldl_clearStep]
  cases hrd : m.rd y with
  | none => rfl
  | some c =>
    dsimp only
    by_cases hov : Mem.overlaps y c.w a n = true
    · obtain ⟨h1, h2⟩ := (Mem.overlaps_iff y c.w a n).mp hov
      have h8 : c.w.bytes ≤ 8 := hm8 y c hrd
      have hex : ∃ k ∈ List.range (n + 7), a + k - 7 = y :=
        ⟨y + 7 - a, List.mem_range.mpr (by omega), by omega⟩
      simp only [hov, hex, and_self, ↓reduceIte]
    · simp only [hov, and_false, Bool.false_eq_true, ↓reduceIte]

theorem Mem.clear_cellsLe8 {m : Mem 𝕜} (hm8 : m.CellsLe8) (a n : Nat) :
    (m.clear a n).CellsLe8 := by
  intro y c hy
  rw [Mem.rd_clear hm8] at hy
  cases hmy : m.rd y with
  | none => simp [hmy] at hy
  | some c' =>
    rw [hmy] at hy; dsimp only at hy
    split at hy
    · cases hy
    · injection hy with hc; subst hc; exact hm8 y c' hmy

theorem Mem.splitPair_cellsLe8 {m : Mem 𝕜} (hm8 : m.CellsLe8) (a : Nat) (w : Width) :
    (m.splitPair a w).CellsLe8 := by
  unfold Mem.splitPair
  cases hd : w.double? with
  | none => exact hm8
  | some d =>
    have hdb : d.bytes = 2 * w.bytes := Width.bytes_of_double hd
    dsimp only
    set base := a - a % d.bytes
    cases hbase : m.rd base with
    | none => exact hm8
    | some c =>
      cases c with
      | mk d' val =>
        cases val with
        | int _ | num _ _ => exact hm8
        | pair lo hi =>
          by_cases hdeq : d' = d
          · rcases hdeq with rfl
            simp only [↓reduceIte]
            have hd8 : d'.bytes ≤ 8 := hm8 base ⟨d', .pair lo hi⟩ hbase
            intro z cz hz
            by_cases h2 : base + w.bytes = z
            · subst h2; rw [Mem.rd_wr_eq] at hz; cases hz; dsimp only; omega
            · rw [Mem.rd_wr_ne _ _ h2] at hz
              by_cases h1 : base = z
              · subst h1; rw [Mem.rd_wr_eq] at hz; cases hz; dsimp only; omega
              · rw [Mem.rd_wr_ne _ _ h1] at hz; exact hm8 z cz hz
          · simp only [hdeq, ↓reduceIte]; exact hm8

theorem Mem.store_cellsLe8 {m : Mem 𝕜} (hm8 : m.CellsLe8) (a : Nat) {w : Width}
    (hw8 : w.bytes ≤ 8) (v : Val 𝕜) :
    (m.store a w v).CellsLe8 := by
  intro y c hy
  unfold Mem.store at hy
  by_cases hya : a = y
  · subst hya; rw [Mem.rd_wr_eq] at hy; cases hy; exact hw8
  · rw [Mem.rd_wr_ne _ _ hya] at hy
    exact Mem.clear_cellsLe8 (Mem.splitPair_cellsLe8 hm8 a w) a w.bytes y c hy

theorem Mem.clear_cellsDisjoint {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) (hm8 : m.CellsLe8)
    (a n : Nat) :
    MemRead.CellsDisjoint (m.clear a n) := by
  intro x y cx cy hx hy hne
  simp only [Mem.memRead_rd, Mem.rd_clear hm8] at hx hy
  cases hmx : m.rd x with
  | none => simp [hmx] at hx
  | some cx' =>
    rw [hmx] at hx; dsimp only at hx
    split at hx
    · cases hx
    · injection hx with hcx; subst hcx
      cases hmy : m.rd y with
      | none => simp [hmy] at hy
      | some cy' =>
        rw [hmy] at hy; dsimp only at hy
        split at hy
        · cases hy
        · injection hy with hcy; subst hcy
          exact hm x y cx' cy' hmx hmy hne

theorem Mem.splitPair_cellsDisjoint {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) (a : Nat) (w : Width) :
    MemRead.CellsDisjoint (m.splitPair a w) := by
  unfold Mem.splitPair
  cases hd : w.double? with
  | none => exact hm
  | some d =>
    have hdb : d.bytes = 2 * w.bytes := Width.bytes_of_double hd
    have hwpos : 0 < w.bytes := w.bytes_pos
    dsimp only
    set base := a - a % d.bytes
    cases hbase : m.rd base with
    | none => exact hm
    | some c =>
      cases c with
      | mk d' val =>
        cases val with
        | int _ | num _ _ => exact hm
        | pair lo hi =>
          by_cases hdeq : d' = d
          · rcases hdeq with rfl
            simp only [↓reduceIte]
            intro x y cx cy hx hy hne
            have hcell : ∀ z cz, ((m.wr base (some ⟨w, lo⟩)).wr (base + w.bytes) (some ⟨w, hi⟩)).rd z = some cz →
                (z = base ∧ cz = ⟨w, lo⟩) ∨
                (z = base + w.bytes ∧ cz = ⟨w, hi⟩) ∨
                (z ≠ base ∧ z ≠ base + w.bytes ∧ m.rd z = some cz) := by
              intro z cz hz
              by_cases h2 : z = base + w.bytes
              · subst h2; rw [Mem.rd_wr_eq] at hz; cases hz; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · rw [Mem.rd_wr_ne _ _ (Ne.symm h2)] at hz
                by_cases h1 : z = base
                · subst h1; rw [Mem.rd_wr_eq] at hz; cases hz; exact Or.inl ⟨rfl, rfl⟩
                · rw [Mem.rd_wr_ne _ _ (Ne.symm h1)] at hz
                  exact Or.inr (Or.inr ⟨h1, h2, hz⟩)
            rcases hcell x cx hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx1, hx2, hmx⟩ <;>
              rcases hcell y cy hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hy1, hy2, hmy⟩
            · exact absurd rfl hne
            · left; dsimp only; omega
            · rcases hm base y ⟨d', .pair lo hi⟩ cy hbase hmy (Ne.symm hy1) with h | h <;> dsimp only at h ⊢ <;> omega
            · right; dsimp only; omega
            · exact absurd rfl hne
            · rcases hm base y ⟨d', .pair lo hi⟩ cy hbase hmy (Ne.symm hy1) with h | h <;> dsimp only at h ⊢ <;> omega
            · rcases hm x base cx ⟨d', .pair lo hi⟩ hmx hbase hx1 with h | h <;> dsimp only at h ⊢ <;> omega
            · rcases hm x base cx ⟨d', .pair lo hi⟩ hmx hbase hx1 with h | h <;> dsimp only at h ⊢ <;> omega
            · exact hm x y cx cy hmx hmy hne
          · simp only [hdeq, ↓reduceIte]; exact hm

/-- Every `Mem.store` preserves `CellsDisjoint` (when existing cells are at most 8 bytes wide). -/
theorem Mem.store_cellsDisjoint {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) (hm8 : m.CellsLe8)
    (a : Nat) (w : Width) (v : Val 𝕜) :
    MemRead.CellsDisjoint (m.store a w v) := by
  unfold Mem.store
  have hsp8 : (m.splitPair a w).CellsLe8 := Mem.splitPair_cellsLe8 hm8 a w
  have hcl : MemRead.CellsDisjoint ((m.splitPair a w).clear a w.bytes) :=
    Mem.clear_cellsDisjoint (Mem.splitPair_cellsDisjoint hm a w) hsp8 a w.bytes
  intro x y cx cy hx hy hne
  simp only [Mem.memRead_rd] at hx hy
  by_cases hxa : x = a
  · subst hxa
    rw [Mem.rd_wr_eq] at hx; cases hx
    rw [Mem.rd_wr_ne _ _ hne] at hy
    rw [Mem.rd_clear hsp8] at hy
    cases hmy : (m.splitPair x w).rd y with
    | none => simp [hmy] at hy
    | some cy' =>
      rw [hmy] at hy; dsimp only at hy
      split at hy
      · cases hy
      · rename_i hnov
        injection hy with hcy; subst hcy
        have hnot : ¬ (y < x + w.bytes ∧ x < y + cy'.w.bytes) := by
          intro h; exact hnov ((Mem.overlaps_iff y cy'.w x w.bytes).mpr h)
        dsimp only; omega
  · rw [Mem.rd_wr_ne _ _ (Ne.symm hxa)] at hx
    by_cases hya : y = a
    · subst hya
      rw [Mem.rd_wr_eq] at hy; cases hy
      rw [Mem.rd_clear hsp8] at hx
      cases hmx : (m.splitPair y w).rd x with
      | none => simp [hmx] at hx
      | some cx' =>
        rw [hmx] at hx; dsimp only at hx
        split at hx
        · cases hx
        · rename_i hnov
          injection hx with hcx; subst hcx
          have hnot : ¬ (x < y + w.bytes ∧ y < x + cx'.w.bytes) := by
            intro h; exact hnov ((Mem.overlaps_iff x cx'.w y w.bytes).mpr h)
          dsimp only; omega
    · rw [Mem.rd_wr_ne _ _ (Ne.symm hya)] at hy
      exact hcl x y cx cy hx hy hne

theorem Mem.rd_store_self (m : Mem 𝕜) (a : Nat) (w : Width) (v : Val 𝕜) :
    (m.store a w v).rd a = some ⟨w, v⟩ := by
  simp [Mem.store, Mem.rd_wr_eq]

theorem Mem.load_store_self (m : Mem 𝕜) (a : Nat) (w : Width) (v : Val 𝕜) :
    (m.store a w v).load a w = some v := by
  simp [Mem.load, MemRead.load, MemRead.cellAt?, Mem.rd_store_self]

/-- Helper: when `a` is `w`-aligned and `w.double? = some d`, `a` is either `base` or `base + w.bytes`
where `base = a - a % d.bytes`, so `[a, a + w.bytes) ⊆ [base, base + d.bytes)`. -/
private theorem aligned_double_sub (a : Nat) {w d : Width} (hd : w.double? = some d) (hal : a % w.bytes = 0) :
    (a = a - a % d.bytes ∨ a = a - a % d.bytes + w.bytes) ∧
      a - a % d.bytes ≤ a ∧ a + w.bytes ≤ a - a % d.bytes + d.bytes := by
  have hdb : d.bytes = 2 * w.bytes := Width.bytes_of_double hd
  have hwpos : 0 < w.bytes := w.bytes_pos
  have hdpos : 0 < d.bytes := d.bytes_pos
  have hlt : a % d.bytes < d.bytes := Nat.mod_lt a hdpos
  have hle : a % d.bytes ≤ a := Nat.mod_le a d.bytes
  have hmodw : (a % d.bytes) % w.bytes = 0 := by
    have : w.bytes ∣ d.bytes := ⟨2, by omega⟩
    rw [Nat.mod_mod_of_dvd a this]; exact hal
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmodw
  have hq2 : q < 2 := by
    have : w.bytes * q < w.bytes * 2 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · refine ⟨Or.inl (by omega), by omega, by omega⟩
  · refine ⟨Or.inr (by omega), by omega, by omega⟩

/-- A `w`-aligned store at `a` preserves any existing cell `(b, c)` that is byte-disjoint from
`[a, a + w.bytes)`. -/
theorem Mem.rd_store_disjoint_cell {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) (hm8 : m.CellsLe8)
    {a b : Nat} {w : Width} {v : Val 𝕜} {c : Cell 𝕜}
    (hal : a % w.bytes = 0) (hb : m.rd b = some c)
    (hdisj : a + w.bytes ≤ b ∨ b + c.w.bytes ≤ a) :
    (m.store a w v).rd b = some c := by
  have hwpos := w.bytes_pos
  have hcpos := c.w.bytes_pos
  have hba : a ≠ b := by omega
  unfold Mem.store
  rw [Mem.rd_wr_ne _ _ hba, Mem.rd_clear (Mem.splitPair_cellsLe8 hm8 a w)]
  have hsp : (m.splitPair a w).rd b = some c := by
    unfold Mem.splitPair
    cases hd : w.double? with
    | none => exact hb
    | some d =>
      dsimp only
      set base := a - a % d.bytes
      cases hbase : m.rd base with
      | none => exact hb
      | some c0 =>
        cases c0 with
        | mk d' val =>
          cases val with
          | int _ | num _ _ => exact hb
          | pair lo hi =>
            by_cases hdeq : d' = d
            · rcases hdeq with rfl
              simp only [↓reduceIte]
              obtain ⟨_, hba1, hba2⟩ := aligned_double_sub a hd hal
              have hdb := Width.bytes_of_double hd
              have hb_ne1 : base ≠ b := by
                intro heq; subst heq
                rw [hb] at hbase; cases hbase
                dsimp only at hdisj; omega
              have hb_ne2 : base + w.bytes ≠ b := by
                intro heq; subst heq
                have hdis := hm base (base + w.bytes) ⟨d', .pair lo hi⟩ c hbase hb (by omega)
                simp only at hdis
                omega
              rw [Mem.rd_wr_ne _ _ hb_ne2, Mem.rd_wr_ne _ _ hb_ne1, hb]
            · simp only [hdeq, ↓reduceIte]; exact hb
  rw [hsp]; dsimp only
  have hnov : Mem.overlaps b c.w a w.bytes = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Mem.overlaps_iff] at h; omega
  simp [hnov]

/-- Two byte ranges `[a, a + na)` and `[b, b + nb)` are disjoint AND no existing cell in `m`
overlaps both ranges. -/
def RangesCellDisjoint (m : Mem 𝕜) (a na b nb : Nat) : Prop :=
  (a + na ≤ b ∨ b + nb ≤ a) ∧
  ∀ y c, m.rd y = some c →
    ¬ (Mem.overlaps y c.w a na = true ∧ Mem.overlaps y c.w b nb = true)

/-- Helper: cells of `m.splitPair a w` are either original cells of `m` or halves of a `d`-cell
of `m` containing `[a, a + w.bytes)`. -/
private theorem rd_splitPair_cases (m : Mem 𝕜) (a : Nat) (w : Width) (y : Nat) (c : Cell 𝕜)
    (hal : a % w.bytes = 0) (hy : (m.splitPair a w).rd y = some c) :
    m.rd y = some c ∨
    ∃ d lo hi, w.double? = some d ∧ m.rd (a - a % d.bytes) = some ⟨d, .pair lo hi⟩ ∧
      c.w = w ∧ (y = a - a % d.bytes ∨ y = a - a % d.bytes + w.bytes) ∧
      Mem.overlaps (a - a % d.bytes) d a w.bytes = true := by
  unfold Mem.splitPair at hy
  cases hd : w.double? with
  | none => rw [hd] at hy; exact Or.inl hy
  | some d =>
    rw [hd] at hy; dsimp only at hy
    set base := a - a % d.bytes
    cases hbase : m.rd base with
    | none => rw [hbase] at hy; exact Or.inl hy
    | some c0 =>
      rw [hbase] at hy
      cases c0 with
      | mk d' val =>
        cases val with
        | int _ | num _ _ => exact Or.inl hy
        | pair lo hi =>
          by_cases hdeq : d' = d
          · rcases hdeq with rfl
            simp only [↓reduceIte] at hy
            obtain ⟨_, hle1, hle2⟩ := aligned_double_sub a hd hal
            have hwpos := w.bytes_pos
            have hov : Mem.overlaps base d' a w.bytes = true := by
              rw [Mem.overlaps_iff]; omega
            by_cases h2 : base + w.bytes = y
            · subst h2; rw [Mem.rd_wr_eq] at hy; cases hy
              exact Or.inr ⟨d', lo, hi, rfl, hbase, rfl, Or.inr rfl, hov⟩
            · rw [Mem.rd_wr_ne _ _ h2] at hy
              by_cases h1 : base = y
              · subst h1; rw [Mem.rd_wr_eq] at hy; cases hy
                exact Or.inr ⟨d', lo, hi, rfl, hbase, rfl, Or.inl rfl, hov⟩
              · rw [Mem.rd_wr_ne _ _ h1] at hy
                exact Or.inl hy
          · simp only [hdeq, ↓reduceIte] at hy; exact Or.inl hy

/-- `RangesCellDisjoint` is inductively preserved by any aligned store `(a₁, w₁, v₁)` that is
cell-disjoint from `[b, b + nb)`. -/
theorem Mem.store_rangesCellDisjoint {m : Mem 𝕜} (hm8 : m.CellsLe8)
    {a₁ a₂ b na₂ nb : Nat} {w₁ : Width} {v₁ : Val 𝕜}
    (hal₁ : a₁ % w₁.bytes = 0)
    (h₁ : RangesCellDisjoint m a₁ w₁.bytes b nb)
    (h₂ : RangesCellDisjoint m a₂ na₂ b nb) :
    RangesCellDisjoint (m.store a₁ w₁ v₁) a₂ na₂ b nb := by
  refine ⟨h₂.1, fun y c hy ⟨hova, hovb⟩ => ?_⟩
  unfold Mem.store at hy
  by_cases hya : a₁ = y
  · subst hya
    rw [Mem.rd_wr_eq] at hy; cases hy
    obtain ⟨hb1, hb2⟩ := (Mem.overlaps_iff _ _ _ _).mp hovb
    rcases h₁.1 with h | h <;> dsimp only at hb1 hb2 <;> omega
  · rw [Mem.rd_wr_ne _ _ hya, Mem.rd_clear (Mem.splitPair_cellsLe8 hm8 a₁ w₁)] at hy
    cases hsp : (m.splitPair a₁ w₁).rd y with
    | none => simp [hsp] at hy
    | some c' =>
      rw [hsp] at hy; dsimp only at hy
      split at hy
      · cases hy
      · injection hy with hc; subst hc
        rcases rd_splitPair_cases m a₁ w₁ y c' hal₁ hsp with hmrd | ⟨d, lo, hi, hd, hbase, hcw, hypos, hovBaseA1⟩
        · exact h₂.2 y c' hmrd ⟨hova, hovb⟩
        · have hdb := Width.bytes_of_double hd
          obtain ⟨hb1, hb2⟩ := (Mem.overlaps_iff _ _ _ _).mp hovb
          rw [hcw] at hb2
          have hovBaseB : Mem.overlaps (a₁ - a₁ % d.bytes) d b nb = true := by
            rw [Mem.overlaps_iff]
            rcases hypos with rfl | rfl <;> omega
          exact h₁.2 _ ⟨d, .pair lo hi⟩ hbase ⟨hovBaseA1, hovBaseB⟩

private theorem zeroAt_go_congr {m₁ m₂ : Mem 𝕜} {a n : Nat}
    (h : ∀ y, a ≤ y → y < a + n → m₁.rd y = m₂.rd y) :
    ∀ fuel k, MemRead.zeroAt.go m₁ a n fuel k = MemRead.zeroAt.go m₂ a n fuel k
  | 0, _ => rfl
  | fuel + 1, k => by
    unfold MemRead.zeroAt.go
    by_cases hnk : n ≤ k
    · simp [hnk]
    · simp only [hnk, ↓reduceIte]
      have hlt : a + k < a + n := by omega
      have hrd : MemRead.rd m₁ (a + k) = MemRead.rd m₂ (a + k) := h (a + k) (by omega) hlt
      rw [hrd]
      cases MemRead.rd m₂ (a + k) with
      | none => rfl
      | some c =>
        cases c with
        | mk cw v =>
          cases v with
          | int z =>
            by_cases hz : z = 0
            · subst hz; simp [zeroAt_go_congr h fuel (k + cw.bytes)]
            · simp [hz]
          | num _ _ | pair _ _ => rfl

private theorem loadParts_congr {m₁ m₂ : Mem 𝕜} :
    ∀ fuel (a : Nat) (w : Width),
      (∀ y, a ≤ y → y < a + w.bytes → m₁.rd y = m₂.rd y) →
      MemRead.loadParts m₁ fuel a w = MemRead.loadParts m₂ fuel a w
  | 0, _, _, _ => rfl
  | fuel + 1, a, w, h => by
    unfold MemRead.loadParts
    cases hh : w.half? with
    | none => rfl
    | some hw =>
      have hwb : w.bytes = 2 * hw.bytes := by
        cases w <;> cases hw <;> simp_all [Width.half?, Width.bytes]
      have hpos := hw.bytes_pos
      have h1 : ∀ y, a ≤ y → y < a + hw.bytes → m₁.rd y = m₂.rd y := fun y hy1 hy2 => h y hy1 (by omega)
      have h2 : ∀ y, a + hw.bytes ≤ y → y < a + hw.bytes + hw.bytes → m₁.rd y = m₂.rd y :=
        fun y hy1 hy2 => h y (by omega) (by omega)
      have hc1 : MemRead.cellAt? m₁ a hw = MemRead.cellAt? m₂ a hw := by
        simp [MemRead.cellAt?, h1 a (le_refl _) (by omega)]
      have hc2 : MemRead.cellAt? m₁ (a + hw.bytes) hw = MemRead.cellAt? m₂ (a + hw.bytes) hw := by
        simp [MemRead.cellAt?, h2 (a + hw.bytes) (le_refl _) (by omega)]
      have hp1 := loadParts_congr fuel a hw h1
      have hp2 := loadParts_congr fuel (a + hw.bytes) hw h2
      simp only [Option.bind_eq_bind, Option.bind_some, Option.orElse_eq_orElse, hc1, hc2, hp1, hp2]

/-- `Mem.load` at `(b, w')` depends only on `rd` at addresses in `[b, b + w'.bytes)` and
`cellAt?` at aligned enclosing wider-cell bases. -/
theorem Mem.load_congr {m₁ m₂ : Mem 𝕜} {b : Nat} {w' : Width}
    (hin : ∀ y, b ≤ y → y < b + w'.bytes → m₁.rd y = m₂.rd y)
    (hwider : ∀ d c, (d, c) ∈ w'.wider → b % c.bytes % w'.bytes = 0 →
      MemRead.cellAt? m₁ (b - b % c.bytes) c = MemRead.cellAt? m₂ (b - b % c.bytes) c) :
    m₁.load b w' = m₂.load b w' := by
  have hwpos := w'.bytes_pos
  have hc0 : MemRead.cellAt? m₁ b w' = MemRead.cellAt? m₂ b w' := by
    simp [MemRead.cellAt?, hin b (le_refl _) (by omega)]
  have hz0 : MemRead.zeroAt m₁ b w'.bytes = MemRead.zeroAt m₂ b w'.bytes :=
    zeroAt_go_congr hin (w'.bytes + 1) 0
  have hhalf : (do let h ← w'.half?
                   let lo ← MemRead.cellAt? m₁ b h
                   let hi ← MemRead.cellAt? m₁ (b + h.bytes) h
                   pure (Val.pair lo hi) : Option (Val 𝕜)) =
               (do let h ← w'.half?
                   let lo ← MemRead.cellAt? m₂ b h
                   let hi ← MemRead.cellAt? m₂ (b + h.bytes) h
                   pure (Val.pair lo hi)) := by
    cases hh : w'.half? with
    | none => rfl
    | some h =>
      have hwb : w'.bytes = 2 * h.bytes := by
        cases w' <;> cases h <;> simp_all [Width.half?, Width.bytes]
      have hpos := h.bytes_pos
      have hlo : MemRead.cellAt? m₁ b h = MemRead.cellAt? m₂ b h := by
        simp [MemRead.cellAt?, hin b (le_refl _) (by omega)]
      have hhi : MemRead.cellAt? m₁ (b + h.bytes) h = MemRead.cellAt? m₂ (b + h.bytes) h := by
        simp [MemRead.cellAt?, hin (b + h.bytes) (by omega) (by omega)]
      simp [hlo, hhi]
  have hfind : w'.wider.findSome? (fun x =>
      if b % x.2.bytes % w'.bytes = 0 then
        (MemRead.cellAt? m₁ (b - b % x.2.bytes) x.2).bind fun v =>
          Val.partAt x.1 (b % x.2.bytes / w'.bytes) v <|> Val.intSliceAt x.1 x.2 w' (b % x.2.bytes / w'.bytes) v
      else none) =
    w'.wider.findSome? (fun x =>
      if b % x.2.bytes % w'.bytes = 0 then
        (MemRead.cellAt? m₂ (b - b % x.2.bytes) x.2).bind fun v =>
          Val.partAt x.1 (b % x.2.bytes / w'.bytes) v <|> Val.intSliceAt x.1 x.2 w' (b % x.2.bytes / w'.bytes) v
      else none) := by
    suffices ∀ l : List (Nat × Width), (∀ x ∈ l, x ∈ w'.wider) →
        l.findSome? (fun x =>
          if b % x.2.bytes % w'.bytes = 0 then
            (MemRead.cellAt? m₁ (b - b % x.2.bytes) x.2).bind fun v =>
              Val.partAt x.1 (b % x.2.bytes / w'.bytes) v <|> Val.intSliceAt x.1 x.2 w' (b % x.2.bytes / w'.bytes) v
          else none) =
        l.findSome? (fun x =>
          if b % x.2.bytes % w'.bytes = 0 then
            (MemRead.cellAt? m₂ (b - b % x.2.bytes) x.2).bind fun v =>
              Val.partAt x.1 (b % x.2.bytes / w'.bytes) v <|> Val.intSliceAt x.1 x.2 w' (b % x.2.bytes / w'.bytes) v
          else none) from this w'.wider (fun _ h => h)
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.findSome?_cons]
      have hx := hl x List.mem_cons_self
      have hrest := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      by_cases hmod : b % x.2.bytes % w'.bytes = 0
      · simp only [hmod, ↓reduceIte, hwider x.1 x.2 hx hmod]
        cases (MemRead.cellAt? m₂ (b - b % x.2.bytes) x.2).bind (fun v =>
            Val.partAt x.1 (b % x.2.bytes / w'.bytes) v <|> Val.intSliceAt x.1 x.2 w' (b % x.2.bytes / w'.bytes) v)
        · exact hrest
        · rfl
      · simp only [hmod, ↓reduceIte]; exact hrest
  have hp0 := loadParts_congr (m₁ := m₁) (m₂ := m₂) 4 b w' hin
  simp only [Mem.load, MemRead.load, hc0, hz0, hhalf, hfind, hp0]

/-- Key `ReadsSeeInitial` memory lemma: an aligned store at `(a, w)` does not change `load` at
`(b, w')` whenever `[a, a + w.bytes)` and `[b, b + w'.bytes)` are cell-disjoint in `m`. -/
theorem Mem.load_store_disjoint {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) (hm8 : m.CellsLe8)
    {a b : Nat} {w w' : Width} {v : Val 𝕜}
    (hal : a % w.bytes = 0)
    (hdisj : RangesCellDisjoint m a w.bytes b w'.bytes) :
    (m.store a w v).load b w' = m.load b w' := by
  have hwpos := w.bytes_pos
  have hw'pos := w'.bytes_pos
  apply Mem.load_congr
  · -- Part 1: `y ∈ [b, b + w'.bytes)`
    intro y hy1 hy2
    have hya : a ≠ y := by rcases hdisj.1 with h | h <;> omega
    unfold Mem.store
    rw [Mem.rd_wr_ne _ _ hya, Mem.rd_clear (Mem.splitPair_cellsLe8 hm8 a w)]
    have hsp : (m.splitPair a w).rd y = m.rd y := by
      unfold Mem.splitPair
      cases hd : w.double? with
      | none => rfl
      | some d =>
        dsimp only
        set base := a - a % d.bytes
        cases hbase : m.rd base with
        | none => rfl
        | some c0 =>
          cases c0 with
          | mk d' val =>
            cases val with
            | int _ | num _ _ => rfl
            | pair lo hi =>
              by_cases hdeq : d' = d
              · rcases hdeq with rfl
                simp only [↓reduceIte]
                obtain ⟨_, hle1, hle2⟩ := aligned_double_sub a hd hal
                have hdb := Width.bytes_of_double hd
                have hovBaseA : Mem.overlaps base d' a w.bytes = true := by
                  rw [Mem.overlaps_iff]; omega
                have hne1 : base ≠ y := by
                  intro heq; subst heq
                  have hovBaseB : Mem.overlaps base d' b w'.bytes = true := by
                    rw [Mem.overlaps_iff]; omega
                  exact hdisj.2 base ⟨d', .pair lo hi⟩ hbase ⟨hovBaseA, hovBaseB⟩
                have hne2 : base + w.bytes ≠ y := by
                  intro heq; subst heq
                  have hovBaseB : Mem.overlaps base d' b w'.bytes = true := by
                    rw [Mem.overlaps_iff]; omega
                  exact hdisj.2 base ⟨d', .pair lo hi⟩ hbase ⟨hovBaseA, hovBaseB⟩
                rw [Mem.rd_wr_ne _ _ hne2, Mem.rd_wr_ne _ _ hne1]
              · simp only [hdeq, ↓reduceIte]
    rw [hsp]
    cases hrd : m.rd y with
    | none => rfl
    | some c =>
      dsimp only
      have hnov : Mem.overlaps y c.w a w.bytes = false := by
        cases hov : Mem.overlaps y c.w a w.bytes with
        | false => rfl
        | true =>
          exfalso
          have hovb : Mem.overlaps y c.w b w'.bytes = true := by
            rw [Mem.overlaps_iff]; have := c.w.bytes_pos; omega
          exact hdisj.2 y c hrd ⟨hov, hovb⟩
      simp [hnov]
  · -- Part 2: wider cell base `y = b - b % c.bytes` for `(d, c) ∈ w'.wider`
    intro d c hmem hmod
    obtain ⟨hcb, hd0⟩ := Width.bytes_of_wider hmem
    have hcpos := c.bytes_pos
    set y := b - b % c.bytes
    have hy_le_b : y ≤ b := Nat.sub_le _ _
    have hb_lt_yc : b + w'.bytes ≤ y + c.bytes := by
      have hlt : b % c.bytes < c.bytes := Nat.mod_lt b hcpos
      have hdvd : w'.bytes ∣ c.bytes := ⟨2 ^ d, by rw [hcb, Nat.mul_comm]⟩
      have hmodle := Nat.mod_le b c.bytes
      have hcd : c.bytes % w'.bytes = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have := MemRead.add_le_of_mod_eq_zero hmod hcd hlt
      omega
    have hov_yc_b : Mem.overlaps y c b w'.bytes = true := by
      rw [Mem.overlaps_iff]; omega
    by_cases hya : a = y
    · have hwc : w ≠ c := by
        intro heq; subst heq
        rcases hdisj.1 with h | h <;> omega
      have hlhs : MemRead.cellAt? (m.store a w v) y c = none := by
        rw [← hya]; simp [MemRead.cellAt?, Mem.rd_store_self, hwc]
      have hrhs : MemRead.cellAt? m y c = none := by
        unfold MemRead.cellAt?
        simp only [Mem.memRead_rd]
        cases hrd : m.rd y with
        | none => rfl
        | some ca =>
          dsimp only
          by_cases hca : ca.w = c
          · exfalso
            have hovA : Mem.overlaps y ca.w a w.bytes = true := by
              rw [Mem.overlaps_iff, hca]; omega
            have hovB : Mem.overlaps y ca.w b w'.bytes = true := by
              rw [hca]; exact hov_yc_b
            exact hdisj.2 y ca hrd ⟨hovA, hovB⟩
          · simp [hca]
      rw [hlhs, hrhs]
    · unfold MemRead.cellAt?
      simp only [Mem.memRead_rd]
      unfold Mem.store
      rw [Mem.rd_wr_ne _ _ hya, Mem.rd_clear (Mem.splitPair_cellsLe8 hm8 a w)]
      by_cases hsp_eq : (m.splitPair a w).rd y = m.rd y
      · rw [hsp_eq]
        cases hrd : m.rd y with
        | none => rfl
        | some cy =>
          dsimp only
          by_cases hcy : cy.w = c
          · have hnov : Mem.overlaps y cy.w a w.bytes = false := by
              cases hov : Mem.overlaps y cy.w a w.bytes with
              | false => rfl
              | true =>
                exfalso
                exact hdisj.2 y cy hrd ⟨hov, hcy ▸ hov_yc_b⟩
            simp [hnov]
          · by_cases hov : Mem.overlaps y cy.w a w.bytes = true
            · simp [hov, hcy]
            · simp [hov, hcy]
      · have hsp_some : ∃ c0, (m.splitPair a w).rd y = some c0 := by
          cases hs : (m.splitPair a w).rd y with
          | some c0 => exact ⟨c0, rfl⟩
          | none =>
            exfalso
            unfold Mem.splitPair at hs hsp_eq
            cases hd0' : w.double? with
            | none => rw [hd0'] at hsp_eq; exact hsp_eq rfl
            | some d0 =>
              rw [hd0'] at hs hsp_eq; dsimp only at hs hsp_eq
              cases hbase : m.rd (a - a % d0.bytes) with
              | none => rw [hbase] at hsp_eq; exact hsp_eq rfl
              | some cb =>
                rw [hbase] at hs hsp_eq
                cases cb with
                | mk d' val =>
                  cases val with
                  | int _ | num _ _ => exact hsp_eq rfl
                  | pair lo hi =>
                    by_cases hdeq : d' = d0
                    · rcases hdeq with rfl; simp only [↓reduceIte] at hs hsp_eq
                      by_cases h2 : a - a % d'.bytes + w.bytes = y
                      · rw [h2, Mem.rd_wr_eq] at hs; cases hs
                      · rw [Mem.rd_wr_ne _ _ h2] at hs hsp_eq
                        by_cases h1 : a - a % d'.bytes = y
                        · rw [h1, Mem.rd_wr_eq] at hs; cases hs
                        · rw [Mem.rd_wr_ne _ _ h1] at hsp_eq; exact hsp_eq rfl
                    · simp only [hdeq, ↓reduceIte] at hsp_eq; simp at hsp_eq
        obtain ⟨c0, hc0⟩ := hsp_some
        rcases rd_splitPair_cases m a w y c0 hal hc0 with hmrd | ⟨d0, lo, hi, hd0', hbase, hc0w, hypos, hovBaseA⟩
        · exact absurd (hc0.trans hmrd.symm) hsp_eq
        · have hd0b := Width.bytes_of_double hd0'
          have hwc : w ≠ c := by
            intro heq; subst heq
            have hovBaseB : Mem.overlaps (a - a % d0.bytes) d0 b w'.bytes = true := by
              rw [Mem.overlaps_iff]
              rcases hypos with hy0 | hy0 <;> omega
            exact hdisj.2 _ ⟨d0, .pair lo hi⟩ hbase ⟨hovBaseA, hovBaseB⟩
          rw [hc0]; dsimp only
          have hlhs : (match if Mem.overlaps y c0.w a w.bytes = true then none else some c0 with
              | some cx => if cx.w = c then some cx.v else none
              | none => none) = none := by
            by_cases hov : Mem.overlaps y c0.w a w.bytes = true
            · simp only [hov, ↓reduceIte]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hov)]
              simp only [hc0w, hwc, ↓reduceIte]
          trans none
          · exact hlhs
          · symm
            rcases hypos with hy0 | hy0
            · rw [hy0, hbase]; dsimp only
              have hd0c : d0 ≠ c := by
                intro heq; subst heq
                exact hdisj.2 _ ⟨d0, .pair lo hi⟩ hbase ⟨hovBaseA, hy0 ▸ hov_yc_b⟩
              simp [hd0c]
            · have hnone : m.rd (a - a % d0.bytes + w.bytes) = none :=
                MemRead.rd_inside_none hm hbase (by omega) (by dsimp only; omega)
              rw [hy0, hnone]

/-- Frame preservation under an aligned store: if `b` is at least disjoint from `[a, a + 8)` on
the right (`a + 8 ≤ b`) or ends by `a` (`b + w.bytes ≤ a`), AND no existing cell in `m` overlaps
both `[b, b + w.bytes)` and byte `a`, then `(m.store b w v).rd a = m.rd a`. -/
theorem Mem.rd_store_frame {m : Mem 𝕜} (hm8 : m.CellsLe8) {a b : Nat} {w : Width} {v : Val 𝕜}
    (hal : b % w.bytes = 0)
    (hfar : b + w.bytes ≤ a ∨ a + 8 ≤ b)
    (hdisj : RangesCellDisjoint m b w.bytes a 1) :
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
              obtain ⟨_, hle1, hle2⟩ := aligned_double_sub b hd hal
              have hdb := Width.bytes_of_double hd
              have hovBaseB : Mem.overlaps base d' b w.bytes = true := by
                rw [Mem.overlaps_iff]; omega
              have hne1 : base ≠ a := by
                intro heq; subst heq
                have hovA : Mem.overlaps base d' base 1 = true := by
                  rw [Mem.overlaps_iff]; have := d'.bytes_pos; omega
                exact hdisj.2 base ⟨d', .pair lo hi⟩ hbase ⟨hovBaseB, hovA⟩
              have hne2 : base + w.bytes ≠ a := by
                intro heq; subst heq
                have hovA : Mem.overlaps base d' (base + w.bytes) 1 = true := by
                  rw [Mem.overlaps_iff]; omega
                exact hdisj.2 base ⟨d', .pair lo hi⟩ hbase ⟨hovBaseB, hovA⟩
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

/-- Convenience lemma: if `b + w.bytes + 7 ≤ a ∨ a + 8 ≤ b`, then `RangesCellDisjoint m b w.bytes a 1`
holds automatically for ANY memory `m` with `CellsLe8 m`. -/
theorem rangesCellDisjoint_of_far {m : Mem 𝕜} (hm8 : m.CellsLe8) {a b : Nat} {w : Width}
    (hfar : b + w.bytes + 7 ≤ a ∨ a + 8 ≤ b) :
    RangesCellDisjoint m b w.bytes a 1 := by
  have hwpos := w.bytes_pos
  refine ⟨by omega, fun y c hy ⟨h1, h2⟩ => ?_⟩
  obtain ⟨h1a, h1b⟩ := (Mem.overlaps_iff _ _ _ _).mp h1
  obtain ⟨h2a, h2b⟩ := (Mem.overlaps_iff _ _ _ _).mp h2
  have hc8 := hm8 y c hy
  omega

/-- Convenience lemma: if `m.rd a = some c` and `CellsDisjoint m` and `CellsLe8 m` and
`b + w.bytes ≤ a ∨ a + 8 ≤ b`, then `RangesCellDisjoint m b w.bytes a 1` holds automatically. -/
theorem rangesCellDisjoint_of_some_cell {m : Mem 𝕜} (hm : MemRead.CellsDisjoint m) (hm8 : m.CellsLe8)
    {a b : Nat} {w : Width} {c : Cell 𝕜}
    (ha : m.rd a = some c) (hfar : b + w.bytes ≤ a ∨ a + 8 ≤ b) :
    RangesCellDisjoint m b w.bytes a 1 := by
  have hcpos := c.w.bytes_pos
  refine ⟨by omega, fun y cy hy ⟨h1, h2⟩ => ?_⟩
  obtain ⟨h1a, h1b⟩ := (Mem.overlaps_iff _ _ _ _).mp h1
  obtain ⟨h2a, h2b⟩ := (Mem.overlaps_iff _ _ _ _).mp h2
  by_cases hya : y = a
  · subst hya
    have hc8 := hm8 y cy hy
    omega
  · rcases hm y a cy c hy ha hya with h | h <;> omega

end MemLaws

/-! ## 2. Single-Step Value-Level Load, Store, and Global-Memory Frame Soundness -/

section SingleStepGlobal
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Value-level thread environment for thread `tid` of launch `L`: unlike integer-only
`StepSound.ThreadEnv`, `.param` bindings preserve exact `Val 𝕜` values (`Val.int`, `Val.num`,
`Val.pair`), matching `PtxSem.Semantics.exec` and `PostBridge.valThreadEnv`. -/
structure ThreadEnvVal (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) : Prop where
  paramVal : ∀ off w v, envV (.param off w) = some v → L.param.load off w = some v ∧ v.IntFits w
  memReadNone : ∀ site j, envV (.memRead site j) = none

/-- Helper: `SymTerm.mk1 (.initCell w) x` either collapses `.unknown` to `.unknown` or stays
`.app1 (.initCell w) x`. -/
private theorem mk1_initCell_cases (w : Width) (x : SymTerm) :
    (x = .unknown ∧ SymTerm.mk1 (.initCell w) x = .unknown) ∨
    (x ≠ .unknown ∧ SymTerm.mk1 (.initCell w) x = .app1 (.initCell w) x) := by
  cases x with
  | unknown => exact Or.inl ⟨rfl, rfl⟩
  | const _ => exact Or.inr ⟨by simp, by simp [SymTerm.mk1, Fn1.eval, Fn1.isData, Fn1.uninterpreted]⟩
  | var _ => exact Or.inr ⟨by simp, rfl⟩
  | app1 g _ => exact Or.inr ⟨by simp, by cases g <;> simp [SymTerm.mk1, SymTerm.laneHalf, SymTerm.truncOfZext]⟩
  | app2 g _ _ =>
    exact Or.inr ⟨by simp, by
      cases g with
      | ibin op _ => cases op <;> simp [SymTerm.mk1, SymTerm.halfOfOr]
      | _ => simp [SymTerm.mk1, SymTerm.halfOfPack, SymTerm.laneHalf]⟩
  | app3 g _ _ _ => exact Or.inr ⟨by simp, by cases g <;> simp [SymTerm.mk1, SymTerm.laneHalf]⟩

/-- Helper: widening an atomic symbolic term (`var` or `app1 (.initCell _) _`) from `t.width` to
register width `w` preserves `ReadsVal`. -/
theorem readsVal_widen_atomic {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {w : Width} {x : SymTerm} {v v' : Val 𝕜}
    (hatom : (∃ var, x = .var var) ∨ (∃ w0 a, x = .app1 (.initCell w0) a))
    (hx : ReadsValDirect envV M₀ (.bits t.width) x v)
    (hw : t.widen w v = some v') :
    ReadsVal envV M₀ (.bits w)
      (if w = t.width then x else SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w) x) v' := by
  by_cases hweq : w = t.width
  · subst hweq
    simp only [↓reduceIte]
    simp only [ITy.widen, ↓reduceIte, Option.some.injEq] at hw
    subst hw
    apply readsValBits_of_app1_eq hx
    · intro _
      rcases hatom with ⟨var, rfl⟩ | ⟨w0, a, rfl⟩ <;>
        exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
               by simp [SymTerm.mk1, SymTerm.truncOfZext],
               by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
    · intro _
      rcases hatom with ⟨var, rfl⟩ | ⟨w0, a, rfl⟩ <;>
        exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
               by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
    · intro _
      rcases hatom with ⟨var, rfl⟩ | ⟨w0, a, rfl⟩ <;>
        exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
               by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
  · simp only [hweq, ↓reduceIte]
    have hmk : SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w) x =
        .app1 (.cvt (t.basic = .s) t.width false w w) x := by
      rcases hatom with ⟨var, rfl⟩ | ⟨w0, a, rfl⟩ <;> simp [SymTerm.mk1, SymTerm.truncOfZext]
    apply readsValBits_of_app1_eq
    · intro u hu
      rw [hmk] at hu
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ux, hux, hf⟩ := hu
      obtain ⟨hag, hfit⟩ := hx ux hux
      cases ux with
      | int z =>
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq] at hf
        subst hf
        have hv_bits := hag.bits_eq
        simp only [Val.bits?] at hv_bits
        cases v with
        | int zv =>
          simp only [Val.bits?, Option.some.injEq] at hv_bits
          subst hv_bits
          simp only [ITy.widen, hweq, ↓reduceIte] at hw
          split_ifs at hw with hlt
          injection hw with hw; subst hw
          have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
          have hzmod : z % 2 ^ t.width.bits = z := Int.emod_eq_of_lt hfit.1 hfit.2
          have hread : t.read z = if decide (t.basic = .s) = true then toSigned t.width z else z := by
            simp [ITy.read]
          simp only [false_and, ↓reduceIte, hzmod, Int.emod_emod, ← hread]
          exact ⟨.refl w _, Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
        | num _ _ | pair _ _ => simp [ITy.widen, hweq] at hw
      | num _ _ | pair _ _ =>
        simp [Fn1.evalVal, Fn1.instr] at hf
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
        by simp [SymTerm.mk1, SymTerm.truncOfZext], by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
        by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩
    · intro _; rw [hmk]; exact ⟨by simp [SymTerm.mk1, SymTerm.truncOfZext],
        by simp [SymTerm.mk1, SymTerm.truncOfZext]⟩

/-- Value-level soundness of `SymRegs.paramValue`: supports integer, float (`Val.num`), and
packed (`Val.pair`) kernel parameters natively! -/
theorem readsVal_paramValue {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hL : ThreadEnvVal L tid envV) {t : ITy} {w : Width} {A : SymTerm} {p₀ part : Nat}
    {v v' : Val 𝕜}
    (hA : ∀ p, A = .const p → p₀ = p.toNat)
    (hv : L.param.load (p₀ + part * t.width.bytes) t.width = some v)
    (hw : t.widen w v = some v') :
    ReadsVal envV M₀ (.bits w) (SymRegs.paramValue t w A part) v' := by
  unfold SymRegs.paramValue
  cases A with
  | const p =>
    dsimp only
    have hp₀ := hA p rfl
    have hdir : ReadsValDirect envV M₀ (.bits t.width)
        (.var (.param (p.toNat + part * t.width.bytes) t.width)) v := by
      intro u hu
      simp only [SymTerm.evalVal] at hu
      obtain ⟨hld, hfit⟩ := hL.paramVal _ _ u hu
      rw [← hp₀, hv, Option.some.injEq] at hld
      subst hld
      exact ⟨.refl _ _, hfit⟩
    exact readsVal_widen_atomic (Or.inl ⟨_, rfl⟩) hdir hw
  | var _ | unknown | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
    exact ReadsVal.unknown envV M₀ (.bits w) v'

/-- Value-level soundness of `ld.param` (works for float, int, and packed `.param`s). -/
theorem step_ld_param_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hL : ThreadEnvVal L tid envV) {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {d : Reg (.bits w)} {a : Address Space.param.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .param a = some p → ∀ c, r.addr a = .const c → p = c.toNat)
    (h : exec L tid (.ld .param t w d a) th sh = .next th' sh') :
    (r.step L (.ld .param t w d a) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  cases ha : th.addrIn? .param a with
  | none => simp [ha] at h
  | some p =>
    simp only [ha, Launch.placeOf, withSome, Launch.spaceAt, Launch.read, reduceCtorEq,
      false_and, ↓reduceIte] at h
    by_cases hmod : p % t.width.bytes = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      cases hld : L.param.load p t.width with
      | none => simp [hld] at h
      | some v =>
        simp only [hld] at h
        obtain ⟨vw, hvw, h⟩ := withSome_next h
        cases h
        exact hr.set d (readsVal_paramValue hL (haddr p ha) (by simpa using hld) hvw)
    · simp [hmod] at h

/-- Helper for folding vector loads into `SymRegs` and `Thread`. -/
private theorem describesVal_foldl_ldv {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {w : Width}
    (termOf : Nat → SymTerm) :
    ∀ (ds : List (Reg (.bits w))) (vs : List (Val 𝕜)) (n : Nat) (r : SymRegs) (th : Thread 𝕜)
      (hl : vs.length = ds.length),
      (∀ j (hj : j < ds.length), ReadsVal envV M₀ (.bits w) (termOf (n + j)) (vs[j]'(by omega))) →
      r.DescribesVal envV M₀ th.regs →
      ((ds.zipIdx n).foldl (fun r (d, j) => r.set (.bits w) d.idx (termOf j)) r).DescribesVal envV M₀
        ((ds.zip vs).foldl (fun th (r, v) => th.set r v) th).regs
  | [], _, _, _, _, _, _, hr => by simpa using hr
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | d :: ds, v :: vs, n, r, th, hl, hv, hr => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.zip_cons_cons]
    apply describesVal_foldl_ldv termOf ds vs (n + 1) _ _ (by simpa using hl)
    · intro j hj
      have h1 := hv (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
    · have h0 := hv 0 (by simp)
      simp only [Nat.add_zero] at h0
      exact hr.set d h0

/-- Value-level soundness of `ld.v2/v4.param` (works for float, int, and packed `.param`s). -/
theorem step_ldv_param_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hL : ThreadEnvVal L tid envV) {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {ds : List (Reg (.bits w))} {a : Address Space.param.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .param a = some p → ∀ c, r.addr a = .const c → p = c.toNat)
    (h : exec L tid (.ldv .param t w ds a) th sh = .next th' sh') :
    (r.step L (.ldv .param t w ds a) site).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  cases ha : th.addrIn? .param a with
  | none => simp [ha] at h
  | some p =>
    simp only [ha, Launch.placeOf, withSome, Launch.spaceAt, Launch.read, reduceCtorEq,
      false_and, ↓reduceIte] at h
    by_cases hmod : p % (ds.length * t.width.bytes) = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      cases hld : (List.range ds.length).mapM (fun i => L.param.load (p + i * t.width.bytes) t.width) with
      | none => simp [hld] at h
      | some vs =>
        simp only [hld] at h
        obtain ⟨vs', hvs', h⟩ := withSome_next h
        cases h
        obtain ⟨hl, hldi⟩ := List.mapM_option_some hld
        obtain ⟨hl', hwdi⟩ := List.mapM_option_some hvs'
        simp only [List.length_range] at hl
        simp only [SymRegs.step]
        apply describesVal_foldl_ldv (SymRegs.paramValue t w (r.addr a)) ds vs' 0 r th (by omega)
        · intro j hj
          have h1 := hldi j (by simpa using hj)
          have h2 := hwdi j (by omega)
          simp only [List.getElem_range] at h1
          rw [Nat.zero_add]
          exact readsVal_paramValue hL (haddr p ha) h1 h2
        · exact hr
    · simp [hmod] at h

/-- The symbolic address term for element `part` of a global load at base address term `A`. -/
def vecCellTerm (A : SymTerm) (t : ITy) (part : Nat) : SymTerm :=
  if part = 0 then A else SymTerm.mk2 (.ibin .add ⟨.b, .w64⟩) A (.const (part * t.width.bytes))

/-- Value-level soundness of `SymRegs.globalLoadValue` (weak load, any vector element `part`),
resolving the exact `initCell` gap behind `StepSound.lean`'s `sorry`s with zero `sorry`. -/
theorem readsVal_globalLoadValue_weak {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {site part : Nat} {t : ITy} {w : Width} {A : SymTerm} {p : Nat} {v v' : Val 𝕜}
    (hcell : ∀ u, (vecCellTerm A t part).evalVal envV M₀ = some u → u = .int p)
    (hM0 : M₀.load p t.width = some v)
    (hfit : v.IntFits t.width)
    (hmemRead : envV (.memRead site part) = none)
    (hw : t.widen w v = some v') :
    ReadsVal envV M₀ (.bits w) (SymRegs.globalLoadValue site part t w A (strong := false)) v' := by
  simp only [SymRegs.globalLoadValue, Bool.not_false, Bool.true_and, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rcases mk1_initCell_cases t.width (vecCellTerm A t part) with ⟨hunk, hmk⟩ | ⟨_, hmk⟩
    · change ReadsVal envV M₀ (.bits w)
        (if w = t.width then SymTerm.mk1 (.initCell t.width) (vecCellTerm A t part)
         else SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w)
           (SymTerm.mk1 (.initCell t.width) (vecCellTerm A t part))) v'
      rw [hmk]
      by_cases hweq : w = t.width
      · simp only [hweq, ↓reduceIte]; exact ReadsVal.unknown envV M₀ (.bits w) v'
      · simp only [hweq, ↓reduceIte, SymTerm.mk1]; exact ReadsVal.unknown envV M₀ (.bits w) v'
    · change ReadsVal envV M₀ (.bits w)
        (if w = t.width then SymTerm.mk1 (.initCell t.width) (vecCellTerm A t part)
         else SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w)
           (SymTerm.mk1 (.initCell t.width) (vecCellTerm A t part))) v'
      rw [hmk]
      have hdir : ReadsValDirect envV M₀ (.bits t.width) (.app1 (.initCell t.width) (vecCellTerm A t part)) v := by
        intro u hu
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, hua, hf⟩ := hu
        have := hcell ua hua
        subst this
        simp only [Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hM0, Option.some.injEq] at hf
        subst hf
        exact ⟨.refl _ _, hfit⟩
      exact readsVal_widen_atomic (Or.inr ⟨t.width, vecCellTerm A t part, rfl⟩) hdir hw
  · apply readsValBits_of_app1_eq
    · intro u hu; simp [SymTerm.evalVal, hmemRead] at hu
    · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
    · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
    · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩

/-- Value-level soundness of `ld.v2/v4.global` (weak load reading initial memory `M₀`), zero `sorry`. -/
theorem step_ldv_global_weak_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hL : ThreadEnvVal L tid envV) {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {ds : List (Reg (.bits w))} {a : Address Space.global.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .global a = some p → ∀ j < ds.length,
      ∀ u, (vecCellTerm (r.addr a) t j).evalVal envV M₀ = some u → u = .int (p + j * t.width.bytes))
    (hunmod : ∀ p : Nat, th.addrIn? .global a = some p → ∀ j < ds.length,
      sh.global.load (p + j * t.width.bytes) t.width = M₀.load (p + j * t.width.bytes) t.width)
    (hfitM0 : ∀ p v, M₀.load p t.width = some v → v.IntFits t.width)
    (h : exec L tid (.ldv .global t w ds a) th sh = .next th' sh') :
    (r.step L (.ldv .global t w ds a) site (strong := false)).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  cases ha : th.addrIn? .global a with
  | none => simp [ha] at h
  | some p =>
    simp only [ha, Launch.placeOf, withSome, Launch.spaceAt, Launch.read, reduceCtorEq,
      false_and, ↓reduceIte] at h
    by_cases hmod : p % (ds.length * t.width.bytes) = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      cases hld : (List.range ds.length).mapM (fun i => sh.global.load (p + i * t.width.bytes) t.width) with
      | none => simp [hld] at h
      | some vs =>
        simp only [hld] at h
        obtain ⟨vs', hvs', h⟩ := withSome_next h
        cases h
        obtain ⟨hl, hldi⟩ := List.mapM_option_some hld
        obtain ⟨hl', hwdi⟩ := List.mapM_option_some hvs'
        simp only [List.length_range] at hl
        simp only [SymRegs.step]
        apply describesVal_foldl_ldv (fun j => SymRegs.globalLoadValue site j t w (r.addr a) false)
          ds vs' 0 r th (by omega)
        · intro j hj
          have h1 := hldi j (by simpa using hj)
          have h2 := hwdi j (by omega)
          simp only [List.getElem_range] at h1
          have hM0 : M₀.load (p + j * t.width.bytes) t.width = some (vs[j]'(by omega)) :=
            (hunmod p ha j hj).symm.trans h1
          rw [Nat.zero_add]
          exact readsVal_globalLoadValue_weak (haddr p ha j hj) hM0 (hfitM0 _ _ hM0)
            (hL.memReadNone site j) h2
        · exact hr
    · simp [hmod] at h

/-- Value-level soundness of `ld.generic` (weak load: either `.param` or global initial `M₀`). -/
theorem step_ld_generic_weak_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hL : ThreadEnvVal L tid envV) {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {d : Reg (.bits w)} {a : Address Space.generic.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .generic a = some p →
      ∀ u, (r.addr a).evalVal envV M₀ = some u → u = .int p)
    (hunmod : ∀ p : Nat, th.addrIn? .generic a = some p →
      L.spaceAt .generic p t.width.bytes = .global →
      sh.global.load p t.width = M₀.load p t.width)
    (hnotParam : ∀ p : Nat, th.addrIn? .generic a = some p →
      SymRegs.genericParam L.paramBytes (r.addr a) t.width.bytes = false →
      L.spaceAt .generic p t.width.bytes = .global)
    (hfitM0 : ∀ p v, M₀.load p t.width = some v → v.IntFits t.width)
    (h : exec L tid (.ld .generic t w d a) th sh = .next th' sh') :
    (r.step L (.ld .generic t w d a) site (strong := false)).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  cases ha : th.addrIn? .generic a with
  | none => simp [ha] at h
  | some p =>
    simp only [ha, Launch.placeOf, withSome, reduceCtorEq, false_and, ↓reduceIte] at h
    by_cases hmod : p % t.width.bytes = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      by_cases hshw : L.inSharedWindow p t.width.bytes = true
      · simp [hshw] at h
      · simp only [hshw, and_false, ↓reduceIte, reduceCtorEq] at h
        cases hld : (L.read sh (L.spaceAt .generic p t.width.bytes)).load p t.width with
        | none => simp [hld] at h
        | some v =>
          simp only [hld] at h
          obtain ⟨vw, hvw, h⟩ := withSome_next h
          cases h
          simp only [SymRegs.step]
          by_cases hgp : SymRegs.genericParam L.paramBytes (r.addr a) t.width.bytes = true
          · simp only [hgp, ↓reduceIte]
            have hconst : ∀ c, r.addr a = .const c → p = c.toNat := by
              intro c hc
              have heq := haddr p ha (.int c) (by simp [hc, SymTerm.evalVal])
              cases heq; simp
            have hsp : L.spaceAt .generic p t.width.bytes = .param := by
              unfold SymRegs.genericParam at hgp
              cases hc : r.addr a with
              | const c =>
                rw [hc] at hgp
                simp only [decide_eq_true_eq] at hgp
                have hp := hconst c hc
                simp only [Launch.spaceAt]
                rw [hp, ite_eq_left_iff.mpr (fun hn => absurd hgp.2 hn)]
              | var _ | unknown | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ => simp [hc] at hgp
            rw [hsp] at hld
            exact hr.set d (readsVal_paramValue hL hconst (by simpa [Launch.read] using hld) hvw)
          · simp only [hgp, Bool.false_eq_true, ↓reduceIte]
            have hsp := hnotParam p ha (Bool.eq_false_iff.mpr hgp)
            rw [hsp] at hld
            have hM0 : M₀.load p t.width = some v :=
              (hunmod p ha hsp).symm.trans (by simpa [Launch.read] using hld)
            exact hr.set d (readsVal_globalLoadValue_weak (part := 0) (haddr p ha) hM0 (hfitM0 p v hM0)
              (hL.memReadNone site 0) hvw)
    · simp [hmod] at h

/-- Value-level soundness of `ld.v2/v4.generic` (weak load: `.param` or global initial `M₀`), zero `sorry`. -/
theorem step_ldv_generic_weak_val {L : Launch 𝕜} {tid site : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hL : ThreadEnvVal L tid envV) {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {ds : List (Reg (.bits w))} {a : Address Space.generic.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .generic a = some p → ∀ j < ds.length,
      ∀ u, (vecCellTerm (r.addr a) t j).evalVal envV M₀ = some u → u = .int (p + j * t.width.bytes))
    (haddr0 : ∀ p : Nat, th.addrIn? .generic a = some p →
      ∀ u, (r.addr a).evalVal envV M₀ = some u → u = .int p)
    (hunmod : ∀ p : Nat, th.addrIn? .generic a = some p →
      L.spaceAt .generic p (ds.length * t.width.bytes) = .global → ∀ j < ds.length,
      sh.global.load (p + j * t.width.bytes) t.width = M₀.load (p + j * t.width.bytes) t.width)
    (hnotParam : ∀ p : Nat, th.addrIn? .generic a = some p →
      SymRegs.genericParam L.paramBytes (r.addr a) (ds.length * t.width.bytes) = false →
      L.spaceAt .generic p (ds.length * t.width.bytes) = .global)
    (hfitM0 : ∀ p v, M₀.load p t.width = some v → v.IntFits t.width)
    (h : exec L tid (.ldv .generic t w ds a) th sh = .next th' sh') :
    (r.step L (.ldv .generic t w ds a) site (strong := false)).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  cases ha : th.addrIn? .generic a with
  | none => simp [ha] at h
  | some p =>
    simp only [ha, Launch.placeOf, withSome, reduceCtorEq, false_and, ↓reduceIte] at h
    by_cases hmod : p % (ds.length * t.width.bytes) = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      by_cases hshw : L.inSharedWindow p (ds.length * t.width.bytes) = true
      · simp [hshw] at h
      · simp only [hshw, and_false, ↓reduceIte, reduceCtorEq] at h
        cases hld : (List.range ds.length).mapM (fun i =>
            (L.read sh (L.spaceAt .generic p (ds.length * t.width.bytes))).load (p + i * t.width.bytes) t.width) with
        | none => simp [hld] at h
        | some vs =>
          simp only [hld] at h
          obtain ⟨vs', hvs', h⟩ := withSome_next h
          cases h
          obtain ⟨hl, hldi⟩ := List.mapM_option_some hld
          obtain ⟨hl', hwdi⟩ := List.mapM_option_some hvs'
          simp only [List.length_range] at hl
          simp only [SymRegs.step]
          by_cases hgp : SymRegs.genericParam L.paramBytes (r.addr a) (ds.length * t.width.bytes) = true
          · simp only [hgp, ↓reduceIte]
            have hconst : ∀ c, r.addr a = .const c → p = c.toNat := by
              intro c hc
              have heq := haddr0 p ha (.int c) (by simp [hc, SymTerm.evalVal])
              cases heq; simp
            have hsp : L.spaceAt .generic p (ds.length * t.width.bytes) = .param := by
              unfold SymRegs.genericParam at hgp
              cases hc : r.addr a with
              | const c =>
                rw [hc] at hgp; simp only [decide_eq_true_eq] at hgp
                have hp := hconst c hc
                simp only [Launch.spaceAt]
                rw [hp, ite_eq_left_iff.mpr (fun hn => absurd hgp.2 hn)]
              | var _ | unknown | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ => simp [hc] at hgp
            apply describesVal_foldl_ldv (SymRegs.paramValue t w (r.addr a)) ds vs' 0 r th (by omega)
            · intro j hj
              have h1 := hldi j (by simpa using hj)
              have h2 := hwdi j (by omega)
              simp only [List.getElem_range, hsp, Launch.read] at h1
              rw [Nat.zero_add]
              exact readsVal_paramValue hL hconst h1 h2
            · exact hr
          · simp only [hgp, Bool.false_eq_true, ↓reduceIte]
            have hsp := hnotParam p ha (Bool.eq_false_iff.mpr hgp)
            apply describesVal_foldl_ldv (fun j => SymRegs.globalLoadValue site j t w (r.addr a) false)
              ds vs' 0 r th (by omega)
            · intro j hj
              have h1 := hldi j (by simpa using hj)
              have h2 := hwdi j (by omega)
              simp only [List.getElem_range, hsp, Launch.read] at h1
              have hM0 : M₀.load (p + j * t.width.bytes) t.width = some (vs[j]'(by omega)) :=
                (hunmod p ha hsp j hj).symm.trans h1
              rw [Nat.zero_add]
              exact readsVal_globalLoadValue_weak (haddr p ha j hj) hM0 (hfitM0 _ _ hM0)
                (hL.memReadNone site j) h2
            · exact hr
    · simp [hmod] at h

/-- Whether an instruction can modify global memory synchronously via `exec`. -/
def _root_.PtxSem.Semantics.Instr.mayWriteGlobal : Instr → Bool
  | .st .global .. | .st .generic .. => true
  | .stv .global .. | .stv .generic .. => true
  | .atom .global .. | .atom .generic .. => true
  | _ => false

/-- Helper: `CTAShared.write` in `.shared` preserves `sh.global`. -/
private theorem CTAShared.write_shared_global {sh sh' : CTAShared 𝕜} {q : Addr} {w : Width} {x : Val 𝕜}
    (h : sh.write .shared q w x = some sh') : sh'.global = sh.global := by
  simp only [CTAShared.write, CTAShared.store, Option.some.injEq] at h
  cases h; rfl

/-- Helper: folding `CTAShared.write .shared` preserves `sh.global`. -/
private theorem foldlM_write_shared_global {xs : List (Nat × Val 𝕜)} {q sz : Nat} {w : Width}
    {sh sh' : CTAShared 𝕜}
    (h : xs.foldlM (fun sh (i, x) => sh.write .shared (q + i * sz) w x) sh = some sh') :
    sh'.global = sh.global := by
  induction xs generalizing sh with
  | nil => simp at h; cases h; rfl
  | cons p rest ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    obtain ⟨sh1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact (ih h2).trans (CTAShared.write_shared_global h1)

private theorem foldlM_write_param_global {xs : List (Nat × Val 𝕜)} {q sz : Nat} {w : Width}
    {sh sh' : CTAShared 𝕜}
    (h : xs.foldlM (fun sh (i, x) => sh.write .param (q + i * sz) w x) sh = some sh') :
    sh'.global = sh.global := by
  cases xs with
  | nil => simp at h; cases h; rfl
  | cons p rest => simp [List.foldlM_cons, CTAShared.write] at h

set_option maxHeartbeats 800000 in
/-- Global-memory frame theorem: every instruction with `i.mayWriteGlobal = false` leaves
`sh.global` completely unchanged! -/
theorem exec_global_frame {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜}
    {sh sh' : CTAShared 𝕜}
    (hng : i.mayWriteGlobal = false)
    (h : exec L tid i th sh = .next th' sh') :
    sh'.global = sh.global := by
  cases i
  case st sp t w a v =>
    cases sp with
    | global | generic => simp [Instr.mayWriteGlobal] at hng
    | shared =>
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with _ hsh; subst hsh
      exact CTAShared.write_shared_global (by simpa [Launch.spaceAt] using ‹_›)
    | param =>
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      simp [Launch.spaceAt, CTAShared.write] at *
  case stv sp t w a vs =>
    cases sp with
    | global | generic => simp [Instr.mayWriteGlobal] at hng
    | shared =>
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with _ hsh; subst hsh
      exact foldlM_write_shared_global (by simpa [Launch.spaceAt] using ‹_›)
    | param =>
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with _ hsh; subst hsh
      exact foldlM_write_param_global (by simpa [Launch.spaceAt] using ‹_›)
  case atom sp op t d a vs u =>
    cases sp with
    | global | generic => simp [Instr.mayWriteGlobal] at hng
    | shared =>
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with _ hsh; subst hsh
      exact foldlM_write_shared_global (by simpa [Launch.spaceAt] using ‹_›)
    | param =>
      simp only [exec, withSome] at h
      (repeat' split at h) <;> (try (cases h; done))
      injection h with _ hsh; subst hsh
      exact foldlM_write_param_global (by simpa [Launch.spaceAt] using ‹_›)
  all_goals
    simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
    (repeat' split at h) <;> (cases h; try rfl)

/-- Exact global-memory and value-level soundness of a global/generic scalar store `.st`. -/
theorem exec_st_global_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {sp : Space} (hsp : sp = .global ∨ sp = .generic)
    {t : ITy} {w : Width} {a : Address sp.addrTy} {v : Operand (.bits w)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.st sp t w a v) th sh = .next th' sh') :
    th'.regs = th.regs ∧
    r.DescribesVal envV M₀ th'.regs ∧
    ∃ p x,
      th.addrIn? sp a = some p ∧
      p % t.width.bytes = 0 ∧
      Val.chop w t.width (th.eval v) = some x ∧
      sh'.global = sh.global.store p t.width x ∧
      (t.width.bits ≤ w.bits →
        ∀ u u', (r.opnd v).evalVal envV M₀ = some u → Val.chop w t.width u = some u' →
          Val.Agree t.width u' x) ∧
      (w = t.width → ∀ u, (r.opnd v).evalVal envV M₀ = some u → Val.Agree t.width u x ∧ u.IntFits t.width) := by
  simp only [exec] at h
  cases ha : th.addrIn? sp a with
  | none => simp [ha] at h
  | some p =>
    have hsp_ne_sh : sp ≠ .shared := by rcases hsp with rfl | rfl <;> decide
    have hplace : L.placeOf tid sp p t.width.bytes = some p := by
      simp [Launch.placeOf, hsp_ne_sh]
    simp only [ha, hplace, withSome] at h
    by_cases hmod : p % t.width.bytes = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      by_cases hwin : sp = .generic ∧ L.inSharedWindow p t.width.bytes = true
      · simp [hwin] at h
      · simp only [hwin, ↓reduceIte, hsp_ne_sh, false_and] at h
        cases hchop : Val.chop w t.width (th.eval v) with
        | none => simp [hchop] at h
        | some x =>
          simp only [hchop] at h
          have hwr_glob : sh.write (L.spaceAt sp p t.width.bytes) p t.width x = some sh' →
              sh'.global = sh.global.store p t.width x := by
            intro hw
            rcases hsp with rfl | rfl
            · simp only [Launch.spaceAt, CTAShared.write, Option.some.injEq] at hw
              cases hw; rfl
            · simp only [Launch.spaceAt] at hw
              split_ifs at hw
              · simp [CTAShared.write] at hw
              · simp only [CTAShared.write, Option.some.injEq] at hw
                cases hw; rfl
          cases hwr : sh.write (L.spaceAt sp p t.width.bytes) p t.width x with
          | none => simp [hwr] at h
          | some sh1 =>
            simp only [hwr, Outcome.next.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨rfl, hr, p, x, rfl, hmod, rfl, hwr_glob hwr, ?_, ?_⟩
            · intro hle u u' hu hu'
              obtain ⟨hag, hfit⟩ := (hr.opnd hbase v).direct u hu
              have hch := hag.chop_agree_of_le hle hfit
              rw [hu', hchop] at hch
              exact hch.1
            · intro hweq u hu
              subst hweq
              have hself := Val.chop_self (𝕜 := 𝕜) t.width (th.eval v)
              rw [hself, Option.some.injEq] at hchop
              subst hchop
              exact (hr.opnd hbase v).direct u hu
    · simp [hmod] at h

/-- Helper: folding `CTAShared.write .global` updates `sh.global` by folding `Mem.store`. -/
private theorem foldlM_write_global_eq {xs : List (Nat × Val 𝕜)} {p sz : Nat} {w : Width}
    {sh sh' : CTAShared 𝕜}
    (h : xs.foldlM (fun sh (i, x) => sh.write .global (p + i * sz) w x) sh = some sh') :
    sh'.global = xs.foldl (fun g (i, x) => g.store (p + i * sz) w x) sh.global := by
  induction xs generalizing sh with
  | nil => simp at h; cases h; rfl
  | cons q rest ih =>
    simp only [List.foldlM_cons, List.foldl_cons, Option.bind_eq_bind] at h ⊢
    obtain ⟨sh1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    simp only [CTAShared.write, Option.some.injEq] at h1
    subst h1
    exact ih h2

/-- Exact global-memory and value-level soundness of a global/generic vector store `.stv`. -/
theorem exec_stv_global_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {sp : Space} (hsp : sp = .global ∨ sp = .generic)
    {t : ITy} {w : Width} {a : Address sp.addrTy} {vs : List (Operand (.bits w))}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.stv sp t w a vs) th sh = .next th' sh') :
    th'.regs = th.regs ∧
    r.DescribesVal envV M₀ th'.regs ∧
    ∃ (p : Addr) (xs : List (Val 𝕜)) (hlen : xs.length = vs.length),
      th.addrIn? sp a = some p ∧
      p % (vs.length * t.width.bytes) = 0 ∧
      (∀ j (hj : j < vs.length),
        Val.chop w t.width (th.eval vs[j]) = some (xs[j]'(hlen.symm ▸ hj)) ∧
        (p + j * t.width.bytes) % t.width.bytes = 0 ∧
        (t.width.bits ≤ w.bits →
          ∀ u u', (r.opnd vs[j]).evalVal envV M₀ = some u → Val.chop w t.width u = some u' →
            Val.Agree t.width u' (xs[j]'(hlen.symm ▸ hj)))) ∧
      sh'.global = ((List.range xs.length).zip xs).foldl
        (fun g (j, x) => g.store (p + j * t.width.bytes) t.width x) sh.global := by
  simp only [exec] at h
  cases ha : th.addrIn? sp a with
  | none => simp [ha] at h
  | some p =>
    have hsp_ne_sh : sp ≠ .shared := by rcases hsp with rfl | rfl <;> decide
    have hplace : L.placeOf tid sp p (vs.length * t.width.bytes) = some p := by
      simp [Launch.placeOf, hsp_ne_sh]
    simp only [ha, hplace, withSome] at h
    by_cases hmod : p % (vs.length * t.width.bytes) = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      by_cases hwin : sp = .generic ∧ L.inSharedWindow p (vs.length * t.width.bytes) = true
      · simp [hwin] at h
      · simp only [hwin, ↓reduceIte, hsp_ne_sh, false_and] at h
        cases hchops : vs.mapM (fun v => Val.chop w t.width (th.eval v)) with
        | none => simp [hchops] at h
        | some xs =>
          simp only [hchops] at h
          obtain ⟨hlen, hchop_i⟩ := List.mapM_option_some hchops
          cases hwr : ((List.range xs.length).zip xs).foldlM
              (fun sh (i, x) => sh.write (L.spaceAt sp p (vs.length * t.width.bytes))
                (p + i * t.width.bytes) t.width x) sh with
          | none => simp [hwr] at h
          | some sh1 =>
            simp only [hwr, Outcome.next.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hglob : sh1.global = ((List.range xs.length).zip xs).foldl
                (fun g (j, x) => g.store (p + j * t.width.bytes) t.width x) sh.global := by
              rcases hsp with rfl | rfl
              · simp only [Launch.spaceAt] at hwr
                exact foldlM_write_global_eq hwr
              · simp only [Launch.spaceAt] at hwr
                split_ifs at hwr
                · cases hxs : xs with
                  | nil => simp [hxs] at hwr ⊢; cases hwr; rfl
                  | cons x0 xs' =>
                    simp [hxs, List.range_succ_eq_map, CTAShared.write] at hwr
                · exact foldlM_write_global_eq hwr
            refine ⟨rfl, hr, p, xs, hlen, rfl, hmod, ?_, hglob⟩
            intro j hj
            have hcj : Val.chop w t.width (th.eval vs[j]) = some (xs[j]'(hlen.symm ▸ hj)) := hchop_i j hj
            have hal_j : (p + j * t.width.bytes) % t.width.bytes = 0 := by
              have hdvd1 : t.width.bytes ∣ vs.length * t.width.bytes := Nat.dvd_mul_left _ _
              have hp0 : p % t.width.bytes = 0 :=
                Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd1 (Nat.dvd_of_mod_eq_zero hmod))
              rw [Nat.add_mod, hp0, Nat.mul_mod_left, zero_add, Nat.zero_mod]
            refine ⟨hcj, hal_j, fun hle u u' hu hu' => ?_⟩
            obtain ⟨hag, hfit⟩ := (hr.opnd hbase vs[j]).direct u hu
            have hch := hag.chop_agree_of_le hle hfit
            rw [hu', hcj] at hch
            exact hch.1
    · simp [hmod] at h

/-- Complete case analysis of `execG` returning `.next`, including `sh' = sh` when the guard is false. -/
theorem execG_next_full {L : Launch 𝕜} {tid : Nat} {gi : GInstr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : execG L tid gi th sh = .next th' sh') :
    (gi.guard.all (·.holds th.regs) = true ∧
      ∃ th'', exec L tid gi.instr th sh = .next th'' sh' ∧ th'.regs = th''.regs) ∨
    (gi.guard.all (·.holds th.regs) = false ∧ th'.regs = th.regs ∧ sh' = sh) := by
  have hacc : ∀ (h : execAccess L tid gi.instr th sh = .next th' sh'),
      ∃ th'', exec L tid gi.instr th sh = .next th'' sh' ∧ th'.regs = th''.regs := by
    intro h
    unfold execAccess at h
    split_ifs at h
    split at h
    · rename_i th'' sh'' he
      injection h with h1 h2; subst h1 h2
      exact ⟨th'', he, rfl⟩
    · rename_i o hne
      exact (hne _ _ h).elim
  unfold execG at h
  cases hg : gi.guard with
  | none => rw [hg] at h; exact Or.inl ⟨rfl, hacc h⟩
  | some c =>
    rw [hg] at h; dsimp only at h
    split_ifs at h with hc
    · exact Or.inl ⟨by simpa using hc, hacc h⟩
    · injection h with h1 h2; subst h1 h2
      exact Or.inr ⟨by simpa using hc, rfl, rfl⟩

/-- `pairEarly` leaves global memory unchanged. -/
theorem pairEarly_global_eq {L : Launch 𝕜} {ws : List (Nat × Waiting 𝕜)} {sh sh' : CTAShared 𝕜}
    (h : Semantics.pairEarly L ws sh = some sh') : sh'.global = sh.global := by
  unfold Semantics.pairEarly at h
  cases hw : ws.head? with
  | none => simp [hw] at h
  | some p =>
    simp only [hw, Option.bind_eq_bind, Option.pure_def, guard] at h
    cases hpa : pairAt ws with
    | false => simp [hpa] at h
    | true =>
      simp only [hpa, ↓reduceIte, Option.bind_some] at h
      cases hj : pairHalfIdx sh (L.rankOf p.1) (L.localTid p.1 / 32) with
      | none => simp [hj] at h
      | some j =>
        simp only [hj, Option.bind_some] at h
        cases hh : sh.pairHalves[j]? with
        | none => simp [hh] at h
        | some ph =>
          simp only [hh, Option.bind_some] at h
          cases hcond : (!ph.done && !ph.early) with
          | false => simp [hcond] at h
          | true =>
            simp only [hcond, ↓reduceIte, Option.bind_some, Option.some.injEq] at h
            subst h; rfl

/-- `performClc` only updates CTA-local `shared` and `mbar`, leaving `sh.global` unchanged. -/
theorem performClc_global_eq {z : Nat} {targets : List (Addr × Addr)} {sh sh' : CTAShared 𝕜}
    (h : Semantics.performClc z targets sh = .ok sh') : sh'.global = sh.global := by
  have hgen : ∀ (f : CTAShared 𝕜 → Addr × Addr → Except String (CTAShared 𝕜)),
      (∀ s p s', f s p = .ok s' → s'.global = s.global) →
      ∀ (ts : List (Addr × Addr)) (s s' : CTAShared 𝕜),
        ts.foldlM (m := Except String) f s = .ok s' → s'.global = s.global := by
    intro f hf ts
    induction ts with
    | nil => intro s s' h; simp [pure, Except.pure] at h; subst h; rfl
    | cons p rest ih =>
      intro s s' h
      rw [List.foldlM_cons] at h
      cases h1 : f s p with
      | error e => simp [h1, bind, Except.bind] at h
      | ok s1 =>
        simp only [h1, bind, Except.bind] at h
        exact (ih s1 s' h).trans (hf s p s1 h1)
  refine hgen _ (fun s p s' hp => ?_) targets sh sh' h
  rcases p with ⟨dst, bar⟩
  dsimp only at hp
  cases hm : s.mbar bar with
  | none => rw [hm] at hp; cases hp
  | some m =>
    rw [hm] at hp; dsimp only at hp
    split at hp
    · cases hp
    · injection hp with hEq; rw [← hEq]

end SingleStepGlobal

/-! ## 3. Structured `Stmt`, CTA (`SCTAStep`), and Grid (`SGridStep`) Interleaving Soundness -/

section GridComposition
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- A symbolic global-memory write event emitted by a thread: guard, 64-bit byte address term,
cell width, and written value term (at that width). Independent of `Check/`. -/
structure SymGlobalWrite where
  guard : SymTerm
  addr  : SymTerm
  width : Width
  val   : SymTerm
  deriving BEq, Repr

/-- Symbolic write `w` is enabled in value environment `envV` on initial memory `M₀` and lands at
naturally-aligned byte address `a`. Note `w.guard.evalVal envV M₀ = some (.int 1)` is
definitionally `SymTerm.HoldsIn envV M₀ w.guard`. -/
def SymGlobalWrite.RunsAt (w : SymGlobalWrite) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (a : Nat) : Prop :=
  w.guard.evalVal envV M₀ = some (.int 1) ∧
  w.addr.evalVal envV M₀ = some (.int a) ∧
  a % w.width.bytes = 0

/-- Concrete store `(a, w, v)` matches symbolic write `sw` under `(envV, M₀)`: same width, `sw`
runs at `a`, and its symbolic value agrees (`Val.Agree`) with `v`. -/
def WriteMatches (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (sw : SymGlobalWrite)
    (a : Nat) (w : Width) (v : Val 𝕜) : Prop :=
  sw.width = w ∧ sw.RunsAt envV M₀ a ∧
  ∀ u, sw.val.evalVal envV M₀ = some u → Val.Agree w u v

/-- Grid-wide `ReadsSeeInitial` condition: no enabled symbolic global write of any thread/CTA
overlaps (or shares an `M₀` cell with) any global read `(a_r, w_r)` of any thread/CTA. -/
def GridReadsSeeInitial {m n : Nat} (M₀ : Mem 𝕜)
    (envV : Fin m → Fin n → Var → Option (Val 𝕜))
    (allW : Fin m → Fin n → List SymGlobalWrite)
    (allR : Fin m → Fin n → Nat → Width → Prop) : Prop :=
  ∀ (c₁ : Fin m) (i₁ : Fin n) (sw : SymGlobalWrite) (a_w : Nat),
    sw ∈ allW c₁ i₁ → sw.RunsAt (envV c₁ i₁) M₀ a_w →
    ∀ (c₂ : Fin m) (i₂ : Fin n) (a_r : Nat) (w_r : Width),
      allR c₂ i₂ a_r w_r →
      RangesCellDisjoint M₀ a_w sw.width.bytes a_r w_r.bytes

/-- Grid-wide `OneWriter` condition (PTX ISA §8.9.6 uniform-size cell discipline): any two
enabled symbolic writes across the grid whose byte ranges overlap write the exact same aligned
cell `(a, w)`. -/
def GridOneWriter {m n : Nat} (M₀ : Mem 𝕜)
    (envV : Fin m → Fin n → Var → Option (Val 𝕜))
    (allW : Fin m → Fin n → List SymGlobalWrite) : Prop :=
  ∀ (c₁ : Fin m) (i₁ : Fin n) (sw₁ : SymGlobalWrite) (a₁ : Nat),
    sw₁ ∈ allW c₁ i₁ → sw₁.RunsAt (envV c₁ i₁) M₀ a₁ →
    ∀ (c₂ : Fin m) (i₂ : Fin n) (sw₂ : SymGlobalWrite) (a₂ : Nat),
      sw₂ ∈ allW c₂ i₂ → sw₂.RunsAt (envV c₂ i₂) M₀ a₂ →
      a₁ < a₂ + sw₂.width.bytes ∧ a₂ < a₁ + sw₁.width.bytes →
      a₁ = a₂ ∧ sw₁.width = sw₂.width

/-- Address `a` lies in the grid's untouched frame: every enabled symbolic write across the grid
ends by `a` or starts at least 8 bytes past `a`, and no cell of `M₀` straddles both the write and
byte `a`. -/
def GridFrameAddr {m n : Nat} (M₀ : Mem 𝕜)
    (envV : Fin m → Fin n → Var → Option (Val 𝕜))
    (allW : Fin m → Fin n → List SymGlobalWrite) (a : Nat) : Prop :=
  ∀ (c : Fin m) (i : Fin n) (sw : SymGlobalWrite) (b : Nat),
    sw ∈ allW c i → sw.RunsAt (envV c i) M₀ b →
    (b + sw.width.bytes ≤ a ∨ a + 8 ≤ b) ∧ RangesCellDisjoint M₀ b sw.width.bytes a 1

/-- Rely-guarantee global-memory invariant maintained across arbitrary CTA and Grid interleavings. -/
structure GridMemInv {m n : Nat} (M₀ : Mem 𝕜)
    (envV : Fin m → Fin n → Var → Option (Val 𝕜))
    (allW : Fin m → Fin n → List SymGlobalWrite)
    (allR : Fin m → Fin n → Nat → Width → Prop)
    (executed : Fin m → Fin n → SymGlobalWrite → Prop)
    (gm : Mem 𝕜) : Prop where
  disjoint : MemRead.CellsDisjoint gm
  le8 : gm.CellsLe8
  readsEq : ∀ c i a_r w_r, allR c i a_r w_r → gm.load a_r w_r = M₀.load a_r w_r
  readsDisj : ∀ c₁ i₁ sw a_w, sw ∈ allW c₁ i₁ → sw.RunsAt (envV c₁ i₁) M₀ a_w →
    ∀ c₂ i₂ a_r w_r, allR c₂ i₂ a_r w_r →
      RangesCellDisjoint gm a_w sw.width.bytes a_r w_r.bytes
  written : ∀ c i sw a, sw ∈ allW c i → executed c i sw → sw.RunsAt (envV c i) M₀ a →
    ∃ c' i' sw' v,
      sw' ∈ allW c' i' ∧ executed c' i' sw' ∧ sw'.width = sw.width ∧
      sw'.RunsAt (envV c' i') M₀ a ∧ gm.rd a = some ⟨sw.width, v⟩ ∧
      ∀ u, sw'.val.evalVal (envV c' i') M₀ = some u → Val.Agree sw.width u v
  frameEq : ∀ a, GridFrameAddr M₀ envV allW a → gm.rd a = M₀.rd a
  frameDisj : ∀ a, GridFrameAddr M₀ envV allW a →
    ∀ c i sw b, sw ∈ allW c i → sw.RunsAt (envV c i) M₀ b →
      RangesCellDisjoint gm b sw.width.bytes a 1

/-- `GridMemInv` holds at launch on initial global memory `M₀` with no writes executed yet. -/
theorem GridMemInv.init {m n : Nat} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    (hdisj : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hrsi : GridReadsSeeInitial M₀ envV allW allR) :
    GridMemInv M₀ envV allW allR (fun _ _ _ => False) M₀ where
  disjoint := hdisj
  le8 := hM0_le8
  readsEq := fun _ _ _ _ _ => rfl
  readsDisj := hrsi
  written := fun _ _ _ _ _ hf => False.elim hf
  frameEq := fun _a _ => rfl
  frameDisj := fun _a ha c i sw b hmem hrun => (ha c i sw b hmem hrun).2

/-- Executing one concrete global store `(a, w, v)` matching an enabled symbolic write `sw` of
thread `(c, i)` preserves `GridMemInv` under `GridOneWriter`. -/
theorem GridMemInv.store_one {m n : Nat} {M₀ gm : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    {executed : Fin m → Fin n → SymGlobalWrite → Prop}
    (hone : GridOneWriter M₀ envV allW)
    (hinv : GridMemInv M₀ envV allW allR executed gm)
    {c : Fin m} {i : Fin n} {sw : SymGlobalWrite} {a : Nat} {w : Width} {v : Val 𝕜}
    (hmem : sw ∈ allW c i)
    (hw8 : w.bytes ≤ 8)
    (hmatch : WriteMatches (envV c i) M₀ sw a w v) :
    GridMemInv M₀ envV allW allR
      (fun c' i' sw' => executed c' i' sw' ∨ (c' = c ∧ i' = i ∧ sw' = sw))
      (gm.store a w v) := by
  obtain ⟨hsw, hrun, hval⟩ := hmatch
  subst hsw
  have hal : a % sw.width.bytes = 0 := hrun.2.2
  refine
    { disjoint := Mem.store_cellsDisjoint hinv.disjoint hinv.le8 a sw.width v
      le8 := Mem.store_cellsLe8 hinv.le8 a hw8 v
      readsEq := fun c₂ i₂ a_r w_r hr => by
        have hd := hinv.readsDisj c i sw a hmem hrun c₂ i₂ a_r w_r hr
        rw [Mem.load_store_disjoint hinv.disjoint hinv.le8 hal hd, hinv.readsEq c₂ i₂ a_r w_r hr]
      readsDisj := fun c₁ i₁ sw₁ a_w hmem₁ hrun₁ c₂ i₂ a_r w_r hr =>
        Mem.store_rangesCellDisjoint hinv.le8 hal
          (hinv.readsDisj c i sw a hmem hrun c₂ i₂ a_r w_r hr)
          (hinv.readsDisj c₁ i₁ sw₁ a_w hmem₁ hrun₁ c₂ i₂ a_r w_r hr)
      written := fun c₁ i₁ sw₁ a₁ hmem₁ hex₁ hrun₁ => ?_
      frameEq := fun a_f hf => by
        have hfar := (hf c i sw a hmem hrun).1
        have hdisj := hinv.frameDisj a_f hf c i sw a hmem hrun
        rw [Mem.rd_store_frame hinv.le8 hal hfar hdisj, hinv.frameEq a_f hf]
      frameDisj := fun a_f hf c₁ i₁ sw₁ b hmem₁ hrun₁ =>
        Mem.store_rangesCellDisjoint hinv.le8 hal
          (hinv.frameDisj a_f hf c i sw a hmem hrun)
          (hinv.frameDisj a_f hf c₁ i₁ sw₁ b hmem₁ hrun₁) }
  -- Written cells preservation:
  rcases hex₁ with hex_old | ⟨rfl, rfl, rfl⟩
  · -- `sw₁` was already executed before this store.
    by_cases hov : a < a₁ + sw₁.width.bytes ∧ a₁ < a + sw.width.bytes
    · -- Overlapping store: by `GridOneWriter`, same address and width, so `(c, i, sw)` is the new witness!
      obtain ⟨haeq, hweq⟩ := hone c i sw a hmem hrun c₁ i₁ sw₁ a₁ hmem₁ hrun₁ hov
      subst haeq
      refine ⟨c, i, sw, v, hmem, Or.inr ⟨rfl, rfl, rfl⟩, hweq, hrun, ?_, ?_⟩
      · rw [← hweq]; exact Mem.rd_store_self gm a sw.width v
      · intro u hu; rw [← hweq]; exact hval u hu
    · -- Byte-disjoint store: existing cell at `a₁` survives untouched!
      obtain ⟨c', i', sw', v', hmem', hex', hweq', hrun', hrd', hval'⟩ :=
        hinv.written c₁ i₁ sw₁ a₁ hmem₁ hex_old hrun₁
      have hdisj_bytes : a + sw.width.bytes ≤ a₁ ∨ a₁ + sw₁.width.bytes ≤ a := by omega
      refine ⟨c', i', sw', v', hmem', Or.inl hex', hweq', hrun', ?_, hval'⟩
      exact Mem.rd_store_disjoint_cell hinv.disjoint hinv.le8 hal hrd' (by simpa using hdisj_bytes)
  · -- `sw₁` is the write just executed: `a₁ = a` (since `sw.addr` evaluates deterministically).
    have haeq : a = a₁ := by
      have h1 := hrun.2.1
      have h2 := hrun₁.2.1
      rw [h1, Option.some.injEq, Val.int.injEq] at h2
      omega
    subst haeq
    exact ⟨c₁, i₁, sw₁, v, hmem₁, Or.inr ⟨rfl, rfl, rfl⟩, rfl, hrun₁, Mem.rd_store_self gm a sw₁.width v, hval⟩

/-- Executing a finite list of concrete global stores (e.g. `st.v2`/`st.v4`) preserves `GridMemInv`. -/
theorem GridMemInv.store_list {m n : Nat} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    (hone : GridOneWriter M₀ envV allW)
    (hw8 : ∀ c i, ∀ sw ∈ allW c i, sw.width.bytes ≤ 8)
    {c : Fin m} {i : Fin n} :
    ∀ (ops : List (SymGlobalWrite × Nat × Width × Val 𝕜))
      (executed : Fin m → Fin n → SymGlobalWrite → Prop) (gm : Mem 𝕜),
      GridMemInv M₀ envV allW allR executed gm →
      (∀ e ∈ ops, e.1 ∈ allW c i ∧ WriteMatches (envV c i) M₀ e.1 e.2.1 e.2.2.1 e.2.2.2) →
      GridMemInv M₀ envV allW allR
        (fun c' i' sw' => executed c' i' sw' ∨ (c' = c ∧ i' = i ∧ ∃ a w v, (sw', a, w, v) ∈ ops))
        (ops.foldl (fun g (_, a, w, v) => g.store a w v) gm)
  | [], executed, gm, hinv, _ => by
    have heq : (fun c' i' sw' => executed c' i' sw' ∨
        (c' = c ∧ i' = i ∧ ∃ a w v, (sw', a, w, v) ∈ ([] : List (SymGlobalWrite × Nat × Width × Val 𝕜)))) = executed := by
      funext c' i' sw'; simp
    simpa [heq] using hinv
  | (sw, a, w, v) :: rest, executed, gm, hinv, hops => by
    simp only [List.foldl_cons]
    have h0 := hops (sw, a, w, v) List.mem_cons_self
    have hinv1 := hinv.store_one hone h0.1 (h0.2.1 ▸ hw8 c i sw h0.1) h0.2
    have hinv2 := GridMemInv.store_list hone hw8 rest
      (fun c' i' sw' => executed c' i' sw' ∨ (c' = c ∧ i' = i ∧ sw' = sw))
      (gm.store a w v) hinv1 (fun e he => hops e (List.mem_cons_of_mem _ he))
    have heq : (fun c' i' sw' =>
        (executed c' i' sw' ∨ (c' = c ∧ i' = i ∧ sw' = sw)) ∨
        (c' = c ∧ i' = i ∧ ∃ a' w' v', (sw', a', w', v') ∈ rest)) =
      (fun c' i' sw' => executed c' i' sw' ∨ (c' = c ∧ i' = i ∧ ∃ a' w' v', (sw', a', w', v') ∈ (sw, a, w, v) :: rest)) := by
      funext c' i' sw'
      apply propext
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ((h | ⟨rfl, rfl, rfl⟩) | ⟨rfl, rfl, a', w', v', hmem⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, rfl, a, w, v, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
        · exact Or.inr ⟨rfl, rfl, a', w', v', Or.inr hmem⟩
      · rintro (h | ⟨rfl, rfl, a', w', v', ⟨rfl, rfl, rfl, rfl⟩ | hmem⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨rfl, rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl, a', w', v', hmem⟩
    rwa [heq] at hinv2

/-- Per-thread small-step symbolic simulation of structured statement `body : Stmt` against
interleaved `sexec` execution under any global memory agreeing with `M₀` on the thread's read
footprint `R_env`. -/
structure ThreadSim (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (R_env : Nat → Width → Prop) (W_all : List SymGlobalWrite) (body : Stmt) where
  /-- Abstract symbolic execution state (e.g. pending continuation derivation + executed writes). -/
  State : Type
  init : RegFile 𝕜 → State
  inv : State → SThread 𝕜 → Prop
  execd : State → SymGlobalWrite → Prop
  init_inv : ∀ rf, inv (init rf) ⟨{ pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase tid }, [body]⟩
  init_execd : ∀ rf sw, ¬ execd (init rf) sw
  step_sound : ∀ σ st st' sh sh',
    inv σ st →
    st.th.status = .running →
    (∀ a_r w_r, R_env a_r w_r → sh.global.load a_r w_r = M₀.load a_r w_r) →
    sexec L tid st sh = some (.next st' sh') →
    ∃ (σ' : State) (ops : List (SymGlobalWrite × Nat × Width × Val 𝕜)),
      inv σ' st' ∧
      sh'.global = ops.foldl (fun g (_, a, w, v) => g.store a w v) sh.global ∧
      (∀ e ∈ ops, e.1 ∈ W_all ∧ WriteMatches envV M₀ e.1 e.2.1 e.2.2.1 e.2.2.2) ∧
      (∀ sw, execd σ' sw ↔ execd σ sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops)
  bar_resume : ∀ σ st b,
    inv σ st → st.th.status = .atBar b → inv σ (SCTAConfig.setStatus st .running)
  done_complete : ∀ σ st,
    inv σ st → (st.th.status = .exited ∨ st.cont = []) →
    ∀ sw ∈ W_all, ∀ a, sw.RunsAt envV M₀ a → execd σ sw

/-- Optional soundness hook for warp collectives (`SCTAStep.warp`), pair-early (`SCTAStep.pairEarly`),
and async completions (`SCTAStep.asyncComplete`) in a CTA. For collective-free / async-free
kernels (or kernels using only `bar.sync` / `warpSync`), `CTAAuxSound.ofNoWarpAsync` discharges
this with zero extra work! -/
structure CTAAuxSound {n : Nat} (L : Launch 𝕜) (envV : Fin n → Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (R_env : Fin n → Nat → Width → Prop) (W_all : Fin n → List SymGlobalWrite) (body : Stmt)
    (sim : ∀ i : Fin n, ThreadSim L i.val (envV i) M₀ (R_env i) (W_all i) body) where
  /-- Extra CTA-local invariant (e.g. `sh.inflight = []`, or tracked shared/barrier state). -/
  localInv : CTALocal 𝕜 → Prop
  init_local : localInv { shared := Mem.empty, mbar := fun _ => none }
  thread_local : ∀ (s : SCTAConfig 𝕜 n) (i : Fin n) (σ : (sim i).State) (t' : SThread 𝕜) (sh' : CTAShared 𝕜),
    (sim i).inv σ (s.threads i) →
    localInv s.sh.toCTALocal → s.step? L i = some (.next t' sh') → localInv sh'.toCTALocal
  bar_local : ∀ (s : SCTAConfig 𝕜 n) (key : Nat × BarId),
    localInv s.sh.toCTALocal → s.barDone L key → localInv (s.releaseBar L key).sh.toCTALocal
  cluster_local : ∀ (s : SCTAConfig 𝕜 n),
    localInv s.sh.toCTALocal → s.clusterDone → localInv s.releaseCluster.sh.toCTALocal
  warp_sound : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (sim i).State)
    (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (ths : List (Nat × Thread 𝕜)) (sh' : CTAShared 𝕜),
    localInv s.sh.toCTALocal →
    (∀ i, (sim i).inv (σ i) (s.threads i)) →
    group s.laneState t₀ = .ok (some ws) →
    s.early L ws = false →
    execWarp L ws s.sh = .ok (ths, sh') →
    sh'.global = s.sh.global ∧ localInv sh'.toCTALocal ∧
      ∃ σ' : ∀ i : Fin n, (sim i).State,
        (∀ i, (sim i).inv (σ' i) (match ths.lookup i.val with
          | some th => { th := th, cont := (s.threads i).cont.tail }
          | none => s.threads i)) ∧
        (∀ i sw, (sim i).execd (σ' i) sw ↔ (sim i).execd (σ i) sw)
  pair_sound : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (sim i).State)
    (t₀ : Nat) (ws : List (Nat × Waiting 𝕜)) (sh' : CTAShared 𝕜),
    localInv s.sh.toCTALocal →
    (∀ i, (sim i).inv (σ i) (s.threads i)) →
    group s.laneState t₀ = .ok (some ws) →
    Semantics.pairEarly L ws s.sh = some sh' →
    localInv sh'.toCTALocal ∧
      ∃ σ' : ∀ i : Fin n, (sim i).State,
        (∀ i, (sim i).inv (σ' i) (if ws.any (·.1 = i.val) then
          { th := (s.threads i).th.next, cont := (s.threads i).cont.tail } else s.threads i)) ∧
        (∀ i sw, (sim i).execd (σ' i) sw ↔ (sim i).execd (σ i) sw)
  async_sound : ∀ (s : SCTAConfig 𝕜 n) (σ : ∀ i : Fin n, (sim i).State)
    (j : Nat) (op : AsyncOp) (rs : List (Nat × RegFile 𝕜)) (sh' : CTAShared 𝕜),
    localInv s.sh.toCTALocal →
    (∀ i, (sim i).inv (σ i) (s.threads i)) →
    s.sh.inflight[j]? = some op →
    op.ready s.sh.inflight →
    performAsync op s.regs? { s.sh with inflight := s.sh.inflight.eraseIdx j } = .ok (rs, sh') →
    sh'.global = s.sh.global ∧ localInv sh'.toCTALocal ∧
      ∃ σ' : ∀ i : Fin n, (sim i).State,
        (∀ i, (sim i).inv (σ' i) (s.setRegs rs i)) ∧
        (∀ i sw, (sim i).execd (σ' i) sw ↔ (sim i).execd (σ i) sw)
  clc_local : ∀ (s : SCTAConfig 𝕜 n) (j rank : Nat) (targets : List (Addr × Addr))
    (multicast : Bool) (z : Nat) (sh' : CTAShared 𝕜),
    localInv s.sh.toCTALocal →
    s.sh.inflight[j]? = some (.clcCancel rank targets multicast) →
    performClc z targets { s.sh with inflight := s.sh.inflight.eraseIdx j } = .ok sh' →
    localInv sh'.toCTALocal

/-- Default `CTAAuxSound` for collective-free, async-free kernels (such as elementwise / pointwise
Triton kernels like SwiGLU): `inflight = []` and no thread ever waits at a collective instruction! -/
def CTAAuxSound.ofNoWarpAsync {n : Nat} {L : Launch 𝕜}
    {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Fin n → Nat → Width → Prop} {W_all : Fin n → List SymGlobalWrite} {body : Stmt}
    {sim : ∀ i : Fin n, ThreadSim L i.val (envV i) M₀ (R_env i) (W_all i) body}
    (hnoColl : ∀ (i : Fin n) σ st g k,
      (sim i).inv σ st → st.cont = .instr g :: k → g.instr.collective? = none)
    (hnoAsync : ∀ (s : SCTAConfig 𝕜 n) (i : Fin n) (σ : (sim i).State) (t' : SThread 𝕜) (sh' : CTAShared 𝕜),
      (sim i).inv σ (s.threads i) →
      s.sh.inflight = [] → s.step? L i = some (.next t' sh') → sh'.inflight = []) :
    CTAAuxSound L envV M₀ R_env W_all body sim where
  localInv loc := loc.inflight = []
  init_local := rfl
  thread_local := fun s i σ t' sh' hinv hloc hstep => hnoAsync s i σ t' sh' hinv hloc hstep
  bar_local := fun _ _ hloc _ => hloc
  cluster_local := fun _ hloc _ => hloc
  warp_sound := fun s σ t₀ ws _ _ _ hinv hgrp _ _ => by
    exfalso
    have hnot : ∀ w, s.laneState t₀ ≠ .waiting w := by
      intro w hw
      unfold SCTAConfig.laneState at hw
      split at hw
      · rename_i hlt
        dsimp only at hw
        split at hw
        · cases hw
        · cases hcont : (s.threads ⟨t₀, hlt⟩).cont with
          | nil => rw [hcont] at hw; cases hw
          | cons hd tl =>
            rw [hcont] at hw
            cases hd with
            | skip | seq _ _ | ite _ _ _ | doWhile _ _ => cases hw
            | instr g =>
              dsimp only at hw
              split at hw
              · rename_i hcond
                have hc := hnoColl ⟨t₀, hlt⟩ (σ ⟨t₀, hlt⟩) (s.threads ⟨t₀, hlt⟩) g tl (hinv ⟨t₀, hlt⟩) hcont
                simp [hc] at hcond
              · cases hw
      · cases hw
    have hnone := group_of_not_waiting s.laneState t₀ hnot
    rw [hnone] at hgrp; cases hgrp
  pair_sound := fun s σ t₀ ws _ _ hinv hgrp _ => by
    exfalso
    have hnot : ∀ w, s.laneState t₀ ≠ .waiting w := by
      intro w hw
      unfold SCTAConfig.laneState at hw
      split at hw
      · rename_i hlt
        dsimp only at hw
        split at hw
        · cases hw
        · cases hcont : (s.threads ⟨t₀, hlt⟩).cont with
          | nil => rw [hcont] at hw; cases hw
          | cons hd tl =>
            rw [hcont] at hw
            cases hd with
            | skip | seq _ _ | ite _ _ _ | doWhile _ _ => cases hw
            | instr g =>
              dsimp only at hw
              split at hw
              · rename_i hcond
                have hc := hnoColl ⟨t₀, hlt⟩ (σ ⟨t₀, hlt⟩) (s.threads ⟨t₀, hlt⟩) g tl (hinv ⟨t₀, hlt⟩) hcont
                simp [hc] at hcond
              · cases hw
      · cases hw
    have hnone := group_of_not_waiting s.laneState t₀ hnot
    rw [hnone] at hgrp; cases hgrp
  async_sound := fun _ _ j op _ _ hloc _ hin _ _ => by
    rw [hloc] at hin; simp at hin
  clc_local := fun _ _ _ _ _ _ _ hloc hin _ => by
    rw [hloc] at hin; simp at hin

/-- Full Grid Rely-Guarantee Invariant over `SGridConfig 𝕜 m n`. -/
def GridInv {m n : Nat} (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (envV : Fin m → Fin n → Var → Option (Val 𝕜))
    (allW : Fin m → Fin n → List SymGlobalWrite)
    (allR : Fin m → Fin n → Nat → Width → Prop)
    (body : Stmt)
    (sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (allR c i) (allW c i) body)
    (aux : ∀ (c : Fin m), CTAAuxSound (L.cta c.val) (envV c) M₀ (allR c) (allW c) body (sim c))
    (g : SGridConfig 𝕜 m n) : Prop :=
  ∃ (σ : ∀ (c : Fin m) (i : Fin n), (sim c i).State),
    (∀ c i, (sim c i).inv (σ c i) ((g.cta c).threads i)) ∧
    (∀ c, (aux c).localInv (g.ctas c).sh) ∧
    GridMemInv M₀ envV allW allR (fun c i sw => (sim c i).execd (σ c i) sw) g.global

/-- `GridInv` holds at `SGridConfig.init body L regs M₀`. Note `L.sharedBase` depends only on
`L.clustered` and `L.ctaThreads`, which are invariant under `L.cta c`. -/
theorem Launch.sharedBase_cta (L : Launch 𝕜) (c tid : Nat) :
    (L.cta c).sharedBase tid = L.sharedBase tid := by
  have hct : (L.cta c).ctaThreads = L.ctaThreads := by
    unfold Launch.ctaThreads Launch.cta; split_ifs <;> rfl
  have hcl : (L.cta c).clustered = L.clustered := by
    unfold Launch.clustered; rw [hct]; unfold Launch.cta; split_ifs <;> rfl
  unfold Launch.sharedBase Launch.rankOf
  rw [hcl, hct]

theorem GridInv.init {m n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    {body : Stmt}
    {sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (allR c i) (allW c i) body}
    {aux : ∀ (c : Fin m), CTAAuxSound (L.cta c.val) (envV c) M₀ (allR c) (allW c) body (sim c)}
    (regs : Fin m → Fin n → RegFile 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hrsi : GridReadsSeeInitial M₀ envV allW allR) :
    GridInv L M₀ envV allW allR body sim aux (SGridConfig.init body L regs M₀) := by
  refine ⟨fun c i => (sim c i).init (regs c i), ?_, ?_, ?_⟩
  · intro c i
    have hsb := Launch.sharedBase_cta L c.val i.val
    simpa [SGridConfig.init, SGridConfig.cta, SCTAConfig.init, CTAConfig.init, hsb] using
      (sim c i).init_inv (regs c i)
  · intro c
    simpa [SGridConfig.init, SCTAConfig.init, CTAConfig.init] using (aux c).init_local
  · have hfalse : (fun c i sw => (sim c i).execd ((sim c i).init (regs c i)) sw) = (fun _ _ _ => False) := by
      funext c i sw; apply propext; simp [(sim c i).init_execd]
    rw [hfalse]
    exact GridMemInv.init hdisj hM0_le8 hrsi

/-- Updating a CTA's launch phase leaves `GridInv` unchanged. -/
theorem GridInv.setPhase {m n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    {body : Stmt}
    {sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (allR c i) (allW c i) body}
    {aux : ∀ (c : Fin m), CTAAuxSound (L.cta c.val) (envV c) M₀ (allR c) (allW c) body (sim c)}
    {g : SGridConfig 𝕜 m n} (c : Fin m) (p : LaunchPhase)
    (hinv : GridInv L M₀ envV allW allR body sim aux g) :
    GridInv L M₀ envV allW allR body sim aux (g.setPhase c p) := by
  obtain ⟨σ, hth, hloc, hmem⟩ := hinv
  refine ⟨σ, fun c' i' => ?_, fun c' => ?_, hmem⟩
  · by_cases hc : c' = c
    · subst hc; simpa [SGridConfig.setPhase, SGridConfig.cta, upd] using hth c' i'
    · simpa [SGridConfig.setPhase, SGridConfig.cta, upd, hc] using hth c' i'
  · by_cases hc : c' = c
    · subst hc; simpa [SGridConfig.setPhase, upd] using hloc c'
    · simpa [SGridConfig.setPhase, upd, hc] using hloc c'

/-- Canceling a CTA (or failing a `try_cancel`) leaves `GridInv` unchanged. -/
theorem GridInv.cancel {m n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    {body : Stmt}
    {sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (allR c i) (allW c i) body}
    {aux : ∀ (c : Fin m), CTAAuxSound (L.cta c.val) (envV c) M₀ (allR c) (allW c) body (sim c)}
    {g : SGridConfig 𝕜 m n} (victim : Option (Fin m))
    (hinv : GridInv L M₀ envV allW allR body sim aux g) :
    GridInv L M₀ envV allW allR body sim aux (g.cancel victim) := by
  cases victim with
  | none => exact hinv
  | some c' => exact hinv.setPhase c' .canceled

/-- Single `SGridStep` preservation theorem: ANY CTA step (`thread`, `barFire`, `clusterFire`,
`asyncComplete`, `warp`, `pairEarly`) or `clc` completion in ANY CTA `c : Fin m` preserves `GridInv`! -/
theorem GridInv.step {m n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    {body : Stmt}
    {sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (allR c i) (allW c i) body}
    {aux : ∀ (c : Fin m), CTAAuxSound (L.cta c.val) (envV c) M₀ (allR c) (allW c) body (sim c)}
    (hone : GridOneWriter M₀ envV allW)
    (hw8 : ∀ c i, ∀ sw ∈ allW c i, sw.width.bytes ≤ 8)
    {g g' : SGridConfig 𝕜 m n}
    (hinv : GridInv L M₀ envV allW allR body sim aux g)
    (hstep : SGridStep L g g') :
    GridInv L M₀ envV allW allR body sim aux g' := by
  obtain ⟨σ, hth, hloc, hmem⟩ := hinv
  cases hstep with
  | @cta c s' _ hcta =>
    apply GridInv.setPhase
    cases hcta with
    | thread hstep? =>
      rename_i i t' sh'
      have hrun_th : (g.cta c).threads i = ((g.ctas c).threads i) := rfl
      have hloc' := (aux c).thread_local (g.cta c) i (σ c i) t' sh' (hth c i) (hloc c) hstep?
      unfold SCTAConfig.step? at hstep?
      split at hstep?
      swap
      · cases hstep?
      rename_i hstatus_run
      have hreads : ∀ a_r w_r, allR c i a_r w_r → ((g.cta c).sh).global.load a_r w_r = M₀.load a_r w_r :=
        fun a_r w_r hr => hmem.readsEq c i a_r w_r hr
      obtain ⟨σ_ci', ops, hinv_ci', hglob', hops_match, hexecd'⟩ :=
        (sim c i).step_sound (σ c i) ((g.cta c).threads i) t' (g.cta c).sh sh' (hth c i) hstatus_run hreads hstep?
      let σ' : ∀ c' i', (sim c' i').State := fun c' i' =>
        if hc : c' = c then
          if hi : i' = i then hc ▸ hi ▸ σ_ci' else σ c' i'
        else σ c' i'
      refine ⟨σ', ?_, ?_, ?_⟩
      · intro c' i'
        by_cases hc : c' = c
        · subst hc
          by_cases hi : i' = i
          · subst hi
            simpa [σ', SGridConfig.set, SGridConfig.cta, upd] using hinv_ci'
          · simpa [σ', hi, SGridConfig.set, SGridConfig.cta, upd] using hth c' i'
        · simpa [σ', hc, SGridConfig.set, SGridConfig.cta, upd] using hth c' i'
      · intro c'
        by_cases hc : c' = c
        · subst hc; simpa [SGridConfig.set, upd] using hloc'
        · simpa [SGridConfig.set, hc, upd] using hloc c'
      · have hmem' := GridMemInv.store_list hone hw8 ops _ _ hmem hops_match
        have hglob_eq : (g.set c { threads := upd (g.cta c).threads i t', sh := sh' }).global =
            ops.foldl (fun gm (_, a, w, v) => gm.store a w v) g.global := hglob'
        have hex_eq : (fun c' i' sw' => (sim c' i').execd (σ' c' i') sw') =
            (fun c' i' sw' => (sim c' i').execd (σ c' i') sw' ∨
              (c' = c ∧ i' = i ∧ ∃ a w v, (sw', a, w, v) ∈ ops)) := by
          funext c' i' sw'
          by_cases hc : c' = c
          · subst hc
            by_cases hi : i' = i
            · subst hi
              apply propext
              simpa [σ'] using hexecd' sw'
            · apply propext; simp [σ', hi]
          · apply propext; simp [σ', hc]
        rw [hglob_eq, hex_eq]
        exact hmem'
    | barFire hbar =>
      rename_i key
      refine ⟨σ, ?_, ?_, hmem⟩
      · intro c' i'
        by_cases hc : c' = c
        · subst hc
          simp only [SGridConfig.set, SGridConfig.cta, upd, ↓reduceIte, SCTAConfig.releaseBar]
          by_cases hcond : ((g.ctas c').threads i').th.status = .atBar key.2 ∧ (L.cta c'.val).rankOf i'.val = key.1
          · simp only [hcond, and_self, ↓reduceIte]
            exact (sim c' i').bar_resume (σ c' i') ((g.cta c').threads i') key.2 (hth c' i') hcond.1
          · simp only [hcond, ↓reduceIte]
            exact hth c' i'
        · simpa [SGridConfig.set, SGridConfig.cta, upd, hc] using hth c' i'
      · intro c'
        by_cases hc : c' = c
        · subst hc; simpa [SGridConfig.set, upd] using (aux c').bar_local (g.cta c') key (hloc c') hbar
        · simpa [SGridConfig.set, upd, hc] using hloc c'
    | clusterFire hcl =>
      refine ⟨σ, ?_, ?_, hmem⟩
      · intro c' i'
        by_cases hc : c' = c
        · subst hc; simpa [SGridConfig.set, SGridConfig.cta, upd, SCTAConfig.releaseCluster] using hth c' i'
        · simpa [SGridConfig.set, SGridConfig.cta, upd, hc] using hth c' i'
      · intro c'
        by_cases hc : c' = c
        · subst hc; simpa [SGridConfig.set, upd] using (aux c').cluster_local (g.cta c') (hloc c') hcl
        · simpa [SGridConfig.set, upd, hc] using hloc c'
    | asyncComplete hin hready hperf =>
      rename_i j op rs sh'
      obtain ⟨hglob', hloc', σ_c', hth_c', hex_c'⟩ :=
        (aux c).async_sound (g.cta c) (σ c) j op rs sh' (hloc c) (hth c) hin hready hperf
      let σ' : ∀ c' i', (sim c' i').State := fun c' i' =>
        if hc : c' = c then hc ▸ σ_c' i' else σ c' i'
      refine ⟨σ', ?_, ?_, ?_⟩
      · intro c' i'
        by_cases hc : c' = c
        · subst hc; simpa [σ', SGridConfig.set, SGridConfig.cta, upd] using hth_c' i'
        · simpa [σ', hc, SGridConfig.set, SGridConfig.cta, upd] using hth c' i'
      · intro c'
        by_cases hc : c' = c
        · subst hc; simpa [SGridConfig.set, upd] using hloc'
        · simpa [SGridConfig.set, upd, hc] using hloc c'
      · have hex_eq : (fun c' i' sw' => (sim c' i').execd (σ' c' i') sw') =
            (fun c' i' sw' => (sim c' i').execd (σ c' i') sw') := by
          funext c' i' sw'
          by_cases hc : c' = c
          · subst hc; apply propext; simpa [σ'] using hex_c' i' sw'
          · simp [σ', hc]
        rw [show (g.set c { threads := (g.cta c).setRegs rs, sh := sh' }).global = g.global from hglob', hex_eq]
        exact hmem
    | warp hgrp hearly hwarp =>
      rename_i t₀ ws ths sh'
      obtain ⟨hglob', hloc', σ_c', hth_c', hex_c'⟩ :=
        (aux c).warp_sound (g.cta c) (σ c) t₀ ws ths sh' (hloc c) (hth c) hgrp hearly hwarp
      let σ' : ∀ c' i', (sim c' i').State := fun c' i' =>
        if hc : c' = c then hc ▸ σ_c' i' else σ c' i'
      refine ⟨σ', ?_, ?_, ?_⟩
      · intro c' i'
        by_cases hc : c' = c
        · subst hc
          simp only [σ', SGridConfig.set, SGridConfig.cta, upd, ↓reduceDIte, ↓reduceIte]
          exact hth_c' i'
        · simpa [σ', hc, SGridConfig.set, SGridConfig.cta, upd] using hth c' i'
      · intro c'
        by_cases hc : c' = c
        · subst hc; simpa [SGridConfig.set, upd] using hloc'
        · simpa [SGridConfig.set, upd, hc] using hloc c'
      · have hex_eq : (fun c' i' sw' => (sim c' i').execd (σ' c' i') sw') =
            (fun c' i' sw' => (sim c' i').execd (σ c' i') sw') := by
          funext c' i' sw'
          by_cases hc : c' = c
          · subst hc; apply propext; simpa [σ'] using hex_c' i' sw'
          · simp [σ', hc]
        simp only [SGridConfig.set]
        rw [hglob', hex_eq]
        exact hmem
    | pairEarly hgrp hpair =>
      rename_i t₀ ws sh'
      have hglob' : sh'.global = (g.cta c).sh.global := pairEarly_global_eq hpair
      obtain ⟨hloc', σ_c', hth_c', hex_c'⟩ :=
        (aux c).pair_sound (g.cta c) (σ c) t₀ ws sh' (hloc c) (hth c) hgrp hpair
      let σ' : ∀ c' i', (sim c' i').State := fun c' i' =>
        if hc : c' = c then hc ▸ σ_c' i' else σ c' i'
      refine ⟨σ', ?_, ?_, ?_⟩
      · intro c' i'
        by_cases hc : c' = c
        · subst hc
          simp only [σ', SGridConfig.set, SGridConfig.cta, upd, ↓reduceDIte, ↓reduceIte]
          exact hth_c' i'
        · simpa [σ', hc, SGridConfig.set, SGridConfig.cta, upd] using hth c' i'
      · intro c'
        by_cases hc : c' = c
        · subst hc; simpa [SGridConfig.set, upd] using hloc'
        · simpa [SGridConfig.set, upd, hc] using hloc c'
      · have hex_eq : (fun c' i' sw' => (sim c' i').execd (σ' c' i') sw') =
            (fun c' i' sw' => (sim c' i').execd (σ c' i') sw') := by
          funext c' i' sw'
          by_cases hc : c' = c
          · subst hc; apply propext; simpa [σ'] using hex_c' i' sw'
          · simp [σ', hc]
        simp only [SGridConfig.set]
        rw [hglob', hex_eq]
        exact hmem
  | @clc c j rank targets multicast victim sh' hin _ hperf =>
    apply GridInv.cancel
    have hglob' : sh'.global = g.global := performClc_global_eq hperf
    have hloc' : (aux c).localInv sh'.toCTALocal :=
      (aux c).clc_local (g.cta c) j rank targets multicast _ sh' (hloc c) hin hperf
    refine ⟨σ, fun c' i' => ?_, fun c' => ?_, ?_⟩
    · by_cases hc : c' = c
      · subst hc; simpa [SGridConfig.set, SGridConfig.cta, upd] using hth c' i'
      · simpa [SGridConfig.set, SGridConfig.cta, upd, hc] using hth c' i'
    · by_cases hc : c' = c
      · subst hc; simpa [SGridConfig.set, upd] using hloc'
      · simpa [SGridConfig.set, upd, hc] using hloc c'
    · simpa [SGridConfig.set, hglob'] using hmem

/-- Multi-step `SGridStep*` preservation theorem over arbitrary finite interleavings. -/
theorem GridInv.star {m n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    {body : Stmt}
    {sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (allR c i) (allW c i) body}
    {aux : ∀ (c : Fin m), CTAAuxSound (L.cta c.val) (envV c) M₀ (allR c) (allW c) body (sim c)}
    (hone : GridOneWriter M₀ envV allW)
    (hw8 : ∀ c i, ∀ sw ∈ allW c i, sw.width.bytes ≤ 8)
    {g₀ g : SGridConfig 𝕜 m n}
    (hinv : GridInv L M₀ envV allW allR body sim aux g₀)
    (hstar : Relation.ReflTransGen (SGridStep L) g₀ g) :
    GridInv L M₀ envV allW allR body sim aux g := by
  induction hstar with
  | refl => exact hinv
  | tail _ hstep ih => exact ih.step hone hw8 hstep

/-- **Main Grid Final-Memory Soundness Theorem** (zero `sorry`, completely general across
arbitrary multi-CTA, multi-thread interleavings of structured PTX kernels):

For EVERY finished grid state `g_f` reachable via `Relation.ReflTransGen (SGridStep L)` from
`SGridConfig.init body L regs M₀`, under `CellsDisjoint M₀`, `CellsLe8 M₀`, `GridReadsSeeInitial`,
`GridOneWriter`, and `sw.width.bytes ≤ 8`:
1. `g_f.global` has non-overlapping cells (`CellsDisjoint g_f.global`);
2. Every enabled symbolic write `(c, i, sw)` of a non-canceled CTA landing at address `a`
   corresponds to an actual cell `g_f.global.rd a = some ⟨sw.width, v⟩` whose value `v` agrees
   (`Val.Agree`) with some enabled symbolic writer `(c*, i*, sw*)` landing at `(a, sw.width)`;
3. Every frame address `a` (`GridFrameAddr`) retains its exact initial cell `g_f.global.rd a = M₀.rd a`. -/
theorem sgrid_finished_finalMem_sound {m n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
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
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    MemRead.CellsDisjoint g_f.global ∧
    (∀ (c : Fin m) (i : Fin n) (sw : SymGlobalWrite) (a : Nat),
      (g_f.ctas c).phase ≠ .canceled →
      sw ∈ allW c i → sw.RunsAt (envV c i) M₀ a →
      ∃ (c' : Fin m) (i' : Fin n) (sw' : SymGlobalWrite) (v : Val 𝕜),
        sw' ∈ allW c' i' ∧ sw'.width = sw.width ∧ sw'.RunsAt (envV c' i') M₀ a ∧
        g_f.global.rd a = some ⟨sw.width, v⟩ ∧
        ∀ u, sw'.val.evalVal (envV c' i') M₀ = some u → Val.Agree sw.width u v) ∧
    (∀ a : Nat, GridFrameAddr M₀ envV allW a → g_f.global.rd a = M₀.rd a) := by
  have hinv_f := (GridInv.init (sim := sim) (aux := aux) regs hdisj hM0_le8 hrsi).star hone hw8 hrun
  obtain ⟨σ, hth, _, hmem⟩ := hinv_f
  refine ⟨hmem.disjoint, ?_, hmem.frameEq⟩
  intro c i sw a hnc hmemW hrunW
  have hex : (sim c i).execd (σ c i) sw :=
    (sim c i).done_complete (σ c i) ((g_f.cta c).threads i) (hth c i) (hfin c i hnc) sw hmemW a hrunW
  obtain ⟨c', i', sw', v, hmem', _, hweq', hrun', hrd', hval'⟩ :=
    hmem.written c i sw a hmemW hex hrunW
  exact ⟨c', i', sw', v, hmem', hweq', hrun', hrd', hval'⟩

/-- Non-CLC specialization of `sgrid_finished_finalMem_sound`: when `aux`'s local invariant rules out
in-flight `clusterlaunchcontrol.try_cancel` operations, no CTA is ever canceled and EVERY CTA's
enabled symbolic writes unconditionally appear in `g_f.global`. -/
theorem sgrid_finished_finalMem_sound_of_noClc {m n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)}
    {allW : Fin m → Fin n → List SymGlobalWrite}
    {allR : Fin m → Fin n → Nat → Width → Prop}
    {body : Stmt}
    (sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (allR c i) (allW c i) body)
    (aux : ∀ (c : Fin m), CTAAuxSound (L.cta c.val) (envV c) M₀ (allR c) (allW c) body (sim c))
    (hnoClc : ∀ c loc, (aux c).localInv loc → ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false)
    (regs : Fin m → Fin n → RegFile 𝕜)
    (hdisj : MemRead.CellsDisjoint M₀)
    (hM0_le8 : M₀.CellsLe8)
    (hrsi : GridReadsSeeInitial M₀ envV allW allR)
    (hone : GridOneWriter M₀ envV allW)
    (hw8 : ∀ c i, ∀ sw ∈ allW c i, sw.width.bytes ≤ 8)
    {g_f : SGridConfig 𝕜 m n}
    (hrun : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g_f)
    (hfin : g_f.Finished) :
    MemRead.CellsDisjoint g_f.global ∧
    (∀ (c : Fin m) (i : Fin n) (sw : SymGlobalWrite) (a : Nat),
      sw ∈ allW c i → sw.RunsAt (envV c i) M₀ a →
      ∃ (c' : Fin m) (i' : Fin n) (sw' : SymGlobalWrite) (v : Val 𝕜),
        sw' ∈ allW c' i' ∧ sw'.width = sw.width ∧ sw'.RunsAt (envV c' i') M₀ a ∧
        g_f.global.rd a = some ⟨sw.width, v⟩ ∧
        ∀ u, sw'.val.evalVal (envV c' i') M₀ = some u → Val.Agree sw.width u v) ∧
    (∀ a : Nat, GridFrameAddr M₀ envV allW a → g_f.global.rd a = M₀.rd a) := by
  have hnc_all : ∀ c : Fin m, (g_f.ctas c).phase ≠ .canceled := by
    clear hfin
    have hinv0 := GridInv.init (sim := sim) (aux := aux) regs hdisj hM0_le8 hrsi
    have hjoint : GridInv L M₀ envV allW allR body sim aux g_f ∧ ∀ c, (g_f.ctas c).phase ≠ .canceled := by
      induction hrun with
      | refl =>
        exact ⟨hinv0, fun c => by simp [SGridConfig.init]⟩
      | tail _ hstep ih =>
        refine ⟨ih.1.step hone hw8 hstep, ?_⟩
        cases hstep with
        | @cta c₀ s₀ _ _ =>
          intro c
          by_cases hc : c = c₀
          · subst hc; simp [SGridConfig.setPhase, upd]
          · simpa [SGridConfig.setPhase, SGridConfig.set, upd, hc] using ih.2 c
        | @clc c₀ j rank targets multicast victim sh' hin _ _ =>
          obtain ⟨_, _, hloc, _⟩ := ih.1
          have hmem : AsyncOp.clcCancel rank targets multicast ∈ _ := List.mem_of_getElem? hin
          have hbad := hnoClc c₀ _ (hloc c₀) _ hmem
          simp at hbad
    exact hjoint.2
  obtain ⟨hd, hw, hf⟩ :=
    sgrid_finished_finalMem_sound sim aux regs hdisj hM0_le8 hrsi hone hw8 hrun hfin
  exact ⟨hd, fun c i sw a hmem hrunW => hw c i sw a (hnc_all c) hmem hrunW, hf⟩

end GridComposition

/-! ## 3.3. Compositional Structured `Stmt` Symbolic-Execution Builder (`SymStmt → ThreadSim`) -/

section StructuredBuilder
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Helper: `SymRegs.set` preserves `base`. -/
theorem SymRegs.base_set (r : SymRegs) (τ : Ty) (k : Nat) (v : SymTerm) :
    (r.set τ k v).base = r.base := rfl

/-- Helper: `SymRegs.merge` preserves the first branch's `base`. -/
theorem SymRegs.base_merge (c : SymTerm) (a b : SymRegs) :
    (SymRegs.merge c a b).base = a.base := rfl

/-- General `foldl` preservation of `SymRegs.base` under `SymRegs.set`. -/
theorem SymRegs.base_foldl_set {α : Type} (l : List α) (f : α → Ty × Nat × SymTerm) (r : SymRegs) :
    (l.foldl (fun r x => let p := f x; r.set p.1 p.2.1 p.2.2) r).base = r.base := by
  induction l generalizing r with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, SymRegs.base_set]

/-- Helper: `SymRegs.stepGuarded` preserves `base`. -/
theorem SymRegs.base_stepGuarded (r : SymRegs) (L : Launch 𝕜) (gt : SymTerm) (i : Instr)
    (site : Nat) (lanes : Bool := false) (strong : Bool := false) :
    (r.stepGuarded L gt i site lanes strong).base = r.base := by
  unfold SymRegs.stepGuarded
  let r' := r.stepProbes L i site lanes strong
  let ghosts := (SymRegs.probeGhosts i).filter fun (τ, k) => r'.map.contains (tyCode τ, k) || r.map.contains (tyCode τ, k)
  exact SymRegs.base_foldl_set (i.dsts ++ ghosts)
    (fun (τ, k) => (τ, k, SymTerm.mk3 .selp gt (r'.get τ k) (r.get τ k))) r

set_option maxHeartbeats 800000 in
/-- Helper: `exec` never modifies `th.sharedBase`. -/
theorem exec_sharedBase_eq {L : Launch 𝕜} {tid : Nat} {i : Instr} {th th' : Thread 𝕜}
    {sh sh' : CTAShared 𝕜} (h : exec L tid i th sh = .next th' sh') :
    th'.sharedBase = th.sharedBase := by
  have hfold : ∀ {w : Width} (ds : List (Reg (.bits w))) (vs : List (Val 𝕜)) (th0 : Thread 𝕜),
      ((ds.zip vs).foldl (fun th (r, v) => th.set r v) th0).sharedBase = th0.sharedBase := by
    intro w ds
    induction ds with
    | nil => intro vs th0; simp
    | cons d rest ih =>
      intro vs th0
      cases vs with
      | nil => rfl
      | cons v vs => simp only [List.zip_cons_cons, List.foldl_cons, ih]; rfl
  have hopt : ∀ {τ : Ty} (o : Option (Reg τ)) (v : τ.Holds 𝕜) (th0 : Thread 𝕜),
      (th0.setOpt o v).sharedBase = th0.sharedBase := by
    intro τ o v th0; cases o <;> rfl
  have hnext : ∀ (th0 : Thread 𝕜), th0.next.sharedBase = th0.sharedBase := fun _ => rfl
  have hset : ∀ {τ : Ty} (r : Reg τ) (v : τ.Holds 𝕜) (th0 : Thread 𝕜),
      (th0.set r v).sharedBase = th0.sharedBase := fun _ _ _ => rfl
  cases i
  all_goals simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
  all_goals (repeat' split at h) <;> cases h
  all_goals first | rfl | simp only [hnext, hfold, hopt, hset]

/-- `execG` never modifies `th.sharedBase`. -/
theorem execG_sharedBase_eq {L : Launch 𝕜} {tid : Nat} {gi : GInstr} {th th' : Thread 𝕜}
    {sh sh' : CTAShared 𝕜} (h : execG L tid gi th sh = .next th' sh') :
    th'.sharedBase = th.sharedBase := by
  have hacc : ∀ (h : execAccess L tid gi.instr th sh = .next th' sh'), th'.sharedBase = th.sharedBase := by
    intro h
    unfold execAccess at h
    split_ifs at h
    split at h
    · rename_i th'' sh'' he
      injection h with h1 _; subst h1
      simpa using exec_sharedBase_eq he
    · rename_i o hne
      exact (hne _ _ h).elim
  unfold execG at h
  cases hg : gi.guard with
  | none => rw [hg] at h; exact hacc h
  | some c =>
    rw [hg] at h; dsimp only at h
    split_ifs at h
    · exact hacc h
    · injection h with h1 _; subst h1; rfl

/-- Helper: `SymRegs.BaseReadsVal` transfers whenever `r'.base = r.base` and `th'.sharedBase = th.sharedBase`. -/
theorem baseReadsVal_congr {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r r' : SymRegs} {th th' : Thread 𝕜}
    (hb : r.BaseReadsVal envV M₀ th) (hrb : r'.base = r.base) (htb : th'.sharedBase = th.sharedBase) :
    r'.BaseReadsVal envV M₀ th' := by
  unfold SymRegs.BaseReadsVal at hb ⊢
  rw [hrb, htb]; exact hb

/-- Helper: guard term of a `GInstr` under symbolic registers `r`. -/
def gInstrGuardTerm (r : SymRegs) (gi : GInstr) : SymTerm :=
  (gi.guard.map r.guard).getD (.const 1)

theorem readsVal_gInstrGuard {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {rf : RegFile 𝕜} (hr : r.DescribesVal envV M₀ rf) (gi : GInstr) :
    ReadsVal envV M₀ .pred (gInstrGuardTerm r gi) (gi.guard.all (·.holds rf)) := by
  cases hg : gi.guard with
  | none =>
    intro v hv
    simp only [gInstrGuardTerm, hg, Option.map_none, Option.getD_none, SymTerm.evalVal, Option.some.injEq] at hv
    simpa using hv.symm
  | some c =>
    simpa [gInstrGuardTerm, hg] using readsVal_guard hr c

/-- Helper: `exec` of `.ret` marks the thread exited while leaving registers and global memory
unchanged. -/
theorem exec_ret_effect {L : Launch 𝕜} {tid : Nat} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid .ret th sh = .next th' sh') :
    th'.regs = th.regs ∧ th'.status = .exited ∧ sh' = sh := by
  simp only [exec, Outcome.next.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

/-- Helper: `exec` of a store `.st` / `.stv` preserves `th.status`. -/
theorem exec_st_status_eq {L : Launch 𝕜} {tid : Nat} {sp : Space} {t : ITy} {w : Width}
    {a : Address sp.addrTy} {v : Operand (.bits w)} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.st sp t w a v) th sh = .next th' sh') :
    th'.status = th.status := by
  simp only [exec, withSome] at h
  (repeat' split at h) <;> (cases h; try rfl)

theorem exec_stv_status_eq {L : Launch 𝕜} {tid : Nat} {sp : Space} {t : ITy} {w : Width}
    {a : Address sp.addrTy} {vs : List (Operand (.bits w))} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : exec L tid (.stv sp t w a vs) th sh = .next th' sh') :
    th'.status = th.status := by
  simp only [exec, withSome] at h
  (repeat' split at h) <;> (cases h; try rfl)

/-- Helper: `execG` preserves `th.status` whenever the underlying `exec` does. -/
theorem execG_status_eq {L : Launch 𝕜} {tid : Nat} {gi : GInstr} {th th' : Thread 𝕜}
    {sh sh' : CTAShared 𝕜}
    (hstep : ∀ th'' sh'', exec L tid gi.instr th sh = .next th'' sh'' → th''.status = th.status)
    (h : execG L tid gi th sh = .next th' sh') :
    th'.status = th.status := by
  have hacc : ∀ (h : execAccess L tid gi.instr th sh = .next th' sh'), th'.status = th.status := by
    intro h
    unfold execAccess at h
    split_ifs at h
    split at h
    · rename_i th'' sh'' he
      injection h with h1 _; subst h1
      exact hstep th'' sh'' he
    · rename_i o hne
      exact (hne _ _ h).elim
  unfold execG at h
  cases hg : gi.guard with
  | none => rw [hg] at h; exact hacc h
  | some c =>
    rw [hg] at h; dsimp only at h
    split_ifs at h
    · exact hacc h
    · injection h with h1 _; subst h1; rfl

/-- Compositional, syntax-directed value-level symbolic execution judgment for structured PTX
statements (`Stmt`), directly connecting single-step `StepSoundVal` lemmas (`stepGuarded_sound_val_of`,
`DescribesVal.merge`, `readsVal_guard`, `exec_global_frame`, `exec_st_global_val`,
`exec_stv_global_val`) to small-step `sexec` / `ThreadSim` execution.

The boolean `mayExit` tracks whether the statement may execute `.ret`; `seq` and `SymCont.cons`
require that no enabled global write can follow a statement with `mayExit = true`. -/
inductive SymStmt (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (R_env : Nat → Width → Prop) : SymRegs → Stmt → SymRegs → List SymGlobalWrite → Bool → Prop where
  /-- `Stmt.skip`: no register or global-memory change, no writes. -/
  | skip (r : SymRegs) :
      SymStmt L tid envV M₀ R_env r .skip r [] false
  /-- Guarded non-global-store, non-`bra`, non-`ret` instruction backed by single-step value
  soundness (`StepSoundVal`). -/
  | instr_pure {r r' : SymRegs} {gi : GInstr}
      (hnbra : ∀ tgt, gi.instr ≠ .bra tgt)
      (hng : gi.instr.mayWriteGlobal = false)
      (hbase_eq : r'.base = r.base)
      (hstep : ∀ (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
        r.DescribesVal envV M₀ th.regs →
        r.BaseReadsVal envV M₀ th →
        th.status = .running →
        (∀ a_r w_r, R_env a_r w_r → sh.global.load a_r w_r = M₀.load a_r w_r) →
        execG L tid gi th sh = .next th' sh' →
        r'.DescribesVal envV M₀ th'.regs ∧ th'.status ≠ .exited) :
      SymStmt L tid envV M₀ R_env r (.instr gi) r' [] false
  /-- Guarded `.ret` instruction (`mayExit = true`). -/
  | instr_ret {r : SymRegs} {gi : GInstr}
      (hret : gi.instr = .ret) :
      SymStmt L tid envV M₀ R_env r (.instr gi) r [] true
  /-- Guarded scalar global/generic store `.st sp t w a v` (with `w = t.width`): emits one
  symbolic global write event `⟨gInstrGuardTerm r gi, r.addr a, t.width, r.opnd v⟩`. -/
  | instr_st {r : SymRegs} {gi : GInstr} {sp : Space} {t : ITy} {w : Width}
      {a : Address sp.addrTy} {v : Operand (.bits w)}
      (hgi : gi.instr = .st sp t w a v)
      (hsp : sp = .global ∨ sp = .generic)
      (hweq : w = t.width)
      (hguardDef : ∀ rf : RegFile 𝕜, r.DescribesVal envV M₀ rf →
        ∃ b : Bool, (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int (if b then 1 else 0)))
      (haddr : ∀ (th : Thread 𝕜) (p : Nat),
        r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? sp a = some p → (r.addr a).evalVal envV M₀ = some (.int p)) :
      SymStmt L tid envV M₀ R_env r (.instr gi) r
        [⟨gInstrGuardTerm r gi, r.addr a, t.width, r.opnd v⟩] false
  /-- Guarded vector global/generic store `.stv sp t w a vs` (with `w = t.width`): emits one
  symbolic global write event per vector element. -/
  | instr_stv {r : SymRegs} {gi : GInstr} {sp : Space} {t : ITy} {w : Width}
      {a : Address sp.addrTy} {vs : List (Operand (.bits w))}
      (hgi : gi.instr = .stv sp t w a vs)
      (hsp : sp = .global ∨ sp = .generic)
      (hweq : w = t.width)
      (hguardDef : ∀ rf : RegFile 𝕜, r.DescribesVal envV M₀ rf →
        ∃ b : Bool, (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int (if b then 1 else 0)))
      (haddr : ∀ (th : Thread 𝕜) (p : Nat),
        r.DescribesVal envV M₀ th.regs → r.BaseReadsVal envV M₀ th →
        th.addrIn? sp a = some p → ∀ j < vs.length,
        (vecCellTerm (r.addr a) t j).evalVal envV M₀ = some (.int (p + j * t.width.bytes))) :
      SymStmt L tid envV M₀ R_env r (.instr gi) r
        (vs.zipIdx.map fun (v, j) => ⟨gInstrGuardTerm r gi, vecCellTerm (r.addr a) t j, t.width, r.opnd v⟩) false
  /-- Sequential composition `Stmt.seq`. -/
  | seq {r₀ r₁ r₂ : SymRegs} {s₁ s₂ : Stmt} {ws₁ ws₂ : List SymGlobalWrite} {e₁ e₂ : Bool}
      (hexit : e₁ = true → ∀ sw ∈ ws₂, ∀ a, ¬ sw.RunsAt envV M₀ a) :
      SymStmt L tid envV M₀ R_env r₀ s₁ r₁ ws₁ e₁ →
      SymStmt L tid envV M₀ R_env r₁ s₂ r₂ ws₂ e₂ →
      SymStmt L tid envV M₀ R_env r₀ (.seq s₁ s₂) r₂ (ws₁ ++ ws₂) (e₁ || e₂)
  /-- Conditional `Stmt.ite` when the guard is symbolically known true (`= some (.int 1)`). -/
  | ite_true {r₀ r₁ : SymRegs} {c : Guard} {s₁ s₂ : Stmt} {ws : List SymGlobalWrite} {e : Bool}
      (htrue : (r₀.guard c).evalVal envV M₀ = some (.int 1)) :
      SymStmt L tid envV M₀ R_env r₀ s₁ r₁ ws e →
      SymStmt L tid envV M₀ R_env r₀ (.ite c s₁ s₂) r₁ ws e
  /-- Conditional `Stmt.ite` when the guard is symbolically known false (`= some (.int 0)`). -/
  | ite_false {r₀ r₁ : SymRegs} {c : Guard} {s₁ s₂ : Stmt} {ws : List SymGlobalWrite} {e : Bool}
      (hfalse : (r₀.guard c).evalVal envV M₀ = some (.int 0)) :
      SymStmt L tid envV M₀ R_env r₀ s₂ r₁ ws e →
      SymStmt L tid envV M₀ R_env r₀ (.ite c s₁ s₂) r₁ ws e
  /-- Conditional `Stmt.ite` with full symbolic `SymRegs.merge` across both branches (using
  `StepSoundVal.DescribesVal.merge`). -/
  | ite_merge {r₀ r₁ r₂ : SymRegs} {c : Guard} {s₁ s₂ : Stmt} {ws₁ ws₂ : List SymGlobalWrite} {e₁ e₂ : Bool}
      (hbase₁ : r₁.base = r₀.base)
      (hbase₂ : r₂.base = r₀.base)
      (hguardDef : ∀ rf : RegFile 𝕜, r₀.DescribesVal envV M₀ rf →
        ∃ b : Bool, (r₀.guard c).evalVal envV M₀ = some (.int (if b then 1 else 0)))
      (hdis₁ : (r₀.guard c).evalVal envV M₀ = some (.int 0) →
        ∀ sw ∈ ws₁, ∀ a, ¬ sw.RunsAt envV M₀ a)
      (hdis₂ : (r₀.guard c).evalVal envV M₀ = some (.int 1) →
        ∀ sw ∈ ws₂, ∀ a, ¬ sw.RunsAt envV M₀ a)
      (hfast : ∀ (rf : RegFile 𝕜) τ k d,
        (((r₀.guard c).evalVal envV M₀ = some (.int 1) ∧ r₁.DescribesVal envV M₀ rf) ∨
         ((r₀.guard c).evalVal envV M₀ = some (.int 0) ∧ r₂.DescribesVal envV M₀ rf)) →
        (SymTerm.fastDivOf? (r₀.guard c) (r₁.get τ k) (r₂.get τ k) <|>
         SymTerm.fastRemOf? (r₀.guard c) (r₁.get τ k) (r₂.get τ k)) = some d →
        ReadsVal envV M₀ τ d (rf.get ⟨k⟩)) :
      SymStmt L tid envV M₀ R_env r₀ s₁ r₁ ws₁ e₁ →
      SymStmt L tid envV M₀ R_env r₀ s₂ r₂ ws₂ e₂ →
      SymStmt L tid envV M₀ R_env r₀ (.ite c s₁ s₂) (SymRegs.merge (r₀.guard c) r₁ r₂) (ws₁ ++ ws₂) (e₁ || e₂)
  /-- Last iteration of `Stmt.doWhile b c`: runs `b` once (`e = false`), after which `c` is false
  and the loop exits via `.skip`. -/
  | doWhile_base {r₀ r₁ : SymRegs} {b : Stmt} {c : Guard} {ws : List SymGlobalWrite}
      (hfalse : (r₁.guard c).evalVal envV M₀ = some (.int 0)) :
      SymStmt L tid envV M₀ R_env r₀ b r₁ ws false →
      SymStmt L tid envV M₀ R_env r₀ (.doWhile b c) r₁ ws false
  /-- Inductive iteration of `Stmt.doWhile b c`: runs `b` once (`e = false`), after which `c` is
  true, then continues the remaining iterations of `.doWhile b c`. -/
  | doWhile_step {r₀ r₁ r₂ : SymRegs} {b : Stmt} {c : Guard} {ws₁ ws₂ : List SymGlobalWrite} {e : Bool}
      (htrue : (r₁.guard c).evalVal envV M₀ = some (.int 1)) :
      SymStmt L tid envV M₀ R_env r₀ b r₁ ws₁ false →
      SymStmt L tid envV M₀ R_env r₁ (.doWhile b c) r₂ ws₂ e →
      SymStmt L tid envV M₀ R_env r₀ (.doWhile b c) r₂ (ws₁ ++ ws₂) e
  /-- Consequence / post-condition weakening rule (used by `ite_merge` via `DescribesVal.merge`). -/
  | weaken {r₀ r₁ r₁' : SymRegs} {s : Stmt} {ws : List SymGlobalWrite} {e : Bool}
      (hbase : r₁'.base = r₁.base)
      (hpost : ∀ rf : RegFile 𝕜, r₁.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf) :
      SymStmt L tid envV M₀ R_env r₀ s r₁ ws e →
      SymStmt L tid envV M₀ R_env r₀ s r₁' ws e

/-- Typed symbolic continuation stack matching `SThread.cont : List Stmt` 1-to-1. -/
inductive SymCont (L : Launch 𝕜) (tid : Nat) (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    (R_env : Nat → Width → Prop) : SymRegs → List Stmt → SymRegs → List SymGlobalWrite → Prop where
  | nil (r : SymRegs) : SymCont L tid envV M₀ R_env r [] r []
  | cons {r₀ r₁ r₂ : SymRegs} {s : Stmt} {k : List Stmt} {ws₁ ws₂ : List SymGlobalWrite} {e : Bool}
      (hexit : e = true → ∀ sw ∈ ws₂, ∀ a, ¬ sw.RunsAt envV M₀ a) :
      SymStmt L tid envV M₀ R_env r₀ s r₁ ws₁ e →
      SymCont L tid envV M₀ R_env r₁ k r₂ ws₂ →
      SymCont L tid envV M₀ R_env r₀ (s :: k) r₂ (ws₁ ++ ws₂)

/-- Helper: weakening the entry `SymRegs` of a `SymCont` is pushed into its head statement, or if
`k = []` simply transfers the post-register relation. Here we only need `SymCont.weakenPre` when
the weakening comes from `SymStmt.weaken`! Actually, `SymStmt.weaken` needs `SymCont` to step
through `hs` directly — wait: `hs` outputs `r₁` and `hk` expects `r₁'`, so a 1-step reduction on
`SymStmt.weaken` needs `SymCont.weakenEntry`! Let's prove `SymCont.weakenEntry` cleanly:
simply push `weaken` onto the LAST statement before `hk` — or EVEN BETTER, put `weakenEntry`
directly on `SymCont` (`SymCont.weaken`)! Let's check: putting `weaken` on `SymStmt` alone works
immediately if `ih` takes ANY post-register predicate `hpost : ∀ rf, r₁.DescribesVal → r₁'.DescribesVal`!
Even simpler: `SymCont.cast` constructor! Look how clean 1 constructor on `SymCont` is! -/
theorem SymCont.weakenHead {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {r₀ r₁ r₁' r₂ : SymRegs} {s : Stmt} {k : List Stmt}
    {ws₁ ws₂ : List SymGlobalWrite} {e : Bool}
    (hbase : r₁'.base = r₁.base)
    (hpost : ∀ rf : RegFile 𝕜, r₁.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf)
    (hexit : e = true → ∀ sw ∈ ws₂, ∀ a, ¬ sw.RunsAt envV M₀ a)
    (hs : SymStmt L tid envV M₀ R_env r₀ s r₁ ws₁ e)
    (hk : SymCont L tid envV M₀ R_env r₁' k r₂ ws₂) :
    SymCont L tid envV M₀ R_env r₀ (s :: k) r₂ (ws₁ ++ ws₂) :=
  SymCont.cons hexit (SymStmt.weaken hbase hpost hs) hk

/-- Helper: `sexec` on `.instr gi :: k` returning `.next` reduces directly to `execG`. -/
private theorem sexec_instr_next {L : Launch 𝕜} {tid : Nat} {gi : GInstr} {k : List Stmt}
    {th : Thread 𝕜} {st' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (h : sexec L tid ⟨th, .instr gi :: k⟩ sh = some (.next st' sh')) :
    ∃ th1, execG L tid gi th sh = .next th1 sh' ∧ st' = ⟨th1, k⟩ := by
  simp only [sexec] at h
  split at h
  · cases h
  · cases hge : execG L tid gi th sh with
    | next th1 sh1 =>
      rw [hge] at h
      simp only [Option.some.injEq, SOutcome.next.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨th1, rfl, rfl⟩
    | block => rw [hge] at h; cases h
    | wrong _ => rw [hge] at h; cases h

/-- Helper: folding `ops` built by zipping `vs` with `xs` matches `exec_stv_global_val`'s foldl. -/
private theorem foldl_stv_ops_eq {gTerm aTerm : SymTerm} {t : ITy} {w : Width} {p : Nat} {r : SymRegs}
    (vs : List (Operand (.bits w))) (xs : List (Val 𝕜)) (hlen : xs.length = vs.length) (gm : Mem 𝕜) :
    ((vs.zipIdx.zip xs).map fun ((v, j), x) =>
      ((⟨gTerm, vecCellTerm aTerm t j, t.width, r.opnd v⟩ : SymGlobalWrite),
        p + j * t.width.bytes, t.width, x)).foldl
      (fun g (_, a, tw, x) => g.store a tw x) gm =
    ((List.range xs.length).zip xs).foldl
      (fun g (j, x) => g.store (p + j * t.width.bytes) t.width x) gm := by
  have hgen : ∀ (n : Nat) (vs : List (Operand (.bits w))) (xs : List (Val 𝕜)) (_ : xs.length = vs.length) (gm : Mem 𝕜),
      ((vs.zipIdx n |>.zip xs).map fun ((v, j), x) =>
        ((⟨gTerm, vecCellTerm aTerm t j, t.width, r.opnd v⟩ : SymGlobalWrite),
          p + j * t.width.bytes, t.width, x)).foldl
        (fun g (_, a, tw, x) => g.store a tw x) gm =
      (((List.range xs.length).map (· + n)).zip xs).foldl
        (fun g (j, x) => g.store (p + j * t.width.bytes) t.width x) gm := by
    intro n vs
    induction vs generalizing n with
    | nil =>
      intro xs hlen gm
      cases xs with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons v vs ih =>
      intro xs hlen gm
      cases xs with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, List.foldl_cons,
          List.length_cons, List.range_succ_eq_map, Nat.zero_add]
        have hmap : List.map (· + n) (List.map (· + 1) (List.range xs.length)) =
            List.map (· + (n + 1)) (List.range xs.length) := by
          rw [List.map_map]
          congr 1; funext k; dsimp only [Function.comp]; omega
        rw [hmap]
        exact ih (n + 1) xs (by simpa using hlen) _
  simpa using hgen 0 vs xs hlen gm

private theorem guard_bool_eq_of_readsVal {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : SymTerm} {b p : Bool}
    (h : ReadsVal envV M₀ .pred t p) (hb : t.evalVal envV M₀ = some (.int (if b then 1 else 0))) :
    b = p := by
  have h1 := h (.int (if b then 1 else 0)) hb
  cases b <;> cases p <;> simp at h1 ⊢

/-- Core small-step soundness lemma for `SymStmt`: taking ONE concrete `sexec` step on the head of
a `SymCont` produces a new `SymCont` preserving `DescribesVal`, `BaseReadsVal`, exact global-memory
updates, and completeness of enabled writes! -/
private theorem sexec_step_symStmt {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {r₀ r₁ : SymRegs} {s : Stmt}
    {ws₁ : List SymGlobalWrite} {e : Bool}
    (hs : SymStmt L tid envV M₀ R_env r₀ s r₁ ws₁ e) :
    ∀ {r₁' r_end : SymRegs} {k : List Stmt} {ws_k : List SymGlobalWrite}
      {th : Thread 𝕜} {st' : SThread 𝕜} {sh sh' : CTAShared 𝕜},
      r₁'.base = r₁.base →
      (∀ rf : RegFile 𝕜, r₁.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf) →
      SymCont L tid envV M₀ R_env r₁' k r_end ws_k →
      (e = true → ∀ sw ∈ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a) →
      r₀.DescribesVal envV M₀ th.regs →
      r₀.BaseReadsVal envV M₀ th →
      th.status = .running →
      (∀ a_r w_r, R_env a_r w_r → sh.global.load a_r w_r = M₀.load a_r w_r) →
      sexec L tid ⟨th, s :: k⟩ sh = some (.next st' sh') →
      ∃ (r' : SymRegs) (ws_rem' : List SymGlobalWrite)
        (ops : List (SymGlobalWrite × Nat × Width × Val 𝕜)),
        r'.DescribesVal envV M₀ st'.th.regs ∧
        r'.BaseReadsVal envV M₀ st'.th ∧
        (st'.th.status = .exited → ∀ sw ∈ ws_rem', ∀ a, ¬ sw.RunsAt envV M₀ a) ∧
        SymCont L tid envV M₀ R_env r' st'.cont r_end ws_rem' ∧
        sh'.global = ops.foldl (fun g (_, a, w, v) => g.store a w v) sh.global ∧
        (∀ op ∈ ops, op.1 ∈ ws₁ ∧ WriteMatches envV M₀ op.1 op.2.1 op.2.2.1 op.2.2.2) ∧
        (∀ sw ∈ ws_rem', sw ∈ ws₁ ++ ws_k) ∧
        (∀ sw ∈ ws₁ ++ ws_k, ∀ a, sw.RunsAt envV M₀ a →
          (∃ a' w' v', (sw, a', w', v') ∈ ops) ∨ sw ∈ ws_rem') := by
  induction hs with
  | skip r =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    refine ⟨r₁', ws_k, [], hpost th.regs hr, baseReadsVal_congr hbase hbase_eq rfl,
      (fun hex => by simp [hstat] at hex), hk, rfl, by simp,
      fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
  | instr_pure hnbra hng hbase_i hstep_i =>
    rename_i r r' gi
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat hreads hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    obtain ⟨hr1, hne_exit⟩ := hstep_i th th1 sh sh' hr hbase hstat hreads hge
    have hglob : sh'.global = sh.global := by
      rcases execG_next_full hge with ⟨_, th'', he, _⟩ | ⟨_, _, rfl⟩
      · exact exec_global_frame hng he
      · rfl
    have hsb := execG_sharedBase_eq hge
    refine ⟨r₁', ws_k, [], hpost th1.regs hr1, baseReadsVal_congr hbase (hbase_eq.trans hbase_i) hsb,
      (fun hex => absurd hex hne_exit), hk, hglob, by simp, fun _ h => h,
      fun sw hsw _ _ => Or.inr hsw⟩
  | instr_ret hret =>
    rename_i r gi
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase _ _ hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    have hsb := execG_sharedBase_eq hge
    have ⟨hregs, hglob⟩ : th1.regs = th.regs ∧ sh'.global = sh.global := by
      rcases execG_next_full hge with ⟨_, th'', he, hrg⟩ | ⟨_, hrg, rfl⟩
      · rw [hret] at he
        obtain ⟨hrg', _, rfl⟩ := exec_ret_effect he
        exact ⟨hrg.trans hrg', rfl⟩
      · exact ⟨hrg, rfl⟩
    refine ⟨r₁', ws_k, [], hpost th1.regs (hregs ▸ hr), baseReadsVal_congr hbase hbase_eq hsb,
      (fun _ => hexit rfl), hk, hglob, by simp, fun _ h => h, fun sw hsw _ _ => Or.inr hsw⟩
  | instr_st hgi hsp hweq hguardDef haddr =>
    rename_i r gi sp t w a v
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    have hsb := execG_sharedBase_eq hge
    have hst1 : th1.status = .running :=
      (execG_status_eq (fun _ _ he => by rw [hgi] at he; exact exec_st_status_eq he) hge).trans hstat
    obtain ⟨b, hb⟩ := hguardDef th.regs hr
    have hrg := readsVal_gInstrGuard hr gi
    have hbeq : b = gi.guard.all (·.holds th.regs) := guard_bool_eq_of_readsVal hrg hb
    set sw0 : SymGlobalWrite := ⟨gInstrGuardTerm r gi, r.addr a, t.width, r.opnd v⟩
    rcases execG_next_full hge with ⟨hgt, th'', he, hregs⟩ | ⟨hgf, hregs, rfl⟩
    · rw [hgi] at he
      obtain ⟨hregs'', _, p, x, ha, hmod, _, hglob, _, hvalEq⟩ := exec_st_global_val hsp hr hbase he
      have hb1 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 1) := by
        rw [hbeq, hgt] at hb; exact hb
      have hrun0 : sw0.RunsAt envV M₀ p := ⟨hb1, haddr th p hr hbase ha, hmod⟩
      have hmatch0 : WriteMatches envV M₀ sw0 p t.width x :=
        ⟨rfl, hrun0, fun u hu => (hvalEq hweq u hu).1⟩
      refine ⟨r₁', ws_k, [(sw0, p, t.width, x)],
        hpost th1.regs ((hregs.trans hregs'') ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, hglob, ?_, ?_, ?_⟩
      · intro op hop; simp only [List.mem_singleton] at hop; subst hop
        exact ⟨List.mem_cons_self, hmatch0⟩
      · intro sw hsw; exact List.mem_cons_of_mem _ hsw
      · intro sw hsw a' _
        rcases List.mem_cons.mp hsw with rfl | hmem
        · exact Or.inl ⟨p, t.width, x, List.mem_cons_self⟩
        · exact Or.inr hmem
    · have hb0 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 0) := by
        rw [hbeq, hgf] at hb; exact hb
      refine ⟨r₁', ws_k, [],
        hpost th1.regs (hregs ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, rfl, by simp, fun sw hsw => List.mem_cons_of_mem _ hsw, ?_⟩
      intro sw hsw a' hrun'
      rcases List.mem_cons.mp hsw with rfl | hmem
      · exfalso
        have h1 := hrun'.1
        rw [hb0, Option.some.injEq, Val.int.injEq] at h1
        omega
      · exact Or.inr hmem
  | instr_stv hgi hsp hweq hguardDef haddr =>
    rename_i r gi sp t w a vs
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ hstep
    obtain ⟨th1, hge, rfl⟩ := sexec_instr_next hstep
    have hsb := execG_sharedBase_eq hge
    have hst1 : th1.status = .running :=
      (execG_status_eq (fun _ _ he => by rw [hgi] at he; exact exec_stv_status_eq he) hge).trans hstat
    obtain ⟨b, hb⟩ := hguardDef th.regs hr
    have hrg := readsVal_gInstrGuard hr gi
    have hbeq : b = gi.guard.all (·.holds th.regs) := guard_bool_eq_of_readsVal hrg hb
    set ws_vec : List SymGlobalWrite :=
      vs.zipIdx.map fun (v, j) => ⟨gInstrGuardTerm r gi, vecCellTerm (r.addr a) t j, t.width, r.opnd v⟩
    rcases execG_next_full hge with ⟨hgt, th'', he, hregs⟩ | ⟨hgf, hregs, rfl⟩
    · rw [hgi] at he
      obtain ⟨hregs'', _, p, xs, hlen, ha, hmod, hxs, hglob⟩ := exec_stv_global_val hsp hr hbase he
      have hb1 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 1) := by
        rw [hbeq, hgt] at hb; exact hb
      let ops : List (SymGlobalWrite × Nat × Width × Val 𝕜) :=
        (vs.zipIdx.zip xs).map fun ((v, j), x) =>
          (⟨gInstrGuardTerm r gi, vecCellTerm (r.addr a) t j, t.width, r.opnd v⟩,
            p + j * t.width.bytes, t.width, x)
      have hglob_ops : sh'.global = ops.foldl (fun g (_, a', tw, x) => g.store a' tw x) sh.global := by
        rw [hglob, foldl_stv_ops_eq vs xs hlen sh.global]
      refine ⟨r₁', ws_k, ops,
        hpost th1.regs ((hregs.trans hregs'') ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, hglob_ops, ?_, fun sw hsw => List.mem_append_right _ hsw, ?_⟩
      · intro op hop
        simp only [ops, List.mem_map] at hop
        obtain ⟨⟨⟨vj, j⟩, xj⟩, hmem_zip, rfl⟩ := hop
        have hidx_len : (vs.zipIdx.zip xs).length = vs.length := by simp [hlen]
        obtain ⟨k_idx, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_zip
        have hk_v : k_idx < vs.length := by simpa [hidx_len] using hk_lt
        simp only [List.getElem_zip, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hk_eq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk_eq
        obtain ⟨hchop_k, hal_k, hval_k⟩ := hxs k_idx hk_v
        refine ⟨?_, rfl, ⟨hb1, haddr th p hr hbase ha k_idx hk_v, hal_k⟩, fun u hu => ?_⟩
        · simp only [ws_vec, List.mem_map]
          exact ⟨(vs[k_idx], k_idx), by
            rw [List.mem_iff_getElem]
            exact ⟨k_idx, by simp [hk_v], by simp⟩, rfl⟩
        · have hle : t.width.bits ≤ w.bits := by rw [hweq]
          have hself : Val.chop w t.width u = some u := by subst hweq; exact Val.chop_self t.width u
          exact hval_k hle u u hu hself
      · intro sw hsw a' _
        rcases List.mem_append.mp hsw with hmem_v | hmem_k
        · left
          simp only [ws_vec, List.mem_map] at hmem_v
          obtain ⟨⟨vj, j⟩, hmem_zi, rfl⟩ := hmem_v
          obtain ⟨k_idx, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_zi
          have hk_v : k_idx < vs.length := by simpa using hk_lt
          simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hk_eq
          obtain ⟨rfl, rfl⟩ := hk_eq
          refine ⟨p + k_idx * t.width.bytes, t.width, xs[k_idx]'(hlen.symm ▸ hk_v), ?_⟩
          simp only [ops, List.mem_map]
          refine ⟨((vs[k_idx], k_idx), xs[k_idx]'(hlen.symm ▸ hk_v)), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨k_idx, by simp [hlen, hk_v], by simp⟩
        · exact Or.inr hmem_k
    · have hb0 : (gInstrGuardTerm r gi).evalVal envV M₀ = some (.int 0) := by
        rw [hbeq, hgf] at hb; exact hb
      refine ⟨r₁', ws_k, [],
        hpost th1.regs (hregs ▸ hr),
        baseReadsVal_congr hbase hbase_eq hsb,
        (fun hex => by simp [hst1] at hex),
        hk, rfl, by simp, fun sw hsw => List.mem_append_right _ hsw, ?_⟩
      intro sw hsw a' hrun'
      rcases List.mem_append.mp hsw with hmem_v | hmem_k
      · exfalso
        simp only [ws_vec, List.mem_map] at hmem_v
        obtain ⟨⟨_, _⟩, _, rfl⟩ := hmem_v
        have h1 := hrun'.1
        rw [hb0, Option.some.injEq, Val.int.injEq] at h1
        omega
      · exact Or.inr hmem_k
  | @seq r₀ r₁ r₂ s₁ s₂ ws₁ ws₂ e₁ e₂ hexit₁ hs₁ hs₂ _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit_all hr hbase hstat _ hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hexit₂ : e₂ = true → ∀ sw ∈ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a :=
      fun h2 => hexit_all (by simp [h2])
    have hexit₁' : e₁ = true → ∀ sw ∈ ws₂ ++ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a := by
      intro h1 sw hsw a
      rcases List.mem_append.mp hsw with h | h
      · exact hexit₁ h1 sw h a
      · exact hexit_all (by simp [h1]) sw h a
    have hk2 : SymCont L tid envV M₀ R_env r₁ (s₂ :: k) r_end (ws₂ ++ ws_k) :=
      SymCont.weakenHead hbase_eq hpost hexit₂ hs₂ hk
    have hk1 : SymCont L tid envV M₀ R_env r₀ (s₁ :: s₂ :: k) r_end (ws₁ ++ (ws₂ ++ ws_k)) :=
      SymCont.cons hexit₁' hs₁ hk2
    refine ⟨r₀, ws₁ ++ (ws₂ ++ ws_k), [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      hk1, rfl, by simp, ?_, ?_⟩
    · intro sw hsw; simpa [List.append_assoc] using hsw
    · intro sw hsw _ _; exact Or.inr (by simpa [List.append_assoc] using hsw)
  | @ite_true r₀ r₁ c s₁ s₂ ws e htrue hs₁ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat _ hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hc : c.holds th.regs = true := (guard_bool_eq_of_readsVal (b := true) (readsVal_guard hr c) htrue).symm
    simp only [hc, ↓reduceIte]
    refine ⟨r₀, ws ++ ws_k, [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      SymCont.weakenHead hbase_eq hpost hexit hs₁ hk, rfl, by simp,
      fun _ h => h, fun _ h _ _ => Or.inr h⟩
  | @ite_false r₀ r₁ c s₁ s₂ ws e hfalse hs₂ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat _ hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hc : c.holds th.regs = false := (guard_bool_eq_of_readsVal (b := false) (readsVal_guard hr c) hfalse).symm
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨r₀, ws ++ ws_k, [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      SymCont.weakenHead hbase_eq hpost hexit hs₂ hk, rfl, by simp,
      fun _ h => h, fun _ h _ _ => Or.inr h⟩
  | @ite_merge r₀ r₁ r₂ c s₁ s₂ ws₁ ws₂ e₁ e₂ hbase₁ hbase₂ hguardDef hdis₁ hdis₂ hfast hs₁ hs₂ _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat _ hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨b, hb⟩ := hguardDef th.regs hr
    have hrg := readsVal_guard hr c
    have hbeq : b = c.holds th.regs := guard_bool_eq_of_readsVal hrg hb
    cases hch : c.holds th.regs with
    | true =>
      have hb1 : (r₀.guard c).evalVal envV M₀ = some (.int 1) := by
        rw [hbeq, hch] at hb; exact hb
      have hpost₁ : ∀ rf : RegFile 𝕜, r₁.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf :=
        fun rf hrf => hpost rf (SymRegs.DescribesVal.merge (p := true) (by simpa [hch] using hrg)
          (fun _ => hrf) (fun h => by cases h) (fun τ k d hd => hfast rf τ k d (Or.inl ⟨hb1, hrf⟩) hd))
      have hbase₁' : r₁'.base = r₁.base := by
        rw [hbase_eq, SymRegs.base_merge]
      have hexit₁ : e₁ = true → ∀ sw ∈ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a :=
        fun h1 => hexit (by simp [h1])
      simp only [↓reduceIte]
      refine ⟨r₀, ws₁ ++ ws_k, [], hr, hbase,
        (fun hex => by simp [hstat] at hex),
        SymCont.weakenHead hbase₁' hpost₁ hexit₁ hs₁ hk, rfl, by simp, ?_, ?_⟩
      · intro sw hsw
        rcases List.mem_append.mp hsw with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
      · intro sw hsw a hrun
        rcases List.mem_append.mp hsw with h12 | hk_m
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact Or.inr (List.mem_append_left _ h1)
          · exact False.elim (hdis₂ hb1 sw h2 a hrun)
        · exact Or.inr (List.mem_append_right _ hk_m)
    | false =>
      have hb0 : (r₀.guard c).evalVal envV M₀ = some (.int 0) := by
        rw [hbeq, hch] at hb; exact hb
      have hpost₂ : ∀ rf : RegFile 𝕜, r₂.DescribesVal envV M₀ rf → r₁'.DescribesVal envV M₀ rf :=
        fun rf hrf => hpost rf (SymRegs.DescribesVal.merge (p := false) (by simpa [hch] using hrg)
          (fun h => by cases h) (fun _ => hrf) (fun τ k d hd => hfast rf τ k d (Or.inr ⟨hb0, hrf⟩) hd))
      have hbase₂' : r₁'.base = r₂.base := by
        rw [hbase_eq, SymRegs.base_merge, hbase₁, hbase₂]
      have hexit₂ : e₂ = true → ∀ sw ∈ ws_k, ∀ a, ¬ sw.RunsAt envV M₀ a :=
        fun h2 => hexit (by simp [h2])
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨r₀, ws₂ ++ ws_k, [], hr, hbase,
        (fun hex => by simp [hstat] at hex),
        SymCont.weakenHead hbase₂' hpost₂ hexit₂ hs₂ hk, rfl, by simp, ?_, ?_⟩
      · intro sw hsw
        rcases List.mem_append.mp hsw with h | h
        · exact List.mem_append_left _ (List.mem_append_right _ h)
        · exact List.mem_append_right _ h
      · intro sw hsw a hrun
        rcases List.mem_append.mp hsw with h12 | hk_m
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact False.elim (hdis₁ hb0 sw h1 a hrun)
          · exact Or.inr (List.mem_append_left _ h2)
        · exact Or.inr (List.mem_append_right _ hk_m)
  | @doWhile_base r₀ r₁ b c ws hfalse hbody _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk _ hr hbase hstat _ hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hite : SymStmt L tid envV M₀ R_env r₁ (.ite c (.doWhile b c) .skip) r₁' [] false :=
      SymStmt.weaken hbase_eq hpost (SymStmt.ite_false hfalse (SymStmt.skip r₁))
    have hk_next : SymCont L tid envV M₀ R_env r₀ (b :: .ite c (.doWhile b c) .skip :: k) r_end (ws ++ ([] ++ ws_k)) :=
      SymCont.cons (fun h => by cases h) hbody (SymCont.cons (fun h => by cases h) hite hk)
    refine ⟨r₀, ws ++ ws_k, [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      (by simpa using hk_next), rfl, by simp, fun _ h => h, fun _ h _ _ => Or.inr h⟩
  | @doWhile_step r₀ r₁ r₂ b c ws₁ ws₂ e htrue hbody hrest _ _ =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat _ hstep
    simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hite : SymStmt L tid envV M₀ R_env r₁ (.ite c (.doWhile b c) .skip) r₁' ws₂ e :=
      SymStmt.weaken hbase_eq hpost (SymStmt.ite_true htrue hrest)
    have hk_next : SymCont L tid envV M₀ R_env r₀ (b :: .ite c (.doWhile b c) .skip :: k) r_end (ws₁ ++ (ws₂ ++ ws_k)) :=
      SymCont.cons (fun h => by cases h) hbody (SymCont.cons hexit hite hk)
    refine ⟨r₀, ws₁ ++ (ws₂ ++ ws_k), [], hr, hbase,
      (fun hex => by simp [hstat] at hex),
      hk_next, rfl, by simp,
      (fun sw hsw => by simpa [List.append_assoc] using hsw),
      (fun sw hsw _ _ => Or.inr (by simpa [List.append_assoc] using hsw))⟩
  | weaken hbase_w hpost_w hs_inner ih =>
    intro r₁' r_end k ws_k th st' sh sh' hbase_eq hpost hk hexit hr hbase hstat hreads hstep
    exact ih (hbase_eq.trans hbase_w) (fun rf hrf => hpost rf (hpost_w rf hrf)) hk hexit hr hbase hstat hreads hstep

/-- Compile any compositional `SymStmt` derivation for `body : Stmt` directly into a small-step
`ThreadSim` ready for CTA & Grid interleaving composition (`sgrid_finished_finalMem_sound`)! -/
def SymStmt.toThreadSim {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {r_init r_final : SymRegs} {body : Stmt}
    {W_all : List SymGlobalWrite} {e : Bool}
    (hinit : ∀ rf : RegFile 𝕜,
      r_init.DescribesVal envV M₀ rf ∧
      r_init.BaseReadsVal envV M₀ { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase tid })
    (hbody : SymStmt L tid envV M₀ R_env r_init body r_final W_all e) :
    ThreadSim L tid envV M₀ R_env W_all body where
  State := SymRegs × (SymGlobalWrite → Prop)
  init _ := (r_init, fun _ => False)
  inv σ st :=
    ∃ ws_rem : List SymGlobalWrite,
      σ.1.DescribesVal envV M₀ st.th.regs ∧
      σ.1.BaseReadsVal envV M₀ st.th ∧
      (st.th.status = .exited → ∀ sw ∈ ws_rem, ∀ a, ¬ sw.RunsAt envV M₀ a) ∧
      SymCont L tid envV M₀ R_env σ.1 st.cont r_final ws_rem ∧
      (∀ sw ∈ ws_rem, sw ∈ W_all) ∧
      (∀ sw ∈ W_all, ∀ a, sw.RunsAt envV M₀ a → σ.2 sw ∨ sw ∈ ws_rem)
  execd σ sw := σ.2 sw
  init_inv rf := by
    refine ⟨W_all, (hinit rf).1, (hinit rf).2, (fun h => by cases h), ?_, fun _ h => h, fun _ h _ _ => Or.inr h⟩
    have hc : SymCont L tid envV M₀ R_env r_init [body] r_final (W_all ++ []) :=
      SymCont.cons (fun _ sw h => by cases h) hbody (SymCont.nil r_final)
    simpa using hc
  init_execd _ _ h := h
  step_sound := fun ⟨r_cur, execd_cur⟩ ⟨th, cont⟩ st' sh sh' hinv hstat hreads hstep => by
    obtain ⟨ws_rem, hr, hbase, _, hcont, hsub, hcov⟩ := hinv
    cases hcont with
    | nil =>
      simp [sexec] at hstep
    | @cons _ r₁ _ s k ws₁ ws_k e_s hexit hs hk =>
      obtain ⟨r', ws_rem', ops, hr', hbase', hexit', hcont', hglob', hops_in, hrem_sub, hrem_cov⟩ :=
        sexec_step_symStmt hs rfl (fun _ h => h) hk hexit hr hbase hstat hreads hstep
      let execd' : SymGlobalWrite → Prop := fun sw => execd_cur sw ∨ ∃ a w v, (sw, a, w, v) ∈ ops
      refine ⟨(r', execd'), ops, ⟨ws_rem', hr', hbase', hexit', hcont', ?_, ?_⟩, hglob', ?_, fun _ => Iff.rfl⟩
      · intro sw hsw; exact hsub sw (hrem_sub sw hsw)
      · intro sw hsw a hrun
        rcases hcov sw hsw a hrun with hex_old | hrem_old
        · exact Or.inl (Or.inl hex_old)
        · rcases hrem_cov sw hrem_old a hrun with hex_new | hrem_new
          · exact Or.inl (Or.inr hex_new)
          · exact Or.inr hrem_new
      · intro op hop
        obtain ⟨hmem1, hmatch⟩ := hops_in op hop
        exact ⟨hsub op.1 (List.mem_append_left _ hmem1), hmatch⟩
  bar_resume := fun σ st b hinv _ => by
    obtain ⟨ws_rem, hr, hbase, _, hcont, hsub, hcov⟩ := hinv
    exact ⟨ws_rem, hr, hbase, fun h => by simp [SCTAConfig.setStatus] at h, hcont, hsub, hcov⟩
  done_complete := fun σ st hinv hdone sw hmem a hrun => by
    obtain ⟨ws_rem, _, _, hexit, hcont, _, hcov⟩ := hinv
    rcases hcov sw hmem a hrun with hex | hrem
    · exact hex
    · rcases hdone with hstat_ex | hnil
      · exact False.elim (hexit hstat_ex sw hrem a hrun)
      · rw [hnil] at hcont
        cases hcont
        cases hrem

end StructuredBuilder

end PtxSem.Symbolic.GridSoundVal
