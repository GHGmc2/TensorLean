import Reconstruct.FootprintCertT

/-! # Extended Binary-Trie Symbolic Footprint Checker (`FootprintCertExt`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`)
extension of `Reconstruct.FootprintCertT` adding two general operational capabilities:

1. **Exact Cell-Width Global Frame (`FrameMemAll`) & Read-Only Global Load Tracking (`roHints`)**:
   - Preserves `g.rd a = M₀.rd a` for ALL global addresses `a` disjoint from `AllowWrite` at `a`'s
     exact initial cell width `cellBytes M₀ a` (supporting 0-byte-adjacent read-only input buffers
     like `cu_seqlens`, `seqused`, `schedule_meta`, `context_lens`), with zero pair-straddle.
   - Tracks specified read-only `.ld .global` and `.ldv .global` sites via fresh `Var.iter` slots
     and emits `SymRoLoad` proof obligations verified against `M₀`.
   - Loop hints (`FpLoopHintExt`) support optional `extraVars : List Nat` for read-only loads whose
     addresses depend on the loop iteration variable.

2. **Generalized Warp-Lockstep Full-Mask `shfl.sync.idx` Tracking (`SafeStmtExt`)**:
   - Extends `PrefixStmt` to allow arbitrary `.ite`, non-exiting non-`shfl.idx` collectives
     (`elect.sync`, `bar.sync`, `bar.warp.sync`, `tcgen05.alloc`, etc.), and non-exiting
     non-`shfl.idx` loops before the `K`-th full-mask (`0xFFFFFFFF`) `shfl.sync.idx` broadcast.
   - Supports per-CTA per-warp phase counts `K : Fin m → Nat → Nat` so warp-specialized kernels
     (e.g. producer warps vs math warps) can track `shfl.sync.idx` inside warp-uniform branches.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PtxSem.Symbolic.Reconstruct.FootprintCertExt

open PtxSem.Semantics PtxSem.Symbolic Spec
open PtxSem.Symbolic.SymRegs PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT

section ExtCore

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-! ## 0. Small Monadic Helpers -/

private theorem except_bind_ok_ext {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_if_throw_ok_ext {α : Type} {c : Bool} {msg : String}
    {k : Except String α} {a : α}
    (h : (if c = true then do throw msg; k else k) = .ok a) :
    c = false ∧ k = .ok a := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false => simp at h; exact ⟨rfl, h⟩

private theorem except_if_throw_ok_prop_ext {α : Type} {c : Prop} [Decidable c] {msg : String}
    {k : Except String α} {a : α}
    (h : (if c then do throw msg; k else k) = .ok a) :
    ¬ c ∧ k = .ok a := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp [hc] at h; exact ⟨hc, h⟩

private theorem except_map_ok_ext {α β : Type} {f : α → β} {x : Except String α} {b : β}
    (h : f <$> x = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => simp [Functor.map, Except.map] at h; exact ⟨a, rfl, h⟩

private theorem outcome_if_wrong_next_ext {c : Prop} [Decidable c] {why : String} {o : Outcome 𝕜}
    {th' : Thread 𝕜} {sh' : CTAShared 𝕜}
    (h : (if c then Outcome.wrong why else o) = .next th' sh') : ¬ c ∧ o = .next th' sh' := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

private theorem withSome_next_ext {α : Type} {o : Option α} {why : String} {f : α → Outcome 𝕜}
    {th' : Thread 𝕜} {sh' : CTAShared 𝕜}
    (h : withSome o why f = .next th' sh') : ∃ x, o = some x ∧ f x = .next th' sh' := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem withInt_next_ext {th : Thread 𝕜} {w : Width} {o : Operand (.bits w)}
    {f : ℤ → Outcome 𝕜} {th' : Thread 𝕜} {sh' : CTAShared 𝕜}
    (h : withInt th o f = .next th' sh') : ∃ z, Val.bits? w (th.eval o) = some z ∧ f z = .next th' sh' := by
  unfold withInt at h
  cases hz : Val.bits? w (th.eval o) with
  | none => rw [hz] at h; cases h
  | some z => rw [hz] at h; exact ⟨z, rfl, h⟩

private theorem mapM_option_length_ext {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [pure, Option.pure_def] at h; subst h; rfl
  | cons x rest ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, _, ys', hrest, hyeq⟩ := h
    subst hyeq; simp [ih hrest]

private theorem execG_next_cases_ext {L : Launch 𝕜} {tid : Nat} {g : GInstr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hex : execG L tid g th sh = .next th' sh') :
    (g.guard.all (·.holds th.regs) = true ∧
      ∃ th1, exec L tid g.instr th sh = .next th1 sh' ∧
        th'.regs = th1.regs ∧ th'.status = th1.status) ∨
    (∃ gd, g.guard = some gd ∧ gd.holds th.regs = false ∧ th' = th.next ∧ sh' = sh) := by
  unfold execG at hex
  cases hg : g.guard with
  | none =>
    rw [hg] at hex; dsimp only at hex
    unfold execAccess at hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    by_cases haw : th.tc.awaits tid g.instr sh.inflight = true
    · simp [haw] at hex
    · simp only [haw, Bool.false_eq_true, ↓reduceIte] at hex
      cases h0 : exec L tid g.instr th sh with
      | wrong _ | block => rw [h0] at hex; cases hex
      | next th1 sh1 =>
        rw [h0] at hex
        injection hex with ht hs; subst ht; subst hs; exact Or.inl ⟨rfl, th1, rfl, rfl, rfl⟩
  | some gd =>
    rw [hg] at hex; dsimp only at hex
    cases hgd : gd.holds th.regs with
    | false =>
      rw [hgd] at hex; simp only [Bool.false_eq_true, ↓reduceIte, Outcome.next.injEq] at hex
      exact Or.inr ⟨gd, rfl, hgd, hex.1.symm, hex.2.symm⟩
    | true =>
      rw [hgd] at hex; simp only [↓reduceIte] at hex
      unfold execAccess at hex
      obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
      obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
      by_cases haw : th.tc.awaits tid g.instr sh.inflight = true
      · simp [haw] at hex
      · simp only [haw, Bool.false_eq_true, ↓reduceIte] at hex
        cases h0 : exec L tid g.instr th sh with
        | wrong _ | block => rw [h0] at hex; cases hex
        | next th1 sh1 =>
          rw [h0] at hex
          injection hex with ht hs; subst ht; subst hs; exact Or.inl ⟨by simp [hgd], th1, rfl, rfl, rfl⟩

private theorem foldl_set_status_ext {τ : Ty} (ps : List (Reg τ × τ.Holds 𝕜)) (th : Thread 𝕜) :
    (ps.foldl (fun t (r, v) => t.set r v) th).status = th.status := by
  induction ps generalizing th with
  | nil => rfl
  | cons p rest ih => exact ih (th.set p.1 p.2)

set_option maxHeartbeats 1200000 in
theorem exec_status_eq_of_ne_ret_ext {L : Launch 𝕜} {tid : Nat} {i : Instr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hne : i ≠ .ret) (h : exec L tid i th sh = .next th' sh') :
    th'.status = th.status := by
  cases i
  case ret => exact absurd rfl hne
  all_goals
    simp only [exec, withInt, withIntOr, withAddr, withSome, withCell,
      Thread.next, Thread.set, Thread.setInt, Thread.setOpt] at h
    (repeat' split at h) <;> (cases h; try (first | rfl | exact foldl_set_status_ext _ _))

/-! ## 1. Exact Cell-Width Global Frame (`FrameCellInv`, `FrameMemAll`) -/

/-- Exact byte extent of the initial cell at `a` in `M₀` (or `8` if unwritten). -/
def cellBytes (M₀ : Mem 𝕜) (a : Addr) : Nat :=
  match M₀.rd a with
  | some c => c.w.bytes
  | none => 8

theorem cellBytes_le_eight {M₀ : Mem 𝕜} (hm8 : M₀.CellsLe8) (a : Addr) :
    cellBytes M₀ a ≤ 8 := by
  unfold cellBytes
  cases h : M₀.rd a with
  | none => exact le_refl 8
  | some c => exact hm8 a c h

/-- Exact cell-width frame invariant at a single global address `a`: preserves `g.rd a = M₀.rd a`
whenever every allowed write `[b, b + w.bytes)` is disjoint from `[a, a + cellBytes M₀ a)` and
cannot split a doubled `.pair` cell onto `a`. -/
structure FrameCellInv (M₀ : Mem 𝕜) (AllowWrite : Addr → Width → Prop) (a : Addr) (g : Mem 𝕜) : Prop where
  le8 : g.CellsLe8
  far : ∀ b w, AllowWrite b w → b + w.bytes ≤ a ∨ a + cellBytes M₀ a ≤ b
  no_split : ∀ b w, AllowWrite b w →
    ∀ d, w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 →
      a ≠ b + w.bytes ∨
      (∀ base d' lo hi, base ≤ b → b + w.bytes < base + d'.bytes → g.rd base ≠ some ⟨d', .pair lo hi⟩)
  rd_eq : g.rd a = M₀.rd a

private theorem rd_clear_cell_frame {m M₀ : Mem 𝕜} (hm8 : m.CellsLe8) {a b n : Nat}
    (hrd_eq : m.rd a = M₀.rd a)
    (hfar : b + n ≤ a ∨ a + cellBytes M₀ a ≤ b) :
    (m.clear b n).rd a = m.rd a := by
  rw [Mem.rd_clear hm8]
  cases h : m.rd a with
  | none => rfl
  | some c =>
    dsimp only
    have hcb : cellBytes M₀ a = c.w.bytes := by
      unfold cellBytes; rw [← hrd_eq, h]
    have hnov : Mem.overlaps a c.w b n = false := by
      rw [Bool.eq_false_iff]; intro hov; rw [Mem.overlaps_iff] at hov; omega
    simp [hnov]

private theorem rd_store_cell_eq_of_noSplit {m M₀ : Mem 𝕜} (hm8 : m.CellsLe8) {a b : Nat}
    {w : Width} {v : Val 𝕜}
    (hrd_eq : m.rd a = M₀.rd a)
    (hal : b % w.bytes = 0)
    (hfar : b + w.bytes ≤ a ∨ a + cellBytes M₀ a ≤ b)
    (hno : ∀ d, w.double? = some d → d.bytes ≤ 8 → b % d.bytes = 0 →
      a ≠ b + w.bytes ∨
      (∀ base d' lo hi, base ≤ b → b + w.bytes < base + d'.bytes → m.rd base ≠ some ⟨d', .pair lo hi⟩)) :
    (m.store b w v).rd a = m.rd a := by
  have hwpos := w.bytes_pos
  have hcb_pos : 0 < cellBytes M₀ a := by
    unfold cellBytes
    cases M₀.rd a with
    | none => simp
    | some c => exact c.w.bytes_pos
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
                · intro heq
                  have hble : w.bytes ≤ b := by
                    by_contra hlt
                    have hlt_d : b < d'.bytes := by omega
                    rw [Nat.mod_eq_of_lt hlt_d] at hmw; omega
                  have hba' : b - w.bytes = a := by simp only [base, hmw] at heq; exact heq
                  have hcb_d : cellBytes M₀ a = d'.bytes := by
                    unfold cellBytes; rw [← hrd_eq, ← heq, hbase]
                  omega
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
    have hcb : cellBytes M₀ a = c.w.bytes := by
      unfold cellBytes; rw [← hrd_eq, hrd]
    have hnov : Mem.overlaps a c.w b w.bytes = false := by
      rw [Bool.eq_false_iff]; intro h; rw [Mem.overlaps_iff] at h; omega
    simp [hnov]

private theorem rd_splitPair_pair_straddle_ext {m : Mem 𝕜} {b base b₀ : Nat} {w w₀ d' : Width} {lo hi : Val 𝕜}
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

theorem FrameCellInv.store {M₀ g : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a b : Addr}
    {w : Width} {v : Val 𝕜} (hinv : FrameCellInv M₀ AllowWrite a g)
    (hb : AllowWrite b w) (hw8 : w.bytes ≤ 8) (hal : b % w.bytes = 0) :
    FrameCellInv M₀ AllowWrite a (g.store b w v) where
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
          have hcb_pos : 0 < cellBytes M₀ a := by
            unfold cellBytes; cases M₀.rd a with | none => simp | some c => exact c.w.bytes_pos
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
              exact rd_splitPair_pair_straddle_ext hbase hlt hno hsp
    · exact Or.inl ha_eq
  rd_eq := by
    rw [rd_store_cell_eq_of_noSplit hinv.le8 hinv.rd_eq hal (hinv.far b w hb) (hinv.no_split b w hb),
      hinv.rd_eq]

theorem FrameCellInv.clear {M₀ g : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a b : Addr} {w : Width}
    (hinv : FrameCellInv M₀ AllowWrite a g) (hb : AllowWrite b w) :
    FrameCellInv M₀ AllowWrite a (g.clear b w.bytes) where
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
    rw [rd_clear_cell_frame hinv.le8 hinv.rd_eq (hinv.far b w hb), hinv.rd_eq]

theorem FrameCellInv.tmaStore {M₀ g sm : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a src : Addr}
    {m : TensorMap} {xs : List Int}
    (hinv : FrameCellInv M₀ AllowWrite a g)
    (hw8 : m.elem.bytes ≤ 8)
    (hall : ∀ i < m.boxElems, ∀ b, (m.place xs 0 i).1 = some b → AllowWrite b m.elem ∧ b % m.elem.bytes = 0) :
    FrameCellInv M₀ AllowWrite a (m.store xs src sm g) := by
  unfold TensorMap.store
  suffices ∀ (is : List Nat) (g0 : Mem 𝕜),
      (∀ i ∈ is, i < m.boxElems) →
      FrameCellInv M₀ AllowWrite a g0 →
      FrameCellInv M₀ AllowWrite a (is.foldl (fun g i =>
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

theorem FrameCellInv.tmaReduceAdd {M₀ g sm : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a src : Addr}
    {m : TensorMap} {xs : List Int}
    (hinv : FrameCellInv M₀ AllowWrite a g)
    (hw8 : m.elem.bytes ≤ 8)
    (hall : ∀ i < m.boxElems, ∀ b, (m.place xs 0 i).1 = some b → AllowWrite b m.elem ∧ b % m.elem.bytes = 0) :
    FrameCellInv M₀ AllowWrite a (m.reduceAdd xs src sm g) := by
  unfold TensorMap.reduceAdd
  suffices ∀ (is : List Nat) (g0 : Mem 𝕜),
      (∀ i ∈ is, i < m.boxElems) →
      FrameCellInv M₀ AllowWrite a g0 →
      FrameCellInv M₀ AllowWrite a (is.foldl (fun g i =>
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

theorem FrameCellInv.bulkReduce {M₀ : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {a : Addr}
    {op : AtomOp} {t : ITy} {dst src : Addr} {size : Nat} {sm g g' : Mem 𝕜}
    (hinv : FrameCellInv M₀ AllowWrite a g)
    (hw8 : t.width.bytes ≤ 8) (hal : dst % t.width.bytes = 0)
    (hall : ∀ i < size / t.width.bytes, AllowWrite (dst + i * t.width.bytes) t.width)
    (hfold : (List.range (size / t.width.bytes)).foldlM (init := g) (fun g i => do
        pure (g.store (dst + i * t.width.bytes) t.width
          (← atomNew op t.atomTy (← g.load (dst + i * t.width.bytes) t.width)
            (← sm.load (src + i * t.width.bytes) t.width) none))) = some g') :
    FrameCellInv M₀ AllowWrite a g' := by
  suffices ∀ (is : List Nat) (g0 g1 : Mem 𝕜),
      (∀ i ∈ is, i < size / t.width.bytes) →
      FrameCellInv M₀ AllowWrite a g0 →
      is.foldlM (init := g0) (fun g i => do
        pure (g.store (dst + i * t.width.bytes) t.width
          (← atomNew op t.atomTy (← g.load (dst + i * t.width.bytes) t.width)
            (← sm.load (src + i * t.width.bytes) t.width) none))) = some g1 →
      FrameCellInv M₀ AllowWrite a g1 by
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

/-- Universal frame invariant over ALL global cells outside `AllowWrite` (with no pair-straddle
in `M₀`). Simultaneously discharges the output `MemSpec.frame` AND proves read-only input loads
return their initial `M₀` values even when 0-byte-adjacent to outputs. -/
structure FrameMemAll (M₀ : Mem 𝕜) (AllowWrite : Addr → Width → Prop) (g : Mem 𝕜) : Prop where
  le8 : g.CellsLe8
  atCell : ∀ a : Addr,
    (∀ b w, AllowWrite b w → b + w.bytes ≤ a ∨ a + cellBytes M₀ a ≤ b) →
    (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
    FrameCellInv M₀ AllowWrite a g

theorem FrameMemAll.refl {M₀ : Mem 𝕜} {AllowWrite : Addr → Width → Prop} (hm8 : M₀.CellsLe8) :
    FrameMemAll M₀ AllowWrite M₀ where
  le8 := hm8
  atCell := fun a hfar hnp =>
    { le8 := hm8
      far := hfar
      no_split := fun b w _ d _ _ _ => by
        by_cases ha : a = b + w.bytes
        · right
          intro base d' lo hi hbase hlt
          exact hnp base d' lo hi (ha ▸ Nat.lt_of_le_of_lt hbase (Nat.lt_add_of_pos_right w.bytes_pos)) (ha ▸ hlt)
        · exact Or.inl ha
      rd_eq := rfl }

theorem FrameMemAll.rd_eq_of_far8 {M₀ g : Mem 𝕜} {AllowWrite : Addr → Width → Prop}
    (hm8 : M₀.CellsLe8) (h : FrameMemAll M₀ AllowWrite g) {a : Addr}
    (hfar8 : ∀ b w, AllowWrite b w → b + w.bytes ≤ a ∨ a + 8 ≤ b)
    (hnp : ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) :
    g.rd a = M₀.rd a := by
  have hcb := cellBytes_le_eight hm8 a
  exact (h.atCell a (fun b w hb => by
    rcases hfar8 b w hb with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Nat.le_trans (Nat.add_le_add_left hcb a) h2)) hnp).rd_eq

theorem FrameMemAll.rd_eq_of_cell {M₀ g : Mem 𝕜} {AllowWrite : Addr → Width → Prop}
    (h : FrameMemAll M₀ AllowWrite g) {p : Addr} {w : Width} {v : Val 𝕜}
    (hrd : M₀.rd p = some ⟨w, v⟩)
    (hfar : ∀ b wb, AllowWrite b wb → b + wb.bytes ≤ p ∨ p + w.bytes ≤ b)
    (hnp : ∀ base d lo hi, base < p → p < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) :
    g.rd p = some ⟨w, v⟩ := by
  have hcb : cellBytes M₀ p = w.bytes := by simp [cellBytes, hrd]
  rw [(h.atCell p (fun b wb hb => hcb ▸ hfar b wb hb) hnp).rd_eq, hrd]

theorem FrameMemAll.load_eq_of_rd {M₀ g : Mem 𝕜} {AllowWrite : Addr → Width → Prop}
    (h : FrameMemAll M₀ AllowWrite g) {p : Addr} {w : Width} {v : Val 𝕜}
    (hrd : M₀.rd p = some ⟨w, v⟩)
    (hfar : ∀ b wb, AllowWrite b wb → b + wb.bytes ≤ p ∨ p + w.bytes ≤ b)
    (hnp : ∀ base d lo hi, base < p → p < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) :
    g.load p w = some v := by
  have hgrd := h.rd_eq_of_cell hrd hfar hnp
  simp [MemRead.load, MemRead.cellAt?, MemRead.rd, hgrd]

theorem FrameMemAll.store {M₀ g : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {b : Addr}
    {w : Width} {v : Val 𝕜} (h : FrameMemAll M₀ AllowWrite g)
    (hb : AllowWrite b w) (hw8 : w.bytes ≤ 8) (hal : b % w.bytes = 0) :
    FrameMemAll M₀ AllowWrite (g.store b w v) where
  le8 := Mem.store_cellsLe8 h.le8 b hw8 v
  atCell := fun a hfar hnp => (h.atCell a hfar hnp).store hb hw8 hal

theorem FrameMemAll.tmaStore {M₀ g sm : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {src : Addr}
    {m : TensorMap} {xs : List Int} (h : FrameMemAll M₀ AllowWrite g)
    (hw8 : m.elem.bytes ≤ 8)
    (hall : ∀ i < m.boxElems, ∀ b, (m.place xs 0 i).1 = some b → AllowWrite b m.elem ∧ b % m.elem.bytes = 0) :
    FrameMemAll M₀ AllowWrite (m.store xs src sm g) where
  le8 := by
    unfold TensorMap.store
    suffices ∀ (is : List Nat) (g0 : Mem 𝕜), g0.CellsLe8 →
        (is.foldl (fun g i =>
          let (ga, sa) := m.place xs src i
          match ga with
          | some b =>
            match sm.load sa m.elem with
            | some v => g.store b m.elem v
            | none => g.clear b m.elem.bytes
          | none => g) g0).CellsLe8 by
      exact this (List.range m.boxElems) g h.le8
    intro is
    induction is with
    | nil => intro g0 h0; exact h0
    | cons i rest ih =>
      intro g0 h0; simp only [List.foldl_cons]; apply ih
      cases (m.place xs src i).1 with
      | none => exact h0
      | some b =>
        cases sm.load (m.place xs src i).2 m.elem with
        | some v => exact Mem.store_cellsLe8 h0 b hw8 v
        | none => exact Mem.clear_cellsLe8 h0 b m.elem.bytes
  atCell := fun a hfar hnp => (h.atCell a hfar hnp).tmaStore hw8 hall

theorem FrameMemAll.tmaReduceAdd {M₀ g sm : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {src : Addr}
    {m : TensorMap} {xs : List Int} (h : FrameMemAll M₀ AllowWrite g)
    (hw8 : m.elem.bytes ≤ 8)
    (hall : ∀ i < m.boxElems, ∀ b, (m.place xs 0 i).1 = some b → AllowWrite b m.elem ∧ b % m.elem.bytes = 0) :
    FrameMemAll M₀ AllowWrite (m.reduceAdd xs src sm g) where
  le8 := by
    unfold TensorMap.reduceAdd
    suffices ∀ (is : List Nat) (g0 : Mem 𝕜), g0.CellsLe8 →
        (is.foldl (fun g i =>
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
          | none => g) g0).CellsLe8 by
      exact this (List.range m.boxElems) g h.le8
    intro is
    induction is with
    | nil => intro g0 h0; exact h0
    | cons i rest ih =>
      intro g0 h0; simp only [List.foldl_cons]; apply ih
      cases (m.place xs src i).1 with
      | none => exact h0
      | some b =>
        dsimp only
        cases (match g0.load b m.elem, sm.load (m.place xs src i).2 m.elem with
          | some (.int x), some (.int y) => some (.int ((x + y) % 2 ^ m.elem.bits))
          | some (.num f x), some (.num f' y) => if f = f' then (FP.add x y).map (.num f) else none
          | _, _ => none : Option (Val 𝕜)) with
        | some v => exact Mem.store_cellsLe8 h0 b hw8 v
        | none => exact Mem.clear_cellsLe8 h0 b m.elem.bytes
  atCell := fun a hfar hnp => (h.atCell a hfar hnp).tmaReduceAdd hw8 hall

theorem FrameMemAll.bulkReduce {M₀ : Mem 𝕜} {AllowWrite : Addr → Width → Prop}
    {op : AtomOp} {t : ITy} {dst src : Addr} {size : Nat} {sm g g' : Mem 𝕜}
    (h : FrameMemAll M₀ AllowWrite g)
    (hw8 : t.width.bytes ≤ 8) (hal : dst % t.width.bytes = 0)
    (hall : ∀ i < size / t.width.bytes, AllowWrite (dst + i * t.width.bytes) t.width)
    (hfold : (List.range (size / t.width.bytes)).foldlM (init := g) (fun g i => do
        pure (g.store (dst + i * t.width.bytes) t.width
          (← atomNew op t.atomTy (← g.load (dst + i * t.width.bytes) t.width)
            (← sm.load (src + i * t.width.bytes) t.width) none))) = some g') :
    FrameMemAll M₀ AllowWrite g' where
  le8 := by
    suffices ∀ (is : List Nat) (g0 g1 : Mem 𝕜), g0.CellsLe8 →
        is.foldlM (init := g0) (fun g i => do
          pure (g.store (dst + i * t.width.bytes) t.width
            (← atomNew op t.atomTy (← g.load (dst + i * t.width.bytes) t.width)
              (← sm.load (src + i * t.width.bytes) t.width) none))) = some g1 →
        g1.CellsLe8 by
      exact this (List.range (size / t.width.bytes)) g g' h.le8 hfold
    intro is
    induction is with
    | nil =>
      intro g0 g1 h0 hf
      simp only [List.foldlM_nil, pure, Option.pure_def, Option.some.injEq] at hf
      subst hf; exact h0
    | cons i rest ih =>
      intro g0 g1 h0 hf
      simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at hf
      obtain ⟨g2, hstep, hrest⟩ := hf
      simp only [Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hstep
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hstep
      exact ih _ g1 (Mem.store_cellsLe8 h0 _ hw8 _) hrest
  atCell := fun a hfar hnp => (h.atCell a hfar hnp).bulkReduce hw8 hal hall hfold

private theorem performMma_frame_ext {k : TcKind} {d a : Nat} {aTmem : Bool} {bDesc idesc : Nat}
    {enableD : Bool} {disable : Nat} {pair : Bool} {rank : Nat} {scales : Option (Nat × Nat)}
    {sh sh1 : CTAShared 𝕜}
    (h : Tc.performMma k d a aTmem bDesc idesc enableD disable pair rank sh scales = .ok sh1) :
    sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
  unfold Tc.performMma at h
  obtain ⟨_, _, h⟩ := except_bind_ok_ext h
  obtain ⟨_, h⟩ := except_if_throw_ok_ext h
  obtain ⟨_, h⟩ := except_if_throw_ok_ext h
  obtain ⟨_, h⟩ := except_if_throw_ok_ext h
  obtain ⟨_, h⟩ := except_if_throw_ok_prop_ext h
  cases hdb : Tc.smemDesc? bDesc with
  | none => rw [hdb] at h; cases h
  | some db =>
    rw [hdb] at h; dsimp only at h
    obtain ⟨_, h⟩ := except_if_throw_ok_prop_ext h
    cases hBs : List.mapM (m := Option) _ _ with
    | none => rw [hBs] at h; cases h
    | some Bs =>
      rw [hBs] at h; dsimp only at h
      obtain ⟨_, _, h⟩ := except_bind_ok_ext h
      simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

private theorem performMmaWs_frame_ext {k : TcKind} {d a : Nat} {aTmem : Bool} {bDesc idesc : Nat}
    {enableD : Bool} {rank : Nat} {sh sh1 : CTAShared 𝕜}
    (h : Tc.performMmaWs k d a aTmem bDesc idesc enableD rank sh = .ok sh1) :
    sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
  unfold Tc.performMmaWs at h
  obtain ⟨_, _, h⟩ := except_bind_ok_ext h
  dsimp only at h
  obtain ⟨_, h⟩ := except_if_throw_ok_prop_ext h
  obtain ⟨_, h⟩ := except_if_throw_ok_prop_ext h
  cases hdb : Tc.smemDesc? bDesc with
  | none => rw [hdb] at h; cases h
  | some db =>
    rw [hdb] at h; dsimp only at h
    obtain ⟨_, h⟩ := except_if_throw_ok_prop_ext h
    cases hB : wgMatrix _ _ _ _ _ _ with
    | none => rw [hB] at h; cases h
    | some B =>
      rw [hB] at h; dsimp only at h
      cases aTmem with
      | true =>
        obtain ⟨_, _, h⟩ := except_bind_ok_ext h
        obtain ⟨_, _, h⟩ := except_bind_ok_ext h
        simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩
      | false =>
        cases hda : Tc.smemDesc? a with
        | none => rw [hda] at h; obtain ⟨_, hbad, _⟩ := except_bind_ok_ext h; cases hbad
        | some da =>
          rw [hda] at h; dsimp only at h
          by_cases hdab : da.base ≠ 0
          · simp [hdab, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · simp only [hdab, ↓reduceIte] at h
            cases hA : wgMatrix _ _ _ _ _ _ with
            | none => rw [hA] at h; obtain ⟨_, hbad, _⟩ := except_bind_ok_ext h; cases hbad
            | some A =>
              rw [hA] at h; dsimp only at h
              obtain ⟨_, _, h⟩ := except_bind_ok_ext h
              obtain ⟨_, _, h⟩ := except_bind_ok_ext h
              simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

private theorem performCp_frame_ext {shape : TcCpShape} {taddr desc rank : Nat}
    {sh sh1 : CTAShared 𝕜}
    (h : Tc.performCp shape taddr desc rank sh = .ok sh1) :
    sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
  unfold Tc.performCp at h
  cases hd : Tc.smemDesc? desc with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h; dsimp only at h
    obtain ⟨_, h⟩ := except_if_throw_ok_prop_ext h
    obtain ⟨_, h⟩ := except_if_throw_ok_ext h
    cases hM : wgMatrix _ _ _ _ _ _ with
    | none => rw [hM] at h; cases h
    | some M =>
      rw [hM] at h; dsimp only at h
      obtain ⟨_, _, h⟩ := except_bind_ok_ext h
      simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

private theorem performSt_frame_ext {w : Nat} {shape : TcShape} {a' split : Nat} {ss : List Nat}
    {r : Nat} {regs? : Nat → Option (RegFile 𝕜)} {sh sh1 : CTAShared 𝕜}
    (h : Tc.performSt w shape a' split ss r regs? sh = .ok sh1) :
    sh1.global = sh.global ∧ sh1.inflight = sh.inflight := by
  unfold Tc.performSt at h
  obtain ⟨_, _, h⟩ := except_bind_ok_ext h
  simp [pure, Except.pure] at h; subst h; exact ⟨rfl, rfl⟩

theorem performAsync_frameAll {M₀ : Mem 𝕜} {AllowWrite AllowRead : Addr → Width → Prop}
    {asyncDsts : List (Ty × Nat)}
    {op : AsyncOp} {regs? : Nat → Option (RegFile 𝕜)} {sh sh' : CTAShared 𝕜}
    {rs : List (Nat × RegFile 𝕜)}
    (hop : AsyncOpAllowed AllowWrite AllowRead asyncDsts op)
    (hmem : FrameMemAll M₀ AllowWrite sh.global)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (h : performAsync op regs? sh = .ok (rs, sh')) :
    FrameMemAll M₀ AllowWrite sh'.global ∧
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
        have hgl := performMma_frame_ext hm
        rw [hgl.1, hgl.2]
        exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
    | true =>
      cases hm : Tc.performMmaWs k d a' aTmem b idesc en r sh with
      | error e => rw [hm] at h; cases h
      | ok sh1 =>
        rw [hm] at h; injection h with h'; cases h'
        have hgl := performMmaWs_frame_ext hm
        rw [hgl.1, hgl.2]
        exact ⟨hmem, hinf, fun _ _ hl => by simp at hl⟩
  | tcCp _ shape t' d r =>
    simp only [performAsync, Except.map] at h
    cases hm : Tc.performCp shape t' d r sh with
    | error e => rw [hm] at h; cases h
    | ok sh1 =>
      rw [hm] at h; injection h with h'; cases h'
      have hgl := performCp_frame_ext hm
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
    obtain ⟨sh1, hres, heq⟩ := except_map_ok_ext h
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
      have hgl := performSt_frame_ext hm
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

/-! ## 2. Global Store & Read-Only Global Load Soundness under `FrameMemAll` -/

private theorem foldlM_write_global_frameAll {M₀ : Mem 𝕜} {AllowWrite AllowRead : Addr → Width → Prop}
    {asyncDsts : List (Ty × Nat)} {p : Addr} {w : Width} {sp : Space}
    (hw8 : w.bytes ≤ 8) (hal : p % w.bytes = 0)
    (hsp : sp = .global ∨ sp = .generic) :
    ∀ (ixs : List (Nat × Val 𝕜)) (sh sh' : CTAShared 𝕜),
      (∀ ix ∈ ixs, AllowWrite (p + ix.1 * w.bytes) w) →
      FrameMemAll M₀ AllowWrite sh.global →
      (∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x) →
      ixs.foldlM (fun sh (i, x) => sh.write sp (p + i * w.bytes) w x) sh = some sh' →
      FrameMemAll M₀ AllowWrite sh'.global ∧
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
    exact foldlM_write_global_frameAll hw8 hal hsp rest
      { sh with global := sh.global.store (p + i * w.bytes) w x } sh'
      (fun ix hix => hallow ix (List.mem_cons_of_mem _ hix))
      (hmem.store (hallow (i, x) List.mem_cons_self) hw8 hali)
      hinf hrest

theorem exec_stGlobal_frameAll {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {sp : Space} {t : ITy} {w : Width}
    {a : Address sp.addrTy} {v : Operand (.bits w)}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hsp : sp = .global ∨ sp = .generic)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymTmaOp.memStore site pc (r.addr a) t.width 1).Valid env L AllowWrite AllowRead)
    (hmem : FrameMemAll M₀ AllowWrite sh.global)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.st sp t w a v) th sh = .next th' sh') :
    FrameMemAll M₀ AllowWrite sh'.global ∧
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
    obtain ⟨hal_n, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨x, _, hex⟩ := withSome_next_ext hex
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

theorem exec_stvGlobal_frameAll {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {sp : Space} {t : ITy} {w : Width}
    {a : Address sp.addrTy} {src : List (Operand (.bits w))}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hsp : sp = .global ∨ sp = .generic)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymTmaOp.memStore site pc (r.addr a) t.width src.length).Valid env L AllowWrite AllowRead)
    (hmem : FrameMemAll M₀ AllowWrite sh.global)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.stv sp t w a src) th sh = .next th' sh') :
    FrameMemAll M₀ AllowWrite sh'.global ∧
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
    obtain ⟨hal_n, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨xs, hxs, hex⟩ := withSome_next_ext hex
    cases hfl : ((List.range xs.length).zip xs).foldlM
        (fun sh (i, x) => sh.write (L.spaceAt sp p (src.length * t.width.bytes)) (p + i * t.width.bytes) t.width x) sh with
    | none => rw [hfl] at hex; cases hex
    | some sh1 =>
      rw [hfl] at hex; cases hex
      have hlen : xs.length = src.length := mapM_option_length_ext hxs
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
        have hres := foldlM_write_global_frameAll hw8 hal (Or.inl rfl) _ sh sh' (fun ix hix => by
          have hi : ix.1 < src.length := by
            rw [← hlen]; exact List.mem_range.mp (List.of_mem_zip hix).1
          rw [← hpt]; exact hallow ix.1 hi) hmem hinf hfl
        exact ⟨hres.1, hres.2, rfl⟩

theorem exec_atomGlobal_frameAll {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {AllowWrite AllowRead : Addr → Width → Prop} {asyncDsts : List (Ty × Nat)}
    {r : FpRegs} {pc : List SymTerm} {sp : Space} {op : AtomOp} {t : AtomTy}
    {d : List (Reg (.bits t.width))} {a : Address sp.addrTy}
    {vs : List (Operand (.bits t.width))} {u : Option (Operand (.bits t.width))}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hsp : sp = .global ∨ sp = .generic)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymTmaOp.memStore site pc (r.addr a) t.width vs.length).Valid env L AllowWrite AllowRead)
    (hmem : FrameMemAll M₀ AllowWrite sh.global)
    (hinf : ∀ x ∈ sh.inflight, AsyncOpAllowed AllowWrite AllowRead asyncDsts x)
    (hex : exec L tid (.atom sp op t d a vs u) th sh = .next th' sh') :
    FrameMemAll M₀ AllowWrite sh'.global ∧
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
    obtain ⟨hal_n, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    cases hrs : (List.range vs.length).mapM (fun i => (L.read sh (L.spaceAt sp p (vs.length * t.width.bytes))).load (p + i * t.width.bytes) t.width) with
    | none => rw [hrs] at hex; cases hex
    | some rs =>
      rw [hrs] at hex
      obtain ⟨xs, hxs, hex⟩ := withSome_next_ext hex
      cases hfl : ((List.range xs.length).zip xs).foldlM
          (fun sh (i, x) => sh.write (L.spaceAt sp p (vs.length * t.width.bytes)) (p + i * t.width.bytes) t.width x) sh with
      | none => rw [hfl] at hex; cases hex
      | some sh1 =>
        rw [hfl] at hex; cases hex
        have hrs_len : rs.length = vs.length := by
          have := mapM_option_length_ext hrs; simp at this; exact this
        have hlen : xs.length = vs.length := by
          have := mapM_option_length_ext hxs; simp [hrs_len] at this; exact this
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
          have hres := foldlM_write_global_frameAll hw8 hal (Or.inl rfl) _ sh sh' (fun ix hix => by
            have hi : ix.1 < vs.length := by
              rw [← hlen]; exact List.mem_range.mp (List.of_mem_zip hix).1
            rw [← hpt]; exact hallow ix.1 hi) hmem hinf hfl
          exact ⟨hres.1, hres.2, hregs⟩

/-- Proof obligation for a tracked read-only global load (`.ld .global` or `.ldv .global`). -/
structure SymRoLoad where
  site     : Nat
  pc       : List SymTerm
  addr     : SymTerm
  loadTy   : ITy
  dstWidth : Width
  varIds   : List Nat
  deriving Repr

/-- Validity of a tracked read-only global load under `env`, `M₀`, and `AW`:
under `pc`, the address evaluates to a non-negative `p`, and for each lane `(vid, i)` in
`varIds.zipIdx`, the cell at `p + i * loadTy.width.bytes` is strictly disjoint from `AW`, has no
pair-straddle in `M₀`, holds an initial cell `M₀.rd p_i = some ⟨loadTy.width, v⟩` whose widened
value `v'` matches `env (.iter vid)`. -/
def SymRoLoad.Valid (op : SymRoLoad) (env : Var → Option ℤ) (M₀ : Mem 𝕜)
    (AW : Addr → Width → Prop) : Prop :=
  pcHolds env op.pc →
  ∃ p : Addr,
    op.addr.eval env = some (p : ℤ) ∧
    ∀ (i : Nat) (vid : Nat), op.varIds[i]? = some vid →
      let pi := p + i * op.loadTy.width.bytes
      (∀ b wb, AW b wb → b + wb.bytes ≤ pi ∨ pi + op.loadTy.width.bytes ≤ b) ∧
      (∀ base d lo hi, base < pi → pi < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) ∧
      ∃ (v v' : Val 𝕜),
        M₀.rd pi = some ⟨op.loadTy.width, v⟩ ∧
        op.loadTy.widen op.dstWidth v = some v' ∧
        Reads env (.bits op.dstWidth) (.var (.iter vid)) v'

private theorem fpTree_describes_set {ad : List (Ty × Nat)} {env : Var → Option ℤ}
    {r : FpTree} {rf : RegFile 𝕜} (hr : r.Describes env rf)
    {τ : Ty} (d : Reg τ) {x : SymTerm} {v : τ.Holds 𝕜} (hx : Reads env τ x v) :
    (r.set ad τ d.idx x).Describes env (rf.set d v) := by
  intro τ' j
  unfold FpTree.set FpTree.get
  by_cases hkey : keyCode τ' j = keyCode τ d.idx
  · obtain ⟨rfl, hj⟩ := keyCode_inj hkey
    have hd : (⟨j⟩ : Reg τ') = d := by cases d; simp at hj; subst hj; rfl
    rw [hkey, hd, RegFile.get_set_self]
    by_cases hdrop : (isUnknownTerm x || keyInDsts ad (tyCode τ', d.idx)) = true
    · simp only [hdrop, ↓reduceIte, FpTree.getAt_setAt_unknown]; exact Reads.unknown env τ' _
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
      have hself := FpTree.getAt_setAt_self fpTreeFuel (keyCode τ' d.idx) x r
      split_ifs at hself with hu
      · rw [hu]; exact Reads.unknown env τ' _
      · rw [hself]; exact hx
  · rw [RegFile.get_set_ne _ _ _ _ (by intro h; apply hkey; injection h with h1 h2; subst h1; exact congrArg (keyCode τ') h2)]
    split_ifs
    · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ _ _ (Ne.symm hkey)]; exact hr τ' j
    · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ _ _ (Ne.symm hkey)]; exact hr τ' j

theorem exec_roLdGlobal_frameAll {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {r : FpTree} {pc : List SymTerm} {t : ITy} {w : Width}
    {dst : Reg (.bits w)} {a : Address Space.global.addrTy} {vid : Nat}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymRoLoad.mk site pc (r.addr a) t w [vid]).Valid env M₀ AllowWrite)
    (hmem : FrameMemAll M₀ AllowWrite sh.global)
    (hex : exec L tid (.ld .global t w dst a) th sh = .next th' sh') :
    sh' = sh ∧
    (r.set ad (.bits w) dst.idx (.var (.iter vid))).Describes env th'.regs := by
  simp only [exec] at hex
  cases ha : th.addrIn? .global a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    rw [Launch.placeOf_ne_shared (by decide)] at hex
    simp only [withSome] at hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨p0, hp0, hlane⟩ := hvalid hpc
    have hdL := FpTree.Describes_iff_toFpRegs.mp hr
    have hp_eq : (p : ℤ) = (p0 : ℤ) := by
      have ha_sym : (r.toFpRegs.toSymRegs.addr a).eval env = some (p0 : ℤ) := by
        rw [← FpRegs.eval_addr_toSymRegs hnoinit, FpTree.toFpRegs_addr]; exact hp0
      exact addr_reads (hdL.toSymRegs hnoinit) (r.toFpRegs.toSymRegs_baseReads env th) a ha_sym ha
    have hp_nat : p = p0 := Int.ofNat.inj hp_eq
    subst hp_nat
    obtain ⟨hfar, hnp, v, v', hrd0, hwid, hreads⟩ := hlane 0 vid rfl
    simp only [Nat.zero_mul, Nat.add_zero] at hfar hnp hrd0
    have hload : (L.read sh (L.spaceAt .global p t.width.bytes)).load p t.width = some v := by
      simpa [Launch.spaceAt, Launch.read] using hmem.load_eq_of_rd hrd0 hfar hnp
    rw [hload] at hex; dsimp only at hex
    rw [hwid] at hex; dsimp only at hex
    injection hex with hth hsh; subst hth; subst hsh
    exact ⟨rfl, fpTree_describes_set hr dst hreads⟩

theorem exec_roLdvGlobal_frameAll {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {r : FpTree} {pc : List SymTerm} {t : ITy} {w : Width}
    {dsts : List (Reg (.bits w))} {a : Address Space.global.addrTy} {vids : List Nat}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hlen : vids.length = dsts.length)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymRoLoad.mk site pc (r.addr a) t w vids).Valid env M₀ AllowWrite)
    (hmem : FrameMemAll M₀ AllowWrite sh.global)
    (hex : exec L tid (.ldv .global t w dsts a) th sh = .next th' sh') :
    sh' = sh ∧
    ((dsts.zip vids).foldl (fun acc (d, vid) => acc.set ad (.bits w) d.idx (.var (.iter vid))) r).Describes env th'.regs := by
  simp only [exec] at hex
  cases ha : th.addrIn? .global a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    rw [Launch.placeOf_ne_shared (by decide)] at hex
    simp only [withSome] at hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    cases hvs : (List.range dsts.length).mapM
        (fun i => (L.read sh (L.spaceAt .global p (dsts.length * t.width.bytes))).load (p + i * t.width.bytes) t.width) with
    | none => rw [hvs] at hex; cases hex
    | some vs =>
      rw [hvs] at hex; dsimp only at hex
      obtain ⟨vs', hvs', hex⟩ := withSome_next_ext hex
      injection hex with hth hsh; subst hth; subst hsh
      obtain ⟨p0, hp0, hlane⟩ := hvalid hpc
      have hdL := FpTree.Describes_iff_toFpRegs.mp hr
      have hp_eq : (p : ℤ) = (p0 : ℤ) := by
        have ha_sym : (r.toFpRegs.toSymRegs.addr a).eval env = some (p0 : ℤ) := by
          rw [← FpRegs.eval_addr_toSymRegs hnoinit, FpTree.toFpRegs_addr]; exact hp0
        exact addr_reads (hdL.toSymRegs hnoinit) (r.toFpRegs.toSymRegs_baseReads env th) a ha_sym ha
      have hp_nat : p = p0 := Int.ofNat.inj hp_eq
      subst hp_nat
      -- Every element `i < dsts.length` of `vs'` satisfies `Reads env (.bits w) (.var (.iter vids[i])) vs'[i]`.
      have hlen_vs : vs.length = dsts.length := by
        have := mapM_option_length_ext hvs; simp at this; exact this
      have hlen_vs' : vs'.length = dsts.length := by
        have := mapM_option_length_ext hvs'; rw [hlen_vs] at this; exact this
      have hmapM_get : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
          xs.mapM f = some ys → ∀ i (hi : i < xs.length),
            ∃ y, ys[i]? = some y ∧ f xs[i] = some y := by
        intro α β f xs
        induction xs with
        | nil => intro _ _ i hi; simp at hi
        | cons x rest ih =>
          intro ys hm i hi
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hm
          obtain ⟨y, hy, ys', hrest, hyeq⟩ := hm
          subst hyeq
          cases i with
          | zero => exact ⟨y, rfl, hy⟩
          | succ k => exact ih hrest k (Nat.lt_of_succ_lt_succ hi)
      have hreads_i : ∀ i (hi : i < dsts.length) (vid : Nat) (v' : Val 𝕜),
          vids[i]? = some vid → vs'[i]? = some v' →
          Reads env (.bits w) (.var (.iter vid)) v' := by
        intro i hi vid v' hvid hv'
        obtain ⟨hfar, hnp, v0, v0', hrd0, hwid0, hreads0⟩ := hlane i vid hvid
        have hi_r : i < (List.range dsts.length).length := by simp [hi]
        obtain ⟨vi, hvi_get, hvi_ld⟩ := hmapM_get hvs i hi_r
        have hi_vs : i < vs.length := by omega
        obtain ⟨vi', hvi'_get, hvi'_wid⟩ := hmapM_get hvs' i hi_vs
        have hload0 : (L.read sh (L.spaceAt .global p (dsts.length * t.width.bytes))).load (p + i * t.width.bytes) t.width = some v0 := by
          simpa [Launch.spaceAt, Launch.read] using hmem.load_eq_of_rd hrd0 hfar hnp
        have hri : (List.range dsts.length)[i] = i := List.getElem_range hi_r
        rw [hri, hload0, Option.some.injEq] at hvi_ld
        have hvi_eq : vs[i] = v0 := by
          have : vs[i]? = some vs[i] := List.getElem?_eq_getElem hi_vs
          rw [this, Option.some.injEq] at hvi_get
          exact hvi_get.trans hvi_ld.symm
        rw [hvi_eq, hwid0, Option.some.injEq] at hvi'_wid
        rw [hvi'_get, Option.some.injEq] at hv'
        rw [← hv', ← hvi'_wid]
        exact hreads0
      -- Fold induction setting `(d, vid)` and `(d, v')` in lockstep.
      suffices ∀ (ds : List (Reg (.bits w))) (vs0 : List (Val 𝕜)) (vids0 : List Nat)
          (r0 : FpTree) (th0 : Thread 𝕜),
          vs0.length = ds.length → vids0.length = ds.length →
          r0.Describes env th0.regs →
          (∀ i (vid : Nat) (v' : Val 𝕜), vids0[i]? = some vid → vs0[i]? = some v' →
            Reads env (.bits w) (.var (.iter vid)) v') →
          ((ds.zip vids0).foldl (fun acc (d, vid) => acc.set ad (.bits w) d.idx (.var (.iter vid))) r0).Describes env
            (((ds.zip vs0).foldl (fun th (r, v) => th.set r v) th0).regs) by
        refine ⟨rfl, ?_⟩
        exact this dsts vs' vids r th hlen_vs' hlen hr (fun i vid v' hvid hv' =>
          have hi : i < dsts.length := by
            by_contra hge
            have : vids[i]? = none := List.getElem?_eq_none (by omega)
            rw [this] at hvid; cases hvid
          hreads_i i hi vid v' hvid hv')
      intro ds
      induction ds with
      | nil =>
        intro vs0 vids0 r0 th0 hv0 hvi0 hr0 _
        cases vs0 <;> cases vids0 <;> simp_all
      | cons d rest ih =>
        intro vs0 vids0 r0 th0 hv0 hvi0 hr0 hrd
        cases vs0 with
        | nil => simp at hv0
        | cons v0 vs1 =>
          cases vids0 with
          | nil => simp at hvi0
          | cons vid0 vids1 =>
            simp only [List.zip_cons_cons, List.foldl_cons]
            apply ih vs1 vids1 _ _ (by simpa using hv0) (by simpa using hvi0)
            · exact fpTree_describes_set hr0 d (hrd 0 vid0 v0 rfl rfl)
            · intro i vid v' h1 h2
              exact hrd (i + 1) vid v' h1 h2

private theorem fpSetLdvParamT_sound {ad : List (Ty × Nat)} {t : ITy} {w : Width} {off : ℤ}
    {env : Var → Option ℤ} :
    ∀ (j : Nat) {r : FpTree} {th : Thread 𝕜} (ds : List (Reg (.bits w))) (vs : List (Val 𝕜))
      (hlen : ds.length = vs.length),
      r.Describes env th.regs →
      (∀ (k : Nat) (hk : k < ds.length),
        Reads env (.bits w) (pureParamValue t w (.const off) (j + k)) (vs[k]'(hlen ▸ hk))) →
      (fpSetLdvParamT ad t w off j r ds).Describes env
        ((ds.zip vs).foldl (fun th (p : Reg (.bits w) × Val 𝕜) => th.set p.1 p.2) th).regs
  | _, _, _, [], [], _, hr, _ => hr
  | _, _, _, [], _ :: _, hlen, _, _ => by cases hlen
  | _, _, _, _ :: _, [], hlen, _, _ => by cases hlen
  | j, r, th, d :: ds, v :: vs, hlen, hr, hreads => by
    simp only [fpSetLdvParamT, List.zip_cons_cons, List.foldl_cons]
    have hlen' : ds.length = vs.length := by simpa using hlen
    have h0 : Reads env (.bits w) (pureParamValue t w (.const off) j) v := by
      simpa using hreads 0 (Nat.zero_lt_succ _)
    have hr' : (r.set ad (.bits w) d.idx (pureParamValue t w (.const off) j)).Describes env (th.set d v).regs :=
      fpTree_describes_set hr d h0
    refine fpSetLdvParamT_sound (j + 1) ds vs hlen' hr' (fun k hk => ?_)
    have hk' := hreads (k + 1) (Nat.succ_lt_succ hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk'

private theorem width_bytes_pos (w : Width) : 0 < w.bytes := by
  cases w <;> decide

theorem exec_genericLdParam_frameAll {L : Launch 𝕜} {tid : Nat} {env : Var → Option ℤ}
    {ad : List (Ty × Nat)} {r : FpTree} {t : ITy} {w : Width}
    {dst : Reg (.bits w)} {a : Address Space.generic.addrTy} {off : ℤ}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (henv : FpEnvOk L tid env)
    (hr : r.Describes env th.regs)
    (haddr : r.addr a = .const off)
    (hoff0 : 0 ≤ off)
    (hpb : off.toNat + t.width.bytes ≤ L.paramBytes)
    (hex : exec L tid (.ld .generic t w dst a) th sh = .next th' sh') :
    sh' = sh ∧
    (r.set ad (.bits w) dst.idx (pureParamValue t w (.const off) 0)).Describes env th'.regs := by
  simp only [exec] at hex
  cases ha : th.addrIn? .generic a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    rw [Launch.placeOf_ne_shared (by decide)] at hex
    simp only [withSome] at hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    have hdL := FpTree.Describes_iff_toFpRegs.mp hr
    have hp_eq : (p : ℤ) = off := by
      have ha_sym : (r.toFpRegs.toSymRegs.addr a).eval env = some off := by
        rw [← FpRegs.eval_addr_toSymRegs henv.noInit, FpTree.toFpRegs_addr, haddr]; rfl
      exact addr_reads (hdL.toSymRegs henv.noInit) (r.toFpRegs.toSymRegs_baseReads env th) a ha_sym ha
    have hoff_nat : off.toNat = p := by omega
    have hsp : L.spaceAt .generic p t.width.bytes = .param := by
      simp only [Launch.spaceAt, ← hoff_nat, hpb, ↓reduceIte]
    rw [hsp] at hex; simp only [Launch.read] at hex
    cases hld : L.param.load p t.width with
    | none => rw [hld] at hex; cases hex
    | some v =>
      rw [hld] at hex
      obtain ⟨vw, hvw, hex⟩ := withSome_next_ext hex
      injection hex with hth hsh; subst hth; subst hsh
      refine ⟨rfl, fpTree_describes_set hr dst ?_⟩
      have hreads_v : Reads env (.bits t.width) (.var (.param p t.width)) v := fun z hz => by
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

theorem exec_genericLdvParam_frameAll {L : Launch 𝕜} {tid : Nat} {env : Var → Option ℤ}
    {ad : List (Ty × Nat)} {r : FpTree} {t : ITy} {w : Width}
    {dsts : List (Reg (.bits w))} {a : Address Space.generic.addrTy} {off : ℤ}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (henv : FpEnvOk L tid env)
    (hr : r.Describes env th.regs)
    (haddr : r.addr a = .const off)
    (hoff0 : 0 ≤ off)
    (hpb : off.toNat + dsts.length * t.width.bytes ≤ L.paramBytes)
    (hex : exec L tid (.ldv .generic t w dsts a) th sh = .next th' sh') :
    sh' = sh ∧
    (fpSetLdvParamT ad t w off 0 r dsts).Describes env th'.regs := by
  simp only [exec] at hex
  cases ha : th.addrIn? .generic a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    rw [Launch.placeOf_ne_shared (by decide)] at hex
    simp only [withSome] at hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    have hdL := FpTree.Describes_iff_toFpRegs.mp hr
    have hp_eq : (p : ℤ) = off := by
      have ha_sym : (r.toFpRegs.toSymRegs.addr a).eval env = some off := by
        rw [← FpRegs.eval_addr_toSymRegs henv.noInit, FpTree.toFpRegs_addr, haddr]; rfl
      exact addr_reads (hdL.toSymRegs henv.noInit) (r.toFpRegs.toSymRegs_baseReads env th) a ha_sym ha
    have hoff_nat : off.toNat = p := by omega
    have hsp : L.spaceAt .generic p (dsts.length * t.width.bytes) = .param := by
      simp only [Launch.spaceAt, ← hoff_nat, hpb, ↓reduceIte]
    rw [hsp] at hex; simp only [Launch.read] at hex
    cases hld : (List.range dsts.length).mapM
        (fun j => L.param.load (p + j * t.width.bytes) t.width) with
    | none => rw [hld] at hex; cases hex
    | some rawVs =>
      rw [hld] at hex
      obtain ⟨vs, hvs, hex⟩ := withSome_next_ext hex
      injection hex with hth hsh; subst hth; subst hsh
      have hrawLen : rawVs.length = dsts.length := by
        have := mapM_option_length_ext hld; simpa [List.length_range] using this
      have hvsLen : dsts.length = vs.length := by
        have := mapM_option_length_ext hvs; omega
      have hmapM_get : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
          xs.mapM f = some ys → ∀ i (hi : i < xs.length),
            ∃ y, ys[i]? = some y ∧ f xs[i] = some y := by
        intro α β f xs
        induction xs with
        | nil => intro _ _ i hi; simp at hi
        | cons x rest ih =>
          intro ys hm i hi
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hm
          obtain ⟨y, hy, ys', hrest, hyeq⟩ := hm
          subst hyeq
          cases i with
          | zero => exact ⟨y, rfl, hy⟩
          | succ k => exact ih hrest k (Nat.lt_of_succ_lt_succ hi)
      refine ⟨rfl, fpSetLdvParamT_sound 0 dsts vs hvsLen hr (fun k hk => ?_)⟩
      have hkr : k < (List.range dsts.length).length := by simp [hk]
      obtain ⟨rv, hrv_get, hrv_ld⟩ := hmapM_get hld k hkr
      have hraw_k : L.param.load (p + k * t.width.bytes) t.width = some (rawVs[k]'(by omega)) := by
        have h1 : (List.range dsts.length)[k] = k := List.getElem_range hkr
        have h2 : rawVs[k]? = some (rawVs[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
        rw [h2, Option.some.injEq] at hrv_get
        rw [h1] at hrv_ld; rw [hrv_get]; exact hrv_ld
      obtain ⟨vv, hvv_get, hvv_w⟩ := hmapM_get hvs k (by omega)
      have hvw_k : t.widen w (rawVs[k]'(by omega)) = some (vs[k]'(hvsLen ▸ hk)) := by
        have h2 : vs[k]? = some (vs[k]'(hvsLen ▸ hk)) := List.getElem?_eq_getElem (hvsLen ▸ hk)
        rw [h2, Option.some.injEq] at hvv_get
        rw [hvv_get]; exact hvv_w
      have hreads_v : Reads env (.bits t.width) (.var (.param (p + k * t.width.bytes) t.width))
          (rawVs[k]'(by omega)) := fun z hz => by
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

theorem exec_roLdGeneric_frameAll {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {r : FpTree} {pc : List SymTerm} {t : ITy} {w : Width}
    {dst : Reg (.bits w)} {a : Address Space.generic.addrTy} {vid : Nat}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hgl_above : ∀ p, M₀.rd p ≠ none → L.paramBytes ≤ p)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymRoLoad.mk site pc (r.addr a) t w [vid]).Valid env M₀ AllowWrite)
    (hmem : FrameMemAll M₀ AllowWrite sh.global)
    (hex : exec L tid (.ld .generic t w dst a) th sh = .next th' sh') :
    sh' = sh ∧
    (r.set ad (.bits w) dst.idx (.var (.iter vid))).Describes env th'.regs := by
  simp only [exec] at hex
  cases ha : th.addrIn? .generic a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    rw [Launch.placeOf_ne_shared (by decide)] at hex
    simp only [withSome] at hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨p0, hp0, hlane⟩ := hvalid hpc
    have hdL := FpTree.Describes_iff_toFpRegs.mp hr
    have hp_eq : (p : ℤ) = (p0 : ℤ) := by
      have ha_sym : (r.toFpRegs.toSymRegs.addr a).eval env = some (p0 : ℤ) := by
        rw [← FpRegs.eval_addr_toSymRegs hnoinit, FpTree.toFpRegs_addr]; exact hp0
      exact addr_reads (hdL.toSymRegs hnoinit) (r.toFpRegs.toSymRegs_baseReads env th) a ha_sym ha
    have hp_nat : p = p0 := Int.ofNat.inj hp_eq
    subst hp_nat
    obtain ⟨hfar, hnp, v, v', hrd0, hwid, hreads⟩ := hlane 0 vid rfl
    simp only [Nat.zero_mul, Nat.add_zero] at hfar hnp hrd0
    have hge_pb : L.paramBytes ≤ p := hgl_above p (by rw [hrd0]; intro h; cases h)
    have hpos_b : 0 < t.width.bytes := width_bytes_pos t.width
    have hlt_pb : L.paramBytes < p + t.width.bytes := Nat.lt_of_le_of_lt hge_pb (Nat.lt_add_of_pos_right hpos_b)
    have hsp : L.spaceAt .generic p t.width.bytes = .global := by
      simp only [Launch.spaceAt, Nat.not_le.mpr hlt_pb, ↓reduceIte]
    have hload : (L.read sh (L.spaceAt .generic p t.width.bytes)).load p t.width = some v := by
      rw [hsp]; simpa [Launch.read] using hmem.load_eq_of_rd hrd0 hfar hnp
    rw [hload] at hex; dsimp only at hex
    rw [hwid] at hex; dsimp only at hex
    injection hex with hth hsh; subst hth; subst hsh
    exact ⟨rfl, fpTree_describes_set hr dst hreads⟩

theorem exec_roLdvGeneric_frameAll {L : Launch 𝕜} {tid site : Nat} {env : Var → Option ℤ}
    {M₀ : Mem 𝕜} {AllowWrite : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {r : FpTree} {pc : List SymTerm} {t : ITy} {w : Width}
    {dsts : List (Reg (.bits w))} {a : Address Space.generic.addrTy} {vids : List Nat}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hgl_above : ∀ p, M₀.rd p ≠ none → L.paramBytes ≤ p)
    (hne : 0 < dsts.length)
    (hlen : vids.length = dsts.length)
    (hnoinit : ∀ c i, env (.initReg c i) = none)
    (hr : r.Describes env th.regs)
    (hpc : pcHolds env pc)
    (hvalid : (SymRoLoad.mk site pc (r.addr a) t w vids).Valid env M₀ AllowWrite)
    (hmem : FrameMemAll M₀ AllowWrite sh.global)
    (hex : exec L tid (.ldv .generic t w dsts a) th sh = .next th' sh') :
    sh' = sh ∧
    ((dsts.zip vids).foldl (fun acc (d, vid) => acc.set ad (.bits w) d.idx (.var (.iter vid))) r).Describes env th'.regs := by
  simp only [exec] at hex
  cases ha : th.addrIn? .generic a with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rw [ha] at hex; dsimp only at hex
    rw [Launch.placeOf_ne_shared (by decide)] at hex
    simp only [withSome] at hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    obtain ⟨_, hex⟩ := outcome_if_wrong_next_ext hex
    cases hvs : (List.range dsts.length).mapM
        (fun i => (L.read sh (L.spaceAt .generic p (dsts.length * t.width.bytes))).load (p + i * t.width.bytes) t.width) with
    | none => rw [hvs] at hex; cases hex
    | some vs =>
      rw [hvs] at hex; dsimp only at hex
      obtain ⟨vs', hvs', hex⟩ := withSome_next_ext hex
      injection hex with hth hsh; subst hth; subst hsh
      obtain ⟨p0, hp0, hlane⟩ := hvalid hpc
      have hdL := FpTree.Describes_iff_toFpRegs.mp hr
      have hp_eq : (p : ℤ) = (p0 : ℤ) := by
        have ha_sym : (r.toFpRegs.toSymRegs.addr a).eval env = some (p0 : ℤ) := by
          rw [← FpRegs.eval_addr_toSymRegs hnoinit, FpTree.toFpRegs_addr]; exact hp0
        exact addr_reads (hdL.toSymRegs hnoinit) (r.toFpRegs.toSymRegs_baseReads env th) a ha_sym ha
      have hp_nat : p = p0 := Int.ofNat.inj hp_eq
      subst hp_nat
      have hvid0_ex : ∃ v0, vids[0]? = some v0 := by
        cases hv : vids with
        | nil => rw [hv] at hlen; simp at hlen; omega
        | cons v0 _ => exact ⟨v0, rfl⟩
      obtain ⟨vid0, hvid0⟩ := hvid0_ex
      obtain ⟨_, _, _, _, hrd00, _, _⟩ := hlane 0 vid0 hvid0
      simp only [Nat.zero_mul, Nat.add_zero] at hrd00
      have hge_pb : L.paramBytes ≤ p := hgl_above p (by rw [hrd00]; intro h; cases h)
      have hpos_b : 0 < dsts.length * t.width.bytes := Nat.mul_pos hne (width_bytes_pos t.width)
      have hlt_pb : L.paramBytes < p + dsts.length * t.width.bytes :=
        Nat.lt_of_le_of_lt hge_pb (Nat.lt_add_of_pos_right hpos_b)
      have hsp : L.spaceAt .generic p (dsts.length * t.width.bytes) = .global := by
        simp only [Launch.spaceAt, Nat.not_le.mpr hlt_pb, ↓reduceIte]
      have hlen_vs : vs.length = dsts.length := by
        have := mapM_option_length_ext hvs; simp at this; exact this
      have hlen_vs' : vs'.length = dsts.length := by
        have := mapM_option_length_ext hvs'; rw [hlen_vs] at this; exact this
      have hmapM_get : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
          xs.mapM f = some ys → ∀ i (hi : i < xs.length),
            ∃ y, ys[i]? = some y ∧ f xs[i] = some y := by
        intro α β f xs
        induction xs with
        | nil => intro _ _ i hi; simp at hi
        | cons x rest ih =>
          intro ys hm i hi
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at hm
          obtain ⟨y, hy, ys', hrest, hyeq⟩ := hm
          subst hyeq
          cases i with
          | zero => exact ⟨y, rfl, hy⟩
          | succ k => exact ih hrest k (Nat.lt_of_succ_lt_succ hi)
      have hreads_i : ∀ i (hi : i < dsts.length) (vid : Nat) (v' : Val 𝕜),
          vids[i]? = some vid → vs'[i]? = some v' →
          Reads env (.bits w) (.var (.iter vid)) v' := by
        intro i hi vid v' hvid hv'
        obtain ⟨hfar, hnp, v0, v0', hrd0, hwid0, hreads0⟩ := hlane i vid hvid
        have hi_r : i < (List.range dsts.length).length := by simp [hi]
        obtain ⟨vi, hvi_get, hvi_ld⟩ := hmapM_get hvs i hi_r
        have hi_vs : i < vs.length := by omega
        obtain ⟨vi', hvi'_get, hvi'_wid⟩ := hmapM_get hvs' i hi_vs
        have hload0 : (L.read sh (L.spaceAt .generic p (dsts.length * t.width.bytes))).load (p + i * t.width.bytes) t.width = some v0 := by
          rw [hsp]; simpa [Launch.read] using hmem.load_eq_of_rd hrd0 hfar hnp
        have hri : (List.range dsts.length)[i] = i := List.getElem_range hi_r
        rw [hri, hload0, Option.some.injEq] at hvi_ld
        have hvi_eq : vs[i] = v0 := by
          have : vs[i]? = some vs[i] := List.getElem?_eq_getElem hi_vs
          rw [this, Option.some.injEq] at hvi_get
          exact hvi_get.trans hvi_ld.symm
        rw [hvi_eq, hwid0, Option.some.injEq] at hvi'_wid
        rw [hvi'_get, Option.some.injEq] at hv'
        rw [← hv', ← hvi'_wid]
        exact hreads0
      suffices ∀ (ds : List (Reg (.bits w))) (vs0 : List (Val 𝕜)) (vids0 : List Nat)
          (r0 : FpTree) (th0 : Thread 𝕜),
          vs0.length = ds.length → vids0.length = ds.length →
          r0.Describes env th0.regs →
          (∀ i (vid : Nat) (v' : Val 𝕜), vids0[i]? = some vid → vs0[i]? = some v' →
            Reads env (.bits w) (.var (.iter vid)) v') →
          ((ds.zip vids0).foldl (fun acc (d, vid) => acc.set ad (.bits w) d.idx (.var (.iter vid))) r0).Describes env
            (((ds.zip vs0).foldl (fun th (r, v) => th.set r v) th0).regs) by
        refine ⟨rfl, ?_⟩
        exact this dsts vs' vids r th hlen_vs' hlen hr (fun i vid v' hvid hv' =>
          have hi : i < dsts.length := by
            by_contra hge
            have : vids[i]? = none := List.getElem?_eq_none (by omega)
            rw [this] at hvid; cases hvid
          hreads_i i hi vid v' hvid hv')
      intro ds
      induction ds with
      | nil =>
        intro vs0 vids0 r0 th0 hv0 hvi0 hr0 _
        cases vs0 <;> cases vids0 <;> simp_all
      | cons d rest ih =>
        intro vs0 vids0 r0 th0 hv0 hvi0 hr0 hrd
        cases vs0 with
        | nil => simp at hv0
        | cons v0 vs1 =>
          cases vids0 with
          | nil => simp at hvi0
          | cons vid0 vids1 =>
            simp only [List.zip_cons_cons, List.foldl_cons]
            apply ih vs1 vids1 _ _ (by simpa using hv0) (by simpa using hvi0)
            · exact fpTree_describes_set hr0 d (hrd 0 vid0 v0 rfl rfl)
            · intro i vid v' h1 h2
              exact hrd (i + 1) vid v' h1 h2

/-! ## 3. Generalized Warp-Lockstep `SafeStmtExt` & `sgrid_ext_sound` -/

private theorem forIn_except_preserves_mem_ext {α σ : Type} {P : σ → Prop}
    {f : α → σ → Except String (ForInStep σ)} :
    ∀ (l : List α) (s0 s : σ),
      (∀ a ∈ l, ∀ s1 s2, P s1 → f a s1 = .ok (.yield s2) → P s2) →
      (∀ a ∈ l, ∀ s1 s2, P s1 → f a s1 = .ok (.done s2) → P s2) →
      P s0 →
      forIn l s0 f = .ok s →
      P s
  | [], s0, s, _, _, h0, h => by simp [pure, Except.pure] at h; subst h; exact h0
  | a :: rest, s0, s, hyield, hdone, h0, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hf : f a s0 with
    | error e => rw [hf] at h; cases h
    | ok step =>
      rw [hf] at h
      cases step with
      | done s1 =>
        simp [pure, Except.pure] at h; subst h
        exact hdone a List.mem_cons_self s0 s1 h0 hf
      | yield s1 =>
        exact forIn_except_preserves_mem_ext rest s1 s
          (fun b hb => hyield b (List.mem_cons_of_mem _ hb))
          (fun b hb => hdone b (List.mem_cons_of_mem _ hb))
          (hyield a List.mem_cons_self s0 s1 h0 hf) h

/-- Every `(t, w)` returned by `group ls t₀` for a `.sync` (`collective? = some false`) leader
satisfies `w.instr.pairs w₀.instr = true`. -/
theorem group_mem_sync_pairs {ls : Nat → LaneState 𝕜} {t₀ : Nat} {w₀ : Waiting 𝕜}
    {ws : List (Nat × Waiting 𝕜)}
    (hgrp : group ls t₀ = .ok (some ws))
    (hl0 : ls t₀ = .waiting w₀)
    (hcol : w₀.instr.collective? = some false) :
    ∀ p ∈ ws, p.2.instr.pairs w₀.instr = true := by
  unfold group at hgrp
  rw [hl0] at hgrp; dsimp only at hgrp; rw [hcol] at hgrp
  cases hm : w₀.mask with
  | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hgrp
  | some m =>
    rw [hm] at hgrp; dsimp only at hgrp
    obtain ⟨_, hgrp⟩ := except_if_throw_ok_ext hgrp
    obtain ⟨r, hr, hfin⟩ := except_bind_ok_ext hgrp
    have hinv : (∀ p ∈ r.2, p.2.instr.pairs w₀.instr = true) ∧ (∀ x, r.1 = some x → x = none) := by
      refine forIn_except_preserves_mem_ext
        (P := fun s : Option (Option (List (Nat × Waiting 𝕜))) × List (Nat × Waiting 𝕜) =>
          (∀ p ∈ s.2, p.2.instr.pairs w₀.instr = true) ∧ (∀ x, s.1 = some x → x = none))
        (List.range 32) (none, []) r ?_ ?_ ⟨by simp, by simp⟩ hr
      · intro l _ s s' ⟨hs1, _⟩ hf
        cases hb : m.testBit l with
        | false =>
          rw [hb] at hf; simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
        | true =>
          simp only [hb, ↓reduceIte] at hf
          cases hlt : ls (t₀ / 32 * 32 + l) with
          | absent => rw [hlt] at hf; dsimp only at hf; obtain ⟨_, hbad, _⟩ := except_bind_ok_ext hf; cases hbad
          | exited =>
            rw [hlt] at hf; dsimp only at hf; split_ifs at hf
            · simp [pure, Except.pure] at hf
            · simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
          | busy => rw [hlt] at hf; simp [pure, Except.pure] at hf
          | waiting w =>
            rw [hlt] at hf; dsimp only at hf; split_ifs at hf with hnp _
            · simp [pure, Except.pure] at hf
            · obtain ⟨_, hbad, _⟩ := except_bind_ok_ext hf; cases hbad
            · simp [pure, Except.pure] at hf; rw [← hf]
              have hpairs : w.instr.pairs w₀.instr = true := by
                cases hp0 : w.instr.pairs w₀.instr <;> simp_all
              refine ⟨fun p hp' => ?_, by simp⟩
              rw [List.mem_append, List.mem_singleton] at hp'
              rcases hp' with hp' | rfl
              · exact hs1 p hp'
              · exact hpairs
      · intro l _ s s' ⟨hs1, _⟩ hf
        cases hb : m.testBit l with
        | false => rw [hb] at hf; simp [pure, Except.pure] at hf
        | true =>
          simp only [hb, ↓reduceIte] at hf
          cases hlt : ls (t₀ / 32 * 32 + l) with
          | absent => rw [hlt] at hf; dsimp only at hf; obtain ⟨_, hbad, _⟩ := except_bind_ok_ext hf; cases hbad
          | exited =>
            rw [hlt] at hf; dsimp only at hf; split_ifs at hf
            · simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
            · simp [pure, Except.pure] at hf
          | busy => rw [hlt] at hf; simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
          | waiting w =>
            rw [hlt] at hf; dsimp only at hf; split_ifs at hf
            · simp [pure, Except.pure] at hf; rw [← hf]; exact ⟨hs1, by simp⟩
            · obtain ⟨_, hbad, _⟩ := except_bind_ok_ext hf; cases hbad
            · simp [pure, Except.pure] at hf
    cases hr1 : r.1 with
    | some x =>
      rw [hr1] at hfin; simp [pure, Except.pure] at hfin
      have hx := hinv.2 x hr1; rw [hx] at hfin; cases hfin
    | none =>
      rw [hr1] at hfin; simp [pure, Except.pure] at hfin; subst hfin
      exact hinv.1

/-- Every `(t, w)` returned by `group ls t₀` for an `.aligned` (`collective? = some true`) leader
shares `w.inst = w₀.inst`. -/
theorem group_mem_aligned_inst {ls : Nat → LaneState 𝕜} {t₀ : Nat} {w₀ : Waiting 𝕜}
    {ws : List (Nat × Waiting 𝕜)}
    (hgrp : group ls t₀ = .ok (some ws))
    (hl0 : ls t₀ = .waiting w₀)
    (hcol : w₀.instr.collective? = some true) :
    ∀ p ∈ ws, p.2.inst = w₀.inst := by
  unfold group at hgrp
  rw [hl0] at hgrp; dsimp only at hgrp; rw [hcol] at hgrp; dsimp only at hgrp
  have hopt : ∀ (l : List Nat) (res : List (Nat × Waiting 𝕜)),
      l.mapM (fun t => match ls t with
        | .waiting w => if w.inst = w₀.inst then some (t, w) else none
        | _ => none) = some res →
      ∀ p ∈ res, p.2.inst = w₀.inst := by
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
          · exact hi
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
      ∀ p ∈ ws, p.2.inst = w₀.inst := by
    intro lanes h1
    obtain ⟨_, h1⟩ := except_if_throw_ok_ext h1
    simp only [pure, Except.pure, Except.ok.injEq] at h1
    exact hopt lanes ws h1
  split_ifs at hgrp
  · obtain ⟨lanes, hlanes, hgrp⟩ := except_bind_ok_ext hgrp
    simp only [pure, Except.pure, Except.ok.injEq] at hlanes; subst hlanes
    exact hfin _ hgrp
  · obtain ⟨_, hbad, _⟩ := except_bind_ok_ext hgrp; cases hbad
  · obtain ⟨lanes, hlanes, hgrp⟩ := except_bind_ok_ext hgrp
    simp only [pure, Except.pure, Except.ok.injEq] at hlanes; subst hlanes
    exact hfin _ hgrp

/-- Unified small-step Hoare judgment over `FrameMemAll M₀ AW` AND generalized warp-lockstep
full-mask `shfl.sync.idx` broadcasts (allowing `.ite`, `.doWhile`, `bar.sync`, `elect.sync`,
`tcgen05.alloc`, etc. before the `K`-th tracked `shfl.sync.idx`, and read-only global loads
anywhere). -/
inductive SafeStmtExt (L : Launch 𝕜) (M₀ : Mem 𝕜) (tid : Nat)
    (AW AR : Addr → Width → Prop) (ad : List (Ty × Nat))
    (K : Nat) (shflSite : Nat → Nat) (shflPred : Nat → Val 𝕜 → Prop) :
    (Nat → RegFile 𝕜 → Prop) → Stmt → (Nat → RegFile 𝕜 → Prop) → Prop where
  | skip {P} :
      (∀ φ, RegInv ad (P φ)) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P .skip P
  | seq {P M Q s₁ s₂} :
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P s₁ M →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred M s₂ Q →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P (.seq s₁ s₂) Q
  | ite {P Q c s₁ s₂} :
      (∀ φ, RegInv ad (P φ)) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred (fun φ rf => P φ rf ∧ c.holds rf = true) s₁ Q →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred (fun φ rf => P φ rf ∧ c.holds rf = false) s₂ Q →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P (.ite c s₁ s₂) Q
  | doWhile {P I I' Q b c} :
      (∀ φ, RegInv ad (P φ)) →
      (∀ φ, RegInv ad (I φ)) →
      (∀ φ, RegInv ad (I' φ)) →
      (∀ φ, RegInv ad (Q φ)) →
      (∀ φ rf, P φ rf → I φ rf) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred I b I' →
      (∀ φ rf, I' φ rf → c.holds rf = true → I φ rf) →
      (∀ φ rf, I' φ rf → c.holds rf = false → Q φ rf) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P (.doWhile b c) Q
  | step {P Q g} :
      (∀ φ, RegInv ad (P φ)) →
      (∀ φ, RegInv ad (Q φ)) →
      g.instr.collective? = none →
      (∀ (φ : Nat) (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
        P φ th.regs →
        th.status ≠ .exited →
        FrameMemAll M₀ AW sh.global →
        (∀ x ∈ sh.inflight, AsyncOpAllowed AW AR ad x) →
        execG L tid g th sh = .next th' sh' →
        FrameMemAll M₀ AW sh'.global ∧
        (∀ x ∈ sh'.inflight, AsyncOpAllowed AW AR ad x) ∧
        (th'.status = .exited → K ≤ φ) ∧
        (th'.status ≠ .exited → Q φ th'.regs)) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P (.instr g) Q
  | col {P Q g} :
      (∀ φ, RegInv ad (P φ)) →
      (∀ φ, RegInv ad (Q φ)) →
      g.instr.collective?.isSome = true →
      (∀ φ rf, P φ rf → φ < K →
        (∀ d pr a b c mk, g.instr ≠ .shfl .idx d pr a b c mk) ∧
        (g.instr.collective? = some true → g.site ≠ shflSite φ)) →
      (∀ φ rf, P φ rf → g.guard.isSome = true → Q φ rf) →
      (∀ φ rf rf', P φ rf →
        (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = rf.get r) → Q φ rf') →
      (∀ φ rf, P φ rf →
        match g.instr with
        | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
        | _ => True) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P (.instr g) Q
  | shfl {P Q g d pr a b c mask} :
      (∀ φ, RegInv ad (P φ)) →
      (∀ φ, RegInv ad (Q φ)) →
      g.guard = none →
      g.instr = .shfl .idx d pr a b c mask →
      (∀ φ rf, P φ rf → φ < K ∧ g.site = shflSite φ) →
      (∀ φ (th : Thread 𝕜), P φ th.regs →
        (∀ mv, (th.int? mask).map Int.toNat = some mv → ∀ l < 32, mv.testBit l = true) ∧
        shflPred φ (th.eval a)) →
      (∀ φ rf rf', P φ rf →
        (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = rf.get r) →
        shflPred φ (rf'.get d) →
        Q (φ + 1) rf') →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P (.instr g) Q
  | conseq {P P' Q Q' s} :
      (∀ φ, RegInv ad (P φ)) →
      (∀ φ, RegInv ad (Q φ)) →
      (∀ φ rf, P φ rf → P' φ rf) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P' s Q' →
      (∀ φ rf, Q' φ rf → Q φ rf) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred P s Q
  | existsPre {α : Type} {P Q : α → Nat → RegFile 𝕜 → Prop} {s} :
      (∀ x, SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred (P x) s (Q x)) →
      SafeStmtExt L M₀ tid AW AR ad K shflSite shflPred (fun φ rf => ∃ x, P x φ rf) s (fun φ rf => ∃ x, Q x φ rf)

theorem SafeStmtExt.regInv_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P s Q) : ∀ φ, RegInv ad (P φ) := by
  induction h with
  | skip hP => exact hP
  | seq _ _ ih1 _ => exact ih1
  | ite hP _ _ _ _ => exact hP
  | doWhile hP _ _ _ _ _ _ _ _ => exact hP
  | step hP _ _ _ => exact hP
  | col hP _ _ _ _ _ _ => exact hP
  | shfl hP _ _ _ _ _ _ => exact hP
  | conseq hP _ _ _ _ _ => exact hP
  | existsPre _ ih => exact fun φ rf rf' hag ⟨x, hx⟩ => ⟨x, ih x φ rf rf' hag hx⟩

theorem SafeStmtExt.regInv_post {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P s Q) : ∀ φ, RegInv ad (Q φ) := by
  induction h with
  | skip hP => exact hP
  | seq _ _ _ ih2 => exact ih2
  | ite _ _ _ ih1 _ => exact ih1
  | doWhile _ _ _ hQ _ _ _ _ _ => exact hQ
  | step _ hQ _ _ => exact hQ
  | col _ hQ _ _ _ _ _ => exact hQ
  | shfl _ hQ _ _ _ _ _ => exact hQ
  | conseq _ hQ _ _ _ _ => exact hQ
  | existsPre _ ih => exact fun φ rf rf' hag ⟨x, hx⟩ => ⟨x, ih x φ rf rf' hag hx⟩

theorem SafeStmtExt.of_false {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {Q : Nat → RegFile 𝕜 → Prop} (hQ : ∀ φ, RegInv ad (Q φ)) :
    ∀ s : Stmt, SafeStmtExt L M₀ tid AW AR ad K ss sp (fun _ _ => False) s Q
  | .skip => .conseq (fun _ _ _ _ h => h) hQ (fun _ _ h => h.elim) (.skip hQ) (fun _ _ h => h)
  | .seq s₁ s₂ => .seq (.of_false (fun _ _ _ _ h => h) s₁) (.of_false hQ s₂)
  | .ite _ s₁ s₂ =>
    .ite (fun _ _ _ _ h => h)
      (.conseq (fun _ _ _ _ h => h.1.elim) hQ (fun _ _ h => h.1) (.of_false hQ s₁) (fun _ _ h => h))
      (.conseq (fun _ _ _ _ h => h.1.elim) hQ (fun _ _ h => h.1) (.of_false hQ s₂) (fun _ _ h => h))
  | .doWhile b _ =>
    .doWhile (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) hQ
      (fun _ _ h => h) (.of_false (fun _ _ _ _ h => h) b) (fun _ _ h _ => h) (fun _ _ h _ => h.elim)
  | .instr g =>
    match hcol : g.instr.collective? with
    | none => .step (fun _ _ _ _ h => h) hQ hcol (fun _ _ _ _ _ h => h.elim)
    | some _ =>
      .col (fun _ _ _ _ h => h) hQ (by simp [hcol])
        (fun _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ _ h => h.elim) (fun _ _ h => h.elim)

theorem SafeStmtExt.purePre {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {φ0 : Prop} {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (hP : ∀ φ, RegInv ad (P φ)) (hQ : ∀ φ, RegInv ad (Q φ))
    (h : φ0 → SafeStmtExt L M₀ tid AW AR ad K ss sp P s Q) :
    SafeStmtExt L M₀ tid AW AR ad K ss sp (fun φ rf => φ0 ∧ P φ rf) s (fun φ rf => φ0 ∧ Q φ rf) := by
  have h1 : SafeStmtExt L M₀ tid AW AR ad K ss sp
      (fun φ rf => ∃ _ : PLift φ0, P φ rf) s (fun φ rf => ∃ _ : PLift φ0, Q φ rf) :=
    .existsPre (fun x => h x.down)
  exact .conseq
    (fun φ rf rf' hag ⟨hf, hp⟩ => ⟨hf, hP φ rf rf' hag hp⟩)
    (fun φ rf rf' hag ⟨hf, hq⟩ => ⟨hf, hQ φ rf rf' hag hq⟩)
    (fun _ _ ⟨hf, hp⟩ => ⟨⟨hf⟩, hp⟩) h1 (fun _ _ ⟨⟨hf⟩, hq⟩ => ⟨hf, hq⟩)

/-- Frame rule for `SafeStmtExt`: any predicate `F` depending only on registers outside
`stmtDsts s` (and `ad`) is preserved across `s`. -/
theorem SafeStmtExt.frame_nonDst {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat}
    {sp : Nat → Val 𝕜 → Prop} {P Q : Nat → RegFile 𝕜 → Prop} {s : Stmt}
    (hs : SafeStmtExt L M₀ tid AW AR ad K ss sp P s Q) :
    ∀ {F : RegFile 𝕜 → Prop},
      RegInv ad F →
      (∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s → rf'.get r = rf.get r) → F rf → F rf') →
      SafeStmtExt L M₀ tid AW AR ad K ss sp
        (fun φ rf => P φ rf ∧ F rf) s (fun φ rf => Q φ rf ∧ F rf) := by
  induction hs with
  | skip hP =>
    intro F hF _
    exact .skip (fun φ rf rf' hag ⟨hp, hf⟩ => ⟨hP φ rf rf' hag hp, hF rf rf' hag hf⟩)
  | seq _ _ ih1 ih2 =>
    intro F hF hnd
    have hnd1 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts _ → rf'.get r = rf.get r) → F rf → F rf' :=
      fun rf rf' hag => hnd rf rf' (fun τ r hr => hag τ r (fun hm => hr (List.mem_append_left _ hm)))
    have hnd2 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts _ → rf'.get r = rf.get r) → F rf → F rf' :=
      fun rf rf' hag => hnd rf rf' (fun τ r hr => hag τ r (fun hm => hr (List.mem_append_right _ hm)))
    exact .seq (ih1 hF hnd1) (ih2 hF hnd2)
  | @ite P Q c s₁ s₂ hP _ _ ih1 ih2 =>
    intro F hF hnd
    have hnd1 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s₁ → rf'.get r = rf.get r) → F rf → F rf' :=
      fun rf rf' hag => hnd rf rf' (fun τ r hr => hag τ r (fun hm => hr (List.mem_append_left _ hm)))
    have hnd2 : ∀ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s₂ → rf'.get r = rf.get r) → F rf → F rf' :=
      fun rf rf' hag => hnd rf rf' (fun τ r hr => hag τ r (fun hm => hr (List.mem_append_right _ hm)))
    have hPF : ∀ φ, RegInv ad (fun rf => P φ rf ∧ F rf) :=
      fun φ rf rf' hag ⟨hp, hf⟩ => ⟨hP φ rf rf' hag hp, hF rf rf' hag hf⟩
    have h1 := ih1 hF hnd1
    have h2 := ih2 hF hnd2
    refine .ite hPF ?_ ?_
    · exact .conseq
        (fun φ rf rf' hag ⟨⟨hp, hf⟩, hc⟩ => by
          -- wait: `c.holds` only depends on `.pred`, let's just derive from `h1.regInv_pre`!
          have := h1.regInv_pre φ rf rf' hag ⟨⟨hp, hc⟩, hf⟩
          exact ⟨⟨this.1.1, this.2⟩, this.1.2⟩)
        h1.regInv_post (fun _ _ ⟨⟨hp, hf⟩, hc⟩ => ⟨⟨hp, hc⟩, hf⟩) h1 (fun _ _ h => h)
    · exact .conseq
        (fun φ rf rf' hag ⟨⟨hp, hf⟩, hc⟩ => by
          have := h2.regInv_pre φ rf rf' hag ⟨⟨hp, hc⟩, hf⟩
          exact ⟨⟨this.1.1, this.2⟩, this.1.2⟩)
        h2.regInv_post (fun _ _ ⟨⟨hp, hf⟩, hc⟩ => ⟨⟨hp, hc⟩, hf⟩) h2 (fun _ _ h => h)
  | doWhile hP hI hI' hQ hPI _ hloop hexit ih =>
    intro F hF hnd
    exact .doWhile
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hP φ rf rf' hag h1, hF rf rf' hag h2⟩)
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hI φ rf rf' hag h1, hF rf rf' hag h2⟩)
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hI' φ rf rf' hag h1, hF rf rf' hag h2⟩)
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hQ φ rf rf' hag h1, hF rf rf' hag h2⟩)
      (fun φ rf ⟨hp, hf⟩ => ⟨hPI φ rf hp, hf⟩)
      (ih hF hnd)
      (fun φ rf ⟨hi, hf⟩ hc => ⟨hloop φ rf hi hc, hf⟩)
      (fun φ rf ⟨hi, hf⟩ hc => ⟨hexit φ rf hi hc, hf⟩)
  | @step P Q g hP hQ hcol hstep =>
    intro F hF hnd
    refine .step
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hP φ rf rf' hag h1, hF rf rf' hag h2⟩)
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hQ φ rf rf' hag h1, hF rf rf' hag h2⟩)
      hcol ?_
    intro φ th th' sh sh' ⟨hp, hf⟩ hne_th hmem hinf hex
    obtain ⟨hmem', hinf', hexit, hq⟩ := hstep φ th th' sh sh' hp hne_th hmem hinf hex
    refine ⟨hmem', hinf', hexit, fun hne => ⟨hq hne, ?_⟩⟩
    rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, _⟩ | ⟨_, _, _, rfl, _⟩
    · exact hnd th.regs th'.regs (fun τ r hr => by rw [hreg1]; exact exec_frame hex' r hr) hf
    · exact hf
  | col hP hQ hcol hno hgd hreg hasync =>
    intro F hF hnd
    exact .col
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hP φ rf rf' hag h1, hF rf rf' hag h2⟩)
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hQ φ rf rf' hag h1, hF rf rf' hag h2⟩)
      hcol (fun φ rf ⟨hp, _⟩ hlt => hno φ rf hp hlt)
      (fun φ rf ⟨hp, hf⟩ hgi => ⟨hgd φ rf hp hgi, hf⟩)
      (fun φ rf rf' ⟨hp, hf⟩ hag => ⟨hreg φ rf rf' hp hag, hnd rf rf' hag hf⟩)
      (fun φ rf ⟨hp, _⟩ => hasync φ rf hp)
  | shfl hP hQ hg hi hlt hsend hrecv =>
    intro F hF hnd
    exact .shfl
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hP φ rf rf' hag h1, hF rf rf' hag h2⟩)
      (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hQ φ rf rf' hag h1, hF rf rf' hag h2⟩)
      hg hi (fun φ rf ⟨hp, _⟩ => hlt φ rf hp)
      (fun φ th ⟨hp, _⟩ => hsend φ th hp)
      (fun φ rf rf' ⟨hp, hf⟩ hag hsp => ⟨hrecv φ rf rf' hp hag hsp, hnd rf rf' hag hf⟩)
  | conseq hP hQ h1 _ h2 ih =>
    intro F hF hnd
    exact .conseq
      (fun φ rf rf' hag ⟨ha, hb⟩ => ⟨hP φ rf rf' hag ha, hF rf rf' hag hb⟩)
      (fun φ rf rf' hag ⟨ha, hb⟩ => ⟨hQ φ rf rf' hag ha, hF rf rf' hag hb⟩)
      (fun φ rf ⟨hp, hf⟩ => ⟨h1 φ rf hp, hf⟩)
      (ih hF hnd)
      (fun φ rf ⟨hq, hf⟩ => ⟨h2 φ rf hq, hf⟩)
  | existsPre _ ih =>
    intro F hF hnd
    exact .conseq
      (fun φ rf rf' hag ⟨⟨x, hx⟩, hf⟩ => ⟨⟨x, (ih x hF hnd).regInv_pre φ rf rf' hag ⟨hx, hf⟩ |>.1⟩, hF rf rf' hag hf⟩)
      (fun φ rf rf' hag ⟨⟨x, hx⟩, hf⟩ => ⟨⟨x, (ih x hF hnd).regInv_post φ rf rf' hag ⟨hx, hf⟩ |>.1⟩, hF rf rf' hag hf⟩)
      (fun φ rf ⟨⟨x, hx⟩, hf⟩ => ⟨x, hx, hf⟩)
      (.existsPre fun x => ih x hF hnd)
      (fun φ rf ⟨x, hq, hf⟩ => ⟨⟨x, hq⟩, hf⟩)

-- Inversion lemmas for `SafeStmtExt`
theorem SafeStmtExt.inv_skip {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P .skip Q) :
    ∀ φ rf, P φ rf → Q φ rf := by
  generalize hs : Stmt.skip = s at h
  induction h with
  | skip _ => exact fun _ _ hp => hp
  | conseq _ _ h1 _ h2 ih => exact fun φ rf hp => h2 φ rf (ih hs φ rf (h1 φ rf hp))
  | existsPre _ ih => exact fun φ rf ⟨x, hx⟩ => ⟨x, ih x hs φ rf hx⟩
  | _ => cases hs

theorem SafeStmtExt.inv_seq {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {s₁ s₂ : Stmt}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P (.seq s₁ s₂) Q) :
    ∃ M, SafeStmtExt L M₀ tid AW AR ad K ss sp P s₁ M ∧ SafeStmtExt L M₀ tid AW AR ad K ss sp M s₂ Q := by
  generalize hs : Stmt.seq s₁ s₂ = s at h
  induction h with
  | seq h1 h2 _ _ => cases hs; exact ⟨_, h1, h2⟩
  | conseq hP hQ h1 _ h2 ih =>
    obtain ⟨M, hm1, hm2⟩ := ih hs
    exact ⟨M, .conseq hP hm1.regInv_post h1 hm1 (fun _ _ h => h),
      .conseq hm2.regInv_pre hQ (fun _ _ h => h) hm2 h2⟩
  | existsPre _ ih =>
    have hchoice := fun x => ih x hs
    exact ⟨fun φ rf => ∃ x, (hchoice x).choose φ rf,
      .existsPre fun x => (hchoice x).choose_spec.1,
      .existsPre fun x => (hchoice x).choose_spec.2⟩
  | _ => cases hs

theorem SafeStmtExt.inv_ite {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {c : Guard} {s₁ s₂ : Stmt}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P (.ite c s₁ s₂) Q) :
    ∀ φ rf, P φ rf →
      (c.holds rf = true → ∃ P', P' φ rf ∧ SafeStmtExt L M₀ tid AW AR ad K ss sp P' s₁ Q) ∧
      (c.holds rf = false → ∃ P', P' φ rf ∧ SafeStmtExt L M₀ tid AW AR ad K ss sp P' s₂ Q) := by
  generalize hs : Stmt.ite c s₁ s₂ = s at h
  induction h with
  | ite _ h1 h2 _ _ =>
    cases hs
    intro φ rf hp
    exact ⟨fun ht => ⟨_, ⟨hp, ht⟩, h1⟩, fun hf => ⟨_, ⟨hp, hf⟩, h2⟩⟩
  | conseq _ hQ h1 _ h2 ih =>
    intro φ rf hp
    obtain ⟨ht, hf⟩ := ih hs φ rf (h1 φ rf hp)
    exact ⟨fun hc => let ⟨P', hp', hs1⟩ := ht hc; ⟨P', hp', .conseq hs1.regInv_pre hQ (fun _ _ h => h) hs1 h2⟩,
           fun hc => let ⟨P', hp', hs2⟩ := hf hc; ⟨P', hp', .conseq hs2.regInv_pre hQ (fun _ _ h => h) hs2 h2⟩⟩
  | @existsPre _ P_ex Q_ex _ h_ex ih =>
    intro φ rf ⟨x, hx⟩
    obtain ⟨ht, hf⟩ := ih x hs φ rf hx
    have hQ : ∀ φ, RegInv ad (fun rf => ∃ y, Q_ex y φ rf) :=
      fun φ rf' rf'' hag ⟨y, hy⟩ => ⟨y, (h_ex y).regInv_post φ rf' rf'' hag hy⟩
    exact ⟨fun hc => let ⟨P', hp', hs1⟩ := ht hc; ⟨P', hp', .conseq hs1.regInv_pre hQ (fun _ _ h => h) hs1 (fun _ _ h => ⟨x, h⟩)⟩,
           fun hc => let ⟨P', hp', hs2⟩ := hf hc; ⟨P', hp', .conseq hs2.regInv_pre hQ (fun _ _ h => h) hs2 (fun _ _ h => ⟨x, h⟩)⟩⟩
  | _ => cases hs

theorem SafeStmtExt.inv_doWhile {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {b : Stmt} {c : Guard}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P (.doWhile b c) Q) :
    ∀ φ rf, P φ rf →
      ∃ I I', I φ rf ∧
        SafeStmtExt L M₀ tid AW AR ad K ss sp I b I' ∧
        (∀ φ' rf', I' φ' rf' → c.holds rf' = true → I φ' rf') ∧
        (∀ φ' rf', I' φ' rf' → c.holds rf' = false → Q φ' rf') := by
  generalize hs : Stmt.doWhile b c = s at h
  induction h with
  | doWhile _ _ _ _ hPI hb hloop hexit _ =>
    cases hs
    intro φ rf hp
    exact ⟨_, _, hPI φ rf hp, hb, hloop, hexit⟩
  | conseq _ _ h1 _ h2 ih =>
    intro φ rf hp
    obtain ⟨I, I', hI, hb, hloop, hexit⟩ := ih hs φ rf (h1 φ rf hp)
    exact ⟨I, I', hI, hb, hloop, fun φ' rf' hi hc => h2 φ' rf' (hexit φ' rf' hi hc)⟩
  | existsPre _ ih =>
    intro φ rf ⟨x, hx⟩
    obtain ⟨I, I', hI, hb, hloop, hexit⟩ := ih x hs φ rf hx
    exact ⟨I, I', hI, hb, hloop, fun φ' rf' hi hc => ⟨x, hexit φ' rf' hi hc⟩⟩
  | _ => cases hs

/-- Inversion on `.instr g`: decomposes into exactly one of `.step`, `.col`, or `.shfl`. -/
theorem SafeStmtExt.inv_instr {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat} {AW AR : Addr → Width → Prop}
    {ad : List (Ty × Nat)} {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {P Q : Nat → RegFile 𝕜 → Prop} {g : GInstr}
    (h : SafeStmtExt L M₀ tid AW AR ad K ss sp P (.instr g) Q) :
    ∀ {φ : Nat} {rf : RegFile 𝕜}, P φ rf →
      (g.instr.collective? = none ∧
        ∀ (th th' : Thread 𝕜) (sh sh' : CTAShared 𝕜),
          th.regs = rf → th.status ≠ .exited → FrameMemAll M₀ AW sh.global →
          (∀ x ∈ sh.inflight, AsyncOpAllowed AW AR ad x) →
          execG L tid g th sh = .next th' sh' →
          FrameMemAll M₀ AW sh'.global ∧
          (∀ x ∈ sh'.inflight, AsyncOpAllowed AW AR ad x) ∧
          (th'.status = .exited → K ≤ φ) ∧
          (th'.status ≠ .exited → Q φ th'.regs)) ∨
      (g.instr.collective?.isSome = true ∧
        (φ < K → (∀ d pr a b c mk, g.instr ≠ .shfl .idx d pr a b c mk) ∧
          (g.instr.collective? = some true → g.site ≠ ss φ)) ∧
        (g.guard.isSome = true → Q φ rf) ∧
        (∀ rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = rf.get r) → Q φ rf') ∧
        (match g.instr with
         | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
         | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
         | _ => True)) ∨
      (∃ d pr a b c mask,
        g.guard = none ∧ g.instr = .shfl .idx d pr a b c mask ∧ φ < K ∧ g.site = ss φ ∧
        (∀ th : Thread 𝕜, th.regs = rf →
          (∀ mv, (th.int? mask).map Int.toNat = some mv → ∀ l < 32, mv.testBit l = true) ∧
          sp φ (th.eval a)) ∧
        (∀ rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = rf.get r) →
          sp φ (rf'.get d) → Q (φ + 1) rf')) := by
  generalize hs : Stmt.instr g = s at h
  induction h with
  | step _ _ hcol hstep =>
    cases hs; intro φ rf hp
    exact Or.inl ⟨hcol, fun th th' sh sh' hreg => hstep φ th th' sh sh' (hreg ▸ hp)⟩
  | col _ _ hcol hno hgd hreg hasync =>
    cases hs; intro φ rf hp
    exact Or.inr (Or.inl ⟨hcol, hno φ rf hp, hgd φ rf hp, fun rf' => hreg φ rf rf' hp, hasync φ rf hp⟩)
  | shfl _ _ hg hi hlt hsend hrecv =>
    cases hs; intro φ rf hp
    obtain ⟨hφ, hsite⟩ := hlt φ rf hp
    exact Or.inr (Or.inr ⟨_, _, _, _, _, _, hg, hi, hφ, hsite,
      fun th hreg => hsend φ th (hreg ▸ hp), fun rf' => hrecv φ rf rf' hp⟩)
  | conseq _ _ h1 _ h2 ih =>
    intro φ rf hp
    rcases ih hs (h1 φ rf hp) with
      ⟨hcol, hst⟩ | ⟨hcol, hno, hgd, hreg, hasync⟩ | ⟨d, pr, a, b, c, mk, hg, hi, hφ, hsite, hsend, hrecv⟩
    · exact Or.inl ⟨hcol, fun th th' sh sh' hreg hne_th hm hi hex =>
        let ⟨hm', hi', hexit, hq⟩ := hst th th' sh sh' hreg hne_th hm hi hex
        ⟨hm', hi', hexit, fun hne => h2 φ th'.regs (hq hne)⟩⟩
    · exact Or.inr (Or.inl ⟨hcol, hno, fun hgi => h2 φ rf (hgd hgi),
        fun rf' hag => h2 φ rf' (hreg rf' hag), hasync⟩)
    · exact Or.inr (Or.inr ⟨d, pr, a, b, c, mk, hg, hi, hφ, hsite, hsend,
        fun rf' hag hsp => h2 (φ + 1) rf' (hrecv rf' hag hsp)⟩)
  | existsPre _ ih =>
    intro φ rf ⟨x, hx⟩
    rcases ih x hs hx with
      ⟨hcol, hst⟩ | ⟨hcol, hno, hgd, hreg, hasync⟩ | ⟨d, pr, a, b, c, mk, hg, hi, hφ, hsite, hsend, hrecv⟩
    · exact Or.inl ⟨hcol, fun th th' sh sh' hreg hne_th hm hi hex =>
        let ⟨hm', hi', hexit, hq⟩ := hst th th' sh sh' hreg hne_th hm hi hex
        ⟨hm', hi', hexit, fun hne => ⟨x, hq hne⟩⟩⟩
    · exact Or.inr (Or.inl ⟨hcol, hno, fun hgi => ⟨x, hgd hgi⟩,
        fun rf' hag => ⟨x, hreg rf' hag⟩, hasync⟩)
    · exact Or.inr (Or.inr ⟨d, pr, a, b, c, mk, hg, hi, hφ, hsite, hsend,
        fun rf' hag hsp => ⟨x, hrecv rf' hag hsp⟩⟩)
  | _ => cases hs

/-- Continuation invariant for `SafeStmtExt` at phase `φ`: empty continuation requires `K ≤ φ`. -/
def ContExt (L : Launch 𝕜) (M₀ : Mem 𝕜) (tid : Nat)
    (AW AR : Addr → Width → Prop) (ad : List (Ty × Nat))
    (K : Nat) (ss : Nat → Nat) (sp : Nat → Val 𝕜 → Prop) :
    Nat → List Stmt → RegFile 𝕜 → Prop
  | φ, [], _ => K ≤ φ
  | φ, s :: k, rf =>
    ∃ P Q, P φ rf ∧ SafeStmtExt L M₀ tid AW AR ad K ss sp P s Q ∧
      ∀ φ' rf', Q φ' rf' → ContExt L M₀ tid AW AR ad K ss sp φ' k rf'

theorem ContExt.regInv {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {K : Nat} {ss : Nat → Nat} {sp : Nat → Val 𝕜 → Prop}
    {φ : Nat} {k : List Stmt} {rf rf' : RegFile 𝕜}
    (hag : ∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ ad → rf'.get r = rf.get r)
    (hc : ContExt L M₀ tid AW AR ad K ss sp φ k rf) :
    ContExt L M₀ tid AW AR ad K ss sp φ k rf' := by
  cases k with
  | nil => exact hc
  | cons s rest =>
    obtain ⟨P, Q, hP, hst, hk⟩ := hc
    exact ⟨P, Q, hst.regInv_pre φ rf rf' hag hP, hst, hk⟩

private theorem exec_collective_ne_next_ext {L : Launch 𝕜} {tid : Nat} {i : Instr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hc : i.collective?.isSome = true) (h : exec L tid i th sh = .next th' sh') : False := by
  cases i with
  | shfl _ _ _ _ _ _ _ | elect _ _ _ | warpSync _ | vote _ _ _ _ | ballot _ _ _ | redux _ _ _ _ _ _
  | ldmatrix _ _ _ | stmatrix _ _ _ _ | bar _ _ _ | mmaSync _ _ _ _ _ _ _
  | wgmma _ _ _ _ _ _ _ _ _ _ | wgmmaFence | wgmmaCommit | wgmmaWait _
  | tcAlloc _ _ _ | tcDealloc _ _ _ | tcRelinquish _ | tcLd _ _ _ _ | tcSt _ _ _ _ | tcWait _
  | clusterArrive _ | clusterWait =>
    simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
    (repeat' split at h) <;> cases h
  | _ => simp [Instr.collective?] at hc

private theorem mem_of_lookup_some_ext {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (hlk : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at hlk
  | cons hd tl ih =>
    simp only [List.lookup] at hlk
    by_cases hkeq : (k == hd.1) = true
    · simp only [hkeq, ↓reduceIte, Option.some.injEq] at hlk
      have hk1 : k = hd.1 := beq_iff_eq.mp hkeq
      rcases hd with ⟨a, b⟩; dsimp only at hk1 hlk; subst hk1; subst hlk
      exact List.mem_cons_self
    · simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact List.mem_cons_of_mem _ (ih hlk)

private theorem mapM_except_all_ext {α β : Type} {f : α → Except String β} {P : β → Prop}
    {l : List α} {res : List β}
    (hok : ∀ a ∈ l, ∀ b, f a = .ok b → P b) (hm : l.mapM f = .ok res) : ∀ b ∈ res, P b := by
  suffices ∀ (l0 : List α) (acc res : List β), (∀ b ∈ acc, P b) →
      (∀ a ∈ l0, ∀ b, f a = .ok b → P b) →
      List.mapM.loop f l0 acc = .ok res → ∀ b ∈ res, P b from
    this l [] res (by simp) hok hm
  intro l0
  induction l0 with
  | nil =>
    intro acc res hacc _ hm0 b hb
    simp only [List.mapM.loop, pure, Except.pure, Except.ok.injEq] at hm0
    subst hm0; exact hacc b (List.mem_reverse.mp hb)
  | cons a rest ih =>
    intro acc res hacc hok0 hm0 b hb
    simp only [List.mapM.loop, bind, Except.bind] at hm0
    cases hf : f a with
    | error e => rw [hf] at hm0; cases hm0
    | ok y =>
      rw [hf] at hm0
      exact ih (y :: acc) res
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hok0 a List.mem_cons_self _ hf
          · exact hacc z hz)
        (fun x hx => hok0 x (List.mem_cons_of_mem _ hx)) hm0 b hb

/-- `execWgmma` never sets any lane's status to `.exited`. -/
private theorem execWgmma_status_ne_exited_ext {ws : List (Nat × Waiting 𝕜)}
    {sh sh0 : CTAShared 𝕜} {ths0 : List (Nat × Thread 𝕜)}
    (hws : ∀ p ∈ ws, p.2.th.status ≠ .exited)
    (hwg : execWgmma ws sh = .ok (ths0, sh0)) :
    ∀ q ∈ ths0, q.2.status ≠ .exited := by
  intro q hq
  unfold execWgmma at hwg
  cases hhd0 : ws.head? with
  | none => rw [hhd0] at hwg; simp [pure, Except.pure] at hwg; rcases hwg with ⟨rfl, _⟩; simp at hq
  | some p0 =>
    rw [hhd0] at hwg; dsimp only at hwg
    split at hwg
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwg; rcases hwg with ⟨rfl, _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hws p hp
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwg; rcases hwg with ⟨rfl, _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hws p hp
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwg; rcases hwg with ⟨rfl, _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hws p hp
    · obtain ⟨_, _, hwg⟩ := except_bind_ok_ext hwg
      obtain ⟨_, hwg⟩ := except_if_throw_ok_ext hwg
      obtain ⟨ths1, hths1, hwg⟩ := except_bind_ok_ext hwg
      have hths_eq : ths0 = ths1 := by
        split at hwg
        · split at hwg
          · obtain ⟨_, hwg⟩ := except_if_throw_ok_prop_ext hwg
            obtain ⟨_, hwg⟩ := except_if_throw_ok_ext hwg
            simp [bind, Except.bind, pure, Except.pure] at hwg; exact hwg.1.symm
          · simp [bind, Except.bind, pure, Except.pure] at hwg; exact hwg.1.symm
        · simp [bind, Except.bind, pure, Except.pure] at hwg; exact hwg.1.symm
      subst hths_eq
      exact mapM_except_all_ext (P := fun q => q.2.status ≠ .exited) (fun p hp b hb => by
        obtain ⟨_, hb⟩ := except_if_throw_ok_ext hb
        obtain ⟨_, hb⟩ := except_if_throw_ok_ext hb
        obtain ⟨_, hb⟩ := except_if_throw_ok_ext hb
        obtain ⟨_, hb⟩ := except_if_throw_ok_prop_ext hb
        simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb
        exact hws p hp) hths1 q hq
    · simp [throw, throwThe, MonadExceptOf.throw] at hwg

/-- `execTc` never sets any lane's status to `.exited`. -/
private theorem execTc_status_ne_exited_ext {L : Launch 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {sh sh0 : CTAShared 𝕜} {ths0 : List (Nat × Thread 𝕜)}
    (hws : ∀ p ∈ ws, p.2.th.status ≠ .exited)
    (htc : execTc L ws sh = .ok (ths0, sh0)) :
    ∀ q ∈ ths0, q.2.status ≠ .exited := by
  intro q hq
  unfold execTc at htc
  cases hhd0 : ws.head? with
  | none => rw [hhd0] at htc; simp [pure, Except.pure] at htc; rcases htc with ⟨rfl, _⟩; simp at hq
  | some p0 =>
    rw [hhd0] at htc; dsimp only at htc
    have hsolve_map : ∀ (f : Nat × Waiting 𝕜 → Nat × Thread 𝕜),
        (∀ p ∈ ws, (f p).2.status = p.2.th.status) →
        q ∈ ws.map f → q.2.status ≠ .exited := fun f hf hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm; rw [hf p hp]; exact hws p hp
    split at htc
    · obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
      exact hsolve_map _ (fun _ _ => rfl) hq
    · obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
      exact hsolve_map _ (fun _ _ => rfl) hq
    · obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
      exact hsolve_map _ (fun _ _ => rfl) hq
    · obtain ⟨_, htc⟩ := except_if_throw_ok_prop_ext htc
      obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      split at htc
      · split at htc
        · obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
          exact hsolve_map _ (fun _ _ => rfl) hq
        · simp [throw, throwThe, MonadExceptOf.throw] at htc
      · split at htc
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩; simp at hq
        · split at htc
          · obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
            obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
            exact hsolve_map _ (fun _ _ => rfl) hq
          · simp [throw, throwThe, MonadExceptOf.throw] at htc
    · obtain ⟨_, htc⟩ := except_if_throw_ok_prop_ext htc
      obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      split at htc
      · split at htc
        · obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
          exact hsolve_map _ (fun _ _ => rfl) hq
        · simp [throw, throwThe, MonadExceptOf.throw] at htc
      · split at htc
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩; simp at hq
        · split at htc
          · obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
            obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
            exact hsolve_map _ (fun _ _ => rfl) hq
          · simp [throw, throwThe, MonadExceptOf.throw] at htc
    · obtain ⟨_, htc⟩ := except_if_throw_ok_prop_ext htc
      obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      split at htc
      · split at htc
        · obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
          exact hsolve_map _ (fun _ _ => rfl) hq
        · simp [throw, throwThe, MonadExceptOf.throw] at htc
      · split at htc
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩; simp at hq
        · split at htc
          · obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
            obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
            exact hsolve_map _ (fun _ _ => rfl) hq
          · simp [throw, throwThe, MonadExceptOf.throw] at htc
    · obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
      obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
      exact hsolve_map _ (fun _ _ => rfl) hq
    · obtain ⟨_, _, htc⟩ := except_bind_ok_ext htc
      obtain ⟨_, htc⟩ := except_if_throw_ok_ext htc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
      exact hsolve_map _ (fun _ _ => rfl) hq
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at htc; rcases htc with ⟨rfl, _⟩
      exact hsolve_map _ (fun _ _ => rfl) hq
    · simp [throw, throwThe, MonadExceptOf.throw] at htc

/-- `performCollective` never sets any lane's status to `.exited`. -/
private theorem performCollective_status_ne_exited_ext {L : Launch 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {sh sh0 : CTAShared 𝕜} {ths0 : List (Nat × Thread 𝕜)}
    (hws : ∀ p ∈ ws, p.2.th.status ≠ .exited)
    (hpc : performCollective L ws sh = .ok (ths0, sh0)) :
    ∀ q ∈ ths0, q.2.status ≠ .exited := by
  intro q hq
  unfold performCollective at hpc
  cases hhd0 : ws.head? with
  | none => rw [hhd0] at hpc; simp [pure, Except.pure] at hpc; rcases hpc with ⟨rfl, _⟩; simp at hq
  | some p0 =>
    rw [hhd0] at hpc; dsimp only at hpc
    split at hpc
    · -- shfl
      obtain ⟨ths1, hths1, hpc⟩ := except_bind_ok_ext hpc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      exact mapM_except_all_ext (P := fun q => q.2.status ≠ .exited) (fun p hp b hb => by
        split at hb
        · split at hb
          · split at hb
            · split at hb
              · simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb
                have hst : ∀ (d : Reg B32) (pr : Option (Reg .pred)) v1 v2,
                    ((p.2.th.set d v1).setOpt pr v2).status = p.2.th.status :=
                  fun _ pr _ _ => by cases pr <;> rfl
                dsimp only; rw [hst]; exact hws p hp
              · simp [throw, throwThe, MonadExceptOf.throw] at hb
            · simp [throw, throwThe, MonadExceptOf.throw] at hb
          · simp [throw, throwThe, MonadExceptOf.throw] at hb
        · simp [throw, throwThe, MonadExceptOf.throw] at hb) hths1 q hq
    · -- elect
      split at hpc
      · obtain ⟨_, hpc⟩ := except_if_throw_ok_ext hpc
        obtain ⟨ths1, hths1, hpc⟩ := except_bind_ok_ext hpc
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
        exact mapM_except_all_ext (P := fun q => q.2.status ≠ .exited) (fun p hp b hb => by
          split at hb
          · simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb
            have hst : ∀ (d : Option (Reg B32)) (pr : Reg .pred) v1 v2,
                ((p.2.th.setOpt d v1).set pr v2).status = p.2.th.status :=
              fun d _ _ _ => by cases d <;> rfl
            dsimp only; rw [hst]; exact hws p hp
          · simp [throw, throwThe, MonadExceptOf.throw] at hb) hths1 q hq
      · simp [throw, throwThe, MonadExceptOf.throw] at hpc
    · -- ldmatrix
      obtain ⟨ths1, hths1, hpc⟩ := except_bind_ok_ext hpc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      exact mapM_except_all_ext (P := fun q => q.2.status ≠ .exited) (fun p hp b hb => by
        split at hb
        · obtain ⟨_, _, hb⟩ := except_bind_ok_ext hb
          simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb
          dsimp only; rw [foldl_set_status_ext]; exact hws p hp
        · simp [throw, throwThe, MonadExceptOf.throw] at hb) hths1 q hq
    · -- stmatrix
      obtain ⟨_, _, hpc⟩ := except_bind_ok_ext hpc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hws p hp
    · -- warpSync
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hws p hp
    · -- vote
      obtain ⟨_, _, hpc⟩ := except_bind_ok_ext hpc
      obtain ⟨ths1, hths1, hpc⟩ := except_bind_ok_ext hpc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      exact mapM_except_all_ext (P := fun q => q.2.status ≠ .exited) (fun p hp b hb => by
        split at hb
        · simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb; exact hws p hp
        · simp [throw, throwThe, MonadExceptOf.throw] at hb) hths1 q hq
    · -- ballot
      obtain ⟨_, _, hpc⟩ := except_bind_ok_ext hpc
      obtain ⟨ths1, hths1, hpc⟩ := except_bind_ok_ext hpc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      exact mapM_except_all_ext (P := fun q => q.2.status ≠ .exited) (fun p hp b hb => by
        split at hb
        · simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb; exact hws p hp
        · simp [throw, throwThe, MonadExceptOf.throw] at hb) hths1 q hq
    · -- redux
      obtain ⟨_, _, hpc⟩ := except_bind_ok_ext hpc
      have hfin : ∀ (r : Val 𝕜),
          (do
            let ths ← ws.mapM fun (tw : Nat × Waiting 𝕜) => do
              match tw.2.instr with
              | Instr.redux _ _ _ d _ _ => pure (tw.1, tw.2.th.set d r)
              | _ => Except.error "mixed warp collective"
            pure (ths, sh)) = Except.ok (ths0, sh0) → q.2.status ≠ .exited := fun r hr => by
        obtain ⟨ths1, hths1, hr⟩ := except_bind_ok_ext hr
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, _⟩
        exact mapM_except_all_ext (P := fun q => q.2.status ≠ .exited) (fun p hp b hb => by
          split at hb
          · simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb; exact hws p hp
          · cases hb) hths1 q hq
      split at hpc
      · split at hpc
        · split at hpc
          · split at hpc
            · obtain ⟨r, _, hpc⟩ := except_bind_ok_ext hpc; exact hfin r hpc
            · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpc
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpc
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpc
      · split at hpc
        · split at hpc
          · obtain ⟨r, _, hpc⟩ := except_bind_ok_ext hpc; exact hfin r hpc
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpc
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hpc
    · -- bar
      obtain ⟨_, _, hpc⟩ := except_bind_ok_ext hpc
      obtain ⟨_, hpc⟩ := except_if_throw_ok_ext hpc
      split at hpc
      · obtain ⟨_, hpc⟩ := except_if_throw_ok_ext hpc
        obtain ⟨_, hpc⟩ := except_if_throw_ok_ext hpc
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        dsimp only; split_ifs
        · intro h; cases h
        · exact hws p hp
      · simp [throw, throwThe, MonadExceptOf.throw] at hpc
    · -- clusterArrive
      obtain ⟨_, hpc⟩ := except_if_throw_ok_ext hpc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hws p hp
    · -- clusterWait
      obtain ⟨_, hpc⟩ := except_if_throw_ok_ext hpc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hws p hp
    · -- mmaSync
      obtain ⟨lanes, hlanes, hpc⟩ := except_bind_ok_ext hpc
      obtain ⟨_, _, hpc⟩ := except_bind_ok_ext hpc
      obtain ⟨ths1, hths1, hpc⟩ := except_bind_ok_ext hpc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpc; rcases hpc with ⟨rfl, _⟩
      have hlanes_ok : ∀ r ∈ lanes, r.2.1.th.status ≠ .exited :=
        mapM_except_all_ext (P := fun r => r.2.1.th.status ≠ .exited) (fun l _ r hr => by
          cases hf : ws.find? (·.1 = p0.1 / 32 * 32 + l) with
          | none => rw [hf] at hr; simp [throw, throwThe, MonadExceptOf.throw] at hr
          | some pw =>
            rw [hf] at hr; dsimp only at hr
            split at hr
            · simp only [pure, Except.pure, Except.ok.injEq] at hr; subst hr
              exact hws pw (List.mem_of_find?_eq_some hf)
            · simp [throw, throwThe, MonadExceptOf.throw] at hr) hlanes
      exact mapM_except_all_ext (P := fun q => q.2.status ≠ .exited) (fun r hr b hb => by
        obtain ⟨_, _, hb⟩ := except_bind_ok_ext hb
        split_ifs at hb <;>
          (obtain ⟨_, _, hb⟩ := except_bind_ok_ext hb;
           simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb;
           dsimp only; rw [foldl_set_status_ext]; exact hlanes_ok r hr)) hths1 q hq
    · simp [throw, throwThe, MonadExceptOf.throw] at hpc

/-- `execWarp` never sets any lane's status to `.exited` when all participating lanes start
non-exited. -/
private theorem execWarp_status_ne_exited_ext {L : Launch 𝕜} {ws : List (Nat × Waiting 𝕜)}
    {sh sh' : CTAShared 𝕜} {ths : List (Nat × Thread 𝕜)}
    (hws : ∀ p ∈ ws, p.2.th.status ≠ .exited)
    (hwp : execWarp L ws sh = .ok (ths, sh')) :
    ∀ t th', ths.lookup t = some th' → th'.status ≠ .exited := by
  intro t th' hl
  have hmem_ths : (t, th') ∈ ths := mem_of_lookup_some_ext hl
  unfold execWarp at hwp
  cases hhd : ws.head? with
  | none => rw [hhd] at hwp; simp [pure, Except.pure] at hwp; rcases hwp with ⟨rfl, _⟩; simp at hmem_ths
  | some p0 =>
    rw [hhd] at hwp; dsimp only at hwp
    split at hwp
    · obtain ⟨_, hwp⟩ := except_if_throw_ok_prop_ext hwp
      exact execWgmma_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execWgmma_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execWgmma_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execWgmma_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execTc_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execTc_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execTc_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execTc_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execTc_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · exact execTc_status_ne_exited_ext hws hwp (t, th') hmem_ths
    · obtain ⟨_, hwp⟩ := except_if_throw_ok_ext hwp
      obtain ⟨_, hwp⟩ := except_if_throw_ok_ext hwp
      obtain ⟨res, hpc, hwp⟩ := except_bind_ok_ext hwp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hwp
      rcases hwp with ⟨rfl, _⟩
      obtain ⟨⟨t1, th1⟩, hmem1, heq1⟩ := List.mem_map.mp hmem_ths
      injection heq1 with _ hth_eq; rw [← hth_eq]
      exact performCollective_status_ne_exited_ext hws hpc (t1, th1) hmem1

/-- CTA-level preservation of `FrameMemAll`, `inflight`, warp-lockstep `phase`, `noExit`, and
`ContExt` under every `SCTAStep` constructor. -/
theorem sctaStep_preserves_ext {n : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {Kw : Nat → Nat} {ss : Nat → Nat → Nat} {sp : Nat → Nat → Val 𝕜 → Prop}
    {s s' : SCTAConfig 𝕜 n}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (hstep : SCTAStep L s s')
    (phase : Fin n → Nat)
    (hmem : FrameMemAll M₀ AW s.sh.global)
    (hinf : ∀ x ∈ s.sh.inflight, AsyncOpAllowed AW AR ad x)
    (hlock : ∀ i j : Fin n, i.val / 32 = j.val / 32 →
      (phase i < Kw (i.val / 32) ∨ phase j < Kw (j.val / 32)) → phase i = phase j)
    (hnoex : ∀ i : Fin n, (s.threads i).th.status = .exited → Kw (i.val / 32) ≤ phase i)
    (hth : ∀ i : Fin n, (s.threads i).th.status ≠ .exited →
      ContExt L M₀ i.val AW AR ad (Kw (i.val / 32)) (ss (i.val / 32)) (sp (i.val / 32))
        (phase i) (s.threads i).cont (s.threads i).th.regs) :
    ∃ phase' : Fin n → Nat,
      FrameMemAll M₀ AW s'.sh.global ∧
      (∀ x ∈ s'.sh.inflight, AsyncOpAllowed AW AR ad x) ∧
      (∀ i j : Fin n, i.val / 32 = j.val / 32 →
        (phase' i < Kw (i.val / 32) ∨ phase' j < Kw (j.val / 32)) → phase' i = phase' j) ∧
      (∀ i : Fin n, (s'.threads i).th.status = .exited → Kw (i.val / 32) ≤ phase' i) ∧
      (∀ i : Fin n, (s'.threads i).th.status ≠ .exited →
        ContExt L M₀ i.val AW AR ad (Kw (i.val / 32)) (ss (i.val / 32)) (sp (i.val / 32))
          (phase' i) (s'.threads i).cont (s'.threads i).th.regs) := by
  cases hstep with
  | @thread i th' sh' hstep =>
    have hne : (s.threads i).th.status ≠ .exited := by
      unfold SCTAConfig.step? at hstep; split_ifs at hstep with hrun; rw [hrun]; decide
    have hci := hth i hne
    unfold SCTAConfig.step? at hstep
    split_ifs at hstep with hrun
    unfold sexec at hstep
    cases hc : (s.threads i).cont with
    | nil => rw [hc] at hstep; cases hstep
    | cons st k =>
      rw [hc] at hstep hci
      obtain ⟨P, Q, hP, hst, hk⟩ := hci
      cases st with
      | skip =>
        simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
        · intro j hj; by_cases hji : j = i
          · subst hji; simp only [upd, ↓reduceIte] at hj; exact hnoex j hj
          · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
        · intro j hj; by_cases hji : j = i
          · subst hji; simp only [upd, ↓reduceIte]; exact hk _ _ (hst.inv_skip _ _ hP)
          · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
      | seq s1 s2 =>
        simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        obtain ⟨M, hs1, hs2⟩ := hst.inv_seq
        refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
        · intro j hj; by_cases hji : j = i
          · subst hji; simp only [upd, ↓reduceIte] at hj; exact hnoex j hj
          · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
        · intro j hj; by_cases hji : j = i
          · subst hji; simp only [upd, ↓reduceIte]
            exact ⟨P, M, hP, hs1, fun φ' rf' hm => ⟨M, Q, hm, hs2, hk⟩⟩
          · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
      | ite c s1 s2 =>
        simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        obtain ⟨ht, hf⟩ := hst.inv_ite _ _ hP
        refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
        · intro j hj; by_cases hji : j = i
          · subst hji; simp only [upd, ↓reduceIte] at hj; exact hnoex j hj
          · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
        · intro j hj; by_cases hji : j = i
          · subst hji; simp only [upd, ↓reduceIte]
            cases hch : c.holds (s.threads j).th.regs with
            | true =>
              simp only [hch, ↓reduceIte]
              obtain ⟨P', hP', hs1⟩ := ht hch
              exact ⟨P', Q, hP', hs1, hk⟩
            | false =>
              simp only [hch, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨P', hP', hs2⟩ := hf hch
              exact ⟨P', Q, hP', hs2, hk⟩
          · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
      | doWhile b c =>
        simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        obtain ⟨I, I', hI, hb, hloop, hexit⟩ := hst.inv_doWhile _ _ hP
        refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
        · intro j hj; by_cases hji : j = i
          · subst hji; simp only [upd, ↓reduceIte] at hj; exact hnoex j hj
          · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
        · intro j hj; by_cases hji : j = i
          · subst hji; simp only [upd, ↓reduceIte]
            refine ⟨I, I', hI, hb, fun φ' rf' hi' => ?_⟩
            -- Remaining continuation is `Stmt.ite c (.doWhile b c) .skip :: k`!
            have hite : SafeStmtExt L M₀ j.val AW AR ad (Kw (j.val / 32)) (ss (j.val / 32)) (sp (j.val / 32))
                I' (.ite c (.doWhile b c) .skip) Q :=
              .ite hb.regInv_post
                (.doWhile
                  (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hb.regInv_post φ rf rf' hag h1,
                    by
                      have hpred : rf'.get c.pred = rf.get c.pred := hag .pred c.pred fun hmem_ad => by
                        have := hb32 (.pred, c.pred.idx) hmem_ad; cases this
                      unfold Guard.holds at h2 ⊢; rw [hpred]; exact h2⟩)
                  hb.regInv_pre hb.regInv_post hst.regInv_post
                  (fun φ rf ⟨h1, h2⟩ => hloop φ rf h1 h2) hb hloop hexit)
                (.conseq
                  (fun φ rf rf' hag ⟨h1, h2⟩ => ⟨hb.regInv_post φ rf rf' hag h1,
                    by
                      have hpred : rf'.get c.pred = rf.get c.pred := hag .pred c.pred fun hmem_ad => by
                        have := hb32 (.pred, c.pred.idx) hmem_ad; cases this
                      unfold Guard.holds at h2 ⊢; rw [hpred]; exact h2⟩)
                  hst.regInv_post (fun φ rf ⟨h1, h2⟩ => hexit φ rf h1 h2) (.skip hst.regInv_post) (fun _ _ h => h))
            exact ⟨I', Q, hi', hite, hk⟩
          · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
      | instr g =>
        dsimp only at hstep
        split at hstep
        · cases hstep
        · cases hex : execG L i.val g (s.threads i).th s.sh with
          | block | wrong _ => rw [hex] at hstep; cases hstep
          | next th1 sh1 =>
            rw [hex] at hstep; simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            rcases hst.inv_instr hP with
              ⟨_, hstep_ok⟩ | ⟨hcol, _, hgd_ok, _, _⟩ | ⟨d, pr, a, b, c, mk, hg, hsh, _, _, _⟩
            · obtain ⟨hmem', hinf', hexit, hq⟩ := hstep_ok (s.threads i).th th1 s.sh sh1 rfl hne hmem hinf hex
              refine ⟨phase, hmem', hinf', hlock, ?_, ?_⟩
              · intro j hj; by_cases hji : j = i
                · subst hji; simp only [upd, ↓reduceIte] at hj; exact hexit hj
                · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
              · intro j hj; by_cases hji : j = i
                · subst hji; simp only [upd, ↓reduceIte] at hj ⊢; exact hk _ _ (hq hj)
                · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
            · -- Collective in single-thread `execG`: can ONLY return `.next` when `g.guard = some gd` and false!
              rcases execG_next_cases_ext hex with ⟨_, th2, hex', _, _⟩ | ⟨gd, hgn, _, rfl, rfl⟩
              · exact False.elim (exec_collective_ne_next_ext hcol hex')
              · have hq' := hgd_ok (by simp [hgn])
                refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
                · intro j hj; by_cases hji : j = i
                  · subst hji; simp only [upd, ↓reduceIte] at hj; exact hnoex j hj
                  · simp only [upd, hji, ↓reduceIte] at hj; exact hnoex j hj
                · intro j hj; by_cases hji : j = i
                  · subst hji; simp only [upd, ↓reduceIte]; exact hk _ _ hq'
                  · simp only [upd, hji, ↓reduceIte] at hj ⊢; exact hth j hj
            · -- Unguarded `.shfl .idx` NEVER returns `.next` in `execG`!
              exfalso
              rcases execG_next_cases_ext hex with ⟨_, th2, hex', _, _⟩ | ⟨_, hgn, _, _, _⟩
              · exact exec_collective_ne_next_ext (by rw [hsh]; rfl) hex'
              · rw [hg] at hgn; cases hgn
  | barFire _ =>
    refine ⟨phase, hmem, hinf, hlock, ?_, ?_⟩
    · intro j hj
      simp only [SCTAConfig.releaseBar, SCTAConfig.setStatus] at hj
      split_ifs at hj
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
      performAsync_frameAll (sh := { s.sh with inflight := s.sh.inflight.eraseIdx j }) hop hmem hinf_er hperf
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
    -- Leader `t₀` must be waiting at some collective `w₀`.
    have ht0_wait : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      unfold group at hgrp
      cases hl0 : s.laneState t₀ with
      | absent | exited | busy => simp [hl0, pure, Except.pure] at hgrp
      | waiting w₀ => exact ⟨w₀, rfl⟩
    obtain ⟨w₀, hlt0⟩ := ht0_wait
    -- Helper extracting waiting lane's continuation & `SafeStmtExt`.
    have hlane_base : ∀ (t : Nat) (w : Waiting 𝕜), s.laneState t = .waiting w →
        ∃ (ht : t < n) (g : GInstr) (k : List Stmt) (P Q : Nat → RegFile 𝕜 → Prop),
          (s.threads ⟨t, ht⟩).th = w.th ∧
          (s.threads ⟨t, ht⟩).th.status ≠ .exited ∧
          (s.threads ⟨t, ht⟩).cont = .instr g :: k ∧
          g.instr = w.instr ∧ g.site = w.inst ∧ g.instr.collective?.isSome = true ∧
          P (phase ⟨t, ht⟩) w.th.regs ∧
          SafeStmtExt L M₀ t AW AR ad (Kw (t / 32)) (ss (t / 32)) (sp (t / 32)) P (.instr g) Q ∧
          (∀ φ' rf', Q φ' rf' →
            ContExt L M₀ t AW AR ad (Kw (t / 32)) (ss (t / 32)) (sp (t / 32)) φ' k rf') := by
      intro t w hls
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
          have hci := hth ⟨t, hlt⟩ hne
          rw [hc] at hci
          obtain ⟨P, Q, hP, hst, hk⟩ := hci
          exact ⟨hlt, g, k, P, Q, congrArg Waiting.th hw, hne, hc,
            congrArg Waiting.instr hw, congrArg Waiting.inst hw, hg.2.1,
            (congrArg (fun th => P (phase ⟨t, hlt⟩) th.regs) (congrArg Waiting.th hw)).mp hP, hst, hk⟩
        | _ => cases hls
    -- Split on whether warp `t₀ / 32` is executing a tracked prefix `.shfl .idx` (`phase < Kw` AND leader is `.shfl .idx`)!
    by_cases hshfl_step : (∃ i₀ : Fin n, i₀.val / 32 = t₀ / 32 ∧ phase i₀ < Kw (t₀ / 32)) ∧
        (∃ d0 pr0 a0 b0 c0 mk0, w₀.instr = .shfl .idx d0 pr0 a0 b0 c0 mk0)
    · -- Case 1: Lockstep prefix `.shfl .idx` in warp `t₀ / 32` (`φ → φ + 1`)!
      obtain ⟨⟨i₀, hi₀w, hφlt⟩, ⟨d0, pr0, a0, b0, c0, mk0, hw0_sh⟩⟩ := hshfl_step
      set φ := phase i₀
      have hall_phase : ∀ j : Fin n, j.val / 32 = t₀ / 32 → phase j = φ := fun j hjw =>
        hlock j i₀ (hjw.trans hi₀w.symm) (Or.inr (hi₀w ▸ hφlt))
      have hall_noex : ∀ j : Fin n, j.val / 32 = t₀ / 32 → (s.threads j).th.status ≠ .exited :=
        fun j hjw hex => absurd (hall_phase j hjw ▸ hφlt) (Nat.not_lt.mpr (hjw ▸ hnoex j hex))
      have hcol0 : w₀.instr.collective? = some false := by rw [hw0_sh]; rfl
      have hpairs_ws := group_mem_sync_pairs hgrp hlt0 hcol0
      -- Every lane `(t, w)` in warp `t₀ / 32` waiting at `.shfl .idx` MUST be in `SafeStmtExt.shfl`!
      have hlane_shfl : ∀ (t : Nat) (w : Waiting 𝕜), s.laneState t = .waiting w → t / 32 = t₀ / 32 →
          (∃ d pr a b c mk, w.instr = .shfl .idx d pr a b c mk) →
          ∃ (ht : t < n) (g : GInstr) (k : List Stmt) (P Q : Nat → RegFile 𝕜 → Prop)
            (d : Reg B32) (pr : Option (Reg .pred)) (a b c mask : Operand B32),
            (s.threads ⟨t, ht⟩).th = w.th ∧
            (s.threads ⟨t, ht⟩).th.status ≠ .exited ∧
            (s.threads ⟨t, ht⟩).cont = .instr g :: k ∧
            g.instr = w.instr ∧
            g.instr = .shfl .idx d pr a b c mask ∧
            (∀ mv, (w.th.int? mask).map Int.toNat = some mv → ∀ l < 32, mv.testBit l = true) ∧
            sp (t₀ / 32) φ (w.th.eval a) ∧
            (∀ rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = w.th.regs.get r) →
              sp (t₀ / 32) φ (rf'.get d) → Q (φ + 1) rf') ∧
            (∀ φ' rf', Q φ' rf' →
              ContExt L M₀ t AW AR ad (Kw (t / 32)) (ss (t / 32)) (sp (t / 32)) φ' k rf') := by
        intro t w hls htw ⟨d', pr', a', b', c', mk', hwsh⟩
        obtain ⟨ht, g, k, P, Q, hth_w, hne, hc, hgi, _, hcol, hP, hst, hk⟩ := hlane_base t w hls
        have hph : phase ⟨t, ht⟩ = φ := hall_phase ⟨t, ht⟩ htw
        rw [hph] at hP
        rcases hst.inv_instr hP with
          ⟨hnc, _⟩ | ⟨_, hno, _, _, _⟩ | ⟨d, pr, a, b, c, mask, _, hsh, _, _, hsend, hrecv⟩
        · rw [hnc] at hcol; cases hcol
        · exfalso; exact (hno (htw ▸ hφlt)).1 d' pr' a' b' c' mk' (hgi.trans hwsh)
        · obtain ⟨hmk, hsp⟩ := hsend w.th rfl
          rw [htw] at hsp
          exact ⟨ht, g, k, P, Q, d, pr, a, b, c, mask, hth_w, hne, hc, hgi, hsh, hmk, hsp,
            fun rf' hag hsp' => hrecv rf' hag (htw.symm ▸ hsp'), hk⟩
      obtain ⟨ht0, g0, k0, P0, Q0, d0', pr0', a0', b0', c0', mk0', _, _, _, hgi0, hsh0, hmk0, _, _, _⟩ :=
        hlane_shfl t₀ w₀ hlt0 rfl ⟨d0, pr0, a0, b0, c0, mk0, hw0_sh⟩
      have hw0_sh' : w₀.instr = .shfl .idx d0' pr0' a0' b0' c0' mk0' := hgi0 ▸ hsh0
      have hw0_mask : ∃ m, w₀.mask = some m ∧ ∀ l < 32, m.testBit l = true := by
        unfold group at hgrp; rw [hlt0] at hgrp; dsimp only at hgrp; rw [hcol0] at hgrp
        cases hm : w₀.mask with
        | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hgrp
        | some m => refine ⟨m, rfl, hmk0 m (by simpa [Waiting.mask, hw0_sh'] using hm)⟩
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
            cases hc_l : (s.threads ⟨t₀ / 32 * 32 + l, hlt_n⟩).cont with
            | nil =>
              rw [hc_l] at hci_l; simp only [ContExt] at hci_l
              have : Kw (t₀ / 32) ≤ φ := by simpa [hw_l] using hci_l
              omega
            | cons _ _ => simp [hc_l] at hex_emp
        · cases hc_l : (s.threads ⟨t₀ / 32 * 32 + l, hlt_n⟩).cont with
          | nil => rw [hc_l] at heq; cases heq
          | cons st_l _ => rw [hc_l] at heq; cases st_l <;> (try cases heq); dsimp only at heq; split_ifs at heq
      have hall_in_ws := group_shfl_fullMask hgrp hlt0 hw0_sh' hm0 hfull hnoex_ls
      have hws_is_shfl : ∀ p ∈ ws, ∃ d pr a b c mk, p.2.instr = .shfl .idx d pr a b c mk := by
        intro p hp
        have hpairs := hpairs_ws p hp
        rw [hw0_sh] at hpairs
        cases hi : p.2.instr with
        | shfl mode d pr a b c mk =>
          rw [hi] at hpairs; simp only [Instr.pairs] at hpairs
          have hm : mode = .idx := beq_iff_eq.mp hpairs
          subst hm; exact ⟨d, pr, a, b, c, mk, rfl⟩
        | _ => rw [hi] at hpairs; simp [Instr.pairs] at hpairs
      cases hhd : ws.head? with
      | none =>
        have hnil : ws = [] := List.head?_eq_none_iff.mp hhd
        obtain ⟨w, hw⟩ := hall_in_ws 0 (by decide)
        rw [hnil] at hw; cases hw
      | some p1 =>
        rcases p1 with ⟨t1, w1⟩
        have hp1_mem : (t1, w1) ∈ ws := List.mem_of_head? hhd
        obtain ⟨d1, pr1, a1, b1, c1, mk1, hw1_sh⟩ := hws_is_shfl (t1, w1) hp1_mem
        obtain ⟨hgl, hinf_eq, hall_ths, hreg_sh⟩ := execWarp_shfl_frame hhd hw1_sh hwp
        let phase' : Fin n → Nat := fun j => if j.val / 32 = t₀ / 32 then φ + 1 else phase j
        refine ⟨phase', hgl ▸ hmem, hinf_eq ▸ hinf, ?_, ?_, ?_⟩
        · intro i j hij hlt_or
          dsimp only [phase'] at hlt_or ⊢
          by_cases hw : i.val / 32 = t₀ / 32
          · have hjw : j.val / 32 = t₀ / 32 := hij.symm.trans hw
            simp [hw, hjw]
          · have hjw : j.val / 32 ≠ t₀ / 32 := fun h => hw (hij.trans h)
            simp only [hw, hjw, ↓reduceIte] at hlt_or ⊢
            exact hlock i j hij hlt_or
        · intro j hj
          dsimp only [phase']
          by_cases hjw : j.val / 32 = t₀ / 32
          · obtain ⟨w, hw⟩ := hall_in_ws (j.val % 32) (Nat.mod_lt _ (by decide))
            have hjeq : t₀ / 32 * 32 + j.val % 32 = j.val := by omega
            rw [hjeq] at hw
            obtain ⟨th', hl⟩ := hall_ths (j.val, w) hw
            simp only [hl] at hj
            obtain ⟨w', hw', hst', _, _⟩ := hreg_sh j.val th' hl
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hth_eq', hne', _, _, _, _, _, _, _⟩ :=
              hlane_shfl j.val w' (hwait _ hw') (hsame _ hw') (hws_is_shfl _ hw')
            have hst_ex : w'.th.status = .exited := hst'.symm.trans hj
            rw [← hth_eq'] at hst_ex
            exact absurd hst_ex hne'
          · have hnone : ths.lookup j.val = none := by
              cases hl : ths.lookup j.val with
              | none => rfl
              | some th' =>
                obtain ⟨w, hw, _, _, _⟩ := hreg_sh j.val th' hl
                exact absurd (hsame (j.val, w) hw) hjw
            simp only [hnone, hjw, ↓reduceIte] at hj ⊢
            exact hnoex j hj
        · intro j hj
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
              hlane_shfl j.val w' (hwait _ hw') (hsame _ hw') (hws_is_shfl _ hw')
            have hfin : (⟨j.val, htj⟩ : Fin n) = j := Fin.ext rfl
            rw [hfin] at hcj
            rw [hcj]; dsimp only [List.tail_cons, Thread.next]
            have hwj_sh : w'.instr = .shfl .idx dj prj aj bj cj maskj := hgij ▸ hshj
            obtain ⟨t', w'', m', d', p', a', b', c', mk', htw'', hw''_sh, hget_d⟩ :=
              hsh_val .idx dj prj aj bj cj maskj hwj_sh
            obtain ⟨_, _, _, _, _, d2, pr2, a2, b2, c2, mask2, _, _, _, hgi2, hsh2, _, hsp2, _, _⟩ :=
              hlane_shfl t' w'' (hwait _ htw'') (hsame _ htw'') (hws_is_shfl _ htw'')
            have ha_eq : a' = a2 := by
              have h1 := hgi2 ▸ hsh2
              rw [hw''_sh] at h1
              injection h1
            have hsp_d : sp (t₀ / 32) φ (th'.regs.get dj) := by
              rw [hget_d, ha_eq]; exact hsp2
            rw [← hjw]
            exact hkj (φ + 1) th'.regs (hrecvj th'.regs (hgij ▸ hagree) hsp_d)
          · have hnone : ths.lookup j.val = none := by
              cases hl : ths.lookup j.val with
              | none => rfl
              | some th' =>
                obtain ⟨w, hw, _, _, _⟩ := hreg_sh j.val th' hl
                exact absurd (hsame (j.val, w) hw) hjw
            simp only [hnone, hjw, ↓reduceIte] at hj ⊢
            exact hth j hj
    · -- Case 2: Non-shfl-prefix warp collective (either `K ≤ phase` for warp `t₀/32`, OR leader `w₀` is NOT `.shfl .idx`)!
      -- Every `(t, w) ∈ ws` MUST be in `SafeStmtExt.col` (NOT `.shfl`), preserving `phase`!
      have hlane_col : ∀ p ∈ ws,
          ∃ (ht : p.1 < n) (g : GInstr) (k : List Stmt) (P Q : Nat → RegFile 𝕜 → Prop),
            (s.threads ⟨p.1, ht⟩).th = p.2.th ∧
            (s.threads ⟨p.1, ht⟩).th.status ≠ .exited ∧
            (s.threads ⟨p.1, ht⟩).cont = .instr g :: k ∧
            g.instr = p.2.instr ∧
            (∀ rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ g.instr.dsts → rf'.get r = p.2.th.regs.get r) →
              Q (phase ⟨p.1, ht⟩) rf') ∧
            (match p.2.instr with
             | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
             | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
             | _ => True) ∧
            (∀ φ' rf', Q φ' rf' →
              ContExt L M₀ p.1 AW AR ad (Kw (p.1 / 32)) (ss (p.1 / 32)) (sp (p.1 / 32)) φ' k rf') := by
        intro p hp
        obtain ⟨ht, g, k, P, Q, hth_w, hne, hc, hgi, hsi, hcol, hP, hst, hk⟩ := hlane_base p.1 p.2 (hwait p hp)
        rcases hst.inv_instr hP with
          ⟨hnc, _⟩ | ⟨_, _, _, hreg, hasync⟩ | ⟨d, pr, a, b, c, mk, _, hsh, hφlt, hsite, _, _⟩
        · rw [hnc] at hcol; cases hcol
        · exact ⟨ht, g, k, P, Q, hth_w, hne, hc, hgi, hreg, hgi ▸ hasync, hk⟩
        · -- Contradiction: `p` is in `.shfl` with `phase p < Kw`, so warp `t₀/32` has `phase < Kw`,
          -- AND we show leader `w₀` must also be `.shfl .idx`, contradicting `hshfl_step`!
          exfalso
          have hpw : p.1 / 32 = t₀ / 32 := hsame p hp
          have hpre_w : ∃ i₀ : Fin n, i₀.val / 32 = t₀ / 32 ∧ phase i₀ < Kw (t₀ / 32) :=
            ⟨⟨p.1, ht⟩, hpw, hpw ▸ hφlt⟩
          have hnot_sh0 : ∀ d0 pr0 a0 b0 c0 mk0, w₀.instr ≠ .shfl .idx d0 pr0 a0 b0 c0 mk0 :=
            fun d0 pr0 a0 b0 c0 mk0 heq => hshfl_step ⟨hpre_w, d0, pr0, a0, b0, c0, mk0, heq⟩
          obtain ⟨ht0, g0, _, _, _, _, _, _, hgi0, hsi0, hcol0, hP0, hst0, _⟩ := hlane_base t₀ w₀ hlt0
          have hph0 : phase ⟨t₀, ht0⟩ = phase ⟨p.1, ht⟩ :=
            hlock ⟨t₀, ht0⟩ ⟨p.1, ht⟩ hpw.symm (Or.inr hφlt)
          cases hc0 : w₀.instr.collective? with
          | none => rw [← hgi0] at hc0; rw [hc0] at hcol0; cases hcol0
          | some aligned =>
            cases aligned with
            | false =>
              have hpairs := group_mem_sync_pairs hgrp hlt0 hc0 p hp
              have hpi : p.2.instr = .shfl .idx d pr a b c mk := hgi ▸ hsh
              rw [hpi] at hpairs
              cases hw0 : w₀.instr with
              | shfl mode0 d0 pr0 a0 b0 c0 mk0 =>
                rw [hw0] at hpairs; simp only [Instr.pairs] at hpairs
                have hm : ShflMode.idx = mode0 := beq_iff_eq.mp hpairs
                subst hm; exact hnot_sh0 d0 pr0 a0 b0 c0 mk0 hw0
              | _ => rw [hw0] at hpairs; simp [Instr.pairs] at hpairs
            | true =>
              have hinst_eq := group_mem_aligned_inst hgrp hlt0 hc0 p hp
              rcases hst0.inv_instr hP0 with
                ⟨hnc0, _⟩ | ⟨_, hno0, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hsh0, _, _, _, _⟩
              · rw [hnc0] at hcol0; cases hcol0
              · have hne_site := (hno0 (by rw [hph0, ← hpw]; exact hφlt)).2 (hgi0.symm ▸ hc0)
                have hsite_eq : g0.site = ss (t₀ / 32) (phase ⟨t₀, ht0⟩) := by
                  rw [hsi0, ← hinst_eq, ← hsi, hsite, hph0, hpw]
                exact hne_site hsite_eq
              · exact hnot_sh0 _ _ _ _ _ _ (hgi0 ▸ hsh0)
      have hasync : ∀ p ∈ ws, match p.2.instr with
          | .tcLd _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
          | .wgmma _ _ ds .. => ∀ r ∈ ds, (B32, r.idx) ∈ ad
          | _ => True := fun p hp => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hasync_p, _⟩ := hlane_col p hp
        exact hasync_p
      obtain ⟨hgl, hinf', hreg⟩ := execWarp_frame hinf hasync hwp
      -- `execWarp` never sets `th'.status = .exited` when every lane in `ws` has `w.th.status ≠ .exited`.
      have hws_ne_ex : ∀ p ∈ ws, p.2.th.status ≠ .exited := fun p hp => by
        obtain ⟨_, _, _, _, _, hth_w, hne, _⟩ := hlane_col p hp
        exact hth_w ▸ hne
      have hst_ne_ex : ∀ t th', ths.lookup t = some th' → th'.status ≠ .exited :=
        execWarp_status_ne_exited_ext hws_ne_ex hwp
      refine ⟨phase, hgl ▸ hmem, hinf', hlock, ?_, ?_⟩
      · intro i hi
        simp only at hi
        cases hl : ths.lookup i.val with
        | none => rw [hl] at hi; exact hnoex i hi
        | some th' => rw [hl] at hi; exact absurd hi (hst_ne_ex i.val th' hl)
      · intro i hi
        simp only at hi ⊢
        cases hl : ths.lookup i.val with
        | none => rw [hl] at hi; dsimp only at hi ⊢; exact hth i hi
        | some th' =>
          rw [hl] at hi; dsimp only at hi ⊢
          obtain ⟨w, hw, hagree⟩ := hreg i.val th' hl
          obtain ⟨ht, g, k, P, Q, _, _, hc, hgi, hQ, _, hk⟩ := hlane_col (i.val, w) hw
          have hfin : (⟨i.val, ht⟩ : Fin n) = i := Fin.ext rfl
          rw [hfin] at hc hQ
          rw [hc]; dsimp only [List.tail_cons]
          exact hk (phase i) th'.regs (hQ th'.regs (hgi ▸ hagree))
  | @pairEarly t₀ ws sh' hgrp hpe =>
    have hwait := group_mem_waiting hgrp
    have hsame := group_mem_sameWarp hgrp
    obtain ⟨hgl, hinf'⟩ := pairEarly_frame hpe
    -- `pairEarly` requires `pairAt ws = true`, so its head is `tcAlloc`/`tcDealloc`/`tcRelinquish`,
    -- which is `.aligned` (`collective? = some true`)! Every `p ∈ ws` shares `p.2.inst = w₀.inst`,
    -- hence is in `SafeStmtExt.col`, preserving `phase` and `status`!
    have ht0_wait : ∃ w₀, s.laneState t₀ = .waiting w₀ := by
      unfold group at hgrp
      cases hl0 : s.laneState t₀ with
      | absent | exited | busy => simp [hl0, pure, Except.pure] at hgrp
      | waiting w₀ => exact ⟨w₀, rfl⟩
    obtain ⟨w₀, hlt0⟩ := ht0_wait
    refine ⟨phase, hgl ▸ hmem, hinf' ▸ hinf, hlock, ?_, ?_⟩
    · intro i hi
      simp only at hi
      by_cases hany : ws.any (·.1 = i.val)
      · simp only [hany, ↓reduceIte] at hi
        exact hnoex i hi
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
            injection hls with hw
            have hfin : (⟨i.val, hlt⟩ : Fin n) = i := Fin.ext rfl
            rw [hfin] at hc hg
            have hne : (s.threads i).th.status ≠ .exited := by rw [hg.1]; decide
            have hci := hth i hne
            rw [hc] at hci
            obtain ⟨P, Q, hP, hst, hk⟩ := hci
            rcases hst.inv_instr hP with
              ⟨hnc, _⟩ | ⟨_, _, _, hreg, _⟩ | ⟨_, _, _, _, _, _, _, hsh, hφlt_i, hsite, _, _⟩
            · rw [hnc] at hg; cases hg.2.1
            · dsimp only [List.tail_cons, Thread.next]
              exact hk (phase i) (s.threads i).th.regs (hreg _ fun _ _ _ => rfl)
            · -- Impossible: `pairEarly` has `pairAt ws = true` so `ws.head?` is `tcAlloc`/`tcDealloc`/`tcRelinquish` (`.aligned`),
              -- whereas `g.instr` is `.shfl .idx` (`.sync`), contradicting `group_mem_aligned_inst` / `group_mem_sync_pairs`!
              exfalso
              unfold Semantics.pairEarly at hpe
              cases hhd : ws.head? with
              | none => simp [hhd] at hpe
              | some p0 =>
                rw [hhd] at hpe
                simp only [bind, Option.bind_eq_some_iff, _root_.guard, Option.pure_def] at hpe
                rcases hpe with ⟨_, hpa, _⟩
                have hpat : Semantics.pairAt ws = true := by
                  cases hpa_b : Semantics.pairAt ws with | true => rfl | false => simp [hpa_b] at hpa
                unfold Semantics.pairAt at hpat; rw [hhd] at hpat
                have hp0_col : p0.2.instr.collective? = some true := by
                  cases h0i : p0.2.instr <;> simp [h0i, Instr.collective?] at hpat ⊢
                have hp0_mem := List.mem_of_head? hhd
                -- Leader `w₀` must have `collective? = some true` (since if `some false`, `p0.2.instr.pairs w₀.instr` fails for `.aligned`!)
                cases hc0 : w₀.instr.collective? with
                | none =>
                  unfold group at hgrp; rw [hlt0] at hgrp; dsimp only at hgrp; rw [hc0] at hgrp; simp [pure, Except.pure] at hgrp
                | some aligned =>
                  cases aligned with
                  | false =>
                    have hpairs := group_mem_sync_pairs hgrp hlt0 hc0 p0 hp0_mem
                    cases h0i : p0.2.instr <;> simp [h0i, Instr.collective?] at hp0_col <;> simp [h0i, Instr.pairs] at hpairs
                  | true =>
                    have hinst := group_mem_aligned_inst hgrp hlt0 hc0 p hpmem
                    have hls0 := hlt0
                    simp only [SCTAConfig.laneState] at hls0
                    split_ifs at hls0 with hlt0_n _
                    cases hc_0 : (s.threads ⟨t₀, hlt0_n⟩).cont with
                    | nil => rw [hc_0] at hls0; cases hls0
                    | cons st0 _ =>
                      rw [hc_0] at hls0
                      cases st0 with
                      | instr g0 =>
                        dsimp only at hls0; split_ifs at hls0 with hg0
                        injection hls0 with hw0
                        have hne0 : (s.threads ⟨t₀, hlt0_n⟩).th.status ≠ .exited := by rw [hg0.1]; decide
                        have hci0 := hth ⟨t₀, hlt0_n⟩ hne0
                        rw [hc_0] at hci0
                        obtain ⟨P0, Q0, hP0, hst0, _⟩ := hci0
                        have hph_eq : phase ⟨t₀, hlt0_n⟩ = phase i :=
                          hlock ⟨t₀, hlt0_n⟩ i (hpeq ▸ (hsame p hpmem).symm) (Or.inr hφlt_i)
                        rcases hst0.inv_instr hP0 with
                          ⟨hnc0, _⟩ | ⟨_, hno0, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hsh0, _, _, _, _⟩
                        · rw [hnc0] at hg0; cases hg0.2.1
                        · have hgw0 : g0.instr = w₀.instr := congrArg Waiting.instr hw0
                          have hsw0 : g0.site = w₀.inst := congrArg Waiting.inst hw0
                          have hsp_eq : g.site = p.2.inst := congrArg Waiting.inst hw
                          have htw_eq : (⟨t₀, hlt0_n⟩ : Fin n).val / 32 = i.val / 32 := by
                            dsimp only; rw [← hpeq]; exact (hsame p hpmem).symm
                          have hne_s := (hno0 (by rw [hph_eq, htw_eq]; exact hφlt_i)).2 (hgw0.symm ▸ hc0)
                          apply hne_s
                          rw [hsw0, ← hinst, ← hsp_eq, hsite, hph_eq, htw_eq]
                        · have hgw0 : g0.instr = w₀.instr := congrArg Waiting.instr hw0
                          rw [← hgw0, hsh0] at hc0; cases hc0
                      | _ => cases hls0
          | _ => cases hls
      · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        exact hth i hi

/-- Grid-level invariant for `SafeStmtExt` with per-CTA per-warp prefix `shfl.sync.idx` counts
`Kw : Fin m → Nat → Nat` and exact cell-width global frame `FrameMemAll`. -/
structure GridInvExt {m n : Nat} (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (AW AR : Addr → Width → Prop) (ad : List (Ty × Nat))
    (Kw : Fin m → Nat → Nat) (ss : Fin m → Nat → Nat → Nat)
    (sp : Fin m → Nat → Nat → Val 𝕜 → Prop)
    (phase : Fin m → Fin n → Nat) (g : SGridConfig 𝕜 m n) : Prop where
  mem : FrameMemAll M₀ AW g.global
  inflight : ∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR ad op
  lockstep : ∀ (c : Fin m) (i j : Fin n),
    i.val / 32 = j.val / 32 →
    (phase c i < Kw c (i.val / 32) ∨ phase c j < Kw c (j.val / 32)) →
    phase c i = phase c j
  noExit : ∀ (c : Fin m) (i : Fin n),
    ((g.ctas c).threads i).th.status = .exited → Kw c (i.val / 32) ≤ phase c i
  threads : ∀ (c : Fin m) (i : Fin n),
    ((g.ctas c).threads i).th.status ≠ .exited →
    ContExt (L.cta c.val) M₀ i.val AW AR ad
      (Kw c (i.val / 32)) (ss c (i.val / 32)) (sp c (i.val / 32))
      (phase c i) ((g.ctas c).threads i).cont ((g.ctas c).threads i).th.regs

/-- Grid-level concrete operational soundness for `SafeStmtExt` over `SGridStep*`. -/
theorem sgrid_ext_sound {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {Kw : Fin m → Nat → Nat} {ss : Fin m → Nat → Nat → Nat}
    {sp : Fin m → Nat → Nat → Val 𝕜 → Prop}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (hm8 : M₀.CellsLe8)
    (hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmtExt (L.cta c.val) M₀ i.val AW AR ad
        (Kw c (i.val / 32)) (ss c (i.val / 32)) (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => Kw c (i.val / 32) ≤ φ)) :
    ∀ g, Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g →
      ∃ phase, GridInvExt L M₀ AW AR ad Kw ss sp phase g := by
  intro g hreach
  induction hreach with
  | refl =>
    refine ⟨fun _ _ => 0, FrameMemAll.refl hm8,
      fun c op hop => by simp [SGridConfig.init, SCTAConfig.init, CTAConfig.init] at hop,
      fun _ _ _ _ _ => rfl,
      fun c i h => by simp [SGridConfig.init, SCTAConfig.init, CTAConfig.init] at h,
      fun c i _ => ?_⟩
    simp only [SGridConfig.init, SCTAConfig.init, ContExt]
    exact ⟨fun φ _ => φ = 0, fun φ _ => Kw c (i.val / 32) ≤ φ, rfl, hsafe c i, fun _ _ hge => hge⟩
  | @tail g1 _ _ hstep ih =>
    obtain ⟨phase, ih⟩ := ih
    cases hstep with
    | @cta c s' _ hscta =>
      obtain ⟨phase', hmem', hinf', hlock', hnoex', hth'⟩ :=
        sctaStep_preserves_ext hb32 hscta (phase c) ih.mem (ih.inflight c)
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

end ExtCore

/-! ## 4. Extended Binary-Trie Symbolic Executor (`fpExecStmtExt`) & Top-Level Soundness -/

section ExecExt

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Hint for tracking a read-only global load (`.ld .global` with 1 `varId` or `.ldv .global`
with `dsts.length` `varIds`) using fresh `Var.iter` slots. -/
structure FpRoLoadHint where
  site   : Nat
  varIds : List Nat
  deriving Repr

/-- Loop hint with optional `extraVars` for read-only global loads executed inside the loop body
whose loaded values depend on the loop iteration `k`, and optional `postModified` for registers
modified inside the loop whose post-exit values are needed after the loop terminates. -/
structure FpLoopHintExt where
  site         : Nat
  iterVar      : Nat
  extraVars    : List Nat := []
  invModified  : List (RegKey × SymTerm)
  postModified : List (RegKey × SymTerm) := []
  deriving Repr

/-- Proof obligation for a tracked full-mask (`0xFFFFFFFF`) warp-uniform `shfl.sync.idx`. -/
structure SymShflVC where
  site  : Nat
  phase : Nat
  pc    : List SymTerm
  src   : SymTerm
  deriving Repr

/-- Proof obligation for a global-writing loop under `fpExecStmtExt`. -/
inductive SymLoopVCExt where
  | mk (site : Nat) (iterVar : Nat) (extraVars : List Nat) (entryPc : List SymTerm)
       (entryRegs : FpTree) (invModified : List (RegKey × SymTerm))
       (bodyRegs : FpTree) (condTerm : SymTerm) (bodyExited : Bool)
       (bodyOps : List SymTmaOp) (bodyRoLoads : List SymRoLoad)
       (subLoops : List SymLoopVCExt)
  | mkPost (site : Nat) (iterVar : Nat) (extraVars : List Nat) (entryPc : List SymTerm)
       (entryRegs : FpTree) (invModified : List (RegKey × SymTerm))
       (bodyRegs : FpTree) (condTerm : SymTerm) (bodyExited : Bool)
       (bodyOps : List SymTmaOp) (bodyRoLoads : List SymRoLoad)
       (subLoops : List SymLoopVCExt)
       (postModified : List (RegKey × SymTerm))
  deriving Repr

structure FpExecOutExt where
  regs    : FpTree
  pc      : List SymTerm
  shflIdx : Nat
  exited  : Bool
  ops     : List SymTmaOp
  roLoads : List SymRoLoad
  shfls   : List SymShflVC
  loops   : List SymLoopVCExt
  deriving Repr

/-- Pure check that a non-global statement contains no `.ret`, no `.shfl .idx`, and no `.aligned`
collective colliding with `shflSites` (safe to execute at any prefix phase `φ < K`). -/
def stmtNoPrefixHazard (shflSites : List Nat) : Stmt → Bool
  | .skip => true
  | .seq s1 s2 => stmtNoPrefixHazard shflSites s1 && stmtNoPrefixHazard shflSites s2
  | .ite _ s1 s2 => stmtNoPrefixHazard shflSites s1 && stmtNoPrefixHazard shflSites s2
  | .doWhile b _ => stmtNoPrefixHazard shflSites b
  | .instr gi =>
    match gi.instr with
    | .ret => false
    | .shfl .idx .. => false
    | i => !(i.collective? == some true && shflSites.contains gi.site)

/-- Pure check that a `SymTerm` has none of the listed `Var.iter` variables. -/
def symTermNoIterVars (vs : List Nat) (t : SymTerm) : Bool :=
  vs.all fun v => !symTermHasVar (.iter v) t

/-- Pure check that an `FpTree` has none of the listed `Var.iter` variables. -/
def fpTreeNoIterVars (vs : List Nat) (r : FpTree) : Bool :=
  vs.all fun v => r.noVar (.iter v)

/-- Pure check for `shflSites[idx]? == some site`. -/
def shflSiteMatches (shflSites : List Nat) (idx site : Nat) : Bool :=
  match shflSites[idx]? with
  | some s => s == site
  | none => false

/-- Pure kernel-reducible binary-trie symbolic footprint executor supporting:
- static branch assumptions (`assumes`),
- read-only `.ld .global` / `.ldv .global` (and, when `paramBytes > 0`, `.ld .generic` / `.ldv .generic`) tracking (`roHints`),
- generic `.param` window loads (`paramBytes > 0`),
- generalized full-mask `shfl.sync.idx` tracking across `.ite`, `bar.sync`, `elect`, non-global loops (`shflSites`),
- global loops with per-iteration read-only load variables and optional post-exit register specs (`hints : List FpLoopHintExt`). -/
def fpExecStmtExtP (paramBytes : Nat) (ad : List (Ty × Nat)) (hints : List FpLoopHintExt)
    (assumes : List (SymTerm × Bool)) (roHints : List FpRoLoadHint)
    (shflSites : List Nat)
    (r : FpTree) (pc : List SymTerm) (shflIdx : Nat) : Stmt → Option FpExecOutExt
  | .skip =>
    some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
           ops := [], roLoads := [], shfls := [], loops := [] }
  | .seq s1 s2 => do
    let o1 ← fpExecStmtExtP paramBytes ad hints assumes roHints shflSites r pc shflIdx s1
    if o1.exited then some o1
    else do
      let o2 ← fpExecStmtExtP paramBytes ad hints assumes roHints shflSites o1.regs o1.pc o1.shflIdx s2
      some { regs := o2.regs, pc := o2.pc, shflIdx := o2.shflIdx, exited := o2.exited,
             ops := o1.ops ++ o2.ops, roLoads := o1.roLoads ++ o2.roLoads,
             shfls := o1.shfls ++ o2.shfls, loops := o1.loops ++ o2.loops }
  | .ite c s1 s2 =>
    let ct := r.guard c
    match lookupAssume assumes ct with
    | some true  => fpExecStmtExtP paramBytes ad hints assumes roHints shflSites r (ct :: pc) shflIdx s1
    | some false => fpExecStmtExtP paramBytes ad hints assumes roHints shflSites r (pureMk1 .pnot ct :: pc) shflIdx s2
    | none => do
      let o1 ← fpExecStmtExtP paramBytes ad hints assumes roHints shflSites r (ct :: pc) shflIdx s1
      let o2 ← fpExecStmtExtP paramBytes ad hints assumes roHints shflSites r (pureMk1 .pnot ct :: pc) shflIdx s2
      let ops := o1.ops ++ o2.ops
      let ros := o1.roLoads ++ o2.roLoads
      let shs := o1.shfls ++ o2.shfls
      let loops := o1.loops ++ o2.loops
      if o1.exited && o2.exited then
        some { regs := .empty, pc := pc, shflIdx := shflSites.length, exited := true,
               ops := ops, roLoads := ros, shfls := shs, loops := loops }
      else if o1.exited then
        some { regs := o2.regs, pc := o2.pc, shflIdx := o2.shflIdx, exited := false,
               ops := ops, roLoads := ros, shfls := shs, loops := loops }
      else if o2.exited then
        some { regs := o1.regs, pc := o1.pc, shflIdx := o1.shflIdx, exited := false,
               ops := ops, roLoads := ros, shfls := shs, loops := loops }
      else if o1.shflIdx != o2.shflIdx then none
      else
        let ks := stmtDsts s1 ++ stmtDsts s2
        let rM := if ks.length ≤ 32 then FpTree.mergeAt ad ks ct r o1.regs o2.regs
                  else FpTree.merge ct o1.regs o2.regs
        some { regs := rM, pc := pc, shflIdx := o1.shflIdx, exited := false,
               ops := ops, roLoads := ros, shfls := shs, loops := loops }
  | .instr gi =>
    if gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
       gi.instr.collective?.isNone then
      some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
             ops := [], roLoads := [], shfls := [], loops := [] }
    else
      let gPc := match gi.guard with | none => pc | some g => r.guard g :: pc
      match gi.instr with
      | .ret =>
        if shflIdx < shflSites.length then none
        else
          match gi.guard with
          | none =>
            some { regs := .empty, pc := pc, shflIdx := shflIdx, exited := true,
                   ops := [], roLoads := [], shfls := [], loops := [] }
          | some g =>
            some { regs := r, pc := pureMk1 .pnot (r.guard g) :: pc, shflIdx := shflIdx, exited := false,
                   ops := [], roLoads := [], shfls := [], loops := [] }
      | .shfl .idx d pr a _ _ mask =>
        if gi.guard.isNone && shflIdx < shflSites.length && shflSiteMatches shflSites shflIdx gi.site then
          match r.opnd mask with
          | .const m =>
            if m == 4294967295 then
              let src := r.opnd a
              let r1 := r.set ad B32 d.idx src
              let r2 := match pr with | none => r1 | some p => r1.havoc [(.pred, p.idx)]
              some { regs := r2, pc := pc, shflIdx := shflIdx + 1, exited := false,
                     ops := [], roLoads := [], shfls := [{ site := gi.site, phase := shflIdx, pc := pc, src := src }],
                     loops := [] }
            else none
          | _ => none
        else if shflIdx < shflSites.length then none
        else
          some { regs := r.havoc gi.instr.dsts, pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [], roLoads := [], shfls := [], loops := [] }
      | .ld .global t w dst a =>
        match roHints.find? (·.site == gi.site) with
        | some rh =>
          match rh.varIds with
          | [vid] =>
            let rTrue := r.set ad (.bits w) dst.idx (.var (.iter vid))
            let r' := match gi.guard with
              | none => rTrue
              | some g => FpTree.mergeAt ad [(.bits w, dst.idx)] (r.guard g) r rTrue r
            some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                   ops := [], roLoads := [SymRoLoad.mk gi.site gPc (r.addr a) t w [vid]],
                   shfls := [], loops := [] }
          | _ => none
        | none =>
          some { regs := r.havoc [(.bits w, dst.idx)], pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [], roLoads := [], shfls := [], loops := [] }
      | .ldv .global t w dsts a =>
        match roHints.find? (·.site == gi.site) with
        | some rh =>
          if rh.varIds.length == dsts.length then
            let rTrue := (dsts.zip rh.varIds).foldl (fun acc (d, vid) => acc.set ad (.bits w) d.idx (.var (.iter vid))) r
            let ds := dsts.map fun d => (.bits w, d.idx)
            let r' := match gi.guard with
              | none => rTrue
              | some g => FpTree.mergeAt ad ds (r.guard g) r rTrue r
            some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                   ops := [], roLoads := [SymRoLoad.mk gi.site gPc (r.addr a) t w rh.varIds],
                   shfls := [], loops := [] }
          else none
        | none =>
          some { regs := r.havoc (dsts.map fun d => (.bits w, d.idx)), pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [], roLoads := [], shfls := [], loops := [] }
      | .ld .generic t w dst a =>
        if paramBytes > 0 then
          match r.addr a with
          | .const off =>
            if decide (0 ≤ off) && decide (off.toNat + t.width.bytes ≤ paramBytes) then
              let rTrue := r.set ad (.bits w) dst.idx (pureParamValue t w (.const off) 0)
              let r' := match gi.guard with
                | none => rTrue
                | some g => FpTree.mergeAt ad [(.bits w, dst.idx)] (r.guard g) r rTrue r
              some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                     ops := [], roLoads := [], shfls := [], loops := [] }
            else
              some { regs := r.havoc [(.bits w, dst.idx)], pc := pc, shflIdx := shflIdx, exited := false,
                     ops := [], roLoads := [], shfls := [], loops := [] }
          | _ =>
            match roHints.find? (·.site == gi.site) with
            | some rh =>
              match rh.varIds with
              | [vid] =>
                let rTrue := r.set ad (.bits w) dst.idx (.var (.iter vid))
                let r' := match gi.guard with
                  | none => rTrue
                  | some g => FpTree.mergeAt ad [(.bits w, dst.idx)] (r.guard g) r rTrue r
                some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                       ops := [], roLoads := [SymRoLoad.mk gi.site gPc (r.addr a) t w [vid]],
                       shfls := [], loops := [] }
              | _ => none
            | none =>
              some { regs := r.havoc [(.bits w, dst.idx)], pc := pc, shflIdx := shflIdx, exited := false,
                     ops := [], roLoads := [], shfls := [], loops := [] }
        else
          some { regs := r.havoc [(.bits w, dst.idx)], pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [], roLoads := [], shfls := [], loops := [] }
      | .ldv .generic t w dsts a =>
        if paramBytes > 0 then
          match r.addr a with
          | .const off =>
            if decide (0 ≤ off) && decide (off.toNat + dsts.length * t.width.bytes ≤ paramBytes) then
              let rTrue := fpSetLdvParamT ad t w off 0 r dsts
              let ds := dsts.map fun d => (.bits w, d.idx)
              let r' := match gi.guard with
                | none => rTrue
                | some g => FpTree.mergeAt ad ds (r.guard g) r rTrue r
              some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                     ops := [], roLoads := [], shfls := [], loops := [] }
            else
              some { regs := r.havoc (dsts.map fun d => (.bits w, d.idx)), pc := pc, shflIdx := shflIdx, exited := false,
                     ops := [], roLoads := [], shfls := [], loops := [] }
          | _ =>
            match roHints.find? (·.site == gi.site) with
            | some rh =>
              if !dsts.isEmpty && rh.varIds.length == dsts.length then
                let rTrue := (dsts.zip rh.varIds).foldl (fun acc (d, vid) => acc.set ad (.bits w) d.idx (.var (.iter vid))) r
                let ds := dsts.map fun d => (.bits w, d.idx)
                let r' := match gi.guard with
                  | none => rTrue
                  | some g => FpTree.mergeAt ad ds (r.guard g) r rTrue r
                some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                       ops := [], roLoads := [SymRoLoad.mk gi.site gPc (r.addr a) t w rh.varIds],
                       shfls := [], loops := [] }
              else none
            | none =>
              some { regs := r.havoc (dsts.map fun d => (.bits w, d.idx)), pc := pc, shflIdx := shflIdx, exited := false,
                     ops := [], roLoads := [], shfls := [], loops := [] }
        else
          some { regs := r.havoc (dsts.map fun d => (.bits w, d.idx)), pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [], roLoads := [], shfls := [], loops := [] }
      | .tmaStore tm cs _ add =>
        some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
               ops := [.store gi.site gPc (r.opnd tm) (cs.map r.opnd) add],
               roLoads := [], shfls := [], loops := [] }
      | .tmaLoad _ tm cs _ _ _ gather4 =>
        some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
               ops := [.load gi.site gPc (r.opnd tm) (cs.map r.opnd) gather4],
               roLoads := [], shfls := [], loops := [] }
      | .bulkReduce _ t d _ sz =>
        match r.opnd sz with
        | .const sZ =>
          let cnt := (sZ % 2 ^ 32).toNat / t.width.bytes
          some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [.memStore gi.site gPc (r.addr d) t.width cnt],
                 roLoads := [], shfls := [], loops := [] }
        | _ => none
      | .st sp t _ a _ =>
        if sp == .global || sp == .generic then
          some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [.memStore gi.site gPc (r.addr a) t.width 1],
                 roLoads := [], shfls := [], loops := [] }
        else
          some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [], roLoads := [], shfls := [], loops := [] }
      | .stv sp t _ a vs =>
        if sp == .global || sp == .generic then
          some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [.memStore gi.site gPc (r.addr a) t.width vs.length],
                 roLoads := [], shfls := [], loops := [] }
        else
          some { regs := r, pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [], roLoads := [], shfls := [], loops := [] }
      | .atom sp _ t d a vs _ =>
        let r' := r.havoc (d.map fun x => (.bits t.width, x.idx))
        if sp == .global || sp == .generic then
          some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [.memStore gi.site gPc (r.addr a) t.width vs.length],
                 roLoads := [], shfls := [], loops := [] }
        else
          some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                 ops := [], roLoads := [], shfls := [], loops := [] }
      | i =>
        if isFootprintNonGlobal i then
          if i.collective?.isSome then
            if shflIdx < shflSites.length &&
               (i.collective? == some true && shflSiteMatches shflSites shflIdx gi.site) then none
            else
              some { regs := r.havoc i.dsts, pc := pc, shflIdx := shflIdx, exited := false,
                     ops := [], roLoads := [], shfls := [], loops := [] }
          else
            let rTrue := fpStepInstrT ad r i
            let r' := match gi.guard with
              | none => rTrue
              | some g => FpTree.mergeAt ad i.dsts (r.guard g) r rTrue r
            some { regs := r', pc := pc, shflIdx := shflIdx, exited := false,
                   ops := [], roLoads := [], shfls := [], loops := [] }
        else none
  | .doWhile body c =>
    if stmtIsFootprintNonGlobal body then
      if shflIdx < shflSites.length && !stmtNoPrefixHazard shflSites body then none
      else
        some { regs := r.havoc (stmtDsts body), pc := pc, shflIdx := shflIdx, exited := false,
               ops := [], roLoads := [], shfls := [], loops := [] }
    else do
      let site ← stmtFirstSite body
      let hint ← hints.find? (·.site == site)
      let allVars := hint.iterVar :: hint.extraVars
      let rBase := (r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)
      if !fpTreeNoIterVars allVars rBase then none
      else if !(pc.all (symTermNoIterVars allVars)) then none
      else if !(assumes.all fun p => symTermNoIterVars allVars p.1) then none
      else if !(hint.invModified.all fun p => symTermNoIterVars hint.extraVars p.2) then none
      else if !(hint.postModified.all fun p => symTermNoIterVars allVars p.2) then none
      else
        let rInv := rBase.setMany ad hint.invModified
        let oBody ← fpExecStmtExtP paramBytes ad hints assumes roHints shflSites rInv pc shflIdx body
        if oBody.shflIdx != shflIdx || !oBody.shfls.isEmpty then none
        else if !oBody.exited && !FpTree.checkBasePreserved rBase oBody.regs then none
        else if hint.postModified.isEmpty then
          let vc := SymLoopVCExt.mk site hint.iterVar hint.extraVars pc r hint.invModified
                      oBody.regs (oBody.regs.guard c) oBody.exited oBody.ops oBody.roLoads oBody.loops
          some { regs := rBase, pc := pc, shflIdx := shflIdx, exited := oBody.exited,
                 ops := [], roLoads := [], shfls := [], loops := [vc] }
        else
          let vc := SymLoopVCExt.mkPost site hint.iterVar hint.extraVars pc r hint.invModified
                      oBody.regs (oBody.regs.guard c) oBody.exited oBody.ops oBody.roLoads oBody.loops
                      hint.postModified
          some { regs := rBase.setMany ad hint.postModified, pc := pc, shflIdx := shflIdx, exited := oBody.exited,
                 ops := [], roLoads := [], shfls := [], loops := [vc] }

/-- Backward-compatible alias for `fpExecStmtExtP 0` (generic loads havoc without param window). -/
abbrev fpExecStmtExt := fpExecStmtExtP 0

/-- Validity of `SymLoopVCExt`: at each iteration `k`, the caller provides an environment `envK`
agreeing with `env` on all variables outside `iterVar :: extraVars` and binding `iterVar ↦ k`
(with `extraVars` free to bind iteration-dependent read-only global loads from `M₀`). -/
def SymLoopVCExt.Valid (env : Var → Option ℤ) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (AW AR : Addr → Width → Prop) : SymLoopVCExt → Prop
  | .mk _ iterVar extraVars entryPc entryRegs invModified bodyRegs condTerm bodyExited bodyOps bodyRoLoads subLoops =>
    pcHolds env entryPc →
    ∃ Inv : Nat → Prop,
      Inv 0 ∧
      (∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
        invModified.lookup (tyCode τ, i) = some tInv →
        ∀ z, tInv.eval (updEnv env (.iter iterVar) (some 0)) = some z →
          (entryRegs.get τ i).eval env = some z) ∧
      (∀ k : Nat, Inv k →
        ∃ envK : Var → Option ℤ,
          (∀ v, (∀ x ∈ iterVar :: extraVars, v ≠ .iter x) → envK v = env v) ∧
          envK (.iter iterVar) = some (k : ℤ) ∧
          (∀ op ∈ bodyOps, op.Valid envK L AW AR) ∧
          (∀ ro ∈ bodyRoLoads, ro.Valid envK M₀ AW) ∧
          (∀ sl ∈ subLoops, sl.Valid envK L M₀ AW AR) ∧
          (bodyExited = false →
            condTerm.eval envK ≠ some 0 →
            Inv (k + 1) ∧
            ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
              invModified.lookup (tyCode τ, i) = some tInv →
              ∀ z, tInv.eval (updEnv env (.iter iterVar) (some ((k + 1 : Nat) : ℤ))) = some z →
                (bodyRegs.get τ i).eval envK = some z))
  | .mkPost _ iterVar extraVars entryPc entryRegs invModified bodyRegs condTerm bodyExited bodyOps bodyRoLoads subLoops postModified =>
    pcHolds env entryPc →
    ∃ Inv : Nat → Prop,
      Inv 0 ∧
      (∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
        invModified.lookup (tyCode τ, i) = some tInv →
        ∀ z, tInv.eval (updEnv env (.iter iterVar) (some 0)) = some z →
          (entryRegs.get τ i).eval env = some z) ∧
      (∀ k : Nat, Inv k →
        ∃ envK : Var → Option ℤ,
          (∀ v, (∀ x ∈ iterVar :: extraVars, v ≠ .iter x) → envK v = env v) ∧
          envK (.iter iterVar) = some (k : ℤ) ∧
          (∀ op ∈ bodyOps, op.Valid envK L AW AR) ∧
          (∀ ro ∈ bodyRoLoads, ro.Valid envK M₀ AW) ∧
          (∀ sl ∈ subLoops, sl.Valid envK L M₀ AW AR) ∧
          (bodyExited = false →
            condTerm.eval envK ≠ some 0 →
            Inv (k + 1) ∧
            ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
              invModified.lookup (tyCode τ, i) = some tInv →
              ∀ z, tInv.eval (updEnv env (.iter iterVar) (some ((k + 1 : Nat) : ℤ))) = some z →
                (bodyRegs.get τ i).eval envK = some z) ∧
          (bodyExited = false →
            condTerm.eval envK ≠ some 1 →
            ∀ (τ : Ty) (i : Nat) (tPost : SymTerm),
              postModified.lookup (tyCode τ, i) = some tPost →
              ∀ z, tPost.eval env = some z →
                (bodyRegs.get τ i).eval envK = some z))

/-- Helper: `SymTerm.eval` is unchanged when `envK` agrees with `env` outside `vs`. -/
private theorem symTerm_eval_agree_ext {vs : List Nat} {env envK : Var → Option ℤ}
    (hag : ∀ v, (∀ x ∈ vs, v ≠ .iter x) → envK v = env v) :
    ∀ (t : SymTerm), symTermNoIterVars vs t = true → t.eval envK = t.eval env := by
  intro t
  induction t with
  | const _ | unknown => intro _; rfl
  | var v =>
    intro ht
    have hnot : ∀ x ∈ vs, symTermHasVar (.iter x) (.var v) = false := fun x hx => by
      have := List.all_eq_true.mp ht x hx; simpa using this
    simp only [SymTerm.eval]
    apply hag v
    intro x hx heq
    subst heq
    have h1 := hnot x hx
    simp [symTermHasVar] at h1
  | app1 f a iha =>
    intro ht
    have ha : symTermNoIterVars vs a = true := List.all_eq_true.mpr fun x hx => by
      have h1 := List.all_eq_true.mp ht x hx
      simp only [symTermHasVar] at h1; exact h1
    simp only [SymTerm.eval, iha ha]
    congr 1; funext z
    cases f with
    | initCell w => exact hag (.initCell z w) (fun _ _ h => by cases h)
    | _ => rfl
  | app2 f a b iha ihb =>
    intro ht
    have hnot_ab : ∀ x ∈ vs, symTermHasVar (.iter x) a = false ∧ symTermHasVar (.iter x) b = false := fun x hx => by
      have h1 := List.all_eq_true.mp ht x hx
      simp only [symTermHasVar, Bool.not_eq_true', Bool.or_eq_false_iff] at h1
      exact h1
    have ha : symTermNoIterVars vs a = true := List.all_eq_true.mpr fun x hx => by simp [(hnot_ab x hx).1]
    have hb : symTermNoIterVars vs b = true := List.all_eq_true.mpr fun x hx => by simp [(hnot_ab x hx).2]
    simp only [SymTerm.eval, iha ha, ihb hb]
  | app3 f a b c iha ihb ihc =>
    intro ht
    have hnot_abc : ∀ x ∈ vs, symTermHasVar (.iter x) a = false ∧ symTermHasVar (.iter x) b = false ∧ symTermHasVar (.iter x) c = false := fun x hx => by
      have h1 := List.all_eq_true.mp ht x hx
      simp only [symTermHasVar, Bool.not_eq_true', Bool.or_eq_false_iff] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩
    have ha : symTermNoIterVars vs a = true := List.all_eq_true.mpr fun x hx => by simp [(hnot_abc x hx).1]
    have hb : symTermNoIterVars vs b = true := List.all_eq_true.mpr fun x hx => by simp [(hnot_abc x hx).2.1]
    have hc : symTermNoIterVars vs c = true := List.all_eq_true.mpr fun x hx => by simp [(hnot_abc x hx).2.2]
    cases f <;> simp only [SymTerm.eval, iha ha, ihb hb, ihc hc]

/-- Helper: `FpEnvOk` is preserved when `envK` agrees with `env` on all non-`.iter` variables. -/
private theorem fpEnvOk_agree_nonIter {L : Launch 𝕜} {tid : Nat} {vs : List Nat}
    {env envK : Var → Option ℤ}
    (hok : FpEnvOk L tid env)
    (hag : ∀ v, (∀ x ∈ vs, v ≠ .iter x) → envK v = env v) :
    FpEnvOk L tid envK where
  noInit := fun c i => by rw [hag (.initReg c i) (fun _ _ h => by cases h)]; exact hok.noInit c i
  sreg32 := fun sr hw v hv z hz => hok.sreg32 sr hw v hv z ((hag (.sreg sr) (fun _ _ h => by cases h)) ▸ hz)
  sreg64 := fun sr hw v hv z hz => hok.sreg64 sr hw v hv z ((hag (.sreg sr) (fun _ _ h => by cases h)) ▸ hz)
  param := fun off w v hv z hz => hok.param off w v hv z ((hag (.param off w) (fun _ _ h => by cases h)) ▸ hz)

private theorem fpTree_disjoint_set {ad : List (Ty × Nat)} {r : FpTree} (hr : r.Disjoint ad)
    (τ : Ty) (i : Nat) (v : SymTerm) : (r.set ad τ i v).Disjoint ad := by
  intro τ' k hne
  unfold FpTree.set FpTree.get at hne
  by_cases hkey : keyCode τ' k = keyCode τ i
  · obtain ⟨rfl, hk⟩ := keyCode_inj hkey; subst hk
    by_cases hdrop : (isUnknownTerm v || keyInDsts ad (tyCode τ', k)) = true
    · simp only [hdrop, ↓reduceIte, FpTree.getAt_setAt_unknown] at hne; exact absurd rfl hne
    · simp only [Bool.or_eq_true, not_or] at hdrop
      have hkf : keyInDsts ad (tyCode τ', k) = false := by cases h : keyInDsts ad (tyCode τ', k) <;> simp_all
      intro hmem; have := (keyInDsts_iff ad τ' k).mpr hmem; rw [this] at hkf; cases hkf
  · split_ifs at hne
    · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ _ _ (Ne.symm hkey)] at hne; exact hr τ' k hne
    · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ _ _ (Ne.symm hkey)] at hne; exact hr τ' k hne

private theorem fpTree_disjoint_foldl_set {ad : List (Ty × Nat)} {w : Width}
    (ps : List (Reg (.bits w) × Nat)) :
    ∀ {r : FpTree}, r.Disjoint ad →
      (ps.foldl (fun acc (d, vid) => acc.set ad (.bits w) d.idx (.var (.iter vid))) r).Disjoint ad := by
  induction ps with
  | nil => intro r hr; exact hr
  | cons p rest ih =>
    intro r hr; simp only [List.foldl_cons]
    exact ih (fpTree_disjoint_set hr (.bits w) p.1.idx (.var (.iter p.2)))

private theorem fpSetLdvParamT_disjoint {ad : List (Ty × Nat)} {t : ITy} {w : Width} {off : ℤ} :
    ∀ (j : Nat) (ds : List (Reg (.bits w))) {r : FpTree},
      r.Disjoint ad → (fpSetLdvParamT ad t w off j r ds).Disjoint ad
  | _, [], _, hr => hr
  | j, d :: ds, r, hr =>
    fpSetLdvParamT_disjoint (j + 1) ds (fpTree_disjoint_set hr (.bits w) d.idx _)

theorem fpExecStmtExtP_disjoint {paramBytes : Nat} {ad : List (Ty × Nat)} {hints : List FpLoopHintExt}
    {assumes : List (SymTerm × Bool)} {roHints : List FpRoLoadHint} {shflSites : List Nat}
    {s : Stmt} : ∀ {r : FpTree} {pc : List SymTerm} {si : Nat} {out : FpExecOutExt},
    r.Disjoint ad → fpExecStmtExtP paramBytes ad hints assumes roHints shflSites r pc si s = some out →
    out.regs.Disjoint ad := by
  induction s with
  | skip => intro r pc si out hr h; simp [fpExecStmtExtP] at h; subst h; exact hr
  | seq s1 s2 ih1 ih2 =>
    intro r pc si out hr h
    simp only [fpExecStmtExtP, bind, Option.bind_eq_some_iff] at h
    obtain ⟨o1, ho1, hrest⟩ := h
    have hd1 := ih1 hr ho1
    by_cases hex1 : o1.exited = true
    · simp only [hex1, ↓reduceIte, Option.some.injEq] at hrest; subst hrest; exact hd1
    · simp only [hex1, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hrest
      obtain ⟨o2, ho2, hmk⟩ := hrest
      injection hmk with hmk; subst hmk; dsimp only; exact ih2 hd1 ho2
  | ite c s1 s2 ih1 ih2 =>
    intro r pc si out hr h
    simp only [fpExecStmtExtP] at h
    cases hlk : lookupAssume assumes (r.guard c) with
    | some b =>
      rw [hlk] at h
      cases b with
      | true => exact ih1 hr h
      | false => exact ih2 hr h
    | none =>
      rw [hlk] at h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨o1, ho1, o2, ho2, hrest⟩ := h
      have hd1 := ih1 hr ho1
      have hd2 := ih2 hr ho2
      split_ifs at hrest
      · injection hrest with hmk; subst hmk; exact FpTree.disjoint_empty ad
      · injection hrest with hmk; subst hmk; exact hd2
      · injection hrest with hmk; subst hmk; exact hd1
      · injection hrest with hmk; subst hmk; dsimp only; exact FpTree.disjoint_mergeAt hr hd1 hd2
      · injection hrest with hmk; subst hmk; dsimp only; exact FpTree.disjoint_merge hd1 hd2
  | instr gi =>
    intro r pc si out hr h
    simp only [fpExecStmtExtP] at h
    by_cases hskip : (gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
        gi.instr.collective?.isNone) = true
    · simp only [hskip, ↓reduceIte, Option.some.injEq] at h; subst h; exact hr
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split_ifs at h
        cases hg : gi.guard <;> (rw [hg] at h; injection h with h; subst h)
        · exact FpTree.disjoint_empty ad
        · exact hr
      · split_ifs at h
        · split at h
          · split_ifs at h
            injection h with h; subst h; dsimp only
            split
            · exact fpTree_disjoint_set hr _ _ _
            · exact FpTree.disjoint_havoc (fpTree_disjoint_set hr _ _ _) _
          · cases h
        · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
      · split at h
        · split at h
          · injection h with h; subst h; dsimp only
            cases gi.guard with
            | none => exact fpTree_disjoint_set hr _ _ _
            | some _ => exact FpTree.disjoint_mergeAt hr (fpTree_disjoint_set hr _ _ _) hr
          · cases h
        · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
      · split at h
        · split_ifs at h
          injection h with h; subst h; dsimp only
          cases gi.guard with
          | none => exact fpTree_disjoint_foldl_set _ hr
          | some _ => exact FpTree.disjoint_mergeAt hr (fpTree_disjoint_foldl_set _ hr) hr
        · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
      · split_ifs at h
        · split at h
          · split_ifs at h
            · injection h with h; subst h; dsimp only
              cases gi.guard with
              | none => exact fpTree_disjoint_set hr _ _ _
              | some _ => exact FpTree.disjoint_mergeAt hr (fpTree_disjoint_set hr _ _ _) hr
            · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
          · split at h
            · split at h
              · injection h with h; subst h; dsimp only
                cases gi.guard with
                | none => exact fpTree_disjoint_set hr _ _ _
                | some _ => exact FpTree.disjoint_mergeAt hr (fpTree_disjoint_set hr _ _ _) hr
              · cases h
            · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
        · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
      · split_ifs at h
        · split at h
          · split_ifs at h
            · injection h with h; subst h; dsimp only
              cases gi.guard with
              | none => exact fpSetLdvParamT_disjoint 0 _ hr
              | some _ => exact FpTree.disjoint_mergeAt hr (fpSetLdvParamT_disjoint 0 _ hr) hr
            · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
          · split at h
            · split_ifs at h
              injection h with h; subst h; dsimp only
              cases gi.guard with
              | none => exact fpTree_disjoint_foldl_set _ hr
              | some _ => exact FpTree.disjoint_mergeAt hr (fpTree_disjoint_foldl_set _ hr) hr
            · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
        · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
      · injection h with h; subst h; exact hr
      · injection h with h; subst h; exact hr
      · split at h
        · injection h with h; subst h; exact hr
        · cases h
      · split_ifs at h <;> (injection h with h; subst h; exact hr)
      · split_ifs at h <;> (injection h with h; subst h; exact hr)
      · split_ifs at h <;> (injection h with h; subst h; exact FpTree.disjoint_havoc hr _)
      · split_ifs at h
        · injection h with h; subst h; exact FpTree.disjoint_havoc hr _
        · injection h with h; subst h; dsimp only
          cases gi.guard with
          | none => exact fpStepInstrT_disjoint hr _
          | some _ => exact FpTree.disjoint_mergeAt hr (fpStepInstrT_disjoint hr _) hr
  | doWhile body c _ =>
    intro r pc si out hr h
    simp only [fpExecStmtExtP] at h
    by_cases hng : stmtIsFootprintNonGlobal body = true
    · simp only [hng, ↓reduceIte] at h
      split_ifs at h
      injection h with h; subst h; exact FpTree.disjoint_havoc hr _
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at h
      obtain ⟨site, _, hint, _, h0⟩ := h
      by_cases h1 : (!fpTreeNoIterVars (hint.iterVar :: hint.extraVars) ((r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst))) = true
      · rw [h1] at h0; cases h0
      rw [Bool.eq_false_iff.mpr h1] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
      by_cases h2 : (!(pc.all (symTermNoIterVars (hint.iterVar :: hint.extraVars)))) = true
      · rw [h2] at h0; cases h0
      rw [Bool.eq_false_iff.mpr h2] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
      by_cases h3 : (!(assumes.all fun p => symTermNoIterVars (hint.iterVar :: hint.extraVars) p.1)) = true
      · rw [h3] at h0; cases h0
      rw [Bool.eq_false_iff.mpr h3] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
      by_cases h4 : (!(hint.invModified.all fun p => symTermNoIterVars hint.extraVars p.2)) = true
      · rw [h4] at h0; cases h0
      rw [Bool.eq_false_iff.mpr h4] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
      by_cases h5 : (!(hint.postModified.all fun p => symTermNoIterVars (hint.iterVar :: hint.extraVars) p.2)) = true
      · rw [h5] at h0; cases h0
      rw [Bool.eq_false_iff.mpr h5] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
      obtain ⟨oBody, _, h6⟩ := Option.bind_eq_some_iff.mp h0
      by_cases h7 : (oBody.shflIdx != si || !oBody.shfls.isEmpty) = true
      · rw [h7] at h6; cases h6
      rw [Bool.eq_false_iff.mpr h7] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
      by_cases h8 : (!oBody.exited && !FpTree.checkBasePreserved ((r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)) oBody.regs) = true
      · rw [h8] at h6; cases h6
      rw [Bool.eq_false_iff.mpr h8] at h6; simp only [Bool.false_eq_true, ↓reduceIte] at h6
      by_cases hpm : hint.postModified.isEmpty = true
      · rw [hpm] at h6; simp only [↓reduceIte, Option.some.injEq] at h6; subst h6
        exact FpTree.disjoint_havocKeys (FpTree.disjoint_havoc hr _) _
      · rw [Bool.eq_false_iff.mpr hpm] at h6; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h6; subst h6
        exact FpTree.disjoint_setMany (FpTree.disjoint_havocKeys (FpTree.disjoint_havoc hr _) _) _

theorem fpExecStmtExt_disjoint {ad : List (Ty × Nat)} {hints : List FpLoopHintExt}
    {assumes : List (SymTerm × Bool)} {roHints : List FpRoLoadHint} {shflSites : List Nat}
    {s : Stmt} {r : FpTree} {pc : List SymTerm} {si : Nat} {out : FpExecOutExt}
    (hr : r.Disjoint ad) (h : fpExecStmtExt ad hints assumes roHints shflSites r pc si s = some out) :
    out.regs.Disjoint ad :=
  fpExecStmtExtP_disjoint hr h

/-- Any non-global statement with `stmtNoPrefixHazard` (or at `K ≤ φ`) preserves `SafeStmtExt`
with phase `φ` unchanged and register predicate invariant under `stmtDsts s`. -/
private theorem safeStmtExt_of_nonGlobal {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {shflSites : List Nat} {sp : Nat → Val 𝕜 → Prop}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (s : Stmt) (hng : stmtIsFootprintNonGlobal s = true)
    (had : ∀ p ∈ stmtAsyncDsts s, p ∈ ad)
    {P : Nat → RegFile 𝕜 → Prop} (hP : ∀ φ, RegInv ad (P φ))
    (hph_ok : ∀ φ rf, P φ rf → φ < shflSites.length → stmtNoPrefixHazard shflSites s = true)
    (hstep_P : ∀ φ rf rf', (∀ (τ : Ty) (r : Reg τ), (τ, r.idx) ∉ stmtDsts s → rf'.get r = rf.get r) → P φ rf → P φ rf') :
    SafeStmtExt L M₀ tid AW AR ad shflSites.length (fun φ => shflSites[φ]?.getD 0) sp P s P := by
  induction s with
  | skip => exact .skip hP
  | seq s1 s2 ih1 ih2 =>
    simp only [stmtIsFootprintNonGlobal, Bool.and_eq_true] at hng
    have h1 := ih1 hng.1 (fun p hp => had p (List.mem_append_left _ hp))
      (fun φ rf hp hlt => by have := hph_ok φ rf hp hlt; simp [stmtNoPrefixHazard] at this; exact this.1)
      (fun φ rf rf' hag => hstep_P φ rf rf' fun τ r hr => hag τ r fun hm => hr (List.mem_append_left _ hm))
    have h2 := ih2 hng.2 (fun p hp => had p (List.mem_append_right _ hp))
      (fun φ rf hp hlt => by have := hph_ok φ rf hp hlt; simp [stmtNoPrefixHazard] at this; exact this.2)
      (fun φ rf rf' hag => hstep_P φ rf rf' fun τ r hr => hag τ r fun hm => hr (List.mem_append_right _ hm))
    exact .seq h1 h2
  | ite c s1 s2 ih1 ih2 =>
    simp only [stmtIsFootprintNonGlobal, Bool.and_eq_true] at hng
    have h1 := ih1 hng.1 (fun p hp => had p (List.mem_append_left _ hp))
      (fun φ rf hp hlt => by have := hph_ok φ rf hp hlt; simp [stmtNoPrefixHazard] at this; exact this.1)
      (fun φ rf rf' hag => hstep_P φ rf rf' fun τ r hr => hag τ r fun hm => hr (List.mem_append_left _ hm))
    have h2 := ih2 hng.2 (fun p hp => had p (List.mem_append_right _ hp))
      (fun φ rf hp hlt => by have := hph_ok φ rf hp hlt; simp [stmtNoPrefixHazard] at this; exact this.2)
      (fun φ rf rf' hag => hstep_P φ rf rf' fun τ r hr => hag τ r fun hm => hr (List.mem_append_right _ hm))
    have hCg : ∀ b : Bool, ∀ φ, RegInv ad (fun rf => P φ rf ∧ c.holds rf = b) :=
      fun b φ rf rf' hag ⟨hp, hc⟩ => ⟨hP φ rf rf' hag hp, by
        have hpred : rf'.get c.pred = rf.get c.pred := hag .pred c.pred fun hmem => by
          have := hb32 (.pred, c.pred.idx) hmem; cases this
        unfold Guard.holds at hc ⊢; rw [hpred]; exact hc⟩
    exact .ite hP
      (.conseq (hCg true) hP (fun _ _ h => h.1) h1 (fun _ _ h => h))
      (.conseq (hCg false) hP (fun _ _ h => h.1) h2 (fun _ _ h => h))
  | doWhile b c ih =>
    simp only [stmtIsFootprintNonGlobal] at hng
    have hb := ih hng had
      (fun φ rf hp hlt => by have := hph_ok φ rf hp hlt; simp [stmtNoPrefixHazard] at this; exact this)
      hstep_P
    exact .doWhile hP hP hP hP (fun _ _ h => h) hb (fun _ _ h _ => h) (fun _ _ h _ => h)
  | instr gi =>
    simp only [stmtIsFootprintNonGlobal] at hng
    cases hcol : gi.instr.collective? with
    | none =>
      refine .step hP hP hcol ?_
      intro φ th th' sh sh' hp hne_th hmem hinf hex
      rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
      · obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
        refine ⟨hgl ▸ hmem, hinf', ?_, fun _ => hstep_P φ th.regs th'.regs (fun τ r hr => by rw [hreg1]; exact exec_frame hex' r hr) hp⟩
        intro hexit
        by_contra hlt
        have hlt' : φ < shflSites.length := Nat.lt_of_not_le hlt
        have hhaz := hph_ok φ th.regs hp hlt'
        have hnr : gi.instr ≠ .ret := by
          intro hr; simp [stmtNoPrefixHazard, hr] at hhaz
        have hst_eq := exec_status_eq_of_ne_ret_ext hnr hex'
        exact hne_th (hst_eq.symm.trans (hst1.symm.trans hexit))
      · exact ⟨hmem, hinf, fun hexit => absurd hexit hne_th, fun _ => hp⟩
    | some aligned =>
      refine .col hP hP (by simp [hcol]) ?_ (fun _ _ hp _ => hp)
        (fun φ rf rf' hp hag => hstep_P φ rf rf' hag hp) ?_
      · intro φ rf hp hlt
        have hhaz := hph_ok φ rf hp hlt
        refine ⟨fun d pr a b c mk hsh => by simp [stmtNoPrefixHazard, hsh] at hhaz, fun hal => ?_⟩
        intro hsite
        have hmem : shflSites.contains gi.site = true := by
          have hget : shflSites[φ]? = some (shflSites[φ]'hlt) := List.getElem?_eq_getElem hlt
          rw [hget, Option.getD_some] at hsite
          rw [hsite]
          exact List.contains_iff_mem.mpr (List.getElem_mem hlt)
        simp only [stmtNoPrefixHazard] at hhaz
        split at hhaz
        · cases hhaz
        · cases hhaz
        · rw [hal, hmem] at hhaz; simp at hhaz
      · intro _ _ _
        split
        · intro x hx
          simp only [stmtAsyncDsts, *] at had
          exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
        · intro x hx
          simp only [stmtAsyncDsts, *] at had
          exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
        · trivial

/-- Validity of a tracked full-mask (`0xFFFFFFFF`) warp-uniform `shfl.sync.idx` broadcast:
under `vc.pc`, `vc.src` agrees with the warp-level phase predicate `sp vc.phase` in both directions. -/
def SymShflVC.Valid (env : Var → Option ℤ) (sp : Nat → Val 𝕜 → Prop) (vc : SymShflVC) : Prop :=
  pcHolds env vc.pc →
    (∀ v : Val 𝕜, Reads env B32 vc.src v → sp vc.phase v) ∧
    (∀ v : Val 𝕜, sp vc.phase v → Reads env B32 vc.src v)

/-- Convenience constructor for `SymShflVC.Valid` when `vc.src` evaluates to a warp-uniform
integer `z` under `vc.pc`. -/
theorem SymShflVC.valid_of_eval_eq {env : Var → Option ℤ} {sp : Nat → Val 𝕜 → Prop} {vc : SymShflVC}
    {z : ℤ}
    (hev : pcHolds env vc.pc → vc.src.eval env = some z)
    (hsp : ∀ v : Val 𝕜, sp vc.phase v ↔ v.bits? .w32 = some z ∧ v.Fits .w32) :
    vc.Valid env sp := by
  intro hpc
  have hz := hev hpc
  refine ⟨fun v hr => (hsp v).mpr (hr z hz), fun v hsv z' hz' => ?_⟩
  rw [hz, Option.some.injEq] at hz'; subst hz'
  exact (hsp v).mp hsv

/-- Convenience constructor when `vc.src` is `.unknown` (or evaluates to `none`). -/
theorem SymShflVC.valid_of_eval_none {env : Var → Option ℤ} {sp : Nat → Val 𝕜 → Prop} {vc : SymShflVC}
    (hnone : pcHolds env vc.pc → vc.src.eval env = none)
    (hsp : ∀ v : Val 𝕜, sp vc.phase v) :
    vc.Valid env sp := by
  intro hpc
  exact ⟨fun v _ => hsp v, fun v _ => Reads.of_eval_none (τ := B32) (hnone hpc) v⟩

private theorem reads_of_eval_imp_ext {env₁ env₂ : Var → Option ℤ} {τ : Ty} {t₁ t₂ : SymTerm}
    {v : τ.Holds 𝕜} (himp : ∀ z, t₁.eval env₁ = some z → t₂.eval env₂ = some z)
    (hr : Reads env₂ τ t₂ v) : Reads env₁ τ t₁ v := by
  cases τ <;> (intro z hz; exact hr z (himp z hz))

private theorem get_havoc_ext (r : FpTree) (ds : List (Ty × Nat)) (τ : Ty) (i : Nat) :
    (r.havoc ds).get τ i = if (τ, i) ∈ ds then .unknown else r.get τ i := by
  unfold FpTree.havoc
  have hget : ∀ (l : List (Ty × Nat)) (acc : FpTree),
      (l.foldl (fun a p => a.setAt fpTreeFuel (keyCode p.1 p.2) .unknown) acc).get τ i =
        if (τ, i) ∈ l then .unknown else acc.get τ i := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      by_cases hr : (τ, i) ∈ rest
      · simp [hr]
      · simp only [hr, or_false]
        by_cases hp : (τ, i) = p
        · subst hp; simp [FpTree.get, FpTree.getAt_setAt_unknown]
        · have hne : keyCode p.1 p.2 ≠ keyCode τ i := fun h => by
            obtain ⟨h1, h2⟩ := keyCode_inj h; exact hp (Prod.ext h1.symm h2.symm)
          simp [hp, FpTree.get, FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown acc hne]
  exact hget ds r

private theorem setMany_get_mem_ext {ad : List (Ty × Nat)} {r : FpTree} :
    ∀ {kvs : List (RegKey × SymTerm)} {τ : Ty} {i : Nat} {tInv : SymTerm},
      kvs.lookup (tyCode τ, i) = some tInv →
      (r.setMany ad kvs).get τ i = .unknown ∨ (r.setMany ad kvs).get τ i = tInv
  | [], _, _, _, h => by simp [List.lookup] at h
  | (k0, v0) :: rest, τ, i, tInv, h => by
    have hc : tyCode τ < 6 := by cases τ with | pred => decide | bits w => cases w <;> decide
    simp only [List.lookup] at h
    cases heq : ((tyCode τ, i) == k0) with
    | true =>
      rw [heq] at h; injection h with hv
      have hk : k0 = (tyCode τ, i) := (beq_iff_eq.mp heq).symm
      subst hk; subst hv
      unfold FpTree.setMany FpTree.setKey FpTree.get
      simp only [List.foldr_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcode : keyCodeRaw (tyCode τ, i) = keyCode τ i := rfl
      rw [hcode]
      split_ifs with hdrop
      · exact Or.inl (FpTree.getAt_setAt_unknown fpTreeFuel (keyCode τ i) _)
      · have hs := FpTree.getAt_setAt_self fpTreeFuel (keyCode τ i) v0
          (List.foldr (fun kv acc =>
            if (!decide (kv.1.1 < 6)) = true then acc
            else if (isUnknownTerm kv.2 || keyInDsts ad kv.1) = true then
              acc.setAt fpTreeFuel (keyCodeRaw kv.1) .unknown
            else acc.setAt fpTreeFuel (keyCodeRaw kv.1) kv.2) r rest)
        split_ifs at hs with hu
        · exact Or.inl hu
        · exact Or.inr hs
    | false =>
      rw [heq] at h
      unfold FpTree.setMany FpTree.setKey FpTree.get
      simp only [List.foldr_cons]
      split_ifs with hlt hdrop
      · exact setMany_get_mem_ext h
      · have hk1 : k0.1 < 6 := by simpa using hlt
        have hne : keyCodeRaw k0 ≠ keyCode τ i := by
          intro hcode; unfold keyCodeRaw keyCode at hcode
          have hpair : (tyCode τ, i) = k0 := Prod.ext (by omega) (by omega)
          rw [hpair] at heq; simp at heq
        rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown _ hne]
        exact setMany_get_mem_ext h
      · have hk1 : k0.1 < 6 := by simpa using hlt
        have hne : keyCodeRaw k0 ≠ keyCode τ i := by
          intro hcode; unfold keyCodeRaw keyCode at hcode
          have hpair : (tyCode τ, i) = k0 := Prod.ext (by omega) (by omega)
          rw [hpair] at heq; simp at heq
        rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ v0 _ hne]
        exact setMany_get_mem_ext h

private theorem setMany_get_none_ext {ad : List (Ty × Nat)} {r : FpTree} :
    ∀ {kvs : List (RegKey × SymTerm)} {τ : Ty} {i : Nat},
      kvs.lookup (tyCode τ, i) = none →
      (r.setMany ad kvs).get τ i = r.get τ i
  | [], _, _, _ => rfl
  | (k0, v0) :: rest, τ, i, h => by
    simp only [List.lookup] at h
    cases hkq : ((tyCode τ, i) == k0) with
    | true => rw [hkq] at h; cases h
    | false =>
      rw [hkq] at h
      unfold FpTree.setMany FpTree.setKey FpTree.get
      simp only [List.foldr_cons]
      split_ifs with hlt hdrop
      · exact setMany_get_none_ext h
      · have hk1 : k0.1 < 6 := by simpa using hlt
        have hc : tyCode τ < 6 := by cases τ with | pred => decide | bits w => cases w <;> decide
        have hne : keyCodeRaw k0 ≠ keyCode τ i := by
          intro hcode; unfold keyCodeRaw keyCode at hcode
          have hpair : (tyCode τ, i) = k0 := Prod.ext (by omega) (by omega)
          rw [hpair] at hkq; simp at hkq
        rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown _ hne]
        exact setMany_get_none_ext h
      · have hk1 : k0.1 < 6 := by simpa using hlt
        have hc : tyCode τ < 6 := by cases τ with | pred => decide | bits w => cases w <;> decide
        have hne : keyCodeRaw k0 ≠ keyCode τ i := by
          intro hcode; unfold keyCodeRaw keyCode at hcode
          have hpair : (tyCode τ, i) = k0 := Prod.ext (by omega) (by omega)
          rw [hpair] at hkq; simp at hkq
        rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ v0 _ hne]
        exact setMany_get_none_ext h

private theorem list_lookup_mem_ext {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k0, v0) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases heq : (k == k0) with
    | true =>
      rw [heq] at h; injection h with hv
      have hk := beq_iff_eq.mp heq
      subst hk; subst hv; exact List.mem_cons_self
    | false =>
      rw [heq] at h
      exact List.mem_cons_of_mem _ (list_lookup_mem_ext h)

private theorem fullMask_testBit_ext : ∀ l < 32, (4294967295 : Nat).testBit l = true := by
  intro l hl
  interval_cases l <;> decide

private theorem regInv_and_guard_ext {ad : List (Ty × Nat)}
    (hb32 : ∀ p ∈ ad, p.1 = B32) {P : Nat → RegFile 𝕜 → Prop}
    (hP : ∀ φ, RegInv ad (P φ)) (c : Guard) (b : Bool) :
    ∀ φ, RegInv ad (fun rf => P φ rf ∧ c.holds rf = b) :=
  fun φ rf rf' hag ⟨hp, hc⟩ => ⟨hP φ rf rf' hag hp, by
    have hpred : rf'.get c.pred = rf.get c.pred := hag .pred c.pred fun hm => by
      have := hb32 (.pred, c.pred.idx) hm; cases this
    unfold Guard.holds at hc ⊢; rw [hpred]; exact hc⟩

set_option maxHeartbeats 800000 in
/-- Core soundness of `fpExecStmtExtP` into `SafeStmtExt`. -/
theorem fpExecStmtExtP_sound {paramBytes : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {hints : List FpLoopHintExt} {assumes : List (SymTerm × Bool)}
    {roHints : List FpRoLoadHint} {shflSites : List Nat}
    {sp : Nat → Val 𝕜 → Prop}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (hpb : paramBytes = 0 ∨ (paramBytes ≤ L.paramBytes ∧ ∀ p, M₀.rd p ≠ none → L.paramBytes ≤ p)) :
    ∀ (s : Stmt) {env : Var → Option ℤ} {r : FpTree} {pc : List SymTerm} {si : Nat}
      {out : FpExecOutExt},
      FpEnvOk L tid env →
      (∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0)) →
      r.Disjoint ad →
      (∀ p ∈ stmtAsyncDsts s, p ∈ ad) →
      fpExecStmtExtP paramBytes ad hints assumes roHints shflSites r pc si s = some out →
      (∀ op ∈ out.ops, op.Valid env L AW AR) →
      (∀ ro ∈ out.roLoads, ro.Valid env M₀ AW) →
      (∀ sh ∈ out.shfls, sh.Valid env sp) →
      (∀ vc ∈ out.loops, vc.Valid env L M₀ AW AR) →
      SafeStmtExt L M₀ tid AW AR ad shflSites.length (fun φ => shflSites[φ]?.getD 0) sp
        (fun φ rf => φ = si ∧ pcHolds env pc ∧ r.Describes env rf) s
        (fun φ rf => if out.exited then False else φ = out.shflIdx ∧ pcHolds env out.pc ∧ out.regs.Describes env rf) := by
  intro s
  induction s with
  | skip =>
    intro env r pc si out _ _ hdisj _ hfp _ _ _ _
    simp only [fpExecStmtExtP, Option.some.injEq] at hfp; subst hfp
    exact .skip (fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩)
  | seq s1 s2 ih1 ih2 =>
    intro env r pc si out henv hass hdisj had hfp hops hros hshs hloops
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    simp only [fpExecStmtExtP, bind, Option.bind_eq_some_iff] at hfp
    obtain ⟨o1, ho1, hrest⟩ := hfp
    have hd1 := fpExecStmtExtP_disjoint hdisj ho1
    by_cases hex1 : o1.exited = true
    · simp only [hex1, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
      have hs1 := ih1 henv hass hdisj had1 ho1 hops hros hshs hloops
      simp only [hex1, ↓reduceIte] at hs1 ⊢
      exact .seq hs1 (.of_false (fun _ _ _ _ h => h) s2)
    · simp only [hex1, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hrest
      obtain ⟨o2, ho2, hmk⟩ := hrest
      injection hmk with hmk; subst hmk
      have hs1 := ih1 henv hass hdisj had1 ho1
        (fun op h => hops op (List.mem_append_left _ h))
        (fun ro h => hros ro (List.mem_append_left _ h))
        (fun sh h => hshs sh (List.mem_append_left _ h))
        (fun vc h => hloops vc (List.mem_append_left _ h))
      have hs2 := ih2 henv hass hd1 had2 ho2
        (fun op h => hops op (List.mem_append_right _ h))
        (fun ro h => hros ro (List.mem_append_right _ h))
        (fun sh h => hshs sh (List.mem_append_right _ h))
        (fun vc h => hloops vc (List.mem_append_right _ h))
      simp only [hex1, Bool.false_eq_true, ↓reduceIte] at hs1
      exact .seq hs1 hs2
  | ite c s1 s2 ih1 ih2 =>
    intro env r pc si out henv hass hdisj had hfp hops hros hshs hloops
    have had1 : ∀ p ∈ stmtAsyncDsts s1, p ∈ ad := fun p hp => had p (List.mem_append_left _ hp)
    have had2 : ∀ p ∈ stmtAsyncDsts s2, p ∈ ad := fun p hp => had p (List.mem_append_right _ hp)
    have hPre : ∀ φ, RegInv (𝕜 := 𝕜) ad (fun rf => φ = si ∧ pcHolds env pc ∧ r.Describes env rf) :=
      fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩
    simp only [fpExecStmtExtP] at hfp
    cases hlk : lookupAssume assumes (r.guard c) with
    | some b =>
      rw [hlk] at hfp
      have hga := lookupAssume_sound hass hlk
      cases b with
      | true =>
        have hs1 := ih1 henv hass hdisj had1 hfp hops hros hshs hloops
        have hPost := hs1.regInv_post
        refine .ite hPre ?_ ?_
        · exact .conseq (regInv_and_guard_ext hb32 hPre c true) hPost
            (fun φ rf ⟨⟨hφ, hpc, hd⟩, hch⟩ => ⟨hφ, by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hrest
              · have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
                intro h0; have := hr 0 h0; simp at this
              · exact hpc g hrest, hd⟩)
            hs1 (fun _ _ h => h)
        · exact .conseq (regInv_and_guard_ext hb32 hPre c false) hPost
            (fun _ rf ⟨⟨_, _, hd⟩, hch⟩ => by
              have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
              have h1 := hr 1 hga; simp at h1)
            (.of_false hPost s2) (fun _ _ h => h)
      | false =>
        have hs2 := ih2 henv hass hdisj had2 hfp hops hros hshs hloops
        have hPost := hs2.regInv_post
        refine .ite hPre ?_ ?_
        · exact .conseq (regInv_and_guard_ext hb32 hPre c true) hPost
            (fun _ rf ⟨⟨_, _, hd⟩, hch⟩ => by
              have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
              have h0 := hr 0 hga; simp at h0)
            (.of_false hPost s1) (fun _ _ h => h)
        · exact .conseq (regInv_and_guard_ext hb32 hPre c false) hPost
            (fun φ rf ⟨⟨hφ, hpc, hd⟩, hch⟩ => ⟨hφ, by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hrest
              · rw [pureMk1_eq, SymTerm.eval_mk1]
                have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
                intro h0
                cases hv : (r.guard c).eval env with
                | none => simp [SymTerm.eval, hv] at h0
                | some z =>
                  have hz := hr z hv
                  simp [SymTerm.eval, hv, Fn1.evalIn, Fn1.eval, hz] at h0
              · exact hpc g hrest, hd⟩)
            hs2 (fun _ _ h => h)
    | none =>
      rw [hlk] at hfp
      simp only [bind, Option.bind_eq_some_iff] at hfp
      obtain ⟨o1, ho1, o2, ho2, hrest⟩ := hfp
      have hd1 := fpExecStmtExtP_disjoint hdisj ho1
      have hd2 := fpExecStmtExtP_disjoint hdisj ho2
      have hpc1 : ∀ φ (rf : RegFile 𝕜), (φ = si ∧ pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = true →
          φ = si ∧ pcHolds env (r.guard c :: pc) ∧ r.Describes env rf := by
        intro φ rf ⟨⟨hφ, hpc, hd⟩, hch⟩
        refine ⟨hφ, fun g hg => ?_, hd⟩
        rcases List.mem_cons.mp hg with rfl | hrest
        · have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
          intro h0; have := hr 0 h0; simp at this
        · exact hpc g hrest
      have hpc2 : ∀ φ (rf : RegFile 𝕜), (φ = si ∧ pcHolds env pc ∧ r.Describes env rf) ∧ c.holds rf = false →
          φ = si ∧ pcHolds env (pureMk1 .pnot (r.guard c) :: pc) ∧ r.Describes env rf := by
        intro φ rf ⟨⟨hφ, hpc, hd⟩, hch⟩
        refine ⟨hφ, fun g hg => ?_, hd⟩
        rcases List.mem_cons.mp hg with rfl | hrest
        · rw [pureMk1_eq, SymTerm.eval_mk1]
          have hr := hd.reads_guard henv.noInit c; rw [hch] at hr
          intro h0
          cases hv : (r.guard c).eval env with
          | none => simp [SymTerm.eval, hv] at h0
          | some z =>
            have hz := hr z hv
            simp [SymTerm.eval, hv, Fn1.evalIn, Fn1.eval, hz] at h0
        · exact hpc g hrest
      have hcond_eq : ∀ b : Bool,
          (∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = b) →
          Reads (𝕜 := 𝕜) env .pred (r.guard c) b := by
        rintro b ⟨rf0, hd0, hch0⟩
        have hr := hd0.reads_guard henv.noInit c; rw [hch0] at hr; exact hr
      by_cases hex12 : (o1.exited && o2.exited) = true
      · simp only [hex12, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
        simp only [Bool.and_eq_true] at hex12
        have hs1 := ih1 henv hass hdisj had1 ho1
          (fun op h => hops op (List.mem_append_left _ h))
          (fun ro h => hros ro (List.mem_append_left _ h))
          (fun sh h => hshs sh (List.mem_append_left _ h))
          (fun vc h => hloops vc (List.mem_append_left _ h))
        have hs2 := ih2 henv hass hdisj had2 ho2
          (fun op h => hops op (List.mem_append_right _ h))
          (fun ro h => hros ro (List.mem_append_right _ h))
          (fun sh h => hshs sh (List.mem_append_right _ h))
          (fun vc h => hloops vc (List.mem_append_right _ h))
        simp only [hex12.1, hex12.2, ↓reduceIte] at hs1 hs2 ⊢
        exact .ite hPre
          (.conseq (regInv_and_guard_ext hb32 hPre c true) (fun _ _ _ _ h => h) hpc1 hs1 (fun _ _ h => h))
          (.conseq (regInv_and_guard_ext hb32 hPre c false) (fun _ _ _ _ h => h) hpc2 hs2 (fun _ _ h => h))
      · simp only [hex12, Bool.false_eq_true, ↓reduceIte] at hrest
        by_cases hex1 : o1.exited = true
        · simp only [hex1, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
          have hex2 : o2.exited = false := by
            cases h : o2.exited with | false => rfl | true => simp [hex1, h] at hex12
          have hs1 := ih1 henv hass hdisj had1 ho1
            (fun op h => hops op (List.mem_append_left _ h))
            (fun ro h => hros ro (List.mem_append_left _ h))
            (fun sh h => hshs sh (List.mem_append_left _ h))
            (fun vc h => hloops vc (List.mem_append_left _ h))
          have hs2 := ih2 henv hass hdisj had2 ho2
            (fun op h => hops op (List.mem_append_right _ h))
            (fun ro h => hros ro (List.mem_append_right _ h))
            (fun sh h => hshs sh (List.mem_append_right _ h))
            (fun vc h => hloops vc (List.mem_append_right _ h))
          simp only [hex1, hex2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 ⊢
          have hPost : ∀ φ, RegInv (𝕜 := 𝕜) ad (fun rf => φ = o2.shflIdx ∧ pcHolds env o2.pc ∧ o2.regs.Describes env rf) :=
            fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hd2) rf rf' hag hd⟩
          exact .ite hPre
            (.conseq (regInv_and_guard_ext hb32 hPre c true) hPost hpc1 hs1 (fun _ _ h => h.elim))
            (.conseq (regInv_and_guard_ext hb32 hPre c false) hPost hpc2 hs2 (fun _ _ h => h))
        · simp only [hex1, Bool.false_eq_true, ↓reduceIte] at hrest
          by_cases hex2 : o2.exited = true
          · simp only [hex2, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
            have hs1 := ih1 henv hass hdisj had1 ho1
              (fun op h => hops op (List.mem_append_left _ h))
              (fun ro h => hros ro (List.mem_append_left _ h))
              (fun sh h => hshs sh (List.mem_append_left _ h))
              (fun vc h => hloops vc (List.mem_append_left _ h))
            have hs2 := ih2 henv hass hdisj had2 ho2
              (fun op h => hops op (List.mem_append_right _ h))
              (fun ro h => hros ro (List.mem_append_right _ h))
              (fun sh h => hshs sh (List.mem_append_right _ h))
              (fun vc h => hloops vc (List.mem_append_right _ h))
            simp only [hex1, hex2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 ⊢
            have hPost : ∀ φ, RegInv (𝕜 := 𝕜) ad (fun rf => φ = o1.shflIdx ∧ pcHolds env o1.pc ∧ o1.regs.Describes env rf) :=
              fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hd1) rf rf' hag hd⟩
            exact .ite hPre
              (.conseq (regInv_and_guard_ext hb32 hPre c true) hPost hpc1 hs1 (fun _ _ h => h))
              (.conseq (regInv_and_guard_ext hb32 hPre c false) hPost hpc2 hs2 (fun _ _ h => h.elim))
          · simp only [hex2, Bool.false_eq_true, ↓reduceIte] at hrest
            by_cases hneq : (o1.shflIdx != o2.shflIdx) = true
            · simp only [hneq, ↓reduceIte] at hrest; cases hrest
            · simp only [hneq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrest; subst hrest
              have hsi_eq : o2.shflIdx = o1.shflIdx := by
                have : (o1.shflIdx == o2.shflIdx) = true := by simpa [bne] using hneq
                exact (beq_iff_eq.mp this).symm
              have hs1 := ih1 henv hass hdisj had1 ho1
                (fun op h => hops op (List.mem_append_left _ h))
                (fun ro h => hros ro (List.mem_append_left _ h))
                (fun sh h => hshs sh (List.mem_append_left _ h))
                (fun vc h => hloops vc (List.mem_append_left _ h))
              have hs2 := ih2 henv hass hdisj had2 ho2
                (fun op h => hops op (List.mem_append_right _ h))
                (fun ro h => hros ro (List.mem_append_right _ h))
                (fun sh h => hshs sh (List.mem_append_right _ h))
                (fun vc h => hloops vc (List.mem_append_right _ h))
              simp only [hex1, hex2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2 ⊢
              set ks := stmtDsts s1 ++ stmtDsts s2
              by_cases hsmall : ks.length ≤ 32
              · simp only [hsmall, ↓reduceIte]
                have hdM := FpTree.disjoint_mergeAt (ad := ad) (ks := ks) (c := r.guard c) hdisj hd1 hd2
                have hPost : ∀ φ, RegInv (𝕜 := 𝕜) ad
                    (fun rf => φ = o1.shflIdx ∧ pcHolds env pc ∧
                      (FpTree.mergeAt ad ks (r.guard c) r o1.regs o2.regs).Describes env rf) :=
                  fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hdM) rf rf' hag hd⟩
                let FNon : RegFile 𝕜 → Prop := fun rf =>
                  ∀ (τ : Ty) (k : Nat), (τ, k) ∉ ks → Reads env τ (r.get τ k) (rf.get (⟨k⟩ : Reg τ))
                have hFReg : RegInv (𝕜 := 𝕜) ad FNon := by
                  intro rf rf' hag hfn τ k hnot
                  by_cases hu : r.get τ k = .unknown
                  · rw [hu]; exact Reads.unknown env τ _
                  · rw [hag τ ⟨k⟩ (hdisj τ k hu)]; exact hfn τ k hnot
                have hF1 : ∀ rf rf', (∀ (τ : Ty) (r0 : Reg τ), (τ, r0.idx) ∉ stmtDsts s1 → rf'.get r0 = rf.get r0) → FNon rf → FNon rf' :=
                  fun rf rf' hag hfn τ k hnot => by
                    rw [hag τ ⟨k⟩ (fun hm => hnot (List.mem_append_left _ hm))]; exact hfn τ k hnot
                have hF2 : ∀ rf rf', (∀ (τ : Ty) (r0 : Reg τ), (τ, r0.idx) ∉ stmtDsts s2 → rf'.get r0 = rf.get r0) → FNon rf → FNon rf' :=
                  fun rf rf' hag hfn τ k hnot => by
                    rw [hag τ ⟨k⟩ (fun hm => hnot (List.mem_append_right _ hm))]; exact hfn τ k hnot
                refine .ite hPre ?_ ?_
                · refine .conseq (regInv_and_guard_ext hb32 hPre c true) hPost
                    (fun φ rf h => ⟨⟨h.1.2.1, ⟨rf, h.1.2.2, h.2⟩⟩, hpc1 φ rf h, fun τ k _ => h.1.2.2 τ k⟩)
                    (.purePre (fun φ rf rf' hag ⟨hp, hf⟩ => ⟨hs1.regInv_pre φ rf rf' hag hp, hFReg rf rf' hag hf⟩)
                      (fun φ rf rf' hag ⟨hq, hf⟩ => ⟨hs1.regInv_post φ rf rf' hag hq, hFReg rf rf' hag hf⟩)
                      fun (_ : pcHolds env pc ∧ ∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = true) =>
                        SafeStmtExt.frame_nonDst hs1 hFReg hF1)
                    (fun φ rf ⟨⟨hpc0, hex⟩, ⟨hφ, _, hd1'⟩, hfn⟩ =>
                      ⟨hφ, hpc0, FpTree.Describes.mergeAt (hcond_eq true hex) (fun _ => hd1') (fun h => by cases h) hfn⟩)
                · refine .conseq (regInv_and_guard_ext hb32 hPre c false) hPost
                    (fun φ rf h => ⟨⟨h.1.2.1, ⟨rf, h.1.2.2, h.2⟩⟩, hpc2 φ rf h, fun τ k _ => h.1.2.2 τ k⟩)
                    (.purePre (fun φ rf rf' hag ⟨hp, hf⟩ => ⟨hs2.regInv_pre φ rf rf' hag hp, hFReg rf rf' hag hf⟩)
                      (fun φ rf rf' hag ⟨hq, hf⟩ => ⟨hs2.regInv_post φ rf rf' hag hq, hFReg rf rf' hag hf⟩)
                      fun (_ : pcHolds env pc ∧ ∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = false) =>
                        SafeStmtExt.frame_nonDst hs2 hFReg hF2)
                    (fun φ rf ⟨⟨hpc0, hex⟩, ⟨hφ, _, hd2'⟩, hfn⟩ =>
                      ⟨hφ.trans hsi_eq, hpc0, FpTree.Describes.mergeAt (hcond_eq false hex) (fun h => by cases h) (fun _ => hd2') hfn⟩)
              · simp only [hsmall, ↓reduceIte]
                have hdM := FpTree.disjoint_merge (c := r.guard c) hd1 hd2
                have hPost : ∀ φ, RegInv (𝕜 := 𝕜) ad
                    (fun rf => φ = o1.shflIdx ∧ pcHolds env pc ∧
                      (FpTree.merge (r.guard c) o1.regs o2.regs).Describes env rf) :=
                  fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hdM) rf rf' hag hd⟩
                refine .ite hPre ?_ ?_
                · refine .conseq (regInv_and_guard_ext hb32 hPre c true) hPost
                    (fun φ rf h => ⟨⟨h.1.2.1, ⟨rf, h.1.2.2, h.2⟩⟩, hpc1 φ rf h⟩)
                    (.purePre hs1.regInv_pre hs1.regInv_post
                      fun (_ : pcHolds env pc ∧ ∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = true) => hs1)
                    (fun φ rf ⟨⟨hpc0, hex⟩, hφ, _, hd1'⟩ =>
                      ⟨hφ, hpc0, FpTree.Describes.merge (hcond_eq true hex) (fun _ => hd1') (fun h => by cases h)⟩)
                · refine .conseq (regInv_and_guard_ext hb32 hPre c false) hPost
                    (fun φ rf h => ⟨⟨h.1.2.1, ⟨rf, h.1.2.2, h.2⟩⟩, hpc2 φ rf h⟩)
                    (.purePre hs2.regInv_pre hs2.regInv_post
                      fun (_ : pcHolds env pc ∧ ∃ rf0 : RegFile 𝕜, r.Describes env rf0 ∧ c.holds rf0 = false) => hs2)
                    (fun φ rf ⟨⟨hpc0, hex⟩, hφ, _, hd2'⟩ =>
                      ⟨hφ.trans hsi_eq, hpc0, FpTree.Describes.merge (hcond_eq false hex) (fun h => by cases h) (fun _ => hd2')⟩)
  | instr gi =>
    intro env r pc si out henv hass hdisj had hfp hops hros hshs hloops
    have hPre : ∀ φ, RegInv (𝕜 := 𝕜) ad (fun rf => φ = si ∧ pcHolds env pc ∧ r.Describes env rf) :=
      fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩
    have hdOut := fpExecStmtExtP_disjoint hdisj hfp
    have hPost : ∀ φ, RegInv (𝕜 := 𝕜) ad
        (fun rf => if out.exited then False else φ = out.shflIdx ∧ pcHolds env out.pc ∧ out.regs.Describes env rf) := by
      intro φ rf rf' hag h
      cases he : out.exited with
      | true => simp [he] at h ⊢
      | false =>
        simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ⟨h.1, h.2.1, (FpTree.Describes.regInv hdOut) rf rf' hag h.2.2⟩
    have hasync_col : ∀ φ (rf : RegFile 𝕜), (φ = si ∧ pcHolds env pc ∧ r.Describes env rf) →
        match gi.instr with
        | .tcLd _ ds .. => ∀ x ∈ ds, (B32, x.idx) ∈ ad
        | .wgmma _ _ ds .. => ∀ x ∈ ds, (B32, x.idx) ∈ ad
        | _ => True := by
      intro _ _ _
      split
      · intro x hx
        simp only [stmtAsyncDsts, *] at had
        exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · intro x hx
        simp only [stmtAsyncDsts, *] at had
        exact had (B32, x.idx) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · trivial
    simp only [fpExecStmtExtP] at hfp
    by_cases hskip : (gi.guard.any (fun g => lookupAssume assumes (r.guard g) == some false) &&
        gi.instr.collective?.isNone) = true
    · simp only [hskip, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      simp only [Bool.and_eq_true] at hskip
      obtain ⟨hga, hnc⟩ := hskip
      have hcol_none : gi.instr.collective? = none := by
        cases hc : gi.instr.collective? <;> simp [hc] at hnc ⊢
      refine .step hPre hPost hcol_none ?_
      intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
      rcases execG_next_cases_ext hex with ⟨hgd, _, _, _, _⟩ | ⟨g, _, _, rfl, rfl⟩
      · cases hg : gi.guard with
        | none => simp [hg] at hga
        | some g =>
          rw [hg] at hga hgd; simp only [Option.any_some, Option.all_some] at hga hgd
          have hlk : lookupAssume assumes (r.guard g) = some false := beq_iff_eq.mp hga
          have h0 := lookupAssume_sound hass hlk
          have hr := hd.reads_guard henv.noInit g; rw [hgd] at hr
          have := hr 0 h0; simp at this
      · exact ⟨hmem, hinf, fun hexit => absurd hexit hne_th, fun _ => ⟨hφ, hpc, hd⟩⟩
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hfp
      have hguardPc : ∀ {rf : RegFile 𝕜}, pcHolds env pc → r.Describes env rf →
          gi.guard.all (·.holds rf) = true →
          pcHolds env (match gi.guard with | none => pc | some g => r.guard g :: pc) := by
        intro rf hpc hd hgd
        cases hg : gi.guard with
        | none => exact hpc
        | some g =>
          rw [hg] at hgd; simp only [Option.all_some] at hgd
          intro t ht
          rcases List.mem_cons.mp ht with rfl | hrest
          · have hr := hd.reads_guard henv.noInit g; rw [hgd] at hr
            intro h0; have := hr 0 h0; simp at this
          · exact hpc t hrest
      split at hfp
      · -- `.ret`
        rename_i hret
        by_cases hlt : si < shflSites.length
        · simp only [hlt, ↓reduceIte] at hfp; cases hfp
        · simp only [hlt, ↓reduceIte] at hfp
          have hge : shflSites.length ≤ si := Nat.le_of_not_lt hlt
          cases hg : gi.guard with
          | none =>
            rw [hg] at hfp; injection hfp with hfp; subst hfp
            refine .step hPre hPost (by rw [hret]; rfl) ?_
            intro φ th th' sh sh' ⟨hφ, _, _⟩ _ hmem hinf hex
            rcases execG_next_cases_ext hex with ⟨_, th1, hex', _, hst1⟩ | ⟨_, hgn, _, _, _⟩
            · rw [hret] at hex'; simp [exec] at hex'; rcases hex' with ⟨rfl, rfl⟩
              exact ⟨hmem, hinf, fun _ => hφ ▸ hge, fun hne => absurd hst1 hne⟩
            · rw [hg] at hgn; cases hgn
          | some g =>
            rw [hg] at hfp; injection hfp with hfp; subst hfp
            refine .step hPre hPost (by rw [hret]; rfl) ?_
            intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ _ hmem hinf hex
            rcases execG_next_cases_ext hex with ⟨_, th1, hex', _, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
            · rw [hret] at hex'; simp [exec] at hex'; rcases hex' with ⟨rfl, rfl⟩
              exact ⟨hmem, hinf, fun _ => hφ ▸ hge, fun hne => absurd hst1 hne⟩
            · rw [hg] at hgn; injection hgn with hge_gd; subst hge_gd
              refine ⟨hmem, hinf, fun _ => hφ ▸ hge, fun _ => ⟨hφ, fun t ht => ?_, hd⟩⟩
              rcases List.mem_cons.mp ht with rfl | hrest
              · rw [pureMk1_eq, SymTerm.eval_mk1]
                have hr := hd.reads_guard henv.noInit g; rw [hgf] at hr
                intro h0
                cases hv : (r.guard g).eval env with
                | none => simp [SymTerm.eval, hv] at h0
                | some z => have hz := hr z hv; simp [SymTerm.eval, hv, Fn1.evalIn, Fn1.eval, hz] at h0
              · exact hpc t hrest
      · -- `.shfl .idx`
        rename_i d pr a b0 c0 mask hsh
        by_cases htrk : (gi.guard.isNone && decide (si < shflSites.length) && shflSiteMatches shflSites si gi.site) = true
        · simp only [htrk, ↓reduceIte] at hfp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at htrk
          obtain ⟨⟨hgn, hlt_si⟩, hsm⟩ := htrk
          have hg_none : gi.guard = none := by cases h : gi.guard <;> simp [h] at hgn ⊢
          have hsite_eq : gi.site = shflSites[si]?.getD 0 := by
            unfold shflSiteMatches at hsm
            cases hs : shflSites[si]? with
            | none => rw [hs] at hsm; cases hsm
            | some s0 => rw [hs] at hsm; simp only [Option.getD_some]; exact (beq_iff_eq.mp hsm).symm
          cases hmk : r.opnd mask with
          | const m =>
            rw [hmk] at hfp
            by_cases hm : (m == 4294967295) = true
            · simp only [hm, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
              have hm_eq : m = 4294967295 := beq_iff_eq.mp hm
              have hsh_vc := hshs _ List.mem_cons_self
              refine .shfl hPre hPost hg_none hsh
                (fun φ rf ⟨hφ, _, _⟩ => ⟨hφ ▸ hlt_si, hφ ▸ hsite_eq⟩)
                (fun φ th ⟨hφ, hpc, hd⟩ => ?_)
                (fun φ rf rf' ⟨hφ, hpc, hd⟩ hag hsp' => ?_)
              · refine ⟨?_, ?_⟩
                · intro mv hmv l hl
                  have hrm := hd.opnd henv.noInit mask
                  rw [hmk] at hrm
                  have hbits := (hrm m rfl).1
                  cases hv : th.eval mask with
                  | int z =>
                    rw [hv] at hbits
                    simp only [Val.bits?, Option.some.injEq] at hbits
                    simp only [Thread.int?, hv, Option.map_some, Option.some.injEq] at hmv
                    rw [← hmv, hbits, hm_eq]
                    exact fullMask_testBit_ext l hl
                  | _ => simp [Thread.int?, hv] at hmv
                · have hra := hd.opnd henv.noInit a
                  have hdir := (hsh_vc hpc).1 (th.eval a) hra
                  simpa [hφ] using hdir
              · refine ⟨by dsimp only; omega, hpc, fun τ k => ?_⟩
                have hsrc_reads : Reads env B32 (r.opnd a) (rf'.get d) := by
                  have hsp0 : sp si (rf'.get d) := by simpa [hφ] using hsp'
                  exact (hsh_vc hpc).2 (rf'.get d) hsp0
                have hr1 : (r.set ad B32 d.idx (r.opnd a)).Describes env rf' →
                    (match pr with | none => r.set ad B32 d.idx (r.opnd a) | some p => (r.set ad B32 d.idx (r.opnd a)).havoc [(.pred, p.idx)]).get τ k = .unknown ∨
                    (match pr with | none => r.set ad B32 d.idx (r.opnd a) | some p => (r.set ad B32 d.idx (r.opnd a)).havoc [(.pred, p.idx)]).get τ k = (r.set ad B32 d.idx (r.opnd a)).get τ k := by
                  intro _
                  cases pr with
                  | none => exact Or.inr rfl
                  | some p =>
                    rw [get_havoc_ext]
                    split_ifs
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                cases hpr : pr with
                | none =>
                  dsimp only
                  by_cases hkd : τ = B32 ∧ k = d.idx
                  · obtain ⟨rfl, rfl⟩ := hkd
                    unfold FpTree.set FpTree.get
                    split_ifs with hdrop
                    · rw [FpTree.getAt_setAt_unknown]; exact Reads.unknown env B32 _
                    · have hself := FpTree.getAt_setAt_self fpTreeFuel (keyCode B32 d.idx) (r.opnd a) r
                      split_ifs at hself with hu
                      · rw [hu]; exact Reads.unknown env B32 _
                      · rw [hself]; exact hsrc_reads
                  · have hne : keyCode B32 d.idx ≠ keyCode τ k := fun h => by
                      obtain ⟨h1, h2⟩ := keyCode_inj h; exact hkd ⟨h1.symm, h2.symm⟩
                    have hnot : (τ, k) ∉ gi.instr.dsts := by
                      rw [hsh, hpr]; simp [Instr.dsts]
                      intro h1 h2; exact hkd ⟨h1, h2⟩
                    have hrf_eq := hag τ ⟨k⟩ hnot
                    unfold FpTree.set FpTree.get
                    split_ifs
                    · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown r hne, hrf_eq]; exact hd τ k
                    · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ (r.opnd a) r hne, hrf_eq]; exact hd τ k
                | some p =>
                  dsimp only
                  rw [get_havoc_ext]
                  by_cases hkp : (τ, k) = (.pred, p.idx)
                  · simp [hkp]; exact Reads.unknown env τ _
                  · simp only [List.mem_singleton, hkp, ↓reduceIte]
                    by_cases hkd : τ = B32 ∧ k = d.idx
                    · obtain ⟨rfl, rfl⟩ := hkd
                      unfold FpTree.set FpTree.get
                      split_ifs with hdrop
                      · rw [FpTree.getAt_setAt_unknown]; exact Reads.unknown env B32 _
                      · have hself := FpTree.getAt_setAt_self fpTreeFuel (keyCode B32 d.idx) (r.opnd a) r
                        split_ifs at hself with hu
                        · rw [hu]; exact Reads.unknown env B32 _
                        · rw [hself]; exact hsrc_reads
                    · have hne : keyCode B32 d.idx ≠ keyCode τ k := fun h => by
                        obtain ⟨h1, h2⟩ := keyCode_inj h; exact hkd ⟨h1.symm, h2.symm⟩
                      have hnot : (τ, k) ∉ gi.instr.dsts := by
                        rw [hsh, hpr]; simp [Instr.dsts]
                        refine ⟨fun h1 h2 => hkd ⟨h1, h2⟩, fun h1 h2 => hkp (Prod.ext h1 h2)⟩
                      have hrf_eq := hag τ ⟨k⟩ hnot
                      unfold FpTree.set FpTree.get
                      split_ifs
                      · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown r hne, hrf_eq]; exact hd τ k
                      · rw [FpTree.getAt_setAt_ne fpTreeFuel _ _ (r.opnd a) r hne, hrf_eq]; exact hd τ k
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hfp; cases hfp
          | _ => rw [hmk] at hfp; cases hfp
        · simp only [htrk, Bool.false_eq_true, ↓reduceIte] at hfp
          by_cases hlt_si : si < shflSites.length
          · simp only [hlt_si, ↓reduceIte] at hfp; cases hfp
          · simp only [hlt_si, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
            refine .col hPre hPost (by rw [hsh]; rfl)
              (fun φ _ ⟨hφ, _, _⟩ hlt => absurd (hφ ▸ hlt) hlt_si)
              (fun φ rf ⟨hφ, hpc, hd⟩ _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩)
              (fun φ rf rf' ⟨hφ, hpc, hd⟩ hag => ⟨hφ, hpc, hd.havoc hag⟩)
              hasync_col
      · -- `.ld .global`
        rename_i t w dst a0 hld
        cases hfind : roHints.find? (·.site == gi.site) with
        | some rh =>
          rw [hfind] at hfp; dsimp only at hfp
          cases hvids : rh.varIds with
          | nil => rw [hvids] at hfp; cases hfp
          | cons vid rest =>
            cases rest with
            | cons _ _ => rw [hvids] at hfp; cases hfp
            | nil =>
              rw [hvids] at hfp; injection hfp with hfp; subst hfp
              have hro := hros _ List.mem_cons_self
              refine .step hPre hPost (by rw [hld]; rfl) ?_
              intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
              rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
              · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hld]; intro h; cases h) hex'
                have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                have hgpc := hguardPc hpc hd hgd
                rw [hld] at hex'
                obtain ⟨hsh_eq, hreg_t⟩ := exec_roLdGlobal_frameAll henv.noInit hd hgpc hro hmem hex'
                refine ⟨hsh_eq ▸ hmem, hsh_eq ▸ hinf, fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, ?_⟩⟩
                rw [hreg1]
                cases hg : gi.guard with
                | none => exact hreg_t
                | some gd =>
                  rw [hg] at hgd; simp only [Option.all_some] at hgd
                  have hrg := hd.reads_guard henv.noInit gd; rw [hgd] at hrg
                  exact FpTree.Describes.mergeAt hrg (fun _ => hreg_t) (fun h => by cases h)
                    (fun τ k hnot => by
                      have hnot' : (τ, k) ∉ (Instr.ld .global t w dst a0).dsts := by
                        simpa [Instr.dsts] using hnot
                      rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot']; exact hd τ k)
              · refine ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, ?_⟩⟩
                rw [hgn]
                have hrg := hd.reads_guard henv.noInit gd; rw [hgf] at hrg
                exact FpTree.Describes.mergeAt hrg (fun h => by cases h) (fun _ => hd) (fun τ k _ => hd τ k)
        | none =>
          rw [hfind] at hfp; injection hfp with hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by rw [hld]; rfl
          refine .step hPre hPost (by rw [hld]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hld]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hdst : gi.instr.dsts = [(.bits w, dst.idx)] := by rw [hld]; rfl
            exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th',
              fun _ => ⟨hφ, hpc, by rw [hreg1, ← hdst]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
      · -- `.ldv .global`
        rename_i t w dsts a0 hldv
        cases hfind : roHints.find? (·.site == gi.site) with
        | some rh =>
          rw [hfind] at hfp
          by_cases hlen : (rh.varIds.length == dsts.length) = true
          · simp only [hlen, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
            have hlen_eq : rh.varIds.length = dsts.length := beq_iff_eq.mp hlen
            have hro := hros _ List.mem_cons_self
            refine .step hPre hPost (by rw [hldv]; rfl) ?_
            intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
            rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
            · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hldv]; intro h; cases h) hex'
              have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
              have hgpc := hguardPc hpc hd hgd
              rw [hldv] at hex'
              obtain ⟨hsh_eq, hreg_t⟩ := exec_roLdvGlobal_frameAll hlen_eq henv.noInit hd hgpc hro hmem hex'
              refine ⟨hsh_eq ▸ hmem, hsh_eq ▸ hinf, fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, ?_⟩⟩
              rw [hreg1]
              cases hg : gi.guard with
              | none => exact hreg_t
              | some gd =>
                rw [hg] at hgd; simp only [Option.all_some] at hgd
                have hrg := hd.reads_guard henv.noInit gd; rw [hgd] at hrg
                exact FpTree.Describes.mergeAt hrg (fun _ => hreg_t) (fun h => by cases h)
                  (fun τ k hnot => by
                    have hnot' : (τ, k) ∉ (Instr.ldv .global t w dsts a0).dsts := by
                      simpa [Instr.dsts] using hnot
                    rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot']; exact hd τ k)
            · refine ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, ?_⟩⟩
              rw [hgn]
              have hrg := hd.reads_guard henv.noInit gd; rw [hgf] at hrg
              exact FpTree.Describes.mergeAt hrg (fun h => by cases h) (fun _ => hd) (fun τ k _ => hd τ k)
          · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hfp; cases hfp
        | none =>
          rw [hfind] at hfp; injection hfp with hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by rw [hldv]; rfl
          refine .step hPre hPost (by rw [hldv]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hldv]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hdst : gi.instr.dsts = dsts.map (fun d => (.bits w, d.idx)) := by rw [hldv]; rfl
            exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th',
              fun _ => ⟨hφ, hpc, by rw [hreg1, ← hdst]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
      · -- `.ld .generic`
        rename_i t w dst a0 hld
        by_cases hpbPos : (paramBytes > 0)
        · simp only [hpbPos, ↓reduceIte] at hfp
          have hpb' : paramBytes ≤ L.paramBytes ∧ ∀ p, M₀.rd p ≠ none → L.paramBytes ≤ p := by
            rcases hpb with h0 | hok
            · omega
            · exact hok
          cases haddr : r.addr a0 with
          | const off =>
            rw [haddr] at hfp; dsimp only at hfp
            by_cases hin : (decide (0 ≤ off) && decide (off.toNat + t.width.bytes ≤ paramBytes)) = true
            · simp only [hin, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
              refine .step hPre hPost (by rw [hld]; rfl) ?_
              intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
              rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
              · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hld]; intro h; cases h) hex'
                have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                rw [hld] at hex'
                obtain ⟨hsh_eq, hreg_t⟩ := exec_genericLdParam_frameAll henv hd haddr hin.1 (Nat.le_trans hin.2 hpb'.1) hex'
                refine ⟨hsh_eq ▸ hmem, hsh_eq ▸ hinf, fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, ?_⟩⟩
                rw [hreg1]
                cases hg : gi.guard with
                | none => exact hreg_t
                | some gd =>
                  rw [hg] at hgd; simp only [Option.all_some] at hgd
                  have hrg := hd.reads_guard henv.noInit gd; rw [hgd] at hrg
                  exact FpTree.Describes.mergeAt hrg (fun _ => hreg_t) (fun h => by cases h)
                    (fun τ k hnot => by
                      have hnot' : (τ, k) ∉ (Instr.ld .generic t w dst a0).dsts := by
                        simpa [Instr.dsts] using hnot
                      rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot']; exact hd τ k)
              · refine ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, ?_⟩⟩
                rw [hgn]
                have hrg := hd.reads_guard henv.noInit gd; rw [hgf] at hrg
                exact FpTree.Describes.mergeAt hrg (fun h => by cases h) (fun _ => hd) (fun τ k _ => hd τ k)
            · simp only [hin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
              have hng : isFootprintNonGlobal gi.instr = true := by rw [hld]; rfl
              refine .step hPre hPost (by rw [hld]; rfl) ?_
              intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
              rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
              · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hld]; intro h; cases h) hex'
                have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
                have hdst : gi.instr.dsts = [(.bits w, dst.idx)] := by rw [hld]; rfl
                exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th',
                  fun _ => ⟨hφ, hpc, by rw [hreg1, ← hdst]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)⟩⟩
              · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
          | _ =>
            rw [haddr] at hfp; dsimp only at hfp
            cases hfind : roHints.find? (·.site == gi.site) with
            | some rh =>
              rw [hfind] at hfp; dsimp only at hfp
              cases hvids : rh.varIds with
              | nil => rw [hvids] at hfp; cases hfp
              | cons vid rest =>
                cases rest with
                | cons _ _ => rw [hvids] at hfp; cases hfp
                | nil =>
                  rw [hvids] at hfp; injection hfp with hfp; subst hfp
                  have hro := hros _ List.mem_cons_self
                  refine .step hPre hPost (by rw [hld]; rfl) ?_
                  intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
                  rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
                  · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hld]; intro h; cases h) hex'
                    have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                    have hgpc := hguardPc hpc hd hgd
                    rw [hld] at hex'
                    obtain ⟨hsh_eq, hreg_t⟩ := exec_roLdGeneric_frameAll hpb'.2 henv.noInit hd hgpc (by rw [haddr]; exact hro) hmem hex'
                    refine ⟨hsh_eq ▸ hmem, hsh_eq ▸ hinf, fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, ?_⟩⟩
                    rw [hreg1]
                    cases hg : gi.guard with
                    | none => exact hreg_t
                    | some gd =>
                      rw [hg] at hgd; simp only [Option.all_some] at hgd
                      have hrg := hd.reads_guard henv.noInit gd; rw [hgd] at hrg
                      exact FpTree.Describes.mergeAt hrg (fun _ => hreg_t) (fun h => by cases h)
                        (fun τ k hnot => by
                          have hnot' : (τ, k) ∉ (Instr.ld .generic t w dst a0).dsts := by
                            simpa [Instr.dsts] using hnot
                          rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot']; exact hd τ k)
                  · refine ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, ?_⟩⟩
                    rw [hgn]
                    have hrg := hd.reads_guard henv.noInit gd; rw [hgf] at hrg
                    exact FpTree.Describes.mergeAt hrg (fun h => by cases h) (fun _ => hd) (fun τ k _ => hd τ k)
            | none =>
              rw [hfind] at hfp; injection hfp with hfp; subst hfp
              have hng : isFootprintNonGlobal gi.instr = true := by rw [hld]; rfl
              refine .step hPre hPost (by rw [hld]; rfl) ?_
              intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
              rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
              · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hld]; intro h; cases h) hex'
                have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
                have hdst : gi.instr.dsts = [(.bits w, dst.idx)] := by rw [hld]; rfl
                exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th',
                  fun _ => ⟨hφ, hpc, by rw [hreg1, ← hdst]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)⟩⟩
              · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
        · simp only [hpbPos, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by rw [hld]; rfl
          refine .step hPre hPost (by rw [hld]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hld]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hdst : gi.instr.dsts = [(.bits w, dst.idx)] := by rw [hld]; rfl
            exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th',
              fun _ => ⟨hφ, hpc, by rw [hreg1, ← hdst]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
      · -- `.ldv .generic`
        rename_i t w dsts a0 hldv
        by_cases hpbPos : (paramBytes > 0)
        · simp only [hpbPos, ↓reduceIte] at hfp
          have hpb' : paramBytes ≤ L.paramBytes ∧ ∀ p, M₀.rd p ≠ none → L.paramBytes ≤ p := by
            rcases hpb with h0 | hok
            · omega
            · exact hok
          cases haddr : r.addr a0 with
          | const off =>
            rw [haddr] at hfp; dsimp only at hfp
            by_cases hin : (decide (0 ≤ off) && decide (off.toNat + dsts.length * t.width.bytes ≤ paramBytes)) = true
            · simp only [hin, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
              refine .step hPre hPost (by rw [hldv]; rfl) ?_
              intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
              rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
              · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hldv]; intro h; cases h) hex'
                have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                rw [hldv] at hex'
                obtain ⟨hsh_eq, hreg_t⟩ := exec_genericLdvParam_frameAll henv hd haddr hin.1 (Nat.le_trans hin.2 hpb'.1) hex'
                refine ⟨hsh_eq ▸ hmem, hsh_eq ▸ hinf, fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, ?_⟩⟩
                rw [hreg1]
                cases hg : gi.guard with
                | none => exact hreg_t
                | some gd =>
                  rw [hg] at hgd; simp only [Option.all_some] at hgd
                  have hrg := hd.reads_guard henv.noInit gd; rw [hgd] at hrg
                  exact FpTree.Describes.mergeAt hrg (fun _ => hreg_t) (fun h => by cases h)
                    (fun τ k hnot => by
                      have hnot' : (τ, k) ∉ (Instr.ldv .generic t w dsts a0).dsts := by
                        simpa [Instr.dsts] using hnot
                      rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot']; exact hd τ k)
              · refine ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, ?_⟩⟩
                rw [hgn]
                have hrg := hd.reads_guard henv.noInit gd; rw [hgf] at hrg
                exact FpTree.Describes.mergeAt hrg (fun h => by cases h) (fun _ => hd) (fun τ k _ => hd τ k)
            · simp only [hin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
              have hng : isFootprintNonGlobal gi.instr = true := by rw [hldv]; rfl
              refine .step hPre hPost (by rw [hldv]; rfl) ?_
              intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
              rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
              · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hldv]; intro h; cases h) hex'
                have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
                have hdst : gi.instr.dsts = dsts.map (fun d => (.bits w, d.idx)) := by rw [hldv]; rfl
                exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th',
                  fun _ => ⟨hφ, hpc, by rw [hreg1, ← hdst]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)⟩⟩
              · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
          | _ =>
            rw [haddr] at hfp; dsimp only at hfp
            cases hfind : roHints.find? (·.site == gi.site) with
            | some rh =>
              rw [hfind] at hfp
              by_cases hlen : (!dsts.isEmpty && rh.varIds.length == dsts.length) = true
              · simp only [hlen, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at hlen
                have hne : 0 < dsts.length := by cases dsts with | nil => exact absurd rfl hlen.1 | cons _ _ => exact Nat.zero_lt_succ _
                have hro := hros _ List.mem_cons_self
                refine .step hPre hPost (by rw [hldv]; rfl) ?_
                intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
                rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
                · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hldv]; intro h; cases h) hex'
                  have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                  have hgpc := hguardPc hpc hd hgd
                  rw [hldv] at hex'
                  obtain ⟨hsh_eq, hreg_t⟩ := exec_roLdvGeneric_frameAll hpb'.2 hne hlen.2 henv.noInit hd hgpc (by rw [haddr]; exact hro) hmem hex'
                  refine ⟨hsh_eq ▸ hmem, hsh_eq ▸ hinf, fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, ?_⟩⟩
                  rw [hreg1]
                  cases hg : gi.guard with
                  | none => exact hreg_t
                  | some gd =>
                    rw [hg] at hgd; simp only [Option.all_some] at hgd
                    have hrg := hd.reads_guard henv.noInit gd; rw [hgd] at hrg
                    exact FpTree.Describes.mergeAt hrg (fun _ => hreg_t) (fun h => by cases h)
                      (fun τ k hnot => by
                        have hnot' : (τ, k) ∉ (Instr.ldv .generic t w dsts a0).dsts := by
                          simpa [Instr.dsts] using hnot
                        rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot']; exact hd τ k)
                · refine ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, ?_⟩⟩
                  rw [hgn]
                  have hrg := hd.reads_guard henv.noInit gd; rw [hgf] at hrg
                  exact FpTree.Describes.mergeAt hrg (fun h => by cases h) (fun _ => hd) (fun τ k _ => hd τ k)
              · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hfp; cases hfp
            | none =>
              rw [hfind] at hfp; injection hfp with hfp; subst hfp
              have hng : isFootprintNonGlobal gi.instr = true := by rw [hldv]; rfl
              refine .step hPre hPost (by rw [hldv]; rfl) ?_
              intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
              rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
              · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hldv]; intro h; cases h) hex'
                have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
                obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
                have hdst : gi.instr.dsts = dsts.map (fun d => (.bits w, d.idx)) := by rw [hldv]; rfl
                exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th',
                  fun _ => ⟨hφ, hpc, by rw [hreg1, ← hdst]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)⟩⟩
              · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
        · simp only [hpbPos, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by rw [hldv]; rfl
          refine .step hPre hPost (by rw [hldv]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hldv]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hdst : gi.instr.dsts = dsts.map (fun d => (.bits w, d.idx)) := by rw [hldv]; rfl
            exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th',
              fun _ => ⟨hφ, hpc, by rw [hreg1, ← hdst]; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
      · -- `.tmaStore`
        rename_i tm cs _ add hst
        injection hfp with hfp; subst hfp
        have hop := hops _ List.mem_cons_self
        refine .step hPre hPost (by rw [hst]; rfl) ?_
        intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
        rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
        · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hst]; intro h; cases h) hex'
          have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
          have hgpc := hguardPc hpc hd hgd
          rw [hst] at hex'
          have hdL := FpTree.Describes_iff_toFpRegs.mp hd
          have hopL : (SymTmaOp.store gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
              (r.toFpRegs.opnd tm) (cs.map r.toFpRegs.opnd) add).Valid env L AW AR := by
            have hmap : cs.map r.toFpRegs.opnd = cs.map r.opnd := List.map_congr_left fun x _ => FpTree.toFpRegs_opnd r x
            rw [FpTree.toFpRegs_opnd, hmap]; exact hop
          obtain ⟨hgl, hinf', hreg⟩ := exec_tmaStore_frame henv.noInit hdL hgpc hopL hinf hex'
          exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, by rw [hreg1, hreg]; exact hd⟩⟩
        · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd⟩⟩
      · -- `.tmaLoad`
        rename_i tm cs _ _ _ gather4 hld
        injection hfp with hfp; subst hfp
        have hop := hops _ List.mem_cons_self
        refine .step hPre hPost (by rw [hld]; rfl) ?_
        intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
        rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
        · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hld]; intro h; cases h) hex'
          have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
          have hgpc := hguardPc hpc hd hgd
          rw [hld] at hex'
          have hdL := FpTree.Describes_iff_toFpRegs.mp hd
          have hopL : (SymTmaOp.load gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
              (r.toFpRegs.opnd tm) (cs.map r.toFpRegs.opnd) gather4).Valid env L AW AR := by
            have hmap : cs.map r.toFpRegs.opnd = cs.map r.opnd := List.map_congr_left fun x _ => FpTree.toFpRegs_opnd r x
            rw [FpTree.toFpRegs_opnd, hmap]; exact hop
          obtain ⟨hgl, hinf', hreg⟩ := exec_tmaLoad_frame henv.noInit hdL hgpc hopL hinf hex'
          exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, by rw [hreg1, hreg]; exact hd⟩⟩
        · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd⟩⟩
      · -- `.bulkReduce`
        rename_i t d _ sz hbr
        cases hsz : r.opnd sz with
        | const sZ =>
          rw [hsz] at hfp; injection hfp with hfp; subst hfp
          have hop := hops _ List.mem_cons_self
          refine .step hPre hPost (by rw [hbr]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hbr]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            have hgpc := hguardPc hpc hd hgd
            rw [hbr] at hex'
            have hdL := FpTree.Describes_iff_toFpRegs.mp hd
            have hszL : r.toFpRegs.opnd sz = .const sZ := by rw [FpTree.toFpRegs_opnd]; exact hsz
            have hopL : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
                (r.toFpRegs.addr d) t.width ((sZ % 2 ^ 32).toNat / t.width.bytes)).Valid env L AW AR := by
              rw [FpTree.toFpRegs_addr]; exact hop
            obtain ⟨hgl, hinf', hreg⟩ := exec_bulkReduce_frame henv.noInit hdL hgpc hszL hopL hinf hex'
            exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, by rw [hreg1, hreg]; exact hd⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd⟩⟩
        | _ => rw [hsz] at hfp; cases hfp
      · -- `.st`
        rename_i sp0 t _ addr0 _ hst
        by_cases hsp : (sp0 == .global || sp0 == .generic) = true
        · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hop := hops _ List.mem_cons_self
          refine .step hPre hPost (by rw [hst]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hst]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            have hgpc := hguardPc hpc hd hgd
            rw [hst] at hex'
            have hsp' : sp0 = .global ∨ sp0 = .generic := by cases sp0 <;> simp at hsp ⊢
            have hdL := FpTree.Describes_iff_toFpRegs.mp hd
            have hopL : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
                (r.toFpRegs.addr addr0) t.width 1).Valid env L AW AR := by
              rw [FpTree.toFpRegs_addr]; exact hop
            obtain ⟨hmem', hinf', hreg⟩ := exec_stGlobal_frameAll hsp' henv.noInit hdL hgpc hopL hmem hinf hex'
            exact ⟨hmem', hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, by rw [hreg1, hreg]; exact hd⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd⟩⟩
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by
            rw [hst]; cases sp0 <;> simp [isFootprintNonGlobal] at hsp ⊢
          refine .step hPre hPost (by rw [hst]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hst]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hdst : gi.instr.dsts = [] := by rw [hst]; rfl
            refine ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, fun τ k => ?_⟩⟩
            rw [hreg1, exec_frame hex' (⟨k⟩ : Reg τ) (by rw [hdst]; simp)]; exact hd τ k
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd⟩⟩
      · -- `.stv`
        rename_i sp0 t _ addr0 vs hstv
        by_cases hsp : (sp0 == .global || sp0 == .generic) = true
        · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hop := hops _ List.mem_cons_self
          refine .step hPre hPost (by rw [hstv]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hstv]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            have hgpc := hguardPc hpc hd hgd
            rw [hstv] at hex'
            have hsp' : sp0 = .global ∨ sp0 = .generic := by cases sp0 <;> simp at hsp ⊢
            have hdL := FpTree.Describes_iff_toFpRegs.mp hd
            have hopL : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
                (r.toFpRegs.addr addr0) t.width vs.length).Valid env L AW AR := by
              rw [FpTree.toFpRegs_addr]; exact hop
            obtain ⟨hmem', hinf', hreg⟩ := exec_stvGlobal_frameAll hsp' henv.noInit hdL hgpc hopL hmem hinf hex'
            exact ⟨hmem', hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, by rw [hreg1, hreg]; exact hd⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd⟩⟩
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by
            rw [hstv]; cases sp0 <;> simp [isFootprintNonGlobal] at hsp ⊢
          refine .step hPre hPost (by rw [hstv]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hstv]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hdst : gi.instr.dsts = [] := by rw [hstv]; rfl
            refine ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, fun τ k => ?_⟩⟩
            rw [hreg1, exec_frame hex' (⟨k⟩ : Reg τ) (by rw [hdst]; simp)]; exact hd τ k
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd⟩⟩
      · -- `.atom`
        rename_i sp0 _ t d addr0 vs _ hatom
        by_cases hsp : (sp0 == .global || sp0 == .generic) = true
        · simp only [hsp, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hop := hops _ List.mem_cons_self
          refine .step hPre hPost (by rw [hatom]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hatom]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            have hgpc := hguardPc hpc hd hgd
            rw [hatom] at hex'
            have hsp' : sp0 = .global ∨ sp0 = .generic := by cases sp0 <;> simp at hsp ⊢
            have hdL := FpTree.Describes_iff_toFpRegs.mp hd
            have hopL : (SymTmaOp.memStore gi.site (match gi.guard with | none => pc | some g => r.guard g :: pc)
                (r.toFpRegs.addr addr0) t.width vs.length).Valid env L AW AR := by
              rw [FpTree.toFpRegs_addr]; exact hop
            obtain ⟨hmem', hinf', hregL⟩ := exec_atomGlobal_frameAll hsp' henv.noInit hdL hgpc hopL hmem hinf hex'
            have hreg : (r.havoc (d.map fun x => (.bits t.width, x.idx))).Describes env th1.regs := by
              intro τ k
              rw [get_havoc_ext]
              have h0 := hregL τ k
              rw [FpRegs.get_havoc, FpTree.toFpRegs_get] at h0
              exact h0
            exact ⟨hmem', hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, by rw [hreg1]; exact hreg⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
        · simp only [hsp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
          have hng : isFootprintNonGlobal gi.instr = true := by
            rw [hatom]; cases sp0 <;> simp [isFootprintNonGlobal] at hsp ⊢
          refine .step hPre hPost (by rw [hatom]; rfl) ?_
          intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
          rcases execG_next_cases_ext hex with ⟨_, th1, hex', hreg1, hst1⟩ | ⟨_, _, _, rfl, rfl⟩
          · have hst_eq := exec_status_eq_of_ne_ret_ext (by rw [hatom]; intro h; cases h) hex'
            have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
            obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
            have hreg : (r.havoc (d.map fun x => (.bits t.width, x.idx))).Describes env th1.regs := by
              rw [hatom] at hex'; exact hd.havoc (fun τ x hx => exec_frame hex' x hx)
            exact ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, by rw [hreg1]; exact hreg⟩⟩
          · exact ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩⟩
      · -- catch-all `i` (non-global, non-`.ret`, non-`.shfl .idx`)
        rename_i instr_i hnr hns _ _ _ _ _ _ _ _ _ _
        by_cases hng : isFootprintNonGlobal gi.instr = true
        · simp only [hng, ↓reduceIte] at hfp
          by_cases hcol : gi.instr.collective?.isSome = true
          · simp only [hcol, ↓reduceIte] at hfp
            by_cases hbad : (decide (si < shflSites.length) &&
                (gi.instr.collective? == some true && shflSiteMatches shflSites si gi.site)) = true
            · simp only [hbad, ↓reduceIte] at hfp; cases hfp
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
              refine .col hPre hPost hcol ?_
                (fun φ rf ⟨hφ, hpc, hd⟩ _ => ⟨hφ, hpc, hd.havoc (fun _ _ _ => rfl)⟩)
                (fun φ rf rf' ⟨hφ, hpc, hd⟩ hag => ⟨hφ, hpc, hd.havoc hag⟩)
                hasync_col
              intro φ rf ⟨hφ, _, _⟩ hlt
              subst hφ
              refine ⟨fun d pr a b c mk heq => hns d pr a b c mk heq, fun hal hsite => ?_⟩
              have hsm : shflSiteMatches shflSites φ gi.site = true := by
                unfold shflSiteMatches
                have hget : shflSites[φ]? = some (shflSites[φ]'hlt) := List.getElem?_eq_getElem hlt
                rw [hget] at hsite ⊢
                simp only [Option.getD_some] at hsite
                exact beq_iff_eq.mpr hsite.symm
              have hbad_t : (decide (φ < shflSites.length) &&
                  (gi.instr.collective? == some true && shflSiteMatches shflSites φ gi.site)) = true := by
                simp [hlt, hal, hsm]
              exact hbad hbad_t
          · simp only [hcol, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
            have hcol_none : gi.instr.collective? = none := by
              cases hc : gi.instr.collective? <;> simp [hc] at hcol ⊢
            refine .step hPre hPost hcol_none ?_
            intro φ th th' sh sh' ⟨hφ, hpc, hd⟩ hne_th hmem hinf hex
            rcases execG_next_cases_ext hex with ⟨hgd, th1, hex', hreg1, hst1⟩ | ⟨gd, hgn, hgf, rfl, rfl⟩
            · have hst_eq := exec_status_eq_of_ne_ret_ext hnr hex'
              have hne_th' : th'.status ≠ .exited := fun hx => hne_th (hst_eq.symm.trans (hst1.symm.trans hx))
              obtain ⟨hgl, hinf'⟩ := exec_nonGlobal_frame hng hinf hex'
              refine ⟨hgl ▸ hmem, hinf', fun hx => absurd hx hne_th', fun _ => ⟨hφ, hpc, ?_⟩⟩
              dsimp only; rw [hreg1]
              cases hg : gi.guard with
              | none => exact fpStepInstrT_sound henv hd hex'
              | some gd =>
                rw [hg] at hgd; simp only [Option.all_some] at hgd
                have hrg := hd.reads_guard henv.noInit gd; rw [hgd] at hrg
                exact FpTree.Describes.mergeAt hrg (fun _ => fpStepInstrT_sound henv hd hex') (fun h => by cases h)
                  (fun τ k hnot => by rw [exec_frame hex' (⟨k⟩ : Reg τ) hnot]; exact hd τ k)
            · refine ⟨hmem, hinf, fun hx => absurd hx hne_th, fun _ => ⟨hφ, hpc, ?_⟩⟩
              dsimp only; rw [hgn]
              have hrg := hd.reads_guard henv.noInit gd; rw [hgf] at hrg
              exact FpTree.Describes.mergeAt hrg (fun h => by cases h) (fun _ => hd) (fun τ k _ => hd τ k)
        · simp only [hng, Bool.false_eq_true, ↓reduceIte] at hfp; cases hfp
  | doWhile body c ih =>
    intro env r pc si out henv hass hdisj had hfp hops hros hshs hloops
    have hPre : ∀ φ, RegInv (𝕜 := 𝕜) ad (fun rf => φ = si ∧ pcHolds env pc ∧ r.Describes env rf) :=
      fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩
    simp only [fpExecStmtExtP] at hfp
    by_cases hng : stmtIsFootprintNonGlobal body = true
    · simp only [hng, ↓reduceIte] at hfp
      by_cases hhaz : (decide (si < shflSites.length) && !stmtNoPrefixHazard shflSites body) = true
      · simp only [hhaz, ↓reduceIte] at hfp; cases hfp
      · simp only [hhaz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
        have hdisj' := FpTree.disjoint_havoc hdisj (stmtDsts body)
        have hP' : ∀ φ, RegInv (𝕜 := 𝕜) ad (fun rf => φ = si ∧ pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf) :=
          fun _ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, (FpTree.Describes.regInv hdisj') rf rf' hag hd⟩
        have hbody_safe : SafeStmtExt L M₀ tid AW AR ad shflSites.length (fun φ => shflSites[φ]?.getD 0) sp
            (fun φ rf => φ = si ∧ pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf)
            (.doWhile body c)
            (fun φ rf => φ = si ∧ pcHolds env pc ∧ (r.havoc (stmtDsts body)).Describes env rf) :=
          safeStmtExt_of_nonGlobal hb32 (.doWhile body c) hng had hP'
            (fun φ _ ⟨hφ, _, _⟩ hlt => by
              subst hφ
              simp only [stmtNoPrefixHazard]
              cases hb : stmtNoPrefixHazard shflSites body with
              | true => rfl
              | false =>
                have : (decide (φ < shflSites.length) && !stmtNoPrefixHazard shflSites body) = true := by simp [hlt, hb]
                exact absurd this hhaz)
            (fun φ rf rf' hag ⟨hφ, hp, hd⟩ => ⟨hφ, hp, fun τ k => by
              rw [get_havoc_ext]
              split_ifs with hm
              · exact Reads.unknown env τ _
              · rw [hag τ ⟨k⟩ hm]
                have h0 := hd τ k
                rw [get_havoc_ext] at h0
                simpa [hm] using h0⟩)
        exact .conseq hPre hP' (fun φ rf ⟨hφ, hp, hd⟩ => ⟨hφ, hp, hd.havoc fun _ _ _ => rfl⟩) hbody_safe (fun _ _ h => h)
    · simp only [hng, Bool.false_eq_true, ↓reduceIte, bind, Option.bind_eq_some_iff] at hfp
      obtain ⟨site, _, hint, _, hfp⟩ := hfp
      let allVars := hint.iterVar :: hint.extraVars
      let rBase := (r.havoc (stmtDsts body)).havocKeys (hint.invModified.map Prod.fst)
      by_cases hnv : (!fpTreeNoIterVars allVars rBase) = true
      · simp only [allVars, rBase] at hnv; rw [hnv] at hfp; cases hfp
      simp only [allVars, rBase] at hnv; rw [Bool.eq_false_iff.mpr hnv] at hfp; simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      by_cases hpcv : (!(pc.all (symTermNoIterVars allVars))) = true
      · simp only [allVars] at hpcv; rw [hpcv] at hfp; cases hfp
      simp only [allVars] at hpcv; rw [Bool.eq_false_iff.mpr hpcv] at hfp; simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      by_cases hassv : (!(assumes.all fun p => symTermNoIterVars allVars p.1)) = true
      · simp only [allVars] at hassv; rw [hassv] at hfp; cases hfp
      simp only [allVars] at hassv; rw [Bool.eq_false_iff.mpr hassv] at hfp; simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      by_cases hinvv : (!(hint.invModified.all fun p => symTermNoIterVars hint.extraVars p.2)) = true
      · rw [hinvv] at hfp; cases hfp
      rw [Bool.eq_false_iff.mpr hinvv] at hfp; simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      by_cases hpostv : (!(hint.postModified.all fun p => symTermNoIterVars allVars p.2)) = true
      · simp only [allVars] at hpostv; rw [hpostv] at hfp; cases hfp
      simp only [allVars] at hpostv; rw [Bool.eq_false_iff.mpr hpostv] at hfp; simp only [Bool.false_eq_true, ↓reduceIte] at hfp
      obtain ⟨oBody, hoBody, hfp⟩ := Option.bind_eq_some_iff.mp hfp
      by_cases hsh_bad : (oBody.shflIdx != si || !oBody.shfls.isEmpty) = true
      · simp only [hsh_bad, ↓reduceIte] at hfp; cases hfp
      · simp only [hsh_bad, Bool.false_eq_true, ↓reduceIte] at hfp
        have hsi_body : oBody.shflIdx = si := by
          have h1 : (oBody.shflIdx != si) = false := by
            cases hb : (oBody.shflIdx != si) <;> simp [hb] at hsh_bad ⊢
          have h2 : (oBody.shflIdx == si) = true := by simpa [bne] using h1
          exact beq_iff_eq.mp h2
        have hsh_nil : oBody.shfls = [] := by
          have h1 : oBody.shfls.isEmpty = true := by
            cases hb : oBody.shfls.isEmpty <;> simp [hb] at hsh_bad ⊢
          exact List.isEmpty_iff.mp h1
        have hbp : (!oBody.exited && !FpTree.checkBasePreserved rBase oBody.regs) = false := by
          cases h1 : (!oBody.exited && !FpTree.checkBasePreserved rBase oBody.regs) with
          | false => rfl
          | true =>
            simp only [rBase] at h1
            rw [h1] at hfp; simp at hfp
        simp only [rBase] at hbp
        rw [hbp] at hfp
        simp only [Bool.false_eq_true, ↓reduceIte] at hfp
        let rOut := if hint.postModified.isEmpty then rBase else rBase.setMany ad hint.postModified
        have hout_eq : out = FpExecOutExt.mk rOut pc si oBody.exited [] [] []
              [if hint.postModified.isEmpty then
                 SymLoopVCExt.mk site hint.iterVar hint.extraVars pc r hint.invModified
                   oBody.regs (oBody.regs.guard c) oBody.exited oBody.ops oBody.roLoads oBody.loops
               else
                 SymLoopVCExt.mkPost site hint.iterVar hint.extraVars pc r hint.invModified
                   oBody.regs (oBody.regs.guard c) oBody.exited oBody.ops oBody.roLoads oBody.loops
                   hint.postModified] := by
          dsimp only [rOut]
          cases hpm : hint.postModified.isEmpty <;>
            (simp only [hpm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp ⊢; exact hfp.symm)
        subst hout_eq
        have hvc := hloops _ List.mem_cons_self
        have hnvT : ∀ v ∈ allVars, rBase.noVar (.iter v) = true := fun v hv => by
          have hall : fpTreeNoIterVars allVars rBase = true := by simpa [allVars, rBase] using hnv
          exact List.all_eq_true.mp hall v hv
        have hpcvT : ∀ g ∈ pc, symTermNoIterVars allVars g = true := fun g hg => by
          have hall : pc.all (symTermNoIterVars allVars) = true := by simpa [allVars] using hpcv
          exact List.all_eq_true.mp hall g hg
        have hassvT : ∀ p ∈ assumes, symTermNoIterVars allVars p.1 = true := fun p hp => by
          have hall : (assumes.all fun p => symTermNoIterVars allVars p.1) = true := by
            cases hb : (assumes.all fun p => symTermNoIterVars allVars p.1) with
            | true => rfl
            | false => simp [allVars, hb] at hassv
          exact List.all_eq_true.mp hall p hp
        have hinvvT : ∀ p ∈ hint.invModified, symTermNoIterVars hint.extraVars p.2 = true := fun p hp => by
          have hall : (hint.invModified.all fun p => symTermNoIterVars hint.extraVars p.2) = true := by simpa using hinvv
          exact List.all_eq_true.mp hall p hp
        have hdBase : rBase.Disjoint ad := FpTree.disjoint_havocKeys (FpTree.disjoint_havoc hdisj _) _
        have hdOutLoop : rOut.Disjoint ad := by
          dsimp only [rOut]; split_ifs
          · exact hdBase
          · exact FpTree.disjoint_setMany hdBase _
        have hdInv : (rBase.setMany ad hint.invModified).Disjoint ad := FpTree.disjoint_setMany hdBase _
        have hdBody : oBody.regs.Disjoint ad := fpExecStmtExtP_disjoint hdInv hoBody
        have hPost : ∀ φ, RegInv (𝕜 := 𝕜) ad
            (fun rf => if oBody.exited then False else φ = si ∧ pcHolds env pc ∧ rOut.Describes env rf) := by
          intro φ rf rf' hag h
          cases he : oBody.exited with
          | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                     exact ⟨h.1, h.2.1, (FpTree.Describes.regInv hdOutLoop) rf rf' hag h.2.2⟩
          | true => simp only [he, ↓reduceIte] at h ⊢
        have hvc_unif : pcHolds env pc →
            ∃ Inv : Nat → Prop,
              Inv 0 ∧
              (∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
                hint.invModified.lookup (tyCode τ, i) = some tInv →
                ∀ z, tInv.eval (updEnv env (.iter hint.iterVar) (some 0)) = some z →
                  (r.get τ i).eval env = some z) ∧
              (∀ k : Nat, Inv k →
                ∃ envK : Var → Option ℤ,
                  (∀ v, (∀ x ∈ allVars, v ≠ .iter x) → envK v = env v) ∧
                  envK (.iter hint.iterVar) = some (k : ℤ) ∧
                  (∀ op ∈ oBody.ops, op.Valid envK L AW AR) ∧
                  (∀ ro ∈ oBody.roLoads, ro.Valid envK M₀ AW) ∧
                  (∀ sl ∈ oBody.loops, sl.Valid envK L M₀ AW AR) ∧
                  (oBody.exited = false →
                    (oBody.regs.guard c).eval envK ≠ some 0 →
                    Inv (k + 1) ∧
                    ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
                      hint.invModified.lookup (tyCode τ, i) = some tInv →
                      ∀ z, tInv.eval (updEnv env (.iter hint.iterVar) (some ((k + 1 : Nat) : ℤ))) = some z →
                        (oBody.regs.get τ i).eval envK = some z) ∧
                  (hint.postModified.isEmpty = false →
                    oBody.exited = false →
                    (oBody.regs.guard c).eval envK ≠ some 1 →
                    ∀ (τ : Ty) (i : Nat) (tPost : SymTerm),
                      hint.postModified.lookup (tyCode τ, i) = some tPost →
                      ∀ z, tPost.eval env = some z →
                        (oBody.regs.get τ i).eval envK = some z)) := by
          intro hpc
          cases hpm : hint.postModified.isEmpty with
          | true =>
            simp only [hpm, ↓reduceIte] at hvc
            unfold SymLoopVCExt.Valid at hvc
            obtain ⟨Inv, h0, hE, hS⟩ := hvc hpc
            refine ⟨Inv, h0, hE, fun k hk => ?_⟩
            obtain ⟨envK, hagE, hkv, hopsK, hrosK, hloopsK, hbackK⟩ := hS k hk
            exact ⟨envK, hagE, hkv, hopsK, hrosK, hloopsK, hbackK, fun h => by cases h⟩
          | false =>
            simp only [hpm, Bool.false_eq_true, ↓reduceIte] at hvc
            unfold SymLoopVCExt.Valid at hvc
            obtain ⟨Inv, h0, hE, hS⟩ := hvc hpc
            refine ⟨Inv, h0, hE, fun k hk => ?_⟩
            obtain ⟨envK, hagE, hkv, hopsK, hrosK, hloopsK, hbackK, hpostK⟩ := hS k hk
            exact ⟨envK, hagE, hkv, hopsK, hrosK, hloopsK, hbackK, fun _ => hpostK⟩
        have hRegOutLoop : ∀ φ, RegInv (𝕜 := 𝕜) ad (fun rf => if oBody.exited then False else φ = si ∧ rOut.Describes env rf) := by
          intro φ rf rf' hag h
          cases he : oBody.exited with
          | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                     exact ⟨h.1, (FpTree.Describes.regInv hdOutLoop) rf rf' hag h.2⟩
          | true => simp only [he, ↓reduceIte] at h ⊢
        have hMain : pcHolds env pc →
            SafeStmtExt L M₀ tid AW AR ad shflSites.length (fun φ => shflSites[φ]?.getD 0) sp
              (fun φ rf => φ = si ∧ r.Describes env rf) (.doWhile body c)
              (fun φ rf => if oBody.exited then False else φ = si ∧ rOut.Describes env rf) := by
          intro hpc
          obtain ⟨Inv, hInv0, hEntry, hStep⟩ := hvc_unif hpc
          let I : Nat → RegFile 𝕜 → Prop := fun φ rf =>
            φ = si ∧ ∃ k : Nat, Inv k ∧ (rBase.setMany ad hint.invModified).Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf
          let I' : Nat → RegFile 𝕜 → Prop := fun φ rf =>
            if oBody.exited then False
            else φ = si ∧ ∃ (k : Nat) (envK : Var → Option ℤ),
              Inv k ∧
              (∀ v, (∀ x ∈ allVars, v ≠ .iter x) → envK v = env v) ∧
              envK (.iter hint.iterVar) = some (k : ℤ) ∧
              ((oBody.regs.guard c).eval envK ≠ some 0 →
                Inv (k + 1) ∧
                ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
                  hint.invModified.lookup (tyCode τ, i) = some tInv →
                  ∀ z, tInv.eval (updEnv env (.iter hint.iterVar) (some ((k + 1 : Nat) : ℤ))) = some z →
                    (oBody.regs.get τ i).eval envK = some z) ∧
              (hint.postModified.isEmpty = false →
                (oBody.regs.guard c).eval envK ≠ some 1 →
                ∀ (τ : Ty) (i : Nat) (tPost : SymTerm),
                  hint.postModified.lookup (tyCode τ, i) = some tPost →
                  ∀ z, tPost.eval env = some z →
                    (oBody.regs.get τ i).eval envK = some z) ∧
              oBody.regs.Describes envK rf
          have hRegI : ∀ φ, RegInv (𝕜 := 𝕜) ad (I φ) := fun _ rf rf' hag ⟨hφ, k, hk, hd⟩ =>
            ⟨hφ, k, hk, (FpTree.Describes.regInv hdInv) rf rf' hag hd⟩
          have hRegI' : ∀ φ, RegInv (𝕜 := 𝕜) ad (I' φ) := by
            intro φ rf rf' hag h
            dsimp only [I'] at h ⊢
            cases he : oBody.exited with
            | false =>
              simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
              obtain ⟨hφ, k, envK, hk, hagE, hkv, hback, hpe, hd⟩ := h
              exact ⟨hφ, k, envK, hk, hagE, hkv, hback, hpe, (FpTree.Describes.regInv hdBody) rf rf' hag hd⟩
            | true => simp only [he, ↓reduceIte] at h ⊢
          have hbody_k : ∀ k : Nat, SafeStmtExt L M₀ tid AW AR ad shflSites.length (fun φ => shflSites[φ]?.getD 0) sp
              (fun φ rf => Inv k ∧ (φ = si ∧ (rBase.setMany ad hint.invModified).Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf))
              body
              (fun φ rf => if oBody.exited then False else
                φ = si ∧ ∃ envK : Var → Option ℤ,
                  Inv k ∧
                  (∀ v, (∀ x ∈ allVars, v ≠ .iter x) → envK v = env v) ∧
                  envK (.iter hint.iterVar) = some (k : ℤ) ∧
                  ((oBody.regs.guard c).eval envK ≠ some 0 →
                    Inv (k + 1) ∧
                    ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
                      hint.invModified.lookup (tyCode τ, i) = some tInv →
                      ∀ z, tInv.eval (updEnv env (.iter hint.iterVar) (some ((k + 1 : Nat) : ℤ))) = some z →
                        (oBody.regs.get τ i).eval envK = some z) ∧
                  (hint.postModified.isEmpty = false →
                    (oBody.regs.guard c).eval envK ≠ some 1 →
                    ∀ (τ : Ty) (i : Nat) (tPost : SymTerm),
                      hint.postModified.lookup (tyCode τ, i) = some tPost →
                      ∀ z, tPost.eval env = some z →
                        (oBody.regs.get τ i).eval envK = some z) ∧
                  oBody.regs.Describes envK rf) := by
            intro k
            have hRegOut : ∀ φ, RegInv (𝕜 := 𝕜) ad
                (fun rf => if oBody.exited then False else
                  φ = si ∧ ∃ envK : Var → Option ℤ,
                    Inv k ∧
                    (∀ v, (∀ x ∈ allVars, v ≠ .iter x) → envK v = env v) ∧
                    envK (.iter hint.iterVar) = some (k : ℤ) ∧
                    ((oBody.regs.guard c).eval envK ≠ some 0 →
                      Inv (k + 1) ∧
                      ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
                        hint.invModified.lookup (tyCode τ, i) = some tInv →
                        ∀ z, tInv.eval (updEnv env (.iter hint.iterVar) (some ((k + 1 : Nat) : ℤ))) = some z →
                          (oBody.regs.get τ i).eval envK = some z) ∧
                    (hint.postModified.isEmpty = false →
                      (oBody.regs.guard c).eval envK ≠ some 1 →
                      ∀ (τ : Ty) (i : Nat) (tPost : SymTerm),
                        hint.postModified.lookup (tyCode τ, i) = some tPost →
                        ∀ z, tPost.eval env = some z →
                          (oBody.regs.get τ i).eval envK = some z) ∧
                    oBody.regs.Describes envK rf) := by
              intro φ rf rf' hag h
              cases he : oBody.exited with
              | false =>
                simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                obtain ⟨hφ, envK, hk, hagE, hkv, hback, hpe, hd⟩ := h
                exact ⟨hφ, envK, hk, hagE, hkv, hback, hpe, (FpTree.Describes.regInv hdBody) rf rf' hag hd⟩
              | true => simp only [he, ↓reduceIte] at h ⊢
            refine .conseq
              (fun φ rf rf' hag ⟨hk, hφ, hd⟩ => ⟨hk, hφ, (FpTree.Describes.regInv hdInv) rf rf' hag hd⟩)
              hRegOut (fun _ _ h => h)
              (SafeStmtExt.purePre (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, (FpTree.Describes.regInv hdInv) rf rf' hag hd⟩)
                hRegOut fun hk => ?_)
              (fun _ _ ⟨_, h⟩ => h)
            obtain ⟨envK, hagE, hkv, hopsK, hrosK, hloopsK, hbackK, hpostK⟩ := hStep k hk
            have henvK : FpEnvOk L tid envK := fpEnvOk_agree_nonIter henv hagE
            have hpcK : pcHolds envK pc := fun g hg => by
              rw [symTerm_eval_agree_ext hagE g (hpcvT g hg)]; exact hpc g hg
            have hassK : ∀ p ∈ assumes, p.1.eval envK = some (if p.2 then 1 else 0) := fun p hp => by
              rw [symTerm_eval_agree_ext hagE p.1 (hassvT p hp)]; exact hass p hp
            have hshsK : ∀ sh ∈ oBody.shfls, sh.Valid envK sp := by rw [hsh_nil]; intro _ h; cases h
            have hsBody := ih henvK hassK hdInv had hoBody hopsK hrosK hshsK hloopsK
            -- Transfer `(rBase.setMany ad hint.invModified).Describes` from `updEnv env iterVar k` to `envK`!
            have hagUpd : ∀ v, (∀ x ∈ hint.extraVars, v ≠ .iter x) →
                envK v = updEnv env (.iter hint.iterVar) (some (k : ℤ)) v := by
              intro v hv
              by_cases hvi : v = .iter hint.iterVar
              · subst hvi; simp [updEnv, hkv]
              · have hnot : ∀ x ∈ allVars, v ≠ .iter x := fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hrest
                  · exact hvi
                  · exact hv x hrest
                rw [hagE v hnot]; simp [updEnv, hvi]
            have hdesc_to_envK : ∀ rf : RegFile 𝕜,
                (rBase.setMany ad hint.invModified).Describes (updEnv env (.iter hint.iterVar) (some (k : ℤ))) rf →
                (rBase.setMany ad hint.invModified).Describes envK rf := by
              intro rf hd τ i
              cases hlk : hint.invModified.lookup (tyCode τ, i) with
              | none =>
                rw [setMany_get_none_ext hlk]
                have h0 := hd τ i; rw [setMany_get_none_ext hlk] at h0
                have hno_all : symTermNoIterVars allVars (rBase.get τ i) = true :=
                  List.all_eq_true.mpr fun v hv => by
                    have := FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter v) rBase (hnvT v hv)
                    simp [FpTree.get, this]
                have hno_iter : symTermHasVar (.iter hint.iterVar) (rBase.get τ i) = false :=
                  FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter hint.iterVar) rBase (hnvT hint.iterVar List.mem_cons_self)
                have heq : (rBase.get τ i).eval envK =
                    (rBase.get τ i).eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) := by
                  rw [symTerm_eval_agree_ext hagE _ hno_all,
                      symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) _ hno_iter]
                exact reads_of_eval_imp_ext (fun z hz => heq ▸ hz) h0
              | some tInv =>
                rcases setMany_get_mem_ext (ad := ad) (r := rBase) hlk with hu | hget
                · rw [hu]; exact Reads.unknown envK τ _
                · have h0 := hd τ i; rw [hget] at h0 ⊢
                  have hmem := list_lookup_mem_ext hlk
                  have hno_ex := hinvvT ((tyCode τ, i), tInv) hmem
                  have heq : tInv.eval envK = tInv.eval (updEnv env (.iter hint.iterVar) (some (k : ℤ))) :=
                    symTerm_eval_agree_ext hagUpd tInv hno_ex
                  exact reads_of_eval_imp_ext (fun z hz => heq ▸ hz) h0
            exact .conseq
              (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, (FpTree.Describes.regInv hdInv) rf rf' hag hd⟩)
              hRegOut
              (fun φ rf ⟨hφ, hd⟩ => ⟨hφ, hpcK, hdesc_to_envK rf hd⟩)
              hsBody
              (fun φ rf h => by
                cases he : oBody.exited with
                | false =>
                  simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  exact ⟨h.1.trans hsi_body, envK, hk, hagE, hkv, hbackK he, fun hpm => hpostK hpm he, h.2.2⟩
                | true => simp only [he, ↓reduceIte] at h ⊢)
          have hbody_ex : SafeStmtExt L M₀ tid AW AR ad shflSites.length (fun φ => shflSites[φ]?.getD 0) sp I body I' := by
            have hex := SafeStmtExt.existsPre hbody_k
            exact .conseq hRegI hRegI' (fun φ rf ⟨hφ, k, hk, hd⟩ => ⟨k, hk, hφ, hd⟩) hex fun φ rf ⟨k, h⟩ => by
              dsimp only [I']
              cases he : oBody.exited with
              | false =>
                simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢
                obtain ⟨hφ, envK, hk, hagE, hkv, hback, hpe, hd⟩ := h
                exact ⟨hφ, k, envK, hk, hagE, hkv, hback, hpe, hd⟩
              | true => simp only [he, ↓reduceIte] at h
          refine .doWhile (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩)
            hRegI hRegI' hRegOutLoop ?_ hbody_ex ?_ ?_
          · -- Entry (`k = 0`)
            intro φ rf ⟨hφ, hr⟩
            refine ⟨hφ, 0, hInv0, fun τ i => ?_⟩
            cases hlk : hint.invModified.lookup (tyCode τ, i) with
            | none =>
              rw [setMany_get_none_ext hlk]
              by_cases hu : rBase.get τ i = .unknown
              · rw [hu]; exact Reads.unknown _ _ _
              · have hnv_b := FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter hint.iterVar) rBase (hnvT hint.iterVar List.mem_cons_self)
                have hev : (rBase.get τ i).eval (updEnv env (.iter hint.iterVar) (some 0)) = (rBase.get τ i).eval env :=
                  symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) _ hnv_b
                have hrb : rBase.get τ i = r.get τ i := by
                  have hhk : ∀ (ks : List RegKey) (acc : FpTree),
                      (acc.havocKeys ks).get τ i = .unknown ∨ (acc.havocKeys ks).get τ i = acc.get τ i := by
                    intro ks
                    induction ks with
                    | nil => intro acc; exact Or.inr rfl
                    | cons k0 rest ihk =>
                      intro acc
                      have hstep : (acc.havocKeys (k0 :: rest)).get τ i =
                          ((acc.setAt fpTreeFuel (keyCodeRaw k0) .unknown).havocKeys rest).get τ i := rfl
                      rw [hstep]
                      rcases ihk (acc.setAt fpTreeFuel (keyCodeRaw k0) .unknown) with h0 | h1
                      · exact Or.inl h0
                      · by_cases heq : keyCodeRaw k0 = keyCode τ i
                        · rw [h1, FpTree.get, heq, FpTree.getAt_setAt_unknown]; exact Or.inl rfl
                        · rw [h1, FpTree.get, FpTree.getAt_setAt_ne fpTreeFuel _ _ .unknown acc heq]; exact Or.inr rfl
                  rcases hhk (hint.invModified.map Prod.fst) (r.havoc (stmtDsts body)) with h0 | h1
                  · exact absurd h0 hu
                  · rw [h1, get_havoc_ext]
                    split_ifs with hm
                    · rw [h1, get_havoc_ext] at hu; simp [hm] at hu
                    · rfl
                exact reads_of_eval_imp_ext (fun z hz => by rw [← hrb, ← hev]; exact hz) (hr τ i)
            | some tInv =>
              rcases setMany_get_mem_ext (ad := ad) (r := rBase) hlk with hu | hget
              · rw [hu]; exact Reads.unknown _ _ _
              · rw [hget]; exact reads_of_eval_imp_ext (hEntry τ i tInv hlk) (hr τ i)
          · -- Back-edge (`k → k + 1`)
            intro φ rf hI' hc
            dsimp only [I'] at hI'
            cases hex_b : oBody.exited with
            | true => simp [hex_b] at hI'
            | false =>
              simp only [hex_b, Bool.false_eq_true, ↓reduceIte] at hI'
              obtain ⟨hφ, k, envK, hk, hagE, hkv, hback, _, hbd⟩ := hI'
              have hbpT : FpTree.checkBasePreserved rBase oBody.regs = true := by simpa [hex_b] using hbp
              have henvK : FpEnvOk L tid envK := fpEnvOk_agree_nonIter henv hagE
              have hcond_ne : (oBody.regs.guard c).eval envK ≠ some 0 := by
                have hrg := hbd.reads_guard henvK.noInit c
                rw [hc] at hrg
                intro h0; have := hrg 0 h0; simp at this
              obtain ⟨hInvS, hBack⟩ := hback hcond_ne
              refine ⟨hφ, k + 1, hInvS, fun τ i => ?_⟩
              cases hlk : hint.invModified.lookup (tyCode τ, i) with
              | none =>
                rw [setMany_get_none_ext hlk]
                by_cases hu : rBase.get τ i = .unknown
                · rw [hu]; exact Reads.unknown _ _ _
                · have hnv_all : symTermNoIterVars allVars (rBase.get τ i) = true :=
                    List.all_eq_true.mpr fun v hv => by
                      have := FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter v) rBase (hnvT v hv)
                      simp [FpTree.get, this]
                  have hnv_b := FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter hint.iterVar) rBase (hnvT hint.iterVar List.mem_cons_self)
                  have hob := FpTree.checkBasePreserved_getAt fpTreeFuel (keyCode τ i) rBase oBody.regs hbpT hu
                  have heq : (rBase.get τ i).eval (updEnv env (.iter hint.iterVar) (some ((k + 1 : Nat) : ℤ))) =
                      (oBody.regs.get τ i).eval envK := by
                    have hob' : oBody.regs.get τ i = rBase.get τ i := hob
                    have hnv_b' : symTermHasVar (.iter hint.iterVar) (rBase.get τ i) = false := hnv_b
                    rw [hob', symTerm_eval_updEnv_of_not_hasVar (fun _ _ h => by cases h) _ hnv_b',
                        symTerm_eval_agree_ext hagE _ hnv_all]
                  exact reads_of_eval_imp_ext (fun z hz => heq ▸ hz) (hbd τ i)
              | some tInv =>
                rcases setMany_get_mem_ext (ad := ad) (r := rBase) hlk with hu | hget
                · rw [hu]; exact Reads.unknown _ _ _
                · rw [hget]; exact reads_of_eval_imp_ext (hBack τ i tInv hlk) (hbd τ i)
          · -- Exit (`c.holds rf = false`)
            intro φ rf hI' hc
            dsimp only [I'] at hI'
            cases hex_b : oBody.exited with
            | true => simp [hex_b] at hI'
            | false =>
              simp only [hex_b, Bool.false_eq_true, ↓reduceIte] at hI' ⊢
              obtain ⟨hφ, k, envK, _, hagE, _, _, hpe, hbd⟩ := hI'
              have hbpT : FpTree.checkBasePreserved rBase oBody.regs = true := by simpa [hex_b] using hbp
              have henvK : FpEnvOk L tid envK := fpEnvOk_agree_nonIter henv hagE
              have hcond_ne1 : (oBody.regs.guard c).eval envK ≠ some 1 := by
                have hrg := hbd.reads_guard henvK.noInit c
                rw [hc] at hrg
                intro h1; have := hrg 1 h1; simp at this
              have hbase_read : ∀ (τ : Ty) (i : Nat), Reads env τ (rBase.get τ i) (rf.get ⟨i⟩) := fun τ i => by
                by_cases hu : rBase.get τ i = .unknown
                · rw [hu]; exact Reads.unknown _ _ _
                · have hnv_all : symTermNoIterVars allVars (rBase.get τ i) = true :=
                    List.all_eq_true.mpr fun v hv => by
                      have := FpTree.noVar_getAt fpTreeFuel (keyCode τ i) (.iter v) rBase (hnvT v hv)
                      simp [FpTree.get, this]
                  have hob := FpTree.checkBasePreserved_getAt fpTreeFuel (keyCode τ i) rBase oBody.regs hbpT hu
                  have heq : (rBase.get τ i).eval env = (oBody.regs.get τ i).eval envK := by
                    have hob' : oBody.regs.get τ i = rBase.get τ i := hob
                    rw [hob', symTerm_eval_agree_ext hagE _ hnv_all]
                  exact reads_of_eval_imp_ext (fun z hz => heq ▸ hz) (hbd τ i)
              refine ⟨hφ, fun τ i => ?_⟩
              dsimp only [rOut]
              cases hpm : hint.postModified.isEmpty with
              | true =>
                simp only [↓reduceIte]
                exact hbase_read τ i
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hlk : hint.postModified.lookup (tyCode τ, i) with
                | none =>
                  rw [setMany_get_none_ext hlk]
                  exact hbase_read τ i
                | some tPost =>
                  rcases setMany_get_mem_ext (ad := ad) (r := rBase) hlk with hu | hget
                  · rw [hu]; exact Reads.unknown _ _ _
                  · rw [hget]; exact reads_of_eval_imp_ext (hpe hpm hcond_ne1 τ i tPost hlk) (hbd τ i)
        exact .conseq hPre hPost (fun φ rf ⟨hφ, hpc, hd⟩ => ⟨hpc, hφ, hd⟩)
          (SafeStmtExt.purePre (fun _ rf rf' hag ⟨hφ, hd⟩ => ⟨hφ, (FpTree.Describes.regInv hdisj) rf rf' hag hd⟩)
            hRegOutLoop hMain)
          (fun φ rf ⟨hpc, h⟩ => by
            cases he : oBody.exited with
            | false => simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ⟨h.1, hpc, h.2⟩
            | true => simp only [he, ↓reduceIte] at h ⊢)

/-- Backward-compatible soundness of `fpExecStmtExt` (`fpExecStmtExtP 0`) into `SafeStmtExt`. -/
theorem fpExecStmtExt_sound {L : Launch 𝕜} {M₀ : Mem 𝕜} {tid : Nat}
    {AW AR : Addr → Width → Prop} {ad : List (Ty × Nat)}
    {hints : List FpLoopHintExt} {assumes : List (SymTerm × Bool)}
    {roHints : List FpRoLoadHint} {shflSites : List Nat}
    {sp : Nat → Val 𝕜 → Prop}
    (hb32 : ∀ p ∈ ad, p.1 = B32)
    (s : Stmt) {env : Var → Option ℤ} {r : FpTree} {pc : List SymTerm} {si : Nat}
    {out : FpExecOutExt}
    (henv : FpEnvOk L tid env)
    (hass : ∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0))
    (hdisj : r.Disjoint ad)
    (had : ∀ p ∈ stmtAsyncDsts s, p ∈ ad)
    (hfp : fpExecStmtExt ad hints assumes roHints shflSites r pc si s = some out)
    (hops : ∀ op ∈ out.ops, op.Valid env L AW AR)
    (hros : ∀ ro ∈ out.roLoads, ro.Valid env M₀ AW)
    (hshs : ∀ sh ∈ out.shfls, sh.Valid env sp)
    (hloops : ∀ vc ∈ out.loops, vc.Valid env L M₀ AW AR) :
    SafeStmtExt L M₀ tid AW AR ad shflSites.length (fun φ => shflSites[φ]?.getD 0) sp
      (fun φ rf => φ = si ∧ pcHolds env pc ∧ r.Describes env rf) s
      (fun φ rf => if out.exited then False else φ = out.shflIdx ∧ pcHolds env out.pc ∧ out.regs.Describes env rf) :=
  fpExecStmtExtP_sound hb32 (Or.inl rfl) s henv hass hdisj had hfp hops hros hshs hloops

private theorem asyncOpAllowed_mono_ad {AW AR : Addr → Width → Prop} {ad₁ ad₂ : List (Ty × Nat)}
    (hsub : ∀ p ∈ ad₁, p ∈ ad₂) {op : AsyncOp}
    (h : AsyncOpAllowed AW AR ad₁ op) : AsyncOpAllowed AW AR ad₂ op := by
  cases op <;> simp only [AsyncOpAllowed] at h ⊢ <;> first | exact h | exact fun r hr => hsub _ (h r hr)

/-! ## 5. Top-Level Grid-Execution Soundness Theorems from `fpExecStmtExt` -/

/-- Top-level concrete multi-CTA `SGridStep*` exact-cell-width frame & footprint soundness theorem
from `fpExecStmtExt` with uniform `hints`, `assumes`, `roHints`, and `shflSites`.
Deduplicates `stmtAsyncDsts body` internally via `.eraseDups` for fast kernel `rfl`. -/
theorem sgrid_footprint_of_fpExecExt_noPairStraddle {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop}
    {hints : List FpLoopHintExt} {assumes : List (SymTerm × Bool)}
    {roHints : List FpRoLoadHint} {shflSites : List Nat}
    {sp : Fin m → Nat → Nat → Val 𝕜 → Prop}
    {out : FpExecOutExt}
    (hfp : fpExecStmtExt (stmtAsyncDsts body).eraseDups hints assumes roHints shflSites .empty [] 0 body = some out)
    (hdone : out.exited = false → shflSites.length ≤ out.shflIdx)
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      FpEnvOk (L.cta c.val) i.val env ∧
      (∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
      (∀ op ∈ out.ops, op.Valid env (L.cta c.val) AW AR) ∧
      (∀ ro ∈ out.roLoads, ro.Valid env M₀ AW) ∧
      (∀ sh ∈ out.shfls, sh.Valid env (sp c (i.val / 32))) ∧
      (∀ vc ∈ out.loops, vc.Valid env (L.cta c.val) M₀ AW AR))
    (hm8 : M₀.CellsLe8)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + cellBytes M₀ a ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  let ad := (stmtAsyncDsts body).eraseDups
  have hb32 : ∀ p ∈ ad, p.1 = B32 := fun p hp =>
    stmtAsyncDsts_all_b32 body p (List.mem_eraseDups.mp hp)
  have had : ∀ p ∈ stmtAsyncDsts body, p ∈ ad := fun p hp => List.mem_eraseDups.mpr hp
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmtExt (L.cta c.val) M₀ i.val AW AR ad
        shflSites.length (fun φ => shflSites[φ]?.getD 0) (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => shflSites.length ≤ φ) := by
    intro c i
    obtain ⟨env, hok, hass, hops, hros, hshs, hloops⟩ := henv c i
    have hs := fpExecStmtExt_sound hb32 body hok hass (FpTree.disjoint_empty ad) had hfp hops hros hshs hloops
    refine .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun φ rf hφ => ⟨hφ, pcHolds_nil env, FpTree.Describes.empty env rf⟩) hs ?_
    intro φ rf hpost
    cases he : out.exited with
    | true => simp [he] at hpost
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hpost
      rw [hpost.1]; exact hdone he
  obtain ⟨_, hinv⟩ := sgrid_ext_sound
    (Kw := fun _ _ => shflSites.length)
    (ss := fun _ _ φ => shflSites[φ]?.getD 0)
    (sp := sp) hb32 hm8 hsafe g hsteps
  refine ⟨fun a hfar hnp => (hinv.mem.atCell a hfar hnp).rd_eq,
          fun a hfar hnp => hinv.mem.rd_eq_of_far8 hm8 hfar hnp,
          fun c op hop => asyncOpAllowed_mono_ad (fun p hp => List.mem_eraseDups.mp hp) (hinv.inflight c op hop)⟩

/-- Per-warp top-level concrete multi-CTA `SGridStep*` exact-cell-width frame & footprint soundness
theorem from `fpExecStmtExt`, allowing each CTA `c` and warp `w = i.val / 32` to have its own
`hints`, `assumes`, `roHints`, `shflSites`, and symbolic execution output `out` (e.g. warp-specialized
kernels where producer warps and math warps execute different `shfl.sync.idx` sequences). -/
theorem sgrid_footprint_of_fpExecExt_perWarp {m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop}
    {hints : Fin m → Nat → List FpLoopHintExt}
    {assumes : Fin m → Nat → List (SymTerm × Bool)}
    {roHints : Fin m → Nat → List FpRoLoadHint}
    {shflSites : Fin m → Nat → List Nat}
    {sp : Fin m → Nat → Nat → Val 𝕜 → Prop}
    {out : Fin m → Nat → FpExecOutExt}
    (hfp : ∀ (c : Fin m) (w : Nat),
      fpExecStmtExt (stmtAsyncDsts body).eraseDups (hints c w) (assumes c w) (roHints c w) (shflSites c w)
        .empty [] 0 body = some (out c w))
    (hdone : ∀ (c : Fin m) (w : Nat), (out c w).exited = false → (shflSites c w).length ≤ (out c w).shflIdx)
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      let w := i.val / 32
      FpEnvOk (L.cta c.val) i.val env ∧
      (∀ p ∈ assumes c w, p.1.eval env = some (if p.2 then 1 else 0)) ∧
      (∀ op ∈ (out c w).ops, op.Valid env (L.cta c.val) AW AR) ∧
      (∀ ro ∈ (out c w).roLoads, ro.Valid env M₀ AW) ∧
      (∀ sh ∈ (out c w).shfls, sh.Valid env (sp c w)) ∧
      (∀ vc ∈ (out c w).loops, vc.Valid env (L.cta c.val) M₀ AW AR))
    (hm8 : M₀.CellsLe8)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + cellBytes M₀ a ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  let ad := (stmtAsyncDsts body).eraseDups
  have hb32 : ∀ p ∈ ad, p.1 = B32 := fun p hp =>
    stmtAsyncDsts_all_b32 body p (List.mem_eraseDups.mp hp)
  have had : ∀ p ∈ stmtAsyncDsts body, p ∈ ad := fun p hp => List.mem_eraseDups.mpr hp
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmtExt (L.cta c.val) M₀ i.val AW AR ad
        (shflSites c (i.val / 32)).length (fun φ => (shflSites c (i.val / 32))[φ]?.getD 0) (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => (shflSites c (i.val / 32)).length ≤ φ) := by
    intro c i
    obtain ⟨env, hok, hass, hops, hros, hshs, hloops⟩ := henv c i
    have hs := fpExecStmtExt_sound hb32 body hok hass (FpTree.disjoint_empty ad) had (hfp c (i.val / 32)) hops hros hshs hloops
    refine .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun φ rf hφ => ⟨hφ, pcHolds_nil env, FpTree.Describes.empty env rf⟩) hs ?_
    intro φ rf hpost
    cases he : (out c (i.val / 32)).exited with
    | true => simp [he] at hpost
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hpost
      rw [hpost.1]; exact hdone c (i.val / 32) he
  obtain ⟨_, hinv⟩ := sgrid_ext_sound
    (Kw := fun c w => (shflSites c w).length)
    (ss := fun c w φ => (shflSites c w)[φ]?.getD 0)
    (sp := sp) hb32 hm8 hsafe g hsteps
  refine ⟨fun a hfar hnp => (hinv.mem.atCell a hfar hnp).rd_eq,
          fun a hfar hnp => hinv.mem.rd_eq_of_far8 hm8 hfar hnp,
          fun c op hop => asyncOpAllowed_mono_ad (fun p hp => List.mem_eraseDups.mp hp) (hinv.inflight c op hop)⟩

/-- Top-level concrete multi-CTA `SGridStep*` exact-cell-width frame & footprint soundness theorem
from `fpExecStmtExtP paramBytes` (supporting generic `.param` window loads and generic read-only
global loads for inlined `cvta.param` device functions). -/
theorem sgrid_footprint_of_fpExecExtP_noPairStraddle {paramBytes m n : Nat} {L : Launch 𝕜} {body : Stmt}
    {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    {AW AR : Addr → Width → Prop}
    {hints : List FpLoopHintExt} {assumes : List (SymTerm × Bool)}
    {roHints : List FpRoLoadHint} {shflSites : List Nat}
    {sp : Fin m → Nat → Nat → Val 𝕜 → Prop}
    {out : FpExecOutExt}
    (hpb : paramBytes ≤ L.paramBytes)
    (hgl_above : ∀ p, M₀.rd p ≠ none → L.paramBytes ≤ p)
    (hfp : fpExecStmtExtP paramBytes (stmtAsyncDsts body).eraseDups hints assumes roHints shflSites .empty [] 0 body = some out)
    (hdone : out.exited = false → shflSites.length ≤ out.shflIdx)
    (henv : ∀ (c : Fin m) (i : Fin n), ∃ env : Var → Option ℤ,
      FpEnvOk (L.cta c.val) i.val env ∧
      (∀ p ∈ assumes, p.1.eval env = some (if p.2 then 1 else 0)) ∧
      (∀ op ∈ out.ops, op.Valid env (L.cta c.val) AW AR) ∧
      (∀ ro ∈ out.roLoads, ro.Valid env M₀ AW) ∧
      (∀ sh ∈ out.shfls, sh.Valid env (sp c (i.val / 32))) ∧
      (∀ vc ∈ out.loops, vc.Valid env (L.cta c.val) M₀ AW AR))
    (hm8 : M₀.CellsLe8)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + cellBytes M₀ a ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ a,
      (∀ b w, AW b w → b + w.bytes ≤ a ∨ a + 8 ≤ b) →
      (∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩) →
      g.global.rd a = M₀.rd a) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed AW AR (stmtAsyncDsts body) op) := by
  let ad := (stmtAsyncDsts body).eraseDups
  have hb32 : ∀ p ∈ ad, p.1 = B32 := fun p hp =>
    stmtAsyncDsts_all_b32 body p (List.mem_eraseDups.mp hp)
  have had : ∀ p ∈ stmtAsyncDsts body, p ∈ ad := fun p hp => List.mem_eraseDups.mpr hp
  have hsafe : ∀ (c : Fin m) (i : Fin n),
      SafeStmtExt (L.cta c.val) M₀ i.val AW AR ad
        shflSites.length (fun φ => shflSites[φ]?.getD 0) (sp c (i.val / 32))
        (fun φ _ => φ = 0) body (fun φ _ => shflSites.length ≤ φ) := by
    intro c i
    obtain ⟨env, hok, hass, hops, hros, hshs, hloops⟩ := henv c i
    have hcta_pb : (L.cta c.val).paramBytes = L.paramBytes := by
      unfold Launch.cta; split_ifs <;> rfl
    have hs := fpExecStmtExtP_sound hb32
      (Or.inr ⟨hcta_pb ▸ hpb, fun p hp => hcta_pb ▸ hgl_above p hp⟩)
      body hok hass (FpTree.disjoint_empty ad) had hfp hops hros hshs hloops
    refine .conseq (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun φ rf hφ => ⟨hφ, pcHolds_nil env, FpTree.Describes.empty env rf⟩) hs ?_
    intro φ rf hpost
    cases he : out.exited with
    | true => simp [he] at hpost
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hpost
      rw [hpost.1]; exact hdone he
  obtain ⟨_, hinv⟩ := sgrid_ext_sound
    (Kw := fun _ _ => shflSites.length)
    (ss := fun _ _ φ => shflSites[φ]?.getD 0)
    (sp := sp) hb32 hm8 hsafe g hsteps
  refine ⟨fun a hfar hnp => (hinv.mem.atCell a hfar hnp).rd_eq,
          fun a hfar hnp => hinv.mem.rd_eq_of_far8 hm8 hfar hnp,
          fun c op hop => asyncOpAllowed_mono_ad (fun p hp => List.mem_eraseDups.mp hp) (hinv.inflight c op hop)⟩

end ExecExt

end PtxSem.Symbolic.Reconstruct.FootprintCertExt
