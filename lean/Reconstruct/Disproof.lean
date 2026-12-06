import Reconstruct.StructuralCert
import Reconstruct.SummaryTactic
import Reconstruct.DlfDrf.Summary

/-!
# Reusable ProofCore-Only Disproof Helpers

Concrete memory constructors, parameter-lookup lemmas, `MemIntFits` discharges, and
concrete-thread symbolic evaluation bridges for standalone counterexample disproofs
under `proofs/<Library>/<kernel>/<inst_dir>/Disproof/Disproof.lean`.

Zero `Check`, zero `SMT/cvc5`, zero `ErrorBound` imports — 100% inside `ProofCore`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PtxSem.Symbolic.Reconstruct.Disproof

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert

/-- Fill `n` cells starting at `base` with stride `step` bytes, each holding `c`. -/
def writeRange {𝕜 : Type} (m : Mem 𝕜) (base step : Nat) (c : Cell 𝕜) : Nat → Mem 𝕜
  | 0 => m
  | n + 1 => (writeRange m base step c n).wr (base + n * step) (some c)

theorem rd_writeRange_hit {𝕜 : Type} (m : Mem 𝕜) (base step : Nat) (c : Cell 𝕜) (hstep : 0 < step) :
    ∀ (n k : Nat), k < n → (writeRange m base step c n).rd (base + k * step) = some c
  | 0, _, hk => nomatch hk
  | n + 1, k, hk => by
    dsimp only [writeRange]
    by_cases hkn : k = n
    · subst hkn; exact Mem.rd_wr_eq _ _ _
    · have hne : base + n * step ≠ base + k * step := by
        intro heq
        have : n * step = k * step := Nat.add_left_cancel heq
        exact hkn (Nat.eq_of_mul_eq_mul_right hstep this).symm
      rw [Mem.rd_wr_ne _ _ hne]
      exact rd_writeRange_hit m base step c hstep n k (by omega)

theorem rd_writeRange_cases {𝕜 : Type} (m : Mem 𝕜) (base step : Nat) (c : Cell 𝕜) :
    ∀ (n a : Nat), (writeRange m base step c n).rd a = some c ∨ (writeRange m base step c n).rd a = m.rd a
  | 0, _ => Or.inr rfl
  | n + 1, a => by
    dsimp only [writeRange]
    by_cases heq : base + n * step = a
    · subst heq; exact Or.inl (Mem.rd_wr_eq _ _ _)
    · rw [Mem.rd_wr_ne _ _ heq]; exact rd_writeRange_cases m base step c n a

theorem rd_writeRange_outside {𝕜 : Type} (m : Mem 𝕜) (base step : Nat) (c : Cell 𝕜) (hstep : 0 < step) :
    ∀ (n a : Nat), (a < base ∨ base + n * step ≤ a) →
      (writeRange m base step c n).rd a = m.rd a
  | 0, _, _ => rfl
  | n + 1, a, hout => by
    dsimp only [writeRange]
    have hmul : (n + 1) * step = n * step + step := Nat.succ_mul n step
    have hne : base + n * step ≠ a := by omega
    rw [Mem.rd_wr_ne _ _ hne]
    exact rd_writeRange_outside m base step c hstep n a (by omega)

/-- Write a concrete list of `(addr, cell)` pairs on top of base memory `m` (head takes precedence). -/
def writeCells {𝕜 : Type} (m : Mem 𝕜) : List (Addr × Cell 𝕜) → Mem 𝕜
  | [] => m
  | (a, c) :: rest => (writeCells m rest).wr a (some c)

theorem rd_writeCells_lookup {𝕜 : Type} (m : Mem 𝕜) :
    ∀ (l : List (Addr × Cell 𝕜)) (a : Addr),
      (writeCells m l).rd a = (l.lookup a).orElse (fun _ => m.rd a)
  | [], a => rfl
  | (b, c) :: rest, a => by
    dsimp only [writeCells, List.lookup]
    by_cases h : (a == b) = true
    · have hab : b = a := (beq_iff_eq.mp h).symm
      subst hab; rw [h, Mem.rd_wr_eq]; rfl
    · have hf : (a == b) = false := Bool.eq_false_iff.mpr h
      have hne : b ≠ a := fun heq => h (beq_iff_eq.mpr heq.symm)
      rw [hf, Mem.rd_wr_ne _ _ hne, rd_writeCells_lookup m rest a]

/-- Write parameter cells into an empty parameter memory. -/
def writeParams {𝕜 : Type} (l : List (Addr × Cell 𝕜)) : Mem 𝕜 :=
  writeCells Mem.empty l

theorem rd_writeParams_lookup {𝕜 : Type} (l : List (Addr × Cell 𝕜)) (a : Addr) :
    (writeParams l).rd a = l.lookup a := by
  unfold writeParams
  rw [rd_writeCells_lookup, Mem.rd_empty]
  cases l.lookup a <;> rfl

theorem load_of_rd_some {𝕜 : Type} {m : Mem 𝕜} {a : Addr} {w : Width} {v : Val 𝕜}
    (h : m.rd a = some ⟨w, v⟩) : MemRead.load m a w = some v := by
  unfold MemRead.load MemRead.cellAt?; rw [Mem.memRead_rd, h]; simp

theorem intAt?_of_rd_int {𝕜 : Type} {m : Mem 𝕜} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) :
    MemRead.load m a w = some (.int z) ∧ MemRead.intAt? m a w = some z := by
  have hl := load_of_rd_some h; exact ⟨hl, by simp [MemRead.intAt?, hl]⟩

theorem paramFits_of_rd_int {𝕜 : Type} {L : Launch 𝕜} {off : Addr} {w : Width} {z : ℤ}
    (h : L.param.rd off = some ⟨w, .int z⟩) (hz0 : 0 ≤ z) (hz1 : z < 2 ^ w.bits) :
    ParamFits L off w ∧ 0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have hi := (intAt?_of_rd_int h).2
  exact ⟨by simp [ParamFits, hi],
    by simp [paramInt, Mem.intAt?, hi, hz0],
    by simp [paramInt, Mem.intAt?, hi, hz1]⟩

/-- Any memory whose populated cells are all numeric (`.num fmt x`) satisfies `MemIntFits`. -/
theorem memIntFits_of_rd_num {𝕜 : Type} (m : Mem 𝕜)
    (hrd_num : ∀ (b : Addr) (c : Cell 𝕜), m.rd b = some c →
      ∃ fmt x, c.v = .num fmt x) :
    MemIntFits m := by
  intro a w z hload
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val 𝕜)}, (o1 <|> o2) = some (.int z) →
      o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases hrd : m.rd a with
    | none => simp [hrd] at h1
    | some c =>
      obtain ⟨fmt, x, hcv⟩ := hrd_num a c hrd
      rw [hrd] at h1
      cases c with | mk cw cv =>
        dsimp only at hcv; subst hcv
        by_cases hweq : cw = w <;> simp [hweq] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? m a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? m (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases hrd : m.rd (a - a % cw.bytes) with
          | none => simp [hrd] at hfn
          | some c =>
            obtain ⟨fmt, x, hcv⟩ := hrd_num _ c hrd
            rw [hrd] at hfn
            cases c with | mk cw' cv =>
              dsimp only at hcv; subst hcv
              by_cases hcw : cw' = cw <;> simp [hcw, Val.partAt, Val.intSliceAt] at hfn
        · have h5_unfold : MemRead.loadParts m 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw'
                  let v2 ← MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5

/-- General `MemIntFits` for memories containing both numeric cells and bounded integer cells
(such as `cu_seqlens`, `cache_seqlens`, `block_table`) of any width. -/
theorem memIntFits_of_rd_bounded {𝕜 : Type} (m : Mem 𝕜)
    (hrd : ∀ (b : Addr) (c : Cell 𝕜), m.rd b = some c →
      (∃ fmt x, c.v = .num fmt x) ∨
      (∃ z, c.v = .int z ∧ 0 ≤ z ∧ z < 2 ^ c.w.bits)) :
    MemIntFits m := by
  intro a w z hload
  unfold MemRead.load at hload
  have hor_split : ∀ {o1 o2 : Option (Val 𝕜)}, (o1 <|> o2) = some (.int z) →
      o1 = some (.int z) ∨ o2 = some (.int z) := by
    intro o1 o2 h; cases o1 with | none => exact Or.inr h | some v => exact Or.inl h
  rcases hor_split hload with h1 | h2345
  · unfold MemRead.cellAt? at h1; rw [Mem.memRead_rd] at h1
    cases h : m.rd a with
    | none => simp [h] at h1
    | some c =>
      rw [h] at h1
      cases c with | mk cw cv =>
        rcases hrd a ⟨cw, cv⟩ h with ⟨fmt, x, hcv⟩ | ⟨z', hcv, h0, hlt⟩
        · dsimp only at hcv; subst hcv; by_cases hweq : cw = w <;> simp [hweq] at h1
        · dsimp only at hcv h0 hlt; subst hcv
          by_cases hweq : cw = w
          · subst hweq; simp at h1; subst h1; exact ⟨h0, hlt⟩
          · simp [hweq] at h1
  · rcases hor_split h2345 with h2 | h345
    · split_ifs at h2; simp only [Option.some.injEq, Val.int.injEq] at h2; subst h2; cases w <;> decide
    · rcases hor_split h345 with h3 | h45
      · cases hw : w.half? with
        | none => simp [hw] at h3
        | some hw' =>
          simp only [hw, Option.bind_eq_bind, Option.bind_some] at h3
          cases hlo : MemRead.cellAt? m a hw' <;> simp only [hlo, Option.bind_some, Option.bind_none, reduceCtorEq] at h3
          cases hhi : MemRead.cellAt? m (a + hw'.bytes) hw' <;> simp [hhi] at h3
      · rcases hor_split h45 with h4 | h5
        · obtain ⟨_, ⟨d, cw⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp h4
          have hmem_w : (d, cw) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : ∃ d', d = d' + 1 := by
            cases w <;> simp only [Width.wider, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem_w <;>
              rcases hmem_w with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
          obtain ⟨d', rfl⟩ := hd_pos
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn; rw [Mem.memRead_rd] at hfn
          cases h : m.rd (a - a % cw.bytes) with
          | none => simp [h] at hfn
          | some c =>
            rw [h] at hfn
            cases c with | mk cw' cv =>
              rcases hrd _ ⟨cw', cv⟩ h with ⟨fmt, x, hcv⟩ | ⟨z', hcv, _, _⟩
              · dsimp only at hcv; subst hcv; by_cases hcw : cw' = cw <;> simp [hcw, Val.partAt, Val.intSliceAt] at hfn
              · dsimp only at hcv; subst hcv
                by_cases hcw : cw' = cw
                · simp [hcw, Val.partAt, Val.intSliceAt] at hfn
                  rcases hfn with ⟨_, rfl⟩
                  have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
                  exact ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩
                · simp [hcw] at hfn
        · have h5_unfold : MemRead.loadParts m 4 a w =
              (do let hw' ← w.half?
                  let v1 ← MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw'
                  let v2 ← MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw'
                  pure (v1.pair v2)) := rfl
          rw [h5_unfold] at h5
          cases hw : w.half? with
          | none => simp [hw] at h5
          | some hw' =>
            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h5
            cases hp1 : (MemRead.cellAt? m a hw' <|> MemRead.loadParts m 3 a hw') <;>
              simp only [hp1, Option.bind_some, Option.bind_none, reduceCtorEq] at h5
            cases hp2 : (MemRead.cellAt? m (a + hw'.bytes) hw' <|> MemRead.loadParts m 3 (a + hw'.bytes) hw') <;>
              simp [hp2] at h5

/-- Build a pure integer evaluation environment for a concrete `(ctaid, tid, iter, params, initCells)`. -/
def mkConcreteEnv (ctaid : Dim3) (tid : Nat) (iter : Option ℤ)
    (params : List (Nat × Width × ℤ)) (cells : List (ℤ × Width × ℤ) := []) : Var → Option ℤ
  | .tid => some (tid : ℤ)
  | .sreg .ctaidX => some (ctaid.x : ℤ)
  | .sreg .ctaidY => some (ctaid.y : ℤ)
  | .sreg .ctaidZ => some (ctaid.z : ℤ)
  | .iter 0 => iter
  | .param off w => (params.find? (fun p => p.1 == off && p.2.1 == w)).map (·.2.2)
  | .initCell a w => (cells.find? (fun p => p.1 == a && p.2.1 == w)).map (·.2.2)
  | _ => none

/-- Build a pure integer evaluation environment including grid dimensions `nctaid`. -/
def mkConcreteEnvGrid (nctaid ctaid : Dim3) (tid : Nat) (iter : Option ℤ)
    (params : List (Nat × Width × ℤ)) (cells : List (ℤ × Width × ℤ) := []) : Var → Option ℤ
  | .tid => some (tid : ℤ)
  | .sreg .ctaidX => some (ctaid.x : ℤ)
  | .sreg .ctaidY => some (ctaid.y : ℤ)
  | .sreg .ctaidZ => some (ctaid.z : ℤ)
  | .sreg .nctaidX => some (nctaid.x : ℤ)
  | .sreg .nctaidY => some (nctaid.y : ℤ)
  | .sreg .nctaidZ => some (nctaid.z : ℤ)
  | .iter 0 => iter
  | .param off w => (params.find? (fun p => p.1 == off && p.2.1 == w)).map (·.2.2)
  | .initCell a w => (cells.find? (fun p => p.1 == a && p.2.1 == w)).map (·.2.2)
  | _ => none

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, k, v, h => by
    dsimp only [List.lookup] at h
    cases hk : (k == a) with
    | true =>
      rw [hk] at h; simp only [Option.some.injEq] at h; subst h
      have : k = a := beq_iff_eq.mp hk
      subst this; exact List.Mem.head _
    | false =>
      rw [hk] at h
      exact List.Mem.tail _ (mem_of_lookup_eq_some h)

/-- `evalVal_of_eval` specialized to `cutIterEnv` when `cells` is empty (no `initCell` reads). -/
theorem evalInt_of_mkConcreteEnv {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]
    {L : Launch 𝕜} {M : Mem 𝕜}
    {ctaid : Dim3} {tid : Nat} {loop : Option LoopSummary} {iterVal : Nat}
    {iterOpt : Option ℤ} (hiter : ∀ z, iterOpt = some z → (cutIterEnv zeroCutVal L ctaid tid loop iterVal) (.iter 0) = some (.int z))
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    {u : SymTerm} {z : ℤ}
    (hev : u.eval (mkConcreteEnv ctaid tid iterOpt params []) = some z) :
    evalInt (cutIterEnv zeroCutVal L ctaid tid loop iterVal) M u = some z := by
  have hagrees : ∀ (v : Var) (z' : ℤ),
      mkConcreteEnv ctaid tid iterOpt params [] v = some z' →
      (cutIterEnv zeroCutVal L ctaid tid loop iterVal) v = some (.int z') := by
    intro v z' hv
    cases v with
    | tid =>
      simp [mkConcreteEnv] at hv; subst hv
      cases loop <;> rfl
    | sreg r =>
      cases r <;> simp [mkConcreteEnv] at hv <;> (subst hv; cases loop <;> rfl)
    | iter d =>
      cases d with
      | zero => exact hiter z' hv
      | succ _ => simp [mkConcreteEnv] at hv
    | param off w =>
      dsimp only [mkConcreteEnv] at hv
      obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
      obtain ⟨rfl, rfl⟩ := hbeq
      cases loop <;> exact hparams p hmem
    | _ => simp [mkConcreteEnv] at hv
  have hcell_ok : ∀ (a : ℤ) (w : Width) (z' : ℤ),
      mkConcreteEnv ctaid tid iterOpt params [] (.initCell a w) = some z' →
      0 ≤ a ∧ M.load a.toNat w = some (.int z') := by
    intro a w z' hv; simp [mkConcreteEnv] at hv
  have hv := SymTerm.evalVal_of_eval M hagrees hcell_ok u hev
  simp [evalInt, hv]

/-- Whether `x` contains a bare `SymTerm.var (.initCell _ _)` leaf (symbolic execution only emits
`Fn1.initCell`, never `Var.initCell` as a `SymTerm.var`). -/
def hasInitCellVar : SymTerm → Bool
  | .const _ | .unknown => false
  | .var (.initCell _ _) => true
  | .var _ => false
  | .app1 _ a => hasInitCellVar a
  | .app2 _ a b => hasInitCellVar a || hasInitCellVar b
  | .app3 (.familyReadOf ..) _ _ _ => true
  | .app3 _ a b c => hasInitCellVar a || hasInitCellVar b || hasInitCellVar c

private theorem evalVal_eq_of_non_initCell {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]
    {M : Mem 𝕜} :
    ∀ {x : SymTerm} {e1 e2 : Var → Option (Val 𝕜)},
      (∀ v, (∀ a w, v ≠ .initCell a w) → e1 v = e2 v) →
      hasInitCellVar x = false →
      x.evalVal e1 M = x.evalVal e2 M
  | .const _, _, _, _, _ => rfl
  | .unknown, _, _, _, _ => rfl
  | .var v, _, _, hag, hx => by
    cases v with
    | initCell _ _ => simp [hasInitCellVar] at hx
    | _ => exact hag _ (fun _ _ h => by cases h)
  | .app1 f a, _, _, hag, hx => by
    simp only [hasInitCellVar] at hx
    simp only [SymTerm.evalVal, evalVal_eq_of_non_initCell hag hx]
  | .app2 f a b, e1, e2, hag, hx => by
    simp only [hasInitCellVar, Bool.or_eq_false_iff] at hx
    simp only [SymTerm.evalVal, evalVal_eq_of_non_initCell hag hx.1, evalVal_eq_of_non_initCell hag hx.2]
    cases a.evalVal e2 M with
    | none => rfl
    | some u =>
      cases b.evalVal e2 M with
      | none => rfl
      | some v =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases f with
        | initElem t w =>
          cases u <;> cases v <;> try rfl
          simp only [Fn2.evalVal]
          cases t with
          | tmap a =>
            simp only [TensorRef.cell, hag (.tmapBase a) (fun _ _ h => by cases h),
              hag (.tmapStride a 1) (fun _ _ h => by cases h)]
          | ptr p ss =>
            cases ss with
            | nil => simp only [TensorRef.cell, hag (.param p .w64) (fun _ _ h => by cases h)]
            | cons s1 rest =>
              cases rest with
              | nil => rfl
              | cons s2 rest2 =>
                cases rest2 with
                | nil =>
                  simp only [TensorRef.cell, hag (.param p .w64) (fun _ _ h => by cases h),
                    hag (.param s1 .w32) (fun _ _ h => by cases h), hag (.param s2 .w32) (fun _ _ h => by cases h)]
                | cons _ _ => rfl
        | cutValue s w =>
          cases u <;> cases v <;> try rfl
          exact hag (.cutAt s _ _) (fun _ _ h => by cases h)
        | readOf g s p =>
          cases u <;> cases v <;> try rfl
          exact hag (.readAt g s p _ _) (fun _ _ h => by cases h)
        | carried s r w =>
          cases u <;> cases v <;> try rfl
          exact hag (.carriedAt s r w _ _) (fun _ _ h => by cases h)
        | _ => cases u <;> cases v <;> rfl
  | .app3 f a b c, e1, e2, hag, hx => by
    cases f with
    | familyReadOf _ _ _ => simp [hasInitCellVar] at hx
    | reduce op k =>
      simp only [hasInitCellVar, Bool.or_eq_false_iff] at hx
      have ha := evalVal_eq_of_non_initCell (M := M) hag hx.1.1
      have hb := evalVal_eq_of_non_initCell (M := M) hag hx.1.2
      have hc := evalVal_eq_of_non_initCell (M := M) hag hx.2
      have hbody : ∀ z : ℤ,
          c.evalVal (fun v => if v == Var.bound k then some (.int z) else e1 v) M =
          c.evalVal (fun v => if v == Var.bound k then some (.int z) else e2 v) M := fun z =>
        evalVal_eq_of_non_initCell (fun v hv => by
          by_cases hvb : (v == Var.bound k) = true
          · simp [hvb]
          · simp [hvb, hag v hv]) hx.2
      have hmma : ∀ u v : Val 𝕜, Fn2.mmaSum.evalVal e1 M u v = Fn2.mmaSum.evalVal e2 M u v :=
        fun u v => by cases u <;> cases v <;> rfl
      cases op <;> simp only [SymTerm.evalVal, ha, hb, hc, hbody, hmma]
    | wgElemOf g s p =>
      simp only [hasInitCellVar, Bool.or_eq_false_iff] at hx
      have ha := evalVal_eq_of_non_initCell (M := M) hag hx.1.1
      have hb := evalVal_eq_of_non_initCell (M := M) hag hx.1.2
      have hc := evalVal_eq_of_non_initCell (M := M) hag hx.2
      simp only [SymTerm.evalVal, ha, hb, hc]
      cases a.evalVal e2 M with
      | none => rfl
      | some u =>
        cases b.evalVal e2 M with
        | none => rfl
        | some v =>
          cases c.evalVal e2 M with
          | none => rfl
          | some w =>
            simp only [Option.bind_eq_bind, Option.bind_some]
            cases u <;> cases v <;> cases w <;> try rfl
            exact hag (.wgElemAt g s p _ _ _) (fun _ _ h => by cases h)
    | _ =>
      simp only [hasInitCellVar, Bool.or_eq_false_iff] at hx
      have ha := evalVal_eq_of_non_initCell (M := M) hag hx.1.1
      have hb := evalVal_eq_of_non_initCell (M := M) hag hx.1.2
      have hc := evalVal_eq_of_non_initCell (M := M) hag hx.2
      simp only [SymTerm.evalVal, ha, hb, hc]

/-- `evalVal_of_eval` specialized to `cutIterEnv` with both concrete `params` and concrete
`initCell` entries (e.g. `cu_seqlens_q`, `cu_seqlens_k`, `block_table`). -/
theorem evalInt_of_mkConcreteEnv_cells {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]
    {L : Launch 𝕜} {M : Mem 𝕜}
    {ctaid : Dim3} {tid : Nat} {loop : Option LoopSummary} {iterVal : Nat}
    {iterOpt : Option ℤ} (hiter : ∀ z, iterOpt = some z → (cutIterEnv zeroCutVal L ctaid tid loop iterVal) (.iter 0) = some (.int z))
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    {cells : List (ℤ × Width × ℤ)}
    (hcells : ∀ c ∈ cells, 0 ≤ c.1 ∧ MemRead.load M c.1.toNat c.2.1 = some (.int c.2.2))
    {u : SymTerm} {z : ℤ}
    (hno : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnv ctaid tid iterOpt params cells) = some z) :
    evalInt (cutIterEnv zeroCutVal L ctaid tid loop iterVal) M u = some z := by
  let envBase := cutIterEnv zeroCutVal L ctaid tid loop iterVal
  let envV' : Var → Option (Val 𝕜) := fun v =>
    match v with
    | .initCell a w => (mkConcreteEnv ctaid tid iterOpt params cells (.initCell a w)).map .int
    | _ => envBase v
  have hagrees : ∀ (v : Var) (z' : ℤ),
      mkConcreteEnv ctaid tid iterOpt params cells v = some z' →
      envV' v = some (.int z') := by
    intro v z' hv
    cases v with
    | tid =>
      simp [mkConcreteEnv] at hv; subst hv
      dsimp only [envV', envBase]; cases loop <;> rfl
    | sreg r =>
      cases r <;> simp [mkConcreteEnv] at hv <;> (subst hv; dsimp only [envV', envBase]; cases loop <;> rfl)
    | iter d =>
      cases d with
      | zero => exact hiter z' hv
      | succ _ => simp [mkConcreteEnv] at hv
    | param off w =>
      dsimp only [mkConcreteEnv] at hv
      obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
      obtain ⟨rfl, rfl⟩ := hbeq
      dsimp only [envV', envBase]; cases loop <;> exact hparams p hmem
    | initCell a w =>
      dsimp only [envV']; rw [hv]; rfl
    | _ => simp [mkConcreteEnv] at hv
  have hcell_ok : ∀ (a : ℤ) (w : Width) (z' : ℤ),
      mkConcreteEnv ctaid tid iterOpt params cells (.initCell a w) = some z' →
      0 ≤ a ∧ M.load a.toNat w = some (.int z') := by
    intro a w z' hv
    dsimp only [mkConcreteEnv] at hv
    obtain ⟨c, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
    obtain ⟨rfl, rfl⟩ := hbeq
    exact hcells c hmem
  have hv := SymTerm.evalVal_of_eval M hagrees hcell_ok u hev
  have heq : u.evalVal envV' M = u.evalVal envBase M :=
    evalVal_eq_of_non_initCell (fun v hne => by
      cases v with
      | initCell a w => exact absurd rfl (hne a w)
      | _ => rfl) hno
  rw [heq] at hv
  simp [evalInt, envBase, hv]

/-- `evalVal_of_eval` specialized to `cutIterEnv` with `nctaid`, concrete `params`, and concrete `initCell` entries. -/
theorem evalInt_of_mkConcreteEnvGrid_cells {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]
    {L : Launch 𝕜} {M : Mem 𝕜}
    {ctaid : Dim3} {tid : Nat} {loop : Option LoopSummary} {iterVal : Nat}
    {iterOpt : Option ℤ} (hiter : ∀ z, iterOpt = some z → (cutIterEnv zeroCutVal L ctaid tid loop iterVal) (.iter 0) = some (.int z))
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    {cells : List (ℤ × Width × ℤ)}
    (hcells : ∀ c ∈ cells, 0 ≤ c.1 ∧ MemRead.load M c.1.toNat c.2.1 = some (.int c.2.2))
    {u : SymTerm} {z : ℤ}
    (hno : hasInitCellVar u = false)
    (hev : u.eval (mkConcreteEnvGrid L.nctaid ctaid tid iterOpt params cells) = some z) :
    evalInt (cutIterEnv zeroCutVal L ctaid tid loop iterVal) M u = some z := by
  let envBase := cutIterEnv zeroCutVal L ctaid tid loop iterVal
  let envV' : Var → Option (Val 𝕜) := fun v =>
    match v with
    | .initCell a w => (mkConcreteEnvGrid L.nctaid ctaid tid iterOpt params cells (.initCell a w)).map .int
    | _ => envBase v
  have hagrees : ∀ (v : Var) (z' : ℤ),
      mkConcreteEnvGrid L.nctaid ctaid tid iterOpt params cells v = some z' →
      envV' v = some (.int z') := by
    intro v z' hv
    cases v with
    | tid =>
      simp [mkConcreteEnvGrid] at hv; subst hv
      dsimp only [envV', envBase]; cases loop <;> rfl
    | sreg r =>
      cases r <;> simp [mkConcreteEnvGrid] at hv <;> (subst hv; dsimp only [envV', envBase]; cases loop <;> rfl)
    | iter d =>
      cases d with
      | zero => exact hiter z' hv
      | succ _ => simp [mkConcreteEnvGrid] at hv
    | param off w =>
      dsimp only [mkConcreteEnvGrid] at hv
      obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
      obtain ⟨rfl, rfl⟩ := hbeq
      dsimp only [envV', envBase]; cases loop <;> exact hparams p hmem
    | initCell a w =>
      dsimp only [envV']; rw [hv]; rfl
    | _ => simp [mkConcreteEnvGrid] at hv
  have hcell_ok : ∀ (a : ℤ) (w : Width) (z' : ℤ),
      mkConcreteEnvGrid L.nctaid ctaid tid iterOpt params cells (.initCell a w) = some z' →
      0 ≤ a ∧ M.load a.toNat w = some (.int z') := by
    intro a w z' hv
    dsimp only [mkConcreteEnvGrid] at hv
    obtain ⟨c, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
    have hmem := List.mem_of_find?_eq_some hfind
    have hbeq := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
    obtain ⟨rfl, rfl⟩ := hbeq
    exact hcells c hmem
  have hv := SymTerm.evalVal_of_eval M hagrees hcell_ok u hev
  have heq : u.evalVal envV' M = u.evalVal envBase M :=
    evalVal_eq_of_non_initCell (fun v hne => by
      cases v with
      | initCell a w => exact absurd rfl (hne a w)
      | _ => rfl) hno
  rw [heq] at hv
  simp [evalInt, envBase, hv]

/-- Existential wrapper for a single large range memory (e.g. `n = 2^41`) so `Classical.choose`
keeps the memory opaque to kernel reduction and never unrolls `writeRange`. -/
theorem exists_mem_of_range {𝕜 : Type} (base step : Nat) (c : Cell 𝕜) (hstep : 0 < step) (n : Nat) :
    ∃ m : Mem 𝕜,
      (∀ k < n, m.rd (base + k * step) = some c) ∧
      (∀ a, m.rd a = some c ∨ m.rd a = none) :=
  ⟨writeRange Mem.empty base step c n,
   rd_writeRange_hit Mem.empty base step c hstep n,
   fun a => (rd_writeRange_cases Mem.empty base step c n a).imp_right (·.trans (Mem.rd_empty a))⟩

/-- Existential wrapper for a large range memory overlaid with concrete integer cells
(e.g. `cu_seqlens`, `cache_seqlens`, `block_table`) whose addresses lie outside the range. -/
theorem exists_mem_of_range_and_cells {𝕜 : Type}
    (base step : Nat) (c : Cell 𝕜) (hstep : 0 < step) (n : Nat)
    (cells : List (Addr × Cell 𝕜))
    (hdisj : ∀ p ∈ cells, p.1 < base ∨ base + n * step ≤ p.1) :
    ∃ m : Mem 𝕜,
      (∀ k < n, m.rd (base + k * step) = some c) ∧
      (∀ a, cells.lookup a ≠ none → m.rd a = cells.lookup a) ∧
      (∀ a, m.rd a = some c ∨ (∃ p ∈ cells, m.rd a = some p.2) ∨ m.rd a = none) := by
  refine ⟨writeCells (writeRange Mem.empty base step c n) cells, ?_, ?_, ?_⟩
  · intro k hk
    rw [rd_writeCells_lookup]
    have hnone : cells.lookup (base + k * step) = none := by
      cases hlk : cells.lookup (base + k * step) with
      | none => rfl
      | some v =>
        have hmem := mem_of_lookup_eq_some hlk
        have hk_lt : k * step < n * step := Nat.mul_lt_mul_of_pos_right hk hstep
        rcases hdisj (base + k * step, v) hmem with h1 | h2
        · exfalso; exact Nat.not_lt_of_ge (Nat.le_add_right base (k * step)) h1
        · exfalso; exact Nat.not_le_of_gt (Nat.add_lt_add_left hk_lt base) h2
    rw [hnone]
    exact rd_writeRange_hit Mem.empty base step c hstep n k hk
  · intro a hne
    rw [rd_writeCells_lookup]
    cases hlk : cells.lookup a with
    | none => exact absurd hlk hne
    | some v => rfl
  · intro a
    rw [rd_writeCells_lookup]
    cases hlk : cells.lookup a with
    | some v =>
      exact Or.inr (Or.inl ⟨(a, v), mem_of_lookup_eq_some hlk, rfl⟩)
    | none =>
      rcases rd_writeRange_cases Mem.empty base step c n a with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (h.trans (Mem.rd_empty a)))

/-! ## Generic PTX Warp-Collective Projection for `DlfSummary` -/

section DlfWarp

open PtxSem.Symbolic.Reconstruct.DlfDrf

/-- Extract the per-round participant counts of each named barrier (`bar.sync id, cnt` /
`bar.arrive id, cnt`) from a thread's evaluated `(barId, cnt, isArrive)` events, collapsing an
adjacent `barArrive id cnt` + `barSync id (some cnt)` pair on the same barrier into one round. -/
def collapseBarPhases : List (Nat × Nat × Bool) → List (Nat × Nat)
  | [] => []
  | (o1, c1, true) :: (o2, c2, false) :: rest =>
    if o1 == o2 && c1 == c2 then (o1, c1) :: collapseBarPhases rest
    else (o1, c1) :: collapseBarPhases ((o2, c2, false) :: rest)
  | (o1, c1, _) :: rest => (o1, c1) :: collapseBarPhases rest

section DlfWarpHelpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]

/-- Collect evaluated named-barrier round counts `(barObjId id, cnt, isArrive)` along `items`. -/
def evalBarPhaseEvents (ntid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) :
    List (Nat × Nat) → List SyncItemSummary → List (Nat × Nat × Bool)
  | _, [] => []
  | iters, item :: rest =>
    let cur :=
      match item with
      | .op _ _ guard op _ =>
        let envI := iterListEnv env iters
        if evalInt envI M₀ guard != some 1 then []
        else
          match op with
          | .barSync id cntOpt => [(barObjId id, cntOpt.getD ntid, false)]
          | .barArrive id cnt => [(barObjId id, cnt, true)]
          | _ => []
      | .loop depth _ _ guard trips _ body =>
        let envI := iterListEnv env iters
        if evalInt envI M₀ guard != some 1 then []
        else
          let nTrips := ((evalInt envI M₀ trips).getD 0).toNat
          (List.range nTrips).foldl (init := []) fun acc k =>
            acc ++ evalBarPhaseEvents ntid env M₀ ((depth, k) :: iters) body
    cur ++ evalBarPhaseEvents ntid env M₀ iters rest

/-- Extend a valuation environment with concrete carried-register fold values (`Var.carriedAt`). -/
def withCarriedEnv {𝕜 : Type} (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ)
    (env : Var → Option (Val 𝕜)) : Var → Option (Val 𝕜)
  | .carriedAt s c i t k => (carried s c i t k).map .int
  | v => env v

/-- For a named barrier object `o`, find its per-phase participant counts from the first thread group
in `S` that executes a `barSync` on `o` (preferring the group with the most events on `o`). -/
def barPhaseCounts (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (o : Nat) (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) : List Nat :=
  let perGroup := S.groups.map fun g =>
    match g.threads.head? with
    | none => []
    | some t =>
      let evs := (evalBarPhaseEvents S.ntid (withCarriedEnv carried (cutThreadEnv cuts L cid t)) M₀ [] g.items).filter (·.1 == o)
      (collapseBarPhases evs).map (·.2)
  perGroup.foldl (init := []) fun best cur => if cur.length > best.length then cur else best

end DlfWarpHelpers

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]

/-- Kernel-independent evaluation of `SyncItemSummary` identical to `DlfSummary.evalItems`, except
that full-warp collective instructions (`SyncOpSym.warpCollective _ 4294967295`, PTX ISA 9.7.12:
`elect.sync`, `bar.warp.sync`, `shfl.sync`) are faithfully modeled as 32-thread symmetric barriers
on `DlfDrf.warpObjId (tid / 32) 0` instead of being elided. -/
def evalItemsWithWarp (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) :
    List (Nat × Nat) → List SyncItemSummary → List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))
  | _, [] => ([], [])
  | iters, item :: rest =>
    let (curActs, curCopies) :=
      match item with
      | .op site _ guard op numTerm =>
        let envI := iterListEnv env iters
        if evalInt envI M₀ guard != some 1 then
          ([], [])
        else
          let nVal := (evalInt envI M₀ numTerm).getD 0
          match op with
          | .barSync id _ =>
            ([(.contrib (barObjId id) 1, 0, true)], [])
          | .barArrive id _ =>
            ([(.contrib (barObjId id) 1, nVal, false)], [])
          | .mbarArrive b c _ _ =>
            let amt := ((evalInt envI M₀ c).getD 1).toNat
            ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
          | .mbarExpectTx _ _ => ([], [])
          | .mbarWaitParity b par =>
            let p := (((evalInt envI M₀ par).getD 0) % 2).toNat
            ([(.waitParity (mbarObjId b) p, nVal, false)], [])
          | .tmaLoad _ _ => ([], [])
          | .wgIssue _ => ([], [])
          | .wgCommit _ => ([], [])
          | .wgWait _ _ => ([], [])
          | .warpCollective _ mask =>
            if mask == 4294967295 then
              ([(.contrib (DlfDrf.warpObjId (tid / 32) 0) 1, 0, true)], [])
            else
              ([], [])
          | _ => ([], [])
      | .loop depth _ _ guard trips _ body =>
        let envI := iterListEnv env iters
        if evalInt envI M₀ guard != some 1 then
          ([], [])
        else
          let nTrips := ((evalInt envI M₀ trips).getD 0).toNat
          (List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
            let (bA, bC) := evalItemsWithWarp tid env M₀ ((depth, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)
    let (restActs, restCopies) := evalItemsWithWarp tid env M₀ iters rest
    (curActs ++ restActs, curCopies ++ restCopies)

/-- Evaluate thread `t`'s CTA + warp-collective synchronization actions from a real PTX `DlfSummary`. -/
def evalCtaThreadWithWarp (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (t : Nat) (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) :
    (List (SyncAct × ℤ) × List (Nat × Nat)) × List (List (SyncAct × ℤ)) :=
  match S.groups.find? (fun g => g.threads.contains t) with
  | none => (([], []), [])
  | some g =>
    let (raw, copies) := evalItemsWithWarp t (withCarriedEnv carried (cutThreadEnv cuts L cid t)) M₀ [] g.items
    (DlfSummary.numberRawActs raw, copies)

/-- All CTA + async copy thread synchronization sequences under `evalItemsWithWarp`. -/
def allEvaluatedThreadsWithWarp (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) :
    Array (List (SyncAct × ℤ)) :=
  let perTid := (List.range S.ntid).map (fun t => evalCtaThreadWithWarp S L cid M₀ cuts t carried)
  let ctaActs := perTid.map (·.1.1)
  let copyActs := perTid.flatMap (·.2)
  (ctaActs ++ copyActs).toArray

/-- Concrete CTA + warp-collective `SyncModel` projected directly from a real PTX-emitted `DlfSummary`.
Respects `DlfDrf`'s mod-5 object-ID convention: `o % 5 = 4` (`warpObjId`, 32 lanes),
`o % 5 = 3` (`wgObjId`, 128-thread warpgroup), named-barrier participant counts, and `S.objects`. -/
def syncModelWithWarp (S : DlfSummary) (L : Launch 𝕜) (cid : Dim3) (M₀ : Mem 𝕜) (cuts : CutVal)
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) :
    SyncModel (allEvaluatedThreadsWithWarp S L cid M₀ cuts carried).size :=
  let ths := allEvaluatedThreadsWithWarp S L cid M₀ cuts carried
  let env0 := withCarriedEnv carried (cutThreadEnv cuts L cid 0)
  { prog := fun t => (ths[t.1]'t.2).map (·.1)
    need := fun o phase =>
      if o % 5 == 4 then
        32
      else if o % 5 == 3 then
        128
      else if o % 5 == 1 then
        let cs := barPhaseCounts S L cid M₀ cuts o carried
        max 1 ((cs[phase]?).getD (cs.headD S.ntid))
      else
        match S.objects.find? (·.objId == o) with
        | some ob => max 1 ((evalInt env0 M₀ ob.need).getD 1).toNat
        | none => 1 }

/-! ### Generic `SyncModel` Deadlock Disproof Helpers (`ProofCore`-only) -/

/-- Any reachable stuck non-finished state refutes both `SyncModel.DeadlockFree` and
`SyncModel.Terminates`. -/
theorem not_deadlockFree_and_not_terminates_of_stuck {T : Nat} {M : SyncModel T}
    {s : SyncState T}
    (hreach : Relation.ReflTransGen M.Step (SyncState.init T) s)
    (hstuck : ∀ s', ¬ M.Step s s')
    (hunfin : ¬ M.Finished s) :
    ¬ M.DeadlockFree ∧ ¬ M.Terminates := by
  refine ⟨fun hdf => ?_, fun hterm => ?_⟩
  · obtain ⟨s', hsteps, hfin⟩ := hdf s hreach
    cases Relation.ReflTransGen.cases_head hsteps with
    | inl heq => subst heq; exact hunfin hfin
    | inr h => obtain ⟨s₁, hs₁, _⟩ := h; exact hstuck s₁ hs₁
  · exact hunfin (hterm.2 s hreach hstuck)

/-- Executable single-step relation on a `SyncModel` state. -/
def syncStepOne {T : Nat} (M : SyncModel T) (s : SyncState T) (t : Fin T) : Option (SyncState T) :=
  match M.act t (s.pc t) with
  | some (.contrib o a) =>
    some ⟨SyncModel.advance s t, Function.update s.obj o (M.addTo o a (s.obj o)),
      Function.update s.lastPhase t (s.obj o).done⟩
  | some (.waitParity o p) =>
    if (s.obj o).done % 2 ≠ p then
      some ⟨SyncModel.advance s t, s.obj, s.lastPhase⟩
    else none
  | some (.waitRound o) =>
    if s.lastPhase t < (s.obj o).done then
      some ⟨SyncModel.advance s t, s.obj, s.lastPhase⟩
    else none
  | none => none

theorem syncStepOne_sound {T : Nat} {M : SyncModel T} {s s' : SyncState T} {t : Fin T}
    (h : syncStepOne M s t = some s') : M.Step s s' := by
  unfold syncStepOne at h
  cases hact : M.act t (s.pc t) with
  | none => simp [hact] at h
  | some act =>
    rw [hact] at h
    cases act with
    | contrib o a =>
      simp only [Option.some.injEq] at h; subst h
      exact SyncModel.Step.contrib hact
    | waitParity o p =>
      dsimp only at h
      by_cases hne : (s.obj o).done % 2 ≠ p
      · simp [hne] at h; subst h
        exact SyncModel.Step.waitParity hact hne
      · simp [hne] at h
    | waitRound o =>
      dsimp only at h
      by_cases hlt : s.lastPhase t < (s.obj o).done
      · simp [hlt] at h; subst h
        exact SyncModel.Step.waitRound hact hlt
      · simp [hlt] at h

/-- Concrete grouped state: threads are partitioned into `G` groups (`groupOf : Fin T → Fin G`)
whose members share identical `pc` and `lastPhase`; objects are stored in an association list. -/
structure GSyncState (G : Nat) where
  pc  : Fin G → Nat
  lp  : Fin G → Nat
  obj : List (Nat × SyncObj)

def GSyncState.getObj {G : Nat} (gs : GSyncState G) (o : Nat) : SyncObj :=
  (gs.obj.lookup o).getD ⟨0, 0⟩

def GSyncState.setObj {G : Nat} (gs : GSyncState G) (o : Nat) (v : SyncObj) : GSyncState G :=
  { gs with obj := (o, v) :: gs.obj.filter (·.1 != o) }

def GSyncState.toSyncState {T G : Nat} (groupOf : Fin T → Fin G) (gs : GSyncState G) : SyncState T :=
  { pc := fun t => gs.pc (groupOf t)
    obj := fun o => gs.getObj o
    lastPhase := fun t => gs.lp (groupOf t) }

/-- Advance every thread in a duplicate-free list `ts` of group `g` by one `contrib o a` step,
updating `o` `ts.length` times (without crossing a phase boundary mid-batch except possibly at the end). -/
theorem refTrans_contrib_list {T : Nat} {M : SyncModel T} {o a : Nat}
    (ts : List (Fin T)) (hnodup : ts.Nodup) :
    ∀ (s : SyncState T) (k : Nat),
      (∀ t ∈ ts, M.act t (s.pc t) = some (.contrib o a)) →
      (s.obj o).got + ts.length * a < M.need o (s.obj o).done ∨
      ((s.obj o).got + (ts.length - 1) * a < M.need o (s.obj o).done ∧
       M.need o (s.obj o).done ≤ (s.obj o).got + ts.length * a) →
      ts.length = k →
      ∃ s', Relation.ReflTransGen M.Step s s' ∧
        (∀ t, s'.pc t = if t ∈ ts then s.pc t + 1 else s.pc t) ∧
        (∀ t, s'.lastPhase t = if t ∈ ts then (s.obj o).done else s.lastPhase t) ∧
        (∀ o', s'.obj o' = if o' = o then
          (if M.need o (s.obj o).done ≤ (s.obj o).got + ts.length * a then ⟨(s.obj o).done + 1, 0⟩
           else ⟨(s.obj o).done, (s.obj o).got + ts.length * a⟩) else s.obj o') := by
  induction ts with
  | nil =>
    intro s k _ hbound _
    refine ⟨s, .refl, fun _ => by simp, fun _ => by simp, fun o' => ?_⟩
    by_cases ho : o' = o
    · subst ho
      rcases hbound with hlt | ⟨_, hle⟩
      · simp at hlt; simp [Nat.not_le_of_lt hlt]
      · simp at hle
        -- Empty list cannot cross need > 0 when got < need
        have : ¬ M.need o' (s.obj o').done ≤ (s.obj o').got := by omega
        exact absurd hle this
    · simp [ho]
  | cons t rest ih =>
    intro s k hacts hbound _
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnotin, hnodup_rest⟩ := hnodup
    have hact_t := hacts t (List.Mem.head _)
    have hstep : M.Step s ⟨SyncModel.advance s t, Function.update s.obj o (M.addTo o a (s.obj o)),
        Function.update s.lastPhase t (s.obj o).done⟩ := SyncModel.Step.contrib hact_t
    cases rest with
    | nil =>
      refine ⟨_, .tail .refl hstep, fun t' => ?_, fun t' => ?_, fun o' => ?_⟩
      · by_cases ht : t' = t <;> simp [SyncModel.advance, Function.update, ht]
      · by_cases ht : t' = t <;> simp [Function.update, ht]
      · by_cases ho : o' = o
        · subst ho; simp [Function.update, SyncModel.addTo]
        · simp [Function.update, ho]
    | cons t2 rest2 =>
      -- With ≥ 2 elements, the first element does NOT complete the phase!
      have hfirst_lt : (s.obj o).got + a < M.need o (s.obj o).done := by
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.succ_mul] at hbound
        rcases hbound with h1 | ⟨h1, _⟩ <;> omega
      have hadd1 : M.addTo o a (s.obj o) = ⟨(s.obj o).done, (s.obj o).got + a⟩ := by
        simp [SyncModel.addTo, Nat.not_le_of_lt hfirst_lt]
      let s1 : SyncState T := ⟨SyncModel.advance s t, Function.update s.obj o ⟨(s.obj o).done, (s.obj o).got + a⟩,
        Function.update s.lastPhase t (s.obj o).done⟩
      have hstep1 : M.Step s s1 := by rwa [hadd1] at hstep
      have hacts_rest : ∀ t' ∈ (t2 :: rest2), M.act t' (s1.pc t') = some (.contrib o a) := by
        intro t' ht'
        have hne : t' ≠ t := fun heq => hnotin (heq ▸ ht')
        have hpc : s1.pc t' = s.pc t' := by simp [s1, SyncModel.advance, Function.update, hne]
        rw [hpc]; exact hacts t' (List.Mem.tail _ ht')
      have hobj1 : s1.obj o = ⟨(s.obj o).done, (s.obj o).got + a⟩ := by simp [s1, Function.update]
      have hbound_rest :
          (s1.obj o).got + (t2 :: rest2).length * a < M.need o (s1.obj o).done ∨
          ((s1.obj o).got + ((t2 :: rest2).length - 1) * a < M.need o (s1.obj o).done ∧
           M.need o (s1.obj o).done ≤ (s1.obj o).got + (t2 :: rest2).length * a) := by
        rw [hobj1]; dsimp only
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.succ_mul] at hbound ⊢
        rcases hbound with h1 | ⟨h1, h2⟩
        · left; omega
        · right; constructor <;> omega
      obtain ⟨s', hsteps', hpc', hlp', hobj'⟩ := ih hnodup_rest s1 (t2 :: rest2).length hacts_rest hbound_rest rfl
      refine ⟨s', .head hstep1 hsteps', fun t' => ?_, fun t' => ?_, fun o' => ?_⟩
      · rw [hpc' t']
        by_cases ht' : t' = t
        · subst ht'; simp [s1, SyncModel.advance, Function.update, hnotin]
        · simp [s1, SyncModel.advance, Function.update, ht']
      · rw [hlp' t', hobj1]; dsimp only
        by_cases ht' : t' = t
        · subst ht'; simp [s1, Function.update, hnotin]
        · simp [s1, Function.update, ht']
      · rw [hobj' o']
        by_cases ho : o' = o
        · subst ho; rw [hobj1]; dsimp only
          have hmul : (s.obj o').got + a + (t2 :: rest2).length * a = (s.obj o').got + (t :: t2 :: rest2).length * a := by
            simp only [List.length_cons, Nat.succ_mul]; omega
          simp only [↓reduceIte, hmul]
        · simp [s1, Function.update, ho]

/-- Advance every thread in a duplicate-free list `ts` by one `waitParity o p` step. -/
theorem refTrans_waitParity_list {T : Nat} {M : SyncModel T} {o p : Nat}
    (ts : List (Fin T)) (hnodup : ts.Nodup) :
    ∀ (s : SyncState T),
      (∀ t ∈ ts, M.act t (s.pc t) = some (.waitParity o p)) →
      (s.obj o).done % 2 ≠ p →
      ∃ s', Relation.ReflTransGen M.Step s s' ∧
        (∀ t, s'.pc t = if t ∈ ts then s.pc t + 1 else s.pc t) ∧
        s'.lastPhase = s.lastPhase ∧
        s'.obj = s.obj := by
  induction ts with
  | nil => intro s _ _; exact ⟨s, .refl, fun _ => by simp, rfl, rfl⟩
  | cons t rest ih =>
    intro s hacts hne
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnotin, hnodup_rest⟩ := hnodup
    let s1 : SyncState T := ⟨SyncModel.advance s t, s.obj, s.lastPhase⟩
    have hstep1 : M.Step s s1 := SyncModel.Step.waitParity (hacts t (List.Mem.head _)) hne
    have hacts_rest : ∀ t' ∈ rest, M.act t' (s1.pc t') = some (.waitParity o p) := by
      intro t' ht'
      have hne' : t' ≠ t := fun heq => hnotin (heq ▸ ht')
      have hpc : s1.pc t' = s.pc t' := by simp [s1, SyncModel.advance, Function.update, hne']
      rw [hpc]; exact hacts t' (List.Mem.tail _ ht')
    obtain ⟨s', hsteps', hpc', hlp', hobj'⟩ := ih hnodup_rest s1 hacts_rest hne
    refine ⟨s', .head hstep1 hsteps', fun t' => ?_, hlp', hobj'⟩
    rw [hpc' t']
    by_cases ht' : t' = t
    · subst ht'; simp [s1, SyncModel.advance, Function.update, hnotin]
    · simp [s1, SyncModel.advance, Function.update, ht']

/-- Advance every thread in a duplicate-free list `ts` by one `waitRound o` step. -/
theorem refTrans_waitRound_list {T : Nat} {M : SyncModel T} {o : Nat}
    (ts : List (Fin T)) (hnodup : ts.Nodup) :
    ∀ (s : SyncState T),
      (∀ t ∈ ts, M.act t (s.pc t) = some (.waitRound o)) →
      (∀ t ∈ ts, s.lastPhase t < (s.obj o).done) →
      ∃ s', Relation.ReflTransGen M.Step s s' ∧
        (∀ t, s'.pc t = if t ∈ ts then s.pc t + 1 else s.pc t) ∧
        s'.lastPhase = s.lastPhase ∧
        s'.obj = s.obj := by
  induction ts with
  | nil => intro s _ _; exact ⟨s, .refl, fun _ => by simp, rfl, rfl⟩
  | cons t rest ih =>
    intro s hacts hlt
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnotin, hnodup_rest⟩ := hnodup
    let s1 : SyncState T := ⟨SyncModel.advance s t, s.obj, s.lastPhase⟩
    have hstep1 : M.Step s s1 := SyncModel.Step.waitRound (hacts t (List.Mem.head _)) (hlt t (List.Mem.head _))
    have hacts_rest : ∀ t' ∈ rest, M.act t' (s1.pc t') = some (.waitRound o) := by
      intro t' ht'
      have hne' : t' ≠ t := fun heq => hnotin (heq ▸ ht')
      have hpc : s1.pc t' = s.pc t' := by simp [s1, SyncModel.advance, Function.update, hne']
      rw [hpc]; exact hacts t' (List.Mem.tail _ ht')
    obtain ⟨s', hsteps', hpc', hlp', hobj'⟩ := ih hnodup_rest s1 hacts_rest (fun t' ht' => hlt t' (List.Mem.tail _ ht'))
    refine ⟨s', .head hstep1 hsteps', fun t' => ?_, hlp', hobj'⟩
    rw [hpc' t']
    by_cases ht' : t' = t
    · subst ht'; simp [s1, SyncModel.advance, Function.update, hnotin]
    · simp [s1, SyncModel.advance, Function.update, ht']

/-- Execute one group step on a `GSyncState G`: advances all threads in group `g` by 1 action. -/
def stepGroup {G : Nat} (gProg : Fin G → List SyncAct) (gSize : Fin G → Nat)
    (needFn : Nat → Nat → Nat) (gs : GSyncState G) (g : Fin G) : Option (GSyncState G) :=
  match (gProg g)[gs.pc g]? with
  | some (.contrib o a) =>
    let st := gs.getObj o
    let nd := needFn o st.done
    let sz := gSize g
    if sz > 0 && st.got + (sz - 1) * a < nd then
      let st' : SyncObj := if nd ≤ st.got + sz * a then ⟨st.done + 1, 0⟩ else ⟨st.done, st.got + sz * a⟩
      some { pc := Function.update gs.pc g (gs.pc g + 1)
             lp := Function.update gs.lp g st.done
             obj := (o, st') :: gs.obj.filter (·.1 != o) }
    else none
  | some (.waitParity o p) =>
    let st := gs.getObj o
    if st.done % 2 != p then
      some { gs with pc := Function.update gs.pc g (gs.pc g + 1) }
    else none
  | some (.waitRound o) =>
    let st := gs.getObj o
    if gs.lp g < st.done then
      some { gs with pc := Function.update gs.pc g (gs.pc g + 1) }
    else none
  | none => none

/-- Run a sequence of group steps from `gs`. -/
def runGroupTrace {G : Nat} (gProg : Fin G → List SyncAct) (gSize : Fin G → Nat)
    (needFn : Nat → Nat → Nat) (gs : GSyncState G) : List (Fin G) → Option (GSyncState G)
  | [] => some gs
  | g :: rest =>
    match stepGroup gProg gSize needFn gs g with
    | some gs' => runGroupTrace gProg gSize needFn gs' rest
    | none => none

/-- Decidable check that every group `g : Fin G` is blocked (finished or waiting on an unsatisfied barrier). -/
def allGroupsBlocked {G : Nat} (gProg : Fin G → List SyncAct) (gs : GSyncState G) : Bool :=
  (List.finRange G).all fun g =>
    match (gProg g)[gs.pc g]? with
    | none => true
    | some (.contrib _ _) => false
    | some (.waitParity o p) => (gs.getObj o).done % 2 == p
    | some (.waitRound o) => decide ((gs.getObj o).done ≤ gs.lp g)

private theorem getObj_set_eq {G : Nat} (pc' lp' : Fin G → Nat) (obj : List (Nat × SyncObj))
    (o : Nat) (v : SyncObj) :
    GSyncState.getObj { pc := pc', lp := lp', obj := (o, v) :: obj.filter (·.1 != o) } o = v := by
  simp [GSyncState.getObj, List.lookup]

private theorem getObj_set_ne {G : Nat} (pc' lp' : Fin G → Nat) (obj : List (Nat × SyncObj))
    {o o' : Nat} (hne : o' ≠ o) (v : SyncObj) :
    GSyncState.getObj { pc := pc', lp := lp', obj := (o, v) :: obj.filter (·.1 != o) } o' =
      (obj.lookup o').getD ⟨0, 0⟩ := by
  have hb : (o' == o) = false := beq_false_of_ne hne
  simp only [GSyncState.getObj, List.lookup, hb]
  suffices h : (obj.filter (·.1 != o)).lookup o' = obj.lookup o' by rw [h]
  induction obj with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [List.filter]
    by_cases h1 : (hd.1 != o) = true
    · rw [h1]; dsimp only [List.lookup]; cases o' == hd.1 <;> [exact ih; rfl]
    · have hf : (hd.1 != o) = false := Bool.eq_false_iff.mpr h1
      have heq : hd.1 = o := by simpa [bne_iff_ne] using hf
      have h2 : (o' == hd.1) = false := by rw [heq]; exact hb
      rw [hf]; dsimp only [List.lookup]; rw [h2]; exact ih

/-- Soundness of `stepGroup`: one group step corresponds to `ReflTransGen M.Step` on the full `SyncModel T`. -/
theorem stepGroup_sound {T G : Nat} {M : SyncModel T}
    {groupOf : Fin T → Fin G} {members : Fin G → List (Fin T)}
    {gProg : Fin G → List SyncAct} {gSize : Fin G → Nat} {needFn : Nat → Nat → Nat}
    (hmem_iff : ∀ (g : Fin G) (t : Fin T), t ∈ members g ↔ groupOf t = g)
    (hnodup : ∀ g, (members g).Nodup)
    (hsize : ∀ g, (members g).length = gSize g)
    (hprog : ∀ t, M.prog t = gProg (groupOf t))
    (hneed : ∀ o ph, M.need o ph = needFn o ph)
    {gs gs' : GSyncState G} {g : Fin G}
    (hstep : stepGroup gProg gSize needFn gs g = some gs') :
    Relation.ReflTransGen M.Step (gs.toSyncState groupOf) (gs'.toSyncState groupOf) := by
  unfold stepGroup at hstep
  cases hact : (gProg g)[gs.pc g]? with
  | none => simp [hact] at hstep
  | some act =>
    rw [hact] at hstep
    cases act with
    | contrib o a =>
      dsimp only at hstep
      by_cases hcond : (decide (gSize g > 0) && decide ((gs.getObj o).got + (gSize g - 1) * a < needFn o (gs.getObj o).done)) = true
      · rw [if_pos hcond] at hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [Option.some.injEq] at hstep
        have hacts : ∀ t ∈ members g, M.act t ((gs.toSyncState groupOf).pc t) = some (.contrib o a) := by
          intro t ht
          have hg : groupOf t = g := (hmem_iff g t).mp ht
          simp [SyncModel.act, hprog, GSyncState.toSyncState, hg, hact]
        have hbound :
            ((gs.toSyncState groupOf).obj o).got + (members g).length * a < M.need o ((gs.toSyncState groupOf).obj o).done ∨
            (((gs.toSyncState groupOf).obj o).got + ((members g).length - 1) * a < M.need o ((gs.toSyncState groupOf).obj o).done ∧
             M.need o ((gs.toSyncState groupOf).obj o).done ≤ ((gs.toSyncState groupOf).obj o).got + (members g).length * a) := by
          simp only [GSyncState.toSyncState, hsize, hneed]
          by_cases hle : needFn o (gs.getObj o).done ≤ (gs.getObj o).got + gSize g * a
          · exact Or.inr ⟨hcond.2, hle⟩
          · exact Or.inl (Nat.lt_of_not_ge hle)
        obtain ⟨s', hrt, hpc', hlp', hobj'⟩ :=
          refTrans_contrib_list (members g) (hnodup g) (gs.toSyncState groupOf) (gSize g) hacts hbound (hsize g)
        have hseq : s' = gs'.toSyncState groupOf := by
          subst hstep
          cases s' with | mk spc sobj slp =>
          simp only [GSyncState.toSyncState] at hpc' hlp' hobj' ⊢
          congr 1
          · funext t; rw [hpc' t]
            by_cases hg : groupOf t = g
            · have hm : t ∈ members g := (hmem_iff g t).mpr hg
              simp [hm, Function.update, hg]
            · have hm : t ∉ members g := fun h => hg ((hmem_iff g t).mp h)
              simp [hm, Function.update, hg]
          · funext o'; rw [hobj' o']
            by_cases ho : o' = o
            · subst ho; simp only [↓reduceIte, hsize, hneed]
              exact (getObj_set_eq _ _ gs.obj o' _).symm
            · simp only [ho, ↓reduceIte]
              exact (getObj_set_ne _ _ gs.obj ho _).symm
          · funext t; rw [hlp' t]
            by_cases hg : groupOf t = g
            · have hm : t ∈ members g := (hmem_iff g t).mpr hg
              simp [hm, Function.update, hg]
            · have hm : t ∉ members g := fun h => hg ((hmem_iff g t).mp h)
              simp [hm, Function.update, hg]
        rwa [hseq] at hrt
      · rw [if_neg hcond] at hstep; cases hstep
    | waitParity o p =>
      dsimp only at hstep
      by_cases hcond : ((gs.getObj o).done % 2 != p) = true
      · rw [if_pos hcond] at hstep
        simp only [bne_iff_ne] at hcond
        simp only [Option.some.injEq] at hstep
        have hacts : ∀ t ∈ members g, M.act t ((gs.toSyncState groupOf).pc t) = some (.waitParity o p) := by
          intro t ht
          have hg : groupOf t = g := (hmem_iff g t).mp ht
          simp [SyncModel.act, hprog, GSyncState.toSyncState, hg, hact]
        obtain ⟨s', hrt, hpc', hlp', hobj'⟩ :=
          refTrans_waitParity_list (members g) (hnodup g) (gs.toSyncState groupOf) hacts hcond
        have hseq : s' = gs'.toSyncState groupOf := by
          subst hstep
          cases s' with | mk spc sobj slp =>
          simp only [GSyncState.toSyncState] at hpc' hlp' hobj' ⊢
          congr 1
          · funext t; rw [hpc' t]
            by_cases hg : groupOf t = g
            · have hm : t ∈ members g := (hmem_iff g t).mpr hg
              simp [hm, Function.update, hg]
            · have hm : t ∉ members g := fun h => hg ((hmem_iff g t).mp h)
              simp [hm, Function.update, hg]
        rwa [hseq] at hrt
      · rw [if_neg hcond] at hstep; cases hstep
    | waitRound o =>
      dsimp only at hstep
      by_cases hcond : gs.lp g < (gs.getObj o).done
      · rw [if_pos hcond] at hstep
        simp only [Option.some.injEq] at hstep
        have hacts : ∀ t ∈ members g, M.act t ((gs.toSyncState groupOf).pc t) = some (.waitRound o) := by
          intro t ht
          have hg : groupOf t = g := (hmem_iff g t).mp ht
          simp [SyncModel.act, hprog, GSyncState.toSyncState, hg, hact]
        have hlt : ∀ t ∈ members g, (gs.toSyncState groupOf).lastPhase t < ((gs.toSyncState groupOf).obj o).done := by
          intro t ht
          have hg : groupOf t = g := (hmem_iff g t).mp ht
          simpa [GSyncState.toSyncState, hg] using hcond
        obtain ⟨s', hrt, hpc', hlp', hobj'⟩ :=
          refTrans_waitRound_list (members g) (hnodup g) (gs.toSyncState groupOf) hacts hlt
        have hseq : s' = gs'.toSyncState groupOf := by
          subst hstep
          cases s' with | mk spc sobj slp =>
          simp only [GSyncState.toSyncState] at hpc' hlp' hobj' ⊢
          congr 1
          · funext t; rw [hpc' t]
            by_cases hg : groupOf t = g
            · have hm : t ∈ members g := (hmem_iff g t).mpr hg
              simp [hm, Function.update, hg]
            · have hm : t ∉ members g := fun h => hg ((hmem_iff g t).mp h)
              simp [hm, Function.update, hg]
        rwa [hseq] at hrt
      · rw [if_neg hcond] at hstep; cases hstep

/-- Soundness of `runGroupTrace`: a full grouped trace proves `ReflTransGen M.Step`. -/
theorem runGroupTrace_sound {T G : Nat} {M : SyncModel T}
    {groupOf : Fin T → Fin G} {members : Fin G → List (Fin T)}
    {gProg : Fin G → List SyncAct} {gSize : Fin G → Nat} {needFn : Nat → Nat → Nat}
    (hmem_iff : ∀ (g : Fin G) (t : Fin T), t ∈ members g ↔ groupOf t = g)
    (hnodup : ∀ g, (members g).Nodup)
    (hsize : ∀ g, (members g).length = gSize g)
    (hprog : ∀ t, M.prog t = gProg (groupOf t))
    (hneed : ∀ o ph, M.need o ph = needFn o ph) :
    ∀ (trace : List (Fin G)) (gs gs' : GSyncState G),
      runGroupTrace gProg gSize needFn gs trace = some gs' →
      Relation.ReflTransGen M.Step (gs.toSyncState groupOf) (gs'.toSyncState groupOf)
  | [], gs, gs', h => by
    simp only [runGroupTrace, Option.some.injEq] at h; subst h; exact .refl
  | g :: rest, gs, gs', h => by
    unfold runGroupTrace at h
    cases hs : stepGroup gProg gSize needFn gs g with
    | none => rw [hs] at h; cases h
    | some gs1 =>
      rw [hs] at h
      exact Relation.ReflTransGen.trans
        (stepGroup_sound hmem_iff hnodup hsize hprog hneed hs)
        (runGroupTrace_sound hmem_iff hnodup hsize hprog hneed rest gs1 gs' h)

/-- Soundness of `allGroupsBlocked`: if every group is blocked in `gs`, no thread in `M` can step. -/
theorem allGroupsBlocked_sound {T G : Nat} {M : SyncModel T}
    {groupOf : Fin T → Fin G} {gProg : Fin G → List SyncAct}
    (hprog : ∀ t, M.prog t = gProg (groupOf t))
    {gs : GSyncState G}
    (hblk : allGroupsBlocked gProg gs = true) :
    ∀ s', ¬ M.Step (gs.toSyncState groupOf) s' := by
  intro s' hstep
  have hg_blk : ∀ g : Fin G,
      (match (gProg g)[gs.pc g]? with
      | none => true
      | some (.contrib _ _) => false
      | some (.waitParity o p) => (gs.getObj o).done % 2 == p
      | some (.waitRound o) => decide ((gs.getObj o).done ≤ gs.lp g)) = true := by
    intro g
    have hmem : g ∈ List.finRange G := List.mem_finRange g
    exact List.all_eq_true.mp hblk g hmem
  cases hstep with
  | @contrib t o a hact =>
    have h := hg_blk (groupOf t)
    simp only [SyncModel.act, hprog, GSyncState.toSyncState] at hact
    rw [hact] at h; cases h
  | @waitParity t o p hact hne =>
    have h := hg_blk (groupOf t)
    simp only [SyncModel.act, hprog, GSyncState.toSyncState] at hact
    rw [hact] at h
    simp only [beq_iff_eq] at h
    exact hne h
  | @waitRound t o hact hlt =>
    have h := hg_blk (groupOf t)
    simp only [SyncModel.act, hprog, GSyncState.toSyncState] at hact
    rw [hact] at h
    simp only [decide_eq_true_eq] at h
    exact Nat.not_lt_of_ge h hlt

/-! ### Executable Pure-Integer `DlfWarp` Evaluator & Soundness Bridge (`ProofCore`-only)

When all synchronization guards, trip counts, barrier counts, and parities in a `DlfSummary`
depend only on `nctaid`, `ctaid`, `params`, and loop iterators (not on `tid` or `initCell`),
we evaluate each `(group, warpId = tid / 32)` once in pure integer arithmetic (`SymTerm.eval`)
and prove exact equality with `syncModelWithWarp` over `ℝ`. -/

/-- Pure-integer environment for `tid`-independent `DlfSummary` terms. -/
def mkDlfEnvNoTid (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (iters : List (Nat × Nat)) : Var → Option ℤ
  | .sreg .ctaidX => some (cid.x : ℤ)
  | .sreg .ctaidY => some (cid.y : ℤ)
  | .sreg .ctaidZ => some (cid.z : ℤ)
  | .sreg .nctaidX => some (nctaid.x : ℤ)
  | .sreg .nctaidY => some (nctaid.y : ℤ)
  | .sreg .nctaidZ => some (nctaid.z : ℤ)
  | .iter d => (iters.lookup d).map (fun k => (k : ℤ))
  | .param off w => (params.find? fun p => p.1 == off && p.2.1 == w).map (·.2.2)
  | _ => none

/-- Pure-integer evaluator extending `SymTerm.eval` with `Fn2.carried` lookup `carriedFn`. -/
def evalSymWithCarried (env : Var → Option ℤ) (carriedFn : Nat → Nat → Nat → ℤ → ℤ → Option ℤ) :
    SymTerm → Option ℤ
  | .const z => some z
  | .var v => env v
  | .app1 f a => (evalSymWithCarried env carriedFn a).bind f.eval
  | .app2 (.carried s c i) a b =>
    (evalSymWithCarried env carriedFn a).bind fun t =>
    (evalSymWithCarried env carriedFn b).bind fun k =>
      carriedFn s c i t k
  | .app2 f a b =>
    (evalSymWithCarried env carriedFn a).bind fun x =>
    (evalSymWithCarried env carriedFn b).bind fun y => f.eval x y
  | .app3 .selp c a b =>
    (evalSymWithCarried env carriedFn c).bind fun cv =>
      if cv = 1 then evalSymWithCarried env carriedFn a else evalSymWithCarried env carriedFn b
  | .app3 f a b c =>
    (evalSymWithCarried env carriedFn a).bind fun x =>
    (evalSymWithCarried env carriedFn b).bind fun y =>
    (evalSymWithCarried env carriedFn c).bind fun z => f.eval x y z
  | .unknown => none

theorem evalVal_of_evalSymWithCarried {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]
    {env : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    {carriedFn : Nat → Nat → Nat → ℤ → ℤ → Option ℤ}
    (henv : ∀ v z, env v = some z → envV v = some (.int z))
    (hcar : ∀ s c i t k z, carriedFn s c i t k = some z → envV (.carriedAt s c i t k) = some (.int z)) :
    ∀ (x : SymTerm) {z : ℤ}, evalSymWithCarried env carriedFn x = some z →
      x.evalVal envV M₀ = some (.int z) := by
  intro x
  induction x with
  | const c => intro z h; simp only [evalSymWithCarried, Option.some.injEq] at h; simp [SymTerm.evalVal, h]
  | var v => intro z h; exact henv v z h
  | unknown => intro z h; simp [evalSymWithCarried] at h
  | app1 f a ih =>
    intro z h
    simp only [evalSymWithCarried, Option.bind_eq_bind] at h
    obtain ⟨za, ha, hf⟩ := Option.bind_eq_some_iff.1 h
    simp only [SymTerm.evalVal, ih ha, Option.bind_eq_bind, Option.bind_some]
    cases hd : f.isData
    · rw [Fn1.evalVal_int hd, hf, Option.map_some]
    · rw [Fn1.eval_of_isData hd] at hf; cases hf
  | app2 f a b iha ihb =>
    intro z h
    by_cases hcarf : ∃ s c i, f = .carried s c i
    · obtain ⟨s, c, i, rfl⟩ := hcarf
      simp only [evalSymWithCarried, Option.bind_eq_bind] at h
      obtain ⟨zt, ht, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zk, hk, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [SymTerm.evalVal, iha ht, ihb hk, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal]
      exact hcar s c i zt zk z h
    · have hne : ∀ s c i, f ≠ .carried s c i := fun s c i heq => hcarf ⟨s, c, i, heq⟩
      have hev_eq : evalSymWithCarried env carriedFn (.app2 f a b) =
          (evalSymWithCarried env carriedFn a).bind (fun x =>
            (evalSymWithCarried env carriedFn b).bind fun y => f.eval x y) := by
        cases f <;> first | rfl | exact absurd rfl (hne _ _ _)
      rw [hev_eq] at h
      obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zb, hb, hf⟩ := Option.bind_eq_some_iff.1 h
      simp only [SymTerm.evalVal, iha ha, ihb hb, Option.bind_eq_bind, Option.bind_some]
      cases hd : f.isData
      · rw [Fn2.evalVal_int hd (fun s w heq => by subst heq; simp [Fn2.eval] at hf), hf, Option.map_some]
      · cases f
        case zbin op t => simp only [Fn2.eval] at hf; simp [Fn2.evalVal, hf]
        case zcmp c => simp only [Fn2.eval, Option.some.injEq] at hf; subst hf; simp [Fn2.evalVal]
        all_goals (rw [Fn2.eval_of_isData hd rfl] at hf; cases hf)
  | app3 f a b c iha ihb ihc =>
    intro z h
    by_cases hselp : f = .selp
    · subst hselp
      simp only [evalSymWithCarried, Option.bind_eq_bind] at h
      obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [SymTerm.evalVal, iha ha, Option.bind_eq_bind, Option.bind_some, Val.int.injEq]
      split_ifs at h ⊢
      · exact ihb h
      · exact ihc h
    · have hev_eq : evalSymWithCarried env carriedFn (.app3 f a b c) =
          (evalSymWithCarried env carriedFn a).bind (fun x =>
            (evalSymWithCarried env carriedFn b).bind fun y =>
              (evalSymWithCarried env carriedFn c).bind fun w => f.eval x y w) := by
        cases f <;> first | rfl | exact absurd rfl hselp
      rw [hev_eq] at h
      obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zb, hb, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zc, hc, hf⟩ := Option.bind_eq_some_iff.1 h
      cases hd : f.isData
      · have hevVal : (SymTerm.app3 f a b c).evalVal envV M₀ =
            (a.evalVal envV M₀).bind fun u =>
              (b.evalVal envV M₀).bind fun v =>
                (c.evalVal envV M₀).bind fun w => f.evalVal u v w := by
          cases f <;> simp [Fn3.isData] at hd <;> first | exact absurd rfl hselp | rfl
        rw [hevVal, iha ha, ihb hb, ihc hc]
        simp only [Option.bind_some]
        rw [Fn3.evalVal_int hd, hf, Option.map_some]
      · cases f <;> simp [Fn3.isData, Fn3.eval] at hd hf

theorem evalInt_of_mkDlfEnvNoTid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {tid : Nat}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    {carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ}
    {iters : List (Nat × Nat)} {u : SymTerm} {z : ℤ}
    (hev : evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried u = some z) :
    evalInt (iterListEnv (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid tid)) iters) M₀ u = some z := by
  let envBase := iterListEnv (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid tid)) iters
  have hagrees : ∀ (v : Var) (z' : ℤ),
      mkDlfEnvNoTid L.nctaid cid params iters v = some z' →
      envBase v = some (.int z') := by
    intro v z' hv
    cases v with
    | sreg r =>
      cases r <;> simp [mkDlfEnvNoTid] at hv <;> (subst hv; rfl)
    | iter d =>
      dsimp only [mkDlfEnvNoTid] at hv
      cases hlk : iters.lookup d with
      | none => simp [hlk] at hv
      | some k => simp [hlk] at hv; subst hv; simp [envBase, iterListEnv, hlk]
    | param off w =>
      dsimp only [mkDlfEnvNoTid] at hv
      obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
      obtain ⟨rfl, rfl⟩ := hbeq
      exact hparams p hmem
    | _ => simp [mkDlfEnvNoTid] at hv
  have hcar : ∀ s c i t k z', carried s c i t k = some z' → envBase (.carriedAt s c i t k) = some (.int z') := by
    intro s c i t k z' hc
    simp [envBase, iterListEnv, withCarriedEnv, hc]
  have hv := evalVal_of_evalSymWithCarried M₀ hagrees hcar u hev
  simp [evalInt, envBase, hv]

/-- Pure-integer check that `u` evaluates to `some _` under `evalSymWithCarried`. -/
def checkSymInt (env : Var → Option ℤ) (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ) (u : SymTerm) : Bool :=
  (evalSymWithCarried env carried u).isSome

theorem evalInt_eq_eval_of_checkSymInt {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] [Transcendental 𝕜]
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {tid : Nat}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    {carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ}
    {iters : List (Nat × Nat)} {u : SymTerm}
    (hc : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried u = true) :
    evalInt (iterListEnv (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid tid)) iters) M₀ u =
      evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried u := by
  unfold checkSymInt at hc
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hc
  rw [hz]
  exact evalInt_of_mkDlfEnvNoTid hparams hz

/-- One-level structural list evaluator for `evalItemsWithWarpNoTid` (zero WF recursion, fully reducible in kernel). -/
def evalItemsListNoTid (warpId : Nat) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ)
    (evalBody : List (Nat × Nat) → List SyncItemSummary → List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ)))
    (iters : List (Nat × Nat)) :
    List SyncItemSummary → List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))
  | [] => ([], [])
  | item :: rest =>
    let envI := mkDlfEnvNoTid nctaid cid params iters
    let (curActs, curCopies) :=
      match item with
      | .op _ _ guard op numTerm =>
        if evalSymWithCarried envI carried guard != some 1 then
          ([], [])
        else
          let nVal := (evalSymWithCarried envI carried numTerm).getD 0
          match op with
          | .barSync id _ =>
            ([(.contrib (barObjId id) 1, 0, true)], [])
          | .barArrive id _ =>
            ([(.contrib (barObjId id) 1, nVal, false)], [])
          | .mbarArrive b c _ _ =>
            let amt := ((evalSymWithCarried envI carried c).getD 1).toNat
            ([(.contrib (mbarObjId b) (max 1 amt), nVal, false)], [])
          | .mbarExpectTx _ _ => ([], [])
          | .mbarWaitParity b par =>
            let p := (((evalSymWithCarried envI carried par).getD 0) % 2).toNat
            ([(.waitParity (mbarObjId b) p, nVal, false)], [])
          | .tmaLoad _ _ => ([], [])
          | .wgIssue _ => ([], [])
          | .wgCommit _ => ([], [])
          | .wgWait _ _ => ([], [])
          | .warpCollective _ mask =>
            if mask == 4294967295 then
              ([(.contrib (DlfDrf.warpObjId warpId 0) 1, 0, true)], [])
            else
              ([], [])
          | _ => ([], [])
      | .loop depth _ _ guard trips _ body =>
        if evalSymWithCarried envI carried guard != some 1 then
          ([], [])
        else
          let nTrips := ((evalSymWithCarried envI carried trips).getD 0).toNat
          (List.range nTrips).foldl (init := ([], [])) fun (aAcc, cAcc) k =>
            let (bA, bC) := evalBody ((depth, k) :: iters) body
            (aAcc ++ bA, cAcc ++ bC)
    let (restActs, restCopies) := evalItemsListNoTid warpId nctaid cid params carried evalBody iters rest
    (curActs ++ restActs, curCopies ++ restCopies)

/-- Fuel-bounded structural evaluator for `evalItemsWithWarpNoTid` (kernel-reducible for `decide`). -/
def evalItemsWithWarpNoTidFuel (warpId : Nat) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ) :
    Nat → List (Nat × Nat) → List SyncItemSummary → List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ))
  | 0, _, _ => ([], [])
  | fuel + 1, iters, items =>
    evalItemsListNoTid warpId nctaid cid params carried
      (evalItemsWithWarpNoTidFuel warpId nctaid cid params carried fuel) iters items

/-- Pure-integer version of `evalItemsWithWarp` parameterized only by `warpId = tid / 32`. -/
def evalItemsWithWarpNoTid (warpId : Nat) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    List (SyncAct × ℤ × Bool) × List (List (SyncAct × ℤ)) :=
  evalItemsWithWarpNoTidFuel warpId nctaid cid params carried 16 iters items

/-- One-level structural list checker for `checkItemsWithWarpNoTid`. -/
def checkItemsListNoTid (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ)
    (checkBody : List (Nat × Nat) → List SyncItemSummary → Bool)
    (iters : List (Nat × Nat)) : List SyncItemSummary → Bool
  | [] => true
  | item :: rest =>
    let envI := mkDlfEnvNoTid nctaid cid params iters
    let curOk :=
      match item with
      | .op _ _ guard op numTerm =>
        if !checkSymInt envI carried guard then false
        else if evalSymWithCarried envI carried guard != some 1 then true
        else
          checkSymInt envI carried numTerm &&
          match op with
          | .mbarArrive _ c _ _ => checkSymInt envI carried c
          | .mbarWaitParity _ par => checkSymInt envI carried par
          | _ => true
      | .loop depth _ _ guard trips _ body =>
        if !checkSymInt envI carried guard then false
        else if evalSymWithCarried envI carried guard != some 1 then true
        else if !checkSymInt envI carried trips then false
        else
          let nTrips := ((evalSymWithCarried envI carried trips).getD 0).toNat
          (List.range nTrips).all fun k =>
            checkBody ((depth, k) :: iters) body
    curOk && checkItemsListNoTid nctaid cid params carried checkBody iters rest

/-- Fuel-bounded structural checker for `checkItemsWithWarpNoTid` (kernel-reducible for `decide`). -/
def checkItemsWithWarpNoTidFuel (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ) :
    Nat → List (Nat × Nat) → List SyncItemSummary → Bool
  | 0, _, items => items.isEmpty
  | fuel + 1, iters, items =>
    checkItemsListNoTid nctaid cid params carried
      (checkItemsWithWarpNoTidFuel nctaid cid params carried fuel) iters items

/-- Check that every `SymTerm` evaluated along `evalItemsWithWarpNoTid` evaluates to `some _`. -/
def checkItemsWithWarpNoTid (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary) : Bool :=
  checkItemsWithWarpNoTidFuel nctaid cid params carried 16 iters items

private theorem foldl_range_pair_eq {α β : Type}
    (n : Nat) (f g : Nat → List α × List β)
    (hfg : ∀ k ∈ List.range n, f k = g k) :
    ∀ init : List α × List β,
      (List.range n).foldl (init := init) (fun (aAcc, cAcc) k =>
        let (bA, bC) := f k; (aAcc ++ bA, cAcc ++ bC)) =
      (List.range n).foldl (init := init) (fun (aAcc, cAcc) k =>
        let (bA, bC) := g k; (aAcc ++ bA, cAcc ++ bC)) := by
  have hgen : ∀ (l : List Nat), (∀ k ∈ l, f k = g k) → ∀ init : List α × List β,
      l.foldl (init := init) (fun (aAcc, cAcc) k => let (bA, bC) := f k; (aAcc ++ bA, cAcc ++ bC)) =
      l.foldl (init := init) (fun (aAcc, cAcc) k => let (bA, bC) := g k; (aAcc ++ bA, cAcc ++ bC)) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro h init
      simp only [List.foldl_cons]
      rw [h x (List.mem_cons_self ..)]
      exact ih (fun k hk => h k (List.mem_cons_of_mem x hk)) _
  exact hgen (List.range n) hfg

theorem evalItemsWithWarp_eq_noTidFuel {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Transcendental 𝕜]
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {tid : Nat}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ) :
    ∀ (fuel : Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary),
      checkItemsWithWarpNoTidFuel L.nctaid cid params carried fuel iters items = true →
      evalItemsWithWarp tid (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid tid)) M₀ iters items =
        evalItemsWithWarpNoTidFuel (tid / 32) L.nctaid cid params carried fuel iters items
  | 0, iters, items, hc => by
    cases items with
    | nil => simp [evalItemsWithWarp, evalItemsWithWarpNoTidFuel]
    | cons _ _ => simp [checkItemsWithWarpNoTidFuel] at hc
  | fuel + 1, iters, items, hc => by
    induction items with
    | nil => simp [evalItemsWithWarp, evalItemsWithWarpNoTidFuel, evalItemsListNoTid]
    | cons item rest ih_rest =>
      unfold checkItemsWithWarpNoTidFuel checkItemsListNoTid at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hcur, hrest⟩ := hc
      have ih := ih_rest hrest
      unfold evalItemsWithWarp evalItemsWithWarpNoTidFuel evalItemsListNoTid
      dsimp only
      rw [show evalItemsListNoTid (tid / 32) L.nctaid cid params carried
          (evalItemsWithWarpNoTidFuel (tid / 32) L.nctaid cid params carried fuel) iters rest =
          evalItemsWithWarpNoTidFuel (tid / 32) L.nctaid cid params carried (fuel + 1) iters rest from rfl]
      rw [ih]
      cases item with
      | op site tag guard op numTerm =>
        dsimp only at hcur ⊢
        by_cases hgok : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried guard = true
        · have hg_eq := evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams hgok
          simp only [hgok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcur
          rw [hg_eq]
          by_cases hne : (evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried guard != some 1) = true
          · simp [hne]
          · have hnef : (evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried guard != some 1) = false :=
              Bool.eq_false_iff.mpr hne
            simp only [hnef, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcur ⊢
            obtain ⟨hnum, hop⟩ := hcur
            rw [evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams hnum]
            cases op with
            | mbarArrive b c tx _ =>
              dsimp only at hop ⊢
              rw [evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams hop]
            | mbarWaitParity b par =>
              dsimp only at hop ⊢
              rw [evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams hop]
            | _ => rfl
        · have hgf : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried guard = false :=
            Bool.eq_false_iff.mpr hgok
          simp [hgf] at hcur
      | loop depth tag iv guard trips step body =>
        dsimp only at hcur ⊢
        by_cases hgok : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried guard = true
        · have hg_eq := evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams hgok
          simp only [hgok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcur
          rw [hg_eq]
          by_cases hne : (evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried guard != some 1) = true
          · simp [hne]
          · have hnef : (evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried guard != some 1) = false :=
              Bool.eq_false_iff.mpr hne
            simp only [hnef, Bool.false_eq_true, ↓reduceIte] at hcur ⊢
            by_cases htok : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried trips = true
            · have ht_eq := evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams htok
              simp only [htok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcur
              rw [ht_eq]
              have hfold :
                  (List.range ((evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried trips).getD 0).toNat).foldl
                    (init := ([], [])) (fun (aAcc, cAcc) k =>
                      let (bA, bC) := evalItemsWithWarp tid (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid tid)) M₀ ((depth, k) :: iters) body
                      (aAcc ++ bA, cAcc ++ bC)) =
                  (List.range ((evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried trips).getD 0).toNat).foldl
                    (init := ([], [])) (fun (aAcc, cAcc) k =>
                      let (bA, bC) := evalItemsWithWarpNoTidFuel (tid / 32) L.nctaid cid params carried fuel ((depth, k) :: iters) body
                      (aAcc ++ bA, cAcc ++ bC)) := by
                apply foldl_range_pair_eq
                intro k hk
                exact evalItemsWithWarp_eq_noTidFuel (M₀ := M₀) (tid := tid) hparams carried fuel ((depth, k) :: iters) body
                  (List.all_eq_true.mp hcur k hk)
              dsimp only at hfold ⊢
              rw [hfold]
            · have htf : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried trips = false :=
                Bool.eq_false_iff.mpr htok
              simp [htf] at hcur
        · have hgf : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried guard = false :=
            Bool.eq_false_iff.mpr hgok
          simp [hgf] at hcur

theorem evalItemsWithWarp_eq_noTid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Transcendental 𝕜]
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {tid : Nat}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    (hc : checkItemsWithWarpNoTid L.nctaid cid params carried iters items = true) :
    evalItemsWithWarp tid (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid tid)) M₀ iters items =
      evalItemsWithWarpNoTid (tid / 32) L.nctaid cid params carried iters items :=
  evalItemsWithWarp_eq_noTidFuel hparams carried 16 iters items hc

/-- One-level structural list evaluator for `evalBarPhaseEventsNoTid`. -/
def evalBarPhaseEventsListNoTid (ntid : Nat) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ)
    (evalBody : List (Nat × Nat) → List SyncItemSummary → List (Nat × Nat × Bool))
    (iters : List (Nat × Nat)) : List SyncItemSummary → List (Nat × Nat × Bool)
  | [] => []
  | item :: rest =>
    let envI := mkDlfEnvNoTid nctaid cid params iters
    let cur :=
      match item with
      | .op _ _ guard op _ =>
        if evalSymWithCarried envI carried guard != some 1 then []
        else
          match op with
          | .barSync id cntOpt => [(barObjId id, cntOpt.getD ntid, false)]
          | .barArrive id cnt => [(barObjId id, cnt, true)]
          | _ => []
      | .loop depth _ _ guard trips _ body =>
        if evalSymWithCarried envI carried guard != some 1 then []
        else
          let nTrips := ((evalSymWithCarried envI carried trips).getD 0).toNat
          (List.range nTrips).foldl (init := []) fun acc k =>
            acc ++ evalBody ((depth, k) :: iters) body
    cur ++ evalBarPhaseEventsListNoTid ntid nctaid cid params carried evalBody iters rest

/-- Fuel-bounded structural evaluator for `evalBarPhaseEventsNoTid` (kernel-reducible for `decide`). -/
def evalBarPhaseEventsNoTidFuel (ntid : Nat) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ) :
    Nat → List (Nat × Nat) → List SyncItemSummary → List (Nat × Nat × Bool)
  | 0, _, _ => []
  | fuel + 1, iters, items =>
    evalBarPhaseEventsListNoTid ntid nctaid cid params carried
      (evalBarPhaseEventsNoTidFuel ntid nctaid cid params carried fuel) iters items

/-- Pure-integer version of `evalBarPhaseEvents`. -/
def evalBarPhaseEventsNoTid (ntid : Nat) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary) : List (Nat × Nat × Bool) :=
  evalBarPhaseEventsNoTidFuel ntid nctaid cid params carried 16 iters items

private theorem foldl_range_list_eq {α : Type} (n : Nat) (f g : Nat → List α)
    (hfg : ∀ k ∈ List.range n, f k = g k) :
    ∀ init : List α,
      (List.range n).foldl (init := init) (fun acc k => acc ++ f k) =
      (List.range n).foldl (init := init) (fun acc k => acc ++ g k) := by
  have hgen : ∀ (l : List Nat), (∀ k ∈ l, f k = g k) → ∀ init : List α,
      l.foldl (init := init) (fun acc k => acc ++ f k) =
      l.foldl (init := init) (fun acc k => acc ++ g k) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro h init
      simp only [List.foldl_cons]
      rw [h x (List.mem_cons_self ..)]
      exact ih (fun k hk => h k (List.mem_cons_of_mem x hk)) _
  exact hgen (List.range n) hfg

theorem evalBarPhaseEvents_eq_noTidFuel {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Transcendental 𝕜]
    {ntid : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {tid : Nat}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ) :
    ∀ (fuel : Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary),
      checkItemsWithWarpNoTidFuel L.nctaid cid params carried fuel iters items = true →
      evalBarPhaseEvents ntid (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid tid)) M₀ iters items =
        evalBarPhaseEventsNoTidFuel ntid L.nctaid cid params carried fuel iters items
  | 0, iters, items, hc => by
    cases items with
    | nil => simp [evalBarPhaseEvents, evalBarPhaseEventsNoTidFuel]
    | cons _ _ => simp [checkItemsWithWarpNoTidFuel] at hc
  | fuel + 1, iters, items, hc => by
    induction items with
    | nil => simp [evalBarPhaseEvents, evalBarPhaseEventsNoTidFuel, evalBarPhaseEventsListNoTid]
    | cons item rest ih_rest =>
      unfold checkItemsWithWarpNoTidFuel checkItemsListNoTid at hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hcur, hrest⟩ := hc
      have ih := ih_rest hrest
      unfold evalBarPhaseEvents evalBarPhaseEventsNoTidFuel evalBarPhaseEventsListNoTid
      dsimp only
      rw [show evalBarPhaseEventsListNoTid ntid L.nctaid cid params carried
          (evalBarPhaseEventsNoTidFuel ntid L.nctaid cid params carried fuel) iters rest =
          evalBarPhaseEventsNoTidFuel ntid L.nctaid cid params carried (fuel + 1) iters rest from rfl]
      rw [ih]
      congr 1
      cases item with
      | op site tag guard op numTerm =>
        dsimp only at hcur ⊢
        by_cases hgok : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried guard = true
        · rw [evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams hgok]
        · have hgf : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried guard = false :=
            Bool.eq_false_iff.mpr hgok
          simp [hgf] at hcur
      | loop depth tag iv guard trips step body =>
        dsimp only at hcur ⊢
        by_cases hgok : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried guard = true
        · have hg_eq := evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams hgok
          simp only [hgok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcur
          rw [hg_eq]
          by_cases hne : (evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried guard != some 1) = true
          · simp [hne]
          · have hnef : (evalSymWithCarried (mkDlfEnvNoTid L.nctaid cid params iters) carried guard != some 1) = false :=
              Bool.eq_false_iff.mpr hne
            simp only [hnef, Bool.false_eq_true, ↓reduceIte] at hcur ⊢
            by_cases htok : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried trips = true
            · have ht_eq := evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := tid) hparams htok
              simp only [htok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcur
              rw [ht_eq]
              apply foldl_range_list_eq
              intro k hk
              exact evalBarPhaseEvents_eq_noTidFuel (ntid := ntid) (M₀ := M₀) (tid := tid) hparams carried fuel
                ((depth, k) :: iters) body (List.all_eq_true.mp hcur k hk)
            · have htf : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried trips = false :=
                Bool.eq_false_iff.mpr htok
              simp [htf] at hcur
        · have hgf : checkSymInt (mkDlfEnvNoTid L.nctaid cid params iters) carried guard = false :=
            Bool.eq_false_iff.mpr hgok
          simp [hgf] at hcur

theorem evalBarPhaseEvents_eq_noTid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Transcendental 𝕜]
    {ntid : Nat} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {tid : Nat}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary)
    (hc : checkItemsWithWarpNoTid L.nctaid cid params carried iters items = true) :
    evalBarPhaseEvents ntid (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid tid)) M₀ iters items =
      evalBarPhaseEventsNoTid ntid L.nctaid cid params carried iters items :=
  evalBarPhaseEvents_eq_noTidFuel hparams carried 16 iters items hc

/-- Pure-integer version of `barPhaseCounts`. -/
def barPhaseCountsNoTid (S : DlfSummary) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (o : Nat) (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) : List Nat :=
  let perGroup := S.groups.map fun g =>
    match g.threads.head? with
    | none => []
    | some _ =>
      let evs := (evalBarPhaseEventsNoTid S.ntid nctaid cid params carried [] g.items).filter (·.1 == o)
      (collapseBarPhases evs).map (·.2)
  perGroup.foldl (init := []) fun best cur => if cur.length > best.length then cur else best

/-- Pure-integer version of `evalCtaThreadWithWarp`. -/
def evalCtaThreadWithWarpNoTid (S : DlfSummary) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (t : Nat) (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) :
    (List (SyncAct × ℤ) × List (Nat × Nat)) × List (List (SyncAct × ℤ)) :=
  match S.groups.find? (fun g => g.threads.contains t) with
  | none => (([], []), [])
  | some g =>
    let (raw, copies) := evalItemsWithWarpNoTid (t / 32) nctaid cid params carried [] g.items
    (DlfSummary.numberRawActs raw, copies)

/-- Pure-integer version of `allEvaluatedThreadsWithWarp`. -/
def allEvaluatedThreadsWithWarpNoTid (S : DlfSummary) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) :
    Array (List (SyncAct × ℤ)) :=
  let perTid := (List.range S.ntid).map (fun t => evalCtaThreadWithWarpNoTid S nctaid cid params t carried)
  let ctaActs := perTid.map (·.1.1)
  let copyActs := perTid.flatMap (·.2)
  (ctaActs ++ copyActs).toArray

/-- Pure-integer version of `syncModelWithWarp.need`. -/
def needWithWarpNoTid (S : DlfSummary) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (o phase : Nat) (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) : Nat :=
  if o % 5 == 4 then 32
  else if o % 5 == 3 then 128
  else if o % 5 == 1 then
    let cs := barPhaseCountsNoTid S nctaid cid params o carried
    max 1 ((cs[phase]?).getD (cs.headD S.ntid))
  else
    match S.objects.find? (·.objId == o) with
    | some ob => max 1 ((evalSymWithCarried (mkDlfEnvNoTid nctaid cid params []) carried ob.need).getD 1).toNat
    | none => 1

/-- Check all groups and objects of `S` satisfy `checkItemsWithWarpNoTid` and `checkSymInt`. -/
def checkDlfSummaryNoTid (S : DlfSummary) (nctaid cid : Dim3) (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) : Bool :=
  S.groups.all (fun g => checkItemsWithWarpNoTid nctaid cid params carried [] g.items) &&
  S.objects.all (fun ob => checkSymInt (mkDlfEnvNoTid nctaid cid params []) carried ob.need)

theorem allEvaluatedThreadsWithWarp_eq_noTid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none)
    (hchk : checkDlfSummaryNoTid S L.nctaid cid params carried = true) :
    allEvaluatedThreadsWithWarp S L cid M₀ zeroCutVal carried =
      allEvaluatedThreadsWithWarpNoTid S L.nctaid cid params carried := by
  unfold checkDlfSummaryNoTid at hchk
  simp only [Bool.and_eq_true] at hchk
  have hgroups := List.all_eq_true.mp hchk.1
  unfold allEvaluatedThreadsWithWarp allEvaluatedThreadsWithWarpNoTid
  have hper : (List.range S.ntid).map (fun t => evalCtaThreadWithWarp S L cid M₀ zeroCutVal t carried) =
      (List.range S.ntid).map (fun t => evalCtaThreadWithWarpNoTid S L.nctaid cid params t carried) := by
    apply List.map_congr_left
    intro t _
    unfold evalCtaThreadWithWarp evalCtaThreadWithWarpNoTid
    cases hfind : S.groups.find? (fun g => g.threads.contains t) with
    | none => rfl
    | some g =>
      have hgmem := List.mem_of_find?_eq_some hfind
      dsimp only
      rw [evalItemsWithWarp_eq_noTid hparams carried [] g.items (hgroups g hgmem)]
  rw [hper]

theorem needWithWarp_eq_noTid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none)
    (hchk : checkDlfSummaryNoTid S L.nctaid cid params carried = true)
    (o phase : Nat) :
    (syncModelWithWarp S L cid M₀ zeroCutVal carried).need o phase =
      needWithWarpNoTid S L.nctaid cid params o phase carried := by
  unfold checkDlfSummaryNoTid at hchk
  simp only [Bool.and_eq_true] at hchk
  have hgroups := List.all_eq_true.mp hchk.1
  have hobjs := List.all_eq_true.mp hchk.2
  unfold syncModelWithWarp needWithWarpNoTid
  dsimp only
  split_ifs with h4 h3 h1
  · rfl
  · rfl
  · have hbar : barPhaseCounts S L cid M₀ zeroCutVal o carried = barPhaseCountsNoTid S L.nctaid cid params o carried := by
      unfold barPhaseCounts barPhaseCountsNoTid
      dsimp only
      congr 1
      apply List.map_congr_left
      intro g hg
      cases hhd : g.threads.head? with
      | none => rfl
      | some t =>
        dsimp only
        rw [evalBarPhaseEvents_eq_noTid (ntid := S.ntid) hparams carried [] g.items (hgroups g hg)]
    rw [hbar]
  · cases hfind : S.objects.find? (·.objId == o) with
    | none => rfl
    | some ob =>
      have hob := List.mem_of_find?_eq_some hfind
      have hev := evalInt_eq_eval_of_checkSymInt (M₀ := M₀) (tid := 0) (iters := []) hparams (hobjs ob hob)
      have hnil : iterListEnv (withCarriedEnv carried (cutThreadEnv zeroCutVal L cid 0)) [] =
          withCarriedEnv carried (cutThreadEnv zeroCutVal L cid 0) := by
        funext v; cases v <;> rfl
      rw [hnil] at hev
      exact congrArg (fun x => max 1 (x.getD 1).toNat) hev

/-- Fast per-thread action lookup without recomputing `allEvaluatedThreadsWithWarpNoTid` when
`evalItemsWithWarpNoTid` yields no copy threads (which holds for `evalItemsWithWarp`). -/
theorem evalItemsWithWarpNoTidFuel_copies_empty (warpId : Nat) (nctaid cid : Dim3)
    (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ) :
    ∀ (fuel : Nat) (iters : List (Nat × Nat)) (items : List SyncItemSummary),
      (evalItemsWithWarpNoTidFuel warpId nctaid cid params carried fuel iters items).2 = []
  | 0, _, _ => rfl
  | fuel + 1, iters, items => by
    induction items with
    | nil => rfl
    | cons item rest ih_rest =>
      unfold evalItemsWithWarpNoTidFuel evalItemsListNoTid
      dsimp only
      rw [show evalItemsListNoTid warpId nctaid cid params carried
          (evalItemsWithWarpNoTidFuel warpId nctaid cid params carried fuel) iters rest =
          evalItemsWithWarpNoTidFuel warpId nctaid cid params carried (fuel + 1) iters rest from rfl]
      rw [ih_rest, List.append_nil]
      cases item with
      | op _ _ guard op _ =>
        dsimp only
        split_ifs
        · rfl
        · cases op <;> (try rfl)
          dsimp only; split_ifs <;> rfl
      | loop depth _ _ guard trips _ body =>
        dsimp only
        split_ifs
        · rfl
        · have hfold : ∀ (l : List Nat) (a0 : List (SyncAct × ℤ × Bool)),
              (l.foldl (init := (a0, ([] : List (List (SyncAct × ℤ))))) fun (aAcc, cAcc) k =>
                let (bA, bC) := evalItemsWithWarpNoTidFuel warpId nctaid cid params carried fuel ((depth, k) :: iters) body
                (aAcc ++ bA, cAcc ++ bC)).2 = [] := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons x xs ih =>
              intro a0
              simp only [List.foldl_cons]
              have h2 := evalItemsWithWarpNoTidFuel_copies_empty warpId nctaid cid params carried fuel ((depth, x) :: iters) body
              have hpair : evalItemsWithWarpNoTidFuel warpId nctaid cid params carried fuel ((depth, x) :: iters) body =
                  ((evalItemsWithWarpNoTidFuel warpId nctaid cid params carried fuel ((depth, x) :: iters) body).1, []) :=
                Prod.ext rfl h2
              rw [hpair]
              simpa using ih (a0 ++ (evalItemsWithWarpNoTidFuel warpId nctaid cid params carried fuel ((depth, x) :: iters) body).1)
          exact hfold _ []

theorem evalItemsWithWarpNoTid_copies_empty (warpId : Nat) (nctaid cid : Dim3)
    (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none)
    (iters : List (Nat × Nat)) (items : List SyncItemSummary) :
    (evalItemsWithWarpNoTid warpId nctaid cid params carried iters items).2 = [] :=
  evalItemsWithWarpNoTidFuel_copies_empty warpId nctaid cid params carried 16 iters items

theorem allEvaluatedThreadsWithWarpNoTid_size (S : DlfSummary) (nctaid cid : Dim3)
    (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ := fun _ _ _ _ _ => none) :
    (allEvaluatedThreadsWithWarpNoTid S nctaid cid params carried).size = S.ntid := by
  unfold allEvaluatedThreadsWithWarpNoTid
  have hcopy : ((List.range S.ntid).map (fun t => evalCtaThreadWithWarpNoTid S nctaid cid params t carried)).flatMap (·.2) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    unfold evalCtaThreadWithWarpNoTid
    cases S.groups.find? (fun g => g.threads.contains t) with
    | none => rfl
    | some g => exact evalItemsWithWarpNoTid_copies_empty (t / 32) nctaid cid params carried [] g.items
  simp [hcopy]

theorem allEvaluatedThreadsWithWarpNoTid_getElem (S : DlfSummary) (nctaid cid : Dim3)
    (params : List (Nat × Width × ℤ))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ)
    (t : Nat)
    (ht : t < (allEvaluatedThreadsWithWarpNoTid S nctaid cid params carried).size) :
    (allEvaluatedThreadsWithWarpNoTid S nctaid cid params carried)[t]'ht =
      (evalCtaThreadWithWarpNoTid S nctaid cid params t carried).1.1 := by
  have hts : t < S.ntid := by rwa [allEvaluatedThreadsWithWarpNoTid_size S nctaid cid params carried] at ht
  unfold allEvaluatedThreadsWithWarpNoTid
  have hcopy : ((List.range S.ntid).map (fun t => evalCtaThreadWithWarpNoTid S nctaid cid params t carried)).flatMap (·.2) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    unfold evalCtaThreadWithWarpNoTid
    cases S.groups.find? (fun g => g.threads.contains u) with
    | none => rfl
    | some g => exact evalItemsWithWarpNoTid_copies_empty (u / 32) nctaid cid params carried [] g.items
  simp [hcopy, hts]

theorem syncModelWithWarp_prog_eq_noTid {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Transcendental 𝕜]
    {S : DlfSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3}
    {params : List (Nat × Width × ℤ)}
    (hparams : ∀ p ∈ params, MemRead.load L.param p.1 p.2.1 = some (.int p.2.2))
    (carried : Nat → Nat → Nat → ℤ → ℤ → Option ℤ)
    (hchk : checkDlfSummaryNoTid S L.nctaid cid params carried = true)
    (t : Fin (allEvaluatedThreadsWithWarp S L cid M₀ zeroCutVal carried).size) :
    (syncModelWithWarp S L cid M₀ zeroCutVal carried).prog t =
      (evalCtaThreadWithWarpNoTid S L.nctaid cid params t.1 carried).1.1.map (·.1) := by
  have hths := allEvaluatedThreadsWithWarp_eq_noTid (M₀ := M₀) hparams carried hchk
  have ht' : t.1 < (allEvaluatedThreadsWithWarpNoTid S L.nctaid cid params carried).size := by
    rw [← hths]; exact t.2
  have hget : (allEvaluatedThreadsWithWarp S L cid M₀ zeroCutVal carried)[t.1]'t.2 =
      (allEvaluatedThreadsWithWarpNoTid S L.nctaid cid params carried)[t.1]'ht' := by
    congr 1
  unfold syncModelWithWarp
  dsimp only
  rw [hget, allEvaluatedThreadsWithWarpNoTid_getElem S L.nctaid cid params carried t.1 ht']

end DlfWarp

end PtxSem.Symbolic.Reconstruct.Disproof
