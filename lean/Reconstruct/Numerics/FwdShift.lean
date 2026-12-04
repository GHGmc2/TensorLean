import Reconstruct.Numerics.InfReplay

/-!
# Shift-Reading Core, Integer Intervals & TensorCore Replay Rules (`Reconstruct.Numerics.FwdShift`)

Pure, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT, zero `sorryAx`,
zero `opaque`, zero custom axioms) verification rules for:
1. Shift-reading semantic predicates (`ShiftDyHolds`, `ShiftInfHolds`, `ShiftMagHolds`,
   `ShiftLaneHolds`, `ShiftWriteHolds`) and the root bridge `shiftWrite_to_writeDyEst`.
2. Pure kernel integer interval arithmetic (`evalIntIv` + `evalIntIv_sound`), proving loop trip
   bounds (`1 ≤ trips ≤ N_max`) in a single `CheckTree` leaf.
3. Shift-reading arithmetic, conversion, selection, `bf16` read-tree, `wgElem`, `familyReadOf`,
   `readOf`, `cvtPack`, `initCell(32)` read word, and `pack.b64` write rules.
4. TensorCore `UniformDotBoundsHolds` + `mmaAcc` (`FDA(25)`) rules and deterministic
   weighted-average accumulation (`AvgHolds`) rules. -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound

/-! ## 1. Shift-Reading Predicates & Semantic Bridges -/

/-- Pointer-memoized runtime implementation of `noExactCallVars` (visits each shared DAG node once). -/
def noExactCallVarsShared (x : SymTerm) : Bool :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (SymTerm.Memo Bool) Bool := match x with
    | .var v => pure (!isExactCallVar v)
    | .app1 _ a => SymTerm.memo x do go a
    | .app2 _ a b => SymTerm.memo x do pure ((← go a) && (← go b))
    | .app3 _ a b c => SymTerm.memo x do pure ((← go a) && (← go b) && (← go c))
    | _ => pure true

/-- Whether `t` mentions no exact-call variables (`carriedAt`, `readAt`, `familyAt`, `wgElemAt`). -/
@[implemented_by noExactCallVarsShared]
def noExactCallVars : SymTerm → Bool
  | .var v => !isExactCallVar v
  | .const _ | .unknown => true
  | .app1 _ a => noExactCallVars a
  | .app2 _ a b => noExactCallVars a && noExactCallVars b
  | .app3 _ a b c => noExactCallVars a && noExactCallVars b && noExactCallVars c

/-- Compositional exactness predicate (`t.noRounding = true ∧ noExactCallVars t = true`),
proved bottom-up over shared DAG nodes in O(|DAG|) kernel time without ever unfolding trees. -/
def ShiftExact (t : SymTerm) : Prop := t.noRounding = true ∧ noExactCallVars t = true

theorem ShiftExact.of_decide {t : SymTerm} (h : (t.noRounding && noExactCallVars t) = true) :
    ShiftExact t := Bool.and_eq_true _ _ |>.mp h

theorem ShiftExact.const (z : ℤ) : ShiftExact (.const z) := ⟨rfl, rfl⟩

theorem ShiftExact.unknown : ShiftExact .unknown := ⟨rfl, rfl⟩

theorem ShiftExact.var {v : Var} (h : isExactCallVar v = false) : ShiftExact (.var v) :=
  ⟨rfl, by simp [noExactCallVars, h]⟩

theorem ShiftExact.app1 {f : Fn1} {a : SymTerm} (hf : f.rounds = false) (ha : ShiftExact a) :
    ShiftExact (.app1 f a) :=
  ⟨by simp [SymTerm.noRounding, hf, ha.1], by simp [noExactCallVars, ha.2]⟩

theorem ShiftExact.app2 {f : Fn2} {a b : SymTerm} (hf : f.rounds = false)
    (ha : ShiftExact a) (hb : ShiftExact b) : ShiftExact (.app2 f a b) :=
  ⟨by simp [SymTerm.noRounding, hf, ha.1, hb.1], by simp [noExactCallVars, ha.2, hb.2]⟩

theorem ShiftExact.app3 {f : Fn3} {a b c : SymTerm} (hf : f.rounds = false)
    (ha : ShiftExact a) (hb : ShiftExact b) (hc : ShiftExact c) : ShiftExact (.app3 f a b c) :=
  ⟨by simp [SymTerm.noRounding, hf, ha.1, hb.1, hc.1], by simp [noExactCallVars, ha.2, hb.2, hc.2]⟩

/-- One-level `readExpShift` children helper (mirrors `readExpChildren` for `shiftSites`). -/
def readExpShiftChildren (sites : List Nat) : SymTerm → SymTerm
  | .app1 g a => .app1 g (readExpShift sites a)
  | .app2 g a b => .app2 g (readExpShift sites a) (readExpShift sites b)
  | .app3 g a b c => .app3 g (readExpShift sites a) (readExpShift sites b) (readExpShift sites c)
  | x => x

/-- Whether `t` is a shift-assert site node `.app1 (.assumed s) _` with `s ∈ sites`. -/
def isShiftSiteNode (sites : List Nat) : SymTerm → Bool
  | .app1 (.assumed s) _ => sites.contains s
  | _ => false

theorem log2eMultipleShift_snd (sites : List Nat) :
    ∀ t : SymTerm, (log2eMultipleShift sites t).map Prod.snd = t.log2eMultiple.map Prod.snd
  | .const z => by cases z with | ofNat n => cases n <;> rfl | negSucc _ => rfl
  | .var _ | .unknown | .app1 _ _ => rfl
  | .app2 g a b => by
    cases g with
    | fbin op m ty =>
      cases ty with
      | f32 =>
        cases op with
        | mul =>
          cases b with
          | const c =>
            by_cases hc : c = fp32Log2e
            · simp [log2eMultipleShift, SymTerm.log2eMultiple, hc]
            · cases a with
              | const c' =>
                by_cases hc' : c' = fp32Log2e <;> simp [log2eMultipleShift, SymTerm.log2eMultiple, hc, hc']
              | _ => simp [log2eMultipleShift, SymTerm.log2eMultiple, hc]
          | _ =>
            cases a with
            | const c =>
              by_cases hc : c = fp32Log2e <;> simp [log2eMultipleShift, SymTerm.log2eMultiple, hc]
            | _ => rfl
        | add | sub =>
          have iha := log2eMultipleShift_snd sites a
          have ihb := log2eMultipleShift_snd sites b
          simp only [log2eMultipleShift, SymTerm.log2eMultiple]
          cases ha : log2eMultipleShift sites a <;> cases ha' : a.log2eMultiple <;> simp_all
          cases hb : log2eMultipleShift sites b <;> cases hb' : b.log2eMultiple <;> simp_all
        | _ => simp [log2eMultipleShift, SymTerm.log2eMultiple]
      | _ => simp [log2eMultipleShift, SymTerm.log2eMultiple]
    | _ => simp [log2eMultipleShift, SymTerm.log2eMultiple]
  | .app3 g c a b => by
    cases g with
    | selp =>
      have iha := log2eMultipleShift_snd sites a
      have ihb := log2eMultipleShift_snd sites b
      simp only [log2eMultipleShift, SymTerm.log2eMultiple]
      cases ha : log2eMultipleShift sites a <;> cases ha' : a.log2eMultiple <;> simp_all
      cases hb : log2eMultipleShift sites b <;> cases hb' : b.log2eMultiple <;> simp_all
    | _ => simp [log2eMultipleShift, SymTerm.log2eMultiple]

theorem readExpShift_assumed_mem {sites : List Nat} {s : Nat} (hs : sites.contains s = true) (a : SymTerm) :
    readExpShift sites (.app1 (.assumed s) a) = .app1 (.assumed s) a := by
  unfold readExpShift; simp only [hs, ↓reduceIte]

theorem readExpShift_assumed_notMem {sites : List Nat} {s : Nat} (hs : sites.contains s = false) (a : SymTerm) :
    readExpShift sites (.app1 (.assumed s) a) = .app1 (.assumed s) (readExpShift sites a) := by
  conv_lhs => unfold readExpShift
  simp only [hs, Bool.false_eq_true, ↓reduceIte]

theorem readExpShift_of_readsMath_false {sites : List Nat} {t : SymTerm}
    (hm : readsMath t = false) (hs : isShiftSiteNode sites t = false) :
    readExpShift sites t = readExpShiftChildren sites t := by
  cases t with
  | const _ | var _ | unknown => rfl
  | app3 g x y z =>
    unfold readExpShift
    split
    all_goals first
      | rfl
      | (rename_i hne; exact (hne _ _ _ _ rfl).elim)
      | (rename_i heq; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq <;>
          first | rfl | (split_ifs with hc <;> first | rfl | (simp [readsMath, hc] at hm)))
      | simp_all [readExpShiftChildren]
  | app2 g x y =>
    unfold readExpShift
    split
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i m m' z c heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hc : c ≠ fp32Ln2 := by intro hc; simp [readsMath, hc] at hm
      simp only [hc, ↓reduceIte, readExpShiftChildren]; rfl
    · rename_i m c m' z heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hc : c ≠ fp32Ln2 := by intro hc; simp [readsMath, hc] at hm
      simp only [hc, ↓reduceIte, readExpShiftChildren]; rfl
    all_goals first | rfl | (rename_i heq; obtain ⟨rfl, rfl, rfl⟩ := heq; rfl) | simp_all
  | app1 g x =>
    have hmul (m' : FMods) (y : SymTerm) (c : ℤ) (hln : isLg2 y = true → c ≠ fp32Ln2) :
        readExpShift sites (.app2 (.fbin .mul m' .f32) y (.const c)) =
          .app2 (.fbin .mul m' .f32) (readExpShift sites y) (.const c) ∧
        readExpShift sites (.app2 (.fbin .mul m' .f32) (.const c) y) =
          .app2 (.fbin .mul m' .f32) (.const c) (readExpShift sites y) := by
      cases y with
      | app1 g' a' =>
        cases g' <;> try exact ⟨rfl, rfl⟩
        rename_i op m'' ty
        cases op <;> try exact ⟨rfl, rfl⟩
        cases ty <;> try exact ⟨rfl, rfl⟩
        have := hln rfl
        constructor <;> (unfold readExpShift; simp [this])
      | _ => exact ⟨rfl, rfl⟩
    cases g with
    | assumed s =>
      simp only [isShiftSiteNode] at hs
      unfold readExpShift; simp only [readExpShiftChildren, hs, Bool.false_eq_true, ↓reduceIte]
    | fun1 op m ty =>
      cases op with
      | ex2 =>
        cases ty with
        | f32 =>
          have hfb (heq : readExpShift sites (.app1 (.fun1 .ex2 m .f32) x) =
              match Fn1.fun1 .ex2 m .f32, log2eMultipleShift sites x with
              | .fun1 .ex2 m .f32, some (z, true) => .app1 (.fun1 .exp m .f32) z
              | _, _ => .app1 (.fun1 .ex2 m .f32) (readExpShift sites x))
              (hmfb : (match Fn1.fun1 .ex2 m .f32, x.log2eMultiple with | .fun1 .ex2 _ .f32, some (_, true) => true | _, _ => false) = false) :
              readExpShift sites (.app1 (.fun1 .ex2 m .f32) x) =
                readExpShiftChildren sites (.app1 (.fun1 .ex2 m .f32) x) := by
            rw [heq]
            cases hlog : log2eMultipleShift sites x with
            | none => rfl
            | some p =>
              cases p with
              | mk z kb =>
                cases kb with
                | false => rfl
                | true =>
                  have hsnd := log2eMultipleShift_snd sites x
                  rw [hlog] at hsnd
                  cases hx : x.log2eMultiple with
                  | none => simp [hx] at hsnd
                  | some p' =>
                    cases p' with
                    | mk z' kb' => simp [hx] at hsnd; subst hsnd; simp [hx] at hmfb
          have hleft (m' : FMods) (c : ℤ) (w : SymTerm)
              (hnoC : ∀ c' : ℤ, w ≠ .const c')
              (hm' : readsMath (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) w)) = false) :
              readExpShift sites (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) w)) =
                readExpShiftChildren sites (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) w)) := by
            have hc : c ≠ fp32Log2e := by intro hc; cases w <;> simp_all [readsMath]
            have hln : isLg2 w = true → c ≠ fp32Ln2 := by intro hl hcl; cases w <;> simp_all [readsMath]
            cases w with
            | const c' => exact (hnoC c' rfl).elim
            | _ =>
              conv_lhs => unfold readExpShift
              simp only [hc, ↓reduceIte, readExpShiftChildren, (hmul m' _ c hln).2]
          cases x with
          | app2 gx y z =>
            cases gx with
            | fbin op m' ty =>
              cases op with
              | mul =>
                cases ty with
                | f32 =>
                  cases z with
                  | const c =>
                    have hc : c ≠ fp32Log2e := by intro hc; simp [readsMath, hc] at hm
                    have hln : isLg2 y = true → c ≠ fp32Ln2 := by intro hy hcl; simp [readsMath, hy, hcl] at hm
                    conv_lhs => unfold readExpShift
                    simp only [hc, ↓reduceIte, readExpShiftChildren, (hmul m' y c hln).1]
                  | _ =>
                    cases y with
                    | const c => exact hleft m' c _ (fun _ h => by cases h) hm
                    | _ => exact hfb (by (conv_lhs => unfold readExpShift); rfl) (by unfold readsMath at hm; exact hm)
                | _ => exact hfb (by (conv_lhs => unfold readExpShift); rfl) (by unfold readsMath at hm; exact hm)
              | _ => exact hfb (by (conv_lhs => unfold readExpShift); rfl) (by unfold readsMath at hm; exact hm)
            | _ => exact hfb (by (conv_lhs => unfold readExpShift); rfl) (by unfold readsMath at hm; exact hm)
          | _ => exact hfb (by (conv_lhs => unfold readExpShift); rfl) (by unfold readsMath at hm; exact hm)
        | _ => unfold readExpShift; rfl
      | _ => unfold readExpShift; rfl
    | _ => unfold readExpShift; rfl

theorem readExpShift_eq_self_of_noRounding {sites : List Nat} :
    ∀ {t : SymTerm}, t.noRounding = true → readExpShift sites t = t := by
  intro t
  induction t with
  | const _ | var _ | unknown => intro _; rfl
  | app1 f a iha =>
    intro h
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnm : readsMath (.app1 f a) = false :=
      readsMath_of_noRounding (by simp [SymTerm.noRounding, h.1, h.2])
    cases f with
    | assumed s =>
      cases hmem : sites.contains s with
      | true => exact readExpShift_assumed_mem hmem a
      | false => rw [readExpShift_assumed_notMem hmem, iha h.2]
    | _ =>
      rw [readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren, iha h.2]
  | app2 f a b iha ihb =>
    intro h
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnm : readsMath (.app2 f a b) = false :=
      readsMath_of_noRounding (by simp [SymTerm.noRounding, h.1.1, h.1.2, h.2])
    rw [readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren, iha h.1.2, ihb h.2]
  | app3 f a b c iha ihb ihc =>
    intro h
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnm : readsMath (.app3 f a b c) = false :=
      readsMath_of_noRounding (by simp [SymTerm.noRounding, h.1.1.1, h.1.1.2, h.1.2, h.2])
    rw [readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren, iha h.1.1.2, ihb h.1.2, ihc h.2]

section ShiftCore

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- `ShiftDyHolds`: shift-reading exact value is finite in `[lo, hi]` and hardware value is finite
within `rel · |exact| + abs` of it. -/
def ShiftDyHolds (sites : List Nat) (e : DyEst) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (F : FloatFormat) (t : SymTerm) : Prop :=
  (0 : 𝕜) ≤ e.rel.toField ∧ (0 : 𝕜) ≤ e.abs.toField ∧
  ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 t = some vE →
    ∃ (exact hw : 𝕜) (vH : Val 𝕜), t.hwVal unspecified envHw M0 = some vH ∧
      FP.ofVal F vE = some (exact : ExtReal 𝕜) ∧
      FP.ofVal F vH = some (hw : ExtReal 𝕜) ∧
      e.lo.toField ≤ exact ∧ exact ≤ e.hi.toField ∧
      |hw - exact| ≤ e.rel.toField * |exact| + e.abs.toField

/-- `ShiftInfHolds`: shift-reading extended-real estimate (`-∞`, `+∞`, or finite `DyEst`). -/
def ShiftInfHolds (sites : List Nat) (ie : InfDyEst) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (F : FloatFormat) (t : SymTerm) : Prop :=
  (∀ e, ie.fin = some e → (0 : 𝕜) ≤ e.rel.toField ∧ (0 : 𝕜) ≤ e.abs.toField) ∧
  ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 t = some vE →
    ∃ vH : Val 𝕜, t.hwVal unspecified envHw M0 = some vH ∧
      ((ie.negInf = true ∧ FP.ofVal F vE = some ⊥ ∧ FP.ofVal F vH = some ⊥) ∨
       (ie.posInf = true ∧ FP.ofVal F vE = some ⊤ ∧ FP.ofVal F vH = some ⊤) ∨
       (∃ e, ie.fin = some e ∧ ∃ exact hw : 𝕜,
         FP.ofVal F vE = some (exact : ExtReal 𝕜) ∧
         FP.ofVal F vH = some (hw : ExtReal 𝕜) ∧
         e.lo.toField ≤ exact ∧ exact ≤ e.hi.toField ∧
         |hw - exact| ≤ e.rel.toField * |exact| + e.abs.toField))

/-- `ShiftMagHolds`: shift-reading magnitude-scaled estimate. -/
def ShiftMagHolds (sites : List Nat) (m : MagDyEst) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (F : FloatFormat) (t : SymTerm) : Prop :=
  (0 : 𝕜) ≤ m.mag.toField ∧ (0 : 𝕜) ≤ m.abs.toField ∧ (0 : 𝕜) ≤ m.magHi.toField ∧
  ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 t = some vE →
    ∃ (exact hw M : 𝕜) (vH : Val 𝕜), t.hwVal unspecified envHw M0 = some vH ∧
      FP.ofVal F vE = some (exact : ExtReal 𝕜) ∧
      FP.ofVal F vH = some (hw : ExtReal 𝕜) ∧
      |exact| ≤ M ∧ M ≤ m.magHi.toField ∧
      |hw - exact| ≤ m.mag.toField * M + m.abs.toField

/-- `ShiftLaneHolds`: shift-reading packed two-lane estimate. -/
def ShiftLaneHolds (sites : List Nat) (lanes : LaneDyEst) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (ty : FTy) (t : SymTerm) : Prop :=
  (∀ hi : Bool, (0 : 𝕜) ≤ (lanes.lane hi).rel.toField ∧ (0 : 𝕜) ≤ (lanes.lane hi).abs.toField) ∧
  ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 t = some vE →
    ∃ vH : Val 𝕜, t.hwVal unspecified envHw M0 = some vH ∧
      ∀ hi : Bool, ∃ exact hw : 𝕜,
        FP.elem ty hi vE = some (exact : ExtReal 𝕜) ∧
        FP.elem ty hi vH = some (hw : ExtReal 𝕜) ∧
        (lanes.lane hi).lo.toField ≤ exact ∧ exact ≤ (lanes.lane hi).hi.toField ∧
        |hw - exact| ≤ (lanes.lane hi).rel.toField * |exact| + (lanes.lane hi).abs.toField

/-- `ShiftWriteHolds`: shift-reading write estimate matching `WriteDyEst.Holds`. -/
def ShiftWriteHolds (sites : List Nat) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : WriteDyEst → SymTerm → Prop
  | .exact, t => ∀ v, shiftVal sites unspecified envS envHw M0 t = some v → t.hwVal unspecified envHw M0 = some v
  | .one F e m?, t =>
    ShiftDyHolds sites e unspecified envS envHw M0 F t ∧
    (match m? with | some m => ShiftMagHolds sites m unspecified envS envHw M0 F t | none => True)
  | .pair ty lanes m?, t =>
    ShiftLaneHolds sites lanes unspecified envS envHw M0 ty t ∧
    (match m? with
     | some (ml, mh) =>
       (0 : 𝕜) ≤ ml.mag.toField ∧ (0 : 𝕜) ≤ ml.abs.toField ∧ (0 : 𝕜) ≤ ml.magHi.toField ∧
       (0 : 𝕜) ≤ mh.mag.toField ∧ (0 : 𝕜) ≤ mh.abs.toField ∧ (0 : 𝕜) ≤ mh.magHi.toField ∧
       ∀ vE, shiftVal sites unspecified envS envHw M0 t = some vE →
         ∃ vH, t.hwVal unspecified envHw M0 = some vH ∧
           (∃ ex hw M : 𝕜, FP.elem ty false vE = some (ex : ExtReal 𝕜) ∧
             FP.elem ty false vH = some (hw : ExtReal 𝕜) ∧ |ex| ≤ M ∧ M ≤ ml.magHi.toField ∧
             |hw - ex| ≤ ml.mag.toField * M + ml.abs.toField) ∧
           (∃ ex hw M : 𝕜, FP.elem ty true vE = some (ex : ExtReal 𝕜) ∧
             FP.elem ty true vH = some (hw : ExtReal 𝕜) ∧ |ex| ≤ M ∧ M ≤ mh.magHi.toField ∧
             |hw - ex| ≤ mh.mag.toField * M + mh.abs.toField)
     | none => True)
  | .halves p lo hi, t =>
    ShiftWriteHolds sites unspecified envS envHw M0 lo (.app1 (.lo p) t) ∧
    ShiftWriteHolds sites unspecified envS envHw M0 hi (.app1 (.hi p) t)
  | .inf F ie, t => ShiftInfHolds sites ie unspecified envS envHw M0 F t
  | .orExactFp F w, t =>
    (∀ v, shiftVal sites unspecified envS envHw M0 t = some v →
      ∃ vH, t.hwVal unspecified envHw M0 = some vH ∧ FP.ofVal F vH = FP.ofVal F v) ∨
    ShiftWriteHolds sites unspecified envS envHw M0 w t

/-- Root bridge: if `shiftVal = exactVal` on `t`, then `ShiftWriteHolds` implies `WriteDyEst.Holds`. -/
theorem shiftWrite_to_writeDyEst {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {est : WriteDyEst} {t : SymTerm},
      shiftVal sites unspecified envS env M0 t = exactVal env M0 t →
      ShiftWriteHolds sites unspecified envS env M0 est t →
      est.Holds unspecified env M0 t
  | .exact, _, heq, h => fun v hv => h v (heq.trans hv)
  | .one F e m?, t, heq, h => by
    refine ⟨⟨h.1.1, h.1.2.1, fun v hv => h.1.2.2 v (heq.trans hv)⟩, ?_⟩
    cases m? with
    | none => trivial
    | some m => exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun v hv => h.2.2.2.2 v (heq.trans hv)⟩
  | .pair ty lanes m?, t, heq, h => by
    refine ⟨⟨h.1.1, fun v hv => h.1.2 v (heq.trans hv)⟩, ?_⟩
    cases m? with
    | none => trivial
    | some p =>
      obtain ⟨ml, mh⟩ := p
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        fun v hv => h.2.2.2.2.2.2.2 v (heq.trans hv)⟩
  | .halves p lo hi, t, heq, h => by
    have hLo : shiftVal sites unspecified envS env M0 (.app1 (.lo p) t) = exactVal env M0 (.app1 (.lo p) t) := by
      simp only [shiftVal, exactVal, readExpShift_of_readsMath_false (t := .app1 (.lo p) t) rfl rfl,
        readExpShiftChildren, shiftEvalVal, readExp_of_readsMath_false (t := .app1 (.lo p) t) rfl,
        readExpChildren, SymTerm.evalVal]
      exact congrArg (Option.bind · (Fn1.evalVal M0 (.lo p))) heq
    have hHi : shiftVal sites unspecified envS env M0 (.app1 (.hi p) t) = exactVal env M0 (.app1 (.hi p) t) := by
      simp only [shiftVal, exactVal, readExpShift_of_readsMath_false (t := .app1 (.hi p) t) rfl rfl,
        readExpShiftChildren, shiftEvalVal, readExp_of_readsMath_false (t := .app1 (.hi p) t) rfl,
        readExpChildren, SymTerm.evalVal]
      exact congrArg (Option.bind · (Fn1.evalVal M0 (.hi p))) heq
    exact ⟨shiftWrite_to_writeDyEst hLo h.1, shiftWrite_to_writeDyEst hHi h.2⟩
  | .inf F ie, t, heq, h => ⟨h.1, fun v hv => h.2 v (heq.trans hv)⟩
  | .orExactFp F w, _, heq, h =>
    h.elim (fun hEx => Or.inl fun v hv => hEx v (heq.trans hv))
           (fun hW => Or.inr (shiftWrite_to_writeDyEst heq hW))

theorem fn2_evalVal_eq_of_shiftAgree {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {f : Fn2} (hf : f.rounds = false) (u v : Val 𝕜) :
    f.evalVal envS M0 u v = f.evalVal envHw M0 u v := by
  cases f with
  | initElem t wd =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal, TensorRef.cell]
    cases t with
    | tmap a => simp only [hsh (.tmapBase a) rfl, hsh (.tmapStride a 1) rfl]
    | ptr p ss =>
      cases ss with
      | nil => simp only [hsh (.param p .w64) rfl]
      | cons s₁ r₁ =>
        cases r₁ with
        | nil => rfl
        | cons s₂ r₂ =>
          cases r₂ with
          | nil => simp only [hsh (.param p .w64) rfl, hsh (.param s₁ .w32) rfl, hsh (.param s₂ .w32) rfl]
          | cons _ _ => rfl
  | cutValue s w =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal]; exact hsh (.cutAt s _ _) rfl
  | carried s c i => simp [Fn2.rounds] at hf
  | readOf g s j => simp [Fn2.rounds] at hf
  | _ => cases u <;> cases v <;> rfl

private def envIntsS (env : Var → Option (Val 𝕜)) (v : Var) : Option ℤ :=
  match env v with | some (.int z) => some z | _ => none

private theorem eval_int_eq_of_shiftAgree {envS envHw : Var → Option (Val 𝕜)}
    (hsh : EnvShiftAgree envS envHw) :
    ∀ {t : SymTerm}, noExactCallVars t = true → t.eval (envIntsS envS) = t.eval (envIntsS envHw) := by
  intro t
  induction t with
  | const _ | unknown => intro _; rfl
  | var v =>
    intro h
    simp only [noExactCallVars, Bool.not_eq_true'] at h
    simp only [SymTerm.eval, envIntsS, hsh v h]
  | app1 f a iha =>
    intro h
    simp only [noExactCallVars] at h
    simp only [SymTerm.eval, iha h, Option.bind_eq_bind]
    cases a.eval (envIntsS envHw) with
    | none => rfl
    | some z =>
      cases f with
      | initCell w => simp only [Option.bind_some, Fn1.evalIn, envIntsS, hsh (.initCell z w) rfl]
      | _ => rfl
  | app2 f a b iha ihb =>
    intro h
    simp only [noExactCallVars, Bool.and_eq_true] at h
    simp only [SymTerm.eval, iha h.1, ihb h.2]
  | app3 f a b c iha ihb ihc =>
    intro h
    simp only [noExactCallVars, Bool.and_eq_true] at h
    cases f <;> simp [SymTerm.eval, iha h.1.1, ihb h.1.2, ihc h.2]

theorem indexInts_of_shiftAgree {envS envHw : Var → Option (Val 𝕜)}
    (hsh : EnvShiftAgree envS envHw) :
    ∀ {c : SymTerm}, noExactCallVars c = true → c.indexInts envS = c.indexInts envHw := by
  intro c
  induction c with
  | const z =>
    intro _
    cases z with
    | ofNat n => cases n <;> rfl
    | negSucc _ => rfl
  | var _ | unknown | app1 _ _ | app3 _ _ _ _ => intro _; rfl
  | app2 f a b _ ihb =>
    intro h
    cases f with
    | idxCons =>
      simp only [noExactCallVars, Bool.and_eq_true] at h
      simp only [SymTerm.indexInts, ihb h.2, Option.bind_eq_bind]
      exact congrArg (Option.bind · _) (eval_int_eq_of_shiftAgree hsh h.1)
    | _ => rfl

/-- On any `noRounding` term with no exact-call variables, `shiftVal` equals `evalVal envHw`
(and therefore also `hwVal unspecified envHw`), regardless of `shiftSites`. -/
theorem shiftVal_of_noRounding {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) :
    ∀ {t : SymTerm}, t.noRounding = true → noExactCallVars t = true →
      shiftVal sites unspecified envS envHw M0 t = t.evalVal envHw M0 := by
  intro t
  induction t with
  | const _ | unknown => intro _ _; rfl
  | var v =>
    intro _ hne
    simp only [noExactCallVars, Bool.not_eq_true'] at hne
    exact hsh v hne
  | app1 f a iha =>
    intro hnr hne
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_true'] at hnr
    simp only [noExactCallVars] at hne
    have hnm : readsMath (.app1 f a) = false :=
      readsMath_of_noRounding (by simp [SymTerm.noRounding, hnr.1, hnr.2])
    cases f with
    | assumed s =>
      cases hmem : sites.contains s with
      | true =>
        simp only [shiftVal, readExpShift_assumed_mem hmem, shiftEvalVal, hmem, ↓reduceIte]
        rw [hwVal_eq_evalVal unspecified envHw M0 a hnr.2]
        simp only [SymTerm.evalVal, Option.bind_eq_bind]
        cases a.evalVal envHw M0 <;> rfl
      | false =>
        simp only [shiftVal, readExpShift_assumed_notMem hmem, shiftEvalVal, hmem, Bool.false_eq_true, ↓reduceIte]
        have ha := iha hnr.2 hne
        simp only [shiftVal] at ha
        rw [ha]
        simp only [SymTerm.evalVal, Option.bind_eq_bind]
        cases a.evalVal envHw M0 <;> rfl
    | _ =>
      have ha := iha hnr.2 hne
      simp only [shiftVal] at ha ⊢
      rw [readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren]
      change (shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a)).bind (Fn1.evalVal M0 _) = _
      rw [ha]; rfl
  | app2 f a b iha ihb =>
    intro hnr hne
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_true'] at hnr
    simp only [noExactCallVars, Bool.and_eq_true] at hne
    have hnm : readsMath (.app2 f a b) = false :=
      readsMath_of_noRounding (by simp [SymTerm.noRounding, hnr.1.1, hnr.1.2, hnr.2])
    have ha := iha hnr.1.2 hne.1
    have hb := ihb hnr.2 hne.2
    simp only [shiftVal] at ha hb ⊢
    rw [readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren, shiftEvalVal, ha, hb]
    simp only [SymTerm.evalVal, Option.bind_eq_bind]
    cases a.evalVal envHw M0 <;> simp only [Option.bind_none, Option.bind_some]
    cases b.evalVal envHw M0 <;> simp only [Option.bind_none, Option.bind_some]
    exact fn2_evalVal_eq_of_shiftAgree hsh hnr.1.1 _ _
  | app3 f a b c iha ihb ihc =>
    intro hnr hne
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_true'] at hnr
    simp only [noExactCallVars, Bool.and_eq_true] at hne
    have hnm : readsMath (.app3 f a b c) = false :=
      readsMath_of_noRounding (by simp [SymTerm.noRounding, hnr.1.1.1, hnr.1.1.2, hnr.1.2, hnr.2])
    have ha := iha hnr.1.1.2 hne.1.1
    have hb := ihb hnr.1.2 hne.1.2
    have hc := ihc hnr.2 hne.2
    cases f with
    | wgElemOf g s w => simp [Fn3.rounds] at hnr
    | familyReadOf g s p => simp [Fn3.rounds] at hnr
    | reduce op k =>
      cases op <;> try simp [Fn3.rounds] at hnr
      all_goals
        simp only [shiftVal] at ha hb hc ⊢
        rw [readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren]
        simp only [shiftEvalVal, SymTerm.evalVal, ha, hb, hc]
    | selp =>
      simp only [shiftVal] at ha hb hc ⊢
      rw [readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren]
      simp only [shiftEvalVal, SymTerm.evalVal, ha, hb, hc]
    | _ =>
      simp only [shiftVal] at ha hb hc ⊢
      rw [readExpShift_of_readsMath_false hnm rfl, readExpShiftChildren]
      simp only [shiftEvalVal, SymTerm.evalVal, ha, hb, hc]

theorem shiftVal_of_isOpaqueTerm {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm}
    (h : isOpaqueTerm t = true) : shiftVal sites unspecified envS envHw M0 t = none := by
  cases t with
  | unknown => rfl
  | app1 f a =>
    cases f <;> simp only [isOpaqueTerm, Bool.false_eq_true] at h
    rename_i wd
    simp only [shiftVal, readExpShift_of_readsMath_false (t := .app1 (.initShared wd) a) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
    cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a) with
    | none => rfl
    | some v => cases v <;> simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Fn1.instr]
  | _ => simp [isOpaqueTerm] at h

theorem shiftVal_app1_some {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn1} {a : SymTerm} {v : Val 𝕜}
    (hm : readsMath (.app1 f a) = false) (hns : isShiftSiteNode sites (.app1 f a) = false)
    (h : shiftVal sites unspecified envS envHw M0 (.app1 f a) = some v) :
    ∃ va, shiftVal sites unspecified envS envHw M0 a = some va ∧ f.evalVal M0 va = some v := by
  simp only [shiftVal, readExpShift_of_readsMath_false hm hns, readExpShiftChildren] at h
  cases f with
  | assumed s =>
    simp only [isShiftSiteNode] at hns
    simp only [shiftEvalVal, hns, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨v, h, rfl⟩
  | _ =>
    change (shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a)).bind (Fn1.evalVal M0 _) = some v at h
    simpa [shiftVal, Option.bind_eq_some_iff] using h

theorem shiftVal_app2_some {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn2} {a b : SymTerm} {v : Val 𝕜}
    (hm : readsMath (.app2 f a b) = false)
    (h : shiftVal sites unspecified envS envHw M0 (.app2 f a b) = some v) :
    ∃ va vb, shiftVal sites unspecified envS envHw M0 a = some va ∧
      shiftVal sites unspecified envS envHw M0 b = some vb ∧ f.evalVal envS M0 va vb = some v := by
  simp only [shiftVal, readExpShift_of_readsMath_false hm rfl, readExpShiftChildren, shiftEvalVal,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, hva, vb, hvb, hf⟩ := h
  exact ⟨va, vb, hva, hvb, hf⟩

theorem shiftVal_ffma_some {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {m : FMods} {ty : FTy}
    {a b c : SymTerm} {v : Val 𝕜} (hm : readsMath (.app3 (.ffma m ty) a b c) = false)
    (h : shiftVal sites unspecified envS envHw M0 (.app3 (.ffma m ty) a b c) = some v) :
    ∃ va vb vc, shiftVal sites unspecified envS envHw M0 a = some va ∧
      shiftVal sites unspecified envS envHw M0 b = some vb ∧
      shiftVal sites unspecified envS envHw M0 c = some vc ∧
      Fn3.evalVal (.ffma m ty) va vb vc = some v := by
  simp only [shiftVal, readExpShift_of_readsMath_false hm rfl, readExpShiftChildren, shiftEvalVal,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, hva, vb, hvb, vc, hvc, hf⟩ := h
  exact ⟨va, vb, vc, hva, hvb, hvc, hf⟩

theorem shiftVal_selp_some {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {c a b : SymTerm} {v : Val 𝕜}
    (h : shiftVal sites unspecified envS envHw M0 (.app3 .selp c a b) = some v) :
    ∃ cv, shiftVal sites unspecified envS envHw M0 c = some cv ∧
      (if cv = .int 1 then shiftVal sites unspecified envS envHw M0 a
       else shiftVal sites unspecified envS envHw M0 b) = some v := by
  simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c a b) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  exact h

end ShiftCore

/-! ## 2. Pure Kernel Integer Interval Evaluator (`evalIntIv` + `evalIntIv_sound`) -/

/-- Exact signed/unsigned reading of `z` truncated to `w` bits. -/
def intRead (s : Bool) (w : Width) (z : ℤ) : ℤ :=
  if s then toSigned w (z % 2 ^ w.bits) else z % 2 ^ w.bits

/-- Full range of a `w`-bit integer (signed if `s`). -/
def fullIv (w : Width) (s : Bool) : ℤ × ℤ :=
  if s then (-(2 ^ (w.bits - 1)), 2 ^ (w.bits - 1) - 1) else (0, 2 ^ w.bits - 1)

/-- Clamp an exact mathematical interval `(lo, hi)` into `(w, s)` if it does not wrap; else `fullIv`. -/
def fitIv (w : Width) (s : Bool) (r : ℤ × ℤ) : ℤ × ℤ :=
  let f := fullIv w s
  if f.1 ≤ r.1 && r.2 ≤ f.2 then r else f

/-- Reinterpret an interval `(lo, hi)` already in `(w', s')` into `(w, s)`. -/
def recastIv (w : Width) (s : Bool) (w' : Width) (s' : Bool) (r : ℤ × ℤ) : ℤ × ℤ :=
  if w == w' && s == s' then r
  else if w == w' && s' && !s && 0 ≤ r.1 then r
  else if w == w' && !s' && s && r.2 < 2 ^ (w.bits - 1) then r
  else if w'.bits ≤ w.bits && 0 ≤ r.1 && r.2 < 2 ^ (w'.bits - 1) then fitIv w s r
  else fullIv w s

/-- Whether `op` is a pure arithmetic `IBin` (not bitwise `.and`/`.or`/`.xor`), so it never produces
a non-integer lane-bitwise value even when evaluated on arbitrary operands. -/
def isArithIBin : IBin → Bool
  | .add | .sub | .min | .max | .mulLo | .mulHi | .div | .rem | .maxRelu => true
  | .and | .or | .xor => false

/-- Whether `t` is guaranteed to evaluate only to `.int z` with `0 ≤ z < 2 ^ w.bits`. -/
def isPureIntW (S : KernelNumericsSummary) (w : Width) : SymTerm → Bool
  | .const z => decide (0 ≤ z ∧ z < 2 ^ w.bits)
  | .var (.param off pw) =>
    match S.intParamRange off pw with
    | some (lo, hi) => decide (0 ≤ lo ∧ hi < 2 ^ w.bits)
    | none => false
  | .var (.sreg r) =>
    match S.sregRanges.find? fun (r', _, _) => r' == r with
    | some (_, lo, hi) => decide (0 ≤ lo ∧ hi < 2 ^ w.bits)
    | none => false
  | .app1 (.assumed site) a =>
    (S.assumedIntRanges.any fun (s', wd, _, _, _, a') =>
      s' == site && wd.bits ≤ w.bits && symTermEq a' a) || isPureIntW S w a
  | .app1 (.iun _ t) _ => t.width.bits ≤ w.bits
  | .app1 (.cvt _ _ _ dt dw) _ => dt == dw && dw.bits ≤ w.bits
  | .app2 (.ibin op t) a b =>
    t.width.bits ≤ w.bits && (isArithIBin op || (isPureIntW S t.width a && isPureIntW S t.width b))
  | .app2 (.shl t) a b => t.width.bits ≤ w.bits && isPureIntW S t.width a && isPureIntW S .w32 b
  | .app2 (.shr t) a b =>
    t.width.bits ≤ w.bits && (t.basic == .s || (isPureIntW S t.width a && isPureIntW S .w32 b))
  | .app2 (.setp _ _) _ _ | .app2 (.pbin _) _ _ | .app2 (.zcmp _) _ _ => true
  | .app3 .selp _ a b => isPureIntW S w a && isPureIntW S w b
  | _ => false

/-- Pure kernel-reducible interval step for a single `IBin` operation over `(w', s')`. -/
def ibinIvStep (op : IBin) (w' : Width) (s' : Bool) (ra rc : ℤ × ℤ) : ℤ × ℤ :=
  match op with
  | .add => fitIv w' s' (ra.1 + rc.1, ra.2 + rc.2)
  | .sub => fitIv w' s' (ra.1 - rc.2, ra.2 - rc.1)
  | .min => (min ra.1 rc.1, min ra.2 rc.2)
  | .max => (max ra.1 rc.1, max ra.2 rc.2)
  | .mulLo =>
    let p1 := ra.1 * rc.1; let p2 := ra.1 * rc.2
    let p3 := ra.2 * rc.1; let p4 := ra.2 * rc.2
    fitIv w' s' (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))
  | .div =>
    if 1 ≤ rc.1 then
      ((if 0 ≤ ra.1 then ra.1.tdiv rc.2 else ra.1.tdiv rc.1),
       (if 0 ≤ ra.2 then ra.2.tdiv rc.1 else ra.2.tdiv rc.2))
    else fullIv w' s'
  | _ => fullIv w' s'

/-- Pure kernel-reducible integer interval evaluator without linear-form cancellation (used as the
no-wrap oracle inside `linForm` and as the base pass of `evalIntIv`). -/
def evalIntIvBase (S : KernelNumericsSummary) (w : Width) (s : Bool) : SymTerm → ℤ × ℤ
  | .const z => let v := intRead s w z; (v, v)
  | .var (.param off pw) =>
    match S.intParamRange off pw with
    | some (lo, hi) =>
      if decide (0 ≤ lo) && (pw == w || decide (hi < 2 ^ (pw.bits - 1) ∧ pw.bits ≤ w.bits)) then
        fitIv w s (lo, hi)
      else fullIv w s
    | none => fullIv w s
  | .var (.sreg r) =>
    match S.sregRanges.find? fun (r', _, _) => r' == r with
    | some (_, lo, hi) =>
      if decide (0 ≤ lo ∧ hi < 2 ^ w.bits) then fitIv w s (lo, hi) else fullIv w s
    | none => fullIv w s
  | .app1 (.assumed site) a =>
    let ra := evalIntIvBase S w s a
    match S.assumedIntRanges.find? fun (s', wd, _, _, _, a') =>
        s' == site && wd == w && symTermEq a' a with
    | some (_, wd, sg, lo, hi, _) =>
      let rb := recastIv w s wd sg (fitIv wd sg (lo, hi))
      if max ra.1 rb.1 ≤ min ra.2 rb.2 then (max ra.1 rb.1, min ra.2 rb.2) else rb
    | none => ra
  | .app2 (.setp ..) _ _ | .app2 (.pbin _) _ _ | .app2 (.zcmp _) _ _ => fitIv w s (0, 1)
  | .app2 (.ibin op ⟨b, w'⟩) a c =>
    let s' := b == .s
    if !isPureIntW S w' a || !isPureIntW S w' c then fullIv w s
    else
      let ra := evalIntIvBase S w' s' a
      let rc := evalIntIvBase S w' s' c
      recastIv w s w' s' (ibinIvStep op w' s' ra rc)
  | .app2 (.shr ⟨b, w'⟩) a (.const k) =>
    let s' := b == .s
    if isPureIntW S w' a && decide (0 ≤ k ∧ k < w'.bits) then
      let ra := evalIntIvBase S w' s' a
      recastIv w s w' s' (ra.1 / (2 ^ k.toNat : ℤ), ra.2 / (2 ^ k.toNat : ℤ))
    else fullIv w s
  | .app2 (.shl ⟨b, w'⟩) a (.const k) =>
    let s' := b == .s
    if isPureIntW S w' a && decide (0 ≤ k ∧ k < w'.bits) then
      let ra := evalIntIvBase S w' s' a
      recastIv w s w' s' (fitIv w' s' (ra.1 * (2 ^ k.toNat : ℤ), ra.2 * (2 ^ k.toNat : ℤ)))
    else fullIv w s
  | .app1 (.cvt ss st sd dt dw) a =>
    if isPureIntW S st a && decide (st.bits ≤ dt.bits ∧ dt == dw) then
      let ra := evalIntIvBase S st ss a
      if w == dt && s == true && decide (-(2 ^ (dt.bits - 1)) ≤ ra.1 ∧ ra.2 < 2 ^ (dt.bits - 1)) then
        ra
      else
        recastIv w s dt sd (fitIv dt sd ra)
    else fullIv w s
  | .app1 (.iun .neg ⟨b, w'⟩) a =>
    let s' := b == .s
    if isPureIntW S w' a then
      let ra := evalIntIvBase S w' s' a
      recastIv w s w' s' (fitIv w' s' (-ra.2, -ra.1))
    else fullIv w s
  | .app3 .selp _ a b =>
    let ra := evalIntIvBase S w s a
    let rb := evalIntIvBase S w s b
    (min ra.1 rb.1, max ra.2 rb.2)
  | _ => fullIv w s

/-- Linear form over typed integer atoms `(t, w, s)` (representing `intRead s w z` for `t`'s value). -/
abbrev IntLinForm := List ((SymTerm × Width × Bool) × ℤ) × ℤ

/-- Structural equality on typed integer atoms (kernel-reducible, zero pointer hashes). -/
def intAtomEq (a b : SymTerm × Width × Bool) : Bool :=
  a.2.1 == b.2.1 && a.2.2 == b.2.2 && symTermEq a.1 b.1

/-- Merge `(at_, c)` into a linear-form term list, summing coefficients on the first matching atom. -/
def mergeIntAtom (acc : List ((SymTerm × Width × Bool) × ℤ)) (at_ : SymTerm × Width × Bool) (c : ℤ) :
    List ((SymTerm × Width × Bool) × ℤ) :=
  match acc with
  | [] => if c == 0 then [] else [(at_, c)]
  | (a, c') :: rest =>
    if intAtomEq a at_ then
      if c + c' == 0 then rest else (a, c + c') :: rest
    else (a, c') :: mergeIntAtom rest at_ c

/-- Add two `IntLinForm`s, summing coefficients of equal atoms and dropping zero entries. -/
def addIntLinForms (p q : IntLinForm) : IntLinForm :=
  (q.1.foldl (init := p.1) fun acc (at_, c) => mergeIntAtom acc at_ c, p.2 + q.2)

/-- Scale an `IntLinForm` by integer `k`. -/
def scaleIntLinForm (k : ℤ) (p : IntLinForm) : IntLinForm :=
  (p.1.filterMap fun (at_, c) => if k * c == 0 then none else some (at_, k * c), k * p.2)

/-- Check whether `x` is a non-wrapping `w`-bit integer expression whose `(w, s)` reading fits
strictly inside `fullIv w s` (computed via `evalIntIvBase`). -/
def ivFitsNoWrap (S : KernelNumericsSummary) (w : Width) (s : Bool) (lo hi : ℤ) : Bool :=
  let f := fullIv w s
  decide (f.1 ≤ lo ∧ hi ≤ f.2)

/-- Decompose a pure integer term `x` into an exact `IntLinForm` representing `intRead s w z`,
expanding non-wrapping `.add`, `.sub`, `.mulLo _ (.const k)`, and widening `.cvt` nodes. -/
def intLinForm (S : KernelNumericsSummary) (w : Width) (s : Bool) : SymTerm → IntLinForm
  | .const z => ([], intRead s w z)
  | x@(.app2 (.ibin .add ⟨b, w'⟩) a c) =>
    if w' == w && (b == .s) == s && isPureIntW S w a && isPureIntW S w c then
      let ra := evalIntIvBase S w s a
      let rc := evalIntIvBase S w s c
      if ivFitsNoWrap S w s (ra.1 + rc.1) (ra.2 + rc.2) then
        addIntLinForms (intLinForm S w s a) (intLinForm S w s c)
      else ([((x, w, s), 1)], 0)
    else ([((x, w, s), 1)], 0)
  | x@(.app2 (.ibin .sub ⟨b, w'⟩) a c) =>
    if w' == w && (b == .s) == s && isPureIntW S w a && isPureIntW S w c then
      let ra := evalIntIvBase S w s a
      let rc := evalIntIvBase S w s c
      if ivFitsNoWrap S w s (ra.1 - rc.2) (ra.2 - rc.1) then
        addIntLinForms (intLinForm S w s a) (scaleIntLinForm (-1) (intLinForm S w s c))
      else ([((x, w, s), 1)], 0)
    else ([((x, w, s), 1)], 0)
  | x@(.app2 (.ibin .mulLo ⟨b, w'⟩) a (.const k)) =>
    if w' == w && (b == .s) == s && isPureIntW S w a && decide (0 ≤ k ∧ k < 2 ^ w.bits) then
      let ra := evalIntIvBase S w s a
      let kv := intRead s w k
      let p1 := ra.1 * kv; let p2 := ra.2 * kv
      if ivFitsNoWrap S w s (min p1 p2) (max p1 p2) then
        scaleIntLinForm kv (intLinForm S w s a)
      else ([((x, w, s), 1)], 0)
    else ([((x, w, s), 1)], 0)
  | x@(.app1 (.cvt ss st sd dt dw) a) =>
    if dt == w && dt == dw && st.bits < dt.bits && isPureIntW S st a then
      let ra := evalIntIvBase S st ss a
      if (s == true && decide (-(2 ^ (dt.bits - 1)) ≤ ra.1 ∧ ra.2 < 2 ^ (dt.bits - 1))) ||
         (sd == s && (!ss || sd)) then
        intLinForm S st ss a
      else ([((x, w, s), 1)], 0)
    else ([((x, w, s), 1)], 0)
  | x => ([((x, w, s), 1)], 0)

/-- Extract the first spreadable `min`/`max` atom (coefficient `±1`, pure operands) together with
the exact list of remaining entries (preserves linear sum identically without a nodup invariant). -/
def extractSpreadAtom (S : KernelNumericsSummary) :
    List ((SymTerm × Width × Bool) × ℤ) →
    Option (((SymTerm × Width × Bool) × ℤ) × List ((SymTerm × Width × Bool) × ℤ))
  | [] => none
  | e@((t, w, s), c) :: rest =>
    let ok := (c == 1 || c == -1) && match t with
      | .app2 (.ibin .min ⟨b, w'⟩) a d | .app2 (.ibin .max ⟨b, w'⟩) a d =>
        w' == w && (b == .s) == s && isPureIntW S w a && isPureIntW S w d
      | _ => false
    if ok then some (e, rest)
    else (extractSpreadAtom S rest).map fun (hit, rem) => (hit, e :: rem)

/-- Interval of an `IntLinForm` (distributing up to `fuel` `min`/`max` atoms of coefficient `±1`
over the remaining linear form so shared subterms like `D * ctaid.y` cancel identically). -/
def intLinFormRange (S : KernelNumericsSummary) : Nat → IntLinForm → ℤ × ℤ
  | 0, f =>
    f.1.foldl (init := (f.2, f.2)) fun (lo, hi) ((t, w, s), c) =>
      let (a, b) := evalIntIvBase S w s t
      if 0 ≤ c then (lo + c * a, hi + c * b) else (lo + c * b, hi + c * a)
  | fuel + 1, f =>
    match extractSpreadAtom S f.1 with
    | some (((.app2 (.ibin op _) a d, w, s), c), restTerms) =>
      let rest : IntLinForm := (restTerms, f.2)
      let ra := intLinFormRange S fuel (addIntLinForms (scaleIntLinForm c (intLinForm S w s a)) rest)
      let rd := intLinFormRange S fuel (addIntLinForms (scaleIntLinForm c (intLinForm S w s d)) rest)
      if (op == .min) == (c == 1) then (min ra.1 rd.1, min ra.2 rd.2) else (max ra.1 rd.1, max ra.2 rd.2)
    | _ =>
      f.1.foldl (init := (f.2, f.2)) fun (lo, hi) ((t, w, s), c) =>
        let (a, b) := evalIntIvBase S w s t
        if 0 ≤ c then (lo + c * a, hi + c * b) else (lo + c * b, hi + c * a)

/-- Match signed 32-bit power-of-2 ceiling division `cdiv(x, 2^k)` as lowered by LLVM/PTXAS:
`add s32 q (selp (and (gt s32 x (-1)) (ne b32 x (and b32 adj (2^32 - 2^k)))) 1 0)`,
where `adj = add s32 x (shr u32 (shr s32 x 31) (32 - k))` and `q` is either
`shr s32 adj k` or `div s32 x (2^k)` (`1 ≤ k < 32`). Returns `(x, k)`. -/
def cdivPow2Match (a c : SymTerm) : Option (SymTerm × Nat) :=
  match c with
  | .app3 .selp
      (.app2 (.pbin .and)
        (.app2 (.setp .gt ⟨.s, .w32⟩) x (.const 4294967295))
        (.app2 (.setp .ne ⟨.b, .w32⟩) x'
          (.app2 (.ibin .and ⟨.b, .w32⟩) adj (.const mask))))
      (.const 1) (.const 0) =>
    match adj with
    | .app2 (.ibin .add ⟨.s, .w32⟩) x1
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) x2 (.const 31)) (.const sh)) =>
      if symTermEq x x' && symTermEq x x1 && symTermEq x x2 && decide (2 ≤ sh ∧ sh < 32) then
        let k : Nat := 32 - sh.toNat
        let d : ℤ := (2 : ℤ) ^ k
        if mask == 4294967296 - d then
          let qOk := match a with
            | .app2 (.shr ⟨.s, .w32⟩) adj' (.const k') =>
              symTermEq adj adj' && k' == (k : ℤ)
            | .app2 (.ibin .div ⟨.s, .w32⟩) xq (.const d') =>
              symTermEq x xq && d' == d
            | _ => false
          if qOk then some (x, k) else none
        else none
      else none
    | _ => none
  | _ => none

/-- Kernel-reducible check that `cdivPow2Match a c = some (x, kp)` using structural `symTermEq`
(avoids `BEq SymTerm` / `withPtrEqDecEq` inside `by decide`). -/
def checkCdivPow2Match (a c x : SymTerm) (kp : Nat) : Bool :=
  match cdivPow2Match a c with
  | some (x', k') => symTermEq x' x && k' == kp
  | none => false

theorem cdivPow2Match_of_check {a c x : SymTerm} {kp : Nat}
    (h : checkCdivPow2Match a c x kp = true) :
    cdivPow2Match a c = some (x, kp) := by
  unfold checkCdivPow2Match at h
  cases hm : cdivPow2Match a c with
  | none => simp [hm] at h
  | some p =>
    obtain ⟨x', k'⟩ := p
    simp only [hm, Bool.and_eq_true, beq_iff_eq] at h
    have hx := symTermEq_eq h.1
    subst hx; rw [h.2]

/-- Pure kernel-reducible integer interval evaluator over `SymTerm` (supports `const`, `param`,
`sreg`, `assumedIntRanges`, `setp`/`pbin`/`zcmp`, `ibin` with linear-form `min`/`max` cancellation
and exact signed power-of-2 ceiling division, `shr`, `shl`, `cvt`, `iun.neg`, `selp`). -/
def evalIntIv (S : KernelNumericsSummary) (w : Width) (s : Bool) : SymTerm → ℤ × ℤ
  | x@(.app2 (.ibin op ⟨b, w'⟩) a c) =>
    let s' := b == .s
    if !isPureIntW S w' a || !isPureIntW S w' c then fullIv w s
    else
      let ra := evalIntIv S w' s' a
      let rc := evalIntIv S w' s' c
      let r := ibinIvStep op w' s' ra rc
      let r := if op == .add || op == .sub then
          let l := intLinFormRange S 4 (intLinForm S w' s' x)
          if max r.1 l.1 ≤ min r.2 l.2 then (max r.1 l.1, min r.2 l.2) else r
        else r
      let r := if op == .add && b == .s && w' == .w32 then
          match cdivPow2Match a c with
          | some (xTerm, k) =>
            if isPureIntW S .w32 xTerm then
              let rx := evalIntIvBase S .w32 true xTerm
              if decide (1 ≤ rx.1 ∧ rx.2 < 2 ^ 31) then
                let d : ℤ := (2 : ℤ) ^ k
                let cLo := (rx.1 + d - 1) / d
                let cHi := (rx.2 + d - 1) / d
                if max r.1 cLo ≤ min r.2 cHi then (max r.1 cLo, min r.2 cHi) else r
              else r
            else r
          | none => r
        else r
      recastIv w s w' s' r
  | .app1 (.assumed site) a =>
    let ra := evalIntIv S w s a
    match S.assumedIntRanges.find? fun (s', wd, _, _, _, a') =>
        s' == site && wd == w && symTermEq a' a with
    | some (_, wd, sg, lo, hi, _) =>
      let rb := recastIv w s wd sg (fitIv wd sg (lo, hi))
      if max ra.1 rb.1 ≤ min ra.2 rb.2 then (max ra.1 rb.1, min ra.2 rb.2) else rb
    | none => ra
  | .app2 (.shr ⟨b, w'⟩) a (.const k) =>
    let s' := b == .s
    if isPureIntW S w' a && decide (0 ≤ k ∧ k < w'.bits) then
      let ra := evalIntIv S w' s' a
      recastIv w s w' s' (ra.1 / (2 ^ k.toNat : ℤ), ra.2 / (2 ^ k.toNat : ℤ))
    else fullIv w s
  | .app2 (.shl ⟨b, w'⟩) a (.const k) =>
    let s' := b == .s
    if isPureIntW S w' a && decide (0 ≤ k ∧ k < w'.bits) then
      let ra := evalIntIv S w' s' a
      recastIv w s w' s' (fitIv w' s' (ra.1 * (2 ^ k.toNat : ℤ), ra.2 * (2 ^ k.toNat : ℤ)))
    else fullIv w s
  | .app1 (.cvt ss st sd dt dw) a =>
    if isPureIntW S st a && decide (st.bits ≤ dt.bits ∧ dt == dw) then
      let ra := evalIntIv S st ss a
      if w == dt && s == true && decide (-(2 ^ (dt.bits - 1)) ≤ ra.1 ∧ ra.2 < 2 ^ (dt.bits - 1)) then
        ra
      else
        recastIv w s dt sd (fitIv dt sd ra)
    else fullIv w s
  | .app1 (.iun .neg ⟨b, w'⟩) a =>
    let s' := b == .s
    if isPureIntW S w' a then
      let ra := evalIntIv S w' s' a
      recastIv w s w' s' (fitIv w' s' (-ra.2, -ra.1))
    else fullIv w s
  | .app3 .selp _ a b =>
    let ra := evalIntIv S w s a
    let rb := evalIntIv S w s b
    (min ra.1 rb.1, max ra.2 rb.2)
  | x => evalIntIvBase S w s x

section IntIvSound

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem two_pow_bits_eq (w : Width) : (2 : ℤ) ^ w.bits = 2 * 2 ^ (w.bits - 1) := by
  cases w <;> decide

private theorem two_pow_bits_ge_2 (w : Width) : (2 : ℤ) ≤ 2 ^ w.bits := by
  cases w <;> decide

private theorem intRead_mem_full (s : Bool) (w : Width) (z : ℤ) :
    (fullIv w s).1 ≤ intRead s w z ∧ intRead s w z ≤ (fullIv w s).2 := by
  have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
  have hm0 : 0 ≤ z % 2 ^ w.bits := Int.emod_nonneg z hpos.ne'
  have hm1 : z % 2 ^ w.bits < 2 ^ w.bits := Int.emod_lt_of_pos z hpos
  have h2 := two_pow_bits_eq w
  cases s with
  | false => simp only [fullIv, intRead, Bool.false_eq_true, ↓reduceIte]; omega
  | true =>
    simp only [fullIv, intRead, toSigned, ↓reduceIte]
    split_ifs <;> omega

private theorem intRead_of_mem_full {s : Bool} {w : Width} {x : ℤ}
    (h1 : (fullIv w s).1 ≤ x) (h2 : x ≤ (fullIv w s).2) :
    intRead s w x = x := by
  have h2w := two_pow_bits_eq w
  have hpos : (0 : ℤ) < 2 ^ (w.bits - 1) := by positivity
  cases s with
  | false =>
    simp only [fullIv, Bool.false_eq_true, ↓reduceIte] at h1 h2
    simp only [intRead, Bool.false_eq_true, ↓reduceIte]
    exact Int.emod_eq_of_lt h1 (by omega)
  | true =>
    simp only [fullIv, ↓reduceIte] at h1 h2
    simp only [intRead, toSigned, ↓reduceIte]
    by_cases hx : 0 ≤ x
    · have hmod : x % 2 ^ w.bits = x := Int.emod_eq_of_lt hx (by omega)
      rw [hmod]; split_ifs <;> omega
    · have hmod : x % 2 ^ w.bits = x + 2 ^ w.bits := by
        have hlt : 0 ≤ x + 2 ^ w.bits ∧ x + 2 ^ w.bits < 2 ^ w.bits := by omega
        rw [← Int.add_emod_right x (2 ^ w.bits), Int.emod_eq_of_lt hlt.1 hlt.2]
      rw [hmod]; split_ifs <;> omega

private theorem fitIv_sound {w : Width} {s : Bool} {lo hi x : ℤ}
    (h1 : lo ≤ x) (h2 : x ≤ hi) :
    (fitIv w s (lo, hi)).1 ≤ intRead s w x ∧ intRead s w x ≤ (fitIv w s (lo, hi)).2 := by
  unfold fitIv; dsimp only
  split_ifs with hfit
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
    rw [intRead_of_mem_full (hfit.1.trans h1) (h2.trans hfit.2)]
    exact ⟨h1, h2⟩
  · exact intRead_mem_full s w x

private theorem intRead_emod_eq (s : Bool) (w : Width) (z : ℤ) :
    intRead s w (z % 2 ^ w.bits) = intRead s w z := by
  simp [intRead, Int.emod_emod]

private theorem recastIv_sound {w : Width} {s : Bool} {w' : Width} {s' : Bool} {r : ℤ × ℤ} {z : ℤ}
    (hz0 : 0 ≤ z) (hz1 : z < 2 ^ w'.bits)
    (hr1 : r.1 ≤ intRead s' w' z) (hr2 : intRead s' w' z ≤ r.2) :
    (recastIv w s w' s' r).1 ≤ intRead s w z ∧ intRead s w z ≤ (recastIv w s w' s' r).2 := by
  have hmod' : z % 2 ^ w'.bits = z := Int.emod_eq_of_lt hz0 hz1
  unfold recastIv
  split_ifs with h1 h2 h3 h4
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1; exact ⟨hr1, hr2⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h2
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hr0⟩ := h2
    simp only [intRead, hmod', toSigned, ↓reduceIte] at hr1 hr2
    simp only [intRead, hmod', Bool.false_eq_true, ↓reduceIte]
    split_ifs at hr1 hr2 <;> omega
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h3
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hrLt⟩ := h3
    simp only [intRead, hmod', Bool.false_eq_true, ↓reduceIte] at hr1 hr2
    simp only [intRead, hmod', toSigned, ↓reduceIte]
    split_ifs <;> omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨⟨hwLe, hr0⟩, hrLt⟩ := h4
    have hzEq : intRead s' w' z = z := by
      simp only [intRead, hmod']
      cases s' with
      | false => rfl
      | true =>
        have h2 := two_pow_bits_eq w'
        simp only [intRead, hmod', toSigned, ↓reduceIte] at hr1 hr2 ⊢
        split_ifs at hr1 hr2 ⊢ <;> omega
    rw [hzEq] at hr1 hr2
    exact fitIv_sound hr1 hr2
  · exact intRead_mem_full s w z

private theorem width_pow_le {w₁ w₂ : Width} (h : w₁.bits ≤ w₂.bits) :
    (2 : ℤ) ^ w₁.bits ≤ 2 ^ w₂.bits :=
  pow_le_pow_right₀ (by norm_num) h

private theorem scratch_run_pred_bits (i : Instr) (d : Nat) (vs : List (Val 𝕜)) {v : Val 𝕜}
    (h : Scratch.run i .pred d vs = some v) : ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z ≤ 1 := by
  unfold Scratch.run at h
  cases hx : exec Scratch.launch 0 i (Scratch.thread vs) Scratch.shared with
  | next th _ =>
    rw [hx] at h; simp only [Option.some.injEq] at h; subst h
    split_ifs <;> exact ⟨_, rfl, by omega, by omega⟩
  | block | wrong _ => rw [hx] at h; cases h

private theorem val_lanes_not_all_int {g w : Width} {v : Val 𝕜} {ls : List (Val 𝕜)}
    (h : v.lanes g w = some ls) :
    ls.length = w.bits / g.bits ∧
    (v.floatWidth?.isSome = true → ∃ x ∈ ls, ∀ z : ℤ, x ≠ .int z) := by
  induction v generalizing w ls with
  | int z =>
    by_cases hwg : w = g
    · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨by simp; cases w <;> decide, by simp [Val.floatWidth?]⟩
    · simp only [Val.lanes, hwg, ↓reduceIte] at h
      by_cases hle : g.bits ≤ w.bits
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨by simp, by simp [Val.floatWidth?]⟩
      · simp [hle] at h
  | num f r =>
    by_cases hwg : w = g
    · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨by simp; cases w <;> decide, fun _ => ⟨.num f r, List.Mem.head _, fun _ h => by cases h⟩⟩
    · simp [Val.lanes, hwg] at h
  | pair lo hi ihLo ihHi =>
    by_cases hwg : w = g
    · subst hwg; simp only [Val.lanes, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨by simp; cases w <;> decide, fun _ => ⟨.pair lo hi, List.Mem.head _, fun _ h => by cases h⟩⟩
    · simp only [Val.lanes, hwg, ↓reduceIte, bind, Option.bind_eq_bind, Option.bind_eq_some_iff,
        pure, Option.pure_def, Option.some.injEq] at h
      obtain ⟨hwd, hh, l1, hl1, l2, hl2, rfl⟩ := h
      obtain ⟨hlen1, hnum1⟩ := ihLo hl1
      obtain ⟨hlen2, hnum2⟩ := ihHi hl2
      have hdiv : hwd.bits / g.bits + hwd.bits / g.bits = w.bits / g.bits := by
        cases w <;> cases hwd <;> cases g <;> simp [Width.half?, Width.bits] at hh hwg ⊢
      refine ⟨by rw [List.length_append, hlen1, hlen2, hdiv], fun hf => ?_⟩
      simp only [Val.floatWidth?] at hf
      cases hfl : lo.floatWidth? with
      | some a =>
        obtain ⟨x, hx, hne⟩ := hnum1 (by simp [hfl])
        exact ⟨x, List.mem_append_left l2 hx, hne⟩
      | none =>
        rw [hfl] at hf
        cases hfr : hi.floatWidth? with
        | none => simp [hfr] at hf
        | some b =>
          obtain ⟨x, hx, hne⟩ := hnum2 (by simp [hfr])
          exact ⟨x, List.mem_append_right l1 hx, hne⟩

private theorem laneLogic_arith_none {op : IBin} (hop : isArithIBin op = true) (g : Width)
    {a b : Val 𝕜} (hni : (∀ z : ℤ, a ≠ .int z) ∨ (∀ z : ℤ, b ≠ .int z)) :
    laneLogic op g a b = none := by
  have hfm : ∀ f x m, floatMask (𝕜 := 𝕜) op g f x m = none := by
    intro f x m; cases op <;> (try simp [isArithIBin] at hop); all_goals rfl
  have hneOr : op ≠ .or := by cases op <;> (try simp [isArithIBin] at hop); all_goals decide
  cases a with
  | int za =>
    rcases hni with ha | hb
    · exact (ha za rfl).elim
    · cases b with
      | int zb => exact (hb zb rfl).elim
      | num f x => exact hfm f x za
      | pair _ _ => rfl
  | num f x =>
    cases b with
    | int zb => exact hfm f x zb
    | num f' y => simp [laneLogic, hneOr]
    | pair _ _ => rfl
  | pair _ _ => cases b <;> rfl

private theorem list_mapM_none_of_mem {α β : Type} {f : α → Option β} {xs : List α} {x : α}
    (hx : x ∈ xs) (hf : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_bind]
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [hf]; rfl
    · cases hfa : f a with
      | none => rfl
      | some b =>
        simp only [Option.bind_some]
        rw [ih hmem]; rfl

private theorem laneBin_arith_none {op : IBin} (hop : isArithIBin op = true) (w : Width) (u v : Val 𝕜) :
    laneBin op w u v = none := by
  unfold laneBin
  simp only [bind, Option.bind_eq_bind]
  cases hlw : laneWidth? u v with
  | none => rfl
  | some g =>
    simp only [Option.bind_some]
    cases hlu : u.lanes g w with
    | none => rfl
    | some ls =>
      simp only [Option.bind_some]
      cases hlv : v.lanes g w with
      | none => rfl
      | some ms =>
        simp only [Option.bind_some]
        obtain ⟨hlenL, hniL⟩ := val_lanes_not_all_int hlu
        obtain ⟨hlenM, hniM⟩ := val_lanes_not_all_int hlv
        have hlenEq : ls.length = ms.length := hlenL.trans hlenM.symm
        have hsome : u.floatWidth?.isSome = true ∨ v.floatWidth?.isSome = true := by
          unfold laneWidth? at hlw
          cases hu : u.floatWidth? <;> cases hv : v.floatWidth? <;> simp_all
        have hpair : ∃ p ∈ ls.zip ms, laneLogic op g p.1 p.2 = none := by
          rcases hsome with hu | hv
          · obtain ⟨x, hx, hne⟩ := hniL hu
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            have hiZ : i < (ls.zip ms).length := by rw [List.length_zip, ← hlenEq, min_self]; exact hi
            refine ⟨(ls.zip ms)[i]'hiZ, List.getElem_mem hiZ, ?_⟩
            simpa [List.getElem_zip] using laneLogic_arith_none hop g (a := ls[i]) (b := ms[i]'(hlenEq ▸ hi)) (Or.inl hne)
          · obtain ⟨y, hy, hne⟩ := hniM hv
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
            have hiZ : i < (ls.zip ms).length := by rw [List.length_zip, hlenEq, min_self]; exact hi
            refine ⟨(ls.zip ms)[i]'hiZ, List.getElem_mem hiZ, ?_⟩
            simpa [List.getElem_zip] using laneLogic_arith_none hop g (a := ls[i]'(hlenEq.symm ▸ hi)) (b := ms[i]) (Or.inr hne)
        obtain ⟨p, hp, hnone⟩ := hpair
        rw [list_mapM_none_of_mem hp hnone]; rfl

private theorem scratch_setInt_get {w : Width} (th : Thread 𝕜) (r : ℤ) :
    (th.setInt (⟨0⟩ : Reg (.bits w)) r).next.regs.get (⟨0⟩ : Reg (.bits w)) =
      .int (r % 2 ^ w.bits) := by
  cases w <;> simp [Thread.setInt, Thread.set, Thread.next, RegFile.set, RegFile.get, upd]

private theorem ity_read_eq_intRead {b : Basic} {w' : Width} {x : ℤ}
    (h0 : 0 ≤ x) (h1 : x < 2 ^ w'.bits) :
    ITy.read ⟨b, w'⟩ x = intRead (b == .s) w' x := by
  unfold ITy.read intRead
  rw [Int.emod_eq_of_lt h0 h1]
  cases b <;> rfl

theorem fn2_ibin_arith_evalVal_int {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : IBin} (hop : isArithIBin op = true) {ty : ITy} {va vb v : Val 𝕜}
    (hf : Fn2.evalVal env M0 (.ibin op ty) va vb = some v) :
    ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ ty.width.bits := by
  have hpos : (0 : ℤ) < 2 ^ ty.width.bits := by positivity
  have hneOr : op ≠ .or := by cases op <;> (try simp [isArithIBin] at hop); all_goals decide
  have hScratch : ∀ (u wv : Val 𝕜),
      Scratch.run (.ibin op ty (⟨0⟩ : Reg (.bits ty.width)) (Scratch.r 1) (Scratch.r 2)) (.bits ty.width) 0 [u, wv] = some v →
      ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ ty.width.bits := by
    intro u wv hs
    simp only [Scratch.run, exec, hneOr, ↓reduceIte] at hs
    set th : Thread 𝕜 := Scratch.thread [u, wv]
    have hCore : ∀ (a b : Val 𝕜),
        (match withIntOr th (Scratch.r 1 : Operand (.bits ty.width))
          (withSome (laneBin op ty.width a b) "integer operand holds a float without exact bits"
            fun r => .next (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)
          (fun x => withIntOr th (Scratch.r 2 : Operand (.bits ty.width))
            (withSome (laneBin op ty.width a b) "integer operand holds a float without exact bits"
              fun r => .next (th.set (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)
            (fun y => withSome (op.eval ty (ty.read x) (ty.read y)) "integer division by zero or overflow"
              fun r => .next (th.setInt (⟨0⟩ : Reg (.bits ty.width)) r).next Scratch.shared)) with
        | .next th' _ => some (th'.regs.get (⟨0⟩ : Reg (.bits ty.width)))
        | _ => none) = some v →
        ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ ty.width.bits := by
      intro a b h
      rw [laneBin_arith_none hop] at h
      simp only [withSome, withIntOr] at h
      cases hav : (th.eval (Scratch.r 1 : Operand (.bits ty.width))).bits? ty.width with
      | none => rw [hav] at h; cases h
      | some xa =>
        rw [hav] at h
        cases hbv : (th.eval (Scratch.r 2 : Operand (.bits ty.width))).bits? ty.width with
        | none => rw [hbv] at h; cases h
        | some xb =>
          rw [hbv] at h; dsimp only at h
          cases hopE : op.eval ty (ty.read xa) (ty.read xb) with
          | none => rw [hopE] at h; cases h
          | some r =>
            rw [hopE] at h; simp only [Option.some.injEq] at h; subst h
            rw [scratch_setInt_get]
            exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    cases h1 : th.eval (Scratch.r 1 : Operand (.bits ty.width)) <;>
      cases h2 : th.eval (Scratch.r 2 : Operand (.bits ty.width)) <;>
      · rw [h1, h2] at hs; exact hCore _ _ hs
  cases va with
  | int x =>
    cases vb with
    | int y =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_eq_some_iff] at hf
      obtain ⟨r', ⟨r, _, rfl⟩, rfl⟩ := hf
      exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    | num f y => exact hScratch _ _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)
    | pair l h => exact hScratch _ _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)
  | num f x => exact hScratch _ _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)
  | pair l h => exact hScratch _ _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)

theorem fn1_iun_evalVal_int {M0 : Mem 𝕜} {op : IUn} {ty : ITy} {va v : Val 𝕜}
    (hf : Fn1.evalVal M0 (.iun op ty) va = some v) :
    ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ ty.width.bits := by
  have hpos : (0 : ℤ) < 2 ^ ty.width.bits := by positivity
  have hScratch : ∀ (u : Val 𝕜),
      Scratch.run (.iun op ty (⟨0⟩ : Reg (.bits ty.width)) (Scratch.r 1)) (.bits ty.width) 0 [u] = some v →
      ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ ty.width.bits := by
    intro u hs
    set th : Thread 𝕜 := Scratch.thread [u]
    simp only [Scratch.run, exec, withInt] at hs
    cases hbv : (th.eval (Scratch.r 1 : Operand (.bits ty.width))).bits? ty.width with
    | none => rw [hbv] at hs; cases hs
    | some x =>
      rw [hbv] at hs; simp only [Option.some.injEq] at hs; subst hs
      rw [scratch_setInt_get]
      exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  cases va with
  | int x =>
    simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      Option.map_some, Option.some.injEq] at hf; subst hf
    exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  | num f x => exact hScratch _ (by simpa [Fn1.evalVal, Fn1.instr] using hf)
  | pair l h => exact hScratch _ (by simpa [Fn1.evalVal, Fn1.instr] using hf)

private theorem floatShr_int {signed : Bool} {w : Width} {u r : Val 𝕜} {k : ℕ}
    (h : floatShr signed w u k = some r) :
    ∃ z : ℤ, r = .int z ∧ 0 ≤ z ∧ z < 2 ^ w.bits := by
  have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
  cases u with
  | num f x =>
    by_cases hbad : f.regWidth? ≠ some w ∨ k < f.mbits
    · simp [floatShr, hbad] at h
    · simp only [floatShr, hbad, ↓reduceIte, bind, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, pure, Option.pure_def, Option.some.injEq] at h
      obtain ⟨y, _, rfl⟩ := h
      exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
  | _ => simp [floatShr] at h

theorem fn2_shr_signed_evalVal_int {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {w' : Width} {va vb v : Val 𝕜}
    (hf : Fn2.evalVal env M0 (.shr ⟨.s, w'⟩) va vb = some v) :
    ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ w'.bits := by
  have hpos : (0 : ℤ) < 2 ^ w'.bits := by positivity
  have hScratch : ∀ (u wv : Val 𝕜),
      Scratch.run (.shr ⟨.s, w'⟩ (⟨0⟩ : Reg (.bits w')) (Scratch.r 1) (Scratch.r 2)) (.bits w') 0 [u, wv] = some v →
      ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ w'.bits := by
    intro u wv hs
    simp only [Scratch.run, exec, withIntOr, withInt, withSome] at hs
    set th : Thread 𝕜 := Scratch.thread [u, wv]
    cases hav : (th.eval (Scratch.r 1 : Operand (.bits w'))).bits? w' with
    | some xa =>
      rw [hav] at hs
      cases hbv : (th.eval (Scratch.r 2 : Operand (.bits .w32))).bits? .w32 with
      | none => rw [hbv] at hs; cases hs
      | some kb =>
        rw [hbv] at hs; simp only [Option.some.injEq] at hs; subst hs
        rw [scratch_setInt_get]
        exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    | none =>
      rw [hav] at hs
      cases hbv : (th.eval (Scratch.r 2 : Operand (.bits .w32))).bits? .w32 with
      | none => rw [hbv] at hs; cases hs
      | some kb =>
        rw [hbv] at hs
        simp only [↓reduceIte, decide_true, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hs
        cases hfs : floatShr true w' (th.eval (Scratch.r 1 : Operand (.bits w'))) kb.toNat with
        | none => rw [hfs] at hs; cases hs
        | some r =>
          rw [hfs] at hs; simp only [Option.some.injEq] at hs; subst hs
          obtain ⟨z, rfl, hz0, hz1⟩ := floatShr_int hfs
          have hget : (th.set (⟨0⟩ : Reg (.bits w')) (.int z)).next.regs.get (⟨0⟩ : Reg (.bits w')) = .int z := by
            cases w' <;> simp [Thread.set, Thread.next, RegFile.set, RegFile.get, upd]
          rw [hget]
          exact ⟨z, rfl, hz0, hz1⟩
  cases va with
  | int x =>
    cases vb with
    | int y =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq] at hf; subst hf
      exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    | num f y => exact hScratch _ _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)
    | pair l h => exact hScratch _ _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)
  | num f x => exact hScratch _ _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)
  | pair l h => exact hScratch _ _ (by simpa [Fn2.evalVal, Fn2.instr] using hf)

theorem isPureIntW_sound {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env) :
    ∀ {w : Width} {t : SymTerm} {v : Val 𝕜}, isPureIntW S w t = true →
      t.evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ w.bits := by
  intro w t
  induction t generalizing w with
  | unknown => intro _ _ h; simp [SymTerm.evalVal] at h
  | const c =>
    intro v h hev
    simp only [SymTerm.evalVal, Option.some.injEq] at hev; subst hev
    simp only [isPureIntW, decide_eq_true_eq] at h
    exact ⟨c, rfl, h.1, h.2⟩
  | var vr =>
    intro v h hev
    cases vr with
    | param off pw =>
      simp only [isPureIntW] at h
      cases hpr : S.intParamRange off pw with
      | none => simp [hpr] at h
      | some p =>
        rw [hpr] at h; simp only [decide_eq_true_eq] at h
        have hev0 : (SymTerm.var (.param off pw)).evalVal env0 M0 = some v := by
          simpa [SymTerm.evalVal, hagree (.param off pw) rfl] using hev
        obtain ⟨n, rfl, hlo, hhi⟩ := hparams.2.1 off pw p.1 p.2 hpr v hev0
        exact ⟨n, rfl, le_trans h.1 hlo, lt_of_le_of_lt hhi h.2⟩
    | sreg r =>
      simp only [isPureIntW] at h
      cases hsr : S.sregRanges.find? (fun (r', _, _) => r' == r) with
      | none => simp [hsr] at h
      | some triple =>
        rw [hsr] at h; simp only [decide_eq_true_eq] at h
        have hmem := List.mem_of_find?_eq_some hsr
        have hreq : triple.1 = r := beq_iff_eq.mp (by simpa using List.find?_some hsr)
        have hev0 : (SymTerm.var (.sreg r)).evalVal env0 M0 = some v := by
          simpa [SymTerm.evalVal, hagree (.sreg r) rfl] using hev
        obtain ⟨n, rfl, hlo, hhi⟩ := hparams.2.2.1 r triple.2.1 triple.2.2 (hreq ▸ hmem) v hev0
        exact ⟨n, rfl, le_trans h.1 hlo, lt_of_le_of_lt hhi h.2⟩
    | _ => simp [isPureIntW] at h
  | app1 f a iha =>
    intro v h hev
    cases f with
    | assumed site =>
      simp only [isPureIntW, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      rcases h with ⟨⟨s', wd, sg, lo, hi, a'⟩, hmem, ⟨rfl, hwdLe⟩, haEq⟩ | ha
      · have ha' := symTermEq_eq haEq; subst ha'
        obtain ⟨z, rfl, hz0, hz1, _, _⟩ := hint s' wd sg lo hi a' hmem env hagree v hev
        exact ⟨z, rfl, hz0, hz1.trans_le (width_pow_le hwdLe)⟩
      · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
        obtain ⟨va, hva, hf⟩ := hev
        simp only [Fn1.evalVal, Option.some.injEq] at hf; subst hf
        exact iha ha hva
    | iun op ty =>
      simp only [isPureIntW, decide_eq_true_eq] at h
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨va, _, hf⟩ := hev
      obtain ⟨z, rfl, hz0, hz1⟩ := fn1_iun_evalVal_int hf
      exact ⟨z, rfl, hz0, hz1.trans_le (width_pow_le h)⟩
    | cvt ss st sd dt dw =>
      simp only [isPureIntW, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨va, _, hf⟩ := hev
      cases va with
      | int xa =>
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq] at hf; subst hf
        have hpos : (0 : ℤ) < 2 ^ dw.bits := by positivity
        exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', (Int.emod_lt_of_pos _ hpos).trans_le (width_pow_le h.2)⟩
      | _ => simp [Fn1.evalVal, Fn1.instr] at hf
    | _ => simp [isPureIntW] at h
  | app2 f a b iha ihb =>
    intro v h hev
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    obtain ⟨va, hva, vb, hvb, hf⟩ := hev
    have h2w := two_pow_bits_ge_2 w
    cases f with
    | ibin op ty =>
      simp only [isPureIntW, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have hpos : (0 : ℤ) < 2 ^ ty.width.bits := by positivity
      rcases h.2 with hop | ⟨hpa, hpb⟩
      · obtain ⟨z, rfl, hz0, hz1⟩ := fn2_ibin_arith_evalVal_int hop hf
        exact ⟨z, rfl, hz0, hz1.trans_le (width_pow_le h.1)⟩
      · obtain ⟨xa, rfl, _, _⟩ := iha hpa hva
        obtain ⟨xb, rfl, _, _⟩ := ihb hpb hvb
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
          Option.map_eq_some_iff] at hf
        obtain ⟨r, ⟨r', _, rfl⟩, rfl⟩ := hf
        exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', (Int.emod_lt_of_pos _ hpos).trans_le (width_pow_le h.1)⟩
    | shl ty =>
      simp only [isPureIntW, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨xa, rfl, _, _⟩ := iha h.1.2 hva
      obtain ⟨xb, rfl, _, _⟩ := ihb h.2 hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq] at hf; subst hf
      have hpos : (0 : ℤ) < 2 ^ ty.width.bits := by positivity
      exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', (Int.emod_lt_of_pos _ hpos).trans_le (width_pow_le h.1.1)⟩
    | shr ty =>
      simp only [isPureIntW, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have hpos : (0 : ℤ) < 2 ^ ty.width.bits := by positivity
      rcases h.2 with hs | ⟨hpa, hpb⟩
      · rcases ty with ⟨b, w'⟩
        simp only at hs h hpos; subst hs
        obtain ⟨z, rfl, hz0, hz1⟩ := fn2_shr_signed_evalVal_int hf
        exact ⟨z, rfl, hz0, hz1.trans_le (width_pow_le h.1)⟩
      · obtain ⟨xa, rfl, _, _⟩ := iha hpa hva
        obtain ⟨xb, rfl, _, _⟩ := ihb hpb hvb
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
          Option.map_some, Option.some.injEq] at hf; subst hf
        exact ⟨_, rfl, Int.emod_nonneg _ hpos.ne', (Int.emod_lt_of_pos _ hpos).trans_le (width_pow_le h.1)⟩
    | setp c ty =>
      cases va <;> cases vb
      case int.int xa xb =>
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
          Option.map_some, Option.some.injEq] at hf; subst hf
        split_ifs <;> exact ⟨_, rfl, by omega, by omega⟩
      all_goals
        simp only [Fn2.evalVal, Fn2.instr] at hf
        obtain ⟨z, rfl, hz0, hz1⟩ := scratch_run_pred_bits _ _ _ hf
        exact ⟨z, rfl, hz0, by omega⟩
    | pbin op =>
      cases va <;> cases vb
      case int.int xa xb =>
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
          Option.map_some, Option.some.injEq] at hf; subst hf
        split_ifs <;> exact ⟨_, rfl, by omega, by omega⟩
      all_goals
        simp only [Fn2.evalVal, Fn2.instr] at hf
        obtain ⟨z, rfl, hz0, hz1⟩ := scratch_run_pred_bits _ _ _ hf
        exact ⟨z, rfl, hz0, by omega⟩
    | zcmp c =>
      cases va <;> cases vb
      case int.int xa xb =>
        simp only [Fn2.evalVal, Option.some.injEq] at hf; subst hf
        split_ifs <;> exact ⟨_, rfl, by omega, by omega⟩
      all_goals simp [Fn2.evalVal] at hf
    | _ => simp [isPureIntW] at h
  | app3 f c a b _ iha ihb =>
    intro v h hev
    cases f <;> simp only [isPureIntW, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    obtain ⟨vc, _, hbr⟩ := hev
    split_ifs at hbr
    · exact iha h.1 hbr
    · exact ihb h.2 hbr

private theorem mul_corners_int {a b c d x y : ℤ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hline : ∀ k p q t : ℤ, p ≤ t → t ≤ q → min (k * p) (k * q) ≤ k * t ∧ k * t ≤ max (k * p) (k * q) := by
    intro k p q t hp hq
    rcases le_total 0 k with hk | hk
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hp hk),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hq hk)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hq hk),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hp hk)⟩
  obtain ⟨hl1, hl2⟩ := hline y a b x h1 h2
  obtain ⟨h3', h4'⟩ := hline a c d y h3 h4
  obtain ⟨h5', h6'⟩ := hline b c d y h3 h4
  rw [mul_comm y a, mul_comm y b, mul_comm y x] at hl1 hl2
  exact ⟨(min_le_min h3' h5').trans hl1, hl2.trans (max_le_max h4' h6')⟩

private theorem tdiv_mono_left {a b d : ℤ} (hab : a ≤ b) (hd : 0 < d) : a.tdiv d ≤ b.tdiv d := by
  have h1 := Int.tdiv_mul_add_tmod a d
  have h2 := Int.tdiv_mul_add_tmod b d
  by_contra hlt
  push Not at hlt
  have hgt : b.tdiv d + 1 ≤ a.tdiv d := by omega
  rcases le_total 0 a with ha | ha
  · have hb : 0 ≤ b := ha.trans hab
    have hta : 0 ≤ a.tmod d := Int.tmod_nonneg d ha
    have htb : b.tmod d < d := Int.tmod_lt_of_pos b hd
    nlinarith
  · rcases le_total 0 b with hb | hb
    · have ha' : a.tdiv d ≤ 0 := by
        have h := Int.tdiv_nonneg (a := -a) (b := d) (by omega) hd.le
        rw [Int.neg_tdiv] at h; omega
      have hb' : 0 ≤ b.tdiv d := Int.tdiv_nonneg hb hd.le
      omega
    · have hta : -d < a.tmod d := by
        have := Int.tmod_lt_of_pos (-a) hd
        rw [Int.neg_tmod] at this; omega
      have htb : b.tmod d ≤ 0 := by
        have := Int.tmod_nonneg d (a := -b) (by omega)
        rw [Int.neg_tmod] at this; omega
      nlinarith

private theorem tdiv_anti_right_nonneg {a d₁ d₂ : ℤ} (ha : 0 ≤ a) (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    a.tdiv d₂ ≤ a.tdiv d₁ := by
  have h1 := Int.tdiv_mul_add_tmod a d₁
  have h2 := Int.tdiv_mul_add_tmod a d₂
  have hm1 : a.tmod d₁ < d₁ := Int.tmod_lt_of_pos a hd₁
  have hm2 : 0 ≤ a.tmod d₂ := Int.tmod_nonneg d₂ ha
  have hq2 : 0 ≤ a.tdiv d₂ := Int.tdiv_nonneg ha (by omega)
  by_contra hlt
  push Not at hlt
  have hgt : a.tdiv d₁ + 1 ≤ a.tdiv d₂ := by omega
  nlinarith

private theorem tdiv_mono_right_nonpos {a d₁ d₂ : ℤ} (ha : a ≤ 0) (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    a.tdiv d₁ ≤ a.tdiv d₂ := by
  have h := tdiv_anti_right_nonneg (a := -a) (by omega) hd₁ hd
  rw [Int.neg_tdiv, Int.neg_tdiv] at h
  omega

/-- Shared soundness lemma for one `IBin` interval step (`evalIntIvBase` and `evalIntIv`). -/
private theorem ibin_iv_step_sound {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    {op : IBin} {b : Basic} {w' : Width} {a c : SymTerm} {ra rc : ℤ × ℤ} {z : ℤ}
    (hpa : isPureIntW S w' a = true) (hpc : isPureIntW S w' c = true)
    (hra : ∀ x : ℤ, a.evalVal env M0 = some (.int x) →
      ra.1 ≤ intRead (b == .s) w' x ∧ intRead (b == .s) w' x ≤ ra.2)
    (hrc : ∀ y : ℤ, c.evalVal env M0 = some (.int y) →
      rc.1 ≤ intRead (b == .s) w' y ∧ intRead (b == .s) w' y ≤ rc.2)
    (hev : (SymTerm.app2 (.ibin op ⟨b, w'⟩) a c).evalVal env M0 = some (.int z)) :
    0 ≤ z ∧ z < 2 ^ w'.bits ∧
    (ibinIvStep op w' (b == .s) ra rc).1 ≤ intRead (b == .s) w' z ∧
    intRead (b == .s) w' z ≤ (ibinIvStep op w' (b == .s) ra rc).2 := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
  obtain ⟨va, hva, vc, hvc, hf⟩ := hev
  have hpos : (0 : ℤ) < 2 ^ w'.bits := by positivity
  obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpa hva
  obtain ⟨xc, rfl, hxc0, hxc1⟩ := isPureIntW_sound hparams hint hagree hpc hvc
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    Option.map_eq_some_iff, Val.int.injEq] at hf
  obtain ⟨r0, ⟨r', hr', rfl⟩, hzEq⟩ := hf
  subst hzEq
  rw [ity_read_eq_intRead hxa0 hxa1, ity_read_eq_intRead hxc0 hxc1] at hr'
  obtain ⟨hra1, hra2⟩ := hra xa hva
  obtain ⟨hrc1, hrc2⟩ := hrc xc hvc
  refine ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos, ?_⟩
  unfold ibinIvStep
  rw [intRead_emod_eq]
  cases op with
  | add =>
    simp only [IBin.eval, Option.some.injEq] at hr'; subst hr'
    exact fitIv_sound (w := w') (s := b == .s) (by omega) (by omega)
  | sub =>
    simp only [IBin.eval, Option.some.injEq] at hr'; subst hr'
    exact fitIv_sound (w := w') (s := b == .s) (by omega) (by omega)
  | min =>
    simp only [IBin.eval, Option.some.injEq] at hr'; subst hr'
    have hmem := intRead_mem_full (b == .s) w'
    have h1 := hmem xa; have h2 := hmem xc
    rw [intRead_of_mem_full (le_min h1.1 h2.1) (min_le_of_left_le h1.2)]
    exact ⟨le_min (min_le_of_left_le hra1) (min_le_of_right_le hrc1), min_le_min hra2 hrc2⟩
  | max =>
    simp only [IBin.eval, Option.some.injEq] at hr'; subst hr'
    have hmem := intRead_mem_full (b == .s) w'
    have h1 := hmem xa; have h2 := hmem xc
    rw [intRead_of_mem_full (le_max_of_le_left h1.1) (max_le h1.2 h2.2)]
    exact ⟨max_le_max hra1 hrc1, max_le (le_max_of_le_left hra2) (le_max_of_le_right hrc2)⟩
  | mulLo =>
    simp only [IBin.eval, Option.some.injEq] at hr'; subst hr'
    have hm := mul_corners_int hra1 hra2 hrc1 hrc2
    exact fitIv_sound (w := w') (s := b == .s) hm.1 hm.2
  | div =>
    dsimp only
    by_cases hdiv1 : (1 : ℤ) ≤ rc.1
    · simp only [if_pos hdiv1]
      simp only [IBin.eval] at hr'
      split_ifs at hr' with hbad <;> try (cases hr'; done)
      simp only [Option.some.injEq] at hr'; subst hr'
      set vx := intRead (b == .s) w' xa
      set vy := intRead (b == .s) w' xc
      have hvyPos : 0 < vy := by omega
      have hMemX := intRead_mem_full (b == .s) w' xa
      have hMemQ : (fullIv w' (b == .s)).1 ≤ vx.tdiv vy ∧ vx.tdiv vy ≤ (fullIv w' (b == .s)).2 := by
        rcases le_total 0 vx with hxv | hxv
        · have hle : vx.tdiv vy ≤ vx := by
            have := tdiv_anti_right_nonneg hxv (by omega : (0 : ℤ) < 1) (by omega : 1 ≤ vy)
            simpa using this
          have hge : 0 ≤ vx.tdiv vy := Int.tdiv_nonneg hxv hvyPos.le
          have hfullLo : (fullIv w' (b == .s)).1 ≤ 0 := by cases hb : (b == .s) <;> simp [fullIv]
          exact ⟨hfullLo.trans hge, hle.trans hMemX.2⟩
        · have hge : vx ≤ vx.tdiv vy := by
            have := tdiv_mono_right_nonpos hxv (by omega : (0 : ℤ) < 1) (by omega : 1 ≤ vy)
            simpa using this
          have hle : vx.tdiv vy ≤ 0 := by
            have h := Int.tdiv_nonneg (a := -vx) (b := vy) (by omega) hvyPos.le
            rw [Int.neg_tdiv] at h; omega
          have hfullHi : 0 ≤ (fullIv w' (b == .s)).2 := by
            cases hb : (b == .s) <;> simp [fullIv]
            · have := two_pow_bits_ge_2 w'; omega
            · have : (0 : ℤ) < 2 ^ (w'.bits - 1) := by positivity
              omega
          exact ⟨hMemX.1.trans hge, hle.trans hfullHi⟩
      rw [intRead_of_mem_full hMemQ.1 hMemQ.2]
      constructor
      · split_ifs with hlo0
        · exact (tdiv_anti_right_nonneg hlo0 (by omega) hrc2).trans (tdiv_mono_left hra1 hvyPos)
        · exact (tdiv_mono_right_nonpos (by omega) (by omega) hrc1).trans (tdiv_mono_left hra1 hvyPos)
      · split_ifs with hhi0
        · exact (tdiv_mono_left hra2 hvyPos).trans (tdiv_anti_right_nonneg hhi0 (by omega) hrc1)
        · exact (tdiv_mono_left hra2 hvyPos).trans (tdiv_mono_right_nonpos (by omega) (by omega) hrc2)
    · simp only [if_neg hdiv1]
      exact intRead_mem_full (b == .s) w' r'
  | _ => exact intRead_mem_full (b == .s) w' r'

private theorem evalIntIvBase_sound {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env) :
    ∀ {w : Width} {s : Bool} {t : SymTerm} {z : ℤ},
      t.evalVal env M0 = some (.int z) →
      (evalIntIvBase S w s t).1 ≤ intRead s w z ∧ intRead s w z ≤ (evalIntIvBase S w s t).2 := by
  intro w s t
  induction t generalizing w s with
  | unknown => intro _ h; simp [SymTerm.evalVal] at h
  | const c =>
    intro z hev
    simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hev; subst hev
    simp [evalIntIvBase]
  | var vr =>
    intro z hev
    cases vr with
    | param off pw =>
      simp only [evalIntIvBase]
      cases hpr : S.intParamRange off pw with
      | none => exact intRead_mem_full s w z
      | some p =>
        obtain ⟨lo, hi⟩ := p; dsimp only
        split_ifs with hcond
        · have hev0 : (SymTerm.var (.param off pw)).evalVal env0 M0 = some (.int z) := by
            simpa [SymTerm.evalVal, hagree (.param off pw) rfl] using hev
          obtain ⟨n, hnz, hlo, hhi⟩ := hparams.2.1 off pw lo hi hpr (.int z) hev0
          injection hnz with hnz; subst hnz
          exact fitIv_sound hlo hhi
        · exact intRead_mem_full s w z
    | sreg r =>
      simp only [evalIntIvBase]
      cases hsr : S.sregRanges.find? (fun (r', _, _) => r' == r) with
      | none => exact intRead_mem_full s w z
      | some triple =>
        obtain ⟨r', lo, hi⟩ := triple; dsimp only
        split_ifs with hcond
        · have hmem := List.mem_of_find?_eq_some hsr
          have hreq : r' = r := beq_iff_eq.mp (by simpa using List.find?_some hsr)
          have hev0 : (SymTerm.var (.sreg r)).evalVal env0 M0 = some (.int z) := by
            simpa [SymTerm.evalVal, hagree (.sreg r) rfl] using hev
          obtain ⟨n, hnz, hlo, hhi⟩ := hparams.2.2.1 r lo hi (hreq ▸ hmem) (.int z) hev0
          injection hnz with hnz; subst hnz
          exact fitIv_sound hlo hhi
        · exact intRead_mem_full s w z
    | _ => exact intRead_mem_full s w z
  | app1 f a iha =>
    intro z hev
    cases f with
    | assumed site =>
      have hva : a.evalVal env M0 = some (.int z) := by
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
        obtain ⟨va, hva, hf⟩ := hev
        simp only [Fn1.evalVal, Option.some.injEq] at hf; subst hf; exact hva
      have hra := iha (w := w) (s := s) hva
      simp only [evalIntIvBase]
      cases hfd : S.assumedIntRanges.find? (fun (s', wd, _, _, _, a') => s' == site && wd == w && symTermEq a' a) with
      | none => exact hra
      | some entry =>
        obtain ⟨s', wd, sg, lo, hi, a'⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfd
        have hpred := List.find?_some hfd
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨⟨rfl, rfl⟩, haEq⟩ := hpred
        have ha' := symTermEq_eq haEq; subst ha'
        obtain ⟨z', hzEq, hz0, hz1, hlo, hhi⟩ := hint s' wd sg lo hi a' hmem env hagree (.int z) hev
        injection hzEq with hzEq; subst hzEq
        have hsrEq : signedRead sg wd z = intRead sg wd z := by
          simp only [signedRead, intRead, Int.emod_eq_of_lt hz0 hz1]
        rw [hsrEq] at hlo hhi
        have hfit := fitIv_sound (w := wd) (s := sg) hlo hhi
        have hrb := recastIv_sound (w := wd) (s := s) (w' := wd) (s' := sg) hz0 hz1
          (by rw [intRead_of_mem_full (intRead_mem_full sg wd z).1 (intRead_mem_full sg wd z).2] at hfit; exact hfit.1)
          (by rw [intRead_of_mem_full (intRead_mem_full sg wd z).1 (intRead_mem_full sg wd z).2] at hfit; exact hfit.2)
        dsimp only
        split_ifs with hle
        · exact ⟨max_le hra.1 hrb.1, le_min hra.2 hrb.2⟩
        · exact hrb
    | cvt ss st sd dt dw =>
      simp only [evalIntIvBase]
      split_ifs with hcond hdirect
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hdirect
        obtain ⟨hpure, hstLe, rfl⟩ := hcond; obtain ⟨⟨rfl, rfl⟩, hloB, hhiB⟩ := hdirect
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
        obtain ⟨va, hva, hf⟩ := hev
        obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpure hva
        have hra := iha (w := st) (s := ss) hva
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq, ne_eq, not_true_eq_false, and_false,
          ↓reduceIte, Int.emod_emod] at hf; subst hf
        have hinner : (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) = intRead ss st xa := rfl
        rw [hinner, intRead_emod_eq, intRead_of_mem_full (s := true) (w := w)
          (by simp only [fullIv, ↓reduceIte]; omega) (by simp only [fullIv, ↓reduceIte]; omega)]
        exact hra
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨hpure, hstLe, rfl⟩ := hcond
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
        obtain ⟨va, hva, hf⟩ := hev
        obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpure hva
        have hra := iha (w := st) (s := ss) hva
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq, ne_eq, not_true_eq_false, and_false,
          ↓reduceIte, Int.emod_emod] at hf; subst hf
        have hinner : (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) = intRead ss st xa := rfl
        have hpos : (0 : ℤ) < 2 ^ dt.bits := by positivity
        have hz0 : 0 ≤ (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) % 2 ^ dt.bits :=
          Int.emod_nonneg _ hpos.ne'
        have hz1 : (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) % 2 ^ dt.bits < 2 ^ dt.bits :=
          Int.emod_lt_of_pos _ hpos
        have hfit := fitIv_sound (w := dt) (s := sd) hra.1 hra.2
        rw [← hinner, ← intRead_emod_eq sd dt] at hfit
        exact recastIv_sound hz0 hz1 hfit.1 hfit.2
      · exact intRead_mem_full s w z
    | iun op ty =>
      cases op with
      | neg =>
        rcases ty with ⟨b, w'⟩
        simp only [evalIntIvBase]
        split_ifs with hpure
        · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, hva, hf⟩ := hev
          obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpure hva
          have hra := iha (w := w') (s := b == .s) hva
          simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          have hpos : (0 : ℤ) < 2 ^ w'.bits := by positivity
          have hz0 : 0 ≤ (-xa) % 2 ^ w'.bits := Int.emod_nonneg _ hpos.ne'
          have hz1 : (-xa) % 2 ^ w'.bits < 2 ^ w'.bits := Int.emod_lt_of_pos _ hpos
          have hmodEq : (-xa) % 2 ^ w'.bits = (-intRead (b == .s) w' xa) % 2 ^ w'.bits := by
            have hm : xa % 2 ^ w'.bits = xa := Int.emod_eq_of_lt hxa0 hxa1
            cases hb : (b == .s) with
            | false => simp [intRead, hb, hm]
            | true =>
              simp only [intRead, hb, ↓reduceIte, hm, toSigned]
              split_ifs
              · rw [neg_sub, show (2 : ℤ) ^ w'.bits - xa = -xa + 2 ^ w'.bits by ring, Int.add_emod_right]
              · rfl
          have hfit := fitIv_sound (w := w') (s := b == .s)
            (lo := -(evalIntIvBase S w' (b == .s) a).2) (hi := -(evalIntIvBase S w' (b == .s) a).1)
            (x := -intRead (b == .s) w' xa) (by omega) (by omega)
          rw [← intRead_emod_eq (b == .s) w', ← hmodEq] at hfit
          exact recastIv_sound hz0 hz1 hfit.1 hfit.2
        · exact intRead_mem_full s w z
      | _ => exact intRead_mem_full s w z
    | _ => exact intRead_mem_full s w z
  | app2 f a c iha ihc =>
    intro z hev
    cases f with
    | setp cmp ty =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨va, _, vc, _, hf⟩ := hev
      have h01 : 0 ≤ z ∧ z ≤ 1 := by
        cases va <;> cases vc
        case int.int xa xc =>
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          split_ifs <;> omega
        all_goals
          simp only [Fn2.evalVal, Fn2.instr] at hf
          obtain ⟨z2, h2, hlo, hhi⟩ := scratch_run_pred_bits _ _ _ hf
          injection h2 with h2; subst h2; exact ⟨hlo, hhi⟩
      simpa [evalIntIvBase] using fitIv_sound (w := w) (s := s) h01.1 h01.2
    | pbin op =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨va, _, vc, _, hf⟩ := hev
      have h01 : 0 ≤ z ∧ z ≤ 1 := by
        cases va <;> cases vc
        case int.int xa xc =>
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          split_ifs <;> omega
        all_goals
          simp only [Fn2.evalVal, Fn2.instr] at hf
          obtain ⟨z2, h2, hlo, hhi⟩ := scratch_run_pred_bits _ _ _ hf
          injection h2 with h2; subst h2; exact ⟨hlo, hhi⟩
      simpa [evalIntIvBase] using fitIv_sound (w := w) (s := s) h01.1 h01.2
    | zcmp cmp =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨va, _, vc, _, hf⟩ := hev
      cases va with
      | int xa =>
        cases vc with
        | int xb =>
          simp only [Fn2.evalVal, Option.some.injEq, Val.int.injEq] at hf; subst hf
          have h01 : 0 ≤ (if cmp.eval xa xb then (1 : ℤ) else 0) ∧ (if cmp.eval xa xb then (1 : ℤ) else 0) ≤ 1 := by
            split_ifs <;> omega
          simpa [evalIntIvBase] using fitIv_sound (w := w) (s := s) h01.1 h01.2
        | _ => simp [Fn2.evalVal] at hf
      | _ => simp [Fn2.evalVal] at hf
    | ibin op ty =>
      rcases ty with ⟨b, w'⟩
      simp only [evalIntIvBase]
      cases hgd : (!isPureIntW S w' a || !isPureIntW S w' c) with
      | true => simp only [↓reduceIte]; exact intRead_mem_full s w z
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgd
        have hstep := ibin_iv_step_sound hparams hint hagree hgd.1 hgd.2
          (fun x hx => iha (w := w') (s := b == .s) hx)
          (fun y hy => ihc (w := w') (s := b == .s) hy)
          hev
        exact recastIv_sound hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2
    | shr ty =>
      rcases ty with ⟨b, w'⟩
      cases c with
      | const k =>
        simp only [evalIntIvBase]
        split_ifs with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hpA, hk0, hkLt⟩ := hcond
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, hva, vc, hvc, hf⟩ := hev
          simp only [Option.some.injEq] at hvc; subst hvc
          obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpA hva
          have hra := iha (w := w') (s := b == .s) hva
          have hreadA : ITy.read ⟨b, w'⟩ xa = intRead (b == .s) w' xa := by
            unfold ITy.read intRead; rw [Int.emod_eq_of_lt hxa0 hxa1]; cases b <;> rfl
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          rw [hreadA, Nat.min_eq_left (by omega)]
          have hpos : (0 : ℤ) < 2 ^ w'.bits := by positivity
          have hdPos : (0 : ℤ) < 2 ^ k.toNat := by positivity
          have hz0 : 0 ≤ (intRead (b == .s) w' xa / (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits := Int.emod_nonneg _ hpos.ne'
          have hz1 : (intRead (b == .s) w' xa / (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits < 2 ^ w'.bits := Int.emod_lt_of_pos _ hpos
          have hMemX := intRead_mem_full (b == .s) w' xa
          have hqMem : (fullIv w' (b == .s)).1 ≤ intRead (b == .s) w' xa / (2 : ℤ) ^ k.toNat ∧
              intRead (b == .s) w' xa / (2 : ℤ) ^ k.toNat ≤ (fullIv w' (b == .s)).2 := by
            have hd1 : (1 : ℤ) ≤ 2 ^ k.toNat := by omega
            have hlo : (fullIv w' (b == .s)).1 ≤ 0 := by cases hb : (b == .s) <;> simp [fullIv, hb]
            have hhi : 0 ≤ (fullIv w' (b == .s)).2 := by
              cases hb : (b == .s) <;> simp [fullIv, hb]
              · have := two_pow_bits_ge_2 w'; omega
              · have : (0 : ℤ) < 2 ^ (w'.bits - 1) := by positivity
                omega
            have hdivLo := Int.ediv_le_ediv hdPos hMemX.1
            have hdivHi := Int.ediv_le_ediv hdPos hMemX.2
            have hloDiv : (fullIv w' (b == .s)).1 ≤ (fullIv w' (b == .s)).1 / (2 : ℤ) ^ k.toNat := by
              have hrem := Int.mul_ediv_add_emod (fullIv w' (b == .s)).1 ((2 : ℤ) ^ k.toNat)
              have hmod0 := Int.emod_nonneg (fullIv w' (b == .s)).1 hdPos.ne'
              have hmodLt := Int.emod_lt_of_pos (fullIv w' (b == .s)).1 hdPos
              have hqle : (fullIv w' (b == .s)).1 / (2 : ℤ) ^ k.toNat ≤ 0 := by
                by_contra hgt; push Not at hgt; nlinarith
              rcases eq_or_lt_of_le hqle with hq0 | hqNeg
              · linarith
              · have hqLeNeg1 : (fullIv w' (b == .s)).1 / (2 : ℤ) ^ k.toNat ≤ -1 := by omega
                nlinarith
            have hhiDiv : (fullIv w' (b == .s)).2 / (2 : ℤ) ^ k.toNat ≤ (fullIv w' (b == .s)).2 := by
              have hrem := Int.mul_ediv_add_emod (fullIv w' (b == .s)).2 ((2 : ℤ) ^ k.toNat)
              have hmod0 := Int.emod_nonneg (fullIv w' (b == .s)).2 hdPos.ne'
              have hqge : 0 ≤ (fullIv w' (b == .s)).2 / (2 : ℤ) ^ k.toNat := Int.ediv_nonneg hhi hdPos.le
              nlinarith
            exact ⟨hloDiv.trans hdivLo, hdivHi.trans hhiDiv⟩
          apply recastIv_sound hz0 hz1
          · rw [intRead_emod_eq, intRead_of_mem_full hqMem.1 hqMem.2]; exact Int.ediv_le_ediv hdPos hra.1
          · rw [intRead_emod_eq, intRead_of_mem_full hqMem.1 hqMem.2]; exact Int.ediv_le_ediv hdPos hra.2
        · exact intRead_mem_full s w z
      | _ => exact intRead_mem_full s w z
    | shl ty =>
      rcases ty with ⟨b, w'⟩
      cases c with
      | const k =>
        simp only [evalIntIvBase]
        split_ifs with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hpA, hk0, hkLt⟩ := hcond
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, hva, vc, hvc, hf⟩ := hev
          simp only [Option.some.injEq] at hvc; subst hvc
          obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpA hva
          have hra := iha (w := w') (s := b == .s) hva
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          rw [Nat.min_eq_left (by omega)]
          have hpos : (0 : ℤ) < 2 ^ w'.bits := by positivity
          have hdPos : (0 : ℤ) < 2 ^ k.toNat := by positivity
          have hz0 : 0 ≤ (xa * (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits := Int.emod_nonneg _ hpos.ne'
          have hz1 : (xa * (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits < 2 ^ w'.bits := Int.emod_lt_of_pos _ hpos
          have hmodEq : (xa * (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits =
              (intRead (b == .s) w' xa * (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits := by
            have hm : xa % 2 ^ w'.bits = xa := Int.emod_eq_of_lt hxa0 hxa1
            cases hb : (b == .s) with
            | false => simp [intRead, hb, hm]
            | true =>
              simp only [intRead, hb, ↓reduceIte, hm, toSigned]
              split_ifs
              · rw [sub_mul, show xa * (2 : ℤ) ^ k.toNat - (2 : ℤ) ^ w'.bits * (2 : ℤ) ^ k.toNat =
                  xa * (2 : ℤ) ^ k.toNat + (-((2 : ℤ) ^ k.toNat)) * (2 : ℤ) ^ w'.bits by ring,
                  Int.add_mul_emod_self_right]
              · rfl
          have hfit := fitIv_sound (w := w') (s := b == .s)
            (mul_le_mul_of_nonneg_right hra.1 hdPos.le) (mul_le_mul_of_nonneg_right hra.2 hdPos.le)
          rw [← intRead_emod_eq (b == .s) w', ← hmodEq] at hfit
          exact recastIv_sound hz0 hz1 hfit.1 hfit.2
        · exact intRead_mem_full s w z
      | _ => exact intRead_mem_full s w z
    | _ => exact intRead_mem_full s w z
  | app3 f c a b _ iha ihb =>
    intro z hev
    cases f with
    | selp =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨vc, _, hbr⟩ := hev
      simp only [evalIntIvBase]
      split_ifs at hbr
      · have h := iha (w := w) (s := s) hbr
        exact ⟨min_le_of_left_le h.1, le_max_of_le_left h.2⟩
      · have h := ihb (w := w) (s := s) hbr
        exact ⟨min_le_of_right_le h.1, le_max_of_le_right h.2⟩
    | _ => exact intRead_mem_full s w z

private def evalIntAtom (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (a : SymTerm × Width × Bool) : Option ℤ :=
  match a.1.evalVal env M0 with
  | some (.int z) => some (intRead a.2.2 a.2.1 z)
  | _ => none

private def evalLinList (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) :
    List ((SymTerm × Width × Bool) × ℤ) → Option ℤ
  | [] => some 0
  | (a, c) :: rest => do
    let va ← evalIntAtom env M0 a
    let vr ← evalLinList env M0 rest
    pure (c * va + vr)

private def evalLinForm (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (f : IntLinForm) : Option ℤ :=
  (evalLinList env M0 f.1).map (· + f.2)

private theorem intAtomEq_eq {a b : SymTerm × Width × Bool} (h : intAtomEq a b = true) : a = b := by
  rcases a with ⟨t1, w1, s1⟩; rcases b with ⟨t2, w2, s2⟩
  simp only [intAtomEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, h.1.2, symTermEq_eq h.2]

private theorem mergeIntAtom_eval {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (acc : List ((SymTerm × Width × Bool) × ℤ)) (at_ : SymTerm × Width × Bool) (c va : ℤ)
    (hat : evalIntAtom env M0 at_ = some va) :
    ∀ vacc, evalLinList env M0 acc = some vacc →
      evalLinList env M0 (mergeIntAtom acc at_ c) = some (vacc + c * va) := by
  induction acc with
  | nil =>
    intro vacc h
    simp only [evalLinList, Option.some.injEq] at h; subst h
    simp only [mergeIntAtom]
    split_ifs with hc
    · simp only [beq_iff_eq] at hc; subst hc; simp [evalLinList]
    · simp [evalLinList, hat]
  | cons hd tl ih =>
    rcases hd with ⟨a, c'⟩
    intro vacc h
    simp only [evalLinList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨va0, hva0, vr, hvr, rfl⟩ := h
    simp only [mergeIntAtom]
    split_ifs with heq hc0
    · have haEq := intAtomEq_eq heq; subst haEq
      rw [hat, Option.some.injEq] at hva0; subst hva0
      simp only [beq_iff_eq] at hc0
      rw [hvr]; congr 1
      have h0 : (c + c') * va = 0 := by rw [hc0, zero_mul]
      linarith
    · have haEq := intAtomEq_eq heq; subst haEq
      rw [hat, Option.some.injEq] at hva0; subst hva0
      simp only [evalLinList, hat, hvr, bind, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
        Option.some.injEq]
      ring
    · simp only [evalLinList, hva0, ih vr hvr, bind, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
        Option.some.injEq]
      ring

private theorem addIntLinForms_eval {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {p q : IntLinForm} {vp vq : ℤ}
    (hp : evalLinForm env M0 p = some vp) (hq : evalLinForm env M0 q = some vq) :
    evalLinForm env M0 (addIntLinForms p q) = some (vp + vq) := by
  simp only [evalLinForm, Option.map_eq_some_iff] at hp hq ⊢
  obtain ⟨lp, hlp, rfl⟩ := hp
  obtain ⟨lq, hlq, rfl⟩ := hq
  have hfold : ∀ (qs acc : List ((SymTerm × Width × Bool) × ℤ)) (vqs vacc : ℤ),
      evalLinList env M0 qs = some vqs → evalLinList env M0 acc = some vacc →
      evalLinList env M0 (qs.foldl (fun a e => mergeIntAtom a e.1 e.2) acc) = some (vacc + vqs) := by
    intro qs
    induction qs with
    | nil =>
      intro acc vqs vacc h1 h2
      simp only [evalLinList, Option.some.injEq] at h1; subst h1
      simpa using h2
    | cons hd tl ih =>
      rcases hd with ⟨at_, c⟩
      intro acc vqs vacc h1 h2
      simp only [evalLinList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
      obtain ⟨va, hva, vr, hvr, rfl⟩ := h1
      have hm := mergeIntAtom_eval acc at_ c va hva vacc h2
      have hres := ih (mergeIntAtom acc at_ c) vr (vacc + c * va) hvr hm
      simpa [add_assoc] using hres
  refine ⟨lp + lq, hfold q.1 p.1 lq lp hlq hlp, ?_⟩
  simp only [addIntLinForms]; ring

private theorem scaleIntLinForm_eval {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (k : ℤ) {p : IntLinForm} {vp : ℤ} (hp : evalLinForm env M0 p = some vp) :
    evalLinForm env M0 (scaleIntLinForm k p) = some (k * vp) := by
  simp only [evalLinForm, Option.map_eq_some_iff] at hp ⊢
  obtain ⟨lp, hlp, rfl⟩ := hp
  have hmap : ∀ (ps : List ((SymTerm × Width × Bool) × ℤ)) (vps : ℤ),
      evalLinList env M0 ps = some vps →
      evalLinList env M0 (ps.filterMap fun (at_, c) => if k * c == 0 then none else some (at_, k * c)) =
        some (k * vps) := by
    intro ps
    induction ps with
    | nil =>
      intro vps h; simp only [evalLinList, Option.some.injEq] at h; subst h; simp [evalLinList]
    | cons hd tl ih =>
      rcases hd with ⟨at_, c⟩
      intro vps h
      simp only [evalLinList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨va, hva, vr, hvr, rfl⟩ := h
      simp only [List.filterMap_cons]
      split_ifs with h0
      · simp only [beq_iff_eq] at h0
        rw [ih vr hvr]; congr 1
        rw [mul_add, ← mul_assoc, h0, zero_mul, zero_add]
      · simp only [evalLinList, hva, ih vr hvr, bind, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
          Option.some.injEq]
        ring
  refine ⟨k * lp, hmap p.1 lp hlp, ?_⟩
  simp only [scaleIntLinForm]; ring

private theorem intLinForm_sound {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env) :
    ∀ {w : Width} {s : Bool} {x : SymTerm} {z : ℤ},
      x.evalVal env M0 = some (.int z) →
      evalLinForm env M0 (intLinForm S w s x) = some (intRead s w z) := by
  intro w s x
  have hAtom : ∀ (t : SymTerm) (wt : Width) (st : Bool) (zt : ℤ),
      t.evalVal env M0 = some (.int zt) →
      evalLinForm env M0 ([((t, wt, st), 1)], 0) = some (intRead st wt zt) := by
    intro t wt st zt ht
    simp [evalLinForm, evalLinList, evalIntAtom, ht]
  induction x generalizing w s with
  | const c =>
    intro z hev
    simp only [SymTerm.evalVal, Option.some.injEq, Val.int.injEq] at hev; subst hev
    simp [intLinForm, evalLinForm, evalLinList]
  | unknown | var _ | app3 _ _ _ _ =>
    intro z hev; exact hAtom _ w s z hev
  | app1 f a iha =>
    intro z hev
    cases f with
    | cvt ss st sd dt dw =>
      simp only [intLinForm]
      split_ifs with h1 h2
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
        obtain ⟨⟨⟨rfl, hdw⟩, hlt⟩, hpa⟩ := h1; subst hdw
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
        obtain ⟨va, hva, hf⟩ := hev
        obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpa hva
        have hra := evalIntIvBase_sound hparams hint hagree (w := st) (s := ss) hva
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq, ne_eq, not_true_eq_false, and_false,
          ↓reduceIte, Int.emod_emod] at hf; subst hf
        have hinner : (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) = intRead ss st xa := rfl
        rw [hinner, intRead_emod_eq]
        have hEqRead : intRead s dt (intRead ss st xa) = intRead ss st xa := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.not_eq_true'] at h2
          rcases h2 with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hss⟩
          · exact intRead_of_mem_full (s := true) (w := dt)
              (by simp only [fullIv, ↓reduceIte]; omega) (by simp only [fullIv, ↓reduceIte]; omega)
          · have hmem := intRead_mem_full ss st xa
            have hltPow : (2 : ℤ) ^ st.bits ≤ 2 ^ (dt.bits - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hltPowS : (2 : ℤ) ^ (st.bits - 1) ≤ 2 ^ (dt.bits - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            rcases hss with hssF | hsdT
            · subst hssF
              simp only [fullIv, Bool.false_eq_true, ↓reduceIte] at hmem
              apply intRead_of_mem_full
              · cases sd <;> simp only [fullIv, Bool.false_eq_true, ↓reduceIte] <;> omega
              · cases sd <;> simp only [fullIv, Bool.false_eq_true, ↓reduceIte]
                · have h2dt := two_pow_bits_eq dt; omega
                · omega
            · subst hsdT
              apply intRead_of_mem_full
              · cases ss <;> simp only [fullIv, Bool.false_eq_true, ↓reduceIte] at hmem ⊢ <;> omega
              · cases ss <;> simp only [fullIv, Bool.false_eq_true, ↓reduceIte] at hmem ⊢ <;> omega
        rw [hEqRead]
        exact iha (w := st) (s := ss) hva
      · exact hAtom _ w s z hev
      · exact hAtom _ w s z hev
    | _ => exact hAtom _ w s z hev
  | app2 f a c iha ihc =>
    intro z hev
    cases f with
    | ibin op ty =>
      rcases ty with ⟨b, w'⟩
      cases op with
      | add =>
        simp only [intLinForm]
        split_ifs with h1 h2
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨⟨⟨rfl, rfl⟩, hpa⟩, hpc⟩ := h1
          simp only [ivFitsNoWrap, decide_eq_true_eq] at h2
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, hva, vc, hvc, hf⟩ := hev
          obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpa hva
          obtain ⟨xc, rfl, hxc0, hxc1⟩ := isPureIntW_sound hparams hint hagree hpc hvc
          have hra := evalIntIvBase_sound hparams hint hagree (w := w') (s := b == .s) hva
          have hrc := evalIntIvBase_sound hparams hint hagree (w := w') (s := b == .s) hvc
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          rw [ity_read_eq_intRead hxa0 hxa1, ity_read_eq_intRead hxc0 hxc1, intRead_emod_eq,
              intRead_of_mem_full (w := w') (s := b == .s) (by omega) (by omega)]
          exact addIntLinForms_eval (iha (w := w') (s := b == .s) hva) (ihc (w := w') (s := b == .s) hvc)
        · exact hAtom _ w s z hev
        · exact hAtom _ w s z hev
      | sub =>
        simp only [intLinForm]
        split_ifs with h1 h2
        · simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨⟨⟨rfl, rfl⟩, hpa⟩, hpc⟩ := h1
          simp only [ivFitsNoWrap, decide_eq_true_eq] at h2
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, hva, vc, hvc, hf⟩ := hev
          obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpa hva
          obtain ⟨xc, rfl, hxc0, hxc1⟩ := isPureIntW_sound hparams hint hagree hpc hvc
          have hra := evalIntIvBase_sound hparams hint hagree (w := w') (s := b == .s) hva
          have hrc := evalIntIvBase_sound hparams hint hagree (w := w') (s := b == .s) hvc
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          rw [ity_read_eq_intRead hxa0 hxa1, ity_read_eq_intRead hxc0 hxc1, intRead_emod_eq,
              intRead_of_mem_full (w := w') (s := b == .s) (by omega) (by omega)]
          have hres := addIntLinForms_eval (iha (w := w') (s := b == .s) hva)
            (scaleIntLinForm_eval (-1) (ihc (w := w') (s := b == .s) hvc))
          simpa [sub_eq_add_neg] using hres
        · exact hAtom _ w s z hev
        · exact hAtom _ w s z hev
      | mulLo =>
        cases c with
        | const k =>
          simp only [intLinForm]
          split_ifs with h1 h2
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
            obtain ⟨⟨⟨rfl, rfl⟩, hpa⟩, hk0, hk1⟩ := h1
            simp only [ivFitsNoWrap, decide_eq_true_eq] at h2
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
            obtain ⟨va, hva, vc, hvc, hf⟩ := hev
            simp only [Option.some.injEq] at hvc; subst hvc
            obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpa hva
            have hra := evalIntIvBase_sound hparams hint hagree (w := w') (s := b == .s) hva
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
              Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
            rw [ity_read_eq_intRead hxa0 hxa1, ity_read_eq_intRead hk0 hk1, intRead_emod_eq]
            have hprod : min ((evalIntIvBase S w' (b == .s) a).1 * intRead (b == .s) w' k)
                ((evalIntIvBase S w' (b == .s) a).2 * intRead (b == .s) w' k) ≤
                intRead (b == .s) w' xa * intRead (b == .s) w' k ∧
                intRead (b == .s) w' xa * intRead (b == .s) w' k ≤
                max ((evalIntIvBase S w' (b == .s) a).1 * intRead (b == .s) w' k)
                ((evalIntIvBase S w' (b == .s) a).2 * intRead (b == .s) w' k) := by
              rcases le_total 0 (intRead (b == .s) w' k) with hk | hk
              · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hra.1 hk),
                  le_max_of_le_right (mul_le_mul_of_nonneg_right hra.2 hk)⟩
              · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hra.2 hk),
                  le_max_of_le_left (mul_le_mul_of_nonpos_right hra.1 hk)⟩
            rw [intRead_of_mem_full (w := w') (s := b == .s) (h2.1.trans hprod.1) (hprod.2.trans h2.2),
                mul_comm]
            exact scaleIntLinForm_eval (intRead (b == .s) w' k) (iha (w := w') (s := b == .s) hva)
          · exact hAtom _ w s z hev
          · exact hAtom _ w s z hev
        | _ => exact hAtom _ w s z hev
      | _ => exact hAtom _ w s z hev
    | _ => exact hAtom _ w s z hev

private theorem foldLinListRange_sound {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env) :
    ∀ (ps : List ((SymTerm × Width × Bool) × ℤ)) (lo0 hi0 v0 vps : ℤ),
      lo0 ≤ v0 → v0 ≤ hi0 → evalLinList env M0 ps = some vps →
      let r := ps.foldl (init := (lo0, hi0)) fun (lo, hi) ((t, w, s), c) =>
        let (a, b) := evalIntIvBase S w s t
        if 0 ≤ c then (lo + c * a, hi + c * b) else (lo + c * b, hi + c * a)
      r.1 ≤ v0 + vps ∧ v0 + vps ≤ r.2 := by
  intro ps
  induction ps with
  | nil =>
    intro lo0 hi0 v0 vps h1 h2 h
    simp only [evalLinList, Option.some.injEq] at h; subst h
    simpa using ⟨h1, h2⟩
  | cons hd tl ih =>
    rcases hd with ⟨⟨t, w, s⟩, c⟩
    intro lo0 hi0 v0 vps h1 h2 h
    simp only [evalLinList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨va, hva, vr, hvr, rfl⟩ := h
    simp only [evalIntAtom] at hva
    cases ht : t.evalVal env M0 with
    | none => simp [ht] at hva
    | some vt =>
      rw [ht] at hva
      cases vt with
      | int z =>
        simp only [Option.some.injEq] at hva; subst hva
        have hiv := evalIntIvBase_sound hparams hint hagree (w := w) (s := s) ht
        have hstep : (if 0 ≤ c then (lo0 + c * (evalIntIvBase S w s t).1, hi0 + c * (evalIntIvBase S w s t).2)
            else (lo0 + c * (evalIntIvBase S w s t).2, hi0 + c * (evalIntIvBase S w s t).1)).1 ≤ v0 + c * intRead s w z ∧
            v0 + c * intRead s w z ≤
            (if 0 ≤ c then (lo0 + c * (evalIntIvBase S w s t).1, hi0 + c * (evalIntIvBase S w s t).2)
            else (lo0 + c * (evalIntIvBase S w s t).2, hi0 + c * (evalIntIvBase S w s t).1)).2 := by
          split_ifs with hc
          · exact ⟨add_le_add h1 (mul_le_mul_of_nonneg_left hiv.1 hc),
              add_le_add h2 (mul_le_mul_of_nonneg_left hiv.2 hc)⟩
          · have hcn : c ≤ 0 := by omega
            exact ⟨add_le_add h1 (mul_le_mul_of_nonpos_left hiv.2 hcn),
              add_le_add h2 (mul_le_mul_of_nonpos_left hiv.1 hcn)⟩
        have hres := ih _ _ (v0 + c * intRead s w z) vr hstep.1 hstep.2 hvr
        simpa [List.foldl_cons, add_assoc] using hres
      | _ => simp at hva

private theorem extractSpreadAtom_sound {S : KernelNumericsSummary} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {xs : List ((SymTerm × Width × Bool) × ℤ)} {hit : (SymTerm × Width × Bool) × ℤ}
      {rem : List ((SymTerm × Width × Bool) × ℤ)},
      extractSpreadAtom S xs = some (hit, rem) →
      ((hit.2 = 1 ∨ hit.2 = -1) ∧
        match hit.1 with
        | (.app2 (.ibin op ⟨b, w'⟩) a d, w, s) =>
          (op = .min ∨ op = .max) ∧ w' = w ∧ (b == .s) = s ∧ isPureIntW S w a = true ∧ isPureIntW S w d = true
        | _ => False) ∧
      ∀ vxs, evalLinList env M0 xs = some vxs →
        ∃ vh vr, evalIntAtom env M0 hit.1 = some vh ∧ evalLinList env M0 rem = some vr ∧
          vxs = hit.2 * vh + vr := by
  intro xs
  induction xs with
  | nil => intro _ _ h; simp [extractSpreadAtom] at h
  | cons hd tl ih =>
    rcases hd with ⟨⟨t, w, s⟩, c⟩
    intro hit rem h
    simp only [extractSpreadAtom] at h
    split_ifs at h with hok
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      refine ⟨⟨hok.1, ?_⟩, fun vxs hv => ?_⟩
      · cases t with
        | app2 f a d =>
          cases f with
          | ibin op ty =>
            rcases ty with ⟨b, w'⟩
            cases op with
            | min =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              exact ⟨Or.inl rfl, hok.2.1.1.1, hok.2.1.1.2, hok.2.1.2, hok.2.2⟩
            | max =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              exact ⟨Or.inr rfl, hok.2.1.1.1, hok.2.1.1.2, hok.2.1.2, hok.2.2⟩
            | _ => simp at hok
          | _ => simp at hok
        | _ => simp at hok
      · simp only [evalLinList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
        obtain ⟨vh, hvh, vr, hvr, rfl⟩ := hv
        exact ⟨vh, vr, hvh, hvr, rfl⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨hit', rem'⟩, hrec, hpair⟩ := h
      injection hpair with h1 h2; subst h1; subst h2
      obtain ⟨hprop, heval⟩ := ih hrec
      refine ⟨hprop, fun vxs hv => ?_⟩
      simp only [evalLinList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
      obtain ⟨va, hva, vtl, hvtl, rfl⟩ := hv
      obtain ⟨vh, vr', hvh, hvr', rfl⟩ := heval vtl hvtl
      refine ⟨vh, c * va + vr', hvh, ?_, by ring⟩
      simp [evalLinList, hva, hvr']

private theorem intLinFormRange_sound {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env) :
    ∀ (fuel : Nat) (f : IntLinForm) (val : ℤ),
      evalLinForm env M0 f = some val →
      (intLinFormRange S fuel f).1 ≤ val ∧ val ≤ (intLinFormRange S fuel f).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro f val h
    simp only [evalLinForm, Option.map_eq_some_iff] at h
    obtain ⟨vl, hvl, rfl⟩ := h
    have hf := foldLinListRange_sound hparams hint hagree f.1 f.2 f.2 f.2 vl le_rfl le_rfl hvl
    simpa [intLinFormRange, add_comm] using hf
  | succ fuel ih =>
    intro f val h
    simp only [evalLinForm, Option.map_eq_some_iff] at h
    obtain ⟨vl, hvl, rfl⟩ := h
    simp only [intLinFormRange]
    cases hex : extractSpreadAtom S f.1 with
    | none =>
      have hf := foldLinListRange_sound hparams hint hagree f.1 f.2 f.2 f.2 vl le_rfl le_rfl hvl
      simpa [add_comm] using hf
    | some pair =>
      rcases pair with ⟨⟨⟨t, w, s⟩, c⟩, restTerms⟩
      obtain ⟨⟨hcpm, hshape⟩, heval⟩ := extractSpreadAtom_sound (env := env) (M0 := M0) hex
      cases t with
      | app2 fn a d =>
        cases fn with
        | ibin op ty =>
          rcases ty with ⟨b, w'⟩
          obtain ⟨hop, rfl, rfl, hpa, hpd⟩ := hshape
          obtain ⟨vh, vr, hvh, hvr, rfl⟩ := heval vl hvl
          simp only [evalIntAtom] at hvh
          cases ht : (SymTerm.app2 (.ibin op ⟨b, w'⟩) a d).evalVal env M0 with
          | none => simp [ht] at hvh
          | some vt =>
            rw [ht] at hvh
            cases vt with
            | int zt =>
              simp only [Option.some.injEq] at hvh; subst hvh
              simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
              obtain ⟨va, hva, vd, hvd, hfop⟩ := ht
              obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpa hva
              obtain ⟨xd, rfl, hxd0, hxd1⟩ := isPureIntW_sound hparams hint hagree hpd hvd
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                Option.map_eq_some_iff, Val.int.injEq] at hfop
              obtain ⟨r0, ⟨r', hr', rfl⟩, rfl⟩ := hfop
              rw [ity_read_eq_intRead hxa0 hxa1, ity_read_eq_intRead hxd0 hxd1] at hr'
              have hmem := intRead_mem_full (b == .s) w'
              have hm1 := hmem xa; have hm2 := hmem xd
              have hrest : evalLinForm env M0 (restTerms, f.2) = some (vr + f.2) := by
                simp [evalLinForm, hvr]
              have hfa := addIntLinForms_eval
                (scaleIntLinForm_eval c (intLinForm_sound hparams hint hagree (w := w') (s := b == .s) hva))
                hrest
              have hfd := addIntLinForms_eval
                (scaleIntLinForm_eval c (intLinForm_sound hparams hint hagree (w := w') (s := b == .s) hvd))
                hrest
              have hba := ih _ _ hfa
              have hbd := ih _ _ hfd
              rw [intRead_emod_eq]
              rcases hop with rfl | rfl
              · simp only [IBin.eval, Option.some.injEq] at hr'; subst hr'
                rw [intRead_of_mem_full (le_min hm1.1 hm2.1) (min_le_of_left_le hm1.2)]
                rcases hcpm with rfl | rfl
                · simp only [show ((IBin.min == IBin.min) == ((1 : ℤ) == 1)) = true by decide, ↓reduceIte]
                  have hvalEq : 1 * min (intRead (b == .s) w' xa) (intRead (b == .s) w' xd) + vr + f.2 =
                      min (1 * intRead (b == .s) w' xa + (vr + f.2)) (1 * intRead (b == .s) w' xd + (vr + f.2)) := by omega
                  rw [hvalEq]; exact ⟨min_le_min hba.1 hbd.1, min_le_min hba.2 hbd.2⟩
                · simp only [show ((IBin.min == IBin.min) == ((-1 : ℤ) == 1)) = false by decide,
                    Bool.false_eq_true, ↓reduceIte]
                  have hvalEq : -1 * min (intRead (b == .s) w' xa) (intRead (b == .s) w' xd) + vr + f.2 =
                      max (-1 * intRead (b == .s) w' xa + (vr + f.2)) (-1 * intRead (b == .s) w' xd + (vr + f.2)) := by omega
                  rw [hvalEq]; exact ⟨max_le_max hba.1 hbd.1, max_le_max hba.2 hbd.2⟩
              · simp only [IBin.eval, Option.some.injEq] at hr'; subst hr'
                rw [intRead_of_mem_full (le_max_of_le_left hm1.1) (max_le hm1.2 hm2.2)]
                rcases hcpm with rfl | rfl
                · simp only [show ((IBin.max == IBin.min) == ((1 : ℤ) == 1)) = false by decide,
                    Bool.false_eq_true, ↓reduceIte]
                  have hvalEq : 1 * max (intRead (b == .s) w' xa) (intRead (b == .s) w' xd) + vr + f.2 =
                      max (1 * intRead (b == .s) w' xa + (vr + f.2)) (1 * intRead (b == .s) w' xd + (vr + f.2)) := by omega
                  rw [hvalEq]; exact ⟨max_le_max hba.1 hbd.1, max_le_max hba.2 hbd.2⟩
                · simp only [show ((IBin.max == IBin.min) == ((-1 : ℤ) == 1)) = true by decide, ↓reduceIte]
                  have hvalEq : -1 * max (intRead (b == .s) w' xa) (intRead (b == .s) w' xd) + vr + f.2 =
                      min (-1 * intRead (b == .s) w' xa + (vr + f.2)) (-1 * intRead (b == .s) w' xd + (vr + f.2)) := by omega
                  rw [hvalEq]; exact ⟨min_le_min hba.1 hbd.1, min_le_min hba.2 hbd.2⟩
            | _ => simp at hvh
        | _ => exact hshape.elim
      | _ => exact hshape.elim

private theorem nat_and_sub_two_pow {n k : Nat} (hn : n < 2 ^ 32) (hk : k ≤ 32) :
    n &&& (2 ^ 32 - 2 ^ k) = (n / 2 ^ k) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmask : 2 ^ 32 - 2 ^ k = (2 ^ (32 - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  by_cases hik : i < k
  · have h1 : ((2 ^ (32 - k) - 1) * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [hik]
    have h2 : ((n / 2 ^ k) * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [hik]
    rw [hmask, h1, h2, Bool.and_false]
  · have hki : k ≤ i := Nat.le_of_not_lt hik
    by_cases hi32 : i < 32
    · have h1 : ((2 ^ (32 - k) - 1) * 2 ^ k).testBit i = true := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul, decide_eq_true hki, Bool.true_and,
          Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
      have h2 : ((n / 2 ^ k) * 2 ^ k).testBit i = n.testBit i := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul, decide_eq_true hki, Bool.true_and,
          Nat.testBit_div_two_pow, Nat.sub_add_cancel hki]
      rw [hmask, h1, h2, Bool.and_true]
    · have h32i : 32 ≤ i := Nat.le_of_not_lt hi32
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h32i
      have h1 : n.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hpow)
      have hmulLe : (n / 2 ^ k) * 2 ^ k ≤ n := Nat.div_mul_le_self n (2 ^ k)
      have h2 : ((n / 2 ^ k) * 2 ^ k).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_le_of_lt hmulLe (lt_of_lt_of_le hn hpow))
      rw [h1, h2, Bool.false_and]

/-- Exact evaluation of a signed 32-bit power-of-2 ceiling division `add s32 a c` matched by
`cdivPow2Match a c = some (xTerm, k)`: whenever `xTerm` evaluates to a positive 32-bit signed
integer `1 ≤ xv < 2^31`, `add s32 a c` evaluates to `(xv + 2^k - 1) / 2^k`. -/
theorem evalVal_cdivPow2_s32 {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {a c xTerm : SymTerm} {k : Nat} {z : ℤ}
    (hm : cdivPow2Match a c = some (xTerm, k))
    (hev : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) a c).evalVal env M0 = some (.int z))
    (hX : ∀ vx, xTerm.evalVal env M0 = some vx → ∃ xv : ℤ, vx = .int xv ∧ 1 ≤ xv ∧ xv < 2 ^ 31) :
    ∃ xv : ℤ, xTerm.evalVal env M0 = some (.int xv) ∧
      1 ≤ k ∧ k ≤ 30 ∧
      z = (xv + (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k ∧
      intRead true .w32 z = (xv + (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k := by
  unfold cdivPow2Match at hm
  split at hm <;> try (cases hm; done)
  rename_i x x' adj mask
  split at hm <;> try (cases hm; done)
  rename_i x1 x2 sh
  split at hm <;> try (cases hm; done)
  rename_i hcond1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
  obtain ⟨⟨⟨hxx', hxx1⟩, hxx2⟩, hsh2, hsh32⟩ := hcond1
  have hx' := symTermEq_eq hxx'; subst hx'
  have hx1 := symTermEq_eq hxx1; subst hx1
  have hx2 := symTermEq_eq hxx2; subst hx2
  dsimp only at hm
  split at hm <;> try (cases hm; done)
  rename_i hmask
  simp only [beq_iff_eq] at hmask; subst hmask
  set k : Nat := 32 - sh.toNat
  cases hqOk : (match a with
    | .app2 (.shr ⟨.s, .w32⟩) adj' (.const k') =>
      symTermEq (.app2 (.ibin .add ⟨.s, .w32⟩) x
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) x (.const 31)) (.const sh))) adj' && k' == (k : ℤ)
    | .app2 (.ibin .div ⟨.s, .w32⟩) xq (.const d') =>
      symTermEq x xq && d' == (2 : ℤ) ^ k
    | _ => false)
  · simp [k, hqOk] at hm
  simp only [k, hqOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  have hk1 : 1 ≤ k := by omega
  have hk30 : k ≤ 30 := by omega
  have hdPos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hdk31 : (2 : ℤ) ^ k < 2 ^ 31 :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hk30) (by norm_num)
  rw [SymTerm.evalVal] at hev
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
  obtain ⟨va, hva, vc, hvc, hadd⟩ := hev
  have hvc' := hvc
  rw [SymTerm.evalVal] at hvc'
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvc'
  obtain ⟨vcond, hvcond, hsel⟩ := hvc'
  rw [SymTerm.evalVal] at hvcond
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvcond
  obtain ⟨vp1, hvp1, vp2, hvp2, hpand⟩ := hvcond
  rw [SymTerm.evalVal] at hvp1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvp1
  obtain ⟨vx, hvx, vm1, hvm1, hgt⟩ := hvp1
  simp only [SymTerm.evalVal, Option.some.injEq] at hvm1; subst hvm1
  obtain ⟨xv, rfl, hxv1, hxv31⟩ := hX vx hvx
  have htoS_x : toSigned .w32 xv = xv := by
    simp only [toSigned, Width.bits]; split_ifs <;> omega
  have hreadS_x : ITy.read ⟨.s, .w32⟩ xv = xv := htoS_x
  have hreadB_x : ITy.read ⟨.b, .w32⟩ xv = xv := rfl
  have hreadU_0 : ITy.read ⟨.u, .w32⟩ 0 = 0 := rfl
  have hreadS_0 : ITy.read ⟨.s, .w32⟩ 0 = 0 := by decide
  have hadjEv : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) x
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) x (.const 31)) (.const sh))).evalVal env M0 =
      some (.int xv) := by
    have hshr1 : (SymTerm.app2 (.shr ⟨.s, .w32⟩) x (.const 31)).evalVal env M0 = some (.int 0) := by
      rw [SymTerm.evalVal, hvx]
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
        Option.some.injEq, Val.int.injEq, hreadS_x]
      have hmin31 : min (Int.toNat 31) Width.w32.bits = 31 := by decide
      have hdiv0 : xv / (2 : ℤ) ^ (31 : Nat) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      rw [hmin31, hdiv0, Int.zero_emod]
    have hshr2 : (SymTerm.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) x (.const 31)) (.const sh)).evalVal env M0 =
        some (.int 0) := by
      rw [SymTerm.evalVal, hshr1]
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
        Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
        Option.some.injEq, Val.int.injEq, hreadU_0, Int.zero_ediv, Int.zero_emod]
    rw [SymTerm.evalVal, hvx, hshr2]
    simp only [Option.bind_eq_bind, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
      Option.map_some, Option.some.injEq, Val.int.injEq, hreadS_x, hreadS_0, add_zero, Width.bits]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hvp1Eq : vp1 = .int 1 := by
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
      Option.some.injEq] at hgt
    have hts1 : toSigned Width.w32 4294967295 = -1 := by decide
    simp only [ITy.read, ↓reduceIte, htoS_x, hts1] at hgt
    have : Cmp.eval .gt xv (-1) = true := by simp [Cmp.eval]; omega
    rw [this] at hgt; simpa using hgt.symm
  subst hvp1Eq
  have handEv : (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) x
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) x (.const 31)) (.const sh)))
      (.const (4294967296 - (2 : ℤ) ^ k))).evalVal env M0 = some (.int ((xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k)) := by
    rw [SymTerm.evalVal, hadjEv]
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
      Option.map_some, Option.some.injEq, Val.int.injEq, hreadB_x]
    have hmaskRead : ITy.read ⟨.b, .w32⟩ (4294967296 - (2 : ℤ) ^ k) = 4294967296 - (2 : ℤ) ^ k := rfl
    rw [hmaskRead]
    have hbitsX : bitsOf .w32 xv = xv.toNat := by
      simp only [bitsOf, Width.bits]; rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hbitsM : bitsOf .w32 (4294967296 - (2 : ℤ) ^ k) = 2 ^ 32 - 2 ^ k := by
      simp only [bitsOf, Width.bits]
      rw [Int.emod_eq_of_lt (by linarith) (by linarith)]
      have hsub : (4294967296 - (2 : ℤ) ^ k) = ((2 ^ 32 - 2 ^ k : Nat) : ℤ) := by
        have hle : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.cast_sub hle]; push_cast; norm_num
      rw [hsub]; exact Int.toNat_natCast _
    rw [hbitsX, hbitsM, nat_and_sub_two_pow (by omega) (by omega)]
    have hnatEq : (((xv.toNat / 2 ^ k) * 2 ^ k : Nat) : ℤ) = (xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k := by
      push_cast; rw [Int.toNat_of_nonneg (by omega)]
    rw [hnatEq, Width.bits]
    have hlo : 0 ≤ (xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k := mul_nonneg (Int.ediv_nonneg (by omega) hdPos.le) hdPos.le
    have hhi : (xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k ≤ xv := by
      have := Int.mul_ediv_add_emod xv ((2 : ℤ) ^ k); have := Int.emod_nonneg xv hdPos.ne'; linarith
    exact Int.emod_eq_of_lt hlo (by omega)
  set remBit : ℤ := if xv ≠ (xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k then 1 else 0
  have hvp2Eq : vp2 = .int remBit := by
    rw [SymTerm.evalVal, hvx, handEv] at hvp2
    simp only [Option.bind_eq_bind, Option.bind_some,
      Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
      Option.some.injEq, reduceCtorEq] at hvp2
    simpa [Cmp.eval, remBit] using hvp2.symm
  subst hvp2Eq
  have hvcEq : vc = .int remBit := by
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      Option.map_some, Option.some.injEq] at hpand
    subst hpand
    by_cases hrem : xv ≠ (xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k
    · have hrb : remBit = 1 := if_pos hrem
      rw [hrb] at hsel ⊢
      have h11 : ((1 : ℤ) == 1 && (1 : ℤ) == 1) = true := by decide
      simp only [SymTerm.evalVal, h11, ↓reduceIte, Option.some.injEq] at hsel
      exact hsel.symm
    · have hrb : remBit = 0 := if_neg hrem
      rw [hrb] at hsel ⊢
      have h10 : ((1 : ℤ) == 1 && (0 : ℤ) == 1) = false := by decide
      simp only [SymTerm.evalVal, h10, Bool.false_eq_true, ↓reduceIte, Val.int.injEq,
        zero_ne_one, Option.some.injEq] at hsel
      exact hsel.symm
  subst hvcEq
  have hvaEq : va = .int (xv / (2 : ℤ) ^ k) := by
    have hqLo : 0 ≤ xv / (2 : ℤ) ^ k := Int.ediv_nonneg (by omega) hdPos.le
    have hqHi : xv / (2 : ℤ) ^ k ≤ xv := Int.ediv_le_self ((2 : ℤ) ^ k) (by omega)
    cases a with
    | app2 fa a1 a2 =>
      cases fa with
      | shr ty =>
        cases ty with
        | mk bs ws =>
          cases bs <;> cases ws <;> try (simp at hqOk; done)
          cases a2 with
          | const k' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hqOk
            obtain ⟨hAdjEq, hk'Eq⟩ := hqOk
            have ha1 := symTermEq_eq hAdjEq; subst ha1; subst hk'Eq
            rw [SymTerm.evalVal, hadjEv] at hva
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
              Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
              Option.some.injEq, hreadS_x] at hva
            have hmin : min ((k : ℤ).toNat) Width.w32.bits = k := by simp [Width.bits]; omega
            rw [hmin, Width.bits, Int.emod_eq_of_lt hqLo (by omega)] at hva
            exact hva.symm
          | _ => simp at hqOk
      | ibin op ty =>
        cases op <;> try (simp at hqOk; done)
        cases ty with
        | mk bs ws =>
          cases bs <;> cases ws <;> try (simp at hqOk; done)
          cases a2 with
          | const d' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hqOk
            obtain ⟨hxqEq, hd'Eq⟩ := hqOk
            have ha1 := symTermEq_eq hxqEq; subst ha1; subst hd'Eq
            rw [SymTerm.evalVal, hvx] at hva
            have hreadS_d : ITy.read ⟨.s, .w32⟩ ((2 : ℤ) ^ k) = (2 : ℤ) ^ k := by
              simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]
              split_ifs <;> (try norm_num at *; linarith)
            have hnoOv : ¬(False ∨ True ∧ xv = -(2 : ℤ) ^ (32 - 1) ∧ (2 : ℤ) ^ k = -1) := by
              rintro (h | ⟨_, _, h⟩)
              · exact h
              · linarith
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
              Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
              hreadS_x, hreadS_d, Width.bits, hdPos.ne', hnoOv, Option.map_some, Option.some.injEq] at hva
            rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.emod_eq_of_lt hqLo (by linarith)] at hva
            exact hva.symm
          | _ => simp at hqOk
      | _ => simp at hqOk
    | _ => simp at hqOk
  subst hvaEq
  have hsumEq : xv / (2 : ℤ) ^ k + remBit = (xv + (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k := by
    have hdivmod := Int.mul_ediv_add_emod xv ((2 : ℤ) ^ k)
    have hmod0 : 0 ≤ xv % (2 : ℤ) ^ k := Int.emod_nonneg xv hdPos.ne'
    have hmodLt : xv % (2 : ℤ) ^ k < (2 : ℤ) ^ k := Int.emod_lt_of_pos xv hdPos
    by_cases hrem : xv ≠ (xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k
    · have hmodNe0 : xv % (2 : ℤ) ^ k ≠ 0 := by
        intro h0; apply hrem; linarith [mul_comm ((2 : ℤ) ^ k) (xv / (2 : ℤ) ^ k)]
      have hmodPos : 1 ≤ xv % (2 : ℤ) ^ k := by omega
      have hdecomp : xv + (2 : ℤ) ^ k - 1 = (2 : ℤ) ^ k * (xv / (2 : ℤ) ^ k + 1) + (xv % (2 : ℤ) ^ k - 1) := by
        linarith
      have hq0 : (xv % (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k = 0 :=
        Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
      rw [hdecomp, Int.mul_add_ediv_left _ _ hdPos.ne', hq0, add_zero]
      simp only [remBit, if_pos hrem]
    · have hremEq : xv = (xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k := not_not.mp hrem
      have hmod0' : xv % (2 : ℤ) ^ k = 0 := by
        linarith [mul_comm ((2 : ℤ) ^ k) (xv / (2 : ℤ) ^ k)]
      have hdecomp : xv + (2 : ℤ) ^ k - 1 = (2 : ℤ) ^ k * (xv / (2 : ℤ) ^ k) + ((2 : ℤ) ^ k - 1) := by
        linarith
      have hq0 : ((2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k = 0 :=
        Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
      rw [hdecomp, Int.mul_add_ediv_left _ _ hdPos.ne', hq0, add_zero]
      simp only [remBit, if_neg hrem, add_zero]
  have hqLo : 0 ≤ xv / (2 : ℤ) ^ k := Int.ediv_nonneg (by omega) hdPos.le
  have hqHi : xv / (2 : ℤ) ^ k ≤ xv := Int.ediv_le_self ((2 : ℤ) ^ k) (by omega)
  have hceilLo : 1 ≤ (xv + (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k := by
    have := Int.ediv_le_ediv hdPos (show (2 : ℤ) ^ k ≤ xv + (2 : ℤ) ^ k - 1 by omega)
    rw [Int.ediv_self hdPos.ne'] at this; exact this
  have hceilHi : (xv + (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k ≤ xv := by
    have h1 : xv + (2 : ℤ) ^ k - 1 ≤ xv * (2 : ℤ) ^ k := by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hk1; simpa using this
      nlinarith
    have := Int.ediv_le_ediv hdPos h1
    rwa [Int.mul_ediv_cancel _ hdPos.ne'] at this
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq] at hadd
  have hreadS_q : ITy.read ⟨.s, .w32⟩ (xv / (2 : ℤ) ^ k) = xv / (2 : ℤ) ^ k := by
    simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]; split_ifs <;> omega
  have hreadS_r : ITy.read ⟨.s, .w32⟩ remBit = remBit := by
    by_cases hrem : xv ≠ (xv / (2 : ℤ) ^ k) * (2 : ℤ) ^ k
    · simp only [remBit, if_pos hrem]; decide
    · simp only [remBit, if_neg hrem]; decide
  rw [hreadS_q, hreadS_r, hsumEq, Width.bits, Int.emod_eq_of_lt (by omega) (by omega)] at hadd
  subst hadd
  have hreadOut : intRead true .w32 ((xv + (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k) =
      (xv + (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k :=
    intRead_of_mem_full (s := true) (w := .w32) (by simp [fullIv, Width.bits]; omega) (by simp [fullIv, Width.bits]; omega)
  exact ⟨xv, hvx, hk1, hk30, rfl, hreadOut⟩

/-- Soundness of `evalIntIv`: for every `t` evaluating to `.int z`, `intRead s w z` lies inside
`evalIntIv S w s t`. -/
theorem evalIntIv_sound {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env) :
    ∀ {w : Width} {s : Bool} {t : SymTerm} {z : ℤ},
      t.evalVal env M0 = some (.int z) →
      (evalIntIv S w s t).1 ≤ intRead s w z ∧ intRead s w z ≤ (evalIntIv S w s t).2 := by
  intro w s t
  induction t generalizing w s with
  | unknown | const _ | var _ =>
    intro z hev; exact evalIntIvBase_sound hparams hint hagree hev
  | app1 f a iha =>
    intro z hev
    cases f with
    | assumed site =>
      have hva : a.evalVal env M0 = some (.int z) := by
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
        obtain ⟨va, hva, hf⟩ := hev
        simp only [Fn1.evalVal, Option.some.injEq] at hf; subst hf; exact hva
      have hra := iha (w := w) (s := s) hva
      simp only [evalIntIv]
      cases hfd : S.assumedIntRanges.find? (fun (s', wd, _, _, _, a') => s' == site && wd == w && symTermEq a' a) with
      | none => exact hra
      | some entry =>
        obtain ⟨s', wd, sg, lo, hi, a'⟩ := entry
        have hmem := List.mem_of_find?_eq_some hfd
        have hpred := List.find?_some hfd
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨⟨rfl, rfl⟩, haEq⟩ := hpred
        have ha' := symTermEq_eq haEq; subst ha'
        obtain ⟨z', hzEq, hz0, hz1, hlo, hhi⟩ := hint s' wd sg lo hi a' hmem env hagree (.int z) hev
        injection hzEq with hzEq; subst hzEq
        have hsrEq : signedRead sg wd z = intRead sg wd z := by
          simp only [signedRead, intRead, Int.emod_eq_of_lt hz0 hz1]
        rw [hsrEq] at hlo hhi
        have hfit := fitIv_sound (w := wd) (s := sg) hlo hhi
        have hrb := recastIv_sound (w := wd) (s := s) (w' := wd) (s' := sg) hz0 hz1
          (by rw [intRead_of_mem_full (intRead_mem_full sg wd z).1 (intRead_mem_full sg wd z).2] at hfit; exact hfit.1)
          (by rw [intRead_of_mem_full (intRead_mem_full sg wd z).1 (intRead_mem_full sg wd z).2] at hfit; exact hfit.2)
        dsimp only
        split_ifs with hle
        · exact ⟨max_le hra.1 hrb.1, le_min hra.2 hrb.2⟩
        · exact hrb
    | cvt ss st sd dt dw =>
      simp only [evalIntIv]
      split_ifs with hcond hdirect
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond hdirect
        obtain ⟨hpure, hstLe, rfl⟩ := hcond; obtain ⟨⟨rfl, rfl⟩, hloB, hhiB⟩ := hdirect
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
        obtain ⟨va, hva, hf⟩ := hev
        obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpure hva
        have hra := iha (w := st) (s := ss) hva
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq, ne_eq, not_true_eq_false, and_false,
          ↓reduceIte, Int.emod_emod] at hf; subst hf
        have hinner : (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) = intRead ss st xa := rfl
        rw [hinner, intRead_emod_eq, intRead_of_mem_full (s := true) (w := w)
          (by simp only [fullIv, ↓reduceIte]; omega) (by simp only [fullIv, ↓reduceIte]; omega)]
        exact hra
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        obtain ⟨hpure, hstLe, rfl⟩ := hcond
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
        obtain ⟨va, hva, hf⟩ := hev
        obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpure hva
        have hra := iha (w := st) (s := ss) hva
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
          Option.map_some, Option.some.injEq, Val.int.injEq, ne_eq, not_true_eq_false, and_false,
          ↓reduceIte, Int.emod_emod] at hf; subst hf
        have hinner : (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) = intRead ss st xa := rfl
        have hpos : (0 : ℤ) < 2 ^ dt.bits := by positivity
        have hz0 : 0 ≤ (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) % 2 ^ dt.bits :=
          Int.emod_nonneg _ hpos.ne'
        have hz1 : (if ss then toSigned st (xa % 2 ^ st.bits) else xa % 2 ^ st.bits) % 2 ^ dt.bits < 2 ^ dt.bits :=
          Int.emod_lt_of_pos _ hpos
        have hfit := fitIv_sound (w := dt) (s := sd) hra.1 hra.2
        rw [← hinner, ← intRead_emod_eq sd dt] at hfit
        exact recastIv_sound hz0 hz1 hfit.1 hfit.2
      · exact intRead_mem_full s w z
    | iun op ty =>
      cases op with
      | neg =>
        rcases ty with ⟨b, w'⟩
        simp only [evalIntIv]
        split_ifs with hpure
        · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, hva, hf⟩ := hev
          obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpure hva
          have hra := iha (w := w') (s := b == .s) hva
          simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          have hpos : (0 : ℤ) < 2 ^ w'.bits := by positivity
          have hz0 : 0 ≤ (-xa) % 2 ^ w'.bits := Int.emod_nonneg _ hpos.ne'
          have hz1 : (-xa) % 2 ^ w'.bits < 2 ^ w'.bits := Int.emod_lt_of_pos _ hpos
          have hmodEq : (-xa) % 2 ^ w'.bits = (-intRead (b == .s) w' xa) % 2 ^ w'.bits := by
            have hm : xa % 2 ^ w'.bits = xa := Int.emod_eq_of_lt hxa0 hxa1
            cases hb : (b == .s) with
            | false => simp [intRead, hb, hm]
            | true =>
              simp only [intRead, hb, ↓reduceIte, hm, toSigned]
              split_ifs
              · rw [neg_sub, show (2 : ℤ) ^ w'.bits - xa = -xa + 2 ^ w'.bits by ring, Int.add_emod_right]
              · rfl
          have hfit := fitIv_sound (w := w') (s := b == .s)
            (lo := -(evalIntIv S w' (b == .s) a).2) (hi := -(evalIntIv S w' (b == .s) a).1)
            (x := -intRead (b == .s) w' xa) (by omega) (by omega)
          rw [← intRead_emod_eq (b == .s) w', ← hmodEq] at hfit
          exact recastIv_sound hz0 hz1 hfit.1 hfit.2
        · exact intRead_mem_full s w z
      | _ => exact intRead_mem_full s w z
    | _ => exact evalIntIvBase_sound hparams hint hagree hev
  | app2 f a c iha ihc =>
    intro z hev
    cases f with
    | ibin op ty =>
      rcases ty with ⟨b, w'⟩
      simp only [evalIntIv]
      cases hgd : (!isPureIntW S w' a || !isPureIntW S w' c) with
      | true => simp only [↓reduceIte]; exact intRead_mem_full s w z
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgd
        have hstep := ibin_iv_step_sound hparams hint hagree hgd.1 hgd.2
          (fun x hx => iha (w := w') (s := b == .s) hx)
          (fun y hy => ihc (w := w') (s := b == .s) hy)
          hev
        set r0 : ℤ × ℤ := ibinIvStep op w' (b == .s) (evalIntIv S w' (b == .s) a) (evalIntIv S w' (b == .s) c)
        have hr0 : r0.1 ≤ intRead (b == .s) w' z ∧ intRead (b == .s) w' z ≤ r0.2 := hstep.2.2
        have hrefined :
            (let r := if (op == .add || op == .sub) = true then
                let l := intLinFormRange S 4 (intLinForm S w' (b == .s) (.app2 (.ibin op ⟨b, w'⟩) a c))
                if max r0.1 l.1 ≤ min r0.2 l.2 then (max r0.1 l.1, min r0.2 l.2) else r0
              else r0
             r.1 ≤ intRead (b == .s) w' z ∧ intRead (b == .s) w' z ≤ r.2) := by
          dsimp only
          split_ifs with hlin hmeet
          · have hl := intLinFormRange_sound hparams hint hagree 4 _ _
              (intLinForm_sound hparams hint hagree (w := w') (s := b == .s) hev)
            exact ⟨max_le hr0.1 hl.1, le_min hr0.2 hl.2⟩
          · exact hr0
          · exact hr0
        set r1 : ℤ × ℤ := if (op == .add || op == .sub) = true then
            let l := intLinFormRange S 4 (intLinForm S w' (b == .s) (.app2 (.ibin op ⟨b, w'⟩) a c))
            if max r0.1 l.1 ≤ min r0.2 l.2 then (max r0.1 l.1, min r0.2 l.2) else r0
          else r0
        have hrefined2 :
            (let r := if op == .add && b == .s && w' == .w32 then
                match cdivPow2Match a c with
                | some (xTerm, k) =>
                  if isPureIntW S .w32 xTerm then
                    let rx := evalIntIvBase S .w32 true xTerm
                    if decide (1 ≤ rx.1 ∧ rx.2 < 2 ^ 31) then
                      let d : ℤ := (2 : ℤ) ^ k
                      let cLo := (rx.1 + d - 1) / d
                      let cHi := (rx.2 + d - 1) / d
                      if max r1.1 cLo ≤ min r1.2 cHi then (max r1.1 cLo, min r1.2 cHi) else r1
                    else r1
                  else r1
                | none => r1
              else r1
             r.1 ≤ intRead (b == .s) w' z ∧ intRead (b == .s) w' z ≤ r.2) := by
          dsimp only
          split_ifs with hcd
          · simp only [Bool.and_eq_true, beq_iff_eq] at hcd
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcd
            cases hm : cdivPow2Match a c with
            | none => exact hrefined
            | some xk =>
              obtain ⟨xTerm, k⟩ := xk
              dsimp only
              split_ifs with hpX hrx hmeet
              · simp only [decide_eq_true_eq] at hrx
                have hX : ∀ vx, xTerm.evalVal env M0 = some vx →
                    ∃ xv : ℤ, vx = .int xv ∧ 1 ≤ xv ∧ xv < 2 ^ 31 := by
                  intro vx hvx
                  obtain ⟨xv, rfl, h0, h1⟩ := isPureIntW_sound hparams hint hagree hpX hvx
                  have hbv := evalIntIvBase_sound hparams hint hagree (w := .w32) (s := true) hvx
                  have hmod : xv % 2 ^ Width.w32.bits = xv := Int.emod_eq_of_lt h0 h1
                  simp only [intRead, hmod, toSigned, Width.bits, ↓reduceIte] at hbv
                  simp only [Width.bits] at h1
                  split_ifs at hbv <;> exact ⟨xv, rfl, by omega, by omega⟩
                obtain ⟨xv, hvx, _, _, _, hreadOut⟩ := evalVal_cdivPow2_s32 hm hev hX
                have hbv := evalIntIvBase_sound hparams hint hagree (w := .w32) (s := true) hvx
                obtain ⟨xv', hxvEq, hxv1, hxv31⟩ := hX (.int xv) hvx
                injection hxvEq with hxvEq; subst hxvEq
                have hrxv : intRead true .w32 xv = xv :=
                  intRead_of_mem_full (s := true) (w := .w32) (by simp [fullIv, Width.bits]; omega) (by simp [fullIv, Width.bits]; omega)
                rw [hrxv] at hbv
                have hdPos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
                have hLo := Int.ediv_le_ediv hdPos (show (evalIntIvBase S .w32 true xTerm).1 + (2 : ℤ) ^ k - 1 ≤ xv + (2 : ℤ) ^ k - 1 by omega)
                have hHi := Int.ediv_le_ediv hdPos (show xv + (2 : ℤ) ^ k - 1 ≤ (evalIntIvBase S .w32 true xTerm).2 + (2 : ℤ) ^ k - 1 by omega)
                simp only [beq_self_eq_true] at hrefined ⊢
                rw [hreadOut] at hrefined ⊢
                exact ⟨max_le hrefined.1 hLo, le_min hrefined.2 hHi⟩
              · exact hrefined
              · exact hrefined
              · exact hrefined
          · exact hrefined
        exact recastIv_sound hstep.1 hstep.2.1 hrefined2.1 hrefined2.2
    | shr ty =>
      rcases ty with ⟨b, w'⟩
      cases c with
      | const k =>
        simp only [evalIntIv]
        split_ifs with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hpA, hk0, hkLt⟩ := hcond
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, hva, vc, hvc, hf⟩ := hev
          simp only [Option.some.injEq] at hvc; subst hvc
          obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpA hva
          have hra := iha (w := w') (s := b == .s) hva
          have hreadA : ITy.read ⟨b, w'⟩ xa = intRead (b == .s) w' xa := by
            unfold ITy.read intRead; rw [Int.emod_eq_of_lt hxa0 hxa1]; cases b <;> rfl
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          rw [hreadA, Nat.min_eq_left (by omega)]
          have hpos : (0 : ℤ) < 2 ^ w'.bits := by positivity
          have hdPos : (0 : ℤ) < 2 ^ k.toNat := by positivity
          have hz0 : 0 ≤ (intRead (b == .s) w' xa / (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits := Int.emod_nonneg _ hpos.ne'
          have hz1 : (intRead (b == .s) w' xa / (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits < 2 ^ w'.bits := Int.emod_lt_of_pos _ hpos
          have hMemX := intRead_mem_full (b == .s) w' xa
          have hqMem : (fullIv w' (b == .s)).1 ≤ intRead (b == .s) w' xa / (2 : ℤ) ^ k.toNat ∧
              intRead (b == .s) w' xa / (2 : ℤ) ^ k.toNat ≤ (fullIv w' (b == .s)).2 := by
            have hd1 : (1 : ℤ) ≤ 2 ^ k.toNat := by omega
            have hlo : (fullIv w' (b == .s)).1 ≤ 0 := by cases hb : (b == .s) <;> simp [fullIv, hb]
            have hhi : 0 ≤ (fullIv w' (b == .s)).2 := by
              cases hb : (b == .s) <;> simp [fullIv, hb]
              · have := two_pow_bits_ge_2 w'; omega
              · have : (0 : ℤ) < 2 ^ (w'.bits - 1) := by positivity
                omega
            have hdivLo := Int.ediv_le_ediv hdPos hMemX.1
            have hdivHi := Int.ediv_le_ediv hdPos hMemX.2
            have hloDiv : (fullIv w' (b == .s)).1 ≤ (fullIv w' (b == .s)).1 / (2 : ℤ) ^ k.toNat := by
              have hrem := Int.mul_ediv_add_emod (fullIv w' (b == .s)).1 ((2 : ℤ) ^ k.toNat)
              have hmod0 := Int.emod_nonneg (fullIv w' (b == .s)).1 hdPos.ne'
              have hmodLt := Int.emod_lt_of_pos (fullIv w' (b == .s)).1 hdPos
              have hqle : (fullIv w' (b == .s)).1 / (2 : ℤ) ^ k.toNat ≤ 0 := by
                by_contra hgt; push Not at hgt; nlinarith
              rcases eq_or_lt_of_le hqle with hq0 | hqNeg
              · linarith
              · have hqLeNeg1 : (fullIv w' (b == .s)).1 / (2 : ℤ) ^ k.toNat ≤ -1 := by omega
                nlinarith
            have hhiDiv : (fullIv w' (b == .s)).2 / (2 : ℤ) ^ k.toNat ≤ (fullIv w' (b == .s)).2 := by
              have hrem := Int.mul_ediv_add_emod (fullIv w' (b == .s)).2 ((2 : ℤ) ^ k.toNat)
              have hmod0 := Int.emod_nonneg (fullIv w' (b == .s)).2 hdPos.ne'
              have hqge : 0 ≤ (fullIv w' (b == .s)).2 / (2 : ℤ) ^ k.toNat := Int.ediv_nonneg hhi hdPos.le
              nlinarith
            exact ⟨hloDiv.trans hdivLo, hdivHi.trans hhiDiv⟩
          apply recastIv_sound hz0 hz1
          · rw [intRead_emod_eq, intRead_of_mem_full hqMem.1 hqMem.2]; exact Int.ediv_le_ediv hdPos hra.1
          · rw [intRead_emod_eq, intRead_of_mem_full hqMem.1 hqMem.2]; exact Int.ediv_le_ediv hdPos hra.2
        · exact intRead_mem_full s w z
      | _ => exact intRead_mem_full s w z
    | shl ty =>
      rcases ty with ⟨b, w'⟩
      cases c with
      | const k =>
        simp only [evalIntIv]
        split_ifs with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hpA, hk0, hkLt⟩ := hcond
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
          obtain ⟨va, hva, vc, hvc, hf⟩ := hev
          simp only [Option.some.injEq] at hvc; subst hvc
          obtain ⟨xa, rfl, hxa0, hxa1⟩ := isPureIntW_sound hparams hint hagree hpA hva
          have hra := iha (w := w') (s := b == .s) hva
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
            Option.map_some, Option.some.injEq, Val.int.injEq] at hf; subst hf
          rw [Nat.min_eq_left (by omega)]
          have hpos : (0 : ℤ) < 2 ^ w'.bits := by positivity
          have hdPos : (0 : ℤ) < 2 ^ k.toNat := by positivity
          have hz0 : 0 ≤ (xa * (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits := Int.emod_nonneg _ hpos.ne'
          have hz1 : (xa * (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits < 2 ^ w'.bits := Int.emod_lt_of_pos _ hpos
          have hmodEq : (xa * (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits =
              (intRead (b == .s) w' xa * (2 : ℤ) ^ k.toNat) % 2 ^ w'.bits := by
            have hm : xa % 2 ^ w'.bits = xa := Int.emod_eq_of_lt hxa0 hxa1
            cases hb : (b == .s) with
            | false => simp [intRead, hb, hm]
            | true =>
              simp only [intRead, hb, ↓reduceIte, hm, toSigned]
              split_ifs
              · rw [sub_mul, show xa * (2 : ℤ) ^ k.toNat - (2 : ℤ) ^ w'.bits * (2 : ℤ) ^ k.toNat =
                  xa * (2 : ℤ) ^ k.toNat + (-((2 : ℤ) ^ k.toNat)) * (2 : ℤ) ^ w'.bits by ring,
                  Int.add_mul_emod_self_right]
              · rfl
          have hfit := fitIv_sound (w := w') (s := b == .s)
            (mul_le_mul_of_nonneg_right hra.1 hdPos.le) (mul_le_mul_of_nonneg_right hra.2 hdPos.le)
          rw [← intRead_emod_eq (b == .s) w', ← hmodEq] at hfit
          exact recastIv_sound hz0 hz1 hfit.1 hfit.2
        · exact intRead_mem_full s w z
      | _ => exact intRead_mem_full s w z
    | _ => exact evalIntIvBase_sound hparams hint hagree hev
  | app3 f c a b _ iha ihb =>
    intro z hev
    cases f with
    | selp =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
      obtain ⟨vc, _, hbr⟩ := hev
      simp only [evalIntIv]
      split_ifs at hbr
      · have h := iha (w := w) (s := s) hbr
        exact ⟨min_le_of_left_le h.1, le_max_of_le_left h.2⟩
      · have h := ihb (w := w) (s := s) hbr
        exact ⟨min_le_of_right_le h.1, le_max_of_le_right h.2⟩
    | _ => exact intRead_mem_full s w z

/-- Convenience corollary: if `t` is a pure 64-bit integer term with `evalIntIv S .w64 true t = (lo, hi)`
satisfying `0 ≤ lo` and `hi ≤ nMax` (`nMax < 2^63`), then `t.evalVal env M0 = some (.int z)` implies
`lo ≤ z ∧ z ≤ nMax` directly (no modular wrap!). -/
theorem evalIntIv_nonneg64_sound {S : KernelNumericsSummary} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env) {t : SymTerm} {lo hi : ℤ}
    (hpure : isPureIntW S .w64 t = true)
    (hchk : decide (lo ≤ (evalIntIv S .w64 true t).1 ∧ (evalIntIv S .w64 true t).2 ≤ hi ∧
      0 ≤ lo ∧ hi < 2 ^ 63) = true)
    {z : ℤ} (hev : t.evalVal env M0 = some (.int z)) :
    lo ≤ z ∧ z ≤ hi := by
  simp only [decide_eq_true_eq] at hchk
  obtain ⟨z', hzEq, hz0, hz1⟩ := isPureIntW_sound hparams hint hagree hpure hev
  injection hzEq with hzEq; subst hzEq
  have hiv := evalIntIv_sound hparams hint hagree (w := .w64) (s := true) hev
  have hmod : z % 2 ^ Width.w64.bits = z := Int.emod_eq_of_lt hz0 hz1
  simp only [intRead, hmod, toSigned, ↓reduceIte] at hiv
  simp only [Width.bits] at hiv hz1
  split_ifs at hiv <;> omega

/-- When the Hopper post-loop guard `setp .lt s32 (add s32 N2 4294967295) 1` evaluates to `0`,
where `N1` and `N2` are equivalent signed 32-bit power-of-2 ceiling divisions of the same positive
`xTerm ∈ [1, 2^31 - 1]` (e.g. `N1` uses `shr` and `N2` uses `div`), the 64-bit trip count
`tr1 = add s64 (sub s64 (-1) (cvt s32->u64 (add s32 (neg s32 N1) 1))) 1` evaluates to `kv ≥ 1`! -/
theorem rule_evalVal_cdivGuard_implies_pos {S : KernelNumericsSummary}
    {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hint : S.AssumedIntRangesHold env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    {a1 c1 a2 c2 x1 x2 : SymTerm} {k : Nat}
    (hm1 : cdivPow2Match a1 c1 = some (x1, k))
    (hm2 : cdivPow2Match a2 c2 = some (x2, k))
    (hxEq : symTermEq x1 x2 = true)
    (hpX : isPureIntW S .w32 x1 = true)
    (hrx : decide (1 ≤ (evalIntIvBase S .w32 true x1).1 ∧ (evalIntIvBase S .w32 true x1).2 < 2 ^ 31) = true)
    (hCond0 : (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a2 c2) (.const 4294967295))
      (.const 1)).evalVal env M0 = some (.int 0))
    {kv : ℤ}
    (hTr1 : (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .sub ⟨.s, .w64⟩) (.const 18446744073709551615)
        (.app1 (.cvt true .w32 false .w64 .w64)
          (.app2 (.ibin .add ⟨.s, .w32⟩)
            (.app1 (.iun .neg ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) a1 c1))
            (.const 1))))
      (.const 1)).evalVal env M0 = some (.int kv)) :
    1 ≤ kv := by
  have hx12 := symTermEq_eq hxEq; subst hx12
  simp only [decide_eq_true_eq] at hrx
  have hX : ∀ vx, x1.evalVal env M0 = some vx → ∃ xv : ℤ, vx = .int xv ∧ 1 ≤ xv ∧ xv < 2 ^ 31 := by
    intro vx hvx
    obtain ⟨xv, rfl, h0, h1⟩ := isPureIntW_sound hparams hint hagree hpX hvx
    have hbv := evalIntIvBase_sound hparams hint hagree (w := .w32) (s := true) hvx
    have hmod : xv % 2 ^ Width.w32.bits = xv := Int.emod_eq_of_lt h0 h1
    simp only [intRead, hmod, toSigned, Width.bits, ↓reduceIte] at hbv
    simp only [Width.bits] at h1
    split_ifs at hbv <;> exact ⟨xv, rfl, by omega, by omega⟩
  -- Unpack `hCond0` to get `N2 ≥ 2`
  rw [SymTerm.evalVal] at hCond0
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hCond0
  obtain ⟨vSub, hvSub, v1, hv1, hlt⟩ := hCond0
  simp only [SymTerm.evalVal, Option.some.injEq] at hv1; subst hv1
  rw [SymTerm.evalVal] at hvSub
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvSub
  obtain ⟨vN2, hvN2, vm1, hvm1, hadd2⟩ := hvSub
  simp only [SymTerm.evalVal, Option.some.injEq] at hvm1; subst hvm1
  have hvN2Int : ∃ z2 : ℤ, vN2 = .int z2 := by
    rw [SymTerm.evalVal] at hvN2
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvN2
    obtain ⟨_, _, _, _, hf⟩ := hvN2
    obtain ⟨z2, rfl, _, _⟩ := fn2_ibin_arith_evalVal_int (by decide) hf
    exact ⟨z2, rfl⟩
  obtain ⟨z2, rfl⟩ := hvN2Int
  obtain ⟨xv2, hvx2, hk1, hk30, hz2Eq, _⟩ := evalVal_cdivPow2_s32 hm2 hvN2 hX
  set N : ℤ := (xv2 + (2 : ℤ) ^ k - 1) / (2 : ℤ) ^ k
  have hdPos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hxv2Bnd : 1 ≤ xv2 ∧ xv2 < 2 ^ 31 := by
    obtain ⟨_, h, h1, h2⟩ := hX _ hvx2; injection h with h; subst h; exact ⟨h1, h2⟩
  have hNLo : 1 ≤ N := by
    have := Int.ediv_le_ediv hdPos (show (2 : ℤ) ^ k ≤ xv2 + (2 : ℤ) ^ k - 1 by omega)
    rw [Int.ediv_self hdPos.ne'] at this; exact this
  have hNHi : N < 2 ^ 31 := by
    have h1 : xv2 + (2 : ℤ) ^ k - 1 ≤ xv2 * (2 : ℤ) ^ k := by
      have : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hk1; simpa using this
      nlinarith
    have := Int.ediv_le_ediv hdPos h1
    rw [Int.mul_ediv_cancel _ hdPos.ne'] at this; omega
  subst hz2Eq
  have hreadN : ITy.read ⟨.s, .w32⟩ N = N := by
    simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]; split_ifs <;> omega
  have hvSubEq : vSub = .int (N - 1) := by
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
      Option.map_some, Option.some.injEq, hreadN] at hadd2
    have hrm1 : ITy.read ⟨.s, .w32⟩ 4294967295 = -1 := by decide
    rw [hrm1, Width.bits, show N + -1 = N - 1 by ring, Int.emod_eq_of_lt (by omega) (by omega)] at hadd2
    exact hadd2.symm
  subst hvSubEq
  have hNGe2 : 2 ≤ N := by
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
      Option.some.injEq, Val.int.injEq] at hlt
    have hr1 : ITy.read ⟨.s, .w32⟩ 1 = 1 := by decide
    have hrSub : ITy.read ⟨.s, .w32⟩ (N - 1) = N - 1 := by
      simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]; split_ifs <;> omega
    simp only [ITy.read, ↓reduceIte] at hrSub hr1
    rw [hrSub, hr1] at hlt
    split_ifs at hlt with hc
    · omega
    · simp only [Cmp.eval, decide_eq_true_eq] at hc; omega
  -- Unpack `hTr1` to show `kv = N - 1`
  rw [SymTerm.evalVal] at hTr1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hTr1
  obtain ⟨vOuter, hvOuter, vc1', hvc1', haddOut⟩ := hTr1
  simp only [SymTerm.evalVal, Option.some.injEq] at hvc1'; subst hvc1'
  rw [SymTerm.evalVal] at hvOuter
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvOuter
  obtain ⟨vcm1', hvcm1', vCvt, hvCvt, hsub64⟩ := hvOuter
  simp only [SymTerm.evalVal, Option.some.injEq] at hvcm1'; subst hvcm1'
  rw [SymTerm.evalVal] at hvCvt
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvCvt
  obtain ⟨vAdd1, hvAdd1, hcvt⟩ := hvCvt
  rw [SymTerm.evalVal] at hvAdd1
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvAdd1
  obtain ⟨vNeg, hvNeg, vc1'', hvc1'', hadd1⟩ := hvAdd1
  simp only [SymTerm.evalVal, Option.some.injEq] at hvc1''; subst hvc1''
  rw [SymTerm.evalVal] at hvNeg
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvNeg
  obtain ⟨vN1, hvN1, hneg⟩ := hvNeg
  have hvN1Int : ∃ z1 : ℤ, vN1 = .int z1 := by
    rw [SymTerm.evalVal] at hvN1
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hvN1
    obtain ⟨_, _, _, _, hf⟩ := hvN1
    obtain ⟨z1, rfl, _, _⟩ := fn2_ibin_arith_evalVal_int (by decide) hf
    exact ⟨z1, rfl⟩
  obtain ⟨z1, rfl⟩ := hvN1Int
  obtain ⟨xv1, hvx1, _, _, hz1Eq, _⟩ := evalVal_cdivPow2_s32 hm1 hvN1 hX
  rw [hvx2, Option.some.injEq, Val.int.injEq] at hvx1; subst hvx1
  have hz1N : z1 = N := hz1Eq
  subst hz1N
  have hvNegEq : vNeg = .int (2 ^ 32 - N) := by
    simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      Option.map_some, Option.some.injEq, hreadN, Width.bits] at hneg
    have : (-N) % (2 : ℤ) ^ 32 = 2 ^ 32 - N := by
      rw [show -N = (2 ^ 32 - N) + (-1) * 2 ^ 32 by ring, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this] at hneg; exact hneg.symm
  subst hvNegEq
  have hvAdd1Eq : vAdd1 = .int (2 ^ 32 - N + 1) := by
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
      Option.map_some, Option.some.injEq] at hadd1
    have hreadNeg : ITy.read ⟨.s, .w32⟩ (2 ^ 32 - N) = -N := by
      simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]; split_ifs <;> omega
    have hr1 : ITy.read ⟨.s, .w32⟩ 1 = 1 := by decide
    rw [hreadNeg, hr1, Width.bits] at hadd1
    have : (-N + 1) % (2 : ℤ) ^ 32 = 2 ^ 32 - N + 1 := by
      rw [show -N + 1 = (2 ^ 32 - N + 1) + (-1) * 2 ^ 32 by ring, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this] at hadd1; exact hadd1.symm
  subst hvAdd1Eq
  have hvCvtEq : vCvt = .int (2 ^ 64 - N + 1) := by
    simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      Option.map_some, Option.some.injEq, false_and] at hcvt
    have hmodA : (2 ^ 32 - N + 1) % 2 ^ Width.w32.bits = 2 ^ 32 - N + 1 := by
      simp only [Width.bits]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmodA] at hcvt
    have hreadA : toSigned .w32 (2 ^ 32 - N + 1) = 1 - N := by
      simp only [toSigned, Width.bits]; split_ifs <;> omega
    rw [hreadA, Width.bits] at hcvt
    have : (1 - N) % (2 : ℤ) ^ 64 = 2 ^ 64 - N + 1 := by
      rw [show 1 - N = (2 ^ 64 - N + 1) + (-1) * 2 ^ 64 by ring, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this] at hcvt
    have hmod64 : (2 ^ 64 - N + 1) % (2 : ℤ) ^ 64 = 2 ^ 64 - N + 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod64] at hcvt; exact hcvt.symm
  subst hvCvtEq
  have hvOuterEq : vOuter = .int (N - 2) := by
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
      Option.map_some, Option.some.injEq] at hsub64
    have hrm1_64 : ITy.read ⟨.s, .w64⟩ 18446744073709551615 = -1 := by decide
    have hrCvt : ITy.read ⟨.s, .w64⟩ (2 ^ 64 - N + 1) = 1 - N := by
      simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]; split_ifs <;> omega
    rw [hrm1_64, hrCvt, Width.bits, show -1 - (1 - N) = N - 2 by ring,
      Int.emod_eq_of_lt (by omega) (by omega)] at hsub64
    exact hsub64.symm
  subst hvOuterEq
  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq] at haddOut
  have hrOut : ITy.read ⟨.s, .w64⟩ (N - 2) = N - 2 := by
    simp only [ITy.read, toSigned, Width.bits, ↓reduceIte]; split_ifs <;> omega
  have hr1_64 : ITy.read ⟨.s, .w64⟩ 1 = 1 := by decide
  rw [hrOut, hr1_64, Width.bits, show N - 2 + 1 = N - 1 by ring,
    Int.emod_eq_of_lt (by omega) (by omega)] at haddOut
  omega

end IntIvSound

/-! ## 3. Shift-Reading Arithmetic, Conversion, `bf16` Read-Tree, Call & Write Rules -/

/-- Check pure `noRounding` `bf16` read/selection tree (`sQ`/`sK`/`sV` `familyDefs`): every reachable
leaf is either opaque (`unknown`/`initShared`), `const 0`, an `initCell` element of `reads`, or a
`lo/hi .b32` of a `readWords` of `reads`, all with non-`negInf` `.bf16` input range inside `[lo, hi]`. -/
def checkBf16ReadTree (S : KernelNumericsSummary) (reads : List ReadSummary) (lo hi : Dy) : SymTerm → Bool
  | .unknown | .app1 (.initShared _) _ => true
  | .const 0 => lo.le Dy.zero && Dy.zero.le hi
  | .app3 .selp c a b =>
    c.noRounding && noExactCallVars c &&
    checkBf16ReadTree S reads lo hi a && checkBf16ReadTree S reads lo hi b
  | t =>
    t.noRounding && noExactCallVars t &&
    reads.any fun r =>
      (readElements r).contains t &&
      match S.inputRange .bf16 r.view with
      | some ρ => !ρ.negInf && lo.leRat ρ.lo && Dy.ratLe ρ.hi hi
      | none => false

section ShiftBasicRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem rule_shift_weaken {sites : List Nat} {src dst : DyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (hle : src.leWeaken dst = true)
    (h : ShiftDyHolds sites src unspecified envS envHw M0 F t) :
    ShiftDyHolds sites dst unspecified envS envHw M0 F t := by
  simp only [DyEst.leWeaken, Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨hdR, hdA⟩, hr⟩, ha⟩, hlo⟩, hhi⟩ := hle
  have hrel : (src.rel.toField : 𝕜) ≤ dst.rel.toField := Dy.le_sound hr
  have habs : (src.abs.toField : 𝕜) ≤ dst.abs.toField := Dy.le_sound ha
  have hLo : (dst.lo.toField : 𝕜) ≤ src.lo.toField := Dy.le_sound hlo
  have hHi : (src.hi.toField : 𝕜) ≤ dst.hi.toField := Dy.le_sound hhi
  refine ⟨Dy.nonneg_sound hdR, Dy.nonneg_sound hdA, fun vE hv => ?_⟩
  obtain ⟨ex, hw, vH, hhw, hofE, hofH, heLo, heHi, herr⟩ := h.2.2 vE hv
  refine ⟨ex, hw, vH, hhw, hofE, hofH, hLo.trans heLo, heHi.trans hHi, ?_⟩
  have := mul_le_mul_of_nonneg_right hrel (abs_nonneg ex)
  linarith

theorem rule_shift_infWeaken {sites : List Nat} {src dst : InfDyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (hle : src.leWeaken dst = true)
    (h : ShiftInfHolds sites src unspecified envS envHw M0 F t) :
    ShiftInfHolds sites dst unspecified envS envHw M0 F t := by
  simp only [InfDyEst.leWeaken, Bool.and_eq_true] at hle
  obtain ⟨⟨⟨hnn, hneg⟩, hpos⟩, hfin⟩ := hle
  refine ⟨fun e he => ?_, fun vE hv => ?_⟩
  · simp only [InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hnn
    exact ⟨Dy.nonneg_sound hnn.1, Dy.nonneg_sound hnn.2⟩
  · obtain ⟨vH, hhw, hcase⟩ := h.2 vE hv
    refine ⟨vH, hhw, ?_⟩
    rcases hcase with ⟨hn, he, hh⟩ | ⟨hp, he, hh⟩ | ⟨e1, he1, ex, hw, hofE, hofH, hlo, hhi, herr⟩
    · left; refine ⟨?_, he, hh⟩; simp [hn] at hneg; exact hneg
    · right; left; refine ⟨?_, he, hh⟩; simp [hp] at hpos; exact hpos
    · right; right
      rw [he1] at hfin
      cases hd : dst.fin with
      | none => simp [hd] at hfin
      | some e2 =>
        rw [hd] at hfin
        simp only [DyEst.leWeaken, Bool.and_eq_true] at hfin
        obtain ⟨⟨⟨⟨⟨_, _⟩, hr⟩, ha⟩, hlo'⟩, hhi'⟩ := hfin
        have hrel : (e1.rel.toField : 𝕜) ≤ e2.rel.toField := Dy.le_sound hr
        have habs : (e1.abs.toField : 𝕜) ≤ e2.abs.toField := Dy.le_sound ha
        have hLo : (e2.lo.toField : 𝕜) ≤ e1.lo.toField := Dy.le_sound hlo'
        have hHi : (e1.hi.toField : 𝕜) ≤ e2.hi.toField := Dy.le_sound hhi'
        refine ⟨e2, rfl, ex, hw, hofE, hofH, hLo.trans hlo, hhi.trans hHi, ?_⟩
        have := mul_le_mul_of_nonneg_right hrel (abs_nonneg ex)
        linarith

theorem rule_shift_infOfDy {sites : List Nat} {e : DyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (h : ShiftDyHolds sites e unspecified envS envHw M0 F t) :
    ShiftInfHolds sites (InfDyEst.ofDy e) unspecified envS envHw M0 F t := by
  refine ⟨fun e' he' => by simp [InfDyEst.ofDy] at he'; subst he'; exact ⟨h.1, h.2.1⟩, fun vE hv => ?_⟩
  obtain ⟨ex, hw, vH, hhw, hofE, hofH, hlo, hhi, herr⟩ := h.2.2 vE hv
  exact ⟨vH, hhw, Or.inr (Or.inr ⟨e, rfl, ex, hw, hofE, hofH, hlo, hhi, herr⟩)⟩

theorem rule_shift_dyOfInf {sites : List Nat} {e : DyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (h : ShiftInfHolds sites ⟨some e, false, false⟩ unspecified envS envHw M0 F t) :
    ShiftDyHolds sites e unspecified envS envHw M0 F t := by
  have hnn := h.1 e rfl
  refine ⟨hnn.1, hnn.2, fun vE hv => ?_⟩
  obtain ⟨vH, hhw, hcase⟩ := h.2 vE hv
  rcases hcase with ⟨hc, _, _⟩ | ⟨hc, _, _⟩ | ⟨e', he', ex, hw, hofE, hofH, hlo, hhi, herr⟩
  · cases hc
  · cases hc
  · injection he' with he'; subst he'
    exact ⟨ex, hw, vH, hhw, hofE, hofH, hlo, hhi, herr⟩

private theorem shift_checkFit_out_nonneg {F : FloatFormat} {ftz : Bool} {rel abs lo hi : Dy} {out : DyEst}
    (h : checkFit F ftz rel abs lo hi out = true) :
    (0 : 𝕜) ≤ out.rel.toField ∧ (0 : 𝕜) ≤ out.abs.toField := by
  unfold checkFit at h
  split_ifs at h
  · simp only [DyEst.leWeaken, Bool.and_eq_true] at h
    exact ⟨Dy.nonneg_sound h.1.1.1.1.1, Dy.nonneg_sound h.1.1.1.1.2⟩
  · simp only [DyEst.leWeaken, Bool.and_eq_true] at h
    exact ⟨Dy.nonneg_sound h.2.1.1.1.1.1, Dy.nonneg_sound h.2.1.1.1.1.2⟩

private theorem shift_checkMagFit_out_nonneg {F : FloatFormat} {ftz : Bool} {mOp aOp magHi : Dy} {out : MagDyEst}
    (h : checkMagFit F ftz mOp aOp magHi out = true) :
    (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField := by
  unfold checkMagFit at h; dsimp only at h
  simp only [Bool.and_eq_true, MagDyEst.leWeaken, MagDyEst.valid] at h
  exact ⟨Dy.nonneg_sound h.2.1.1.1.1.1, Dy.nonneg_sound h.2.1.1.1.1.2, Dy.nonneg_sound h.2.1.1.1.2⟩

theorem rule_shift_opaque {sites : List Nat} {e : DyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (hop : isOpaqueTerm t = true) (hnn : (e.rel.nonneg && e.abs.nonneg) = true) :
    ShiftDyHolds sites e unspecified envS envHw M0 F t := by
  simp only [Bool.and_eq_true] at hnn
  refine ⟨Dy.nonneg_sound hnn.1, Dy.nonneg_sound hnn.2, fun vE hv => ?_⟩
  rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv

theorem rule_shift_const {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {z : ℤ} {out : DyEst} (hchk : checkConst F z out = true) :
    ShiftDyHolds sites out unspecified envS envHw M0 F (.const z) := by
  unfold checkConst at hchk
  cases hd : decodeDy F z with
  | none => simp [hd] at hchk
  | some d =>
    rw [hd] at hchk
    apply rule_shift_weaken hchk
    refine ⟨by simp, by simp, fun vE hv => ?_⟩
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
    exact ⟨d.toField, d.toField, .int z, rfl, decodeDy_sound hd, decodeDy_sound hd,
      le_rfl, le_rfl, by simp⟩

theorem rule_shift_infConstNegInf {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ShiftInfHolds sites InfDyEst.onlyNegInf unspecified envS envHw M0 .fp32 (.const 4286578688) := by
  refine ⟨fun _ h => by simp [InfDyEst.onlyNegInf] at h, fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
  exact ⟨.int 4286578688, rfl, Or.inl ⟨rfl, ofVal_fp32_negInf, ofVal_fp32_negInf⟩⟩

theorem rule_shift_infConstPosInf {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ShiftInfHolds sites InfDyEst.onlyPosInf unspecified envS envHw M0 .fp32 (.const 2139095040) := by
  refine ⟨fun _ h => by simp [InfDyEst.onlyPosInf] at h, fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
  exact ⟨.int 2139095040, rfl, Or.inr (Or.inl ⟨rfl, ofVal_fp32_posInf, ofVal_fp32_posInf⟩)⟩

theorem rule_shift_leafParam {S : KernelNumericsSummary} {sites : List Nat}
    {unspecified : Unspecified 𝕜} {env0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hparams : S.ParamsWithin env0 M0) (hagree : EnvGlobalAgree env0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {off : Nat} {wd : Width} {F : FloatFormat} {lo hi : ℚ}
    (hR : S.paramRange off wd F = some (lo, hi))
    {out : DyEst} (hchk : checkLeafRange lo hi out = true) :
    ShiftDyHolds sites out unspecified envS envHw M0 F (.var (.param off wd)) := by
  simp only [checkLeafRange, Bool.and_eq_true, DyEst.valid] at hchk
  refine ⟨Dy.nonneg_sound hchk.1.1.1.1, Dy.nonneg_sound hchk.1.1.1.2, fun vE hv => ?_⟩
  have hnr : (SymTerm.var (.param off wd)).noRounding = true := rfl
  have hne : noExactCallVars (.var (.param off wd)) = true := rfl
  rw [shiftVal_of_noRounding hsh hnr hne] at hv
  have hv0 : (SymTerm.var (.param off wd)).evalVal env0 M0 = some vE := by
    simpa [SymTerm.evalVal, hagree (.param off wd) rfl] using hv
  obtain ⟨x, hof, hlo, hhi⟩ := hparams.1 off wd F lo hi hR vE hv0
  refine ⟨x, x, vE, by rw [hwVal_eq_evalVal _ _ _ _ hnr, hv], hof, hof,
    (Dy.leRat_sound hchk.1.2).trans hlo, hhi.trans (Dy.ratLe_sound hchk.2), ?_⟩
  rw [sub_self, abs_zero]
  have hr0 : (0 : 𝕜) ≤ out.rel.toField := Dy.nonneg_sound hchk.1.1.1.1
  have ha0 : (0 : 𝕜) ≤ out.abs.toField := Dy.nonneg_sound hchk.1.1.1.2
  positivity

/-- Rule: pure `noRounding` `bf16` read/selection tree (`sQ`/`sK`/`sV` `familyDefs`) holds
`ShiftDyHolds ⟨0, 0, lo, hi⟩ .bf16` via a single `checkBf16ReadTree` check! -/
theorem rule_shift_bf16ReadTree {S : KernelNumericsSummary} {reads : List ReadSummary} {sites : List Nat}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {lo hi : Dy} :
    ∀ {t : SymTerm}, checkBf16ReadTree S reads lo hi t = true →
      ShiftDyHolds sites ⟨Dy.zero, Dy.zero, lo, hi⟩ unspecified envS envHw M0 .bf16 t := by
  intro t
  induction t with
  | unknown =>
    intro _; exact rule_shift_opaque rfl rfl
  | const z =>
    intro hchk
    cases z with
    | ofNat n =>
      cases n with
      | zero =>
        change (lo.le Dy.zero && Dy.zero.le hi) = true at hchk
        simp only [Bool.and_eq_true] at hchk
        refine ⟨by simp, by simp, fun vE hv => ?_⟩
        simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
        have hdec0 : FP.ofVal (𝕜 := 𝕜) .bf16 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
          have h := decodeDy_sound (𝕜 := 𝕜) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
          simpa [Dy.toField] using h
        exact ⟨0, 0, .int 0, rfl, hdec0, hdec0,
          by simpa using Dy.le_sound (𝕜 := 𝕜) hchk.1,
          by simpa using Dy.le_sound (𝕜 := 𝕜) hchk.2, by simp⟩
      | succ _ =>
        simp only [checkBf16ReadTree, Bool.and_eq_true, List.any_eq_true] at hchk
        obtain ⟨⟨hnr, hne⟩, r, hr, hmem, hrange⟩ := hchk
        refine ⟨by simp, by simp, fun vE hv => ?_⟩
        rw [shiftVal_of_noRounding hsh hnr hne] at hv
        cases hρ : S.inputRange .bf16 r.view with
        | none => simp [hρ] at hrange
        | some ρ =>
          rw [hρ] at hrange; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrange
          rcases hreads.1 r hr _ (List.contains_iff_mem.mp hmem) .bf16 ρ hρ vE hv with
            ⟨hinf, _⟩ | ⟨x, hof, hx1, hx2⟩
          · simp [hrange.1.1] at hinf
          · exact ⟨x, x, vE, by rw [hwVal_eq_evalVal _ _ _ _ hnr, hv], hof, hof,
              (Dy.leRat_sound hrange.1.2).trans hx1, hx2.trans (Dy.ratLe_sound hrange.2), by simp⟩
    | negSucc _ =>
      simp only [checkBf16ReadTree, Bool.and_eq_true, List.any_eq_true] at hchk
      obtain ⟨⟨hnr, hne⟩, r, hr, hmem, hrange⟩ := hchk
      refine ⟨by simp, by simp, fun vE hv => ?_⟩
      rw [shiftVal_of_noRounding hsh hnr hne] at hv
      cases hρ : S.inputRange .bf16 r.view with
      | none => simp [hρ] at hrange
      | some ρ =>
        rw [hρ] at hrange; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrange
        rcases hreads.1 r hr _ (List.contains_iff_mem.mp hmem) .bf16 ρ hρ vE hv with
          ⟨hinf, _⟩ | ⟨x, hof, hx1, hx2⟩
        · simp [hrange.1.1] at hinf
        · exact ⟨x, x, vE, by rw [hwVal_eq_evalVal _ _ _ _ hnr, hv], hof, hof,
            (Dy.leRat_sound hrange.1.2).trans hx1, hx2.trans (Dy.ratLe_sound hrange.2), by simp⟩
  | app3 f c a b _ iha ihb =>
    intro hchk
    cases f with
    | selp =>
      simp only [checkBf16ReadTree, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨hcNoR, hcNe⟩, hA⟩, hB⟩ := hchk
      have ha := iha hA
      have hb := ihb hB
      refine ⟨by simp, by simp, fun vE hv => ?_⟩
      obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
      rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
      have hcvHw : c.hwVal unspecified envHw M0 = some cv := by
        rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
      split_ifs at hbr with h1
      · obtain ⟨ex, hw, vH, hhw, hofE, hofH, hx1, hx2, herr⟩ := ha.2.2 vE hbr
        exact ⟨ex, hw, vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH, hx1, hx2, herr⟩
      · obtain ⟨ex, hw, vH, hhw, hofE, hofH, hx1, hx2, herr⟩ := hb.2.2 vE hbr
        exact ⟨ex, hw, vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH, hx1, hx2, herr⟩
    | _ =>
      simp only [checkBf16ReadTree, Bool.and_eq_true, List.any_eq_true] at hchk
      obtain ⟨⟨hnr, hne⟩, r, hr, hmem, hrange⟩ := hchk
      refine ⟨by simp, by simp, fun vE hv => ?_⟩
      rw [shiftVal_of_noRounding hsh hnr hne] at hv
      cases hρ : S.inputRange .bf16 r.view with
      | none => simp [hρ] at hrange
      | some ρ =>
        rw [hρ] at hrange; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrange
        rcases hreads.1 r hr _ (List.contains_iff_mem.mp hmem) .bf16 ρ hρ vE hv with
          ⟨hinf, _⟩ | ⟨x, hof, hx1, hx2⟩
        · simp [hrange.1.1] at hinf
        · exact ⟨x, x, vE, by rw [hwVal_eq_evalVal _ _ _ _ hnr, hv], hof, hof,
            (Dy.leRat_sound hrange.1.2).trans hx1, hx2.trans (Dy.ratLe_sound hrange.2), by simp⟩
  | app1 f a _ =>
    intro hchk
    cases f with
    | initShared wd => exact rule_shift_opaque rfl rfl
    | _ =>
      simp only [checkBf16ReadTree, Bool.and_eq_true, List.any_eq_true] at hchk
      obtain ⟨⟨hnr, hne⟩, r, hr, hmem, hrange⟩ := hchk
      refine ⟨by simp, by simp, fun vE hv => ?_⟩
      rw [shiftVal_of_noRounding hsh hnr hne] at hv
      cases hρ : S.inputRange .bf16 r.view with
      | none => simp [hρ] at hrange
      | some ρ =>
        rw [hρ] at hrange; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrange
        rcases hreads.1 r hr _ (List.contains_iff_mem.mp hmem) .bf16 ρ hρ vE hv with
          ⟨hinf, _⟩ | ⟨x, hof, hx1, hx2⟩
        · simp [hrange.1.1] at hinf
        · exact ⟨x, x, vE, by rw [hwVal_eq_evalVal _ _ _ _ hnr, hv], hof, hof,
            (Dy.leRat_sound hrange.1.2).trans hx1, hx2.trans (Dy.ratLe_sound hrange.2), by simp⟩
  | var _ | app2 _ _ _ _ _ =>
    intro hchk
    simp only [checkBf16ReadTree, Bool.and_eq_true, List.any_eq_true] at hchk
    obtain ⟨⟨hnr, hne⟩, r, hr, hmem, hrange⟩ := hchk
    refine ⟨by simp, by simp, fun vE hv => ?_⟩
    rw [shiftVal_of_noRounding hsh hnr hne] at hv
    cases hρ : S.inputRange .bf16 r.view with
    | none => simp [hρ] at hrange
    | some ρ =>
      rw [hρ] at hrange; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrange
      rcases hreads.1 r hr _ (List.contains_iff_mem.mp hmem) .bf16 ρ hρ vE hv with
        ⟨hinf, _⟩ | ⟨x, hof, hx1, hx2⟩
      · simp [hrange.1.1] at hinf
      · exact ⟨x, x, vE, by rw [hwVal_eq_evalVal _ _ _ _ hnr, hv], hof, hof,
          (Dy.leRat_sound hrange.1.2).trans hx1, hx2.trans (Dy.ratLe_sound hrange.2), by simp⟩

/-- DAG leaf rule: `.const 0` as a `.bf16` read-tree leaf with `0 ∈ [lo, hi]`. -/
theorem rule_shift_bf16Zero {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {lo hi : Dy}
    (h0 : (lo.le Dy.zero && Dy.zero.le hi) = true) :
    ShiftDyHolds sites ⟨Dy.zero, Dy.zero, lo, hi⟩ unspecified envS envHw M0 .bf16 (.const 0) := by
  simp only [Bool.and_eq_true] at h0
  refine ⟨by simp, by simp, fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
  have hdec0 : FP.ofVal (𝕜 := 𝕜) .bf16 (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜) := by
    have h := decodeDy_sound (𝕜 := 𝕜) (F := .bf16) (z := 0) (d := ⟨0, -133⟩) (by decide)
    simpa [Dy.toField] using h
  exact ⟨0, 0, .int 0, rfl, hdec0, hdec0,
    by simpa using Dy.le_sound (𝕜 := 𝕜) h0.1,
    by simpa using Dy.le_sound (𝕜 := 𝕜) h0.2, by simp⟩

/-- DAG leaf rule: single `.bf16` read element with `ShiftExact` and range inside `[lo, hi]`. -/
theorem rule_shift_bf16ReadLeaf {S : KernelNumericsSummary} {reads : List ReadSummary} {sites : List Nat}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {lo hi : Dy} {r : ReadSummary} {ρ : Numerics.InputRange} {t : SymTerm}
    (hr : r ∈ reads) (hmem : t ∈ readElements r)
    (hρ : S.inputRange .bf16 r.view = some ρ)
    (hse : ShiftExact t)
    (hrng : (!ρ.negInf && lo.leRat ρ.lo && Dy.ratLe ρ.hi hi) = true) :
    ShiftDyHolds sites ⟨Dy.zero, Dy.zero, lo, hi⟩ unspecified envS envHw M0 .bf16 t := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrng
  refine ⟨by simp, by simp, fun vE hv => ?_⟩
  rw [shiftVal_of_noRounding hsh hse.1 hse.2] at hv
  rcases hreads.1 r hr t hmem .bf16 ρ hρ vE hv with ⟨hinf, _⟩ | ⟨x, hof, hx1, hx2⟩
  · simp [hrng.1.1] at hinf
  · exact ⟨x, x, vE, by rw [hwVal_eq_evalVal _ _ _ _ hse.1, hv], hof, hof,
      (Dy.leRat_sound hrng.1.2).trans hx1, hx2.trans (Dy.ratLe_sound hrng.2), by simp⟩

/-- DAG `selp` rule with identical branch estimate `e` and compositional `ShiftExact c`. -/
theorem rule_shift_selpSame {sites : List Nat} {e : DyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {c a b : SymTerm}
    (hsh : EnvShiftAgree envS envHw) (hse : ShiftExact c)
    (ha : ShiftDyHolds sites e unspecified envS envHw M0 F a)
    (hb : ShiftDyHolds sites e unspecified envS envHw M0 F b) :
    ShiftDyHolds sites e unspecified envS envHw M0 F (.app3 .selp c a b) := by
  refine ⟨ha.1, ha.2.1, fun vE hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  rw [shiftVal_of_noRounding hsh hse.1 hse.2] at hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hse.1, hcv]
  split_ifs at hbr with h1
  · obtain ⟨ex, hw, vH, hhw, hofE, hofH, hx1, hx2, herr⟩ := ha.2.2 vE hbr
    exact ⟨ex, hw, vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH, hx1, hx2, herr⟩
  · obtain ⟨ex, hw, vH, hhw, hofE, hofH, hx1, hx2, herr⟩ := hb.2.2 vE hbr
    exact ⟨ex, hw, vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH, hx1, hx2, herr⟩

/-- Rule: exact-condition `selp` under shift-reading (`ShiftDyHolds`). -/
theorem rule_shift_selpExact {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {F : FloatFormat} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    {ea eb out : DyEst} (hchk : checkSelpHull ea eb out = true)
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 F a)
    (hb : ShiftDyHolds sites eb unspecified envS envHw M0 F b) :
    ShiftDyHolds sites out unspecified envS envHw M0 F (.app3 .selp c a b) := by
  apply rule_shift_weaken hchk
  refine ⟨by rw [Dy.toField_max]; exact le_max_of_le_left ha.1,
          by rw [Dy.toField_max]; exact le_max_of_le_left ha.2.1, fun vE hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨ex, hw, vH, hhw, hofE, hofH, hx1, hx2, herr⟩ := ha.2.2 vE hbr
    refine ⟨ex, hw, vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH,
      by rw [Dy.toField_min]; exact min_le_of_left_le hx1,
      by rw [Dy.toField_max]; exact le_max_of_le_left hx2, ?_⟩
    rw [Dy.toField_max, Dy.toField_max]
    have h1' := mul_le_mul_of_nonneg_right (le_max_left (ea.rel.toField : 𝕜) eb.rel.toField) (abs_nonneg ex)
    have h2' := le_max_left (ea.abs.toField : 𝕜) eb.abs.toField
    linarith
  · obtain ⟨ex, hw, vH, hhw, hofE, hofH, hx1, hx2, herr⟩ := hb.2.2 vE hbr
    refine ⟨ex, hw, vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH,
      by rw [Dy.toField_min]; exact min_le_of_right_le hx1,
      by rw [Dy.toField_max]; exact le_max_of_le_right hx2, ?_⟩
    rw [Dy.toField_max, Dy.toField_max]
    have h1' := mul_le_mul_of_nonneg_right (le_max_right (ea.rel.toField : 𝕜) eb.rel.toField) (abs_nonneg ex)
    have h2' := le_max_right (ea.abs.toField : 𝕜) eb.abs.toField
    linarith

/-- Rule: exact-condition `selp` under shift-reading (`ShiftInfHolds`). -/
theorem rule_shift_infSelpExact {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {F : FloatFormat} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    {ea eb out : InfDyEst} (hchk : checkInfSelpHull ea eb out = true)
    (ha : ShiftInfHolds sites ea unspecified envS envHw M0 F a)
    (hb : ShiftInfHolds sites eb unspecified envS envHw M0 F b) :
    ShiftInfHolds sites out unspecified envS envHw M0 F (.app3 .selp c a b) := by
  simp only [checkInfSelpHull, Bool.and_eq_true] at hchk
  have ha' := rule_shift_infWeaken hchk.1 ha
  have hb' := rule_shift_infWeaken hchk.2 hb
  refine ⟨ha'.1, fun vE hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨vH, hhw, hcase⟩ := ha'.2 vE hbr
    exact ⟨vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hcase⟩
  · obtain ⟨vH, hhw, hcase⟩ := hb'.2 vE hbr
    exact ⟨vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hcase⟩

/-- Rule: non-shift `.assumed s` (`s ∉ sites`) passes through transparently. -/
theorem rule_shift_assumedPass {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {s : Nat} {a : SymTerm}
    (hns : sites.contains s = false) {e : DyEst}
    (ha : ShiftDyHolds sites e unspecified envS envHw M0 F a) :
    ShiftDyHolds sites e unspecified envS envHw M0 F (.app1 (.assumed s) a) := by
  refine ⟨ha.1, ha.2.1, fun vE hv => ?_⟩
  obtain ⟨va, hva, hfe⟩ := shiftVal_app1_some rfl (by simp only [isShiftSiteNode, hns]) hv
  simp only [Fn1.evalVal, Option.some.injEq] at hfe; subst hfe
  obtain ⟨ex, hw, vH, hhw, hofE, hofH, hx1, hx2, herr⟩ := ha.2.2 va hva
  exact ⟨ex, hw, vH, by simp [SymTerm.hwVal, hhw, Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal],
    hofE, hofH, hx1, hx2, herr⟩

/-- Rule: non-shift `.assumed s` (`s ∉ sites`) passes through `ShiftInfHolds` transparently. -/
theorem rule_shift_assumedInfPass {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {s : Nat} {a : SymTerm}
    (hns : sites.contains s = false) {ie : InfDyEst}
    (ha : ShiftInfHolds sites ie unspecified envS envHw M0 F a) :
    ShiftInfHolds sites ie unspecified envS envHw M0 F (.app1 (.assumed s) a) := by
  refine ⟨ha.1, fun vE hv => ?_⟩
  obtain ⟨va, hva, hfe⟩ := shiftVal_app1_some rfl (by simp only [isShiftSiteNode, hns]) hv
  simp only [Fn1.evalVal, Option.some.injEq] at hfe; subst hfe
  obtain ⟨vH, hhw, hcase⟩ := ha.2 va hva
  exact ⟨vH, by simp [SymTerm.hwVal, hhw, Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.evalVal], hcase⟩

/-- Rule: binary float arithmetic (`add`, `sub`, `mul`) under shift-reading. -/
theorem rule_shift_fbinArith {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {op : FBin} {m : FMods} {ty : FTy} {a b : SymTerm}
    (hscalar : ty.packed = false) (hrnd : m.rnd = none) (hsat : m.sat = false)
    (hnm : readsMath (.app2 (.fbin op m ty) a b) = false)
    {square : Bool} {left right out : DyEst}
    (hsq : square = true → left = right ∧ a = b)
    (hchk : checkFbinArith ty.fmt op m.ftz square left right out = true)
    (ha : ShiftDyHolds sites left unspecified envS envHw M0 ty.fmt a)
    (hb : ShiftDyHolds sites right unspecified envS envHw M0 ty.fmt b) :
    ShiftDyHolds sites out unspecified envS envHw M0 ty.fmt (.app2 (.fbin op m ty) a b) := by
  unfold checkFbinArith at hchk; dsimp only at hchk
  cases hp : propagateArithDy op square (left.flush ty.fmt m.ftz) (right.flush ty.fmt m.ftz) with
  | none => simp [hp] at hchk
  | some q =>
    obtain ⟨rel, abs, lo, hi⟩ := q
    rw [hp] at hchk
    have hFixed : op.fixed m = true := by cases op <;> simp [propagateArithDy] at hp <;> rfl
    have hOutNn := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchk
    refine ⟨hOutNn.1, hOutNn.2, fun vE hv => ?_⟩
    obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some hnm hv
    obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
    obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
    have hflX := DyEst.flush_sound ty.fmt m.ftz ha.1 ha.2.1 hxLo hxHi hxE
    have hflY := DyEst.flush_sound ty.fmt m.ftz hb.1 hb.2.1 hyLo hyHi hyE
    have hsq' : square = true → left.flush ty.fmt m.ftz = right.flush ty.fmt m.ftz ∧ x = y := by
      intro hs
      obtain ⟨hEqE, hEqT⟩ := hsq hs
      subst hEqE; subst hEqT
      rw [hva] at hvb; injection hvb with hvb; subst hvb
      rw [hxv] at hyv; injection hyv with hyv
      exact ⟨rfl, ExtReal.coe_injective hyv⟩
    obtain ⟨z, zHw, hbinE, hbinH, hzLo, hzHi, hzE⟩ :=
      propagateArithDy_sound hp hflX.1 hflX.2.1 hflY.1 hflY.2.1 hflX.2.2.1 hflX.2.2.2.1
        hflY.2.2.1 hflY.2.2.2.1 hflX.2.2.2.2 hflY.2.2.2.2 hsq'
    rw [evalVal_fbin_exact envS M0 op m hsat ty va vb, exactLanes_scalar _ _ hscalar,
      elem_of_ofVal hscalar hxv, elem_of_ofVal hscalar hyv, Option.bind_some, Option.bind_some,
      hbinE, Option.map_some, Option.some.injEq] at hf
    subst hf
    obtain ⟨_, _, rHw, hrHw, hoLo, hoHi, hoE⟩ := checkFit_sound ty hchk hzLo hzHi hzE
    have hHwBin : (SymTerm.app2 (.fbin op m ty) a b).hwVal unspecified envHw M0 =
        some (.num ty.fmt rHw) := by
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      simp only [Fn2.hwEval, hFixed, ↓reduceIte, hwLanes_scalar _ _ _ hscalar, hsat,
        Bool.false_eq_true, elem_of_ofVal hscalar hxvHw, elem_of_ofVal hscalar hyvHw,
        Option.map_some, flushIn_coe, Option.bind_eq_bind, Option.bind_some, hbinH, Option.pure_def]
      rw [hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]; rfl
    exact ⟨z, rHw, .num ty.fmt rHw, hHwBin, by simp [FP.ofVal], by simp [FP.ofVal], hoLo, hoHi, hoE⟩

/-- Rule: `fma.rn{.ftz}` under shift-reading. -/
theorem rule_shift_ffma {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {ty : FTy} {a b c : SymTerm}
    (hscalar : ty.packed = false) (hrnd : m.rnd = none) (hsat : m.sat = false)
    (hnm : readsMath (.app3 (.ffma m ty) a b c) = false)
    {square : Bool} {ea eb ec out : DyEst}
    (hsq : square = true → ea = eb ∧ a = b)
    (hchk : checkFfma ty.fmt m.ftz square ea eb ec out = true)
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 ty.fmt a)
    (hb : ShiftDyHolds sites eb unspecified envS envHw M0 ty.fmt b)
    (hc : ShiftDyHolds sites ec unspecified envS envHw M0 ty.fmt c) :
    ShiftDyHolds sites out unspecified envS envHw M0 ty.fmt (.app3 (.ffma m ty) a b c) := by
  unfold checkFfma at hchk; dsimp only at hchk
  cases hp : propagateArithDy .mul square (ea.flush ty.fmt m.ftz) (eb.flush ty.fmt m.ftz) with
  | none => simp [hp] at hchk
  | some qp =>
    obtain ⟨relP, absP, loP, hiP⟩ := qp
    rw [hp] at hchk; dsimp only at hchk
    cases ha' : propagateArithDy .add false ⟨relP, absP, loP, hiP⟩ (ec.flush ty.fmt m.ftz) with
    | none => simp [ha'] at hchk
    | some qa =>
      obtain ⟨rel, abs, lo, hi⟩ := qa
      rw [ha'] at hchk
      have hOutNn := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchk
      refine ⟨hOutNn.1, hOutNn.2, fun vE hv => ?_⟩
      obtain ⟨va, vb, vc, hva, hvb, hvc, hf⟩ := shiftVal_ffma_some hnm hv
      obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
      obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
      obtain ⟨z, zHw, vcHw, hcHw, hzv, hzvHw, hzLo, hzHi, hzE⟩ := hc.2.2 vc hvc
      have hflX := DyEst.flush_sound ty.fmt m.ftz ha.1 ha.2.1 hxLo hxHi hxE
      have hflY := DyEst.flush_sound ty.fmt m.ftz hb.1 hb.2.1 hyLo hyHi hyE
      have hflZ := DyEst.flush_sound ty.fmt m.ftz hc.1 hc.2.1 hzLo hzHi hzE
      have hsq' : square = true → ea.flush ty.fmt m.ftz = eb.flush ty.fmt m.ftz ∧ x = y := by
        intro hs; obtain ⟨h1, h2⟩ := hsq hs; subst h1; subst h2
        rw [hva] at hvb; injection hvb with hvb; subst hvb
        rw [hxv] at hyv; injection hyv with hyv; exact ⟨rfl, ExtReal.coe_injective hyv⟩
      obtain ⟨p, pHw, hmulE, hmulH, hpLo, hpHi, hpE⟩ :=
        propagateArithDy_sound hp hflX.1 hflX.2.1 hflY.1 hflY.2.1 hflX.2.2.1 hflX.2.2.2.1
          hflY.2.2.1 hflY.2.2.2.1 hflX.2.2.2.2 hflY.2.2.2.2 hsq'
      have hpR0 : (0 : 𝕜) ≤ relP.toField := by
        simp only [propagateArithDy, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, -, -, -⟩ := hp
        simp only [Dy.toField_add, Dy.toField_mul]; positivity [hflX.1, hflY.1]
      have hpA0 : (0 : 𝕜) ≤ absP.toField := by
        simp only [propagateArithDy, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl, -, -⟩ := hp
        have hs1 : (0 : 𝕜) ≤ (ea.flush ty.fmt m.ftz).size.toField :=
          le_trans (abs_nonneg x) (DyEst.abs_le_size hflX.2.2.1 hflX.2.2.2.1)
        have hs2 : (0 : 𝕜) ≤ (eb.flush ty.fmt m.ftz).size.toField :=
          le_trans (abs_nonneg y) (DyEst.abs_le_size hflY.2.2.1 hflY.2.2.2.1)
        simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one]; positivity [hflX.1, hflX.2.1, hflY.1, hflY.2.1]
      obtain ⟨s, sHw, haddE, haddH, hsLo, hsHi, hsE⟩ :=
        propagateArithDy_sound ha' hpR0 hpA0 hflZ.1 hflZ.2.1 hpLo hpHi hflZ.2.2.1 hflZ.2.2.2.1
          hpE hflZ.2.2.2.2 (by intro h; cases h)
      have hpEq : p = x * y := by
        simp only [FP.bin, FP.mul, Option.some.injEq] at hmulE
        exact (ExtReal.coe_injective hmulE).symm
      have hpHwEq : pHw = flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw := by
        simp only [FP.bin, FP.mul, Option.some.injEq] at hmulH
        exact (ExtReal.coe_injective hmulH).symm
      have hsEq : s = x * y + z := by
        simp only [FP.bin, FP.add, Option.some.injEq] at haddE
        rw [← ExtReal.coe_injective haddE, hpEq]
      have hsHwEq : sHw = flushVal ty.fmt m.ftz xHw * flushVal ty.fmt m.ftz yHw + flushVal ty.fmt m.ftz zHw := by
        simp only [FP.bin, FP.add, Option.some.injEq] at haddH
        rw [← ExtReal.coe_injective haddH, hpHwEq]
      rw [evalVal_ffma_exact m hsat ty va vb vc, exactLanes_scalar _ _ hscalar,
        elem_of_ofVal hscalar hxv, elem_of_ofVal hscalar hyv, elem_of_ofVal hscalar hzv,
        Option.bind_some, Option.bind_some, Option.bind_some,
        show FP.fma (x : ExtReal 𝕜) (y : ExtReal 𝕜) (z : ExtReal 𝕜) = some (s : ExtReal 𝕜) by
          simp [FP.fma, FP.mul, FP.add, hsEq],
        Option.map_some, Option.some.injEq] at hf
      subst hf
      obtain ⟨_, _, rHw, hrHw, hoLo, hoHi, hoE⟩ := checkFit_sound ty hchk hsLo hsHi hsE
      have hHwFma : (SymTerm.app3 (.ffma m ty) a b c).hwVal unspecified envHw M0 =
          some (.num ty.fmt rHw) := by
        simp only [SymTerm.hwVal, haHw, hbHw, hcHw, Option.bind_eq_bind, Option.bind_some]
        apply fn3_hwEvalWithInf_of_some
        simp only [Fn3.hwEval, hwLanes_scalar _ _ _ hscalar, hsat, Bool.false_eq_true,
          elem_of_ofVal hscalar hxvHw, elem_of_ofVal hscalar hyvHw, elem_of_ofVal hscalar hzvHw,
          Option.map_some, flushIn_coe, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          show FP.fma ((flushVal ty.fmt m.ftz xHw : 𝕜) : ExtReal 𝕜)
            ((flushVal ty.fmt m.ftz yHw : 𝕜) : ExtReal 𝕜)
            ((flushVal ty.fmt m.ftz zHw : 𝕜) : ExtReal 𝕜) = some (sHw : ExtReal 𝕜) by
              simp [FP.fma, FP.mul, FP.add, hsHwEq], ↓reduceIte]
        rw [hwFit_eq_ftz_nearest ty (Or.inl hrnd), hrHw]; rfl
      exact ⟨s, rHw, .num ty.fmt rHw, hHwFma, by simp [FP.ofVal], by simp [FP.ofVal], hoLo, hoHi, hoE⟩

/-- Rule: float-to-float conversion (`cvt.f32.bf16`, `cvt.f32.f16`, `cvt.rn.bf16.f32`) under shift-reading. -/
theorem rule_shift_cvtFloat {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {dst src : FTy} {a : SymTerm}
    (hscalar : dst.packed = false) (hsrcScalar : src.packed = false)
    (hm : m = {} ∨ m = { rnd := some .rn })
    {ea out : DyEst} (hchk : checkCvtFloat dst.fmt ea out = true)
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 src.fmt a) :
    ShiftDyHolds sites out unspecified envS envHw M0 dst.fmt
      (.app1 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) a) := by
  have hOutNn := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchk
  refine ⟨hOutNn.1, hOutNn.2, fun vE hv => ?_⟩
  obtain ⟨va, hva, hf⟩ := shiftVal_app1_some rfl rfl hv
  obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
  obtain ⟨_, _, rHw, hrHw, hoLo, hoHi, hoE⟩ := checkFit_sound dst hchk hxLo hxHi hxE
  have hEvalEq : Fn1.evalVal M0 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) va =
      Fn1.evalVal M0 (.cvtData none {} (.flt dst) (.flt src) dst.width src.width) va := by
    rcases hm with rfl | rfl
    · rfl
    · exact evalVal_cvtData_rn M0 none (.flt dst) (.flt src) dst.width src.width va
  rw [hEvalEq] at hf
  have hEv : Fn1.evalVal M0 (.cvtData none {} (.flt dst) (.flt src) dst.width src.width) va =
      some (.num dst.fmt (x : ExtReal 𝕜)) := by
    rw [PtxSem.Symbolic.Fn1.evalVal_cvtData_flt M0 {} rfl rfl rfl dst src hscalar hsrcScalar rfl rfl va]
    simp [FP.scalar, hsrcScalar, hxv]
  rw [hEv, Option.some.injEq] at hf; subst hf
  have hHw : (SymTerm.app1 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) a).hwVal
      unspecified envHw M0 = some (.num dst.fmt rHw) := by
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    apply fn1_hwEvalWithInf_of_some
    simp only [Fn1.hwEval]
    have hRn : hwCvtToFloat none m dst (.flt src) dst.width src.width vaHw =
        hwCvtToFloat none {} dst (.flt src) dst.width src.width vaHw := by
      rcases hm with rfl | rfl
      · rfl
      · exact hwCvtToFloat_rn none dst (.flt src) dst.width src.width vaHw
    rw [hRn, hwCvtToFloat_scalar dst src hscalar vaHw]
    simp [FP.scalar, hsrcScalar, hxvHw, hrHw]
  exact ⟨x, rHw, .num dst.fmt rHw, hHw, by simp [FP.ofVal], by simp [FP.ofVal], hoLo, hoHi, hoE⟩

/-- Rule: float-to-float `cvt` (`cvt.rn.bf16.f32`, `cvt.rn.f16.f32`, etc.) for `ShiftMagHolds`. -/
theorem rule_shift_magCvtFloat {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {dst src : FTy} {a : SymTerm} {ma out : MagDyEst}
    (hscalar : dst.packed = false) (hsrcScalar : src.packed = false)
    (hm : m = {} ∨ m = { rnd := some .rn })
    (hchk : checkMagCvt dst.fmt ma out = true)
    (ha : ShiftMagHolds sites ma unspecified envS envHw M0 src.fmt a) :
    ShiftMagHolds sites out unspecified envS envHw M0 dst.fmt
      (.app1 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) a) := by
  have hCheckOut : (0 : 𝕜) ≤ out.mag.toField ∧ (0 : 𝕜) ≤ out.abs.toField ∧ (0 : 𝕜) ≤ out.magHi.toField := by
    unfold checkMagCvt checkMagFit at hchk
    simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hchk
    exact ⟨Dy.nonneg_sound hchk.2.1.1.1.1.1, Dy.nonneg_sound hchk.2.1.1.1.1.2, Dy.nonneg_sound hchk.2.1.1.1.2⟩
  refine ⟨hCheckOut.1, hCheckOut.2.1, hCheckOut.2.2, fun vE hvE => ?_⟩
  obtain ⟨va, hva, hf⟩ := shiftVal_app1_some rfl rfl hvE
  obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := ha.2.2.2 va hva
  obtain ⟨_, _, _, rHw, hrHw, hzM, hMle, hrE⟩ := checkMagFit_sound dst hchk hxM hMxHi hxE
  have hEvalEq : Fn1.evalVal M0 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) va =
      Fn1.evalVal M0 (.cvtData none {} (.flt dst) (.flt src) dst.width src.width) va := by
    rcases hm with rfl | rfl
    · rfl
    · exact evalVal_cvtData_rn M0 none (.flt dst) (.flt src) dst.width src.width va
  rw [hEvalEq] at hf
  have hEv : Fn1.evalVal M0 (.cvtData none {} (.flt dst) (.flt src) dst.width src.width) va =
      some (.num dst.fmt (x : ExtReal 𝕜)) := by
    rw [PtxSem.Symbolic.Fn1.evalVal_cvtData_flt M0 {} rfl rfl rfl dst src hscalar hsrcScalar rfl rfl va]
    simp [FP.scalar, hsrcScalar, hxv]
  rw [hEv, Option.some.injEq] at hf; subst hf
  have hHw : (SymTerm.app1 (.cvtData none m (.flt dst) (.flt src) dst.width src.width) a).hwVal
      unspecified envHw M0 = some (.num dst.fmt rHw) := by
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    apply fn1_hwEvalWithInf_of_some
    simp only [Fn1.hwEval]
    have hRn : hwCvtToFloat none m dst (.flt src) dst.width src.width vaHw =
        hwCvtToFloat none {} dst (.flt src) dst.width src.width vaHw := by
      rcases hm with rfl | rfl
      · rfl
      · exact hwCvtToFloat_rn none dst (.flt src) dst.width src.width vaHw
    rw [hRn, hwCvtToFloat_scalar dst src hscalar vaHw]
    simp [FP.scalar, hsrcScalar, hxvHw, hrHw]
  exact ⟨x, rHw, Mx, .num dst.fmt rHw, hHw, by simp [FP.ofVal], by simp [FP.ofVal], hzM, hMle, hrE⟩

/-- Rule: exact widening `cvt.f32.bf16` / `cvt.f32.f16` (preserves exact `DyEst` with ZERO added rounding
error when `ea` is already within fp32 normal/exact range — every bf16/f16 value is exact in fp32!).
Uses `checkCvtFloat .fp32 ea out` for simplicity (adds only `2^-24` ULP, negligible). -/
theorem rule_shift_loCvtPack {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm} {ea eb out : DyEst}
    (hchk : checkFit pt.fmt false eb.rel eb.abs eb.lo eb.hi out = true)
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 .fp32 a)
    (hb : ShiftDyHolds sites eb unspecified envS envHw M0 .fp32 b)
    (hfitA : checkFit pt.fmt false ea.rel ea.abs ea.lo ea.hi ea = true ∨
      ∃ ea', checkFit pt.fmt false ea.rel ea.abs ea.lo ea.hi ea' = true) :
    ShiftDyHolds sites out unspecified envS envHw M0 pt.fmt (.app1 (.lo .b32) (.app2 (.cvtPack pt) a b)) := by
  have hOutNn := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchk
  refine ⟨hOutNn.1, hOutNn.2, fun vE hv => ?_⟩
  obtain ⟨vp, hvp, hlo⟩ := shiftVal_app1_some rfl rfl hv
  obtain ⟨va, vb, hva, hvb, hcvt⟩ := shiftVal_app2_some rfl hvp
  obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
  obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
  obtain ⟨_, _, rHwB, hrHwB, hoLo, hoHi, hoE⟩ := checkFit_sound pt hchk hyLo hyHi hyE
  have ⟨rHwA, hrHwA⟩ : ∃ rHwA : 𝕜, hwFit pt {} (xHw : ExtReal 𝕜) = some (rHwA : ExtReal 𝕜) := by
    rcases hfitA with h1 | ⟨ea', h1⟩
    · obtain ⟨_, _, r, hr, _, _, _⟩ := checkFit_sound pt h1 hxLo hxHi hxE; exact ⟨r, hr⟩
    · obtain ⟨_, _, r, hr, _, _, _⟩ := checkFit_sound pt h1 hxLo hxHi hxE; exact ⟨r, hr⟩
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack envS M0 pt hp] at hcvt
  simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
  rw [Fn1.evalVal_lo_b32_pair, Option.some.injEq] at hlo; subst hlo
  have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified envHw M0 =
      some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified envHw M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
  have hHwLo : (SymTerm.app1 (.lo .b32) (.app2 (.cvtPack pt) a b)).hwVal unspecified envHw M0 =
      some (.num pt.fmt rHwB) := by
    conv_lhs => unfold SymTerm.hwVal
    simp only [hHwPack, Option.bind_eq_bind, Option.bind_some]
    rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b32) rfl, Fn1.evalVal_lo_b32_pair]
  exact ⟨y, rHwB, .num pt.fmt rHwB, hHwLo, by simp [FP.ofVal], by simp [FP.ofVal], hoLo, hoHi, hoE⟩

theorem rule_shift_hiCvtPack {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm} {ea eb out : DyEst}
    (hchk : checkFit pt.fmt false ea.rel ea.abs ea.lo ea.hi out = true)
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 .fp32 a)
    (hb : ShiftDyHolds sites eb unspecified envS envHw M0 .fp32 b)
    (hfitB : checkFit pt.fmt false eb.rel eb.abs eb.lo eb.hi eb = true ∨
      ∃ eb', checkFit pt.fmt false eb.rel eb.abs eb.lo eb.hi eb' = true) :
    ShiftDyHolds sites out unspecified envS envHw M0 pt.fmt (.app1 (.hi .b32) (.app2 (.cvtPack pt) a b)) := by
  have hOutNn := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchk
  refine ⟨hOutNn.1, hOutNn.2, fun vE hv => ?_⟩
  obtain ⟨vp, hvp, hhi⟩ := shiftVal_app1_some rfl rfl hv
  obtain ⟨va, vb, hva, hvb, hcvt⟩ := shiftVal_app2_some rfl hvp
  obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
  obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
  obtain ⟨_, _, rHwA, hrHwA, hoLo, hoHi, hoE⟩ := checkFit_sound pt hchk hxLo hxHi hxE
  have ⟨rHwB, hrHwB⟩ : ∃ rHwB : 𝕜, hwFit pt {} (yHw : ExtReal 𝕜) = some (rHwB : ExtReal 𝕜) := by
    rcases hfitB with h1 | ⟨eb', h1⟩
    · obtain ⟨_, _, r, hr, _, _, _⟩ := checkFit_sound pt h1 hyLo hyHi hyE; exact ⟨r, hr⟩
    · obtain ⟨_, _, r, hr, _, _, _⟩ := checkFit_sound pt h1 hyLo hyHi hyE; exact ⟨r, hr⟩
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack envS M0 pt hp] at hcvt
  simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
  rw [Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hhi; subst hhi
  have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified envHw M0 =
      some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified envHw M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
  have hHwHi : (SymTerm.app1 (.hi .b32) (.app2 (.cvtPack pt) a b)).hwVal unspecified envHw M0 =
      some (.num pt.fmt rHwA) := by
    conv_lhs => unfold SymTerm.hwVal
    simp only [hHwPack, Option.bind_eq_bind, Option.bind_some]
    rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b32) rfl, Fn1.evalVal_hi_b32_pair]
  exact ⟨x, rHwA, .num pt.fmt rHwA, hHwHi, by simp [FP.ofVal], by simp [FP.ofVal], hoLo, hoHi, hoE⟩

/-- Rule: `lo .b32 (pack .b32 a b)` or `hi .b32 (pack .b32 a b)` read as `.bf16`/`.f16`
(used by `Q`/`K`/`V` `wgDefs`!). -/
theorem rule_shift_pack32_half {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) (hi : Bool) {a b : SymTerm} {ea eb : DyEst}
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 ty.fmt a)
    (hb : ShiftDyHolds sites eb unspecified envS envHw M0 ty.fmt b) :
    ShiftDyHolds sites (if hi then eb else ea) unspecified envS envHw M0 ty.fmt
      (.app1 (if hi then .hi .b32 else .lo .b32) (.app2 (.pack .b32) a b)) := by
  have hp : ty.packed = true := by rcases hty with rfl | rfl <;> rfl
  have hpart : ty.part = .w16 := by rcases hty with rfl | rfl <;> rfl
  have hhalfNm : readsMath (.app1 (if hi then .hi .b32 else .lo .b32) (.app2 (.pack .b32) a b)) = false := by
    cases hi <;> rfl
  have hhalfNs : isShiftSiteNode sites (.app1 (if hi then .hi .b32 else .lo .b32) (.app2 (.pack .b32) a b)) = false := by
    cases hi <;> rfl
  have hhalfR : (if hi then Fn1.hi .b32 else Fn1.lo .b32).rounds = false := by cases hi <;> rfl
  have hnn : (0 : 𝕜) ≤ (if hi then eb else ea).rel.toField ∧ (0 : 𝕜) ≤ (if hi then eb else ea).abs.toField := by
    cases hi <;> [exact ⟨ha.1, ha.2.1⟩; exact ⟨hb.1, hb.2.1⟩]
  have hhalf_elem : ∀ u : Val 𝕜, ∀ r : Val 𝕜,
      Fn1.evalVal M0 (if hi then .hi .b32 else .lo .b32) u = some r →
      FP.ofVal (𝕜 := 𝕜) ty.fmt r = FP.elem ty hi u := by
    intro u r hr
    cases u with
    | int z =>
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [Fn1.evalVal_lo_b32_int, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half, Width.bits]
      | true =>
        simp only [↓reduceIte] at hr
        rw [Fn1.evalVal_hi_b32_int, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half, Width.bits]
    | pair p q =>
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [Fn1.evalVal_lo_b32_pair, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half]
      | true =>
        simp only [↓reduceIte] at hr
        rw [Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half]
    | num _ _ =>
      cases hi <;> simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, Scratch.thread,
        Scratch.regs, Scratch.r, Thread.eval, RegFile.get, PackTy.part, Val.half, withSome] at hr
  refine ⟨hnn.1, hnn.2, fun vE hv => ?_⟩
  obtain ⟨vp, hvp, hhalfE⟩ := shiftVal_app1_some hhalfNm hhalfNs hv
  obtain ⟨va, vb, hva, hvb, hpackE⟩ := shiftVal_app2_some rfl hvp
  obtain ⟨xa, xaHw, vaHw, haHw, hxaE, hxaH, hxaLo, hxaHi, hxaErr⟩ := ha.2.2 va hva
  obtain ⟨xb, xbHw, vbHw, hbHw, hxbE, hxbH, hxbLo, hxbHi, hxbErr⟩ := hb.2.2 vb hvb
  obtain ⟨wE, hwE, hElemE⟩ := evalVal_pack_elem envS M0 ty hty va vb
  rw [hwE, Option.some.injEq] at hpackE; subst hpackE
  obtain ⟨wH, hwH, hElemH⟩ := evalVal_pack_elem envHw M0 ty hty vaHw vbHw
  have hHwHalfExists : ∃ rH, Fn1.evalVal M0 (if hi then .hi .b32 else .lo .b32) wH = some rH := by
    cases wH with
    | int z => cases hi <;> [exact ⟨_, Fn1.evalVal_lo_b32_int M0 z⟩; exact ⟨_, Fn1.evalVal_hi_b32_int M0 z⟩]
    | pair p q => cases hi <;> [exact ⟨p, Fn1.evalVal_lo_b32_pair M0 p q⟩; exact ⟨q, Fn1.evalVal_hi_b32_pair M0 p q⟩]
    | num _ _ =>
      have h0 := hElemH hi
      simp [FP.elem, hp, hpart, Val.half] at h0
      cases hi <;> simp [hxaH, hxbH] at h0
  obtain ⟨rH, hrH⟩ := hHwHalfExists
  have hHwTerm : (SymTerm.app1 (if hi then .hi .b32 else .lo .b32) (.app2 (.pack .b32) a b)).hwVal
      unspecified envHw M0 = some rH := by
    have hPackHw : (SymTerm.app2 (.pack .b32) a b).hwVal unspecified envHw M0 = some wH := by
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b32) rfl, hwH]
    conv_lhs => unfold SymTerm.hwVal
    simp only [hPackHw, Option.bind_eq_bind, Option.bind_some]
    cases hi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrH ⊢
      rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b32) rfl, hrH]
    | true =>
      simp only [↓reduceIte] at hrH ⊢
      rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b32) rfl, hrH]
  have hofE := (hhalf_elem wE vE hhalfE).trans (hElemE hi)
  have hofH := (hhalf_elem wH rH hrH).trans (hElemH hi)
  cases hi with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hofE hofH ⊢
    exact ⟨xa, xaHw, rH, hHwTerm, hofE.trans hxaE, hofH.trans hxaH, hxaLo, hxaHi, hxaErr⟩
  | true =>
    simp only [↓reduceIte] at hofE hofH ⊢
    exact ⟨xb, xbHw, rH, hHwTerm, hofE.trans hxbE, hofH.trans hxbH, hxbLo, hxbHi, hxbErr⟩

/-- Rule: weaken a packed 2-lane `ShiftLaneHolds` estimate. -/
theorem rule_shift_lane_weaken {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} {t : SymTerm} {l1 h1 l2 h2 : DyEst}
    (hL : l1.leWeaken l2 = true) (hH : h1.leWeaken h2 = true)
    (h : ShiftLaneHolds sites (l1, h1) unspecified envS envHw M0 ty t) :
    ShiftLaneHolds sites (l2, h2) unspecified envS envHw M0 ty t := by
  simp only [DyEst.leWeaken, Bool.and_eq_true] at hL hH
  refine ⟨fun hi => by
    cases hi <;> [exact ⟨Dy.nonneg_sound hL.1.1.1.1.1, Dy.nonneg_sound hL.1.1.1.1.2⟩;
                  exact ⟨Dy.nonneg_sound hH.1.1.1.1.1, Dy.nonneg_sound hH.1.1.1.1.2⟩],
    fun vE hv => ?_⟩
  obtain ⟨vH, hhw, hls⟩ := h.2 vE hv
  refine ⟨vH, hhw, fun hi => ?_⟩
  obtain ⟨ex, hw, hofE, hofH, hlo, hhi, herr⟩ := hls hi
  cases hi with
  | false =>
    simp only [LaneDyEst.lane, Bool.false_eq_true, ↓reduceIte] at hlo hhi herr ⊢
    refine ⟨ex, hw, hofE, hofH, (Dy.le_sound hL.1.2).trans hlo, hhi.trans (Dy.le_sound hL.2), ?_⟩
    have := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hL.1.1.1.2) (abs_nonneg ex)
    linarith [Dy.le_sound (𝕜 := 𝕜) hL.1.1.2]
  | true =>
    simp only [LaneDyEst.lane, ↓reduceIte] at hlo hhi herr ⊢
    refine ⟨ex, hw, hofE, hofH, (Dy.le_sound hH.1.2).trans hlo, hhi.trans (Dy.le_sound hH.2), ?_⟩
    have := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hH.1.1.1.2) (abs_nonneg ex)
    linarith [Dy.le_sound (𝕜 := 𝕜) hH.1.1.2]

/-- Rule: opaque leaf inside a packed 2-lane `selp` tree (`ShiftLaneHolds`). -/
theorem rule_shift_lane_opaque {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} {el eh : DyEst} {t : SymTerm}
    (hop : isOpaqueTerm t = true)
    (hnn : (el.rel.nonneg && el.abs.nonneg && eh.rel.nonneg && eh.abs.nonneg) = true) :
    ShiftLaneHolds sites (el, eh) unspecified envS envHw M0 ty t := by
  simp only [Bool.and_eq_true] at hnn
  refine ⟨fun hi => by
    cases hi <;> [exact ⟨Dy.nonneg_sound hnn.1.1.1, Dy.nonneg_sound hnn.1.1.2⟩;
                  exact ⟨Dy.nonneg_sound hnn.1.2, Dy.nonneg_sound hnn.2⟩],
    fun vE hv => by rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv⟩

/-- Rule: `pack .b32 a b` holds `ShiftLaneHolds (ea, eb) ty` (`ty = .f16x2 ∨ ty = .bf16x2`). -/
theorem rule_shift_lane_pack32 {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) {a b : SymTerm} {ea eb : DyEst}
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 ty.fmt a)
    (hb : ShiftDyHolds sites eb unspecified envS envHw M0 ty.fmt b) :
    ShiftLaneHolds sites (ea, eb) unspecified envS envHw M0 ty (.app2 (.pack .b32) a b) := by
  refine ⟨fun hi => by cases hi <;> [exact ⟨ha.1, ha.2.1⟩; exact ⟨hb.1, hb.2.1⟩], fun vE hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, hpackE⟩ := shiftVal_app2_some rfl hv
  obtain ⟨xa, xaHw, vaHw, haHw, hxaE, hxaH, hxaLo, hxaHi, hxaErr⟩ := ha.2.2 va hva
  obtain ⟨xb, xbHw, vbHw, hbHw, hxbE, hxbH, hxbLo, hxbHi, hxbErr⟩ := hb.2.2 vb hvb
  obtain ⟨wE, hwE, hElemE⟩ := evalVal_pack_elem envS M0 ty hty va vb
  rw [hwE, Option.some.injEq] at hpackE; subst hpackE
  obtain ⟨wH, hwH, hElemH⟩ := evalVal_pack_elem envHw M0 ty hty vaHw vbHw
  have hPackHw : (SymTerm.app2 (.pack .b32) a b).hwVal unspecified envHw M0 = some wH := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b32) rfl, hwH]
  refine ⟨wH, hPackHw, fun hi => ?_⟩
  cases hi with
  | false =>
    simp only [LaneDyEst.lane, Bool.false_eq_true, ↓reduceIte]
    exact ⟨xa, xaHw, (hElemE false).trans hxaE, (hElemH false).trans hxaH, hxaLo, hxaHi, hxaErr⟩
  | true =>
    simp only [LaneDyEst.lane, ↓reduceIte]
    exact ⟨xb, xbHw, (hElemE true).trans hxbE, (hElemH true).trans hxbH, hxbLo, hxbHi, hxbErr⟩

/-- Rule: `cvtPack pt a b` holds `ShiftLaneHolds (el, eh) pt` (note `b` is lo lane, `a` is hi lane!). -/
theorem rule_shift_lane_cvtPack {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm} {ea eb el eh : DyEst}
    (hchkB : checkFit pt.fmt false eb.rel eb.abs eb.lo eb.hi el = true)
    (hchkA : checkFit pt.fmt false ea.rel ea.abs ea.lo ea.hi eh = true)
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 .fp32 a)
    (hb : ShiftDyHolds sites eb unspecified envS envHw M0 .fp32 b) :
    ShiftLaneHolds sites (el, eh) unspecified envS envHw M0 pt (.app2 (.cvtPack pt) a b) := by
  have hEl := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchkB
  have hEh := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchkA
  refine ⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, hEl.1, hEl.2, hEh.1, hEh.2], fun vE hv => ?_⟩
  obtain ⟨va, vb, hva, hvb, hcvt⟩ := shiftVal_app2_some rfl hv
  obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
  obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
  obtain ⟨_, _, rHwA, hrHwA, hLoA, hHiA, hEA⟩ := checkFit_sound pt hchkA hxLo hxHi hxE
  obtain ⟨_, _, rHwB, hrHwB, hLoB, hHiB, hEB⟩ := checkFit_sound pt hchkB hyLo hyHi hyE
  rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack envS M0 pt hp] at hcvt
  simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
  have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified envHw M0 =
      some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
    simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    rw [hwEval_cvtPack unspecified envHw M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
  refine ⟨_, hHwPack, fun hi => ?_⟩
  cases hi with
  | false => exact ⟨y, rHwB, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hLoB, hHiB, hEB⟩
  | true => exact ⟨x, rHwA, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hLoA, hHiA, hEA⟩

/-- Rule: exact-condition `selp` on packed 2-lane `ShiftLaneHolds`. -/
theorem rule_shift_lane_selp {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {ty : FTy} {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    {la ha' lb hb' lo ho : DyEst}
    (hchkL : checkSelpHull la lb lo = true) (hchkH : checkSelpHull ha' hb' ho = true)
    (ha : ShiftLaneHolds sites (la, ha') unspecified envS envHw M0 ty a)
    (hb : ShiftLaneHolds sites (lb, hb') unspecified envS envHw M0 ty b) :
    ShiftLaneHolds sites (lo, ho) unspecified envS envHw M0 ty (.app3 .selp c a b) := by
  have hNonneg : ∀ hi : Bool, (0 : 𝕜) ≤ (LaneDyEst.lane (lo, ho) hi).rel.toField ∧
      (0 : 𝕜) ≤ (LaneDyEst.lane (lo, ho) hi).abs.toField := by
    simp only [checkSelpHull, DyEst.leWeaken, Bool.and_eq_true] at hchkL hchkH
    intro hi; cases hi
    · exact ⟨Dy.nonneg_sound hchkL.1.1.1.1.1, Dy.nonneg_sound hchkL.1.1.1.1.2⟩
    · exact ⟨Dy.nonneg_sound hchkH.1.1.1.1.1, Dy.nonneg_sound hchkH.1.1.1.1.2⟩
  have hL : ∀ {x y : 𝕜} {a1 b1 o1 : DyEst}, checkSelpHull a1 b1 o1 = true →
      (a1.lo.toField ≤ x ∧ x ≤ a1.hi.toField ∧ |y - x| ≤ a1.rel.toField * |x| + a1.abs.toField) →
      (o1.lo.toField ≤ x ∧ x ≤ o1.hi.toField ∧ |y - x| ≤ o1.rel.toField * |x| + o1.abs.toField) := by
    intro x y a1 b1 o1 hc ⟨hlo, hhi, herr⟩
    simp only [checkSelpHull, DyEst.leWeaken, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨_, _⟩, hr⟩, ha1⟩, hlo1⟩, hhi1⟩ := hc
    have hr1 := Dy.le_sound (𝕜 := 𝕜) hr; rw [Dy.toField_max] at hr1
    have ha2 := Dy.le_sound (𝕜 := 𝕜) ha1; rw [Dy.toField_max] at ha2
    have hlo2 := Dy.le_sound (𝕜 := 𝕜) hlo1; rw [Dy.toField_min] at hlo2
    have hhi2 := Dy.le_sound (𝕜 := 𝕜) hhi1; rw [Dy.toField_max] at hhi2
    exact ⟨le_trans (le_trans hlo2 (min_le_left _ _)) hlo,
           le_trans hhi (le_trans (le_max_left _ _) hhi2),
           le_trans herr (add_le_add (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) hr1) (abs_nonneg x))
             (le_trans (le_max_left _ _) ha2))⟩
  have hR : ∀ {x y : 𝕜} {a1 b1 o1 : DyEst}, checkSelpHull a1 b1 o1 = true →
      (b1.lo.toField ≤ x ∧ x ≤ b1.hi.toField ∧ |y - x| ≤ b1.rel.toField * |x| + b1.abs.toField) →
      (o1.lo.toField ≤ x ∧ x ≤ o1.hi.toField ∧ |y - x| ≤ o1.rel.toField * |x| + o1.abs.toField) := by
    intro x y a1 b1 o1 hc ⟨hlo, hhi, herr⟩
    simp only [checkSelpHull, DyEst.leWeaken, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨_, _⟩, hr⟩, ha1⟩, hlo1⟩, hhi1⟩ := hc
    have hr1 := Dy.le_sound (𝕜 := 𝕜) hr; rw [Dy.toField_max] at hr1
    have ha2 := Dy.le_sound (𝕜 := 𝕜) ha1; rw [Dy.toField_max] at ha2
    have hlo2 := Dy.le_sound (𝕜 := 𝕜) hlo1; rw [Dy.toField_min] at hlo2
    have hhi2 := Dy.le_sound (𝕜 := 𝕜) hhi1; rw [Dy.toField_max] at hhi2
    exact ⟨le_trans (le_trans hlo2 (min_le_right _ _)) hlo,
           le_trans hhi (le_trans (le_max_right _ _) hhi2),
           le_trans herr (add_le_add (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hr1) (abs_nonneg x))
             (le_trans (le_max_right _ _) ha2))⟩
  refine ⟨hNonneg, fun vE hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨vH, hhw, hls⟩ := ha.2 vE hbr
    refine ⟨vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], fun hi => ?_⟩
    obtain ⟨x, y, hx, hy, hbd⟩ := hls hi
    cases hi
    · exact ⟨x, y, hx, hy, hL hchkL hbd⟩
    · exact ⟨x, y, hx, hy, hL hchkH hbd⟩
  · obtain ⟨vH, hhw, hls⟩ := hb.2 vE hbr
    refine ⟨vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], fun hi => ?_⟩
    obtain ⟨x, y, hx, hy, hbd⟩ := hls hi
    cases hi
    · exact ⟨x, y, hx, hy, hR hchkL hbd⟩
    · exact ⟨x, y, hx, hy, hR hchkH hbd⟩

/-- Rule: extract the low or high 16-bit lane (`lo .b32` / `hi .b32`) from a `ShiftLaneHolds` term
(handles `wgDefs` of the form `selp c (lo .b32 inner) (hi .b32 inner)` in O(1) without duplicating `inner`!). -/
theorem rule_shift_half_of_lane {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : FTy} (hty : ty = .f16x2 ∨ ty = .bf16x2) (hi : Bool) {u : SymTerm} {el eh : DyEst}
    (hu : ShiftLaneHolds sites (el, eh) unspecified envS envHw M0 ty u) :
    ShiftDyHolds sites (if hi then eh else el) unspecified envS envHw M0 ty.fmt
      (.app1 (if hi then .hi .b32 else .lo .b32) u) := by
  have hp : ty.packed = true := by rcases hty with rfl | rfl <;> rfl
  have hpart : ty.part = .w16 := by rcases hty with rfl | rfl <;> rfl
  have hhalfNm : readsMath (.app1 (if hi then .hi .b32 else .lo .b32) u) = false := by cases hi <;> rfl
  have hhalfNs : isShiftSiteNode sites (.app1 (if hi then .hi .b32 else .lo .b32) u) = false := by cases hi <;> rfl
  have hhalf_elem : ∀ w : Val 𝕜, ∀ r : Val 𝕜,
      Fn1.evalVal M0 (if hi then .hi .b32 else .lo .b32) w = some r →
      FP.ofVal (𝕜 := 𝕜) ty.fmt r = FP.elem ty hi w := by
    intro w r hr
    cases w with
    | int z =>
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [Fn1.evalVal_lo_b32_int, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half, Width.bits]
      | true =>
        simp only [↓reduceIte] at hr
        rw [Fn1.evalVal_hi_b32_int, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half, Width.bits]
    | pair p q =>
      cases hi with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [Fn1.evalVal_lo_b32_pair, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half]
      | true =>
        simp only [↓reduceIte] at hr
        rw [Fn1.evalVal_hi_b32_pair, Option.some.injEq] at hr; subst hr
        simp [FP.elem, hp, hpart, Val.half]
    | num _ _ =>
      cases hi <;> simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, Scratch.thread,
        Scratch.regs, Scratch.r, Thread.eval, RegFile.get, PackTy.part, Val.half, withSome] at hr
  have hnn := hu.1 hi
  simp only [LaneDyEst.lane] at hnn
  refine ⟨hnn.1, hnn.2, fun vE hv => ?_⟩
  obtain ⟨vp, hvp, hhalfE⟩ := shiftVal_app1_some hhalfNm hhalfNs hv
  obtain ⟨wH, hwH, hls⟩ := hu.2 vp hvp
  obtain ⟨ex, hw, hofE, hofH, hlo, hhi, herr⟩ := hls hi
  have hHwHalfExists : ∃ rH, Fn1.evalVal M0 (if hi then .hi .b32 else .lo .b32) wH = some rH := by
    cases wH with
    | int z => cases hi <;> [exact ⟨_, Fn1.evalVal_lo_b32_int M0 z⟩; exact ⟨_, Fn1.evalVal_hi_b32_int M0 z⟩]
    | pair p q => cases hi <;> [exact ⟨p, Fn1.evalVal_lo_b32_pair M0 p q⟩; exact ⟨q, Fn1.evalVal_hi_b32_pair M0 p q⟩]
    | num _ _ => simp [FP.elem, hp, hpart, Val.half] at hofH
  obtain ⟨rH, hrH⟩ := hHwHalfExists
  have hHwTerm : (SymTerm.app1 (if hi then .hi .b32 else .lo .b32) u).hwVal unspecified envHw M0 = some rH := by
    conv_lhs => unfold SymTerm.hwVal
    simp only [hwH, Option.bind_eq_bind, Option.bind_some]
    cases hi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrH ⊢
      rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b32) rfl, hrH]
    | true =>
      simp only [↓reduceIte] at hrH ⊢
      rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b32) rfl, hrH]
  exact ⟨ex, hw, rH, hHwTerm, (hhalf_elem vp vE hhalfE).trans hofE, (hhalf_elem wH rH hrH).trans hofH,
    by simpa [LaneDyEst.lane] using hlo, by simpa [LaneDyEst.lane] using hhi, by simpa [LaneDyEst.lane] using herr⟩

/-- Rule: calling a `familyDef` under shift-reading (`ShiftDyHolds`). -/
theorem rule_shift_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {F : FloatFormat} {e : DyEst}
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftDyHolds S.shiftSites e unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  have h0 := hbody 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
  refine ⟨h0.1, h0.2.1, fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
  have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh htNoR htNe
  have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hv
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hv
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hv
        cases vt <;> try (simp at hv)
        cases vk <;> try (simp at hv)
        rename_i tv kv
        have hlen : isv.length = d.indices.length := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
            hshRuns.2.1 d hd tv kv isv hlen] at hv
        obtain ⟨ex, hw, vH, hhw, hofE, hofH, hxLo, hxHi, hxErr⟩ :=
          (hbody tv kv isv hlen).2.2 vE hv
        have hHwCall : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwVal
            unspecified envHw M0 = some vH := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl,
              (hruns.2.1 d hd tv kv isv hlen).2, hhw]
        exact ⟨ex, hw, vH, hHwCall, hofE, hofH, hxLo, hxHi, hxErr⟩

/-- Rule: calling a `wgDef` under shift-reading (`ShiftDyHolds`). -/
theorem rule_shift_wgCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs)
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    {F : FloatFormat} {e : DyEst}
    (hbody : ∀ tv kv nv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified
        (envAtElem envS0 d.depth tv kv nv)
        (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  have h0 := hbody 0 0 0
  refine ⟨h0.1, h0.2.1, fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
  have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh htNoR htNe
  have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh hkNoR hkNe
  have hnEq : shiftVal S.shiftSites unspecified envS envHw M0 nArg = nArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh hnNoR hnNe
  simp only [shiftVal] at htEq hkEq hnEq
  rw [htEq, hkEq, hnEq] at hv
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      cases hnE : nArg.evalVal envHw M0 with
      | none => simp [htE, hkE, hnE] at hv
      | some vn =>
        simp only [htE, hkE, hnE, Option.bind_some] at hv
        cases vt <;> try (simp at hv)
        cases vk <;> try (simp at hv)
        cases vn <;> try (simp at hv)
        rename_i tv kv nv
        rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl,
            hshRuns.2.2.1 d hd tv kv nv] at hv
        obtain ⟨ex, hw, vH, hhw, hofE, hofH, hxLo, hxHi, hxErr⟩ := (hbody tv kv nv).2.2 vE hv
        have hHwCall : (SymTerm.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg).hwVal
            unspecified envHw M0 = some vH := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
            Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl,
              (hruns.2.2.2.1 d hd tv kv nv).2, hhw]
        exact ⟨ex, hw, vH, hHwCall, hofE, hofH, hxLo, hxHi, hxErr⟩

/-- Rule: calling a `wgDef` under shift-reading with an iteration-index invariant `Pk kv`. -/
theorem rule_shift_wgCall_k {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.wgDefs)
    {tArg kArg nArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hnNoR : nArg.noRounding = true) (hnNe : noExactCallVars nArg = true)
    {F : FloatFormat} {e : DyEst}
    (hnn : (e.rel.nonneg && e.abs.nonneg) = true)
    (Pk : ℤ → Prop)
    (hk : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) → Pk kv)
    (hbody : ∀ tv kv nv : ℤ, Pk kv →
      ShiftDyHolds S.shiftSites e unspecified
        (envAtElem envS0 d.depth tv kv nv)
        (envAtElem envHw0 d.depth tv kv nv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F
      (.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) := by
  simp only [Bool.and_eq_true] at hnn
  refine ⟨Dy.nonneg_sound hnn.1, Dy.nonneg_sound hnn.2, fun vE hv => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
  have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh htNoR htNe
  have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh hkNoR hkNe
  have hnEq : shiftVal S.shiftSites unspecified envS envHw M0 nArg = nArg.evalVal envHw M0 :=
    shiftVal_of_noRounding hsh hnNoR hnNe
  simp only [shiftVal] at htEq hkEq hnEq
  rw [htEq, hkEq, hnEq] at hv
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hv
    | some vk =>
      cases hnE : nArg.evalVal envHw M0 with
      | none => simp [htE, hkE, hnE] at hv
      | some vn =>
        simp only [htE, hkE, hnE, Option.bind_some] at hv
        cases vt <;> try (simp at hv)
        cases vk <;> try (simp at hv)
        cases vn <;> try (simp at hv)
        rename_i tv kv nv
        rw [hagS (.wgElemAt d.group d.site d.part tv kv nv) rfl,
            hshRuns.2.2.1 d hd tv kv nv] at hv
        obtain ⟨ex, hw, vH, hhw, hofE, hofH, hxLo, hxHi, hxErr⟩ := (hbody tv kv nv (hk kv hkE)).2.2 vE hv
        have hHwCall : (SymTerm.app3 (.wgElemOf d.group d.site d.part) tArg kArg nArg).hwVal
            unspecified envHw M0 = some vH := by
          simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hwVal_eq_evalVal _ _ _ _ hnNoR, hnE,
            Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.wgElemHwAt d.group d.site d.part tv kv nv) rfl,
              (hruns.2.2.2.1 d hd tv kv nv).2, hhw]
        exact ⟨ex, hw, vH, hHwCall, hofE, hofH, hxLo, hxHi, hxErr⟩

/-- Rule: calling a `readDef` under shift-reading (`ShiftDyHolds`). -/
theorem rule_shift_readCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs)
    {tArg kArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    {F : FloatFormat} {e : DyEst}
    (hbody : ∀ tv kv : ℤ,
      ShiftDyHolds S.shiftSites e unspecified
        (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 F d.body) :
    ShiftDyHolds S.shiftSites e unspecified envS envHw M0 F
      (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  have h0 := hbody 0 0
  refine ⟨h0.1, h0.2.1, fun vE hv => ?_⟩
  obtain ⟨vt, vk, hvt, hvk, hf⟩ := shiftVal_app2_some rfl hv
  rw [shiftVal_of_noRounding hsh htNoR htNe] at hvt
  rw [shiftVal_of_noRounding hsh hkNoR hkNe] at hvk
  cases vt <;> try (simp [Fn2.evalVal] at hf)
  cases vk <;> try (simp [Fn2.evalVal] at hf)
  rename_i tv kv
  simp only [Fn2.evalVal, hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv] at hf
  obtain ⟨ex, hw, vH, hhw, hofE, hofH, hxLo, hxHi, hxErr⟩ := (hbody tv kv).2.2 vE hf
  have hHwCall : (SymTerm.app2 (.readOf d.group d.site d.part) tArg kArg).hwVal
      unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, hvt,
      hwVal_eq_evalVal _ _ _ _ hkNoR, hvk, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, hagH (.readHwAt d.group d.site d.part tv kv) rfl,
      (hruns.1 d hd tv kv).2, hhw]
  exact ⟨ex, hw, vH, hHwCall, hofE, hofH, hxLo, hxHi, hxErr⟩

/-! ### Shift-Reading Write-Level Rules (`ShiftWriteHolds`) -/

/-- Decidable check that every error bound inside a `WriteDyEst` is nonnegative. -/
def checkWriteNonneg : WriteDyEst → Bool
  | .exact => true
  | .one _ e m? =>
    e.rel.nonneg && e.abs.nonneg &&
    m?.all fun m => m.mag.nonneg && m.abs.nonneg && m.magHi.nonneg
  | .pair _ (el, eh) m? =>
    el.rel.nonneg && el.abs.nonneg && eh.rel.nonneg && eh.abs.nonneg &&
    m?.all fun (ml, mh) =>
      ml.mag.nonneg && ml.abs.nonneg && ml.magHi.nonneg &&
      mh.mag.nonneg && mh.abs.nonneg && mh.magHi.nonneg
  | .halves _ lo hi => checkWriteNonneg lo && checkWriteNonneg hi
  | .inf _ ie => ie.nonnegB
  | .orExactFp _ w => checkWriteNonneg w

theorem rule_shift_writeOpaque {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {est : WriteDyEst} {t : SymTerm}
    (hop : isOpaqueTerm t = true) (hnn : checkWriteNonneg est = true) :
    ShiftWriteHolds sites unspecified envS envHw M0 est t := by
  induction est generalizing t with
  | exact => intro v hv; rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv
  | one F e m? =>
    simp only [checkWriteNonneg, Bool.and_eq_true] at hnn
    refine ⟨rule_shift_opaque hop (by simp [hnn.1.1, hnn.1.2]), ?_⟩
    cases m? with
    | none => trivial
    | some m =>
      simp only [Option.all_some, Bool.and_eq_true] at hnn
      refine ⟨Dy.nonneg_sound hnn.2.1.1, Dy.nonneg_sound hnn.2.1.2, Dy.nonneg_sound hnn.2.2, fun v hv => ?_⟩
      rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv
  | pair ty lanes m? =>
    simp only [checkWriteNonneg, Bool.and_eq_true] at hnn
    refine ⟨⟨fun hi => by
      cases hi <;> [exact ⟨Dy.nonneg_sound hnn.1.1.1.1, Dy.nonneg_sound hnn.1.1.1.2⟩;
                    exact ⟨Dy.nonneg_sound hnn.1.1.2, Dy.nonneg_sound hnn.1.2⟩],
      fun v hv => by rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv⟩, ?_⟩
    cases m? with
    | none => trivial
    | some p =>
      obtain ⟨ml, mh⟩ := p
      simp only [Option.all_some, Bool.and_eq_true] at hnn
      exact ⟨Dy.nonneg_sound hnn.2.1.1.1.1.1, Dy.nonneg_sound hnn.2.1.1.1.1.2,
        Dy.nonneg_sound hnn.2.1.1.1.2, Dy.nonneg_sound hnn.2.1.1.2,
        Dy.nonneg_sound hnn.2.1.2, Dy.nonneg_sound hnn.2.2,
        fun v hv => by rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv⟩
  | halves p lo hi ihLo ihHi =>
    simp only [checkWriteNonneg, Bool.and_eq_true] at hnn
    have hLoNone : shiftVal sites unspecified envS envHw M0 (.app1 (.lo p) t) = none := by
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app1 (.lo p) t) rfl rfl,
        readExpShiftChildren, shiftEvalVal]
      have h0 := shiftVal_of_isOpaqueTerm (sites := sites) (unspecified := unspecified)
        (envS := envS) (envHw := envHw) (M0 := M0) hop
      simp only [shiftVal] at h0; rw [h0]; rfl
    have hHiNone : shiftVal sites unspecified envS envHw M0 (.app1 (.hi p) t) = none := by
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app1 (.hi p) t) rfl rfl,
        readExpShiftChildren, shiftEvalVal]
      have h0 := shiftVal_of_isOpaqueTerm (sites := sites) (unspecified := unspecified)
        (envS := envS) (envHw := envHw) (M0 := M0) hop
      simp only [shiftVal] at h0; rw [h0]; rfl
    -- Wait: recursively lift from `shiftVal = none` via helper below
    have hFromNone : ∀ (e : WriteDyEst) (u : SymTerm),
        shiftVal sites unspecified envS envHw M0 u = none → checkWriteNonneg e = true →
        ShiftWriteHolds sites unspecified envS envHw M0 e u := by
      intro e
      induction e with
      | exact => intro u hu _; intro v hv; rw [hu] at hv; cases hv
      | one F e m? =>
        intro u hu hn
        simp only [checkWriteNonneg, Bool.and_eq_true] at hn
        refine ⟨⟨Dy.nonneg_sound hn.1.1, Dy.nonneg_sound hn.1.2, fun v hv => by rw [hu] at hv; cases hv⟩, ?_⟩
        cases m? with
        | none => trivial
        | some m =>
          simp only [Option.all_some, Bool.and_eq_true] at hn
          exact ⟨Dy.nonneg_sound hn.2.1.1, Dy.nonneg_sound hn.2.1.2, Dy.nonneg_sound hn.2.2,
            fun v hv => by rw [hu] at hv; cases hv⟩
      | pair ty lanes m? =>
        intro u hu hn
        simp only [checkWriteNonneg, Bool.and_eq_true] at hn
        refine ⟨⟨fun hi => by
          cases hi <;> [exact ⟨Dy.nonneg_sound hn.1.1.1.1, Dy.nonneg_sound hn.1.1.1.2⟩;
                        exact ⟨Dy.nonneg_sound hn.1.1.2, Dy.nonneg_sound hn.1.2⟩],
          fun v hv => by rw [hu] at hv; cases hv⟩, ?_⟩
        cases m? with
        | none => trivial
        | some pq =>
          obtain ⟨ml, mh⟩ := pq
          simp only [Option.all_some, Bool.and_eq_true] at hn
          exact ⟨Dy.nonneg_sound hn.2.1.1.1.1.1, Dy.nonneg_sound hn.2.1.1.1.1.2,
            Dy.nonneg_sound hn.2.1.1.1.2, Dy.nonneg_sound hn.2.1.1.2,
            Dy.nonneg_sound hn.2.1.2, Dy.nonneg_sound hn.2.2,
            fun v hv => by rw [hu] at hv; cases hv⟩
      | halves p' lo' hi' ihL ihH =>
        intro u hu hn
        simp only [checkWriteNonneg, Bool.and_eq_true] at hn
        have hL : shiftVal sites unspecified envS envHw M0 (.app1 (.lo p') u) = none := by
          simp only [shiftVal, readExpShift_of_readsMath_false (t := .app1 (.lo p') u) rfl rfl,
            readExpShiftChildren, shiftEvalVal]
          simp only [shiftVal] at hu; rw [hu]; rfl
        have hH : shiftVal sites unspecified envS envHw M0 (.app1 (.hi p') u) = none := by
          simp only [shiftVal, readExpShift_of_readsMath_false (t := .app1 (.hi p') u) rfl rfl,
            readExpShiftChildren, shiftEvalVal]
          simp only [shiftVal] at hu; rw [hu]; rfl
        exact ⟨ihL _ hL hn.1, ihH _ hH hn.2⟩
      | inf F ie =>
        intro u hu hn
        refine ⟨fun e he => ?_, fun v hv => by rw [hu] at hv; cases hv⟩
        simp only [checkWriteNonneg, InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hn
        exact ⟨Dy.nonneg_sound hn.1, Dy.nonneg_sound hn.2⟩
      | orExactFp F w _ =>
        intro u hu _
        exact Or.inl fun v hv => by rw [hu] at hv; cases hv
    exact ⟨hFromNone lo _ hLoNone hnn.1, hFromNone hi _ hHiNone hnn.2⟩
  | inf F ie =>
    refine ⟨fun e he => ?_, fun v hv => by rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv⟩
    simp only [checkWriteNonneg, InfDyEst.nonnegB, he, Option.all_some, Bool.and_eq_true] at hnn
    exact ⟨Dy.nonneg_sound hnn.1, Dy.nonneg_sound hnn.2⟩
  | orExactFp F w _ =>
    exact Or.inl fun v hv => by rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv

theorem rule_shift_writeWeaken {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {src dst : WriteDyEst} {t : SymTerm},
      checkWriteWeaken src dst = true →
      ShiftWriteHolds sites unspecified envS envHw M0 src t →
      ShiftWriteHolds sites unspecified envS envHw M0 dst t
  | .exact, .exact, _, _, h => h
  | .one F e1 m1?, .one G e2 m2?, t, hchk, h => by
    cases m1? with
    | none =>
      cases m2? with
      | none =>
        simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, hE⟩ := hchk
        exact ⟨rule_shift_weaken hE h.1, trivial⟩
      | some m2 => simp [checkWriteWeaken] at hchk
    | some m1 =>
      cases m2? with
      | none =>
        simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨rfl, hE⟩ := hchk
        exact ⟨rule_shift_weaken hE h.1, trivial⟩
      | some m2 =>
        simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨rfl, hE⟩, hM⟩ := hchk
        refine ⟨rule_shift_weaken hE h.1, ?_⟩
        simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hM
        obtain ⟨⟨⟨⟨⟨hm0, ha0⟩, hh0⟩, hmLe⟩, haLe⟩, hhLe⟩ := hM
        refine ⟨Dy.nonneg_sound hm0, Dy.nonneg_sound ha0, Dy.nonneg_sound hh0, fun vE hv => ?_⟩
        obtain ⟨ex, hw, M, vH, hhw, hofE, hofH, hexM, hMhi, herr⟩ := h.2.2.2.2 vE hv
        have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hexM
        refine ⟨ex, hw, M, vH, hhw, hofE, hofH, hexM, hMhi.trans (Dy.le_sound hhLe), ?_⟩
        have h1 := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hmLe) hM0
        have h2 := Dy.le_sound (𝕜 := 𝕜) haLe
        linarith
  | .pair t1 (l1, h1) m1?, .pair t2 (l2, h2) m2?, t, hchk, h => by
    have hMkLane : t1 = t2 → DyEst.leWeaken l1 l2 = true → DyEst.leWeaken h1 h2 = true →
        ShiftLaneHolds sites (l2, h2) unspecified envS envHw M0 t2 t := by
      rintro rfl hL hH
      simp only [DyEst.leWeaken, Bool.and_eq_true] at hL hH
      refine ⟨fun hi => by
        cases hi <;> [exact ⟨Dy.nonneg_sound hL.1.1.1.1.1, Dy.nonneg_sound hL.1.1.1.1.2⟩;
                      exact ⟨Dy.nonneg_sound hH.1.1.1.1.1, Dy.nonneg_sound hH.1.1.1.1.2⟩],
        fun vE hv => ?_⟩
      obtain ⟨vH, hhw, hls⟩ := h.1.2 vE hv
      refine ⟨vH, hhw, fun hi => ?_⟩
      obtain ⟨ex, hw, hofE, hofH, hlo, hhi, herr⟩ := hls hi
      cases hi with
      | false =>
        simp only [LaneDyEst.lane, Bool.false_eq_true, ↓reduceIte] at hlo hhi herr ⊢
        refine ⟨ex, hw, hofE, hofH, (Dy.le_sound hL.1.2).trans hlo, hhi.trans (Dy.le_sound hL.2), ?_⟩
        have := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hL.1.1.1.2) (abs_nonneg ex)
        linarith [Dy.le_sound (𝕜 := 𝕜) hL.1.1.2]
      | true =>
        simp only [LaneDyEst.lane, ↓reduceIte] at hlo hhi herr ⊢
        refine ⟨ex, hw, hofE, hofH, (Dy.le_sound hH.1.2).trans hlo, hhi.trans (Dy.le_sound hH.2), ?_⟩
        have := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hH.1.1.1.2) (abs_nonneg ex)
        linarith [Dy.le_sound (𝕜 := 𝕜) hH.1.1.2]
    cases m1? with
    | none =>
      cases m2? with
      | none =>
        simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hMkLane hchk.1.1 hchk.1.2 hchk.2, trivial⟩
      | some p2 => simp [checkWriteWeaken] at hchk
    | some p1 =>
      obtain ⟨ml1, mh1⟩ := p1
      cases m2? with
      | none =>
        simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
        exact ⟨hMkLane hchk.1.1 hchk.1.2 hchk.2, trivial⟩
      | some p2 =>
        obtain ⟨ml2, mh2⟩ := p2
        simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨⟨⟨rfl, hL⟩, hH⟩, hML⟩, hMH⟩ := hchk
        refine ⟨hMkLane rfl hL hH, ?_⟩
        simp only [MagDyEst.leWeaken, MagDyEst.valid, Bool.and_eq_true] at hML hMH
        obtain ⟨⟨⟨⟨⟨hlm0, hla0⟩, hlh0⟩, hlmLe⟩, hlaLe⟩, hlhLe⟩ := hML
        obtain ⟨⟨⟨⟨⟨hhm0, hha0⟩, hhh0⟩, hhmLe⟩, hhaLe⟩, hhhLe⟩ := hMH
        refine ⟨Dy.nonneg_sound hlm0, Dy.nonneg_sound hla0, Dy.nonneg_sound hlh0,
                Dy.nonneg_sound hhm0, Dy.nonneg_sound hha0, Dy.nonneg_sound hhh0, fun vE hv => ?_⟩
        obtain ⟨vH, hhw, ⟨exL, hwL, ML, hL1, hL2, hL3, hL4, hL5⟩,
                         ⟨exH, hwH, MH, hH1, hH2, hH3, hH4, hH5⟩⟩ := h.2.2.2.2.2.2.2 vE hv
        refine ⟨vH, hhw,
          ⟨exL, hwL, ML, hL1, hL2, hL3, hL4.trans (Dy.le_sound hlhLe), ?_⟩,
          ⟨exH, hwH, MH, hH1, hH2, hH3, hH4.trans (Dy.le_sound hhhLe), ?_⟩⟩
        · have := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hlmLe) (le_trans (abs_nonneg exL) hL3)
          linarith [Dy.le_sound (𝕜 := 𝕜) hlaLe]
        · have := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hhmLe) (le_trans (abs_nonneg exH) hH3)
          linarith [Dy.le_sound (𝕜 := 𝕜) hhaLe]
  | .halves p1 lo1 hi1, .halves p2 lo2 hi2, t, hchk, h => by
    simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨rfl, hLo⟩, hHi⟩ := hchk
    exact ⟨rule_shift_writeWeaken hLo h.1, rule_shift_writeWeaken hHi h.2⟩
  | .inf F1 ie1, .inf F2 ie2, t, hchk, h => by
    simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨rfl, hIe⟩ := hchk
    exact rule_shift_infWeaken hIe h
  | .exact, .orExactFp _ _, _, _, h => Or.inl fun v hv => ⟨v, h v hv, rfl⟩
  | .orExactFp F1 w1, .orExactFp F2 w2, t, hchk, h => by
    simp only [checkWriteWeaken, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨rfl, hw⟩ := hchk
    exact h.elim Or.inl (fun hW => Or.inr (rule_shift_writeWeaken hw hW))
  | .one F e m?, .orExactFp _ w2, t, hchk, h => by
    simp only [checkWriteWeaken] at hchk; exact Or.inr (rule_shift_writeWeaken hchk h)
  | .pair ty lanes m?, .orExactFp _ w2, t, hchk, h => by
    simp only [checkWriteWeaken] at hchk; exact Or.inr (rule_shift_writeWeaken hchk h)
  | .halves p lo hi, .orExactFp _ w2, t, hchk, h => by
    simp only [checkWriteWeaken] at hchk; exact Or.inr (rule_shift_writeWeaken hchk h)
  | .inf F ie, .orExactFp _ w2, t, hchk, h => by
    simp only [checkWriteWeaken] at hchk; exact Or.inr (rule_shift_writeWeaken hchk h)
  | .exact, .one .., _, hchk, _ | .exact, .pair .., _, hchk, _ | .exact, .halves .., _, hchk, _
  | .exact, .inf .., _, hchk, _ | .one .., .exact, _, hchk, _ | .one .., .pair .., _, hchk, _
  | .one .., .halves .., _, hchk, _ | .one .., .inf .., _, hchk, _
  | .pair .., .exact, _, hchk, _ | .pair .., .one .., _, hchk, _ | .pair .., .halves .., _, hchk, _
  | .pair .., .inf .., _, hchk, _ | .halves .., .exact, _, hchk, _ | .halves .., .one .., _, hchk, _
  | .halves .., .pair .., _, hchk, _ | .halves .., .inf .., _, hchk, _
  | .inf .., .exact, _, hchk, _ | .inf .., .one .., _, hchk, _ | .inf .., .pair .., _, hchk, _
  | .inf .., .halves .., _, hchk, _
  | .orExactFp .., .exact, _, hchk, _ | .orExactFp .., .one .., _, hchk, _ | .orExactFp .., .pair .., _, hchk, _
  | .orExactFp .., .halves .., _, hchk, _ | .orExactFp .., .inf .., _, hchk, _ => by
    simp [checkWriteWeaken] at hchk

/-- Pointwise environment/term lift for `ShiftWriteHolds`. -/
theorem shiftWrite_lift_pointwise {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS1 envHw1 envS2 envHw2 : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {e : WriteDyEst} {u1 u2 : SymTerm},
      (∀ vE, shiftVal sites unspecified envS1 envHw1 M0 u1 = some vE →
        shiftVal sites unspecified envS2 envHw2 M0 u2 = some vE ∧
        u1.hwVal unspecified envHw1 M0 = u2.hwVal unspecified envHw2 M0) →
      ShiftWriteHolds sites unspecified envS2 envHw2 M0 e u2 →
      ShiftWriteHolds sites unspecified envS1 envHw1 M0 e u1
  | .exact, _, _, heq, h2 => fun v hv => by
    obtain ⟨hv2, hhw⟩ := heq v hv; rw [hhw]; exact h2 v hv2
  | .one F e m?, _, _, heq, h2 => by
    refine ⟨⟨h2.1.1, h2.1.2.1, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨hv2, hhw⟩ := heq v hv
      obtain ⟨ex, hw, vH, hhw2, rest⟩ := h2.1.2.2 v hv2
      exact ⟨ex, hw, vH, hhw.trans hhw2, rest⟩
    · cases m? with
      | none => trivial
      | some m =>
        refine ⟨h2.2.1, h2.2.2.1, h2.2.2.2.1, fun v hv => ?_⟩
        obtain ⟨hv2, hhw⟩ := heq v hv
        obtain ⟨ex, hw, M, vH, hhw2, rest⟩ := h2.2.2.2.2 v hv2
        exact ⟨ex, hw, M, vH, hhw.trans hhw2, rest⟩
  | .pair ty lanes m?, _, _, heq, h2 => by
    refine ⟨⟨h2.1.1, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨hv2, hhw⟩ := heq v hv
      obtain ⟨vH, hhw2, rest⟩ := h2.1.2 v hv2
      exact ⟨vH, hhw.trans hhw2, rest⟩
    · cases m? with
      | none => trivial
      | some pq =>
        obtain ⟨ml, mh⟩ := pq
        refine ⟨h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, fun v hv => ?_⟩
        obtain ⟨hv2, hhw⟩ := heq v hv
        obtain ⟨vH, hhw2, rest⟩ := h2.2.2.2.2.2.2.2 v hv2
        exact ⟨vH, hhw.trans hhw2, rest⟩
  | .halves p lo hi, u1, u2, heq, h2 => by
    have hSub (isHi : Bool) : ∀ vE,
        shiftVal sites unspecified envS1 envHw1 M0 (.app1 (if isHi then .hi p else .lo p) u1) = some vE →
        shiftVal sites unspecified envS2 envHw2 M0 (.app1 (if isHi then .hi p else .lo p) u2) = some vE ∧
        (SymTerm.app1 (if isHi then .hi p else .lo p) u1).hwVal unspecified envHw1 M0 =
        (SymTerm.app1 (if isHi then .hi p else .lo p) u2).hwVal unspecified envHw2 M0 := by
      intro vE hv
      have hnm1 : readsMath (.app1 (if isHi then .hi p else .lo p) u1) = false := by cases isHi <;> rfl
      have hns1 : isShiftSiteNode sites (.app1 (if isHi then .hi p else .lo p) u1) = false := by cases isHi <;> rfl
      have hnm2 : readsMath (.app1 (if isHi then .hi p else .lo p) u2) = false := by cases isHi <;> rfl
      have hns2 : isShiftSiteNode sites (.app1 (if isHi then .hi p else .lo p) u2) = false := by cases isHi <;> rfl
      obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm1 hns1 hv
      obtain ⟨hvp2, hhw⟩ := heq vp hvp
      refine ⟨?_, by (conv_lhs => unfold SymTerm.hwVal); (conv_rhs => unfold SymTerm.hwVal); rw [hhw]⟩
      simp only [shiftVal, readExpShift_of_readsMath_false hnm2 hns2, readExpShiftChildren]
      cases isHi <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
         change (shiftVal sites unspecified envS2 envHw2 M0 u2).bind _ = some vE; simp [hvp2, hfe])
    exact ⟨shiftWrite_lift_pointwise (hSub false) h2.1, shiftWrite_lift_pointwise (hSub true) h2.2⟩
  | .inf F ie, _, _, heq, h2 => by
    refine ⟨h2.1, fun v hv => ?_⟩
    obtain ⟨hv2, hhw⟩ := heq v hv
    obtain ⟨vH, hhw2, rest⟩ := h2.2 v hv2
    exact ⟨vH, hhw.trans hhw2, rest⟩
  | .orExactFp F w, _, _, heq, h2 =>
    h2.elim
      (fun hEx => Or.inl fun v hv => by
        obtain ⟨hv2, hhw⟩ := heq v hv
        obtain ⟨vH, hhw2, hfp⟩ := hEx v hv2
        exact ⟨vH, hhw.trans hhw2, hfp⟩)
      (fun hW => Or.inr (shiftWrite_lift_pointwise heq hW))

/-- Rule: exact-condition `selp` for `ShiftWriteHolds` (handles `selp` trees inside `fdef (0, 1724, 0)`!). -/
theorem rule_shift_writeSelp {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    {est : WriteDyEst}
    (ha : ShiftWriteHolds sites unspecified envS envHw M0 est a)
    (hb : ShiftWriteHolds sites unspecified envS envHw M0 est b) :
    ShiftWriteHolds sites unspecified envS envHw M0 est (.app3 .selp c a b) := by
  have hbranch : ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 (.app3 .selp c a b) = some vE →
      (shiftVal sites unspecified envS envHw M0 a = some vE ∧
        (SymTerm.app3 .selp c a b).hwVal unspecified envHw M0 = a.hwVal unspecified envHw M0) ∨
      (shiftVal sites unspecified envS envHw M0 b = some vE ∧
        (SymTerm.app3 .selp c a b).hwVal unspecified envHw M0 = b.hwVal unspecified envHw M0) := by
    intro vE hv
    obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
    rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
    have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
    split_ifs at hbr with h1
    · exact Or.inl ⟨hbr, by simp [SymTerm.hwVal, hcvHw, h1]⟩
    · exact Or.inr ⟨hbr, by simp [SymTerm.hwVal, hcvHw, h1]⟩
  induction est generalizing a b with
  | exact =>
    intro vE hv; rcases hbranch vE hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2]
    · exact ha vE h1
    · exact hb vE h1
  | one F e m? =>
    refine ⟨⟨ha.1.1, ha.1.2.1, fun vE hv => ?_⟩, ?_⟩
    · rcases hbranch vE hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨ex, hw, vH, hhw, rest⟩ := ha.1.2.2 vE h1; exact ⟨ex, hw, vH, h2.trans hhw, rest⟩
      · obtain ⟨ex, hw, vH, hhw, rest⟩ := hb.1.2.2 vE h1; exact ⟨ex, hw, vH, h2.trans hhw, rest⟩
    · cases m? with
      | none => trivial
      | some m =>
        refine ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, fun vE hv => ?_⟩
        rcases hbranch vE hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨ex, hw, M, vH, hhw, rest⟩ := ha.2.2.2.2 vE h1; exact ⟨ex, hw, M, vH, h2.trans hhw, rest⟩
        · obtain ⟨ex, hw, M, vH, hhw, rest⟩ := hb.2.2.2.2 vE h1; exact ⟨ex, hw, M, vH, h2.trans hhw, rest⟩
  | pair ty lanes m? =>
    refine ⟨⟨ha.1.1, fun vE hv => ?_⟩, ?_⟩
    · rcases hbranch vE hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨vH, hhw, rest⟩ := ha.1.2 vE h1; exact ⟨vH, h2.trans hhw, rest⟩
      · obtain ⟨vH, hhw, rest⟩ := hb.1.2 vE h1; exact ⟨vH, h2.trans hhw, rest⟩
    · cases m? with
      | none => trivial
      | some pq =>
        obtain ⟨ml, mh⟩ := pq
        refine ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, fun vE hv => ?_⟩
        rcases hbranch vE hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · obtain ⟨vH, hhw, rest⟩ := ha.2.2.2.2.2.2.2 vE h1; exact ⟨vH, h2.trans hhw, rest⟩
        · obtain ⟨vH, hhw, rest⟩ := hb.2.2.2.2.2.2.2 vE h1; exact ⟨vH, h2.trans hhw, rest⟩
  | halves p lo hi ihLo ihHi =>
    have hHalf (isHi : Bool) (hL : ShiftWriteHolds sites unspecified envS envHw M0 (if isHi then hi else lo)
        (.app1 (if isHi then .hi p else .lo p) a))
        (hR : ShiftWriteHolds sites unspecified envS envHw M0 (if isHi then hi else lo)
        (.app1 (if isHi then .hi p else .lo p) b)) :
        ShiftWriteHolds sites unspecified envS envHw M0 (if isHi then hi else lo)
          (.app1 (if isHi then .hi p else .lo p) (.app3 .selp c a b)) := by
      -- For `halves`, push `lo/hi` inside `selp`
      have hNm : readsMath (.app1 (if isHi then .hi p else .lo p) (.app3 .selp c a b)) = false := by cases isHi <;> rfl
      have hNs : isShiftSiteNode sites (.app1 (if isHi then .hi p else .lo p) (.app3 .selp c a b)) = false := by cases isHi <;> rfl
      have hNmA : readsMath (.app1 (if isHi then .hi p else .lo p) a) = false := by cases isHi <;> rfl
      have hNsA : isShiftSiteNode sites (.app1 (if isHi then .hi p else .lo p) a) = false := by cases isHi <;> rfl
      have hNmB : readsMath (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
      have hNsB : isShiftSiteNode sites (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
      have hFnR : (if isHi then Fn1.hi p else Fn1.lo p).rounds = false := by cases isHi <;> rfl
      have hEqSH : ∀ vE : Val 𝕜,
          shiftVal sites unspecified envS envHw M0 (.app1 (if isHi then .hi p else .lo p) (.app3 .selp c a b)) = some vE →
          (shiftVal sites unspecified envS envHw M0 (.app1 (if isHi then .hi p else .lo p) a) = some vE ∧
            (SymTerm.app1 (if isHi then .hi p else .lo p) (.app3 .selp c a b)).hwVal unspecified envHw M0 =
            (SymTerm.app1 (if isHi then .hi p else .lo p) a).hwVal unspecified envHw M0) ∨
          (shiftVal sites unspecified envS envHw M0 (.app1 (if isHi then .hi p else .lo p) b) = some vE ∧
            (SymTerm.app1 (if isHi then .hi p else .lo p) (.app3 .selp c a b)).hwVal unspecified envHw M0 =
            (SymTerm.app1 (if isHi then .hi p else .lo p) b).hwVal unspecified envHw M0) := by
        intro vE hv
        obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hNm hNs hv
        rcases hbranch vp hvp with ⟨hsa, hhwa⟩ | ⟨hsb, hhwb⟩
        · left
          refine ⟨?_, ?_⟩
          · simp only [shiftVal, readExpShift_of_readsMath_false hNmA hNsA, readExpShiftChildren]
            cases isHi <;>
              (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
               change (shiftVal sites unspecified envS envHw M0 a).bind _ = some vE; simp [hsa, hfe])
          · conv_lhs => unfold SymTerm.hwVal
            conv_rhs => unfold SymTerm.hwVal
            rw [hhwa]
        · right
          refine ⟨?_, ?_⟩
          · simp only [shiftVal, readExpShift_of_readsMath_false hNmB hNsB, readExpShiftChildren]
            cases isHi <;>
              (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
               change (shiftVal sites unspecified envS envHw M0 b).bind _ = some vE; simp [hsb, hfe])
          · conv_lhs => unfold SymTerm.hwVal
            conv_rhs => unfold SymTerm.hwVal
            rw [hhwb]
      -- General lift for `ShiftWriteHolds` from `hEqSH`
      have hLift : ∀ (e : WriteDyEst) (u u1 u2 : SymTerm),
          (∀ vE, shiftVal sites unspecified envS envHw M0 u = some vE →
            (shiftVal sites unspecified envS envHw M0 u1 = some vE ∧
              u.hwVal unspecified envHw M0 = u1.hwVal unspecified envHw M0) ∨
            (shiftVal sites unspecified envS envHw M0 u2 = some vE ∧
              u.hwVal unspecified envHw M0 = u2.hwVal unspecified envHw M0)) →
          ShiftWriteHolds sites unspecified envS envHw M0 e u1 →
          ShiftWriteHolds sites unspecified envS envHw M0 e u2 →
          ShiftWriteHolds sites unspecified envS envHw M0 e u := by
        intro e
        induction e with
        | exact =>
          intro u u1 u2 h h1 h2 v hv
          rcases h v hv with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> rw [hB]
          · exact h1 v hA
          · exact h2 v hA
        | one F e m? =>
          intro u u1 u2 h h1 h2
          refine ⟨⟨h1.1.1, h1.1.2.1, fun v hv => ?_⟩, ?_⟩
          · rcases h v hv with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · obtain ⟨ex, hw, vH, hhw, rest⟩ := h1.1.2.2 v hA; exact ⟨ex, hw, vH, hB.trans hhw, rest⟩
            · obtain ⟨ex, hw, vH, hhw, rest⟩ := h2.1.2.2 v hA; exact ⟨ex, hw, vH, hB.trans hhw, rest⟩
          · cases m? with
            | none => trivial
            | some m =>
              refine ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, fun v hv => ?_⟩
              rcases h v hv with ⟨hA, hB⟩ | ⟨hA, hB⟩
              · obtain ⟨ex, hw, M, vH, hhw, rest⟩ := h1.2.2.2.2 v hA; exact ⟨ex, hw, M, vH, hB.trans hhw, rest⟩
              · obtain ⟨ex, hw, M, vH, hhw, rest⟩ := h2.2.2.2.2 v hA; exact ⟨ex, hw, M, vH, hB.trans hhw, rest⟩
        | pair ty lanes m? =>
          intro u u1 u2 h h1 h2
          refine ⟨⟨h1.1.1, fun v hv => ?_⟩, ?_⟩
          · rcases h v hv with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · obtain ⟨vH, hhw, rest⟩ := h1.1.2 v hA; exact ⟨vH, hB.trans hhw, rest⟩
            · obtain ⟨vH, hhw, rest⟩ := h2.1.2 v hA; exact ⟨vH, hB.trans hhw, rest⟩
          · cases m? with
            | none => trivial
            | some pq =>
              obtain ⟨ml, mh⟩ := pq
              refine ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, fun v hv => ?_⟩
              rcases h v hv with ⟨hA, hB⟩ | ⟨hA, hB⟩
              · obtain ⟨vH, hhw, rest⟩ := h1.2.2.2.2.2.2.2 v hA; exact ⟨vH, hB.trans hhw, rest⟩
              · obtain ⟨vH, hhw, rest⟩ := h2.2.2.2.2.2.2.2 v hA; exact ⟨vH, hB.trans hhw, rest⟩
        | halves p' lo' hi' ihL ihH =>
          intro u u1 u2 h h1 h2
          have hSub (b' : Bool) : ∀ vE,
              shiftVal sites unspecified envS envHw M0 (.app1 (if b' then .hi p' else .lo p') u) = some vE →
              (shiftVal sites unspecified envS envHw M0 (.app1 (if b' then .hi p' else .lo p') u1) = some vE ∧
                (SymTerm.app1 (if b' then .hi p' else .lo p') u).hwVal unspecified envHw M0 =
                (SymTerm.app1 (if b' then .hi p' else .lo p') u1).hwVal unspecified envHw M0) ∨
              (shiftVal sites unspecified envS envHw M0 (.app1 (if b' then .hi p' else .lo p') u2) = some vE ∧
                (SymTerm.app1 (if b' then .hi p' else .lo p') u).hwVal unspecified envHw M0 =
                (SymTerm.app1 (if b' then .hi p' else .lo p') u2).hwVal unspecified envHw M0) := by
            intro vE hv
            have hnm : readsMath (.app1 (if b' then .hi p' else .lo p') u) = false := by cases b' <;> rfl
            have hns : isShiftSiteNode sites (.app1 (if b' then .hi p' else .lo p') u) = false := by cases b' <;> rfl
            obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
            rcases h vp hvp with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · left
              refine ⟨?_, by (conv_lhs => unfold SymTerm.hwVal); (conv_rhs => unfold SymTerm.hwVal); rw [hB]⟩
              have hnm1 : readsMath (.app1 (if b' then .hi p' else .lo p') u1) = false := by cases b' <;> rfl
              have hns1 : isShiftSiteNode sites (.app1 (if b' then .hi p' else .lo p') u1) = false := by cases b' <;> rfl
              simp only [shiftVal, readExpShift_of_readsMath_false hnm1 hns1, readExpShiftChildren]
              cases b' <;>
                (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
                 change (shiftVal sites unspecified envS envHw M0 u1).bind _ = some vE; simp [hA, hfe])
            · right
              refine ⟨?_, by (conv_lhs => unfold SymTerm.hwVal); (conv_rhs => unfold SymTerm.hwVal); rw [hB]⟩
              have hnm2 : readsMath (.app1 (if b' then .hi p' else .lo p') u2) = false := by cases b' <;> rfl
              have hns2 : isShiftSiteNode sites (.app1 (if b' then .hi p' else .lo p') u2) = false := by cases b' <;> rfl
              simp only [shiftVal, readExpShift_of_readsMath_false hnm2 hns2, readExpShiftChildren]
              cases b' <;>
                (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
                 change (shiftVal sites unspecified envS envHw M0 u2).bind _ = some vE; simp [hA, hfe])
          exact ⟨ihL _ _ _ (hSub false) h1.1 h2.1, ihH _ _ _ (hSub true) h1.2 h2.2⟩
        | inf F ie =>
          intro u u1 u2 h h1 h2
          refine ⟨h1.1, fun v hv => ?_⟩
          rcases h v hv with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · obtain ⟨vH, hhw, rest⟩ := h1.2 v hA; exact ⟨vH, hB.trans hhw, rest⟩
          · obtain ⟨vH, hhw, rest⟩ := h2.2 v hA; exact ⟨vH, hB.trans hhw, rest⟩
        | orExactFp F w ihW =>
          intro u u1 u2 h h1 h2
          cases hu : shiftVal sites unspecified envS envHw M0 u with
          | none => exact Or.inl fun v hv => by rw [hu] at hv; cases hv
          | some v0 =>
            rcases h v0 hu with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · rcases h1 with hEx | hW
              · exact Or.inl fun v hv => by
                  rw [hu, Option.some.injEq] at hv; subst hv
                  rw [hB]; exact hEx v0 hA
              · exact Or.inr (ihW u u1 u1 (fun v hv => by
                  rw [hu, Option.some.injEq] at hv; subst hv; exact Or.inl ⟨hA, hB⟩) hW hW)
            · rcases h2 with hEx | hW
              · exact Or.inl fun v hv => by
                  rw [hu, Option.some.injEq] at hv; subst hv
                  rw [hB]; exact hEx v0 hA
              · exact Or.inr (ihW u u2 u2 (fun v hv => by
                  rw [hu, Option.some.injEq] at hv; subst hv; exact Or.inl ⟨hA, hB⟩) hW hW)
      exact hLift _ _ _ _ hEqSH hL hR
    exact ⟨hHalf false ha.1 hb.1, hHalf true ha.2 hb.2⟩
  | inf F ie =>
    refine ⟨ha.1, fun vE hv => ?_⟩
    rcases hbranch vE hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨vH, hhw, rest⟩ := ha.2 vE h1; exact ⟨vH, h2.trans hhw, rest⟩
    · obtain ⟨vH, hhw, rest⟩ := hb.2 vE h1; exact ⟨vH, h2.trans hhw, rest⟩
  | orExactFp F w _ =>
    cases hu : shiftVal sites unspecified envS envHw M0 (.app3 .selp c a b) with
    | none => exact Or.inl fun v hv => by rw [hu] at hv; cases hv
    | some v0 =>
      rcases hbranch v0 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases ha with hEx | hW
        · exact Or.inl fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv
            rw [h2]; exact hEx v0 h1
        · exact Or.inr (shiftWrite_lift_pointwise (fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv; exact ⟨h1, h2⟩) hW)
      · rcases hb with hEx | hW
        · exact Or.inl fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv
            rw [h2]; exact hEx v0 h1
        · exact Or.inr (shiftWrite_lift_pointwise (fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv; exact ⟨h1, h2⟩) hW)

/-- Rule: packed `cvtPack pt a b` produces `ShiftWriteHolds (.pair pt (el, eh) (some (ml, mh)))`. -/
theorem rule_shift_writePair_cvtPack {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) {a b : SymTerm}
    {ea eb el eh : DyEst} {ma mb ml mh : MagDyEst}
    (hchkB : checkFit pt.fmt false eb.rel eb.abs eb.lo eb.hi el = true)
    (hchkA : checkFit pt.fmt false ea.rel ea.abs ea.lo ea.hi eh = true)
    (hchkMB : checkMagCvt pt.fmt mb ml = true)
    (hchkMA : checkMagCvt pt.fmt ma mh = true)
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 .fp32 a)
    (hb : ShiftDyHolds sites eb unspecified envS envHw M0 .fp32 b)
    (hma : ShiftMagHolds sites ma unspecified envS envHw M0 .fp32 a)
    (hmb : ShiftMagHolds sites mb unspecified envS envHw M0 .fp32 b) :
    ShiftWriteHolds sites unspecified envS envHw M0
      (.pair pt (el, eh) (some (ml, mh))) (.app2 (.cvtPack pt) a b) := by
  have hEl := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchkB
  have hEh := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchkA
  have hMl := shift_checkMagFit_out_nonneg (𝕜 := 𝕜) hchkMB
  have hMh := shift_checkMagFit_out_nonneg (𝕜 := 𝕜) hchkMA
  refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane, hEl.1, hEl.2, hEh.1, hEh.2], fun vE hv => ?_⟩,
    hMl.1, hMl.2.1, hMl.2.2, hMh.1, hMh.2.1, hMh.2.2, fun vE hv => ?_⟩
  · obtain ⟨va, vb, hva, hvb, hcvt⟩ := shiftVal_app2_some rfl hv
    obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
    obtain ⟨y, yHw, vbHw, hbHw, hyv, hyvHw, hyLo, hyHi, hyE⟩ := hb.2.2 vb hvb
    obtain ⟨_, _, rHwA, hrHwA, hLoA, hHiA, hEA⟩ := checkFit_sound pt hchkA hxLo hxHi hxE
    obtain ⟨_, _, rHwB, hrHwB, hLoB, hHiB, hEB⟩ := checkFit_sound pt hchkB hyLo hyHi hyE
    rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack envS M0 pt hp] at hcvt
    simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
    have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified envHw M0 =
        some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      rw [hwEval_cvtPack unspecified envHw M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
    refine ⟨_, hHwPack, fun hi => ?_⟩
    cases hi with
    | false => exact ⟨y, rHwB, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hLoB, hHiB, hEB⟩
    | true => exact ⟨x, rHwA, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hLoA, hHiA, hEA⟩
  · obtain ⟨va, vb, hva, hvb, hcvt⟩ := shiftVal_app2_some rfl hv
    obtain ⟨x, xHw, Mx, vaHw, haHw, hxv, hxvHw, hxM, hMxHi, hxE⟩ := hma.2.2.2 va hva
    obtain ⟨y, yHw, My, vbHw, hbHw, hyv, hyvHw, hyM, hMyHi, hyE⟩ := hmb.2.2.2 vb hvb
    obtain ⟨_, _, _, rHwA, hrHwA, hxM', hMxHi', hxE'⟩ := checkMagFit_sound pt hchkMA hxM hMxHi hxE
    obtain ⟨_, _, _, rHwB, hrHwB, hyM', hMyHi', hyE'⟩ := checkMagFit_sound pt hchkMB hyM hMyHi hyE
    rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack envS M0 pt hp] at hcvt
    simp only [hxv, hyv, Option.bind_some, Option.some.injEq] at hcvt; subst hcvt
    have hHwPack : (SymTerm.app2 (.cvtPack pt) a b).hwVal unspecified envHw M0 =
        some (.pair (.num pt.fmt rHwB) (.num pt.fmt rHwA)) := by
      simp only [SymTerm.hwVal, haHw, hbHw, Option.bind_eq_bind, Option.bind_some]
      apply fn2_hwEvalWithInf_of_some
      rw [hwEval_cvtPack unspecified envHw M0 pt hp]; simp [hxvHw, hyvHw, hrHwB, hrHwA]
    exact ⟨_, hHwPack,
      ⟨y, rHwB, My, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hyM', hMyHi', hyE'⟩,
      ⟨x, rHwA, Mx, by simp [FP.elem, hp, Val.half, FP.ofVal], by simp [FP.elem, hp, Val.half, FP.ofVal], hxM', hMxHi', hxE'⟩⟩

/-- Rule: exact 32-bit `bf16` read word `x ∈ readWords r` (e.g., the 64 `sQ` leaves in
`fdef (0, 1724, 0)`) directly holds `ShiftWriteHolds (.pair .bf16x2 (e, e) (some (m, m)))` with
zero error (`mag = 0, abs = 0`)! -/
theorem rule_shift_writePair_readWord {S : KernelNumericsSummary} {reads : List ReadSummary}
    {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {r : ReadSummary} (hr : r ∈ reads) {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hfin : ρ.negInf = false) (hnoR : x.noRounding = true) (hne : noExactCallVars x = true)
    {dLo dHi dMagHi : Dy}
    (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true)
    (hmag : (dLo.abs.max dHi.abs).le dMagHi = true) :
    ShiftWriteHolds sites unspecified envS envHw M0
      (.pair .bf16x2 (⟨Dy.zero, Dy.zero, dLo, dHi⟩, ⟨Dy.zero, Dy.zero, dLo, dHi⟩)
        (some (⟨Dy.zero, Dy.zero, dMagHi⟩, ⟨Dy.zero, Dy.zero, dMagHi⟩))) x := by
  simp only [checkRangeDy, Bool.and_eq_true] at hchk
  have hMagHi0 : (0 : 𝕜) ≤ dMagHi.toField := by
    have h1 := Dy.le_sound (𝕜 := 𝕜) hmag
    rw [Dy.toField_max, Dy.toField_abs, Dy.toField_abs] at h1
    exact le_trans (le_max_of_le_left (abs_nonneg _)) h1
  have hLaneOf : ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 x = some vE →
      x.hwVal unspecified envHw M0 = some vE ∧
      ∀ hi : Bool, ∃ ex : 𝕜, FP.elem .bf16x2 hi vE = some (ex : ExtReal 𝕜) ∧
        dLo.toField ≤ ex ∧ ex ≤ dHi.toField := by
    intro vE hv
    rw [shiftVal_of_noRounding hsh hnoR hne] at hv
    refine ⟨by rw [hwVal_eq_evalVal _ _ _ _ hnoR, hv], fun hi => ?_⟩
    have hwd := hreads.2.2.1 r hr x hx .bf16 ρ hρ vE hv
    have hhalf : ∃ u, Fn1.evalVal M0 (if hi then .hi .b32 else .lo .b32) vE = some u ∧
        vE.half .w16 hi = some u := by
      rcases hwd with ⟨z, rfl⟩ | ⟨p, q, rfl, _, _⟩
      · cases hi
        · exact ⟨_, Fn1.evalVal_lo_b32_int M0 z, by simp [Val.half, Width.bits]⟩
        · exact ⟨_, Fn1.evalVal_hi_b32_int M0 z, by simp [Val.half, Width.bits]⟩
      · cases hi
        · exact ⟨p, Fn1.evalVal_lo_b32_pair M0 p q, by simp [Val.half]⟩
        · exact ⟨q, Fn1.evalVal_hi_b32_pair M0 p q, by simp [Val.half]⟩
    obtain ⟨u, hu, huh⟩ := hhalf
    have hmem : SymTerm.app1 (if hi then .hi .b32 else .lo .b32) x ∈ readElements r := by
      have h1 : r.span ≠ 1 := by intro h; simp [readWords, h] at hx
      have h64 : ¬(r.span = 2 ∧ r.width = .w64) := by rintro ⟨h2, hw⟩; simp [readWords, h2, hw] at hx
      simp only [readElements, if_neg h1, if_neg h64, List.mem_flatMap]
      exact ⟨x, hx, by cases hi <;> simp⟩
    have hsu : (SymTerm.app1 (if hi then .hi .b32 else .lo .b32) x).evalVal envHw M0 = some u := by
      simp [SymTerm.evalVal, hv, hu]
    rcases hreads.1 r hr _ hmem .bf16 ρ hρ u hsu with ⟨hinf, _⟩ | ⟨y, hy, hy1, hy2⟩
    · simp [hfin] at hinf
    · refine ⟨y, ?_, (Dy.leRat_sound hchk.1).trans hy1, hy2.trans (Dy.ratLe_sound hchk.2)⟩
      have hp : FTy.bf16x2.packed = true := rfl
      have hpart : FTy.bf16x2.part = .w16 := rfl
      have hfmt : FTy.bf16x2.fmt = .bf16 := rfl
      simp only [FP.elem, hp, hpart, hfmt, ↓reduceIte, huh, Option.bind_some]
      exact hy
  refine ⟨⟨fun hi => by cases hi <;> simp [LaneDyEst.lane], fun vE hv => ?_⟩,
    by simp, by simp, hMagHi0, by simp, by simp, hMagHi0, fun vE hv => ?_⟩
  · obtain ⟨hhw, hls⟩ := hLaneOf vE hv
    refine ⟨vE, hhw, fun hi => ?_⟩
    obtain ⟨ex, hof, h1, h2⟩ := hls hi
    cases hi <;> exact ⟨ex, ex, hof, hof, h1, h2, by simp [LaneDyEst.lane]⟩
  · obtain ⟨hhw, hls⟩ := hLaneOf vE hv
    obtain ⟨exL, hofL, hL1, hL2⟩ := hls false
    obtain ⟨exH, hofH, hH1, hH2⟩ := hls true
    have hSzL : |exL| ≤ dMagHi.toField :=
      (DyEst.abs_le_size (e := ⟨Dy.zero, Dy.zero, dLo, dHi⟩) hL1 hL2).trans (Dy.le_sound hmag)
    have hSzH : |exH| ≤ dMagHi.toField :=
      (DyEst.abs_le_size (e := ⟨Dy.zero, Dy.zero, dLo, dHi⟩) hH1 hH2).trans (Dy.le_sound hmag)
    exact ⟨vE, hhw,
      ⟨exL, exL, |exL|, hofL, hofL, le_rfl, hSzL, by simp⟩,
      ⟨exH, exH, |exH|, hofH, hofH, le_rfl, hSzH, by simp⟩⟩

/-- Rule: `pack .b64 lo hi` produces `ShiftWriteHolds (.halves .b64 (.pair pt ...) (.pair pt ...))`. -/
theorem rule_shift_writeHalves_pack64_pair {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} (hp : pt.packed = true) (hpart : pt.part = .w16)
    {lo hi : SymTerm} {lLo lHi : LaneDyEst} {mLo mHi : Option (MagDyEst × MagDyEst)}
    (hlo : ShiftWriteHolds sites unspecified envS envHw M0 (.pair pt lLo mLo) lo)
    (hhi : ShiftWriteHolds sites unspecified envS envHw M0 (.pair pt lHi mHi) hi) :
    ShiftWriteHolds sites unspecified envS envHw M0
      (.halves .b64 (.pair pt lLo mLo) (.pair pt lHi mHi)) (.app2 (.pack .b64) lo hi) := by
  -- Helper for extracting lo/hi half of pack.b64
  have hSide (isHi : Bool)
      {lanes : LaneDyEst} {m? : Option (MagDyEst × MagDyEst)}
      (hCur : ShiftWriteHolds sites unspecified envS envHw M0 (.pair pt lanes m?) (if isHi then hi else lo))
      (hOth : ShiftWriteHolds sites unspecified envS envHw M0
        (if isHi then .pair pt lLo mLo else .pair pt lHi mHi) (if isHi then lo else hi)) :
      ShiftWriteHolds sites unspecified envS envHw M0 (.pair pt lanes m?)
        (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) := by
    have hNm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = false := by
      cases isHi <;> rfl
    have hNs : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = false := by
      cases isHi <;> rfl
    have hR : (if isHi then Fn1.hi .b64 else Fn1.lo .b64).rounds = false := by cases isHi <;> rfl
    have hElemBridge : ∀ vE : Val 𝕜,
        shiftVal sites unspecified envS envHw M0
          (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = some vE →
        ∃ uE wE uH wH rH : Val 𝕜,
          shiftVal sites unspecified envS envHw M0 lo = some uE ∧
          shiftVal sites unspecified envS envHw M0 hi = some wE ∧
          lo.hwVal unspecified envHw M0 = some uH ∧
          hi.hwVal unspecified envHw M0 = some wH ∧
          (SymTerm.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)).hwVal
            unspecified envHw M0 = some rH ∧
          (∀ b : Bool, FP.elem pt b vE = FP.elem pt b (if isHi then wE else uE)) ∧
          (∀ b : Bool, FP.elem pt b rH = FP.elem pt b (if isHi then wH else uH)) := by
      intro vE hv
      obtain ⟨vp, hvp, hhalfE⟩ := shiftVal_app1_some hNm hNs hv
      obtain ⟨uE, wE, huE, hwE, hpackE⟩ := shiftVal_app2_some rfl hvp
      have ⟨uH, huH⟩ : ∃ uH, lo.hwVal unspecified envHw M0 = some uH := by
        cases isHi
        · obtain ⟨uH, huH, _⟩ := hCur.1.2 uE huE; exact ⟨uH, huH⟩
        · obtain ⟨uH, huH, _⟩ := hOth.1.2 uE huE; exact ⟨uH, huH⟩
      have ⟨wH, hwH⟩ : ∃ wH, hi.hwVal unspecified envHw M0 = some wH := by
        cases isHi
        · obtain ⟨wH, hwH, _⟩ := hOth.1.2 wE hwE; exact ⟨wH, hwH⟩
        · obtain ⟨wH, hwH, _⟩ := hCur.1.2 wE hwE; exact ⟨wH, hwH⟩
      have hOfE : ∀ b : Bool, FP.elem pt b vE = FP.elem pt b (if isHi then wE else uE) := by
        cases isHi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hhalfE ⊢
          obtain ⟨rE, hrE, he⟩ := ofElem_lo_pack_b64 envS M0 hp hpart uE wE
          simp only [Option.bind_eq_bind, hpackE, Option.bind_some, hhalfE, Option.some.injEq] at hrE
          subst hrE; exact he
        | true =>
          simp only [↓reduceIte] at hhalfE ⊢
          obtain ⟨rE, hrE, he⟩ := ofElem_hi_pack_b64 envS M0 hp hpart uE wE
          simp only [Option.bind_eq_bind, hpackE, Option.bind_some, hhalfE, Option.some.injEq] at hrE
          subst hrE; exact he
      have hOfH : ∃ rH,
          (SymTerm.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)).hwVal
            unspecified envHw M0 = some rH ∧
          ∀ b : Bool, FP.elem pt b rH = FP.elem pt b (if isHi then wH else uH) := by
        cases isHi with
        | false =>
          obtain ⟨rH, hrH, he⟩ := ofElem_lo_pack_b64 envHw M0 hp hpart uH wH
          obtain ⟨vpH, hvpH, hlfH⟩ := Option.bind_eq_some_iff.mp hrH
          refine ⟨rH, ?_, he⟩
          have hPackH : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 = some vpH := by
            simp only [SymTerm.hwVal, huH, hwH, Option.bind_eq_bind, Option.bind_some]
            rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl, hvpH]
          simp only [Bool.false_eq_true, ↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          simp only [hPackH, Option.bind_eq_bind, Option.bind_some]
          rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b64) rfl, hlfH]
        | true =>
          obtain ⟨rH, hrH, he⟩ := ofElem_hi_pack_b64 envHw M0 hp hpart uH wH
          obtain ⟨vpH, hvpH, hhfH⟩ := Option.bind_eq_some_iff.mp hrH
          refine ⟨rH, ?_, he⟩
          have hPackH : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 = some vpH := by
            simp only [SymTerm.hwVal, huH, hwH, Option.bind_eq_bind, Option.bind_some]
            rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl, hvpH]
          simp only [↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          simp only [hPackH, Option.bind_eq_bind, Option.bind_some]
          rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b64) rfl, hhfH]
      obtain ⟨rH, hrH, hElH⟩ := hOfH
      exact ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hOfE, hElH⟩
    refine ⟨⟨hCur.1.1, fun vE hv => ?_⟩, ?_⟩
    · obtain ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hElE, hElH⟩ := hElemBridge vE hv
      have hS : shiftVal sites unspecified envS envHw M0 (if isHi then hi else lo) =
          some (if isHi then wE else uE) := by cases isHi <;> assumption
      have hH : (if isHi then hi else lo).hwVal unspecified envHw M0 =
          some (if isHi then wH else uH) := by cases isHi <;> assumption
      obtain ⟨vH', hvH', hls⟩ := hCur.1.2 _ hS
      rw [hH, Option.some.injEq] at hvH'; subst hvH'
      refine ⟨rH, hrH, fun b => ?_⟩
      obtain ⟨ex, hw, h1, h2, rest⟩ := hls b
      exact ⟨ex, hw, (hElE b).trans h1, (hElH b).trans h2, rest⟩
    · cases m? with
      | none => trivial
      | some pq =>
        obtain ⟨ml, mh⟩ := pq
        refine ⟨hCur.2.1, hCur.2.2.1, hCur.2.2.2.1, hCur.2.2.2.2.1, hCur.2.2.2.2.2.1,
                hCur.2.2.2.2.2.2.1, fun vE hv => ?_⟩
        obtain ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hElE, hElH⟩ := hElemBridge vE hv
        have hS : shiftVal sites unspecified envS envHw M0 (if isHi then hi else lo) =
            some (if isHi then wE else uE) := by cases isHi <;> assumption
        have hH : (if isHi then hi else lo).hwVal unspecified envHw M0 =
            some (if isHi then wH else uH) := by cases isHi <;> assumption
        obtain ⟨vH', hvH', ⟨exL, hwL, ML, hL1, hL2, restL⟩, ⟨exH, hwH, MH, hH1, hH2, restH⟩⟩ :=
          hCur.2.2.2.2.2.2.2 _ hS
        rw [hH, Option.some.injEq] at hvH'; subst hvH'
        exact ⟨rH, hrH,
          ⟨exL, hwL, ML, (hElE false).trans hL1, (hElH false).trans hL2, restL⟩,
          ⟨exH, hwH, MH, (hElE true).trans hH1, (hElH true).trans hH2, restH⟩⟩
  exact ⟨hSide false hlo hhi, hSide true hhi hlo⟩

/-- Rule: exact constant `0` holds `ShiftWriteHolds (.one F zE (some zM))` with zero error/range. -/
theorem rule_shift_writeOne_constZero {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat}
    (h0 : FP.ofVal (𝕜 := 𝕜) F (.int 0) = some ((0 : 𝕜) : ExtReal 𝕜)) :
    ShiftWriteHolds sites unspecified envS envHw M0
      (.one F ⟨Dy.zero, Dy.zero, Dy.zero, Dy.zero⟩ (some ⟨Dy.zero, Dy.zero, Dy.zero⟩)) (.const 0) := by
  refine ⟨⟨by simp, by simp, fun v hv => ?_⟩, by simp, by simp, by simp, fun v hv => ?_⟩
  · simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
    exact ⟨0, 0, .int 0, rfl, h0, h0, by simp, by simp, by simp⟩
  · simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv; subst hv
    exact ⟨0, 0, 0, .int 0, rfl, h0, h0, by simp, by simp, by simp⟩

/-- Rule: `pack .b64 lo hi` produces `ShiftWriteHolds (.halves .b64 (.one .fp32 ...) (.one .fp32 ...))`
(two 32-bit `fp32` elements packed into a 64-bit word, e.g., `Oaccum` in `flash_fwd_splitkv_kernel`). -/
theorem rule_shift_writeHalves_pack64_one {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {lo hi : SymTerm} {eLo eHi : DyEst} {mLo mHi : Option MagDyEst}
    (hlo : ShiftWriteHolds sites unspecified envS envHw M0 (.one .fp32 eLo mLo) lo)
    (hhi : ShiftWriteHolds sites unspecified envS envHw M0 (.one .fp32 eHi mHi) hi) :
    ShiftWriteHolds sites unspecified envS envHw M0
      (.halves .b64 (.one .fp32 eLo mLo) (.one .fp32 eHi mHi)) (.app2 (.pack .b64) lo hi) := by
  have hSide (isHi : Bool)
      {e : DyEst} {m? : Option MagDyEst}
      (hCur : ShiftWriteHolds sites unspecified envS envHw M0 (.one .fp32 e m?) (if isHi then hi else lo))
      (hOth : ShiftWriteHolds sites unspecified envS envHw M0
        (if isHi then .one .fp32 eLo mLo else .one .fp32 eHi mHi) (if isHi then lo else hi)) :
      ShiftWriteHolds sites unspecified envS envHw M0 (.one .fp32 e m?)
        (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) := by
    have hNm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = false := by
      cases isHi <;> rfl
    have hNs : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = false := by
      cases isHi <;> rfl
    have hValBridge : ∀ vE : Val 𝕜,
        shiftVal sites unspecified envS envHw M0
          (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = some vE →
        ∃ uE wE uH wH rH : Val 𝕜,
          shiftVal sites unspecified envS envHw M0 lo = some uE ∧
          shiftVal sites unspecified envS envHw M0 hi = some wE ∧
          lo.hwVal unspecified envHw M0 = some uH ∧
          hi.hwVal unspecified envHw M0 = some wH ∧
          (SymTerm.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)).hwVal
            unspecified envHw M0 = some rH ∧
          FP.ofVal .fp32 vE = FP.ofVal .fp32 (if isHi then wE else uE) ∧
          FP.ofVal .fp32 rH = FP.ofVal .fp32 (if isHi then wH else uH) := by
      intro vE hv
      obtain ⟨vp, hvp, hhalfE⟩ := shiftVal_app1_some hNm hNs hv
      obtain ⟨uE, wE, huE, hwE, hpackE⟩ := shiftVal_app2_some rfl hvp
      have ⟨uH, huH⟩ : ∃ uH, lo.hwVal unspecified envHw M0 = some uH := by
        cases isHi
        · obtain ⟨_, _, uH, huH, _⟩ := hCur.1.2.2 uE huE; exact ⟨uH, huH⟩
        · obtain ⟨_, _, uH, huH, _⟩ := hOth.1.2.2 uE huE; exact ⟨uH, huH⟩
      have ⟨wH, hwH⟩ : ∃ wH, hi.hwVal unspecified envHw M0 = some wH := by
        cases isHi
        · obtain ⟨_, _, wH, hwH, _⟩ := hOth.1.2.2 wE hwE; exact ⟨wH, hwH⟩
        · obtain ⟨_, _, wH, hwH, _⟩ := hCur.1.2.2 wE hwE; exact ⟨wH, hwH⟩
      have hOfE : FP.ofVal .fp32 vE = FP.ofVal .fp32 (if isHi then wE else uE) := by
        cases isHi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hhalfE ⊢
          obtain ⟨rE, hrE, he⟩ := ofVal_lo_pack_b64 envS M0 uE wE
          simp only [Option.bind_eq_bind, hpackE, Option.bind_some, hhalfE, Option.some.injEq] at hrE
          subst hrE; exact he
        | true =>
          simp only [↓reduceIte] at hhalfE ⊢
          obtain ⟨rE, hrE, he⟩ := ofVal_hi_pack_b64 envS M0 uE wE
          simp only [Option.bind_eq_bind, hpackE, Option.bind_some, hhalfE, Option.some.injEq] at hrE
          subst hrE; exact he
      have hOfH : ∃ rH,
          (SymTerm.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)).hwVal
            unspecified envHw M0 = some rH ∧
          FP.ofVal .fp32 rH = FP.ofVal .fp32 (if isHi then wH else uH) := by
        cases isHi with
        | false =>
          obtain ⟨rH, hrH, he⟩ := ofVal_lo_pack_b64 envHw M0 uH wH
          obtain ⟨vpH, hvpH, hlfH⟩ := Option.bind_eq_some_iff.mp hrH
          refine ⟨rH, ?_, he⟩
          have hPackH : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 = some vpH := by
            simp only [SymTerm.hwVal, huH, hwH, Option.bind_eq_bind, Option.bind_some]
            rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl, hvpH]
          simp only [Bool.false_eq_true, ↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          simp only [hPackH, Option.bind_eq_bind, Option.bind_some]
          rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b64) rfl, hlfH]
        | true =>
          obtain ⟨rH, hrH, he⟩ := ofVal_hi_pack_b64 envHw M0 uH wH
          obtain ⟨vpH, hvpH, hhfH⟩ := Option.bind_eq_some_iff.mp hrH
          refine ⟨rH, ?_, he⟩
          have hPackH : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 = some vpH := by
            simp only [SymTerm.hwVal, huH, hwH, Option.bind_eq_bind, Option.bind_some]
            rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl, hvpH]
          simp only [↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          simp only [hPackH, Option.bind_eq_bind, Option.bind_some]
          rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b64) rfl, hhfH]
      obtain ⟨rH, hrH, hValH⟩ := hOfH
      exact ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hOfE, hValH⟩
    refine ⟨⟨hCur.1.1, hCur.1.2.1, fun vE hv => ?_⟩, ?_⟩
    · obtain ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hValE, hValH⟩ := hValBridge vE hv
      have hS : shiftVal sites unspecified envS envHw M0 (if isHi then hi else lo) =
          some (if isHi then wE else uE) := by cases isHi <;> assumption
      have hH : (if isHi then hi else lo).hwVal unspecified envHw M0 =
          some (if isHi then wH else uH) := by cases isHi <;> assumption
      obtain ⟨ex, hw, vH', hvH', h1, h2, rest⟩ := hCur.1.2.2 _ hS
      rw [hH, Option.some.injEq] at hvH'; subst hvH'
      exact ⟨ex, hw, rH, hrH, hValE.trans h1, hValH.trans h2, rest⟩
    · cases m? with
      | none => trivial
      | some m =>
        refine ⟨hCur.2.1, hCur.2.2.1, hCur.2.2.2.1, fun vE hv => ?_⟩
        obtain ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hValE, hValH⟩ := hValBridge vE hv
        have hS : shiftVal sites unspecified envS envHw M0 (if isHi then hi else lo) =
            some (if isHi then wE else uE) := by cases isHi <;> assumption
        have hH : (if isHi then hi else lo).hwVal unspecified envHw M0 =
            some (if isHi then wH else uH) := by cases isHi <;> assumption
        obtain ⟨ex, hw, M, vH', hvH', h1, h2, rest⟩ := hCur.2.2.2.2 _ hS
        rw [hH, Option.some.injEq] at hvH'; subst hvH'
        exact ⟨ex, hw, M, rH, hrH, hValE.trans h1, hValH.trans h2, rest⟩
  exact ⟨hSide false hlo hhi, hSide true hhi hlo⟩

/-- Rule: `pack .b64 lo hi` produces `ShiftWriteHolds (.halves .b64 (.orExactFp .fp32 (.one .fp32 ...)) (.orExactFp .fp32 (.one .fp32 ...)))`
when either or both 32-bit halves may take an exact bit-copy branch (`initCell`) or an `fp32` computed branch. -/
theorem rule_shift_writeHalves_pack64_oneOrExact {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {lo hi : SymTerm} {eLo eHi : DyEst} {mLo mHi : Option MagDyEst}
    (hlo : ShiftWriteHolds sites unspecified envS envHw M0 (.orExactFp .fp32 (.one .fp32 eLo mLo)) lo)
    (hhi : ShiftWriteHolds sites unspecified envS envHw M0 (.orExactFp .fp32 (.one .fp32 eHi mHi)) hi) :
    ShiftWriteHolds sites unspecified envS envHw M0
      (.halves .b64 (.orExactFp .fp32 (.one .fp32 eLo mLo)) (.orExactFp .fp32 (.one .fp32 eHi mHi)))
      (.app2 (.pack .b64) lo hi) := by
  have hwSome {t : SymTerm} {e : DyEst} {m? : Option MagDyEst}
      (h : ShiftWriteHolds sites unspecified envS envHw M0 (.orExactFp .fp32 (.one .fp32 e m?)) t)
      {uE : Val 𝕜} (huE : shiftVal sites unspecified envS envHw M0 t = some uE) :
      ∃ uH, t.hwVal unspecified envHw M0 = some uH :=
    h.elim (fun hEx => let ⟨uH, huH, _⟩ := hEx uE huE; ⟨uH, huH⟩)
           (fun hOne => let ⟨_, _, uH, huH, _⟩ := hOne.1.2.2 uE huE; ⟨uH, huH⟩)
  have hSide (isHi : Bool)
      {e : DyEst} {m? : Option MagDyEst}
      (hCur : ShiftWriteHolds sites unspecified envS envHw M0 (.orExactFp .fp32 (.one .fp32 e m?)) (if isHi then hi else lo))
      (hOth : ShiftWriteHolds sites unspecified envS envHw M0
        (.orExactFp .fp32 (if isHi then .one .fp32 eLo mLo else .one .fp32 eHi mHi)) (if isHi then lo else hi)) :
      ShiftWriteHolds sites unspecified envS envHw M0 (.orExactFp .fp32 (.one .fp32 e m?))
        (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) := by
    have hNm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = false := by
      cases isHi <;> rfl
    have hNs : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = false := by
      cases isHi <;> rfl
    have hValBridge : ∀ vE : Val 𝕜,
        shiftVal sites unspecified envS envHw M0
          (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = some vE →
        ∃ uE wE uH wH rH : Val 𝕜,
          shiftVal sites unspecified envS envHw M0 lo = some uE ∧
          shiftVal sites unspecified envS envHw M0 hi = some wE ∧
          lo.hwVal unspecified envHw M0 = some uH ∧
          hi.hwVal unspecified envHw M0 = some wH ∧
          (SymTerm.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)).hwVal
            unspecified envHw M0 = some rH ∧
          FP.ofVal .fp32 vE = FP.ofVal .fp32 (if isHi then wE else uE) ∧
          FP.ofVal .fp32 rH = FP.ofVal .fp32 (if isHi then wH else uH) := by
      intro vE hv
      obtain ⟨vp, hvp, hhalfE⟩ := shiftVal_app1_some hNm hNs hv
      obtain ⟨uE, wE, huE, hwE, hpackE⟩ := shiftVal_app2_some rfl hvp
      have ⟨uH, huH⟩ : ∃ uH, lo.hwVal unspecified envHw M0 = some uH := by
        cases isHi
        · exact hwSome hCur huE
        · exact hwSome hOth huE
      have ⟨wH, hwH⟩ : ∃ wH, hi.hwVal unspecified envHw M0 = some wH := by
        cases isHi
        · exact hwSome hOth hwE
        · exact hwSome hCur hwE
      have hOfE : FP.ofVal .fp32 vE = FP.ofVal .fp32 (if isHi then wE else uE) := by
        cases isHi with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hhalfE ⊢
          obtain ⟨rE, hrE, he⟩ := ofVal_lo_pack_b64 envS M0 uE wE
          simp only [Option.bind_eq_bind, hpackE, Option.bind_some, hhalfE, Option.some.injEq] at hrE
          subst hrE; exact he
        | true =>
          simp only [↓reduceIte] at hhalfE ⊢
          obtain ⟨rE, hrE, he⟩ := ofVal_hi_pack_b64 envS M0 uE wE
          simp only [Option.bind_eq_bind, hpackE, Option.bind_some, hhalfE, Option.some.injEq] at hrE
          subst hrE; exact he
      have hOfH : ∃ rH,
          (SymTerm.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)).hwVal
            unspecified envHw M0 = some rH ∧
          FP.ofVal .fp32 rH = FP.ofVal .fp32 (if isHi then wH else uH) := by
        cases isHi with
        | false =>
          obtain ⟨rH, hrH, he⟩ := ofVal_lo_pack_b64 envHw M0 uH wH
          obtain ⟨vpH, hvpH, hlfH⟩ := Option.bind_eq_some_iff.mp hrH
          refine ⟨rH, ?_, he⟩
          have hPackH : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 = some vpH := by
            simp only [SymTerm.hwVal, huH, hwH, Option.bind_eq_bind, Option.bind_some]
            rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl, hvpH]
          simp only [Bool.false_eq_true, ↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          simp only [hPackH, Option.bind_eq_bind, Option.bind_some]
          rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.lo .b64) rfl, hlfH]
        | true =>
          obtain ⟨rH, hrH, he⟩ := ofVal_hi_pack_b64 envHw M0 uH wH
          obtain ⟨vpH, hvpH, hhfH⟩ := Option.bind_eq_some_iff.mp hrH
          refine ⟨rH, ?_, he⟩
          have hPackH : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 = some vpH := by
            simp only [SymTerm.hwVal, huH, hwH, Option.bind_eq_bind, Option.bind_some]
            rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl, hvpH]
          simp only [↓reduceIte]
          conv_lhs => unfold SymTerm.hwVal
          simp only [hPackH, Option.bind_eq_bind, Option.bind_some]
          rw [fn1_hwEvalWithInf_of_rounds_false unspecified M0 (.hi .b64) rfl, hhfH]
      obtain ⟨rH, hrH, hValH⟩ := hOfH
      exact ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hOfE, hValH⟩
    rcases hCur with hEx | hOne
    · left
      intro vE hv
      obtain ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hValE, hValH⟩ := hValBridge vE hv
      have hS : shiftVal sites unspecified envS envHw M0 (if isHi then hi else lo) =
          some (if isHi then wE else uE) := by cases isHi <;> assumption
      have hH : (if isHi then hi else lo).hwVal unspecified envHw M0 =
          some (if isHi then wH else uH) := by cases isHi <;> assumption
      obtain ⟨vH', hvH', hfp⟩ := hEx _ hS
      rw [hH, Option.some.injEq] at hvH'; subst hvH'
      exact ⟨rH, hrH, hValH.trans (hfp.trans hValE.symm)⟩
    · right
      refine ⟨⟨hOne.1.1, hOne.1.2.1, fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hValE, hValH⟩ := hValBridge vE hv
        have hS : shiftVal sites unspecified envS envHw M0 (if isHi then hi else lo) =
            some (if isHi then wE else uE) := by cases isHi <;> assumption
        have hH : (if isHi then hi else lo).hwVal unspecified envHw M0 =
            some (if isHi then wH else uH) := by cases isHi <;> assumption
        obtain ⟨ex, hw, vH', hvH', h1, h2, rest⟩ := hOne.1.2.2 _ hS
        rw [hH, Option.some.injEq] at hvH'; subst hvH'
        exact ⟨ex, hw, rH, hrH, hValE.trans h1, hValH.trans h2, rest⟩
      · cases m? with
        | none => trivial
        | some m =>
          refine ⟨hOne.2.1, hOne.2.2.1, hOne.2.2.2.1, fun vE hv => ?_⟩
          obtain ⟨uE, wE, uH, wH, rH, huE, hwE, huH, hwH, hrH, hValE, hValH⟩ := hValBridge vE hv
          have hS : shiftVal sites unspecified envS envHw M0 (if isHi then hi else lo) =
              some (if isHi then wE else uE) := by cases isHi <;> assumption
          have hH : (if isHi then hi else lo).hwVal unspecified envHw M0 =
              some (if isHi then wH else uH) := by cases isHi <;> assumption
          obtain ⟨ex, hw, M, vH', hvH', h1, h2, rest⟩ := hOne.2.2.2.2 _ hS
          rw [hH, Option.some.injEq] at hvH'; subst hvH'
          exact ⟨ex, hw, M, rH, hrH, hValE.trans h1, hValH.trans h2, rest⟩
  exact ⟨hSide false hlo hhi, hSide true hhi hlo⟩

/-- Rule: calling a `familyDef` at write-level (`ShiftWriteHolds`, e.g., `w[4..35]` calling `fdef (0,1724,0)`). -/
theorem rule_shift_writeFamilyCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {tLo tHi : ℤ} (htLe : tLo ≤ tHi)
    (htBnd : ∀ tv : ℤ, tArg.evalVal envHw M0 = some (.int tv) → tLo ≤ tv ∧ tv ≤ tHi)
    {est : WriteDyEst}
    (hbody : ∀ tv kv : ℤ, tLo ≤ tv → tv ≤ tHi → ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftWriteHolds S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 est d.body) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  set call := SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg
  have hCallBridge : ∀ vE : Val 𝕜, shiftVal S.shiftSites unspecified envS envHw M0 call = some vE →
      ∃ tv kv : ℤ, ∃ isv : List ℤ, tLo ≤ tv ∧ tv ≤ tHi ∧ isv.length = d.indices.length ∧
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        call.hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hv
    simp only [call, shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
    have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh htNoR htNe
    have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh hkNoR hkNe
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hv
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hv
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hv
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [htE, hkE, hiE] at hv
        | some isv =>
          simp only [htE, hkE, hiE, Option.bind_some] at hv
          cases vt <;> try (simp at hv)
          cases vk <;> try (simp at hv)
          rename_i tv kv
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          obtain ⟨ht1, ht2⟩ := htBnd tv htE
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
              hshRuns.2.1 d hd tv kv isv hlen] at hv
          refine ⟨tv, kv, isv, ht1, ht2, hlen, hv, ?_⟩
          simp only [call, SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl,
              (hruns.2.1 d hd tv kv isv hlen).2]
  have hGen : ∀ (e : WriteDyEst) (u : SymTerm) (b : SymTerm),
      (∀ vE, shiftVal S.shiftSites unspecified envS envHw M0 u = some vE →
        ∃ tv kv isv, tLo ≤ tv ∧ tv ≤ tHi ∧ isv.length = d.indices.length ∧
          shiftVal S.shiftSites unspecified
            (envAtIndices envS0 d.depth tv kv d.indices isv)
            (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 b = some vE ∧
          u.hwVal unspecified envHw M0 =
            b.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0) →
      (∀ tv kv, tLo ≤ tv → tv ≤ tHi → ∀ isv, isv.length = d.indices.length →
        ShiftWriteHolds S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 e b) →
      ShiftWriteHolds S.shiftSites unspecified envS envHw M0 e u := by
    intro e
    induction e with
    | exact =>
      intro u b hBr hB vE hv
      obtain ⟨tv, kv, isv, h1, h2, hlen, hbE, hHwEq⟩ := hBr vE hv
      rw [hHwEq]; exact hB tv kv h1 h2 isv hlen vE hbE
    | one F e m? =>
      intro u b hBr hB
      have hW0 := hB tLo 0 le_rfl htLe (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨⟨hW0.1.1, hW0.1.2.1, fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨tv, kv, isv, h1, h2, hlen, hbE, hHwEq⟩ := hBr vE hv
        obtain ⟨ex, hw, vH, hhw, rest⟩ := (hB tv kv h1 h2 isv hlen).1.2.2 vE hbE
        exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
      · cases m? with
        | none => trivial
        | some m =>
          refine ⟨hW0.2.1, hW0.2.2.1, hW0.2.2.2.1, fun vE hv => ?_⟩
          obtain ⟨tv, kv, isv, h1, h2, hlen, hbE, hHwEq⟩ := hBr vE hv
          obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hB tv kv h1 h2 isv hlen).2.2.2.2 vE hbE
          exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩
    | pair ty lanes m? =>
      intro u b hBr hB
      have hW0 := hB tLo 0 le_rfl htLe (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨⟨hW0.1.1, fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨tv, kv, isv, h1, h2, hlen, hbE, hHwEq⟩ := hBr vE hv
        obtain ⟨vH, hhw, rest⟩ := (hB tv kv h1 h2 isv hlen).1.2 vE hbE
        exact ⟨vH, hHwEq.trans hhw, rest⟩
      · cases m? with
        | none => trivial
        | some pq =>
          obtain ⟨ml, mh⟩ := pq
          refine ⟨hW0.2.1, hW0.2.2.1, hW0.2.2.2.1, hW0.2.2.2.2.1, hW0.2.2.2.2.2.1, hW0.2.2.2.2.2.2.1,
            fun vE hv => ?_⟩
          obtain ⟨tv, kv, isv, h1, h2, hlen, hbE, hHwEq⟩ := hBr vE hv
          obtain ⟨vH, hhw, rest⟩ := (hB tv kv h1 h2 isv hlen).2.2.2.2.2.2.2 vE hbE
          exact ⟨vH, hHwEq.trans hhw, rest⟩
    | halves p lo hi ihLo ihHi =>
      intro u b hBr hB
      have hSub (isHi : Bool) : ∀ vE,
          shiftVal S.shiftSites unspecified envS envHw M0 (.app1 (if isHi then .hi p else .lo p) u) = some vE →
          ∃ tv kv isv, tLo ≤ tv ∧ tv ≤ tHi ∧ isv.length = d.indices.length ∧
            shiftVal S.shiftSites unspecified
              (envAtIndices envS0 d.depth tv kv d.indices isv)
              (envAtIndices envHw0 d.depth tv kv d.indices isv) M0
              (.app1 (if isHi then .hi p else .lo p) b) = some vE ∧
            (SymTerm.app1 (if isHi then .hi p else .lo p) u).hwVal unspecified envHw M0 =
              (SymTerm.app1 (if isHi then .hi p else .lo p) b).hwVal unspecified
                (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
        intro vE hv
        have hnm : readsMath (.app1 (if isHi then .hi p else .lo p) u) = false := by cases isHi <;> rfl
        have hns : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi p else .lo p) u) = false := by cases isHi <;> rfl
        obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
        obtain ⟨tv, kv, isv, h1, h2, hlen, hbE, hHwEq⟩ := hBr vp hvp
        refine ⟨tv, kv, isv, h1, h2, hlen, ?_, by (conv_lhs => unfold SymTerm.hwVal); (conv_rhs => unfold SymTerm.hwVal); rw [hHwEq]⟩
        have hnmB : readsMath (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
        have hnsB : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
        simp only [shiftVal, readExpShift_of_readsMath_false hnmB hnsB, readExpShiftChildren]
        cases isHi <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
           change (shiftVal S.shiftSites unspecified _ _ M0 b).bind _ = some vE; simp [hbE, hfe])
      exact ⟨ihLo _ _ (hSub false) (fun tv kv h1 h2 isv hl => (hB tv kv h1 h2 isv hl).1),
             ihHi _ _ (hSub true) (fun tv kv h1 h2 isv hl => (hB tv kv h1 h2 isv hl).2)⟩
    | inf F ie =>
      intro u b hBr hB
      have hW0 := hB tLo 0 le_rfl htLe (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨hW0.1, fun vE hv => ?_⟩
      obtain ⟨tv, kv, isv, h1, h2, hlen, hbE, hHwEq⟩ := hBr vE hv
      obtain ⟨vH, hhw, rest⟩ := (hB tv kv h1 h2 isv hlen).2 vE hbE
      exact ⟨vH, hHwEq.trans hhw, rest⟩
    | orExactFp F w _ =>
      intro u b hBr hB
      cases hu : shiftVal S.shiftSites unspecified envS envHw M0 u with
      | none => exact Or.inl fun v hv => by rw [hu] at hv; cases hv
      | some v0 =>
        obtain ⟨tv, kv, isv, h1, h2, hlen, hbE, hHwEq⟩ := hBr v0 hu
        rcases hB tv kv h1 h2 isv hlen with hEx | hW
        · exact Or.inl fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv
            rw [hHwEq]; exact hEx v0 hbE
        · exact Or.inr (shiftWrite_lift_pointwise (fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv; exact ⟨hbE, hHwEq⟩) hW)
  exact hGen est call d.body hCallBridge hbody

end ShiftBasicRules

/-! ## 4. TensorCore `UniformDotBoundsHolds`, `mmaAcc` & `AvgHolds` Rules -/

/-- Whether a `dotPairs` body uses only `mmaSum`/`mul`/`selp` (no `reduce .msum`), with `noRounding`
and `noExactCallVars` on every `selp` condition and `readsMath = false` on every `mul` leaf. -/
def checkDotTree : SymTerm → Bool
  | .app2 .mmaSum a b => checkDotTree a && checkDotTree b
  | .app2 (.fbin .mul m .f32) x y =>
    m == {} && (widenedElem? x).isSome && widenedElem? x == widenedElem? y &&
    readsMath (.app2 (.fbin .mul m .f32) x y) == false
  | .app3 .selp c a b => c.noRounding && noExactCallVars c && checkDotTree a && checkDotTree b
  | _ => false

/-- Check `mmaAcc c d` (`FDA(25)`) for `n` uniform pairs `(eA, eB)` into `out : DyEst`. -/
def checkMmaAccUniform (ty : FTy) (n : Nat) (ec eA eB out : DyEst) : Bool :=
  let err (e : DyEst) : Dy := (e.rel.mul e.size).add e.abs
  let hwSize (e : DyEst) : Dy := e.size.add (err e)
  let nDy : Dy := Dy.ofInt n
  let S : Dy := (hwSize ec).add (nDy.mul ((hwSize eA).mul (hwSize eB)))
  let A : Dy := hwSize eA
  let B : Dy := hwSize eB
  let m : Dy := Dy.pow2 ty.fmt.emin
  let pad : Dy := (Dy.pow2 FloatFormat.fp32.emin).max ((m.mul (A.add B)).add (m.mul m))
  let u : Dy := Dy.pow2 (-23)
  let step : Dy := ((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add u)
  let accErr : Dy := ((step.add u).mul S).add ((step.mul pad).add (Dy.pow2 (-148)))
  let opErr : Dy := (err ec).add (nDy.mul (((err eA).mul (hwSize eB)).add (eA.size.mul (err eB))))
  let p1 := eA.lo.mul eB.lo; let p2 := eA.lo.mul eB.hi
  let p3 := eA.hi.mul eB.lo; let p4 := eA.hi.mul eB.hi
  let pLo := (p1.min p2).min (p3.min p4)
  let pHi := (p1.max p2).max (p3.max p4)
  let lo := ec.lo.add (nDy.mul pLo)
  let hi := ec.hi.add (nDy.mul pHi)
  let abs := accErr.add opErr
  (ty == .bf16 || ty == .f16) &&
  ec.valid && eA.valid && eB.valid &&
  ((lo.abs.max hi.abs).add abs).le (Dy.maxFinite .fp32) &&
  DyEst.leWeaken ⟨Dy.zero, abs, lo, hi⟩ out

/-- Check weakening of `AvgHolds` parameters `(κ, lam, V, τ, Lmax)`. -/
def checkAvgWeaken (κ1 lam1 V1 τ1 Lm1 κ2 lam2 V2 τ2 Lm2 : Dy) : Bool :=
  κ2.nonneg && lam2.nonneg && V2.nonneg && τ2.nonneg && Lm2.nonneg &&
  κ1.le κ2 && lam1.le lam2 && V1.le V2 && τ1.le τ2 && Lm1.le Lm2

/-- Check `avgMul` (`O * s`, `s ≥ 0`) under `.ftz = ftz`. -/
def checkAvgMul (ftz : Bool) (κ lam V τ Lm : Dy) (es : DyEst)
    (κOut lamOut VOut τOut LmOut : Dy) : Bool :=
  let sf := es.flush .fp32 ftz
  let u : Dy := Dy.nearestUnit .fp32
  let opF : Dy := Dy.flushUnit .fp32 ftz
  let eta : Dy := Dy.flushEta .fp32 ftz
  let sHwHi : Dy := (sf.hi.mul (Dy.one.add sf.rel)).add sf.abs
  let κ1 : Dy := ((κ.mul (Dy.one.add sf.rel)).add sf.rel).mul (Dy.one.add u) |>.add u
  let lam1 : Dy := (lam.mul (Dy.one.add sf.rel)).mul (Dy.one.add u)
  let τ1 : Dy :=
    ((((τ.add opF).mul sHwHi).add
      (sf.abs.mul (((κ.add Dy.one).mul V).add lam) |>.mul Lm)).mul (Dy.one.add u)).add eta
  let Lm1 : Dy := Lm.mul sf.hi
  let maxHw : Dy := (((((Dy.one.add κ).mul V).add lam).mul Lm).add (τ.add opF)).mul sHwHi
  κ.nonneg && lam.nonneg && V.nonneg && τ.nonneg && Lm.nonneg &&
  es.valid && Dy.zero.le es.lo &&
  maxHw.le (Dy.maxFinite .fp32) &&
  checkAvgWeaken κ1 lam1 V τ1 Lm1 κOut lamOut VOut τOut LmOut

/-- Intermediate dyadic bounds for `checkAvgMmaUniform`. -/
structure AvgMmaOut where
  κ2 : Dy
  lam2 : Dy
  V1 : Dy
  τ2 : Dy
  Lm1 : Dy
  maxHw : Dy
  deriving Repr

/-- Compute the intermediate dyadic bounds of one uniform weighted-MMA accumulation step. -/
def avgMmaOut (ty : FTy) (n : Nat) (κ lam V τ Lm : Dy) (eP eV : DyEst) : AvgMmaOut :=
  let err (e : DyEst) : Dy := (e.rel.mul e.size).add e.abs
  let hwSize (e : DyEst) : Dy := e.size.add (err e)
  let nDy : Dy := Dy.ofInt n
  let Vb : Dy := hwSize eV
  let A : Dy := hwSize eP
  let m : Dy := Dy.pow2 ty.fmt.emin
  let pad : Dy := (Dy.pow2 FloatFormat.fp32.emin).max ((m.mul (A.add Vb)).add (m.mul m))
  let u : Dy := Dy.pow2 (-23)
  let step : Dy := ((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add u)
  let su : Dy := step.add u
  let κP : Dy := (eP.rel.mul (Dy.one.add eV.rel)).add eV.rel
  let lamP : Dy := eV.abs.mul (Dy.one.add eP.rel)
  let κ1 : Dy := κ.max κP
  let lam1 : Dy := lam.max lamP
  let V1 : Dy := V.max eV.size
  let τBase : Dy := τ.add (nDy.mul (eP.abs.mul Vb))
  let Lm1 : Dy := Lm.add (nDy.mul eP.hi)
  let κ2 : Dy := κ1.add (su.mul (Dy.one.add κ1))
  let lam2 : Dy := lam1.mul (Dy.one.add su)
  let τ2 : Dy := (τBase.mul (Dy.one.add su)).add ((step.mul pad).add (Dy.pow2 (-148)))
  let maxHw : Dy :=
    ((((Dy.one.add κ2).mul V1).add lam2).mul Lm1).add τ2
  { κ2, lam2, V1, τ2, Lm1, maxHw }

/-- Check `avgMma` (`mmaAcc c d` with `n` uniform pairs `(eP, eV)`, `0 ≤ eP.lo`, `FDA(25)`). -/
def checkAvgMmaUniform (ty : FTy) (n : Nat) (κ lam V τ Lm : Dy) (eP eV : DyEst)
    (κOut lamOut VOut τOut LmOut : Dy) : Bool :=
  let out := avgMmaOut ty n κ lam V τ Lm eP eV
  (ty == .bf16 || ty == .f16) &&
  κ.nonneg && lam.nonneg && V.nonneg && τ.nonneg && Lm.nonneg &&
  eP.valid && eV.valid && Dy.zero.le eP.lo &&
  out.maxHw.le (Dy.maxFinite .fp32) &&
  checkAvgWeaken out.κ2 out.lam2 out.V1 out.τ2 out.Lm1 κOut lamOut VOut τOut LmOut

section TensorCoreRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Uniform TensorCore dot-product bounds (`n` pairs all bounded by `(eA, eB)`), binding exact sum,
hardware `hwProducts`, and companion weight sum `envW`. -/
def UniformDotBoundsHolds (sites : List Nat) (ty : FTy) (n : Nat) (eA eB : DyEst)
    (unspecified : Unspecified 𝕜) (envS envHw : Var → Option (Val 𝕜))
    (envW : Var → Option 𝕜) (M0 : Mem 𝕜) (d : SymTerm) : Prop :=
  (ty = .bf16 ∨ ty = .f16) ∧
  (0 : 𝕜) ≤ eA.rel.toField ∧ (0 : 𝕜) ≤ eA.abs.toField ∧
  (0 : 𝕜) ≤ eB.rel.toField ∧ (0 : 𝕜) ≤ eB.abs.toField ∧
  ∀ vD : Val 𝕜, shiftVal sites unspecified envS envHw M0 d = some vD →
    ∃ (psEx psHw : List (𝕜 × 𝕜)) (hEx : psEx.length = n) (hHw : psHw.length = n),
      d.hwProducts unspecified envHw M0 = some (ty, psHw) ∧
      FP.ofVal .fp32 vD = some (((psEx.map fun p => p.1 * p.2).sum : 𝕜) : ExtReal 𝕜) ∧
      (∀ j (hj : j < n),
        eA.lo.toField ≤ (psEx[j]'(by omega)).1 ∧ (psEx[j]'(by omega)).1 ≤ eA.hi.toField ∧
        |(psHw[j]'(by omega)).1 - (psEx[j]'(by omega)).1| ≤
          eA.rel.toField * |(psEx[j]'(by omega)).1| + eA.abs.toField ∧
        eB.lo.toField ≤ (psEx[j]'(by omega)).2 ∧ (psEx[j]'(by omega)).2 ≤ eB.hi.toField ∧
        |(psHw[j]'(by omega)).2 - (psEx[j]'(by omega)).2| ≤
          eB.rel.toField * |(psEx[j]'(by omega)).2| + eB.abs.toField) ∧
      (match d with
       | .app2 (.readOf g s p) t k =>
         ∀ tv kv, shiftVal sites unspecified envS envHw M0 t = some (.int tv) →
           shiftVal sites unspecified envS envHw M0 k = some (.int kv) →
           envW (.readAt g s p tv kv) = some (psEx.map (·.1)).sum
       | .app3 (.familyReadOf g s p) t k i =>
         ∀ tv kv isv, shiftVal sites unspecified envS envHw M0 t = some (.int tv) →
           shiftVal sites unspecified envS envHw M0 k = some (.int kv) →
           i.indexInts envS = some isv →
           envW (.familyAt g s p tv kv isv) = some (psEx.map (·.1)).sum
       | _ => True)

theorem evalVal_mmaSum_eq_fadd (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (u v : Val 𝕜) :
    Fn2.evalVal env M0 .mmaSum u v = Fn2.evalVal env M0 (.fbin .add {} .f32) u v := by
  cases u <;> cases v <;> rfl

theorem evalVal_mmaAcc_eq_fadd (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (u v : Val 𝕜) :
    Fn2.evalVal env M0 .mmaAcc u v = Fn2.evalVal env M0 (.fbin .add {} .f32) u v := by
  cases u <;> cases v <;> rfl

private theorem dotLeftSum_append {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ∀ {l r : List (SymTerm × SymTerm)} {sl sr : 𝕜},
      dotLeftSum sites unspecified envS envHw M0 l = some sl →
      dotLeftSum sites unspecified envS envHw M0 r = some sr →
      dotLeftSum sites unspecified envS envHw M0 (l ++ r) = some (sl + sr) := by
  intro l
  induction l with
  | nil =>
    intro r sl sr hl hr
    simp only [dotLeftSum, Option.some.injEq] at hl; subst hl
    simpa [zero_add] using hr
  | cons p rest ih =>
    intro r sl sr hl hr
    rcases p with ⟨x, y⟩
    simp only [dotLeftSum, Option.bind_eq_bind, Option.bind_eq_some_iff] at hl
    obtain ⟨vx, hvx, fv, hfv, hrest⟩ := hl
    cases hrx : fv.toReal? with
    | none => simp [hrx] at hrest
    | some rx =>
      simp only [hrx, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hrest
      obtain ⟨srest, hsrest, rfl⟩ := hrest
      simp only [List.cons_append, dotLeftSum, Option.bind_eq_bind, hvx, Option.bind_some,
        hfv, hrx, ih hsrest hr, Option.pure_def, Option.some.injEq]
      ring

private theorem shiftVal_dotTree_eval {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} (hsh : EnvShiftAgree envS envHw)
    {eA eB : DyEst} :
    ∀ {body : SymTerm} {ty : FTy} {ps : List (SymTerm × SymTerm)},
      checkDotTree body = true →
      dotPairs body = some (ty, ps) →
      (∀ p ∈ ps, ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 p.1 ∧
                 ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 p.2) →
      ∀ vD : Val 𝕜, shiftVal sites unspecified envS envHw M0 body = some vD →
        ∃ (psEx psHw : List (𝕜 × 𝕜)) (hEx : psEx.length = ps.length) (hHw : psHw.length = ps.length),
          FP.ofVal .fp32 vD = some (((psEx.map fun p => p.1 * p.2).sum : 𝕜) : ExtReal 𝕜) ∧
          dotLeftSum sites unspecified envS envHw M0 ps = some (psEx.map (·.1)).sum ∧
          ∀ j (hj : j < ps.length),
            (∃ vHa, (ps[j]'hj).1.hwVal unspecified envHw M0 = some vHa ∧
              FP.ofVal .fp32 vHa = some ((psHw[j]'(by omega)).1 : ExtReal 𝕜)) ∧
            (∃ vHb, (ps[j]'hj).2.hwVal unspecified envHw M0 = some vHb ∧
              FP.ofVal .fp32 vHb = some ((psHw[j]'(by omega)).2 : ExtReal 𝕜)) ∧
            eA.lo.toField ≤ (psEx[j]'(by omega)).1 ∧ (psEx[j]'(by omega)).1 ≤ eA.hi.toField ∧
            |(psHw[j]'(by omega)).1 - (psEx[j]'(by omega)).1| ≤
              eA.rel.toField * |(psEx[j]'(by omega)).1| + eA.abs.toField ∧
            eB.lo.toField ≤ (psEx[j]'(by omega)).2 ∧ (psEx[j]'(by omega)).2 ≤ eB.hi.toField ∧
            |(psHw[j]'(by omega)).2 - (psEx[j]'(by omega)).2| ≤
              eB.rel.toField * |(psEx[j]'(by omega)).2| + eB.abs.toField := by
  intro body
  induction body with
  | app2 f a b iha ihb =>
    intro ty ps hchk hdp hps vD hvD
    cases f with
    | mmaSum =>
      simp only [checkDotTree, Bool.and_eq_true] at hchk
      simp only [dotPairs, Option.bind_eq_bind, Option.bind_eq_some_iff] at hdp
      obtain ⟨⟨ty1, l⟩, hdpA, ⟨ty2, r⟩, hdpB, hif⟩ := hdp
      split_ifs at hif with htyEq; subst htyEq
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hif
      obtain ⟨rfl, rfl⟩ := hif
      obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some rfl hvD
      have hpsL : ∀ p ∈ l, ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 p.1 ∧
          ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 p.2 :=
        fun p hp => hps p (List.mem_append_left r hp)
      have hpsR : ∀ p ∈ r, ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 p.1 ∧
          ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 p.2 :=
        fun p hp => hps p (List.mem_append_right l hp)
      obtain ⟨exL, hwL, hLenExL, hLenHwL, hofL, hdlL, hItemL⟩ := iha hchk.1 hdpA hpsL va hva
      obtain ⟨exR, hwR, hLenExR, hLenHwR, hofR, hdlR, hItemR⟩ := ihb hchk.2 hdpB hpsR vb hvb
      rw [evalVal_mmaSum_eq_fadd, evalVal_fbin_exact envS M0 .add {} rfl .f32 va vb,
        exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hofL, elem_of_ofVal (ty := .f32) rfl hofR,
        Option.bind_some, Option.bind_some] at hf
      simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
      refine ⟨exL ++ exR, hwL ++ hwR, by simp [hLenExL, hLenExR], by simp [hLenHwL, hLenHwR], ?_, ?_, ?_⟩
      · simp [FTy.fmt, FP.ofVal, List.map_append, List.sum_append]
      · simpa [List.map_append, List.sum_append] using dotLeftSum_append hdlL hdlR
      · intro j hj
        simp only [List.length_append] at hj
        by_cases hjl : j < l.length
        · have hjEx : j < exL.length := by omega
          have hjHw : j < hwL.length := by omega
          simpa [List.getElem_append_left hjl, List.getElem_append_left hjEx,
            List.getElem_append_left hjHw] using hItemL j hjl
        · have hjr : j - l.length < r.length := by omega
          have hjEx : ¬(j < exL.length) := by omega
          have hjHw : ¬(j < hwL.length) := by omega
          have hSubEx : j - exL.length = j - l.length := by omega
          have hSubHw : j - hwL.length = j - l.length := by omega
          simpa [List.getElem_append_right (Nat.le_of_not_lt hjl),
            List.getElem_append_right (Nat.le_of_not_lt hjEx),
            List.getElem_append_right (Nat.le_of_not_lt hjHw), hSubEx, hSubHw] using hItemR (j - l.length) hjr
    | fbin op m fty =>
      cases op with
      | mul =>
        cases fty with
        | f32 =>
          simp only [checkDotTree, Bool.and_eq_true, beq_iff_eq] at hchk
          obtain ⟨⟨⟨rfl, _⟩, _⟩, hnm⟩ := hchk
          simp only [dotPairs, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure] at hdp
          obtain ⟨_, _, w, hwa, _, hguard, heq⟩ := hdp
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          obtain ⟨va, vb, hva, hvb, hf⟩ := shiftVal_app2_some hnm hvD
          have hpair := hps (a, b) (List.mem_cons_self ..)
          obtain ⟨xa, xaHw, vaHw, haHw, hxaE, hxaH, hxaLo, hxaHi, hxaErr⟩ := hpair.1.2.2 va hva
          obtain ⟨xb, xbHw, vbHw, hbHw, hxbE, hxbH, hxbLo, hxbHi, hxbErr⟩ := hpair.2.2.2 vb hvb
          rw [evalVal_fbin_exact envS M0 .mul {} rfl .f32 va vb, exactLanes_scalar _ _ rfl,
            elem_of_ofVal (ty := .f32) rfl hxaE, elem_of_ofVal (ty := .f32) rfl hxbE, Option.bind_some, Option.bind_some] at hf
          simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
          refine ⟨[(xa, xb)], [(xaHw, xbHw)], rfl, rfl, by simp [FTy.fmt, FP.ofVal], ?_, ?_⟩
          · simp [dotLeftSum, hva, hxaE]
          · intro j hj
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0
            exact ⟨⟨vaHw, haHw, hxaH⟩, ⟨vbHw, hbHw, hxbH⟩, hxaLo, hxaHi, hxaErr, hxbLo, hxbHi, hxbErr⟩
        | _ => simp [checkDotTree] at hchk
      | _ => simp [checkDotTree] at hchk
    | _ => simp [checkDotTree] at hchk
  | app3 f c a b _ iha ihb =>
    intro ty ps hchk hdp hps vD hvD
    cases f <;> try (simp [checkDotTree] at hchk; done)
    simp only [checkDotTree, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hcNoR, hcNe⟩, hchkA⟩, hchkB⟩ := hchk
    simp only [dotPairs, Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure] at hdp
    obtain ⟨⟨ty1, l⟩, hdpA, ⟨ty2, r⟩, hdpB, _, hguard, heq⟩ := hdp
    dsimp only at hguard heq
    split_ifs at hguard with hEqs
    obtain ⟨rfl, hlenEq⟩ := hEqs
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hvD
    rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
    have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
    have hLenZip : ((l.zip r).map fun ((x, y), (x', y')) =>
        (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y')).length = l.length := by
      simp [hlenEq]
    split_ifs at hbr with h1
    · have hpsA : ∀ p ∈ l, ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 p.1 ∧
          ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 p.2 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjr : j < r.length := by omega
        have hmem : (SymTerm.app3 .selp c (l[j]'hj).1 (r[j]'hjr).1,
                     SymTerm.app3 .selp c (l[j]'hj).2 (r[j]'hjr).2) ∈
            (l.zip r).map fun ((x, y), (x', y')) => (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y') := by
          refine List.mem_map.mpr ⟨(l[j]'hj, r[j]'hjr), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [hj, hjr], by simp⟩
        have hpair := hps _ hmem
        constructor
        · refine ⟨hpair.1.1, hpair.1.2.1, fun vE hvE => ?_⟩
          have hsel : shiftVal sites unspecified envS envHw M0 (.app3 .selp c (l[j]'hj).1 (r[j]'hjr).1) = some vE := by
            simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c _ _) rfl rfl,
              readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
            have hcs : shiftVal sites unspecified envS envHw M0 c = some (.int 1) := by
              rw [shiftVal_of_noRounding hsh hcNoR hcNe, hcv, h1]
            simp only [shiftVal] at hcs hvE; simp [hcs, hvE]
          obtain ⟨ex, hw, vH, hhw, rest⟩ := hpair.1.2.2 vE hsel
          simp only [SymTerm.hwVal, hcvHw, h1, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at hhw
          exact ⟨ex, hw, vH, hhw, rest⟩
        · refine ⟨hpair.2.1, hpair.2.2.1, fun vE hvE => ?_⟩
          have hsel : shiftVal sites unspecified envS envHw M0 (.app3 .selp c (l[j]'hj).2 (r[j]'hjr).2) = some vE := by
            simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c _ _) rfl rfl,
              readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
            have hcs : shiftVal sites unspecified envS envHw M0 c = some (.int 1) := by
              rw [shiftVal_of_noRounding hsh hcNoR hcNe, hcv, h1]
            simp only [shiftVal] at hcs hvE; simp [hcs, hvE]
          obtain ⟨ex, hw, vH, hhw, rest⟩ := hpair.2.2.2 vE hsel
          simp only [SymTerm.hwVal, hcvHw, h1, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at hhw
          exact ⟨ex, hw, vH, hhw, rest⟩
      obtain ⟨psEx, psHw, hLE, hLH, hofD, hdlA, hItemA⟩ := iha hchkA hdpA hpsA vD hbr
      have hdlSelp : ∀ (ll rr : List (SymTerm × SymTerm)), ll.length = rr.length →
          dotLeftSum sites unspecified envS envHw M0
            ((ll.zip rr).map fun ((x, y), (x', y')) => (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y')) =
          dotLeftSum sites unspecified envS envHw M0 ll := by
        intro ll
        induction ll with
        | nil => intro rr hr; cases rr <;> simp at hr ⊢
        | cons pl tl ihll =>
          intro rr hr; cases rr with
          | nil => simp at hr
          | cons pr tr =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
            simp only [List.zip_cons_cons, List.map_cons, dotLeftSum, ihll tr hr]
            have hselEq : shiftVal sites unspecified envS envHw M0 (.app3 .selp c pl.1 pr.1) =
                shiftVal sites unspecified envS envHw M0 pl.1 := by
              simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c _ _) rfl rfl,
                readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
              have hcs : shiftVal sites unspecified envS envHw M0 c = some (.int 1) := by
                rw [shiftVal_of_noRounding hsh hcNoR hcNe, hcv, h1]
              simp only [shiftVal] at hcs; simp [hcs]
            rw [hselEq]
      refine ⟨psEx, psHw, hLE.trans hLenZip.symm, hLH.trans hLenZip.symm, hofD,
        (hdlSelp l r hlenEq).trans hdlA, fun j hj => ?_⟩
      have hjl : j < l.length := by rw [← hLenZip]; exact hj
      have hjr : j < r.length := by omega
      obtain ⟨⟨vHa, hHa, hofHa⟩, ⟨vHb, hHb, hofHb⟩, rest⟩ := hItemA j hjl
      refine ⟨⟨vHa, ?_, hofHa⟩, ⟨vHb, ?_, hofHb⟩, rest⟩
      · simp only [List.getElem_map, List.getElem_zip, SymTerm.hwVal, hcvHw, h1, ↓reduceIte,
          Option.bind_eq_bind, Option.bind_some]; exact hHa
      · simp only [List.getElem_map, List.getElem_zip, SymTerm.hwVal, hcvHw, h1, ↓reduceIte,
          Option.bind_eq_bind, Option.bind_some]; exact hHb
    · have hpsB : ∀ p ∈ r, ShiftDyHolds sites eA unspecified envS envHw M0 .fp32 p.1 ∧
          ShiftDyHolds sites eB unspecified envS envHw M0 .fp32 p.2 := by
        intro p hp
        obtain ⟨j, hjr, rfl⟩ := List.mem_iff_getElem.mp hp
        have hjl : j < l.length := by omega
        have hmem : (SymTerm.app3 .selp c (l[j]'hjl).1 (r[j]'hjr).1,
                     SymTerm.app3 .selp c (l[j]'hjl).2 (r[j]'hjr).2) ∈
            (l.zip r).map fun ((x, y), (x', y')) => (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y') := by
          refine List.mem_map.mpr ⟨(l[j]'hjl, r[j]'hjr), ?_, rfl⟩
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp [hjl, hjr], by simp⟩
        have hpair := hps _ hmem
        constructor
        · refine ⟨hpair.1.1, hpair.1.2.1, fun vE hvE => ?_⟩
          have hsel : shiftVal sites unspecified envS envHw M0 (.app3 .selp c (l[j]'hjl).1 (r[j]'hjr).1) = some vE := by
            simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c _ _) rfl rfl,
              readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
            have hcs : shiftVal sites unspecified envS envHw M0 c = some cv := by
              rw [shiftVal_of_noRounding hsh hcNoR hcNe, hcv]
            simp only [shiftVal] at hcs hvE; simp [hcs, h1, hvE]
          obtain ⟨ex, hw, vH, hhw, rest⟩ := hpair.1.2.2 vE hsel
          simp only [SymTerm.hwVal, hcvHw, h1, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at hhw
          exact ⟨ex, hw, vH, hhw, rest⟩
        · refine ⟨hpair.2.1, hpair.2.2.1, fun vE hvE => ?_⟩
          have hsel : shiftVal sites unspecified envS envHw M0 (.app3 .selp c (l[j]'hjl).2 (r[j]'hjr).2) = some vE := by
            simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c _ _) rfl rfl,
              readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
            have hcs : shiftVal sites unspecified envS envHw M0 c = some cv := by
              rw [shiftVal_of_noRounding hsh hcNoR hcNe, hcv]
            simp only [shiftVal] at hcs hvE; simp [hcs, h1, hvE]
          obtain ⟨ex, hw, vH, hhw, rest⟩ := hpair.2.2.2 vE hsel
          simp only [SymTerm.hwVal, hcvHw, h1, ↓reduceIte, Option.bind_eq_bind, Option.bind_some] at hhw
          exact ⟨ex, hw, vH, hhw, rest⟩
      obtain ⟨psEx, psHw, hLE, hLH, hofD, hdlB, hItemB⟩ := ihb hchkB hdpB hpsB vD hbr
      have hdlSelp : ∀ (ll rr : List (SymTerm × SymTerm)), ll.length = rr.length →
          dotLeftSum sites unspecified envS envHw M0
            ((ll.zip rr).map fun ((x, y), (x', y')) => (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y')) =
          dotLeftSum sites unspecified envS envHw M0 rr := by
        intro ll
        induction ll with
        | nil => intro rr hr; cases rr <;> simp at hr ⊢
        | cons pl tl ihll =>
          intro rr hr; cases rr with
          | nil => simp at hr
          | cons pr tr =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
            simp only [List.zip_cons_cons, List.map_cons, dotLeftSum, ihll tr hr]
            have hselEq : shiftVal sites unspecified envS envHw M0 (.app3 .selp c pl.1 pr.1) =
                shiftVal sites unspecified envS envHw M0 pr.1 := by
              simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c _ _) rfl rfl,
                readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind]
              have hcs : shiftVal sites unspecified envS envHw M0 c = some cv := by
                rw [shiftVal_of_noRounding hsh hcNoR hcNe, hcv]
              simp only [shiftVal] at hcs; simp [hcs, h1]
            rw [hselEq]
      have hLenZipR : ((l.zip r).map fun ((x, y), (x', y')) =>
          (SymTerm.app3 .selp c x x', SymTerm.app3 .selp c y y')).length = r.length := by
        rw [hLenZip, hlenEq]
      refine ⟨psEx, psHw, hLE.trans hLenZipR.symm, hLH.trans hLenZipR.symm, hofD,
        (hdlSelp l r hlenEq).trans hdlB, fun j hj => ?_⟩
      have hjr : j < r.length := by rw [← hLenZipR]; exact hj
      have hjl : j < l.length := by omega
      obtain ⟨⟨vHa, hHa, hofHa⟩, ⟨vHb, hHb, hofHb⟩, rest⟩ := hItemB j hjr
      refine ⟨⟨vHa, ?_, hofHa⟩, ⟨vHb, ?_, hofHb⟩, rest⟩
      · simp only [List.getElem_map, List.getElem_zip, SymTerm.hwVal, hcvHw, h1, ↓reduceIte,
          Option.bind_eq_bind, Option.bind_some]; exact hHa
      · simp only [List.getElem_map, List.getElem_zip, SymTerm.hwVal, hcvHw, h1, ↓reduceIte,
          Option.bind_eq_bind, Option.bind_some]; exact hHb
  | _ => intro _ _ hchk; simp [checkDotTree] at hchk

private theorem mapM_range_eq_of_getElem {α : Type*} {f : Nat → Option α} {xs : List α}
    (h : ∀ j (hj : j < xs.length), f j = some (xs[j]'hj)) :
    (List.range xs.length).mapM f = some xs := by
  have hgen : ∀ (k : Nat) (hk : k ≤ xs.length),
      (List.range k).mapM f = some (xs.take k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.mapM_append, ih (by omega)]
      simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
        h k (by omega), Option.bind_some, Option.some.injEq]
      rw [List.take_succ_eq_append_getElem (by omega)]
  simpa using hgen xs.length le_rfl

/-- Rule: calling a dot-product `familyDef` with an iteration-index invariant `Pk kv`. -/
theorem rule_shift_familyDot_uniform_k {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hwRuns : S.DefsRunWeight unspecified envS0 envHw0 envW M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {ty : FTy} {ps : List (SymTerm × SymTerm)}
    (hty : ty = .bf16 ∨ ty = .f16)
    (hchk : checkDotTree d.body = true)
    (hdp : dotPairs d.body = some (ty, ps))
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {eA eB : DyEst}
    (hA0 : (eA.rel.nonneg && eA.abs.nonneg) = true)
    (hB0 : (eB.rel.nonneg && eB.abs.nonneg) = true)
    (Pk : ℤ → Prop)
    (hk : ∀ kv : ℤ, kArg.evalVal envHw M0 = some (.int kv) → Pk kv)
    (hpairs : ∀ tv kv : ℤ, Pk kv → ∀ isv : List ℤ, isv.length = d.indices.length →
      ∀ p ∈ ps,
        ShiftDyHolds S.shiftSites eA unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 .fp32 p.1 ∧
        ShiftDyHolds S.shiftSites eB unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 .fp32 p.2) :
    UniformDotBoundsHolds S.shiftSites ty ps.length eA eB unspecified envS envHw envW M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  simp only [Bool.and_eq_true] at hA0 hB0
  refine ⟨hty, Dy.nonneg_sound hA0.1, Dy.nonneg_sound hA0.2,
    Dy.nonneg_sound hB0.1, Dy.nonneg_sound hB0.2, fun vD hvD => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvD
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvD
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvD
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvD
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hvD
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hvD
        cases vt <;> try (simp at hvD)
        cases vk <;> try (simp at hvD)
        rename_i tv kv
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
            hshRuns.2.1 d hd tv kv isv hlen] at hvD
        obtain ⟨psEx, psHw, hLE, hLH, hofD, hdl, hItem⟩ :=
          shiftVal_dotTree_eval (hsh0.envAtIndices d.depth tv kv d.indices isv) hchk hdp
            (hpairs tv kv (hk kv hkE) isv hlen) vD hvD
        obtain ⟨⟨code, hcode, htyAt⟩, hlenAt, hfacAt⟩ := (hruns.2.2.2.2.2.2.1 d hd).1 ty ps hdp
        have hHwProds : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwProducts
            unspecified envHw M0 = some (ty, psHw) := by
          have hToNat : Int.toNat (ps.length : ℤ) = ps.length := rfl
          rcases hty with rfl | rfl <;> simp [dotTyCode] at hcode <;> subst hcode <;>
            (simp only [SymTerm.hwProducts, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
              hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH,
              hagH (.familyDotTyAt d.group d.site d.part) rfl, htyAt,
              hagH (.familyDotLenAt d.group d.site d.part) rfl, hlenAt,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def, hToNat,
              reduceCtorEq, ↓reduceIte, show (1 : ℤ) ≠ 0 by omega];
             rw [show (List.range ps.length).mapM _ = some psHw from by
               rw [← hLH]
               apply mapM_range_eq_of_getElem
               intro j hj
               have hjp : j < ps.length := by omega
               obtain ⟨⟨vHa, hHa, hofHa⟩, ⟨vHb, hHb, hofHb⟩, _⟩ := hItem j hjp
               have hf := hfacAt tv kv isv hlen j hjp
               rw [hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) rfl, hf.1, hHa,
                   hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) rfl, hf.2, hHb]
               simp [hofHa, hofHb]]; rfl)
        refine ⟨psEx, psHw, hLE, hLH, hHwProds, hofD, fun j hj => (hItem j hj).2.2, ?_⟩
        intro tv' kv' isv' htv' hkv' hisv'
        rw [shiftVal_of_noRounding hsh htNoR htNe, htE, Option.some.injEq, Val.int.injEq] at htv'; subst htv'
        rw [shiftVal_of_noRounding hsh hkNoR hkNe, hkE, Option.some.injEq, Val.int.injEq] at hkv'; subst hkv'
        rw [hiE, Option.some.injEq] at hisv'; subst hisv'
        rw [hwRuns.2.1 d hd ty ps hdp tv kv isv hlen, hdl]

/-- Rule: calling a dot-product `familyDef` (`dotPairs d.body = some (ty, ps)`) yields
`UniformDotBoundsHolds` for `ty`, `ps.length`, `(eA, eB)`. -/
theorem rule_shift_familyDot_uniform {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hwRuns : S.DefsRunWeight unspecified envS0 envHw0 envW M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {ty : FTy} {ps : List (SymTerm × SymTerm)}
    (hty : ty = .bf16 ∨ ty = .f16)
    (hchk : checkDotTree d.body = true)
    (hdp : dotPairs d.body = some (ty, ps))
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {eA eB : DyEst}
    (hA0 : (eA.rel.nonneg && eA.abs.nonneg) = true)
    (hB0 : (eB.rel.nonneg && eB.abs.nonneg) = true)
    (hpairs : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ∀ p ∈ ps,
        ShiftDyHolds S.shiftSites eA unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 .fp32 p.1 ∧
        ShiftDyHolds S.shiftSites eB unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 .fp32 p.2) :
    UniformDotBoundsHolds S.shiftSites ty ps.length eA eB unspecified envS envHw envW M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  simp only [Bool.and_eq_true] at hA0 hB0
  refine ⟨hty, Dy.nonneg_sound hA0.1, Dy.nonneg_sound hA0.2,
    Dy.nonneg_sound hB0.1, Dy.nonneg_sound hB0.2, fun vD hvD => ?_⟩
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvD
  have htEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh htNoR htNe
  have hkEq := shiftVal_of_noRounding (sites := S.shiftSites) (unspecified := unspecified) (M0 := M0) hsh hkNoR hkNe
  simp only [shiftVal] at htEq hkEq
  rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvD
  cases htE : tArg.evalVal envHw M0 with
  | none => simp [htE] at hvD
  | some vt =>
    cases hkE : kArg.evalVal envHw M0 with
    | none => simp [htE, hkE] at hvD
    | some vk =>
      cases hiE : iArg.indexInts envS with
      | none => simp [htE, hkE, hiE] at hvD
      | some isv =>
        simp only [htE, hkE, hiE, Option.bind_some] at hvD
        cases vt <;> try (simp at hvD)
        cases vk <;> try (simp at hvD)
        rename_i tv kv
        have hlen := indexInts_length_eq hiLen hiE
        have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
        rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
            hshRuns.2.1 d hd tv kv isv hlen] at hvD
        obtain ⟨psEx, psHw, hLE, hLH, hofD, hdl, hItem⟩ :=
          shiftVal_dotTree_eval (hsh0.envAtIndices d.depth tv kv d.indices isv) hchk hdp
            (hpairs tv kv isv hlen) vD hvD
        obtain ⟨⟨code, hcode, htyAt⟩, hlenAt, hfacAt⟩ := (hruns.2.2.2.2.2.2.1 d hd).1 ty ps hdp
        have hHwProds : (SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg).hwProducts
            unspecified envHw M0 = some (ty, psHw) := by
          have hTyDec : (if code = 0 then some FTy.f16 else if code = 1 then some FTy.bf16 else none) = some ty := by
            rcases hty with rfl | rfl <;> simp [dotTyCode] at hcode <;> subst hcode <;> rfl
          have hToNat : Int.toNat (ps.length : ℤ) = ps.length := rfl
          rcases hty with rfl | rfl <;> simp [dotTyCode] at hcode <;> subst hcode <;>
            (simp only [SymTerm.hwProducts, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
              hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH,
              hagH (.familyDotTyAt d.group d.site d.part) rfl, htyAt,
              hagH (.familyDotLenAt d.group d.site d.part) rfl, hlenAt,
              Option.bind_eq_bind, Option.bind_some, Option.pure_def, hToNat,
              reduceCtorEq, ↓reduceIte, show (1 : ℤ) ≠ 0 by omega];
             rw [show (List.range ps.length).mapM _ = some psHw from by
               rw [← hLH]
               apply mapM_range_eq_of_getElem
               intro j hj
               have hjp : j < ps.length := by omega
               obtain ⟨⟨vHa, hHa, hofHa⟩, ⟨vHb, hHb, hofHb⟩, _⟩ := hItem j hjp
               have hf := hfacAt tv kv isv hlen j hjp
               rw [hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j false) rfl, hf.1, hHa,
                   hagH (.familyDotFactorHwAt d.group d.site d.part tv kv isv j true) rfl, hf.2, hHb]
               simp [hofHa, hofHb]]; rfl)
        refine ⟨psEx, psHw, hLE, hLH, hHwProds, hofD, fun j hj => (hItem j hj).2.2, ?_⟩
        intro tv' kv' isv' htv' hkv' hisv'
        rw [shiftVal_of_noRounding hsh htNoR htNe, htE, Option.some.injEq, Val.int.injEq] at htv'; subst htv'
        rw [shiftVal_of_noRounding hsh hkNoR hkNe, hkE, Option.some.injEq, Val.int.injEq] at hkv'; subst hkv'
        rw [hiE, Option.some.injEq] at hisv'; subst hisv'
        rw [hwRuns.2.1 d hd ty ps hdp tv kv isv hlen, hdl]

private theorem uniform_dot_error_sum {n : Nat} {eA eB : DyEst} {psEx psHw : List (𝕜 × 𝕜)}
    (hLE : psEx.length = n) (hLH : psHw.length = n)
    (hA0 : (0 : 𝕜) ≤ eA.rel.toField ∧ (0 : 𝕜) ≤ eA.abs.toField)
    (hB0 : (0 : 𝕜) ≤ eB.rel.toField ∧ (0 : 𝕜) ≤ eB.abs.toField)
    (hItem : ∀ j (hj : j < n),
      eA.lo.toField ≤ (psEx[j]'(by omega)).1 ∧ (psEx[j]'(by omega)).1 ≤ eA.hi.toField ∧
      |(psHw[j]'(by omega)).1 - (psEx[j]'(by omega)).1| ≤
        eA.rel.toField * |(psEx[j]'(by omega)).1| + eA.abs.toField ∧
      eB.lo.toField ≤ (psEx[j]'(by omega)).2 ∧ (psEx[j]'(by omega)).2 ≤ eB.hi.toField ∧
      |(psHw[j]'(by omega)).2 - (psEx[j]'(by omega)).2| ≤
        eB.rel.toField * |(psEx[j]'(by omega)).2| + eB.abs.toField) :
    let errA : 𝕜 := eA.rel.toField * eA.size.toField + eA.abs.toField
    let errB : 𝕜 := eB.rel.toField * eB.size.toField + eB.abs.toField
    let hwSzA : 𝕜 := eA.size.toField + errA
    let hwSzB : 𝕜 := eB.size.toField + errB
    let pLo : 𝕜 := (((eA.lo.mul eB.lo).min (eA.lo.mul eB.hi)).min ((eA.hi.mul eB.lo).min (eA.hi.mul eB.hi))).toField
    let pHi : 𝕜 := (((eA.lo.mul eB.lo).max (eA.lo.mul eB.hi)).max ((eA.hi.mul eB.lo).max (eA.hi.mul eB.hi))).toField
    (∀ p ∈ psHw, |p.1| ≤ hwSzA ∧ |p.2| ≤ hwSzB) ∧
    (psHw.map fun p => |p.1 * p.2|).sum ≤ (n : 𝕜) * (hwSzA * hwSzB) ∧
    (n : 𝕜) * pLo ≤ (psEx.map fun p => p.1 * p.2).sum ∧
    (psEx.map fun p => p.1 * p.2).sum ≤ (n : 𝕜) * pHi ∧
    |(psHw.map fun p => p.1 * p.2).sum - (psEx.map fun p => p.1 * p.2).sum| ≤
      (n : 𝕜) * (errA * hwSzB + eA.size.toField * errB) := by
  intro errA errB hwSzA hwSzB pLo pHi
  have hSzA0 : (0 : 𝕜) ≤ eA.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hSzB0 : (0 : 𝕜) ≤ eB.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hErrA0 : 0 ≤ errA := by positivity [hA0.1, hA0.2]
  have hErrB0 : 0 ≤ errB := by positivity [hB0.1, hB0.2]
  have hHwSzA0 : 0 ≤ hwSzA := by linarith
  have hHwSzB0 : 0 ≤ hwSzB := by linarith
  have hPerIdx : ∀ j (hj : j < n),
      |(psHw[j]'(by omega)).1| ≤ hwSzA ∧ |(psHw[j]'(by omega)).2| ≤ hwSzB ∧
      |(psHw[j]'(by omega)).1 * (psHw[j]'(by omega)).2| ≤ hwSzA * hwSzB ∧
      pLo ≤ (psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2 ∧
      (psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2 ≤ pHi ∧
      |(psHw[j]'(by omega)).1 * (psHw[j]'(by omega)).2 -
       (psEx[j]'(by omega)).1 * (psEx[j]'(by omega)).2| ≤
        errA * hwSzB + eA.size.toField * errB := by
    intro j hj
    obtain ⟨haLo, haHi, haErr, hbLo, hbHi, hbErr⟩ := hItem j hj
    set xa := (psEx[j]'(by omega)).1; set xb := (psEx[j]'(by omega)).2
    set ha := (psHw[j]'(by omega)).1; set hb := (psHw[j]'(by omega)).2
    have hxaSz : |xa| ≤ eA.size.toField := DyEst.abs_le_size haLo haHi
    have hxbSz : |xb| ≤ eB.size.toField := DyEst.abs_le_size hbLo hbHi
    have haErr' : |ha - xa| ≤ errA := by
      have := mul_le_mul_of_nonneg_left hxaSz hA0.1; linarith
    have hbErr' : |hb - xb| ≤ errB := by
      have := mul_le_mul_of_nonneg_left hxbSz hB0.1; linarith
    have hhaSz : |ha| ≤ hwSzA := by
      have := abs_sub_abs_le_abs_sub ha xa; linarith
    have hhbSz : |hb| ≤ hwSzB := by
      have := abs_sub_abs_le_abs_sub hb xb; linarith
    have hProd : pLo ≤ xa * xb ∧ xa * xb ≤ pHi := by
      have hm := mul_corners_field haLo haHi hbLo hbHi
      simpa [pLo, pHi, Dy.toField_min, Dy.toField_max, Dy.toField_mul] using hm
    have hDiff : |ha * hb - xa * xb| ≤ errA * hwSzB + eA.size.toField * errB := by
      have heq : ha * hb - xa * xb = (ha - xa) * hb + xa * (hb - xb) := by ring
      rw [heq]
      have h1 := abs_add_le ((ha - xa) * hb) (xa * (hb - xb))
      rw [abs_mul, abs_mul] at h1
      have h2 := mul_le_mul haErr' hhbSz (abs_nonneg _) hErrA0
      have h3 := mul_le_mul hxaSz hbErr' (abs_nonneg _) hSzA0
      linarith
    exact ⟨hhaSz, hhbSz, by rw [abs_mul]; exact mul_le_mul hhaSz hhbSz (abs_nonneg _) hHwSzA0,
      hProd.1, hProd.2, hDiff⟩
  have hLists : ∀ (k : Nat) (l1 l2 : List (𝕜 × 𝕜)) (h1 : l1.length = k) (h2 : l2.length = k),
      (∀ j (hj : j < k),
        |(l2[j]'(by omega)).1 * (l2[j]'(by omega)).2| ≤ hwSzA * hwSzB ∧
        pLo ≤ (l1[j]'(by omega)).1 * (l1[j]'(by omega)).2 ∧
        (l1[j]'(by omega)).1 * (l1[j]'(by omega)).2 ≤ pHi ∧
        |(l2[j]'(by omega)).1 * (l2[j]'(by omega)).2 -
         (l1[j]'(by omega)).1 * (l1[j]'(by omega)).2| ≤
          errA * hwSzB + eA.size.toField * errB) →
      (l2.map fun p => |p.1 * p.2|).sum ≤ (k : 𝕜) * (hwSzA * hwSzB) ∧
      (k : 𝕜) * pLo ≤ (l1.map fun p => p.1 * p.2).sum ∧
      (l1.map fun p => p.1 * p.2).sum ≤ (k : 𝕜) * pHi ∧
      |(l2.map fun p => p.1 * p.2).sum - (l1.map fun p => p.1 * p.2).sum| ≤
        (k : 𝕜) * (errA * hwSzB + eA.size.toField * errB) := by
    intro k
    induction k with
    | zero =>
      intro l1 l2 h1 h2 _
      cases l1 <;> cases l2 <;> simp at h1 h2 ⊢
    | succ k ih =>
      intro l1 l2 h1 h2 hP
      cases l1 with
      | nil => simp at h1
      | cons a1 t1 =>
        cases l2 with
        | nil => simp at h2
        | cons a2 t2 =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
          obtain ⟨hH1, hH2, hH3, hH4⟩ := hP 0 (Nat.zero_lt_succ k)
          simp only [List.getElem_cons_zero] at hH1 hH2 hH3 hH4
          obtain ⟨hT1, hT2, hT3, hT4⟩ := ih t1 t2 h1 h2 (fun j hj => hP (j + 1) (Nat.succ_lt_succ hj))
          simp only [List.map_cons, List.sum_cons, Nat.cast_succ, add_mul, one_mul]
          refine ⟨by linarith, by linarith, by linarith, ?_⟩
          have htri := abs_add_le (a2.1 * a2.2 - a1.1 * a1.2)
            ((t2.map fun p => p.1 * p.2).sum - (t1.map fun p => p.1 * p.2).sum)
          rw [show (a2.1 * a2.2 - a1.1 * a1.2) +
            ((t2.map fun p => p.1 * p.2).sum - (t1.map fun p => p.1 * p.2).sum) =
            (a2.1 * a2.2 + (t2.map fun p => p.1 * p.2).sum) -
            (a1.1 * a1.2 + (t1.map fun p => p.1 * p.2).sum) by ring] at htri
          linarith
  obtain ⟨hS1, hS2, hS3, hS4⟩ := hLists n psEx psHw hLE hLH (fun j hj => (hPerIdx j hj).2.2)
  refine ⟨fun p hp => ?_, hS1, hS2, hS3, hS4⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  exact ⟨(hPerIdx j (by omega)).1, (hPerIdx j (by omega)).2.1⟩
where
  mul_corners_field {a b c d x y : 𝕜} (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d) :
      min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    have hline : ∀ k p q t : 𝕜, p ≤ t → t ≤ q → min (k * p) (k * q) ≤ k * t ∧ k * t ≤ max (k * p) (k * q) := by
      intro k p q t hp hq
      rcases le_total 0 k with hk | hk
      · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hp hk),
          le_max_of_le_right (mul_le_mul_of_nonneg_left hq hk)⟩
      · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hq hk),
          le_max_of_le_left (mul_le_mul_of_nonpos_left hp hk)⟩
    obtain ⟨h1, h2⟩ := hline y a b x hax hxb
    obtain ⟨h3, h4⟩ := hline a c d y hcy hyd
    obtain ⟨h5, h6⟩ := hline b c d y hcy hyd
    rw [mul_comm y a, mul_comm y b, mul_comm y x] at h1 h2
    exact ⟨(min_le_min h3 h5).trans h1, h2.trans (max_le_max h4 h6)⟩

/-- Rule: TensorCore `mmaAcc c d` (`FDA(25)`) for `ShiftDyHolds` using `abs_fusedDotAdd_sub_le`. -/
theorem rule_shift_mmaAcc_dy {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    {ty : FTy} {n : Nat} {c d : SymTerm} {ec eA eB out : DyEst}
    (hchk : checkMmaAccUniform ty n ec eA eB out = true)
    (hc : ShiftDyHolds sites ec unspecified envS envHw M0 .fp32 c)
    (hd : UniformDotBoundsHolds sites ty n eA eB unspecified envS envHw envW M0 d) :
    ShiftDyHolds sites out unspecified envS envHw M0 .fp32 (.app2 .mmaAcc c d) := by
  unfold checkMmaAccUniform at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, DyEst.valid] at hchk
  obtain ⟨⟨⟨⟨⟨htyB, ⟨⟨hecR, hecA⟩, _⟩⟩, ⟨⟨heAR, heAA⟩, _⟩⟩, ⟨⟨heBR, heBA⟩, _⟩⟩, hMaxF⟩, hWeak⟩ := hchk
  apply rule_shift_weaken hWeak
  have hAcc0 : (0 : 𝕜) ≤
      (((((((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).add (Dy.pow2 (-23))).mul
          ((ec.size.add ((ec.rel.mul ec.size).add ec.abs)).add ((Dy.ofInt n).mul ((eA.size.add ((eA.rel.mul eA.size).add eA.abs)).mul (eB.size.add ((eB.rel.mul eB.size).add eB.abs)))))).add
        (((((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).mul
          ((Dy.pow2 FloatFormat.fp32.emin).max (((Dy.pow2 ty.fmt.emin).mul ((eA.size.add ((eA.rel.mul eA.size).add eA.abs)).add (eB.size.add ((eB.rel.mul eB.size).add eB.abs)))).add ((Dy.pow2 ty.fmt.emin).mul (Dy.pow2 ty.fmt.emin))))).add
          (Dy.pow2 (-148)))).add
        (((ec.rel.mul ec.size).add ec.abs).add ((Dy.ofInt n).mul ((((eA.rel.mul eA.size).add eA.abs).mul (eB.size.add ((eB.rel.mul eB.size).add eB.abs))).add (eA.size.mul ((eB.rel.mul eB.size).add eB.abs)))))).toField := by
    have h1 : (0 : 𝕜) ≤ ec.size.toField := by unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
    have h2 : (0 : 𝕜) ≤ eA.size.toField := by unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
    have h3 : (0 : 𝕜) ≤ eB.size.toField := by unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2, Dy.toField_ofInt, Dy.toField_max]
    have hpad0 : (0 : 𝕜) ≤ max ((2 : 𝕜) ^ FloatFormat.fp32.emin)
        ((2 : 𝕜) ^ ty.fmt.emin *
          ((eA.size.toField + (eA.rel.toField * eA.size.toField + eA.abs.toField)) +
           (eB.size.toField + (eB.rel.toField * eB.size.toField + eB.abs.toField))) +
         (2 : 𝕜) ^ ty.fmt.emin * (2 : 𝕜) ^ ty.fmt.emin) :=
      le_max_of_le_left (zpow_pos (by norm_num) _).le
    positivity [hc.1, hc.2.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1]
  refine ⟨by simp, hAcc0, fun vE hvE => ?_⟩
  obtain ⟨vc, vd, hvc, hvd, hf⟩ := shiftVal_app2_some rfl hvE
  obtain ⟨cEx, cHw, vcHw, hcHw, hcOfE, hcOfH, hcLo, hcHi, hcErr⟩ := hc.2.2 vc hvc
  obtain ⟨psEx, psHw, hLE, hLH, hdHw, hdOfE, hItem, _⟩ := hd.2.2.2.2.2 vd hvd
  rw [evalVal_mmaAcc_eq_fadd, evalVal_fbin_exact envS M0 .add {} rfl .f32 vc vd,
    exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hcOfE, elem_of_ofVal (ty := .f32) rfl hdOfE,
    Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  obtain ⟨hHwAB, hHwProdSum, hExLo, hExHi, hOpProd⟩ :=
    uniform_dot_error_sum hLE hLH ⟨hd.2.1, hd.2.2.1⟩ ⟨hd.2.2.2.1, hd.2.2.2.2.1⟩ hItem
  have hcSz : |cEx| ≤ ec.size.toField := DyEst.abs_le_size hcLo hcHi
  have hcErr' : |cHw - cEx| ≤ ec.rel.toField * ec.size.toField + ec.abs.toField := by
    have := mul_le_mul_of_nonneg_left hcSz hc.1; linarith
  have hcHwSz : |cHw| ≤ ec.size.toField + (ec.rel.toField * ec.size.toField + ec.abs.toField) := by
    have := abs_sub_abs_le_abs_sub cHw cEx; linarith
  set errA : 𝕜 := eA.rel.toField * eA.size.toField + eA.abs.toField
  set errB : 𝕜 := eB.rel.toField * eB.size.toField + eB.abs.toField
  set hwSzA : 𝕜 := eA.size.toField + errA
  set hwSzB : 𝕜 := eB.size.toField + errB
  set pad : 𝕜 := max ((2 : 𝕜) ^ FloatFormat.fp32.emin)
    ((2 : 𝕜) ^ ty.fmt.emin * (hwSzA + hwSzB) + (2 : 𝕜) ^ ty.fmt.emin * (2 : 𝕜) ^ ty.fmt.emin)
  have hFda := abs_fusedDotAdd_sub_le 25 ty cHw psHw hwSzA hwSzB pad
    (fun p hp => (hHwAB p hp).1) (fun p hp => (hHwAB p hp).2)
    (le_max_left _ _) (le_max_right _ _)
  rw [hLH] at hFda
  have hFp32P : (FloatFormat.fp32.p : ℤ) = 24 := by decide
  have hFp32Emin : FloatFormat.fp32.emin = -126 := by decide
  rw [hFp32P, hFp32Emin] at hFda
  set fdaVal : 𝕜 := fusedDotAdd 25 ty cHw psHw
  set exSum : 𝕜 := cEx + (psEx.map fun p => p.1 * p.2).sum
  set hwSum : 𝕜 := cHw + (psHw.map fun p => p.1 * p.2).sum
  have hTri1 : |fdaVal - exSum| ≤ |fdaVal - hwSum| + |hwSum - exSum| := by
    have := abs_add_le (fdaVal - hwSum) (hwSum - exSum)
    rwa [sub_add_sub_cancel] at this
  have hOpTotal : |hwSum - exSum| ≤ (ec.rel.toField * ec.size.toField + ec.abs.toField) +
      (n : 𝕜) * (errA * hwSzB + eA.size.toField * errB) := by
    have heq : hwSum - exSum = (cHw - cEx) + ((psHw.map fun p => p.1 * p.2).sum - (psEx.map fun p => p.1 * p.2).sum) := by
      simp [hwSum, exSum]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith)
  set absDy := ((((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23))) |>.add (Dy.pow2 (-23))).mul
      (((ec.size.add ((ec.rel.mul ec.size).add ec.abs)).add ((Dy.ofInt n).mul ((eA.size.add ((eA.rel.mul eA.size).add eA.abs)).mul (eB.size.add ((eB.rel.mul eB.size).add eB.abs))))))).add
      (((((Dy.ofInt (n + 1)).mul (Dy.pow2 (-25))).mul (Dy.one.add (Dy.pow2 (-23)))).mul
        ((Dy.pow2 FloatFormat.fp32.emin).max (((Dy.pow2 ty.fmt.emin).mul ((eA.size.add ((eA.rel.mul eA.size).add eA.abs)).add (eB.size.add ((eB.rel.mul eB.size).add eB.abs)))).add ((Dy.pow2 ty.fmt.emin).mul (Dy.pow2 ty.fmt.emin))))).add
        (Dy.pow2 (-148))) |>.add
      (((ec.rel.mul ec.size).add ec.abs).add ((Dy.ofInt n).mul ((((eA.rel.mul eA.size).add eA.abs).mul (eB.size.add ((eB.rel.mul eB.size).add eB.abs))).add (eA.size.mul ((eB.rel.mul eB.size).add eB.abs)))))
  have hSub2 : (2 : 𝕜) ^ (-149 : ℤ) + (2 : 𝕜) ^ (-149 : ℤ) = (2 : 𝕜) ^ (-148 : ℤ) := by norm_num
  have hFdaDiff : |fdaVal - exSum| + (2 : 𝕜) ^ (-149 : ℤ) ≤ absDy.toField := by
    have hCoef0 : (0 : 𝕜) ≤ ((n : 𝕜) + 1) * (2 : 𝕜) ^ (-25 : ℤ) * (1 + (2 : 𝕜) ^ (-23 : ℤ)) + (2 : 𝕜) ^ (-23 : ℤ) := by
      positivity
    have hSizeLe : |cHw| + (psHw.map fun p => |p.1 * p.2|).sum ≤
        (ec.size.toField + (ec.rel.toField * ec.size.toField + ec.abs.toField)) + (n : 𝕜) * (hwSzA * hwSzB) := by
      linarith
    have hMul := mul_le_mul_of_nonneg_left hSizeLe hCoef0
    have hCast : ((↑(n + 1) : ℤ) : 𝕜) = (n : 𝕜) + 1 := by push_cast; ring
    simp only [absDy, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Dy.toField_max, hCast, Nat.cast_add, Nat.cast_one, Int.cast_natCast]
    norm_num at hFda hMul ⊢
    linarith [hFda, hMul, hTri1, hOpTotal]
  set loDy := ec.lo.add ((Dy.ofInt n).mul (((eA.lo.mul eB.lo).min (eA.lo.mul eB.hi)).min ((eA.hi.mul eB.lo).min (eA.hi.mul eB.hi))))
  set hiDy := ec.hi.add ((Dy.ofInt n).mul (((eA.lo.mul eB.lo).max (eA.lo.mul eB.hi)).max ((eA.hi.mul eB.lo).max (eA.hi.mul eB.hi))))
  have hExLo' : loDy.toField ≤ exSum := by
    simp only [loDy, exSum, Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]; linarith
  have hExHi' : exSum ≤ hiDy.toField := by
    simp only [hiDy, exSum, Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast]; linarith
  have hFdaMax : |fdaVal| ≤ FloatFormat.fp32.maxFinite := by
    have hExSz : |exSum| ≤ (loDy.abs.max hiDy.abs).toField :=
      DyEst.abs_le_size (e := ⟨Dy.zero, absDy, loDy, hiDy⟩) hExLo' hExHi'
    have hMaxK := Dy.le_sound (𝕜 := 𝕜) hMaxF
    rw [Dy.toField_add, Dy.maxFinite_toField] at hMaxK
    have htri := abs_sub_abs_le_abs_sub fdaVal exSum
    have h2pos : (0 : 𝕜) ≤ (2 : 𝕜) ^ (-149 : ℤ) := by positivity
    linarith
  obtain ⟨rHw, hrHw⟩ := fit_some_of_abs_le .f32 false hFdaMax
  have hFitErr := fit_exact_le .f32 false hFdaMax hrHw
  have hSubEq : ((Dy.flushEta .fp32 false).toField : 𝕜) = (2 : 𝕜) ^ (-149 : ℤ) := by
    rw [Dy.flushEta_toField]; simp [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hSubEq] at hFitErr
  have hHwAcc : (SymTerm.app2 .mmaAcc c d).hwVal unspecified envHw M0 = some (.num .fp32 rHw) := by
    have hrHw' : FP.fit .f32 {} ((fusedDotAdd 25 ty cHw psHw : 𝕜) : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) := by
      simpa [fdaVal, show ({ ftz := false } : FMods) = {} from rfl] using hrHw
    simp only [SymTerm.hwVal, hcHw, hcOfH, ExtReal.toReal?_coe, hdHw, htc.ofHalf ty cHw psHw hd.1,
      Option.bind_eq_bind, Option.bind_some, hrHw', Option.map_some]
  refine ⟨exSum, rHw, .num .fp32 rHw, hHwAcc, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal], hExLo', hExHi', ?_⟩
  have htri := abs_sub_le rHw fdaVal exSum
  simp only [Dy.toField_zero, zero_mul, zero_add]
  linarith

/-! ### Deterministic Weighted-Average Accumulation (`AvgHolds`) -/

/-- Weighted-average error invariant binding `shiftVal`, `hwVal`, and deterministic `weightSumVal`. -/
def AvgHolds (sites : List Nat) (κ lam V τ Lmax : Dy) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (envW : Var → Option 𝕜) (M0 : Mem 𝕜) (t : SymTerm) : Prop :=
  (0 : 𝕜) ≤ κ.toField ∧ (0 : 𝕜) ≤ lam.toField ∧ (0 : 𝕜) ≤ V.toField ∧
  (0 : 𝕜) ≤ τ.toField ∧ (0 : 𝕜) ≤ Lmax.toField ∧
  ∀ vE : Val 𝕜, shiftVal sites unspecified envS envHw M0 t = some vE →
    ∃ (oE oH W S : 𝕜) (vH : Val 𝕜),
      t.hwVal unspecified envHw M0 = some vH ∧
      FP.ofVal .fp32 vE = some (oE : ExtReal 𝕜) ∧
      FP.ofVal .fp32 vH = some (oH : ExtReal 𝕜) ∧
      weightSumVal sites unspecified envS envHw envW M0 t = some W ∧
      0 ≤ W ∧ W ≤ Lmax.toField ∧
      0 ≤ S ∧ |oE| ≤ S ∧ S ≤ V.toField * W ∧
      |oH - oE| ≤ κ.toField * S + lam.toField * W + τ.toField

theorem rule_shift_avgWeaken {sites : List Nat} {κ1 lam1 V1 τ1 Lm1 κ2 lam2 V2 τ2 Lm2 : Dy}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜}
    {M0 : Mem 𝕜} {t : SymTerm}
    (hchk : checkAvgWeaken κ1 lam1 V1 τ1 Lm1 κ2 lam2 V2 τ2 Lm2 = true)
    (h : AvgHolds sites κ1 lam1 V1 τ1 Lm1 unspecified envS envHw envW M0 t) :
    AvgHolds sites κ2 lam2 V2 τ2 Lm2 unspecified envS envHw envW M0 t := by
  simp only [checkAvgWeaken, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, hl2⟩, hv2⟩, ht2⟩, hlm2⟩, hkLe⟩, hlLe⟩, hvLe⟩, htLe⟩, hlmLe⟩ := hchk
  refine ⟨Dy.nonneg_sound hk2, Dy.nonneg_sound hl2, Dy.nonneg_sound hv2,
          Dy.nonneg_sound ht2, Dy.nonneg_sound hlm2, fun vE hv => ?_⟩
  obtain ⟨oE, oH, W, S, vH, hhw, hofE, hofH, hW, hW0, hWLe, hS0, hoES, hSVW, herr⟩ := h.2.2.2.2.2 vE hv
  refine ⟨oE, oH, W, S, vH, hhw, hofE, hofH, hW, hW0, hWLe.trans (Dy.le_sound hlmLe), hS0, hoES,
    hSVW.trans (mul_le_mul_of_nonneg_right (Dy.le_sound hvLe) hW0), ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hkLe) hS0
  have h2 := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hlLe) hW0
  have h3 := Dy.le_sound (𝕜 := 𝕜) htLe
  linarith

/-- Rule: exact-condition `selp` for `AvgHolds`. -/
theorem rule_shift_avgSelpExact {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    {κa lama Va τa Lma κb lamb Vb τb Lmb κo lamo Vo τo Lmo : Dy}
    (hchkA : checkAvgWeaken κa lama Va τa Lma κo lamo Vo τo Lmo = true)
    (hchkB : checkAvgWeaken κb lamb Vb τb Lmb κo lamo Vo τo Lmo = true)
    (ha : AvgHolds sites κa lama Va τa Lma unspecified envS envHw envW M0 a)
    (hb : AvgHolds sites κb lamb Vb τb Lmb unspecified envS envHw envW M0 b) :
    AvgHolds sites κo lamo Vo τo Lmo unspecified envS envHw envW M0 (.app3 .selp c a b) := by
  have ha' := rule_shift_avgWeaken hchkA ha
  have hb' := rule_shift_avgWeaken hchkB hb
  refine ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1, ha'.2.2.2.2.1, fun vE hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := shiftVal_selp_some hv
  have hcvOrig := hcv
  rw [shiftVal_of_noRounding hsh hcNoR hcNe] at hcv
  have hcvHw : c.hwVal unspecified envHw M0 = some cv := by rw [hwVal_eq_evalVal _ _ _ _ hcNoR, hcv]
  split_ifs at hbr with h1
  · obtain ⟨oE, oH, W, S, vH, hhw, hofE, hofH, hW, rest⟩ := ha'.2.2.2.2.2 vE hbr
    exact ⟨oE, oH, W, S, vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH,
      by simp [weightSumVal, hcvOrig, h1, hW], rest⟩
  · obtain ⟨oE, oH, W, S, vH, hhw, hofE, hofH, hW, rest⟩ := hb'.2.2.2.2.2 vE hbr
    exact ⟨oE, oH, W, S, vH, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH,
      by simp [weightSumVal, hcvOrig, h1, hW], rest⟩

/-- Rule: scaling a weighted-average accumulator `O * s` (`s ≥ 0`) preserves `AvgHolds`. -/
theorem rule_shift_avgMul {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    {m : FMods} (hrnd : m.rnd = none) (hsat : m.sat = false)
    {o s : SymTerm} (hnm : readsMath (.app2 (.fbin .mul m .f32) o s) = false)
    {κ lam V τ Lm : Dy} {es : DyEst} {κo lamo Vo τo Lmo : Dy}
    (hchk : checkAvgMul m.ftz κ lam V τ Lm es κo lamo Vo τo Lmo = true)
    (ho : AvgHolds sites κ lam V τ Lm unspecified envS envHw envW M0 o)
    (hs : ShiftDyHolds sites es unspecified envS envHw M0 .fp32 s) :
    AvgHolds sites κo lamo Vo τo Lmo unspecified envS envHw envW M0 (.app2 (.fbin .mul m .f32) o s) := by
  unfold checkAvgMul at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, DyEst.valid] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, ⟨_, hesLoHi⟩⟩, hs0⟩, hMaxF⟩, hWeak⟩ := hchk
  apply rule_shift_avgWeaken hWeak
  set sf := es.flush .fp32 m.ftz
  set uDy := Dy.nearestUnit .fp32
  set opFDy := Dy.flushUnit .fp32 m.ftz
  set etaDy := Dy.flushEta .fp32 m.ftz
  have hs0' : (0 : 𝕜) ≤ es.lo.toField := by simpa using Dy.le_sound (𝕜 := 𝕜) hs0
  have hsfHi0 : (0 : 𝕜) ≤ sf.hi.toField := by
    unfold sf DyEst.flush; dsimp only
    split_ifs
    all_goals first
      | exact hs0'.trans (Dy.le_sound (𝕜 := 𝕜) hesLoHi)
      | (change (0 : 𝕜) ≤ (es.hi.max Dy.zero).toField; rw [Dy.toField_max, Dy.toField_zero]; exact le_max_right _ _)
  have hsfR0 : (0 : 𝕜) ≤ sf.rel.toField := by
    unfold sf DyEst.flush; dsimp only; split_ifs <;> exact hs.1
  have hsfA0 : (0 : 𝕜) ≤ sf.abs.toField := by
    unfold sf DyEst.flush; dsimp only
    split_ifs
    all_goals first
      | exact hs.2.1
      | (change (0 : 𝕜) ≤ (es.abs.add ((⟨1, FloatFormat.fp32.emin⟩ : Dy).mul (Dy.one.add es.rel))).toField
         rw [Dy.toField_add, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
         have : ((⟨1, FloatFormat.fp32.emin⟩ : Dy).toField : 𝕜) = (2 : 𝕜) ^ FloatFormat.fp32.emin := by simp [Dy.toField]
         rw [this]; positivity [hs.1, hs.2.1])
  have hu0 : (0 : 𝕜) ≤ uDy.toField := by rw [Dy.nearestUnit_toField]; positivity
  have hop0 : (0 : 𝕜) ≤ opFDy.toField := by rw [Dy.flushUnit_toField]; split_ifs <;> positivity
  have heta0 : (0 : 𝕜) ≤ etaDy.toField := by rw [Dy.flushEta_toField]; split_ifs <;> positivity
  refine ⟨by simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one]; positivity [ho.1],
          by simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one]; positivity [ho.2.1],
          ho.2.2.1,
          by simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one]; positivity [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1],
          by simp only [Dy.toField_mul]; positivity [ho.2.2.2.2.1],
          fun vE hvE => ?_⟩
  obtain ⟨vo, vs, hvo, hvs, hf⟩ := shiftVal_app2_some hnm hvE
  obtain ⟨oE, oH, W, S, voHw, hoHw, hoOfE, hoOfH, hW, hW0, hWLe, hS0, hoES, hSVW, hoErr⟩ := ho.2.2.2.2.2 vo hvo
  obtain ⟨sE, sH, vsHw, hsHw, hsOfE, hsOfH, hsLo, hsHi, hsErr⟩ := hs.2.2 vs hvs
  have hsE0 : 0 ≤ sE := (by simpa using Dy.le_sound (𝕜 := 𝕜) hs0 : (0 : 𝕜) ≤ es.lo.toField).trans hsLo
  have hflS := DyEst.flush_sound .fp32 m.ftz hs.1 hs.2.1 hsLo hsHi hsErr
  have hflO : |flushVal .fp32 m.ftz oH - oH| ≤ opFDy.toField := by
    rw [Dy.flushUnit_toField]; unfold flushVal
    by_cases h : m.ftz = true ∧ |oH| < (2 : 𝕜) ^ FloatFormat.fp32.emin
    · simp only [h, and_self, ↓reduceIte, zero_sub, abs_neg]; exact h.2.le
    · simp only [h, ↓reduceIte, sub_self, abs_zero]; split_ifs <;> positivity
  set oHf := flushVal .fp32 m.ftz oH
  set sHf := flushVal .fp32 m.ftz sH
  have hoHfErr : |oHf - oE| ≤ κ.toField * S + lam.toField * W + (τ.toField + opFDy.toField) := by
    have := abs_sub_le oHf oH oE; linarith
  have hsHfErr : |sHf - sE| ≤ sf.rel.toField * sE + sf.abs.toField := by
    simpa [sf, abs_of_nonneg hsE0] using hflS.2.2.2.2
  have hsHfLe : |sHf| ≤ sf.hi.toField * (1 + sf.rel.toField) + sf.abs.toField := by
    have h1 := abs_sub_abs_le_abs_sub sHf sE
    rw [abs_of_nonneg hsE0] at h1
    have h2 : sE ≤ sf.hi.toField := hflS.2.2.2.1
    nlinarith
  have hsHfLeS : |sHf| ≤ (1 + sf.rel.toField) * sE + sf.abs.toField := by
    have h1 := abs_sub_abs_le_abs_sub sHf sE
    rw [abs_of_nonneg hsE0] at h1; linarith
  have hProdErr : |oHf * sHf - oE * sE| ≤
      (κ.toField * (1 + sf.rel.toField) + sf.rel.toField) * (S * sE) +
      (lam.toField * (1 + sf.rel.toField)) * (W * sE) +
      ((τ.toField + opFDy.toField) * (sf.hi.toField * (1 + sf.rel.toField) + sf.abs.toField) +
       sf.abs.toField * ((κ.toField + 1) * V.toField + lam.toField) * Lm.toField) := by
    have heq : oHf * sHf - oE * sE = (oHf - oE) * sHf + oE * (sHf - sE) := by ring
    rw [heq]
    have htri := abs_add_le ((oHf - oE) * sHf) (oE * (sHf - sE))
    rw [abs_mul, abs_mul] at htri
    have h1 : |oHf - oE| * |sHf| ≤
        (κ.toField * S + lam.toField * W) * ((1 + sf.rel.toField) * sE + sf.abs.toField) +
        (τ.toField + opFDy.toField) * (sf.hi.toField * (1 + sf.rel.toField) + sf.abs.toField) := by
      have ha1 : (κ.toField * S + lam.toField * W) * |sHf| ≤
          (κ.toField * S + lam.toField * W) * ((1 + sf.rel.toField) * sE + sf.abs.toField) :=
        mul_le_mul_of_nonneg_left hsHfLeS (by positivity [ho.1, ho.2.1])
      have ha2 : (τ.toField + opFDy.toField) * |sHf| ≤
          (τ.toField + opFDy.toField) * (sf.hi.toField * (1 + sf.rel.toField) + sf.abs.toField) :=
        mul_le_mul_of_nonneg_left hsHfLe (by positivity [ho.2.2.2.1])
      have ha3 : |oHf - oE| * |sHf| ≤ ((κ.toField * S + lam.toField * W) + (τ.toField + opFDy.toField)) * |sHf| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      linarith
    have h2 : |oE| * |sHf - sE| ≤ S * (sf.rel.toField * sE + sf.abs.toField) :=
      mul_le_mul hoES hsHfErr (abs_nonneg _) hS0
    have hAbsPart : sf.abs.toField * (κ.toField * S + lam.toField * W + S) ≤
        sf.abs.toField * ((κ.toField + 1) * V.toField + lam.toField) * Lm.toField := by
      have hKL : κ.toField * S + lam.toField * W + S ≤ ((κ.toField + 1) * V.toField + lam.toField) * W := by
        have := mul_le_mul_of_nonneg_left hSVW (by linarith [ho.1] : (0 : 𝕜) ≤ κ.toField + 1)
        linarith
      have hWL : ((κ.toField + 1) * V.toField + lam.toField) * W ≤
          ((κ.toField + 1) * V.toField + lam.toField) * Lm.toField :=
        mul_le_mul_of_nonneg_left hWLe (by positivity [ho.1, ho.2.1, ho.2.2.1])
      have := mul_le_mul_of_nonneg_left (hKL.trans hWL) hsfA0
      linarith
    nlinarith
  have hHwMax : |oHf * sHf| ≤ FloatFormat.fp32.maxFinite := by
    have h1 : |oHf| ≤ |oE| + |oHf - oE| := by have := abs_sub_abs_le_abs_sub oHf oE; linarith
    have h2 : |oE| + |oHf - oE| ≤ (((1 + κ.toField) * V.toField + lam.toField) * Lm.toField) + (τ.toField + opFDy.toField) := by
      have hSVLm : S ≤ V.toField * Lm.toField := hSVW.trans (mul_le_mul_of_nonneg_left hWLe ho.2.2.1)
      have h1k : (1 + κ.toField) * S ≤ (1 + κ.toField) * (V.toField * Lm.toField) :=
        mul_le_mul_of_nonneg_left hSVLm (by linarith [ho.1])
      have hlam : lam.toField * W ≤ lam.toField * Lm.toField := mul_le_mul_of_nonneg_left hWLe ho.2.1
      linarith
    have h3 : |oHf * sHf| ≤
        ((((1 + κ.toField) * V.toField + lam.toField) * Lm.toField) + (τ.toField + opFDy.toField)) *
          (sf.hi.toField * (1 + sf.rel.toField) + sf.abs.toField) := by
      rw [abs_mul]
      exact mul_le_mul (h1.trans h2) hsHfLe (abs_nonneg _)
        (by positivity [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1])
    have hMaxK := Dy.le_sound (𝕜 := 𝕜) hMaxF
    simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.maxFinite_toField] at hMaxK
    linarith
  obtain ⟨rHw, hrHw⟩ := hwFit_some_of_abs_le .f32 m.ftz hHwMax
  have hRnd := abs_hwFit_sub_le .f32 { ftz := m.ftz } hrHw hHwMax
  have huEq : roundUnit FloatFormat.fp32 ({ ftz := m.ftz } : FMods).rnd = (uDy.toField : 𝕜) := by
    rw [Dy.nearestUnit_toField]; rfl
  have hetaLe : fitEta FloatFormat.fp32 { ftz := m.ftz } ≤ (etaDy.toField : 𝕜) := by
    rw [Dy.flushEta_toField]; simp only [fitEta, roundEta]
    have h1 : (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ)) ≤
        (2 : 𝕜) ^ (FloatFormat.fp32.emin - (FloatFormat.fp32.p : ℤ) + 1) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    split_ifs <;> linarith
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl] at hRnd
  rw [huEq] at hRnd
  rw [evalVal_fbin_exact envS M0 .mul m hsat .f32 vo vs, exactLanes_scalar _ _ rfl,
    elem_of_ofVal (ty := .f32) rfl hoOfE, elem_of_ofVal (ty := .f32) rfl hsOfE, Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.mul, Option.map_some, Option.some.injEq] at hf; subst hf
  have hHwMul : (SymTerm.app2 (.fbin .mul m .f32) o s).hwVal unspecified envHw M0 = some (.num .fp32 rHw) := by
    simp only [SymTerm.hwVal, hoHw, hsHw, Option.bind_eq_bind, Option.bind_some]
    apply fn2_hwEvalWithInf_of_some
    simp only [Fn2.hwEval, FBin.fixed, ↓reduceIte, hwLanes_scalar .f32 m _ rfl, hsat, Bool.false_eq_true,
      elem_of_ofVal (ty := .f32) rfl hoOfH, elem_of_ofVal (ty := .f32) rfl hsOfH, Option.map_some, flushIn_coe,
      FTy.fmt, Option.bind_eq_bind, Option.bind_some, FP.bin, FP.mul, Option.pure_def]
    rw [hwFit_eq_ftz_nearest .f32 (Or.inl hrnd), hrHw]; rfl
  refine ⟨oE * sE, rHw, W * sE, S * sE, .num .fp32 rHw, hHwMul, by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal],
    by simp [weightSumVal, hW, hvs, hsOfE],
    mul_nonneg hW0 hsE0,
    by rw [Dy.toField_mul]; exact mul_le_mul hWLe hflS.2.2.2.1 hsE0 ho.2.2.2.2.1,
    mul_nonneg hS0 hsE0,
    by rw [abs_mul, abs_of_nonneg hsE0]; exact mul_le_mul_of_nonneg_right hoES hsE0,
    by calc S * sE ≤ (V.toField * W) * sE := mul_le_mul_of_nonneg_right hSVW hsE0
         _ = V.toField * (W * sE) := by ring, ?_⟩
  have htri := abs_sub_le rHw (oHf * sHf) (oE * sE)
  have hAbsHf : |oHf * sHf| ≤ |oE * sE| + |oHf * sHf - oE * sE| := by
    have := abs_sub_abs_le_abs_sub (oHf * sHf) (oE * sE); linarith
  have hAbsOE : |oE * sE| ≤ S * sE := by rw [abs_mul, abs_of_nonneg hsE0]; exact mul_le_mul_of_nonneg_right hoES hsE0
  have hMulU : uDy.toField * |oHf * sHf| ≤ uDy.toField * (S * sE + |oHf * sHf - oE * sE|) :=
    mul_le_mul_of_nonneg_left (by linarith) hu0
  have h1uProd : (1 + uDy.toField) * |oHf * sHf - oE * sE| ≤
      (1 + uDy.toField) *
        ((κ.toField * (1 + sf.rel.toField) + sf.rel.toField) * (S * sE) +
         (lam.toField * (1 + sf.rel.toField)) * (W * sE) +
         ((τ.toField + opFDy.toField) * (sf.hi.toField * (1 + sf.rel.toField) + sf.abs.toField) +
          sf.abs.toField * ((κ.toField + 1) * V.toField + lam.toField) * Lm.toField)) :=
    mul_le_mul_of_nonneg_left hProdErr (by linarith)
  simp only [Dy.toField_add, Dy.toField_mul, Dy.toField_one]
  linarith

private def matchConst0Opt (c : SymTerm) (v : Option 𝕜) : Option 𝕜 :=
  match c with
  | .const 0 => some 0
  | _ => v

private theorem matchConst0Opt_ne {c : SymTerm} (hne : c ≠ .const 0) (v : Option 𝕜) :
    matchConst0Opt c v = v := by
  unfold matchConst0Opt
  cases c with
  | const z =>
    cases z with
    | ofNat m => cases m with | zero => exact absurd rfl hne | succ _ => rfl
    | negSucc _ => rfl
  | _ => rfl

theorem avgMma_algebra_core
    {κ κP κ1 lam lamP lam1 V1 τ τBase Lm1 su step pad : 𝕜}
    {cEx cHw dEx dHw dAbsSum fdaVal Wc Sc Wd Sd maxFin : 𝕜}
    (hκ1L : κ ≤ κ1) (hκ1R : κP ≤ κ1)
    (hlam1L : lam ≤ lam1) (hlam1R : lamP ≤ lam1)
    (hκ1_0 : 0 ≤ κ1) (hlam1_0 : 0 ≤ lam1) (hV1_0 : 0 ≤ V1) (hSu0 : 0 ≤ su)
    (hWc0 : 0 ≤ Wc) (hWd0 : 0 ≤ Wd) (hSc0 : 0 ≤ Sc) (hSd0 : 0 ≤ Sd)
    (hW'Lm : Wc + Wd ≤ Lm1) (hS'VW' : Sc + Sd ≤ V1 * (Wc + Wd))
    (hcExSc : |cEx| ≤ Sc) (hdExSd : |dEx| ≤ Sd)
    (hcErr : |cHw - cEx| ≤ κ * Sc + lam * Wc + τ)
    (hdErr : |dHw - dEx| ≤ κP * Sd + lamP * Wd + (τBase - τ))
    (hdAbs : dAbsSum ≤ (1 + κP) * Sd + lamP * Wd + (τBase - τ))
    (hFda : |fdaVal - (cHw + dHw)| ≤ su * (|cHw| + dAbsSum) + step * pad + (2 : 𝕜) ^ (-149 : ℤ))
    (hMaxK : ((1 + (κ1 + su * (1 + κ1))) * V1 + lam1 * (1 + su)) * Lm1 +
      (τBase * (1 + su) + step * pad + (2 : 𝕜) ^ (-148 : ℤ)) ≤ maxFin) :
    |fdaVal - (cEx + dEx)| + (2 : 𝕜) ^ (-149 : ℤ) ≤
      (κ1 + su * (1 + κ1)) * (Sc + Sd) + (lam1 * (1 + su)) * (Wc + Wd) +
      (τBase * (1 + su) + step * pad + (2 : 𝕜) ^ (-148 : ℤ)) ∧
    |fdaVal| ≤ maxFin := by
  have hk1 : κ * Sc ≤ κ1 * Sc := mul_le_mul_of_nonneg_right hκ1L hSc0
  have hk2 : κP * Sd ≤ κ1 * Sd := mul_le_mul_of_nonneg_right hκ1R hSd0
  have hl1 : lam * Wc ≤ lam1 * Wc := mul_le_mul_of_nonneg_right hlam1L hWc0
  have hl2 : lamP * Wd ≤ lam1 * Wd := mul_le_mul_of_nonneg_right hlam1R hWd0
  have hOpTotal : |(cHw + dHw) - (cEx + dEx)| ≤ κ1 * (Sc + Sd) + lam1 * (Wc + Wd) + τBase := by
    have heq : (cHw + dHw) - (cEx + dEx) = (cHw - cEx) + (dHw - dEx) := by ring
    rw [heq]
    have htri := abs_add_le (cHw - cEx) (dHw - dEx)
    linarith
  have hSizeHw : |cHw| + dAbsSum ≤ (1 + κ1) * (Sc + Sd) + lam1 * (Wc + Wd) + τBase := by
    have hcAbs : |cHw| ≤ Sc + (κ * Sc + lam * Wc + τ) := by
      have := abs_sub_abs_le_abs_sub cHw cEx; linarith
    linarith
  have hFdaTri : |fdaVal - (cEx + dEx)| + (2 : 𝕜) ^ (-149 : ℤ) ≤
      (κ1 + su * (1 + κ1)) * (Sc + Sd) + (lam1 * (1 + su)) * (Wc + Wd) +
      (τBase * (1 + su) + step * pad + (2 : 𝕜) ^ (-148 : ℤ)) := by
    have htri := abs_sub_le fdaVal (cHw + dHw) (cEx + dEx)
    have hMul := mul_le_mul_of_nonneg_left hSizeHw hSu0
    have h2 : (2 : 𝕜) ^ (-149 : ℤ) + (2 : 𝕜) ^ (-149 : ℤ) = (2 : 𝕜) ^ (-148 : ℤ) := by norm_num
    linarith
  have hFdaMax : |fdaVal| ≤ maxFin := by
    have hExAbs : |cEx + dEx| ≤ Sc + Sd := by
      have := abs_add_le cEx dEx; linarith
    have htri := abs_sub_abs_le_abs_sub fdaVal (cEx + dEx)
    have hκ2_0 : 0 ≤ κ1 + su * (1 + κ1) := by nlinarith
    have hlam2_0 : 0 ≤ lam1 * (1 + su) := mul_nonneg hlam1_0 (by linarith)
    have hS'Bound : (1 + (κ1 + su * (1 + κ1))) * (Sc + Sd) ≤
        (1 + (κ1 + su * (1 + κ1))) * (V1 * (Wc + Wd)) :=
      mul_le_mul_of_nonneg_left hS'VW' (by linarith)
    have hW'Bound : ((1 + (κ1 + su * (1 + κ1))) * V1 + lam1 * (1 + su)) * (Wc + Wd) ≤
        ((1 + (κ1 + su * (1 + κ1))) * V1 + lam1 * (1 + su)) * Lm1 :=
      mul_le_mul_of_nonneg_left hW'Lm (by nlinarith)
    have h2pos : (0 : 𝕜) ≤ (2 : 𝕜) ^ (-149 : ℤ) := by positivity
    linarith
  exact ⟨hFdaTri, hFdaMax⟩

theorem weighted_list_bounds {eP eV : DyEst} {hwSzP hwSzV κP lamP : 𝕜}
    (heP0' : (0 : 𝕜) ≤ eP.lo.toField) (hPRel0 : (0 : 𝕜) ≤ eP.rel.toField)
    (hPAbs0 : (0 : 𝕜) ≤ eP.abs.toField) (hVRel0 : (0 : 𝕜) ≤ eV.rel.toField)
    (hHwP : hwSzP = eP.size.toField + (eP.rel.toField * eP.size.toField + eP.abs.toField))
    (hHwV : hwSzV = eV.size.toField + (eV.rel.toField * eV.size.toField + eV.abs.toField))
    (hκP : κP = eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField)
    (hlamP : lamP = eV.abs.toField * (1 + eP.rel.toField)) :
    ∀ (k : Nat) (l1 l2 : List (𝕜 × 𝕜)) (h1 : l1.length = k) (h2 : l2.length = k),
      (∀ j (hj : j < k),
        eP.lo.toField ≤ (l1[j]'(by omega)).1 ∧ (l1[j]'(by omega)).1 ≤ eP.hi.toField ∧
        |(l2[j]'(by omega)).1 - (l1[j]'(by omega)).1| ≤
          eP.rel.toField * |(l1[j]'(by omega)).1| + eP.abs.toField ∧
        eV.lo.toField ≤ (l1[j]'(by omega)).2 ∧ (l1[j]'(by omega)).2 ≤ eV.hi.toField ∧
        |(l2[j]'(by omega)).2 - (l1[j]'(by omega)).2| ≤
          eV.rel.toField * |(l1[j]'(by omega)).2| + eV.abs.toField) →
      (∀ p ∈ l2, |p.1| ≤ hwSzP ∧ |p.2| ≤ hwSzV) ∧
      0 ≤ (l1.map (·.1)).sum ∧ (l1.map (·.1)).sum ≤ (k : 𝕜) * eP.hi.toField ∧
      0 ≤ (l1.map fun p => p.1 * |p.2|).sum ∧
      |(l1.map fun p => p.1 * p.2).sum| ≤ (l1.map fun p => p.1 * |p.2|).sum ∧
      (l1.map fun p => p.1 * |p.2|).sum ≤ eV.size.toField * (l1.map (·.1)).sum ∧
      |(l2.map fun p => p.1 * p.2).sum - (l1.map fun p => p.1 * p.2).sum| ≤
        κP * (l1.map fun p => p.1 * |p.2|).sum + lamP * (l1.map (·.1)).sum +
        (k : 𝕜) * (eP.abs.toField * hwSzV) ∧
      (l2.map fun p => |p.1 * p.2|).sum ≤
        (1 + κP) * (l1.map fun p => p.1 * |p.2|).sum + lamP * (l1.map (·.1)).sum +
        (k : 𝕜) * (eP.abs.toField * hwSzV) := by
  intro k
  induction k with
  | zero =>
    intro l1 l2 h1 h2 _
    cases l1 <;> cases l2 <;> simp at h1 h2 ⊢
  | succ k ih =>
    intro l1 l2 h1 h2 hP
    cases l1 with
    | nil => simp at h1
    | cons a1 t1 =>
      cases l2 with
      | nil => simp at h2
      | cons a2 t2 =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
        obtain ⟨hpLo, hpHi, hpErr, hvLo, hvHi, hvErr⟩ := hP 0 (Nat.zero_lt_succ k)
        simp only [List.getElem_cons_zero] at hpLo hpHi hpErr hvLo hvHi hvErr
        obtain ⟨htHw, htW0, htWLe, htS0, htExS, htSV, htDiff, htAbsSum⟩ :=
          ih t1 t2 h1 h2 (fun j hj => hP (j + 1) (Nat.succ_lt_succ hj))
        have hp0 : 0 ≤ a1.1 := heP0'.trans hpLo
        have hpSz : |a1.1| ≤ eP.size.toField := DyEst.abs_le_size hpLo hpHi
        have hvSz : |a1.2| ≤ eV.size.toField := DyEst.abs_le_size hvLo hvHi
        have ha21 : |a2.1| ≤ hwSzP := by
          have := abs_sub_abs_le_abs_sub a2.1 a1.1
          have := mul_le_mul_of_nonneg_left hpSz hPRel0; linarith
        have ha22 : |a2.2| ≤ hwSzV := by
          have := abs_sub_abs_le_abs_sub a2.2 a1.2
          have := mul_le_mul_of_nonneg_left hvSz hVRel0; linarith
        have ha22' : |a2.2| ≤ (1 + eV.rel.toField) * |a1.2| + eV.abs.toField := by
          have := abs_sub_abs_le_abs_sub a2.2 a1.2; linarith
        have hTermDiff : |a2.1 * a2.2 - a1.1 * a1.2| ≤
            κP * (a1.1 * |a1.2|) + lamP * a1.1 + eP.abs.toField * hwSzV := by
          have heq : a2.1 * a2.2 - a1.1 * a1.2 = (a2.1 - a1.1) * a2.2 + a1.1 * (a2.2 - a1.2) := by ring
          rw [heq]
          have htri := abs_add_le ((a2.1 - a1.1) * a2.2) (a1.1 * (a2.2 - a1.2))
          rw [abs_mul, abs_mul, abs_of_nonneg hp0] at htri
          rw [abs_of_nonneg hp0] at hpErr
          have h1 : |a2.1 - a1.1| * |a2.2| ≤
              (eP.rel.toField * a1.1) * ((1 + eV.rel.toField) * |a1.2| + eV.abs.toField) +
              eP.abs.toField * hwSzV := by
            have hb1 : (eP.rel.toField * a1.1) * |a2.2| ≤
                (eP.rel.toField * a1.1) * ((1 + eV.rel.toField) * |a1.2| + eV.abs.toField) :=
              mul_le_mul_of_nonneg_left ha22' (mul_nonneg hPRel0 hp0)
            have hb2 : eP.abs.toField * |a2.2| ≤ eP.abs.toField * hwSzV :=
              mul_le_mul_of_nonneg_left ha22 hPAbs0
            have hb3 := mul_le_mul_of_nonneg_right hpErr (abs_nonneg a2.2)
            linarith
          have h2 : a1.1 * |a2.2 - a1.2| ≤ a1.1 * (eV.rel.toField * |a1.2| + eV.abs.toField) :=
            mul_le_mul_of_nonneg_left hvErr hp0
          have hAlg : (eP.rel.toField * a1.1) * ((1 + eV.rel.toField) * |a1.2| + eV.abs.toField) +
              eP.abs.toField * hwSzV + a1.1 * (eV.rel.toField * |a1.2| + eV.abs.toField) =
              κP * (a1.1 * |a1.2|) + lamP * a1.1 + eP.abs.toField * hwSzV := by
            rw [hκP, hlamP]; ring
          linarith
        have hTermAbs : |a2.1 * a2.2| ≤ (1 + κP) * (a1.1 * |a1.2|) + lamP * a1.1 + eP.abs.toField * hwSzV := by
          have := abs_sub_abs_le_abs_sub (a2.1 * a2.2) (a1.1 * a1.2)
          rw [abs_mul a1.1 a1.2, abs_of_nonneg hp0] at this; linarith
        simp only [List.map_cons, List.sum_cons, Nat.cast_succ, add_mul, one_mul]
        refine ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; exact ⟨ha21, ha22⟩; exact htHw p hp,
          by linarith, by linarith,
          add_nonneg (mul_nonneg hp0 (abs_nonneg _)) htS0,
          by have := abs_add_le (a1.1 * a1.2) (t1.map fun p => p.1 * p.2).sum
             rw [abs_mul, abs_of_nonneg hp0] at this; linarith,
          by have := mul_le_mul_of_nonneg_left hvSz hp0; linarith,
          ?_, by linarith⟩
        have htri := abs_add_le (a2.1 * a2.2 - a1.1 * a1.2)
          ((t2.map fun p => p.1 * p.2).sum - (t1.map fun p => p.1 * p.2).sum)
        rw [show (a2.1 * a2.2 - a1.1 * a1.2) +
          ((t2.map fun p => p.1 * p.2).sum - (t1.map fun p => p.1 * p.2).sum) =
          (a2.1 * a2.2 + (t2.map fun p => p.1 * p.2).sum) -
          (a1.1 * a1.2 + (t1.map fun p => p.1 * p.2).sum) by ring] at htri
        linarith

private theorem weightSumVal_mmaAcc_readOf {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    {c t k : SymTerm} {g s p : Nat} {Wc Wd : 𝕜} {tv kv : ℤ}
    (hc : matchConst0Opt c (weightSumVal sites unspecified envS envHw envW M0 c) = some Wc)
    (ht : shiftVal sites unspecified envS envHw M0 t = some (.int tv))
    (hk : shiftVal sites unspecified envS envHw M0 k = some (.int kv))
    (hw : envW (.readAt g s p tv kv) = some Wd) :
    weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc c (.app2 (.readOf g s p) t k)) =
      some (Wc + Wd) := by
  by_cases h0 : c = .const 0
  · subst h0
    simp only [matchConst0Opt, Option.some.injEq] at hc; subst hc
    conv_lhs => unfold weightSumVal
    simp only [Option.bind_eq_bind, Option.bind_some, ht, hk, hw, Option.pure_def]
  · rw [matchConst0Opt_ne h0] at hc
    cases c with
    | const z =>
      cases z with
      | ofNat m =>
        cases m with
        | zero => exact absurd rfl h0
        | succ m =>
          conv_lhs => unfold weightSumVal
          simp only [hc, ht, hk, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      | negSucc n =>
        conv_lhs => unfold weightSumVal
        simp only [hc, ht, hk, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | _ =>
      conv_lhs => unfold weightSumVal
      simp only [hc, ht, hk, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem weightSumVal_mmaAcc_familyReadOf {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    {c t k i : SymTerm} {g s p : Nat} {Wc Wd : 𝕜} {tv kv : ℤ} {isv : List ℤ}
    (hc : matchConst0Opt c (weightSumVal sites unspecified envS envHw envW M0 c) = some Wc)
    (ht : shiftVal sites unspecified envS envHw M0 t = some (.int tv))
    (hk : shiftVal sites unspecified envS envHw M0 k = some (.int kv))
    (hi : i.indexInts envS = some isv)
    (hw : envW (.familyAt g s p tv kv isv) = some Wd) :
    weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc c (.app3 (.familyReadOf g s p) t k i)) =
      some (Wc + Wd) := by
  by_cases h0 : c = .const 0
  · subst h0
    simp only [matchConst0Opt, Option.some.injEq] at hc; subst hc
    conv_lhs => unfold weightSumVal
    simp only [Option.bind_eq_bind, Option.bind_some, ht, hk, hi, hw, Option.pure_def]
  · rw [matchConst0Opt_ne h0] at hc
    cases c with
    | const z =>
      cases z with
      | ofNat m =>
        cases m with
        | zero => exact absurd rfl h0
        | succ m =>
          conv_lhs => unfold weightSumVal
          simp only [hc, ht, hk, hi, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      | negSucc n =>
        conv_lhs => unfold weightSumVal
        simp only [hc, ht, hk, hi, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    | _ =>
      conv_lhs => unfold weightSumVal
      simp only [hc, ht, hk, hi, hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- Rule: TensorCore `mmaAcc c d` (`FDA(25)`) preserves `AvgHolds` for non-negative weights `eP`.
Supports both `c = .const 0` (initial zero accumulator) and general `AvgHolds` accumulator `c`. -/
theorem rule_shift_avgMma_uniform {sites : List Nat} {unspecified : Unspecified 𝕜}
    (htc : unspecified.TensorCoreModel)
    {envS envHw : Var → Option (Val 𝕜)} {envW : Var → Option 𝕜} {M0 : Mem 𝕜}
    {ty : FTy} {n : Nat} {c d : SymTerm} {κ lam V τ Lm : Dy} {eP eV : DyEst}
    {κo lamo Vo τo Lmo : Dy}
    (hchk : checkAvgMmaUniform ty n κ lam V τ Lm eP eV κo lamo Vo τo Lmo = true)
    (hc : (c = .const 0 ∧ κ = Dy.zero ∧ lam = Dy.zero ∧ V = Dy.zero ∧ τ = Dy.zero ∧ Lm = Dy.zero) ∨
          (c ≠ .const 0 ∧ AvgHolds sites κ lam V τ Lm unspecified envS envHw envW M0 c))
    (hd : UniformDotBoundsHolds sites ty n eP eV unspecified envS envHw envW M0 d)
    (hdW : match d with
      | .app2 (.readOf ..) _ _ => True
      | .app3 (.familyReadOf ..) _ _ i => i.noRounding = true
      | _ => False) :
    AvgHolds sites κo lamo Vo τo Lmo unspecified envS envHw envW M0 (.app2 .mmaAcc c d) := by
  unfold checkAvgMmaUniform at hchk
  simp only [Bool.and_eq_true, DyEst.valid] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hκ0⟩, hlam0⟩, hV0⟩, hτ0⟩, hLm0⟩, ⟨_, hePLoHi⟩⟩, _⟩, heP0⟩, hMaxF⟩, hWeak⟩ := hchk
  apply rule_shift_avgWeaken hWeak
  have hκ0' : (0 : 𝕜) ≤ κ.toField := Dy.nonneg_sound hκ0
  have hlam0' : (0 : 𝕜) ≤ lam.toField := Dy.nonneg_sound hlam0
  have hV0' : (0 : 𝕜) ≤ V.toField := Dy.nonneg_sound hV0
  have hτ0' : (0 : 𝕜) ≤ τ.toField := Dy.nonneg_sound hτ0
  have hLm0' : (0 : 𝕜) ≤ Lm.toField := Dy.nonneg_sound hLm0
  have heP0' : (0 : 𝕜) ≤ eP.lo.toField := by simpa using Dy.le_sound (𝕜 := 𝕜) heP0
  have heVSz0 : (0 : 𝕜) ≤ eV.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hePSz0 : (0 : 𝕜) ≤ eP.size.toField := by
    unfold DyEst.size; rw [Dy.toField_max, Dy.toField_abs]; exact le_max_of_le_left (abs_nonneg _)
  have hePHi0 : (0 : 𝕜) ≤ eP.hi.toField := heP0'.trans (Dy.le_sound hePLoHi)
  let errP : 𝕜 := eP.rel.toField * eP.size.toField + eP.abs.toField
  let errV : 𝕜 := eV.rel.toField * eV.size.toField + eV.abs.toField
  let hwSzP : 𝕜 := eP.size.toField + errP
  let hwSzV : 𝕜 := eV.size.toField + errV
  let pad : 𝕜 := max ((2 : 𝕜) ^ FloatFormat.fp32.emin)
    ((2 : 𝕜) ^ ty.fmt.emin * (hwSzP + hwSzV) + (2 : 𝕜) ^ ty.fmt.emin * (2 : 𝕜) ^ ty.fmt.emin)
  let u : 𝕜 := (2 : 𝕜) ^ (-23 : ℤ)
  let step : 𝕜 := ((n : 𝕜) + 1) * (2 : 𝕜) ^ (-25 : ℤ) * (1 + u)
  let su : 𝕜 := step + u
  let κP : 𝕜 := eP.rel.toField * (1 + eV.rel.toField) + eV.rel.toField
  let lamP : 𝕜 := eV.abs.toField * (1 + eP.rel.toField)
  let κ1 : 𝕜 := max κ.toField κP
  let lam1 : 𝕜 := max lam.toField lamP
  let V1 : 𝕜 := max V.toField eV.size.toField
  let τBase : 𝕜 := τ.toField + (n : 𝕜) * (eP.abs.toField * hwSzV)
  let Lm1 : 𝕜 := Lm.toField + (n : 𝕜) * eP.hi.toField
  have hCastN : (((n : ℤ) + 1 : ℤ) : 𝕜) = (n : 𝕜) + 1 := by push_cast; ring
  have hOutκ2 : ((avgMmaOut ty n κ lam V τ Lm eP eV).κ2.toField : 𝕜) = κ1 + su * (1 + κ1) := by
    simp only [avgMmaOut, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Dy.toField_max, hCastN, su, step, u, κ1, κP]
  have hOutLam2 : ((avgMmaOut ty n κ lam V τ Lm eP eV).lam2.toField : 𝕜) = lam1 * (1 + su) := by
    simp only [avgMmaOut, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Dy.toField_max, hCastN, su, step, u, lam1, lamP]
  have hOutV1 : ((avgMmaOut ty n κ lam V τ Lm eP eV).V1.toField : 𝕜) = V1 := by
    simp only [avgMmaOut, Dy.toField_max, V1]
  have hOutτ2 : ((avgMmaOut ty n κ lam V τ Lm eP eV).τ2.toField : 𝕜) =
      τBase * (1 + su) + (step * pad + (2 : 𝕜) ^ (-148 : ℤ)) := by
    simp only [avgMmaOut, Dy.toField_add, Dy.toField_mul, Dy.toField_one, Dy.toField_pow2,
      Dy.toField_ofInt, Dy.toField_max, hCastN, Int.cast_natCast,
      su, step, u, τBase, pad, hwSzP, hwSzV, errP, errV]
  have hOutLm1 : ((avgMmaOut ty n κ lam V τ Lm eP eV).Lm1.toField : 𝕜) = Lm1 := by
    simp only [avgMmaOut, Dy.toField_add, Dy.toField_mul, Dy.toField_ofInt, Int.cast_natCast, Lm1]
  have hOutMax : ((avgMmaOut ty n κ lam V τ Lm eP eV).maxHw.toField : 𝕜) =
      ((1 + (κ1 + su * (1 + κ1))) * V1 + lam1 * (1 + su)) * Lm1 +
      (τBase * (1 + su) + step * pad + (2 : 𝕜) ^ (-148 : ℤ)) := by
    have h1 : ((avgMmaOut ty n κ lam V τ Lm eP eV).maxHw.toField : 𝕜) =
        (((1 + ((avgMmaOut ty n κ lam V τ Lm eP eV).κ2.toField : 𝕜)) *
          ((avgMmaOut ty n κ lam V τ Lm eP eV).V1.toField : 𝕜) +
          ((avgMmaOut ty n κ lam V τ Lm eP eV).lam2.toField : 𝕜)) *
          ((avgMmaOut ty n κ lam V τ Lm eP eV).Lm1.toField : 𝕜)) +
          ((avgMmaOut ty n κ lam V τ Lm eP eV).τ2.toField : 𝕜) := by
      simp only [avgMmaOut, Dy.toField_add, Dy.toField_mul, Dy.toField_one]
    rw [h1, hOutκ2, hOutLam2, hOutV1, hOutτ2, hOutLm1]; ring
  have hκ1_0 : 0 ≤ κ1 := le_max_of_le_left hκ0'
  have hlam1_0 : 0 ≤ lam1 := le_max_of_le_left hlam0'
  have hV1_0 : 0 ≤ V1 := le_max_of_le_left hV0'
  have hSu0 : 0 ≤ su := by positivity
  have hPad0 : 0 ≤ pad := le_max_of_le_left (zpow_pos (by norm_num) _).le
  have hτBase0 : 0 ≤ τBase := by positivity [hτ0', hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1]
  have hLm1_0 : 0 ≤ Lm1 := by positivity [hLm0', hePHi0]
  refine ⟨by rw [hOutκ2]; positivity,
          by rw [hOutLam2]; positivity,
          by rw [hOutV1]; exact hV1_0,
          by rw [hOutτ2]; positivity,
          by rw [hOutLm1]; exact hLm1_0,
          fun vE hvE => ?_⟩
  obtain ⟨vc, vd, hvc, hvd, hf⟩ := shiftVal_app2_some rfl hvE
  have hAcc : ∃ (cEx cHw Wc Sc : 𝕜) (vcHw : Val 𝕜),
      c.hwVal unspecified envHw M0 = some vcHw ∧
      FP.ofVal .fp32 vc = some (cEx : ExtReal 𝕜) ∧
      FP.ofVal .fp32 vcHw = some (cHw : ExtReal 𝕜) ∧
      matchConst0Opt c (weightSumVal sites unspecified envS envHw envW M0 c) = some Wc ∧
      0 ≤ Wc ∧ Wc ≤ Lm.toField ∧ 0 ≤ Sc ∧ |cEx| ≤ Sc ∧ Sc ≤ V.toField * Wc ∧
      |cHw - cEx| ≤ κ.toField * Sc + lam.toField * Wc + τ.toField := by
    rcases hc with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨hne, hAvg⟩
    · simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvc; subst hvc
      exact ⟨0, 0, 0, 0, .int 0, rfl, ofVal_fp32_zero, ofVal_fp32_zero, rfl,
        le_rfl, by simp, le_rfl, by simp, by simp, by simp⟩
    · obtain ⟨oE, oH, W, S, vH, hhw, hofE, hofH, hW, rest⟩ := hAvg.2.2.2.2.2 vc hvc
      exact ⟨oE, oH, W, S, vH, hhw, hofE, hofH, by rw [matchConst0Opt_ne hne]; exact hW, rest⟩
  obtain ⟨cEx, cHw, Wc, Sc, vcHw, hcHw, hcOfE, hcOfH, hWcMatch, hWc0, hWcLe, hSc0, hcExSc, hScVW, hcErr⟩ := hAcc
  obtain ⟨psEx, psHw, hLE, hLH, hdHw, hdOfE, hItem, hWdot⟩ := hd.2.2.2.2.2 vd hvd
  rw [evalVal_mmaAcc_eq_fadd, evalVal_fbin_exact envS M0 .add {} rfl .f32 vc vd,
    exactLanes_scalar _ _ rfl, elem_of_ofVal (ty := .f32) rfl hcOfE, elem_of_ofVal (ty := .f32) rfl hdOfE,
    Option.bind_some, Option.bind_some] at hf
  simp only [FP.bin, FP.add, Option.map_some, Option.some.injEq] at hf; subst hf
  obtain ⟨hHwAB, hWd0, hWdLe, hSd0, hExdSd, hSdVWd, hDiffD, hAbsSumD⟩ :=
    weighted_list_bounds heP0' hd.2.1 hd.2.2.1 hd.2.2.2.1 rfl rfl rfl rfl n psEx psHw hLE hLH hItem
  have hS'VW' : Sc + (psEx.map fun p => p.1 * |p.2|).sum ≤ V1 * (Wc + (psEx.map (·.1)).sum) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left V.toField eV.size.toField) hWc0
    have h2 := mul_le_mul_of_nonneg_right (le_max_right V.toField eV.size.toField) hWd0
    rw [mul_add]; linarith
  have hFda := abs_fusedDotAdd_sub_le 25 ty cHw psHw hwSzP hwSzV pad
    (fun p hp => (hHwAB p hp).1) (fun p hp => (hHwAB p hp).2)
    (le_max_left _ _) (le_max_right _ _)
  rw [hLH] at hFda
  have hFp32P : (FloatFormat.fp32.p : ℤ) = 24 := by decide
  have hFp32Emin : FloatFormat.fp32.emin = -126 := by decide
  rw [hFp32P, hFp32Emin] at hFda
  have hFda' : |fusedDotAdd 25 ty cHw psHw - (cHw + (psHw.map fun p => p.1 * p.2).sum)| ≤
      su * (|cHw| + (psHw.map fun p => |p.1 * p.2|).sum) + step * pad + (2 : 𝕜) ^ (-149 : ℤ) := by
    have hsub1 : (1 : ℤ) - 24 = -23 := by omega
    have hsub2 : (-126 : ℤ) - 24 + 1 = -149 := by omega
    have hsub3 : -((25 : ℕ) : ℤ) = (-25 : ℤ) := rfl
    simpa only [su, step, u, hsub1, hsub2, hsub3, add_mul] using hFda
  have hMaxK : ((1 + (κ1 + su * (1 + κ1))) * V1 + lam1 * (1 + su)) * Lm1 +
      (τBase * (1 + su) + step * pad + (2 : 𝕜) ^ (-148 : ℤ)) ≤ FloatFormat.fp32.maxFinite := by
    have hle := Dy.le_sound (𝕜 := 𝕜) hMaxF
    rwa [hOutMax, Dy.maxFinite_toField] at hle
  obtain ⟨hFdaTri, hFdaMax⟩ := avgMma_algebra_core
    (le_max_left κ.toField κP) (le_max_right κ.toField κP)
    (le_max_left lam.toField lamP) (le_max_right lam.toField lamP)
    hκ1_0 hlam1_0 hV1_0 hSu0 hWc0 hWd0 hSc0 hSd0
    (show Wc + (psEx.map (·.1)).sum ≤ Lm1 by dsimp only [Lm1]; linarith)
    hS'VW' hcExSc hExdSd hcErr
    (by simpa [τBase] using hDiffD) (by simpa [τBase] using hAbsSumD)
    hFda' hMaxK
  obtain ⟨rHw, hrHw⟩ := fit_some_of_abs_le .f32 false hFdaMax
  have hFitErr := fit_exact_le .f32 false hFdaMax hrHw
  have hSubEq : ((Dy.flushEta .fp32 false).toField : 𝕜) = (2 : 𝕜) ^ (-149 : ℤ) := by
    rw [Dy.flushEta_toField]; simp [FloatFormat.fp32, FloatFormat.emin, FloatFormat.p]
  rw [show FTy.f32.fmt = FloatFormat.fp32 from rfl, hSubEq] at hFitErr
  have hHwAcc : (SymTerm.app2 .mmaAcc c d).hwVal unspecified envHw M0 = some (.num .fp32 rHw) := by
    have hrHw' : FP.fit .f32 {} ((fusedDotAdd 25 ty cHw psHw : 𝕜) : ExtReal 𝕜) = some (rHw : ExtReal 𝕜) := by
      simpa [show ({ ftz := false } : FMods) = {} from rfl] using hrHw
    simp only [SymTerm.hwVal, hcHw, hcOfH, ExtReal.toReal?_coe, hdHw, htc.ofHalf ty cHw psHw hd.1,
      Option.bind_eq_bind, Option.bind_some, hrHw', Option.map_some]
  have hWsum : weightSumVal sites unspecified envS envHw envW M0 (.app2 .mmaAcc c d) =
      some (Wc + (psEx.map (·.1)).sum) := by
    cases d with
    | app2 f t k =>
      cases f <;> try (simp at hdW)
      rename_i g s p
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app2 (.readOf g s p) t k) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvd
      cases ht : shiftVal sites unspecified envS envHw M0 t with
      | none => simp [shiftVal] at ht; simp [ht] at hvd
      | some vt =>
        cases hk : shiftVal sites unspecified envS envHw M0 k with
        | none => simp [shiftVal] at hk; simp [hk] at hvd
        | some vk =>
          simp only [shiftVal] at ht hk
          simp only [ht, hk, Option.bind_some] at hvd
          cases vt <;> cases vk <;> try (simp [Fn2.evalVal] at hvd)
          rename_i tv kv
          have hwv := hWdot tv kv (by simpa [shiftVal] using ht) (by simpa [shiftVal] using hk)
          exact weightSumVal_mmaAcc_readOf hWcMatch ht hk hwv
    | app3 f t k i =>
      cases f <;> try (simp at hdW)
      rename_i g s p
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 (.familyReadOf g s p) t k i) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind, readExpShift_eq_self_of_noRounding hdW] at hvd
      cases ht : shiftVal sites unspecified envS envHw M0 t with
      | none => simp [shiftVal] at ht; simp [ht] at hvd
      | some vt =>
        cases hk : shiftVal sites unspecified envS envHw M0 k with
        | none => simp [shiftVal] at hk; simp [hk] at hvd
        | some vk =>
          cases hi : i.indexInts envS with
          | none => simp [shiftVal] at ht hk; simp [ht, hk, hi] at hvd
          | some isv =>
            simp only [shiftVal] at ht hk
            simp only [ht, hk, hi, Option.bind_some] at hvd
            cases vt <;> cases vk <;> try (simp at hvd)
            rename_i tv kv
            have hwv := hWdot tv kv isv (by simpa [shiftVal] using ht) (by simpa [shiftVal] using hk) hi
            exact weightSumVal_mmaAcc_familyReadOf hWcMatch ht hk hi hwv
    | _ => simp at hdW
  refine ⟨cEx + (psEx.map fun p => p.1 * p.2).sum, rHw, Wc + (psEx.map (·.1)).sum,
    Sc + (psEx.map fun p => p.1 * |p.2|).sum, .num .fp32 rHw, hHwAcc,
    by simp [FTy.fmt, FP.ofVal], by simp [FP.ofVal], hWsum, add_nonneg hWc0 hWd0,
    by rw [hOutLm1]; dsimp only [Lm1]; linarith, add_nonneg hSc0 hSd0,
    by have := abs_add_le cEx (psEx.map fun p => p.1 * p.2).sum; linarith,
    by rw [hOutV1]; exact hS'VW', ?_⟩
  rw [hOutκ2, hOutLam2, hOutτ2]
  have htri := abs_sub_le rHw (fusedDotAdd 25 ty cHw psHw) (cEx + (psEx.map fun p => p.1 * p.2).sum)
  linarith

end TensorCoreRules

/-! ## 9. `substTid` Factoring under Shift-Reading (`rule_shift_substTid_dy`) -/

section SubstTidShift

/-- Pointer-memoized runtime implementation of `substTidShiftSafe`. -/
def substTidShiftSafeShared (x : SymTerm) : Bool :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (SymTerm.Memo Bool) Bool := match x with
    | .const _ | .var _ | .unknown => pure true
    | .app1 _ a => SymTerm.memo x do go a
    | .app2 .mmaAcc c (.app3 (.familyReadOf ..) a b i) =>
      SymTerm.memo x do pure ((← go c) && (← go a) && (← go b) && noLocalVars i && i.noRounding)
    | .app2 .mmaAcc c (.app2 (.readOf ..) a b) =>
      SymTerm.memo x do pure ((← go c) && (← go a) && (← go b))
    | .app2 .mmaAcc _ _ => pure false
    | .app2 _ a b => SymTerm.memo x do pure ((← go a) && (← go b))
    | .app3 (.reduce ..) _ _ _ | .app3 (.substHoles ..) _ _ _ => pure false
    | .app3 (.familyReadOf ..) a b c =>
      SymTerm.memo x do pure ((← go a) && (← go b) && noLocalVars c && c.noRounding)
    | .app3 _ a b c => SymTerm.memo x do pure ((← go a) && (← go b) && (← go c))

/-- Structural safety predicate ensuring `substTid σ` commutes with `readExpShift`, `hwVal`,
and `shiftEvalVal` (supports `mmaAcc` on `familyReadOf`/`readOf`, `ex2`, `lg2`, `assumed`, etc.). -/
@[implemented_by substTidShiftSafeShared]
def substTidShiftSafe : SymTerm → Bool
  | .const _ | .var _ | .unknown => true
  | .app1 _ a => substTidShiftSafe a
  | .app2 .mmaAcc c (.app3 (.familyReadOf ..) a b i) =>
    substTidShiftSafe c && substTidShiftSafe a && substTidShiftSafe b && noLocalVars i && i.noRounding
  | .app2 .mmaAcc c (.app2 (.readOf ..) a b) =>
    substTidShiftSafe c && substTidShiftSafe a && substTidShiftSafe b
  | .app2 .mmaAcc _ _ => false
  | .app2 _ a b => substTidShiftSafe a && substTidShiftSafe b
  | .app3 (.reduce ..) _ _ _ | .app3 (.substHoles ..) _ _ _ => false
  | .app3 (.familyReadOf ..) a b c => substTidShiftSafe a && substTidShiftSafe b && noLocalVars c && c.noRounding
  | .app3 _ a b c => substTidShiftSafe a && substTidShiftSafe b && substTidShiftSafe c

/-- Compositional `SubstTidSafe t` (`substTidShiftSafe t = true`), proved bottom-up over shared DAGs
in O(|DAG|) kernel time without unfolding trees. -/
def SubstTidSafe (t : SymTerm) : Prop := substTidShiftSafe t = true

theorem SubstTidSafe.of_decide {t : SymTerm} (h : substTidShiftSafe t = true) : SubstTidSafe t := h
theorem SubstTidSafe.const (z : ℤ) : SubstTidSafe (.const z) := rfl
theorem SubstTidSafe.var (v : Var) : SubstTidSafe (.var v) := rfl
theorem SubstTidSafe.unknown : SubstTidSafe .unknown := rfl

theorem SubstTidSafe.app1 {f : Fn1} {a : SymTerm} (ha : SubstTidSafe a) :
    SubstTidSafe (.app1 f a) := ha

theorem SubstTidSafe.app2 {f : Fn2} {a b : SymTerm} (hf : (f == .mmaAcc) = false)
    (ha : SubstTidSafe a) (hb : SubstTidSafe b) : SubstTidSafe (.app2 f a b) := by
  unfold SubstTidSafe at ha hb ⊢
  cases f <;> simp [substTidShiftSafe, ha, hb] at hf ⊢

theorem SubstTidSafe.app2_mmaAcc_family {g s p : Nat} {c a b i : SymTerm}
    (hc : SubstTidSafe c) (ha : SubstTidSafe a) (hb : SubstTidSafe b)
    (hi : (noLocalVars i && i.noRounding) = true) :
    SubstTidSafe (.app2 .mmaAcc c (.app3 (.familyReadOf g s p) a b i)) := by
  unfold SubstTidSafe at hc ha hb ⊢
  simp only [Bool.and_eq_true] at hi
  simp [substTidShiftSafe, hc, ha, hb, hi.1, hi.2]

theorem SubstTidSafe.app2_mmaAcc_read {g s p : Nat} {c a b : SymTerm}
    (hc : SubstTidSafe c) (ha : SubstTidSafe a) (hb : SubstTidSafe b) :
    SubstTidSafe (.app2 .mmaAcc c (.app2 (.readOf g s p) a b)) := by
  unfold SubstTidSafe at hc ha hb ⊢
  simp [substTidShiftSafe, hc, ha, hb]

theorem SubstTidSafe.app3_family {g s p : Nat} {a b i : SymTerm}
    (ha : SubstTidSafe a) (hb : SubstTidSafe b) (hi : (noLocalVars i && i.noRounding) = true) :
    SubstTidSafe (.app3 (.familyReadOf g s p) a b i) := by
  unfold SubstTidSafe at ha hb ⊢
  simp only [Bool.and_eq_true] at hi
  simp [substTidShiftSafe, ha, hb, hi.1, hi.2]

theorem SubstTidSafe.app3 {f : Fn3} {a b c : SymTerm}
    (hf : match f with | .reduce .. | .substHoles .. | .familyReadOf .. => false | _ => true)
    (ha : SubstTidSafe a) (hb : SubstTidSafe b) (hc : SubstTidSafe c) :
    SubstTidSafe (.app3 f a b c) := by
  unfold SubstTidSafe at ha hb hc ⊢
  cases f <;> simp [substTidShiftSafe, ha, hb, hc] at hf ⊢

theorem SubstTidSafe.substTid {σ : SymTerm} (hσ : SubstTidSafe σ) :
    ∀ {t : SymTerm}, SubstTidSafe t → SubstTidSafe (PtxSem.Symbolic.Reconstruct.Numerics.substTid σ t) := by
  intro t ht
  unfold SubstTidSafe at hσ ht ⊢
  induction t with
  | const _ | unknown => exact rfl
  | var v =>
    cases v <;> first | exact rfl | exact hσ
  | app1 f a iha => exact iha ht
  | app2 f a b iha ihb =>
    cases f with
    | mmaAcc =>
      cases b with
      | app3 fb x y i =>
        cases fb with
        | familyReadOf g s p =>
          simp only [substTidShiftSafe, Bool.and_eq_true] at ht
          have hsubI : PtxSem.Symbolic.Reconstruct.Numerics.substTid σ i = i := substTid_of_noLocalVars ht.1.2
          have hbFull : substTidShiftSafe (.app3 (.familyReadOf g s p) x y i) = true := by
            simp [substTidShiftSafe, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2]
          have hres := ihb hbFull
          simp only [PtxSem.Symbolic.Reconstruct.Numerics.substTid, substTidShiftSafe, Bool.and_eq_true] at hres
          simp [PtxSem.Symbolic.Reconstruct.Numerics.substTid, substTidShiftSafe,
            iha ht.1.1.1.1, hres.1.1.1, hres.1.1.2, hsubI, ht.1.2, ht.2]
        | _ => simp [substTidShiftSafe] at ht
      | app2 fb x y =>
        cases fb with
        | readOf g s p =>
          simp only [substTidShiftSafe, Bool.and_eq_true] at ht
          have hbFull : substTidShiftSafe (.app2 (.readOf g s p) x y) = true := by
            simp [substTidShiftSafe, ht.1.2, ht.2]
          have hres := ihb hbFull
          simp only [PtxSem.Symbolic.Reconstruct.Numerics.substTid, substTidShiftSafe, Bool.and_eq_true] at hres
          simp [PtxSem.Symbolic.Reconstruct.Numerics.substTid, substTidShiftSafe,
            iha ht.1.1, hres.1, hres.2]
        | _ => simp [substTidShiftSafe] at ht
      | _ => simp [substTidShiftSafe] at ht
    | _ =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at ht
      simp [PtxSem.Symbolic.Reconstruct.Numerics.substTid, substTidShiftSafe, iha ht.1, ihb ht.2]
  | app3 f a b c iha ihb ihc =>
    cases f with
    | reduce _ _ | substHoles _ => simp [substTidShiftSafe] at ht
    | familyReadOf g s p =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at ht
      have hsubC : PtxSem.Symbolic.Reconstruct.Numerics.substTid σ c = c := substTid_of_noLocalVars ht.1.2
      simp [PtxSem.Symbolic.Reconstruct.Numerics.substTid, substTidShiftSafe,
        iha ht.1.1.1, ihb ht.1.1.2, hsubC, ht.1.2, ht.2]
    | _ =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at ht
      simp [PtxSem.Symbolic.Reconstruct.Numerics.substTid, substTidShiftSafe,
        iha ht.1.1, ihb ht.1.2, ihc ht.2]

/-- Outer-constructor shape check on `σ` ensuring `substTid σ` never creates a spurious
`readExpShift` or `log2eMultipleShift` pattern match at `.var .tid`. -/
def isSubstTidShape : SymTerm → Bool
  | .const _ | .app1 (.fun1 ..) _ | .app2 (.fbin ..) _ _ | .app3 .selp .. => false
  | _ => true

private theorem log2eMultipleShift_eq_none_of_shape (sites : List Nat) {σ : SymTerm}
    (hsh : isSubstTidShape σ = true) : log2eMultipleShift sites σ = none := by
  cases σ with
  | const _ => simp [isSubstTidShape] at hsh
  | var _ | unknown => rfl
  | app1 f _ => cases f <;> first | rfl | (simp [isSubstTidShape] at hsh)
  | app2 f _ _ => cases f <;> first | rfl | (simp [isSubstTidShape] at hsh)
  | app3 f _ _ _ => cases f <;> first | rfl | (simp [isSubstTidShape] at hsh)

private theorem substTid_ne_const {σ t : SymTerm} (hσSh : isSubstTidShape σ = true)
    (ht : ∀ c : ℤ, t ≠ .const c) : ∀ c : ℤ, substTid σ t ≠ .const c := by
  cases t with
  | const c => exact (ht c rfl).elim
  | var v =>
    cases v with
    | tid => intro c h; rw [substTid] at h; subst h; simp [isSubstTidShape] at hσSh
    | _ => intro c h; cases h
  | _ => intro c h; cases h

private theorem substTid_ne_lg2 {σ t : SymTerm} (hσSh : isSubstTidShape σ = true)
    (ht : ∀ m' x, t ≠ .app1 (.fun1 .lg2 m' .f32) x) :
    ∀ m' x, substTid σ t ≠ .app1 (.fun1 .lg2 m' .f32) x := by
  cases t with
  | var v =>
    cases v with
    | tid => intro m' x h; rw [substTid] at h; subst h; simp [isSubstTidShape] at hσSh
    | _ => intro m' x h; cases h
  | app1 f a =>
    cases f with
    | fun1 op m' ty =>
      cases op with
      | lg2 =>
        cases ty with
        | f32 => exact (ht m' a rfl).elim
        | _ => intro _ _ h; cases h
      | _ => intro _ _ h; cases h
    | _ => intro _ _ h; cases h
  | _ => intro _ _ h; cases h

private theorem substTid_ne_mulF32_const {σ a : SymTerm} (hσSh : isSubstTidShape σ = true)
    (ha : ∀ m' x c, a ≠ .app2 (.fbin .mul m' .f32) x (.const c) ∧ a ≠ .app2 (.fbin .mul m' .f32) (.const c) x) :
    ∀ m' x c, substTid σ a ≠ .app2 (.fbin .mul m' .f32) x (.const c) ∧
              substTid σ a ≠ .app2 (.fbin .mul m' .f32) (.const c) x := by
  cases a with
  | var v =>
    cases v with
    | tid =>
      intro m' x c
      constructor <;> (intro h; rw [substTid] at h; subst h; simp [isSubstTidShape] at hσSh)
    | _ => intro m' x c; constructor <;> (intro h; cases h)
  | app2 f u w =>
    cases f with
    | fbin op m' ty =>
      cases op with
      | mul =>
        cases ty with
        | f32 =>
          have hnoW : ∀ c, w ≠ .const c := fun c h => by subst h; exact (ha m' u c).1 rfl
          have hnoU : ∀ c, u ≠ .const c := fun c h => by subst h; exact (ha m' w c).2 rfl
          intro m'' x c
          constructor
          · intro h; injection h with _ _ hw; exact substTid_ne_const hσSh hnoW c hw
          · intro h; injection h with _ hu _; exact substTid_ne_const hσSh hnoU c hu
        | _ => intro _ _ _; constructor <;> (intro h; cases h)
      | _ => intro _ _ _; constructor <;> (intro h; cases h)
    | _ => intro _ _ _; constructor <;> (intro h; cases h)
  | _ => intro _ _ _; constructor <;> (intro h; cases h)

private theorem readExpShift_ex2_default (sites : List Nat) (m : FMods) (a : SymTerm)
    (ha : ∀ m' x c, a ≠ .app2 (.fbin .mul m' .f32) x (.const c) ∧ a ≠ .app2 (.fbin .mul m' .f32) (.const c) x) :
    readExpShift sites (.app1 (.fun1 .ex2 m .f32) a) =
      match log2eMultipleShift sites a with
      | some (z, true) => .app1 (.fun1 .exp m .f32) z
      | _ => .app1 (.fun1 .ex2 m .f32) (readExpShift sites a) := by
  cases a with
  | app2 f x y =>
    cases f with
    | fbin op m' ty =>
      cases op with
      | mul =>
        cases ty with
        | f32 =>
          cases y with
          | const c => exact ((ha m' x c).1 rfl).elim
          | _ =>
            cases x with
            | const c => exact ((ha m' _ c).2 rfl).elim
            | _ =>
              conv_lhs => unfold readExpShift
              cases log2eMultipleShift sites _ with | none => rfl | some p => rcases p with ⟨_, kb⟩; cases kb <;> rfl
        | _ =>
          conv_lhs => unfold readExpShift
          cases log2eMultipleShift sites _ with | none => rfl | some p => rcases p with ⟨_, kb⟩; cases kb <;> rfl
      | _ =>
        conv_lhs => unfold readExpShift
        cases log2eMultipleShift sites _ with | none => rfl | some p => rcases p with ⟨_, kb⟩; cases kb <;> rfl
    | _ =>
      conv_lhs => unfold readExpShift
      cases log2eMultipleShift sites _ with | none => rfl | some p => rcases p with ⟨_, kb⟩; cases kb <;> rfl
  | _ =>
    conv_lhs => unfold readExpShift
    cases log2eMultipleShift sites _ with | none => rfl | some p => rcases p with ⟨_, kb⟩; cases kb <;> rfl

private theorem readExpShift_mul_default (sites : List Nat) (m : FMods) (a b : SymTerm)
    (h1 : ∀ m' x c, ¬(a = .app1 (.fun1 .lg2 m' .f32) x ∧ b = .const c))
    (h2 : ∀ m' y c, ¬(a = .const c ∧ b = .app1 (.fun1 .lg2 m' .f32) y)) :
    readExpShift sites (.app2 (.fbin .mul m .f32) a b) =
      .app2 (.fbin .mul m .f32) (readExpShift sites a) (readExpShift sites b) := by
  cases a with
  | app1 f x =>
    cases f with
    | fun1 op m' ty =>
      cases op with
      | lg2 =>
        cases ty with
        | f32 =>
          cases b with
          | const c => exact (h1 m' x c ⟨rfl, rfl⟩).elim
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | const c =>
    cases b with
    | app1 f y =>
      cases f with
      | fun1 op m' ty =>
        cases op with
        | lg2 =>
          cases ty with
          | f32 => exact (h2 m' y c ⟨rfl, rfl⟩).elim
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem readExpShift_ffma_default (sites : List Nat) (m : FMods) (a b c : SymTerm)
    (h1 : ∀ m' x cv, ¬(a = .app1 (.fun1 .lg2 m' .f32) x ∧ b = .const cv))
    (h2 : ∀ m' y cv, ¬(a = .const cv ∧ b = .app1 (.fun1 .lg2 m' .f32) y)) :
    readExpShift sites (.app3 (.ffma m .f32) a b c) =
      .app3 (.ffma m .f32) (readExpShift sites a) (readExpShift sites b) (readExpShift sites c) := by
  cases a with
  | app1 f x =>
    cases f with
    | fun1 op m' ty =>
      cases op with
      | lg2 =>
        cases ty with
        | f32 =>
          cases b with
          | const cv => exact (h1 m' x cv ⟨rfl, rfl⟩).elim
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | const cv =>
    cases b with
    | app1 f y =>
      cases f with
      | fun1 op m' ty =>
        cases op with
        | lg2 =>
          cases ty with
          | f32 => exact (h2 m' y cv ⟨rfl, rfl⟩).elim
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem log2eMultipleShift_mul_default (sites : List Nat) (m : FMods) (a b : SymTerm)
    (ha : ∀ c, a ≠ .const c) (hb : ∀ c, b ≠ .const c) :
    log2eMultipleShift sites (.app2 (.fbin .mul m .f32) a b) = none := by
  cases b with
  | const c => exact (hb c rfl).elim
  | _ =>
    cases a with
    | const c => exact (ha c rfl).elim
    | _ => rfl

theorem readExpShift_substTid_mutual (sites : List Nat) {σ : SymTerm}
    (hσNr : σ.noRounding = true) (hσSh : isSubstTidShape σ = true) :
    ∀ t : SymTerm,
      readExpShift sites (substTid σ t) = substTid σ (readExpShift sites t) ∧
      log2eMultipleShift sites (substTid σ t) =
        (log2eMultipleShift sites t).map fun p => (substTid σ p.1, p.2)
  | .const z => by
    refine ⟨rfl, ?_⟩
    cases z with | ofNat n => cases n <;> rfl | negSucc _ => rfl
  | .unknown => ⟨rfl, rfl⟩
  | .var v => by
    cases v with
    | tid =>
      simp only [substTid, readExpShift, log2eMultipleShift, Option.map_none]
      exact ⟨readExpShift_eq_self_of_noRounding hσNr, log2eMultipleShift_eq_none_of_shape sites hσSh⟩
    | _ => exact ⟨rfl, rfl⟩
  | .app1 f a => by
    have iha := readExpShift_substTid_mutual sites hσNr hσSh a
    refine ⟨?_, rfl⟩
    cases f with
    | assumed s =>
      simp only [substTid, readExpShift]
      split_ifs <;> simp [substTid, iha.1]
    | fun1 op m ty =>
      cases op with
      | ex2 =>
        cases ty with
        | f32 =>
          by_cases hR : ∃ m' x c, a = .app2 (.fbin .mul m' .f32) x (.const c)
          · obtain ⟨m', x, c, rfl⟩ := hR
            have ihx := (readExpShift_substTid_mutual sites hσNr hσSh x).1
            simp only [substTid, readExpShift]
            split_ifs <;> simp [substTid, ihx]
          · by_cases hL : ∃ m' y c, a = .app2 (.fbin .mul m' .f32) (.const c) y
            · obtain ⟨m', y, c, rfl⟩ := hL
              have hnoY : ∀ c', y ≠ .const c' := fun c' hy => hR ⟨m', .const c, c', by rw [hy]⟩
              have hnoSY := substTid_ne_const hσSh hnoY
              have ihy := (readExpShift_substTid_mutual sites hσNr hσSh y).1
              have hEq1 : readExpShift sites (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) y)) =
                  if c = fp32Log2e then .app1 (.fun1 .exp m .f32) (readExpShift sites y)
                  else .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) (readExpShift sites y)) := by
                cases y with | const c' => exact (hnoY c' rfl).elim | _ => rfl
              have hEq2 : readExpShift sites (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) (substTid σ y))) =
                  if c = fp32Log2e then .app1 (.fun1 .exp m .f32) (readExpShift sites (substTid σ y))
                  else .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) (readExpShift sites (substTid σ y))) := by
                cases hsy : substTid σ y with | const c' => exact (hnoSY c' hsy).elim | _ => rfl
              simp only [substTid, hEq1, hEq2, ihy]
              split_ifs <;> simp [substTid]
            · have haDef : ∀ m' x c, a ≠ .app2 (.fbin .mul m' .f32) x (.const c) ∧
                  a ≠ .app2 (.fbin .mul m' .f32) (.const c) x := fun m' x c =>
                ⟨fun h => hR ⟨m', x, c, h⟩, fun h => hL ⟨m', x, c, h⟩⟩
              have hsaDef := substTid_ne_mulF32_const hσSh haDef
              rw [substTid, readExpShift_ex2_default sites m (substTid σ a) hsaDef,
                  readExpShift_ex2_default sites m a haDef, iha.2]
              cases log2eMultipleShift sites a with
              | none => simp [substTid, iha.1]
              | some p => rcases p with ⟨z, kb⟩; cases kb <;> simp [substTid, iha.1]
        | _ => simp [substTid, readExpShift, iha.1]
      | _ => simp [substTid, readExpShift, iha.1]
    | _ => simp [substTid, readExpShift, iha.1]
  | .app2 f a b => by
    have iha := readExpShift_substTid_mutual sites hσNr hσSh a
    have ihb := readExpShift_substTid_mutual sites hσNr hσSh b
    refine ⟨?_, ?_⟩
    · cases f with
      | fbin op m ty =>
        cases op with
        | mul =>
          cases ty with
          | f32 =>
            by_cases h1 : ∃ m' x c, a = .app1 (.fun1 .lg2 m' .f32) x ∧ b = .const c
            · obtain ⟨m', x, c, rfl, rfl⟩ := h1
              have ihx := (readExpShift_substTid_mutual sites hσNr hσSh x).1
              simp only [substTid, readExpShift]
              split_ifs <;> simp [substTid, ihx]
            · by_cases h2 : ∃ m' y c, a = .const c ∧ b = .app1 (.fun1 .lg2 m' .f32) y
              · obtain ⟨m', y, c, rfl, rfl⟩ := h2
                have ihy := (readExpShift_substTid_mutual sites hσNr hσSh y).1
                simp only [substTid, readExpShift]
                split_ifs <;> simp [substTid, ihy]
              · have hd1 : ∀ m' x c, ¬(a = .app1 (.fun1 .lg2 m' .f32) x ∧ b = .const c) := fun m' x c h => h1 ⟨m', x, c, h⟩
                have hd2 : ∀ m' y c, ¬(a = .const c ∧ b = .app1 (.fun1 .lg2 m' .f32) y) := fun m' y c h => h2 ⟨m', y, c, h⟩
                have hsd1 : ∀ m' x c, ¬(substTid σ a = .app1 (.fun1 .lg2 m' .f32) x ∧ substTid σ b = .const c) := by
                  rintro m' x c ⟨hsa, hsb⟩
                  by_cases hbC : ∃ c0, b = .const c0
                  · obtain ⟨c0, rfl⟩ := hbC
                    have hnoLg : ∀ m'' u, a ≠ .app1 (.fun1 .lg2 m'' .f32) u := fun m'' u ha => hd1 m'' u c0 ⟨ha, rfl⟩
                    exact substTid_ne_lg2 hσSh hnoLg m' x hsa
                  · exact substTid_ne_const hσSh (fun c0 h => hbC ⟨c0, h⟩) c hsb
                have hsd2 : ∀ m' y c, ¬(substTid σ a = .const c ∧ substTid σ b = .app1 (.fun1 .lg2 m' .f32) y) := by
                  rintro m' y c ⟨hsa, hsb⟩
                  by_cases haC : ∃ c0, a = .const c0
                  · obtain ⟨c0, rfl⟩ := haC
                    have hnoLg : ∀ m'' u, b ≠ .app1 (.fun1 .lg2 m'' .f32) u := fun m'' u hb => hd2 m'' u c0 ⟨rfl, hb⟩
                    exact substTid_ne_lg2 hσSh hnoLg m' y hsb
                  · exact substTid_ne_const hσSh (fun c0 h => haC ⟨c0, h⟩) c hsa
                rw [substTid, readExpShift_mul_default sites m _ _ hsd1 hsd2,
                    readExpShift_mul_default sites m _ _ hd1 hd2, iha.1, ihb.1]; rfl
          | _ => simp [substTid, readExpShift, iha.1, ihb.1]
        | _ => simp [substTid, readExpShift, iha.1, ihb.1]
      | _ => simp [substTid, readExpShift, iha.1, ihb.1]
    · cases f with
      | fbin op m ty =>
        cases ty with
        | f32 =>
          cases op with
          | mul =>
            by_cases hbC : ∃ c, b = .const c
            · obtain ⟨c, rfl⟩ := hbC
              simp only [substTid, log2eMultipleShift]
              split_ifs <;> simp [iha.1]
            · have hnoB : ∀ c, b ≠ .const c := fun c h => hbC ⟨c, h⟩
              have hnoSB := substTid_ne_const hσSh hnoB
              by_cases haC : ∃ c, a = .const c
              · obtain ⟨c, rfl⟩ := haC
                have hEq1 : log2eMultipleShift sites (.app2 (.fbin .mul m .f32) (.const c) b) =
                    if c = fp32Log2e then some (readExpShift sites b, true) else none := by
                  cases b with | const c' => exact (hnoB c' rfl).elim | _ => rfl
                have hEq2 : log2eMultipleShift sites (.app2 (.fbin .mul m .f32) (.const c) (substTid σ b)) =
                    if c = fp32Log2e then some (readExpShift sites (substTid σ b), true) else none := by
                  cases hsb : substTid σ b with | const c' => exact (hnoSB c' hsb).elim | _ => rfl
                simp only [substTid, hEq1, hEq2, ihb.1]
                split_ifs <;> simp
              · have hnoA : ∀ c, a ≠ .const c := fun c h => haC ⟨c, h⟩
                have hnoSA := substTid_ne_const hσSh hnoA
                rw [substTid, log2eMultipleShift_mul_default sites m _ _ hnoSA hnoSB,
                    log2eMultipleShift_mul_default sites m _ _ hnoA hnoB]; rfl
          | sub | add =>
            simp only [substTid, log2eMultipleShift, iha.2, ihb.2]
            cases log2eMultipleShift sites a <;> cases log2eMultipleShift sites b <;> simp [substTid]
          | _ => simp [substTid, log2eMultipleShift]
        | _ => simp [substTid, log2eMultipleShift]
      | _ => simp [substTid, log2eMultipleShift]
  | .app3 f a b c => by
    have iha := readExpShift_substTid_mutual sites hσNr hσSh a
    have ihb := readExpShift_substTid_mutual sites hσNr hσSh b
    have ihc := readExpShift_substTid_mutual sites hσNr hσSh c
    refine ⟨?_, ?_⟩
    · cases f with
      | ffma m ty =>
        cases ty with
        | f32 =>
          by_cases h1 : ∃ m' x cv, a = .app1 (.fun1 .lg2 m' .f32) x ∧ b = .const cv
          · obtain ⟨m', x, cv, rfl, rfl⟩ := h1
            have ihx := (readExpShift_substTid_mutual sites hσNr hσSh x).1
            simp only [substTid, readExpShift]
            split_ifs <;> simp [substTid, ihx, ihc.1]
          · by_cases h2 : ∃ m' y cv, a = .const cv ∧ b = .app1 (.fun1 .lg2 m' .f32) y
            · obtain ⟨m', y, cv, rfl, rfl⟩ := h2
              have ihy := (readExpShift_substTid_mutual sites hσNr hσSh y).1
              simp only [substTid, readExpShift]
              split_ifs <;> simp [substTid, ihy, ihc.1]
            · have hd1 : ∀ m' x cv, ¬(a = .app1 (.fun1 .lg2 m' .f32) x ∧ b = .const cv) := fun m' x cv h => h1 ⟨m', x, cv, h⟩
              have hd2 : ∀ m' y cv, ¬(a = .const cv ∧ b = .app1 (.fun1 .lg2 m' .f32) y) := fun m' y cv h => h2 ⟨m', y, cv, h⟩
              have hsd1 : ∀ m' x cv, ¬(substTid σ a = .app1 (.fun1 .lg2 m' .f32) x ∧ substTid σ b = .const cv) := by
                rintro m' x cv ⟨hsa, hsb⟩
                by_cases hbC : ∃ c0, b = .const c0
                · obtain ⟨c0, rfl⟩ := hbC
                  exact substTid_ne_lg2 hσSh (fun m'' u ha => hd1 m'' u c0 ⟨ha, rfl⟩) m' x hsa
                · exact substTid_ne_const hσSh (fun c0 h => hbC ⟨c0, h⟩) cv hsb
              have hsd2 : ∀ m' y cv, ¬(substTid σ a = .const cv ∧ substTid σ b = .app1 (.fun1 .lg2 m' .f32) y) := by
                rintro m' y cv ⟨hsa, hsb⟩
                by_cases haC : ∃ c0, a = .const c0
                · obtain ⟨c0, rfl⟩ := haC
                  exact substTid_ne_lg2 hσSh (fun m'' u hb => hd2 m'' u c0 ⟨rfl, hb⟩) m' y hsb
                · exact substTid_ne_const hσSh (fun c0 h => haC ⟨c0, h⟩) cv hsa
              rw [substTid, readExpShift_ffma_default sites m _ _ _ hsd1 hsd2,
                  readExpShift_ffma_default sites m _ _ _ hd1 hd2, iha.1, ihb.1, ihc.1]; rfl
        | _ => simp [substTid, readExpShift, iha.1, ihb.1, ihc.1]
      | _ => simp [substTid, readExpShift, iha.1, ihb.1, ihc.1]
    · cases f with
      | selp =>
        simp only [substTid, log2eMultipleShift, ihb.2, ihc.2]
        cases log2eMultipleShift sites b <;> cases log2eMultipleShift sites c <;> simp [substTid, iha.1]
      | _ => simp [substTid, log2eMultipleShift]
termination_by t => sizeOf t
decreasing_by all_goals (try subst_vars; try simp_wf; try omega)

theorem substTidShiftSafe_readExpShift_mutual (sites : List Nat) :
    ∀ t : SymTerm, substTidShiftSafe t = true →
      substTidShiftSafe (readExpShift sites t) = true ∧
      ∀ p, log2eMultipleShift sites t = some p → substTidShiftSafe p.1 = true
  | .const z => fun _ => by
    refine ⟨rfl, fun p hp => ?_⟩
    cases z with
    | ofNat n =>
      cases n with
      | zero => simp [log2eMultipleShift] at hp; subst hp; rfl
      | succ k => cases hp
    | negSucc _ => cases hp
  | .var _ => fun _ => ⟨rfl, fun _ hp => by cases hp⟩
  | .unknown => fun _ => ⟨rfl, fun _ hp => by cases hp⟩
  | .app1 f a => fun h => by
    simp only [substTidShiftSafe] at h
    have ⟨haR, haL⟩ := substTidShiftSafe_readExpShift_mutual sites a h
    refine ⟨?_, fun _ hp => by cases hp⟩
    cases f with
    | assumed s =>
      simp only [readExpShift]; split_ifs <;> simp [substTidShiftSafe, h, haR]
    | fun1 op m ty =>
      cases op with
      | ex2 =>
        cases ty with
        | f32 =>
          by_cases hR : ∃ m' x c, a = .app2 (.fbin .mul m' .f32) x (.const c)
          · obtain ⟨m', x, c, rfl⟩ := hR
            simp only [substTidShiftSafe, Bool.and_eq_true] at h
            have ⟨hxR, _⟩ := substTidShiftSafe_readExpShift_mutual sites x h.1
            simp only [readExpShift]; split_ifs <;> simp [substTidShiftSafe, hxR]
          · by_cases hL : ∃ m' y c, a = .app2 (.fbin .mul m' .f32) (.const c) y
            · obtain ⟨m', y, c, rfl⟩ := hL
              have hnoY : ∀ c', y ≠ .const c' := fun c' hy => hR ⟨m', .const c, c', by rw [hy]⟩
              simp only [substTidShiftSafe, Bool.and_eq_true] at h
              have ⟨hyR, _⟩ := substTidShiftSafe_readExpShift_mutual sites y h.2
              have hEq : readExpShift sites (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) y)) =
                  if c = fp32Log2e then .app1 (.fun1 .exp m .f32) (readExpShift sites y)
                  else .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) (readExpShift sites y)) := by
                cases y with | const c' => exact (hnoY c' rfl).elim | _ => rfl
              rw [hEq]; split_ifs <;> simp [substTidShiftSafe, hyR]
            · have haDef : ∀ m' x c, a ≠ .app2 (.fbin .mul m' .f32) x (.const c) ∧
                  a ≠ .app2 (.fbin .mul m' .f32) (.const c) x := fun m' x c =>
                ⟨fun h => hR ⟨m', x, c, h⟩, fun h => hL ⟨m', x, c, h⟩⟩
              rw [readExpShift_ex2_default sites m a haDef]
              cases hl : log2eMultipleShift sites a with
              | none => exact haR
              | some p =>
                rcases p with ⟨z, kb⟩
                cases kb
                · exact haR
                · exact haL _ hl
        | _ => exact haR
      | _ => exact haR
    | _ => exact haR
  | .app2 f a b => fun h => by
    by_cases hmma : f = .mmaAcc
    · subst hmma
      cases b with
      | app3 fb x y i =>
        cases fb with
        | familyReadOf g s p =>
          simp only [substTidShiftSafe, Bool.and_eq_true] at h
          have ⟨hcR, _⟩ := substTidShiftSafe_readExpShift_mutual sites a h.1.1.1.1
          have hbFull : substTidShiftSafe (.app3 (.familyReadOf g s p) x y i) = true := by
            simp [substTidShiftSafe, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
          have ⟨hbR, _⟩ := substTidShiftSafe_readExpShift_mutual sites (.app3 (.familyReadOf g s p) x y i) hbFull
          simp only [readExpShift, substTidShiftSafe, Bool.and_eq_true] at hbR ⊢
          exact ⟨⟨⟨⟨⟨hcR, hbR.1.1.1⟩, hbR.1.1.2⟩, hbR.1.2⟩, hbR.2⟩, fun _ hp => by cases hp⟩
        | _ => simp [substTidShiftSafe] at h
      | app2 fb x y =>
        cases fb with
        | readOf g s p =>
          simp only [substTidShiftSafe, Bool.and_eq_true] at h
          have ⟨hcR, _⟩ := substTidShiftSafe_readExpShift_mutual sites a h.1.1
          have hbFull : substTidShiftSafe (.app2 (.readOf g s p) x y) = true := by
            simp [substTidShiftSafe, h.1.2, h.2]
          have ⟨hbR, _⟩ := substTidShiftSafe_readExpShift_mutual sites (.app2 (.readOf g s p) x y) hbFull
          simp only [readExpShift, substTidShiftSafe, Bool.and_eq_true] at hbR ⊢
          exact ⟨⟨⟨hcR, hbR.1⟩, hbR.2⟩, fun _ hp => by cases hp⟩
        | _ => simp [substTidShiftSafe] at h
      | _ => simp [substTidShiftSafe] at h
    · have h' : substTidShiftSafe a = true ∧ substTidShiftSafe b = true := by
        cases f with
        | mmaAcc => exact (hmma rfl).elim
        | _ => simpa [substTidShiftSafe] using h
      have ⟨haR, haL⟩ := substTidShiftSafe_readExpShift_mutual sites a h'.1
      have ⟨hbR, hbL⟩ := substTidShiftSafe_readExpShift_mutual sites b h'.2
      refine ⟨?_, ?_⟩
      · cases f with
        | fbin op m ty =>
          cases op with
          | mul =>
            cases ty with
            | f32 =>
              by_cases h1 : ∃ m' x cv, a = .app1 (.fun1 .lg2 m' .f32) x ∧ b = .const cv
              · obtain ⟨m', x, cv, rfl, rfl⟩ := h1
                have ⟨hxR, _⟩ := substTidShiftSafe_readExpShift_mutual sites x h'.1
                simp only [readExpShift]; split_ifs <;> simp only [substTidShiftSafe, hxR, Bool.and_self]
              · by_cases h2 : ∃ m' y cv, a = .const cv ∧ b = .app1 (.fun1 .lg2 m' .f32) y
                · obtain ⟨m', y, cv, rfl, rfl⟩ := h2
                  have ⟨hyR, _⟩ := substTidShiftSafe_readExpShift_mutual sites y h'.2
                  simp only [readExpShift]; split_ifs <;> simp only [substTidShiftSafe, hyR, Bool.and_self]
                · rw [readExpShift_mul_default sites m a b (fun m' x c hh => h1 ⟨m', x, c, hh⟩)
                      (fun m' y c hh => h2 ⟨m', y, c, hh⟩)]
                  simp only [substTidShiftSafe, haR, hbR, Bool.and_self]
            | _ => simp only [readExpShift, substTidShiftSafe, haR, hbR, Bool.and_self]
          | _ => simp only [readExpShift, substTidShiftSafe, haR, hbR, Bool.and_self]
        | mmaAcc => exact (hmma rfl).elim
        | _ => simp only [readExpShift, substTidShiftSafe, haR, hbR, Bool.and_self]
      · intro p hp
        cases f with
        | fbin op m ty =>
          cases ty with
          | f32 =>
            cases op with
            | mul =>
              by_cases hbC : ∃ cv, b = .const cv
              · obtain ⟨cv, rfl⟩ := hbC
                simp only [log2eMultipleShift] at hp
                split_ifs at hp; simp only [Option.some.injEq] at hp; subst hp; exact haR
              · have hnoB : ∀ c, b ≠ .const c := fun c hh => hbC ⟨c, hh⟩
                by_cases haC : ∃ cv, a = .const cv
                · obtain ⟨cv, rfl⟩ := haC
                  have hEq : log2eMultipleShift sites (.app2 (.fbin .mul m .f32) (.const cv) b) =
                      if cv = fp32Log2e then some (readExpShift sites b, true) else none := by
                    cases b with | const c' => exact (hnoB c' rfl).elim | _ => rfl
                  rw [hEq] at hp; split_ifs at hp; simp only [Option.some.injEq] at hp; subst hp; exact hbR
                · rw [log2eMultipleShift_mul_default sites m a b (fun c hh => haC ⟨c, hh⟩) hnoB] at hp
                  cases hp
            | sub | add =>
              simp only [log2eMultipleShift] at hp
              cases hla : log2eMultipleShift sites a with
              | none => simp only [hla, reduceCtorEq] at hp
              | some pa =>
                cases hlb : log2eMultipleShift sites b with
                | none => simp only [hla, hlb, reduceCtorEq] at hp
                | some pb =>
                  simp only [hla, hlb, Option.some.injEq] at hp; subst hp
                  simp only [substTidShiftSafe, haL _ hla, hbL _ hlb, Bool.and_self]
            | _ => simp only [log2eMultipleShift, reduceCtorEq] at hp
          | _ => simp only [log2eMultipleShift, reduceCtorEq] at hp
        | _ => simp only [log2eMultipleShift, reduceCtorEq] at hp
  | .app3 f a b c => fun h => by
    cases f with
    | reduce _ _ | substHoles _ _ => simp only [substTidShiftSafe, Bool.false_eq_true] at h
    | familyReadOf g s p =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      have ⟨haR, _⟩ := substTidShiftSafe_readExpShift_mutual sites a h.1.1.1
      have ⟨hbR, _⟩ := substTidShiftSafe_readExpShift_mutual sites b h.1.1.2
      refine ⟨?_, fun _ hp => by cases hp⟩
      simp only [readExpShift, substTidShiftSafe, haR, hbR, readExpShift_eq_self_of_noRounding h.2, h.1.2, h.2, Bool.and_self]
    | ffma m ty =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      have ⟨haR, _⟩ := substTidShiftSafe_readExpShift_mutual sites a h.1.1
      have ⟨hbR, _⟩ := substTidShiftSafe_readExpShift_mutual sites b h.1.2
      have ⟨hcR, _⟩ := substTidShiftSafe_readExpShift_mutual sites c h.2
      refine ⟨?_, fun _ hp => by cases hp⟩
      cases ty with
      | f32 =>
        by_cases h1 : ∃ m' x cv, a = .app1 (.fun1 .lg2 m' .f32) x ∧ b = .const cv
        · obtain ⟨m', x, cv, rfl, rfl⟩ := h1
          have ⟨hxR, _⟩ := substTidShiftSafe_readExpShift_mutual sites x h.1.1
          simp only [readExpShift]; split_ifs <;> simp only [substTidShiftSafe, hxR, hcR, Bool.and_self]
        · by_cases h2 : ∃ m' y cv, a = .const cv ∧ b = .app1 (.fun1 .lg2 m' .f32) y
          · obtain ⟨m', y, cv, rfl, rfl⟩ := h2
            have ⟨hyR, _⟩ := substTidShiftSafe_readExpShift_mutual sites y h.1.2
            simp only [readExpShift]; split_ifs <;> simp only [substTidShiftSafe, hyR, hcR, Bool.and_self]
          · rw [readExpShift_ffma_default sites m a b c (fun m' x cv hh => h1 ⟨m', x, cv, hh⟩)
                (fun m' y cv hh => h2 ⟨m', y, cv, hh⟩)]
            simp only [substTidShiftSafe, haR, hbR, hcR, Bool.and_self]
      | _ => simp only [readExpShift, substTidShiftSafe, haR, hbR, hcR, Bool.and_self]
    | selp =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      have ⟨haR, _⟩ := substTidShiftSafe_readExpShift_mutual sites a h.1.1
      have ⟨hbR, hbL⟩ := substTidShiftSafe_readExpShift_mutual sites b h.1.2
      have ⟨hcR, hcL⟩ := substTidShiftSafe_readExpShift_mutual sites c h.2
      refine ⟨by simp only [readExpShift, substTidShiftSafe, haR, hbR, hcR, Bool.and_self], fun p hp => ?_⟩
      simp only [log2eMultipleShift] at hp
      cases hlb : log2eMultipleShift sites b with
      | none => simp only [hlb, reduceCtorEq] at hp
      | some pb =>
        cases hlc : log2eMultipleShift sites c with
        | none => simp only [hlb, hlc, reduceCtorEq] at hp
        | some pc =>
          simp only [hlb, hlc, Option.some.injEq] at hp; subst hp
          simp only [substTidShiftSafe, haR, hbL _ hlb, hcL _ hlc, Bool.and_self]
    | wgElemOf _ _ _ | bfe _ | madLo _ | madWide _ | prmt | ffmaMix _ _ _ =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      have ⟨haR, _⟩ := substTidShiftSafe_readExpShift_mutual sites a h.1.1
      have ⟨hbR, _⟩ := substTidShiftSafe_readExpShift_mutual sites b h.1.2
      have ⟨hcR, _⟩ := substTidShiftSafe_readExpShift_mutual sites c h.2
      exact ⟨by simp only [readExpShift, substTidShiftSafe, haR, hbR, hcR, Bool.and_self], fun _ hp => by cases hp⟩
termination_by t => sizeOf t
decreasing_by all_goals (try subst_vars; try simp_wf; try omega)

section SubstTidEval

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Environment `env` with `.tid` overridden by an arbitrary `Option (Val 𝕜)` (including `none`). -/
def envSetTidVal (env : Var → Option (Val 𝕜)) (v : Option (Val 𝕜)) : Var → Option (Val 𝕜) :=
  fun x => if x = .tid then v else env x

theorem EnvGlobalAgree.setTidVal {env0 env : Var → Option (Val 𝕜)} (h : EnvGlobalAgree env0 env)
    (v : Option (Val 𝕜)) : EnvGlobalAgree env0 (envSetTidVal env v) := by
  intro x hx
  have hne : x ≠ .tid := by intro heq; subst heq; simp [isLocalVar] at hx
  simp only [envSetTidVal, hne, ↓reduceIte]
  exact h x hx

theorem EnvShiftAgree.setTidVal {envS envHw : Var → Option (Val 𝕜)} (h : EnvShiftAgree envS envHw)
    (v : Option (Val 𝕜)) : EnvShiftAgree (envSetTidVal envS v) (envSetTidVal envHw v) := by
  intro x hx
  simp only [envSetTidVal]
  split_ifs
  · rfl
  · exact h x hx

private theorem eval_int_eq_of_setTidVal {env : Var → Option (Val 𝕜)} {v : Option (Val 𝕜)} :
    ∀ {t : SymTerm}, noLocalVars t = true →
      t.eval (envIntsS env) = t.eval (envIntsS (envSetTidVal env v)) := by
  have hagree : EnvGlobalAgree env (envSetTidVal env v) := (EnvGlobalAgree.refl env).setTidVal v
  intro t
  induction t with
  | const _ | unknown => intro _; rfl
  | var x =>
    intro h
    simp only [noLocalVars, Bool.not_eq_true'] at h
    simp only [SymTerm.eval, envIntsS, hagree x h]
  | app1 f a iha =>
    intro h
    simp only [noLocalVars] at h
    simp only [SymTerm.eval, iha h, Option.bind_eq_bind]
    cases a.eval (envIntsS (envSetTidVal env v)) with
    | none => rfl
    | some z =>
      cases f with
      | initCell w => simp only [Option.bind_some, Fn1.evalIn, envIntsS, hagree (.initCell z w) rfl]
      | _ => rfl
  | app2 f a b iha ihb =>
    intro h
    simp only [noLocalVars, Bool.and_eq_true] at h
    simp only [SymTerm.eval, iha h.1, ihb h.2]
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f with
    | familyReadOf _ _ _ | wgElemOf _ _ _ | reduce _ _ | substHoles _ => simp [noLocalVars] at h
    | _ =>
      simp only [noLocalVars, Bool.and_eq_true] at h
      simp only [SymTerm.eval, iha h.1.1, ihb h.1.2, ihc h.2]

theorem indexInts_substTid_val_of_noLocalVars {env : Var → Option (Val 𝕜)} {σ : SymTerm} {v : Option (Val 𝕜)} :
    ∀ {c : SymTerm}, noLocalVars c = true →
      (substTid σ c).indexInts env = c.indexInts (envSetTidVal env v) := by
  intro c
  induction c with
  | const z =>
    intro _; cases z with | ofNat n => cases n <;> rfl | negSucc _ => rfl
  | var x => intro h; rw [substTid_of_noLocalVars h]; cases x <;> rfl
  | unknown => intro _; rfl
  | app1 _ _ _ => intro h; rw [substTid_of_noLocalVars h]; rfl
  | app2 f a b _ ihb =>
    intro h
    cases f with
    | idxCons =>
      simp only [noLocalVars, Bool.and_eq_true] at h
      have hsubA : substTid σ a = a := substTid_of_noLocalVars h.1
      rw [substTid, hsubA]
      simp only [SymTerm.indexInts, ihb h.2, Option.bind_eq_bind]
      exact congrArg (Option.bind · _) (eval_int_eq_of_setTidVal (v := v) h.1)
    | _ => rw [substTid_of_noLocalVars h]; rfl
  | app3 _ _ _ _ _ _ _ => intro h; rw [substTid_of_noLocalVars h]; rfl

theorem hwVal_substTid_val {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {σ : SymTerm} {v : Option (Val 𝕜)} (hσHw : σ.hwVal unspecified env M0 = v) :
    ∀ (t : SymTerm), substTidShiftSafe t = true →
      (substTid σ t).hwVal unspecified env M0 = t.hwVal unspecified (envSetTidVal env v) M0
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var x, _ => by cases x <;> simp [substTid, SymTerm.hwVal, envSetTidVal, hσHw]
  | .app1 f a, h => by
    simp only [substTid, SymTerm.hwVal, hwVal_substTid_val hσHw a h]
  | .app2 f a b, h => by
    have hagree : EnvGlobalAgree env (envSetTidVal env v) := (EnvGlobalAgree.refl env).setTidVal v
    cases f with
    | mmaAcc =>
      cases b with
      | app3 fb x y i =>
        cases fb with
        | familyReadOf g s p =>
          simp only [substTidShiftSafe, Bool.and_eq_true] at h
          have hcEq := hwVal_substTid_val hσHw a h.1.1.1.1
          have hxEq := hwVal_substTid_val hσHw x h.1.1.1.2
          have hyEq := hwVal_substTid_val hσHw y h.1.1.2
          have hiEq := indexInts_substTid_val_of_noLocalVars (env := env) (σ := σ) (v := v) h.1.2
          simp only [substTid, SymTerm.hwVal, SymTerm.hwProducts, SymTerm.hwProductsFp8, hcEq, hxEq, hyEq, hiEq,
            envSetTidVal, reduceCtorEq, ↓reduceIte]
        | _ => simp [substTidShiftSafe] at h
      | app2 fb x y =>
        cases fb with
        | readOf g s p =>
          simp only [substTidShiftSafe, Bool.and_eq_true] at h
          have hcEq := hwVal_substTid_val hσHw a h.1.1
          have hxEq := hwVal_substTid_val hσHw x h.1.2
          have hyEq := hwVal_substTid_val hσHw y h.2
          simp only [substTid, SymTerm.hwVal, SymTerm.hwProducts, SymTerm.hwProductsFp8, hcEq, hxEq, hyEq,
            envSetTidVal, reduceCtorEq, ↓reduceIte]
        | _ => simp [substTidShiftSafe] at h
      | _ => simp [substTidShiftSafe] at h
    | _ =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, hwVal_substTid_val hσHw a h.1, hwVal_substTid_val hσHw b h.2]
      cases a.hwVal unspecified (envSetTidVal env v) M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases b.hwVal unspecified (envSetTidVal env v) M0 <;> simp only [Option.bind_none, Option.bind_some]
      unfold Fn2.hwEvalWithInf
      rw [fn2_hwEval_eq_of_agree hagree]
  | .app3 f a b c, h => by
    cases f with
    | reduce _ _ | substHoles _ _ => simp [substTidShiftSafe] at h
    | familyReadOf g s p =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, hwVal_substTid_val hσHw a h.1.1.1, hwVal_substTid_val hσHw b h.1.1.2,
        indexInts_substTid_val_of_noLocalVars (v := v) h.1.2, envSetTidVal, reduceCtorEq, ↓reduceIte]
    | wgElemOf g s p =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, hwVal_substTid_val hσHw a h.1.1, hwVal_substTid_val hσHw b h.1.2,
        hwVal_substTid_val hσHw c h.2, envSetTidVal, reduceCtorEq, ↓reduceIte]
    | selp | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, hwVal_substTid_val hσHw a h.1.1, hwVal_substTid_val hσHw b h.1.2,
        hwVal_substTid_val hσHw c h.2]

theorem shiftEvalVal_substTid_val {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {σ : SymTerm} {v : Option (Val 𝕜)}
    (hσS : shiftEvalVal sites unspecified envS envHw M0 σ = v)
    (hσHw : σ.hwVal unspecified envHw M0 = v) :
    ∀ {t : SymTerm}, substTidShiftSafe t = true →
      shiftEvalVal sites unspecified envS envHw M0 (substTid σ t) =
        shiftEvalVal sites unspecified (envSetTidVal envS v) (envSetTidVal envHw v) M0 t := by
  have hagS : EnvGlobalAgree envS (envSetTidVal envS v) := (EnvGlobalAgree.refl envS).setTidVal v
  intro t
  induction t with
  | const _ | unknown => intro _; rfl
  | var x =>
    intro _
    cases x <;> simp [substTid, shiftEvalVal, envSetTidVal, hσS]
  | app1 f a iha =>
    intro h
    cases f with
    | assumed s =>
      simp only [substTid, shiftEvalVal]
      split_ifs
      · exact hwVal_substTid_val hσHw a h
      · exact iha h
    | _ => simp only [substTid, shiftEvalVal, iha h]
  | app2 f a b iha ihb =>
    intro h
    have hab : substTidShiftSafe a = true ∧ substTidShiftSafe b = true := by
      cases f with
      | mmaAcc =>
        cases b with
        | app3 fb x y i =>
          cases fb with
          | familyReadOf _ _ _ =>
            simp only [substTidShiftSafe, Bool.and_eq_true] at h
            exact ⟨h.1.1.1.1, by simp [substTidShiftSafe, h.1.1.1.2, h.1.1.2, h.1.2, h.2]⟩
          | _ => simp [substTidShiftSafe] at h
        | app2 fb x y =>
          cases fb with
          | readOf _ _ _ =>
            simp only [substTidShiftSafe, Bool.and_eq_true] at h
            exact ⟨h.1.1, by simp [substTidShiftSafe, h.1.2, h.2]⟩
          | _ => simp [substTidShiftSafe] at h
        | _ => simp [substTidShiftSafe] at h
      | _ => simpa [substTidShiftSafe] using h
    simp only [substTid, shiftEvalVal, iha hab.1, ihb hab.2]
    cases shiftEvalVal sites unspecified (envSetTidVal envS v) (envSetTidVal envHw v) M0 a <;>
      simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
    cases shiftEvalVal sites unspecified (envSetTidVal envS v) (envSetTidVal envHw v) M0 b <;>
      simp only [Option.bind_none, Option.bind_some]
    exact (fn2_evalVal_eq_of_agree hagS f _ _).symm
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f with
    | reduce _ _ | substHoles _ _ => simp [substTidShiftSafe] at h
    | familyReadOf g s p =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      simp only [substTid, shiftEvalVal, iha h.1.1.1, ihb h.1.1.2,
        indexInts_substTid_val_of_noLocalVars (v := v) h.1.2, envSetTidVal, reduceCtorEq, ↓reduceIte]
    | wgElemOf g s p =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      simp only [substTid, shiftEvalVal, iha h.1.1, ihb h.1.2, ihc h.2,
        envSetTidVal, reduceCtorEq, ↓reduceIte]
    | selp | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [substTidShiftSafe, Bool.and_eq_true] at h
      simp only [substTid, shiftEvalVal, iha h.1.1, ihb h.1.2, ihc h.2]

/-- General `substTid` factoring rule under shift-reading: if `σ` is exact (`ShiftExact σ` and
`isSubstTidShape σ = true`), `base` is `SubstTidSafe`, and `ShiftDyHolds` holds for `base` in the
`.tid`-substituted environments `(envSetTidVal envS vσ, envSetTidVal envHw vσ)`, then `ShiftDyHolds`
holds for `substTid σ base` in `(envS, envHw)` with the exact same `DyEst`. -/
theorem rule_shift_substTid_dy {sites : List Nat} {e : DyEst} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {σ base : SymTerm}
    (hsh : EnvShiftAgree envS envHw)
    (hσ : ShiftExact σ) (hσSh : isSubstTidShape σ = true) (hsafe : SubstTidSafe base)
    (hbase : ShiftDyHolds sites e unspecified
      (envSetTidVal envS (σ.evalVal envHw M0)) (envSetTidVal envHw (σ.evalVal envHw M0)) M0 F base) :
    ShiftDyHolds sites e unspecified envS envHw M0 F (substTid σ base) := by
  have hσHw : σ.hwVal unspecified envHw M0 = σ.evalVal envHw M0 := hwVal_eq_evalVal _ _ _ _ hσ.1
  have hσS : shiftEvalVal sites unspecified envS envHw M0 σ = σ.evalVal envHw M0 := by
    have h1 := shiftVal_of_noRounding (sites := sites) (unspecified := unspecified) (M0 := M0) hsh hσ.1 hσ.2
    simpa only [shiftVal, readExpShift_eq_self_of_noRounding hσ.1] using h1
  have hShEq : shiftVal sites unspecified envS envHw M0 (substTid σ base) =
      shiftVal sites unspecified (envSetTidVal envS (σ.evalVal envHw M0))
        (envSetTidVal envHw (σ.evalVal envHw M0)) M0 base := by
    simp only [shiftVal, (readExpShift_substTid_mutual sites hσ.1 hσSh base).1]
    exact shiftEvalVal_substTid_val hσS hσHw (substTidShiftSafe_readExpShift_mutual sites base hsafe).1
  have hHwEq : (substTid σ base).hwVal unspecified envHw M0 =
      base.hwVal unspecified (envSetTidVal envHw (σ.evalVal envHw M0)) M0 :=
    hwVal_substTid_val hσHw base hsafe
  refine ⟨hbase.1, hbase.2.1, fun vE hvE => ?_⟩
  rw [hShEq] at hvE
  rw [hHwEq]
  exact hbase.2.2 vE hvE

/-- O(1)-size list membership witness by index (eliminates O(n²) nested `List.Mem.tail` chains). -/
theorem mem_of_idx {α : Type _} {l : List α} {a : α} (i : Nat) (h : l[i]? = some a) : a ∈ l :=
  List.mem_of_getElem? h

end SubstTidEval

end SubstTidShift

/-! ## 10. Flat Topological `SymDagOp` Table (`dagTerm_shiftExact` & `dagTerm_substTidSafe`) -/

section SymDagTable

/-- Flat topological DAG node constructing a `SymTerm` from earlier table indices (O(|DAG|) size
and O(|DAG|) kernel verification of `ShiftExact` and `SubstTidSafe` without top-level `def` bloat). -/
inductive SymDagOp where
  | const (z : ℤ)
  | var (v : Var)
  | unknown
  | app1 (f : Fn1) (a : Nat)
  | app2 (f : Fn2) (a b : Nat)
  | app3 (f : Fn3) (a b c : Nat)
  | ext (t : SymTerm)
  deriving Repr

/-- Evaluate one `SymDagOp` against the already-evaluated prefix table. -/
def SymDagOp.eval (tbl : Array SymTerm) : SymDagOp → SymTerm
  | .const z => .const z
  | .var v => .var v
  | .unknown => .unknown
  | .app1 f a => .app1 f (tbl.getD a .unknown)
  | .app2 f a b => .app2 f (tbl.getD a .unknown) (tbl.getD b .unknown)
  | .app3 f a b c => .app3 f (tbl.getD a .unknown) (tbl.getD b .unknown) (tbl.getD c .unknown)
  | .ext t => t

/-- Evaluate one chunk of `SymDagOp`s onto an accumulator table. -/
def evalSymDagChunk (tbl : Array SymTerm) (ops : List SymDagOp) : Array SymTerm :=
  ops.foldl (fun acc op => acc.push (op.eval acc)) tbl

/-- Evaluate a list of chunks of `SymDagOp`s into a single flat `SymTerm` table. -/
def evalSymDagChunks (chunks : List (List SymDagOp)) : Array SymTerm :=
  chunks.foldl evalSymDagChunk #[]

/-- Lookup entry `i` of an evaluated `SymDagOp` table (definitionally equal to the exact `SymTerm`,
while remaining un-unfolded in `WriteFits` proof terms). -/
def dagTerm (tbl : Array SymTerm) (i : Nat) : SymTerm :=
  tbl.getD i .unknown

/-- O(1) per-node `ShiftExact` check on a flat `SymDagOp`. -/
def SymDagOp.isShiftExact : SymDagOp → Bool
  | .const _ | .unknown => true
  | .var v => !isExactCallVar v
  | .app1 f _ => !f.rounds
  | .app2 f _ _ => !f.rounds
  | .app3 f _ _ _ => !f.rounds
  | .ext t => t.noRounding && noExactCallVars t

/-- O(|DAG|) `ShiftExact` checker over chunked `SymDagOp` lists (never unfolds trees). -/
def checkDagShiftExact (chunks : List (List SymDagOp)) : Bool :=
  chunks.all fun ops => ops.all SymDagOp.isShiftExact

private theorem array_getD_push_prop {P : SymTerm → Prop} (hUnk : P .unknown)
    {tbl : Array SymTerm} (htbl : ∀ j, P (tbl.getD j .unknown))
    {x : SymTerm} (hx : P x) (j : Nat) :
    P ((tbl.push x).getD j .unknown) := by
  simp only [Array.getD]
  split_ifs with h1
  · by_cases hlt : j < tbl.size
    · change P ((tbl.push x)[j])
      rw [Array.getElem_push_lt hlt]
      have h0 := htbl j
      simp only [Array.getD, hlt, ↓reduceDIte] at h0
      exact h0
    · have hjeq : j = tbl.size := by simp [Array.size_push] at h1; omega
      subst hjeq
      change P ((tbl.push x)[tbl.size])
      rw [Array.getElem_push_eq]
      exact hx
  · exact hUnk

private theorem symDagOp_eval_shiftExact {tbl : Array SymTerm}
    (htbl : ∀ j, ShiftExact (tbl.getD j .unknown)) {op : SymDagOp}
    (hop : op.isShiftExact = true) : ShiftExact (op.eval tbl) := by
  cases op with
  | const z => exact ShiftExact.const z
  | unknown => exact ShiftExact.unknown
  | var v =>
    simp only [SymDagOp.isShiftExact, Bool.not_eq_true'] at hop
    exact ShiftExact.var hop
  | app1 f a =>
    simp only [SymDagOp.isShiftExact, Bool.not_eq_true'] at hop
    exact ShiftExact.app1 hop (htbl a)
  | app2 f a b =>
    simp only [SymDagOp.isShiftExact, Bool.not_eq_true'] at hop
    exact ShiftExact.app2 hop (htbl a) (htbl b)
  | app3 f a b c =>
    simp only [SymDagOp.isShiftExact, Bool.not_eq_true'] at hop
    exact ShiftExact.app3 hop (htbl a) (htbl b) (htbl c)
  | ext t =>
    exact ShiftExact.of_decide hop

private theorem evalSymDagChunk_shiftExact {ops : List SymDagOp}
    (hops : ops.all SymDagOp.isShiftExact = true) :
    ∀ {tbl : Array SymTerm}, (∀ j, ShiftExact (tbl.getD j .unknown)) →
      ∀ j, ShiftExact ((evalSymDagChunk tbl ops).getD j .unknown) := by
  induction ops with
  | nil => intro tbl htbl j; exact htbl j
  | cons op rest ih =>
    intro tbl htbl j
    simp only [List.all_cons, Bool.and_eq_true] at hops
    exact ih hops.2 (array_getD_push_prop ShiftExact.unknown htbl (symDagOp_eval_shiftExact htbl hops.1)) j

/-- Every entry of `evalSymDagChunks chunks` is `ShiftExact` whenever `checkDagShiftExact chunks = true`. -/
theorem dagTerm_shiftExact {chunks : List (List SymDagOp)}
    (h : checkDagShiftExact chunks = true) (i : Nat) :
    ShiftExact (dagTerm (evalSymDagChunks chunks) i) := by
  suffices ∀ (cs : List (List SymDagOp)), (cs.all fun ops => ops.all SymDagOp.isShiftExact) = true →
      ∀ (tbl : Array SymTerm), (∀ j, ShiftExact (tbl.getD j .unknown)) →
        ∀ j, ShiftExact ((cs.foldl evalSymDagChunk tbl).getD j .unknown) by
    exact this chunks h #[] (fun j => by simp [Array.getD]; exact ShiftExact.unknown) i
  intro cs
  induction cs with
  | nil => intro _ tbl htbl j; exact htbl j
  | cons ops rest ih =>
    intro hcs tbl htbl j
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    exact ih hcs.2 (evalSymDagChunk tbl ops) (evalSymDagChunk_shiftExact hcs.1 htbl) j

/-- O(1) per-node `SubstTidSafe` check on a flat `SymDagOp`. -/
def SymDagOp.isSubstTidSafe : SymDagOp → Bool
  | .const _ | .var _ | .unknown => true
  | .app1 _ _ => true
  | .app2 f _ _ => !(f == .mmaAcc)
  | .app3 (.reduce ..) _ _ _ | .app3 (.substHoles ..) _ _ _ | .app3 (.familyReadOf ..) _ _ _ => false
  | .app3 _ _ _ _ => true
  | .ext t => substTidShiftSafe t

/-- O(|DAG|) `SubstTidSafe` checker over chunked `SymDagOp` lists (never unfolds trees). -/
def checkDagSubstTidSafe (chunks : List (List SymDagOp)) : Bool :=
  chunks.all fun ops => ops.all SymDagOp.isSubstTidSafe

private theorem symDagOp_eval_substTidSafe {tbl : Array SymTerm}
    (htbl : ∀ j, SubstTidSafe (tbl.getD j .unknown)) {op : SymDagOp}
    (hop : op.isSubstTidSafe = true) : SubstTidSafe (op.eval tbl) := by
  cases op with
  | const z => exact SubstTidSafe.const z
  | var v => exact SubstTidSafe.var v
  | unknown => exact SubstTidSafe.unknown
  | app1 _ a => exact SubstTidSafe.app1 (htbl a)
  | app2 f a b =>
    simp only [SymDagOp.isSubstTidSafe, Bool.not_eq_true'] at hop
    exact SubstTidSafe.app2 hop (htbl a) (htbl b)
  | app3 f a b c =>
    cases f with
    | reduce _ _ | substHoles _ _ | familyReadOf _ _ _ =>
      simp only [SymDagOp.isSubstTidSafe, Bool.false_eq_true] at hop
    | _ => exact SubstTidSafe.app3 rfl (htbl a) (htbl b) (htbl c)
  | ext t => exact SubstTidSafe.of_decide hop

private theorem evalSymDagChunk_substTidSafe {ops : List SymDagOp}
    (hops : ops.all SymDagOp.isSubstTidSafe = true) :
    ∀ {tbl : Array SymTerm}, (∀ j, SubstTidSafe (tbl.getD j .unknown)) →
      ∀ j, SubstTidSafe ((evalSymDagChunk tbl ops).getD j .unknown) := by
  induction ops with
  | nil => intro tbl htbl j; exact htbl j
  | cons op rest ih =>
    intro tbl htbl j
    simp only [List.all_cons, Bool.and_eq_true] at hops
    exact ih hops.2 (array_getD_push_prop SubstTidSafe.unknown htbl (symDagOp_eval_substTidSafe htbl hops.1)) j

/-- Every entry of `evalSymDagChunks chunks` is `SubstTidSafe` whenever `checkDagSubstTidSafe chunks = true`. -/
theorem dagTerm_substTidSafe {chunks : List (List SymDagOp)}
    (h : checkDagSubstTidSafe chunks = true) (i : Nat) :
    SubstTidSafe (dagTerm (evalSymDagChunks chunks) i) := by
  suffices ∀ (cs : List (List SymDagOp)), (cs.all fun ops => ops.all SymDagOp.isSubstTidSafe) = true →
      ∀ (tbl : Array SymTerm), (∀ j, SubstTidSafe (tbl.getD j .unknown)) →
        ∀ j, SubstTidSafe ((cs.foldl evalSymDagChunk tbl).getD j .unknown) by
    exact this chunks h #[] (fun j => by simp [Array.getD]; exact SubstTidSafe.unknown) i
  intro cs
  induction cs with
  | nil => intro _ tbl htbl j; exact htbl j
  | cons ops rest ih =>
    intro hcs tbl htbl j
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    exact ih hcs.2 (evalSymDagChunk tbl ops) (evalSymDagChunk_substTidSafe hcs.1 htbl) j

/-- Pure total decimal Nat parser for compact `String`-encoded exact DAG topologies. -/
def parseNatSimple (s : String) : Nat :=
  s.foldl (fun acc c => if '0' ≤ c && c ≤ '9' then acc * 10 + (c.toNat - '0'.toNat) else acc) 0

/-- Decode one `,`-delimited record from a compact exact-DAG `blob` using ONLY operator tables
`(f1s, f2s, f3s, vs, cs)`. Out-of-range indices safely evaluate to `.unknown`. -/
def decodeExactDagEntry (f1s : List Fn1) (f2s : List Fn2) (f3s : List Fn3)
    (vs : List Var) (cs : List ℤ) (tbl : Array SymTerm) (recStr : String) : SymTerm :=
  match recStr.splitOn "," with
  | ["0", ci] => .const (cs.getD (parseNatSimple ci) 0)
  | ["1", vi] =>
    match vs[parseNatSimple vi]? with
    | some v => .var v
    | none => .unknown
  | ["2"] => .unknown
  | ["3", fi, ai] =>
    match f1s[parseNatSimple fi]? with
    | some f => .app1 f (tbl.getD (parseNatSimple ai) .unknown)
    | none => .unknown
  | ["4", fi, ai, bi] =>
    match f2s[parseNatSimple fi]? with
    | some f => .app2 f (tbl.getD (parseNatSimple ai) .unknown) (tbl.getD (parseNatSimple bi) .unknown)
    | none => .unknown
  | ["5", fi, ai, bi, ci] =>
    match f3s[parseNatSimple fi]? with
    | some f =>
      .app3 f (tbl.getD (parseNatSimple ai) .unknown) (tbl.getD (parseNatSimple bi) .unknown)
        (tbl.getD (parseNatSimple ci) .unknown)
    | none => .unknown
  | _ => .unknown

/-- Decode a `;`-delimited compact exact-DAG `blob` into `Array SymTerm` (compiles as 1 `String`
literal in < 0.5s with ~50 MB RAM, definitionally exact). -/
def decodeExactDag (f1s : List Fn1) (f2s : List Fn2) (f3s : List Fn3)
    (vs : List Var) (cs : List ℤ) (blob : String) : Array SymTerm :=
  (blob.splitOn ";").foldl (fun tbl s => tbl.push (decodeExactDagEntry f1s f2s f3s vs cs tbl s)) #[]

/-- O(|opTables|) `ShiftExact` check (~200 items total; kernel NEVER needs to parse `blob`!). -/
def checkExactDagShiftExact (f1s : List Fn1) (f2s : List Fn2) (f3s : List Fn3) (vs : List Var) : Bool :=
  f1s.all (fun f => !f.rounds) &&
  f2s.all (fun f => !f.rounds) &&
  f3s.all (fun f => !f.rounds) &&
  vs.all (fun v => !isExactCallVar v)

/-- O(|opTables|) `SubstTidSafe` check (~30 items total; kernel NEVER needs to parse `blob`!). -/
def checkExactDagSubstTidSafe (f2s : List Fn2) (f3s : List Fn3) : Bool :=
  f2s.all (fun f => !(f == .mmaAcc)) &&
  f3s.all (fun f => match f with | .reduce .. | .substHoles .. | .familyReadOf .. => false | _ => true)

private theorem decodeExactDagEntry_shiftExact {f1s : List Fn1} {f2s : List Fn2} {f3s : List Fn3}
    {vs : List Var} {cs : List ℤ}
    (h : checkExactDagShiftExact f1s f2s f3s vs = true)
    {tbl : Array SymTerm} (htbl : ∀ j, ShiftExact (tbl.getD j .unknown)) (s : String) :
    ShiftExact (decodeExactDagEntry f1s f2s f3s vs cs tbl s) := by
  simp only [checkExactDagShiftExact, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hf1, hf2⟩, hf3⟩, hv⟩ := h
  unfold decodeExactDagEntry
  split
  · exact ShiftExact.const _
  · split
    · rename_i v hget
      have hmem : v ∈ vs := List.mem_of_getElem? hget
      have hok : (!isExactCallVar v) = true := List.all_eq_true.mp hv v hmem
      simp only [Bool.not_eq_true'] at hok
      exact ShiftExact.var hok
    · exact ShiftExact.unknown
  · exact ShiftExact.unknown
  · split
    · rename_i f hget
      have hok : (!f.rounds) = true := List.all_eq_true.mp hf1 f (List.mem_of_getElem? hget)
      simp only [Bool.not_eq_true'] at hok
      exact ShiftExact.app1 hok (htbl _)
    · exact ShiftExact.unknown
  · split
    · rename_i f hget
      have hok : (!f.rounds) = true := List.all_eq_true.mp hf2 f (List.mem_of_getElem? hget)
      simp only [Bool.not_eq_true'] at hok
      exact ShiftExact.app2 hok (htbl _) (htbl _)
    · exact ShiftExact.unknown
  · split
    · rename_i f hget
      have hok : (!f.rounds) = true := List.all_eq_true.mp hf3 f (List.mem_of_getElem? hget)
      simp only [Bool.not_eq_true'] at hok
      exact ShiftExact.app3 hok (htbl _) (htbl _) (htbl _)
    · exact ShiftExact.unknown
  · exact ShiftExact.unknown

/-- For ANY `blob : String`, every entry of `decodeExactDag f1s f2s f3s vs cs blob` is `ShiftExact`
whenever `checkExactDagShiftExact f1s f2s f3s vs = true`. -/
theorem decodeExactDag_shiftExact {f1s : List Fn1} {f2s : List Fn2} {f3s : List Fn3}
    {vs : List Var} {cs : List ℤ} {blob : String}
    (h : checkExactDagShiftExact f1s f2s f3s vs = true) (i : Nat) :
    ShiftExact (dagTerm (decodeExactDag f1s f2s f3s vs cs blob) i) := by
  suffices ∀ (recs : List String) (tbl : Array SymTerm),
      (∀ j, ShiftExact (tbl.getD j .unknown)) →
      ∀ j, ShiftExact ((recs.foldl (fun t s => t.push (decodeExactDagEntry f1s f2s f3s vs cs t s)) tbl).getD j .unknown) by
    exact this (blob.splitOn ";") #[] (fun j => by simp [Array.getD]; exact ShiftExact.unknown) i
  intro recs
  induction recs with
  | nil => intro tbl htbl j; exact htbl j
  | cons s rest ih =>
    intro tbl htbl j
    exact ih _ (array_getD_push_prop ShiftExact.unknown htbl (decodeExactDagEntry_shiftExact h htbl s)) j

/-- O(|opTables|) `noRounding` check (~30 items total; kernel NEVER needs to parse `blob`!). -/
def checkExactDagNoRounding (f1s : List Fn1) (f2s : List Fn2) (f3s : List Fn3) : Bool :=
  f1s.all (fun f => !f.rounds) &&
  f2s.all (fun f => !f.rounds) &&
  f3s.all (fun f => !f.rounds)

private theorem decodeExactDagEntry_noRounding {f1s : List Fn1} {f2s : List Fn2} {f3s : List Fn3}
    {vs : List Var} {cs : List ℤ}
    (h : checkExactDagNoRounding f1s f2s f3s = true)
    {tbl : Array SymTerm} (htbl : ∀ j, (tbl.getD j .unknown).noRounding = true) (s : String) :
    (decodeExactDagEntry f1s f2s f3s vs cs tbl s).noRounding = true := by
  simp only [checkExactDagNoRounding, Bool.and_eq_true] at h
  obtain ⟨⟨hf1, hf2⟩, hf3⟩ := h
  unfold decodeExactDagEntry
  split
  · rfl
  · split <;> rfl
  · rfl
  · split
    · rename_i f hget
      have hok : (!f.rounds) = true := List.all_eq_true.mp hf1 f (List.mem_of_getElem? hget)
      simp only [SymTerm.noRounding, hok, Bool.true_and]; exact htbl _
    · rfl
  · split
    · rename_i f hget
      have hok : (!f.rounds) = true := List.all_eq_true.mp hf2 f (List.mem_of_getElem? hget)
      simp only [SymTerm.noRounding, hok, Bool.true_and, Bool.and_eq_true]; exact ⟨htbl _, htbl _⟩
    · rfl
  · split
    · rename_i f hget
      have hok : (!f.rounds) = true := List.all_eq_true.mp hf3 f (List.mem_of_getElem? hget)
      simp only [SymTerm.noRounding, hok, Bool.true_and, Bool.and_eq_true]; exact ⟨⟨htbl _, htbl _⟩, htbl _⟩
    · rfl
  · rfl

/-- For ANY `blob : String`, every entry of `decodeExactDag f1s f2s f3s vs cs blob` has
`noRounding = true` whenever `checkExactDagNoRounding f1s f2s f3s = true`. -/
theorem decodeExactDag_noRounding {f1s : List Fn1} {f2s : List Fn2} {f3s : List Fn3}
    {vs : List Var} {cs : List ℤ} {blob : String}
    (h : checkExactDagNoRounding f1s f2s f3s = true) (i : Nat) :
    (dagTerm (decodeExactDag f1s f2s f3s vs cs blob) i).noRounding = true := by
  suffices ∀ (recs : List String) (tbl : Array SymTerm),
      (∀ j, (tbl.getD j .unknown).noRounding = true) →
      ∀ j, ((recs.foldl (fun t s => t.push (decodeExactDagEntry f1s f2s f3s vs cs t s)) tbl).getD j .unknown).noRounding = true by
    exact this (blob.splitOn ";") #[] (fun j => by simp [Array.getD]; rfl) i
  intro recs
  induction recs with
  | nil => intro tbl htbl j; exact htbl j
  | cons s rest ih =>
    intro tbl htbl j
    exact ih _ (array_getD_push_prop (P := fun t => t.noRounding = true) rfl htbl (decodeExactDagEntry_noRounding h htbl s)) j

private theorem decodeExactDagEntry_substTidSafe {f1s : List Fn1} {f2s : List Fn2} {f3s : List Fn3}
    {vs : List Var} {cs : List ℤ}
    (h : checkExactDagSubstTidSafe f2s f3s = true)
    {tbl : Array SymTerm} (htbl : ∀ j, SubstTidSafe (tbl.getD j .unknown)) (s : String) :
    SubstTidSafe (decodeExactDagEntry f1s f2s f3s vs cs tbl s) := by
  simp only [checkExactDagSubstTidSafe, Bool.and_eq_true] at h
  obtain ⟨hf2, hf3⟩ := h
  unfold decodeExactDagEntry
  split
  · exact SubstTidSafe.const _
  · split
    · exact SubstTidSafe.var _
    · exact SubstTidSafe.unknown
  · exact SubstTidSafe.unknown
  · split
    · exact SubstTidSafe.app1 (htbl _)
    · exact SubstTidSafe.unknown
  · split
    · rename_i f hget
      have hok : (!(f == .mmaAcc)) = true := List.all_eq_true.mp hf2 f (List.mem_of_getElem? hget)
      simp only [Bool.not_eq_true'] at hok
      exact SubstTidSafe.app2 hok (htbl _) (htbl _)
    · exact SubstTidSafe.unknown
  · split
    · rename_i f hget
      have hok := List.all_eq_true.mp hf3 f (List.mem_of_getElem? hget)
      cases f with
      | reduce _ _ | substHoles _ _ | familyReadOf _ _ _ =>
        simp only [Bool.false_eq_true] at hok
      | _ => exact SubstTidSafe.app3 rfl (htbl _) (htbl _) (htbl _)
    · exact SubstTidSafe.unknown
  · exact SubstTidSafe.unknown

/-- For ANY `blob : String`, every entry of `decodeExactDag f1s f2s f3s vs cs blob` is `SubstTidSafe`
whenever `checkExactDagSubstTidSafe f2s f3s = true`. -/
theorem decodeExactDag_substTidSafe {f1s : List Fn1} {f2s : List Fn2} {f3s : List Fn3}
    {vs : List Var} {cs : List ℤ} {blob : String}
    (h : checkExactDagSubstTidSafe f2s f3s = true) (i : Nat) :
    SubstTidSafe (dagTerm (decodeExactDag f1s f2s f3s vs cs blob) i) := by
  suffices ∀ (recs : List String) (tbl : Array SymTerm),
      (∀ j, SubstTidSafe (tbl.getD j .unknown)) →
      ∀ j, SubstTidSafe ((recs.foldl (fun t s => t.push (decodeExactDagEntry f1s f2s f3s vs cs t s)) tbl).getD j .unknown) by
    exact this (blob.splitOn ";") #[] (fun j => by simp [Array.getD]; exact SubstTidSafe.unknown) i
  intro recs
  induction recs with
  | nil => intro tbl htbl j; exact htbl j
  | cons s rest ih =>
    intro tbl htbl j
    exact ih _ (array_getD_push_prop SubstTidSafe.unknown htbl (decodeExactDagEntry_substTidSafe h htbl s)) j

end SymDagTable

/-! ## 9. General `bf16` Bit-Widening, Unary Negation & 64-bit `bf16x4` Quad Shift Rules -/

section Bf16WidenAndQuad

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- `and.b32` with `-65536` has identical semantics to `and.b32` with `0xFFFF0000` on any `.bf16` word. -/
theorem widen_and_mask (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic)
    {m : ℤ} (hm : m = 0xFFFF0000 ∨ m = -65536) {v r : Val 𝕜} (hv : v.IsWordOf .bf16)
    (hr : Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) v (.int m) = some r) :
    ∃ u, Fn1.evalVal M0 (.hi .b32) v = some u ∧ FP.ofVal .fp32 r = FP.ofVal .bf16 u := by
  rcases hm with rfl | rfl
  · exact widen_and env M0 bas hv hr
  · have hbits : bitsOf .w32 (-65536) = bitsOf .w32 0xFFFF0000 := by norm_num [bitsOf, Width.bits]
    have hEq : Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) v (.int (-65536)) =
        Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) v (.int 0xFFFF0000) := by
      rcases hv with ⟨z, rfl⟩ | ⟨p, q, rfl, hp, hq⟩
      · rw [Fn2.evalVal_and_int, Fn2.evalVal_and_int, hbits]
      · cases hz : (Val.pair p q).bits? .w32 with
        | some z =>
          rw [Fn2.evalVal_and_pairBits env M0 bas hz, Fn2.evalVal_and_pairBits env M0 bas hz, hbits]
        | none =>
          rw [Fn2.evalVal_and_pairLanes env M0 bas hz, Fn2.evalVal_and_pairLanes env M0 bas hz]
          rcases hp with ⟨zp, rfl⟩ | ⟨yp, rfl⟩ <;> rcases hq with ⟨zq, rfl⟩ | ⟨yq, rfl⟩
          · simp [Val.bits?, Width.half?] at hz
          all_goals
            simp [laneBin, laneWidth?, Val.floatWidth?, FloatFormat.regWidth?, FloatFormat.bf16, Val.lanes,
              Width.half?, Width.bits, laneLogic, floatMask, signMask, IBin.eval, bitsOf, Val.ofLanes,
              List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
              List.mapM_cons, List.mapM_nil]
    rw [hEq] at hr
    exact widen_and env M0 bas hv hr

/-- Rule: exact `bf16 → fp32` low-lane bit-widening `shl.b32 x 16` from any `ShiftExact` `Bf16WordHolds` word. -/
theorem rule_shift_widenShl_word {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {bas : Basic} {x : SymTerm} {dLo dHi : Dy}
    (hxSe : ShiftExact x) (hx : Bf16WordHolds dLo dHi unspecified envHw M0 x) :
    ShiftDyHolds sites ⟨Dy.zero, Dy.zero, dLo, dHi⟩ unspecified envS envHw M0 .fp32
      (.app2 (.shl ⟨bas, .w32⟩) x (.const 16)) := by
  refine ⟨by simp, by simp, fun vE hv => ?_⟩
  have hSe : ShiftExact (.app2 (.shl ⟨bas, .w32⟩) x (.const 16)) :=
    ShiftExact.app2 rfl hxSe (ShiftExact.const 16)
  rw [shiftVal_of_noRounding hsh hSe.1 hSe.2] at hv
  have hHw : (SymTerm.app2 (.shl ⟨bas, .w32⟩) x (.const 16)).hwVal unspecified envHw M0 = some vE := by
    rw [hwVal_eq_evalVal unspecified envHw M0 _ hSe.1, hv]
  simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
  cases hvx : x.evalVal envHw M0 with
  | none => simp [hvx] at hv
  | some vx =>
    simp only [hvx, Option.bind_some] at hv
    have hxEx : exactVal envHw M0 x = some vx := by rw [exactVal_of_noRounding hxSe.1, hvx]
    obtain ⟨_, hword, hlo, _⟩ := hx vx hxEx
    obtain ⟨u, hu, hofEq⟩ := widen_shl envHw M0 bas hword hv
    obtain ⟨val, hof, hvLo, hvHi⟩ := hlo u hu
    rw [hof] at hofEq
    exact ⟨val, val, vE, hHw, hofEq, hofEq, hvLo, hvHi, by simp⟩

/-- Rule: exact `bf16 → fp32` high-lane bit-widening `and.b32 x mask` (`0xFFFF0000` / `-65536`)
from any `ShiftExact` `Bf16WordHolds` word. -/
theorem rule_shift_widenAnd_word {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {bas : Basic} {m : ℤ} (hm : m = 0xFFFF0000 ∨ m = -65536)
    {x : SymTerm} {dLo dHi : Dy}
    (hxSe : ShiftExact x) (hx : Bf16WordHolds dLo dHi unspecified envHw M0 x) :
    ShiftDyHolds sites ⟨Dy.zero, Dy.zero, dLo, dHi⟩ unspecified envS envHw M0 .fp32
      (.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)) := by
  refine ⟨by simp, by simp, fun vE hv => ?_⟩
  have hSe : ShiftExact (.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)) :=
    ShiftExact.app2 rfl hxSe (ShiftExact.const m)
  rw [shiftVal_of_noRounding hsh hSe.1 hSe.2] at hv
  have hHw : (SymTerm.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)).hwVal unspecified envHw M0 = some vE := by
    rw [hwVal_eq_evalVal unspecified envHw M0 _ hSe.1, hv]
  simp only [SymTerm.evalVal, Option.bind_eq_bind] at hv
  cases hvx : x.evalVal envHw M0 with
  | none => simp [hvx] at hv
  | some vx =>
    simp only [hvx, Option.bind_some] at hv
    have hxEx : exactVal envHw M0 x = some vx := by rw [exactVal_of_noRounding hxSe.1, hvx]
    obtain ⟨_, hword, _, hhi⟩ := hx vx hxEx
    obtain ⟨u, hu, hofEq⟩ := widen_and_mask envHw M0 bas hm hword hv
    obtain ⟨val, hof, hvLo, hvHi⟩ := hhi u hu
    rw [hof] at hofEq
    exact ⟨val, val, vE, hHw, hofEq, hofEq, hvLo, hvHi, by simp⟩

/-- Decidable check for `rule_shift_fun1Neg` (`neg.f32` / `neg.ftz.f32`). -/
def checkFun1Neg (F : FloatFormat) (ftz : Bool) (ea out : DyEst) : Bool :=
  let fa := ea.flush F ftz
  checkFit F ftz fa.rel fa.abs fa.hi.neg fa.lo.neg out

/-- Rule: unary float negation (`neg.f32` / `neg.ftz.f32`) under shift-reading. -/
theorem rule_shift_fun1Neg {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : FMods} {ty : FTy} {a : SymTerm} {ea out : DyEst}
    (hscalar : ty.packed = false) (hrnd : m.rnd = none ∨ m.rnd = some .rn)
    (hnm : readsMath (.app1 (.fun1 .neg m ty) a) = false)
    (hchk : checkFun1Neg ty.fmt m.ftz ea out = true)
    (ha : ShiftDyHolds sites ea unspecified envS envHw M0 ty.fmt a) :
    ShiftDyHolds sites out unspecified envS envHw M0 ty.fmt (.app1 (.fun1 .neg m ty) a) := by
  unfold checkFun1Neg at hchk; dsimp only at hchk
  have hOutNn := shift_checkFit_out_nonneg (𝕜 := 𝕜) hchk
  refine ⟨hOutNn.1, hOutNn.2, fun vE hv => ?_⟩
  obtain ⟨va, hva, hf⟩ := shiftVal_app1_some hnm rfl hv
  obtain ⟨x, xHw, vaHw, haHw, hxv, hxvHw, hxLo, hxHi, hxE⟩ := ha.2.2 va hva
  have hflX := DyEst.flush_sound ty.fmt m.ftz ha.1 ha.2.1 hxLo hxHi hxE
  have hNegLo : (ea.flush ty.fmt m.ftz).hi.neg.toField ≤ -x := by
    rw [Dy.toField_neg]; linarith [hflX.2.2.2.1]
  have hNegHi : -x ≤ (ea.flush ty.fmt m.ftz).lo.neg.toField := by
    rw [Dy.toField_neg]; linarith [hflX.2.2.1]
  have hNegE : |(-flushVal ty.fmt m.ftz xHw) - (-x)| ≤
      (ea.flush ty.fmt m.ftz).rel.toField * |-x| + (ea.flush ty.fmt m.ftz).abs.toField := by
    rw [abs_neg, show (-flushVal ty.fmt m.ftz xHw) - (-x) = -(flushVal ty.fmt m.ftz xHw - x) by ring, abs_neg]
    exact hflX.2.2.2.2
  obtain ⟨_, _, rHw, hrHw, hoLo, hoHi, hoE⟩ := checkFit_sound ty hchk hNegLo hNegHi hNegE
  rw [evalVal_fun1_exact M0 .neg m ty va, exactLanes_scalar _ _ hscalar, elem_of_ofVal hscalar hxv] at hf
  simp only [Option.bind_some, FP.un, FP.neg, Option.map_some, Option.some.injEq] at hf; subst hf
  have hHw : (SymTerm.app1 (.fun1 .neg m ty) a).hwVal unspecified envHw M0 = some (.num ty.fmt rHw) := by
    simp only [SymTerm.hwVal, haHw, Option.bind_eq_bind, Option.bind_some]
    apply fn1_hwEvalWithInf_of_some
    simp only [Fn1.hwEval, FUn.fixed, ↓reduceIte, hwLanes_scalar _ _ _ hscalar,
      elem_of_ofVal hscalar hxvHw, Option.bind_eq_bind, Option.map_some, Option.bind_some,
      flushIn_coe, FP.un, FP.neg, hwFit_eq_ftz_nearest ty hrnd, hrHw]
  exact ⟨-x, rHw, .num ty.fmt rHw, hHw, by simp [FP.ofVal], by simp [FP.ofVal], hoLo, hoHi, hoE⟩

/-- Rule: direct `readWords r` word of a `.bf16` read `r` satisfies `ShiftLaneHolds`. -/
theorem rule_shift_lane_readWord {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {r : ReadSummary} (hr : r ∈ reads) {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : Numerics.InputRange} (hρ : S.inputRange .bf16 r.view = some ρ) (hfin : ρ.negInf = false)
    (hxSe : ShiftExact x) {dLo dHi dMagHi : Dy}
    (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true)
    (hmag : (dLo.abs.max dHi.abs).le dMagHi = true) :
    ShiftLaneHolds S.shiftSites (⟨Dy.zero, Dy.zero, dLo, dHi⟩, ⟨Dy.zero, Dy.zero, dLo, dHi⟩)
      unspecified envS envHw M0 .bf16x2 x :=
  (rule_shift_writePair_readWord hreads hsh hr hx hρ hfin hxSe.1 hxSe.2 hchk hmag).1

/-- Rule: extract 32-bit `ShiftLaneHolds` from `lo .b64` / `hi .b64` of a `ShiftWriteHolds (.halves .b64 (.pair ...) (.pair ...))` quad. -/
theorem rule_shift_lane_of_writeHalves {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} {l0 l1 : LaneDyEst} {m0 m1 : Option (MagDyEst × MagDyEst)} {q : SymTerm} (isHi : Bool)
    (hq : ShiftWriteHolds sites unspecified envS envHw M0 (.halves .b64 (.pair pt l0 m0) (.pair pt l1 m1)) q) :
    ShiftLaneHolds sites (if isHi then l1 else l0) unspecified envS envHw M0 pt
      (.app1 (if isHi then .hi .b64 else .lo .b64) q) := by
  cases isHi
  · exact hq.1.1
  · exact hq.2.1

/-- Rule: wrap `ShiftLaneHolds` into `ShiftWriteHolds (.pair pt lanes none)`. -/
theorem rule_shift_writePair_of_lane {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {pt : FTy} {lanes : LaneDyEst} {t : SymTerm}
    (hl : ShiftLaneHolds sites lanes unspecified envS envHw M0 pt t) :
    ShiftWriteHolds sites unspecified envS envHw M0 (.pair pt lanes none) t :=
  ⟨hl, trivial⟩

/-- Rule: direct 64-bit `.bf16` read quad `initCell .w64 r.addr` (`r.span = 4, r.width = .w64`)
satisfies `ShiftWriteHolds (.halves .b64 (.pair .bf16x2 ...) (.pair .bf16x2 ...))`. -/
theorem rule_shift_writeQuad_readQuad {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {r : ReadSummary} (hr : r ∈ reads) (hspan : r.span = 4) (hwidth : r.width = .w64)
    {ρ : Numerics.InputRange} (hρ : S.inputRange .bf16 r.view = some ρ) (hfin : ρ.negInf = false)
    (hloSe : ShiftExact (.app1 (.lo .b64) (.app1 (.initCell .w64) r.addr)))
    (hhiSe : ShiftExact (.app1 (.hi .b64) (.app1 (.initCell .w64) r.addr)))
    {dLo dHi dMagHi : Dy}
    (hchk : checkRangeDy ρ.lo ρ.hi dLo dHi = true)
    (hmag : (dLo.abs.max dHi.abs).le dMagHi = true) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0
      (.halves .b64
        (.pair .bf16x2 (⟨Dy.zero, Dy.zero, dLo, dHi⟩, ⟨Dy.zero, Dy.zero, dLo, dHi⟩)
          (some (⟨Dy.zero, Dy.zero, dMagHi⟩, ⟨Dy.zero, Dy.zero, dMagHi⟩)))
        (.pair .bf16x2 (⟨Dy.zero, Dy.zero, dLo, dHi⟩, ⟨Dy.zero, Dy.zero, dLo, dHi⟩)
          (some (⟨Dy.zero, Dy.zero, dMagHi⟩, ⟨Dy.zero, Dy.zero, dMagHi⟩))))
      (.app1 (.initCell .w64) r.addr) := by
  have hloMem : .app1 (.lo .b64) (.app1 (.initCell .w64) r.addr) ∈ readWords r := by
    simp [readWords, hspan, hwidth]
  have hhiMem : .app1 (.hi .b64) (.app1 (.initCell .w64) r.addr) ∈ readWords r := by
    simp [readWords, hspan, hwidth]
  exact ⟨rule_shift_writePair_readWord hreads hsh hr hloMem hρ hfin hloSe.1 hloSe.2 hchk hmag,
         rule_shift_writePair_readWord hreads hsh hr hhiMem hρ hfin hhiSe.1 hhiSe.2 hchk hmag⟩

/-- Rule: calling a `familyDef` at write-level (`ShiftWriteHolds`) with arbitrary `ShiftExact` `tArg`
(no `ThreadIn` / `[tLo, tHi]` side condition needed when `hbody` holds for all `tv`). -/
theorem rule_shift_writeFamilyCall_anyT {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {est : WriteDyEst}
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftWriteHolds S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 est d.body) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 est
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  set call := SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg
  have hCallBridge : ∀ vE : Val 𝕜, shiftVal S.shiftSites unspecified envS envHw M0 call = some vE →
      ∃ tv kv : ℤ, ∃ isv : List ℤ, isv.length = d.indices.length ∧
        shiftVal S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body = some vE ∧
        call.hwVal unspecified envHw M0 =
          d.body.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
    intro vE hv
    simp only [call, shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
    have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh htNoR htNe
    have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh hkNoR hkNe
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hv
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hv
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hv
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [htE, hkE, hiE] at hv
        | some isv =>
          simp only [htE, hkE, hiE, Option.bind_some] at hv
          cases vt <;> try (simp at hv)
          cases vk <;> try (simp at hv)
          rename_i tv kv
          have hlen := indexInts_length_eq hiLen hiE
          have hiH : iArg.indexInts envHw = some isv := by rwa [← indexInts_of_shiftAgree hsh hiNe]
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
              hshRuns.2.1 d hd tv kv isv hlen] at hv
          refine ⟨tv, kv, isv, hlen, hv, ?_⟩
          simp only [call, SymTerm.hwVal, hwVal_eq_evalVal _ _ _ _ htNoR, htE,
            hwVal_eq_evalVal _ _ _ _ hkNoR, hkE, hiH, Option.bind_eq_bind, Option.bind_some]
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl,
              (hruns.2.1 d hd tv kv isv hlen).2]
  have hGen : ∀ (e : WriteDyEst) (u : SymTerm) (b : SymTerm),
      (∀ vE, shiftVal S.shiftSites unspecified envS envHw M0 u = some vE →
        ∃ tv kv isv, isv.length = d.indices.length ∧
          shiftVal S.shiftSites unspecified
            (envAtIndices envS0 d.depth tv kv d.indices isv)
            (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 b = some vE ∧
          u.hwVal unspecified envHw M0 =
            b.hwVal unspecified (envAtIndices envHw0 d.depth tv kv d.indices isv) M0) →
      (∀ tv kv, ∀ isv, isv.length = d.indices.length →
        ShiftWriteHolds S.shiftSites unspecified
          (envAtIndices envS0 d.depth tv kv d.indices isv)
          (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 e b) →
      ShiftWriteHolds S.shiftSites unspecified envS envHw M0 e u := by
    intro e
    induction e with
    | exact =>
      intro u b hBr hB vE hv
      obtain ⟨tv, kv, isv, hlen, hbE, hHwEq⟩ := hBr vE hv
      rw [hHwEq]; exact hB tv kv isv hlen vE hbE
    | one F e m? =>
      intro u b hBr hB
      have hW0 := hB 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨⟨hW0.1.1, hW0.1.2.1, fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨tv, kv, isv, hlen, hbE, hHwEq⟩ := hBr vE hv
        obtain ⟨ex, hw, vH, hhw, rest⟩ := (hB tv kv isv hlen).1.2.2 vE hbE
        exact ⟨ex, hw, vH, hHwEq.trans hhw, rest⟩
      · cases m? with
        | none => trivial
        | some m =>
          refine ⟨hW0.2.1, hW0.2.2.1, hW0.2.2.2.1, fun vE hv => ?_⟩
          obtain ⟨tv, kv, isv, hlen, hbE, hHwEq⟩ := hBr vE hv
          obtain ⟨ex, hw, M, vH, hhw, rest⟩ := (hB tv kv isv hlen).2.2.2.2 vE hbE
          exact ⟨ex, hw, M, vH, hHwEq.trans hhw, rest⟩
    | pair ty lanes m? =>
      intro u b hBr hB
      have hW0 := hB 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨⟨hW0.1.1, fun vE hv => ?_⟩, ?_⟩
      · obtain ⟨tv, kv, isv, hlen, hbE, hHwEq⟩ := hBr vE hv
        obtain ⟨vH, hhw, rest⟩ := (hB tv kv isv hlen).1.2 vE hbE
        exact ⟨vH, hHwEq.trans hhw, rest⟩
      · cases m? with
        | none => trivial
        | some pq =>
          obtain ⟨ml, mh⟩ := pq
          refine ⟨hW0.2.1, hW0.2.2.1, hW0.2.2.2.1, hW0.2.2.2.2.1, hW0.2.2.2.2.2.1, hW0.2.2.2.2.2.2.1,
            fun vE hv => ?_⟩
          obtain ⟨tv, kv, isv, hlen, hbE, hHwEq⟩ := hBr vE hv
          obtain ⟨vH, hhw, rest⟩ := (hB tv kv isv hlen).2.2.2.2.2.2.2 vE hbE
          exact ⟨vH, hHwEq.trans hhw, rest⟩
    | halves p lo hi ihLo ihHi =>
      intro u b hBr hB
      have hSub (isHi : Bool) : ∀ vE,
          shiftVal S.shiftSites unspecified envS envHw M0 (.app1 (if isHi then .hi p else .lo p) u) = some vE →
          ∃ tv kv isv, isv.length = d.indices.length ∧
            shiftVal S.shiftSites unspecified
              (envAtIndices envS0 d.depth tv kv d.indices isv)
              (envAtIndices envHw0 d.depth tv kv d.indices isv) M0
              (.app1 (if isHi then .hi p else .lo p) b) = some vE ∧
            (SymTerm.app1 (if isHi then .hi p else .lo p) u).hwVal unspecified envHw M0 =
              (SymTerm.app1 (if isHi then .hi p else .lo p) b).hwVal unspecified
                (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 := by
        intro vE hv
        have hnm : readsMath (.app1 (if isHi then .hi p else .lo p) u) = false := by cases isHi <;> rfl
        have hns : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi p else .lo p) u) = false := by cases isHi <;> rfl
        obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
        obtain ⟨tv, kv, isv, hlen, hbE, hHwEq⟩ := hBr vp hvp
        refine ⟨tv, kv, isv, hlen, ?_, by (conv_lhs => unfold SymTerm.hwVal); (conv_rhs => unfold SymTerm.hwVal); rw [hHwEq]⟩
        have hnmB : readsMath (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
        have hnsB : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi p else .lo p) b) = false := by cases isHi <;> rfl
        simp only [shiftVal, readExpShift_of_readsMath_false hnmB hnsB, readExpShiftChildren]
        cases isHi <;>
          (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢
           change (shiftVal S.shiftSites unspecified _ _ M0 b).bind _ = some vE; simp [hbE, hfe])
      exact ⟨ihLo _ _ (hSub false) (fun tv kv isv hl => (hB tv kv isv hl).1),
             ihHi _ _ (hSub true) (fun tv kv isv hl => (hB tv kv isv hl).2)⟩
    | inf F ie =>
      intro u b hBr hB
      have hW0 := hB 0 0 (List.replicate d.indices.length 0) (List.length_replicate ..)
      refine ⟨hW0.1, fun vE hv => ?_⟩
      obtain ⟨tv, kv, isv, hlen, hbE, hHwEq⟩ := hBr vE hv
      obtain ⟨vH, hhw, rest⟩ := (hB tv kv isv hlen).2 vE hbE
      exact ⟨vH, hHwEq.trans hhw, rest⟩
    | orExactFp F w _ =>
      intro u b hBr hB
      cases hu : shiftVal S.shiftSites unspecified envS envHw M0 u with
      | none => exact Or.inl fun v hv => by rw [hu] at hv; cases hv
      | some v0 =>
        obtain ⟨tv, kv, isv, hlen, hbE, hHwEq⟩ := hBr v0 hu
        rcases hB tv kv isv hlen with hEx | hW
        · exact Or.inl fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv
            rw [hHwEq]; exact hEx v0 hbE
        · exact Or.inr (shiftWrite_lift_pointwise (fun v hv => by
            rw [hu, Option.some.injEq] at hv; subst hv; exact ⟨hbE, hHwEq⟩) hW)
  exact hGen est call d.body hCallBridge hbody

/-! ### 9b. General `IsWordOf .bf16` Propagation & Lane-Level `bf16 → fp32` Widening -/

theorem elem_bf16x2_of_lo {M0 : Mem 𝕜} {v u : Val 𝕜} (hv : v.IsWordOf .bf16)
    (hu : Fn1.evalVal M0 (.lo .b32) v = some u) :
    FP.elem .bf16x2 false v = FP.ofVal .bf16 u := by
  rcases hv with ⟨z, rfl⟩ | ⟨p, q, rfl, _, _⟩
  · rw [Fn1.evalVal_lo_b32_int M0 z, Option.some.injEq] at hu; subst hu
    simp [FP.elem, FTy.packed, FTy.fmt, FTy.part, Val.half, Width.bits]
  · rw [Fn1.evalVal_lo_b32_pair M0 p q, Option.some.injEq] at hu; subst hu
    simp [FP.elem, FTy.packed, FTy.fmt, Val.half]

theorem elem_bf16x2_of_hi {M0 : Mem 𝕜} {v u : Val 𝕜} (hv : v.IsWordOf .bf16)
    (hu : Fn1.evalVal M0 (.hi .b32) v = some u) :
    FP.elem .bf16x2 true v = FP.ofVal .bf16 u := by
  rcases hv with ⟨z, rfl⟩ | ⟨p, q, rfl, _, _⟩
  · rw [Fn1.evalVal_hi_b32_int M0 z, Option.some.injEq] at hu; subst hu
    simp [FP.elem, FTy.packed, FTy.fmt, FTy.part, Val.half, Width.bits]
  · rw [Fn1.evalVal_hi_b32_pair M0 p q, Option.some.injEq] at hu; subst hu
    simp [FP.elem, FTy.packed, FTy.fmt, Val.half]

theorem widen_shl_total (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic)
    {v : Val 𝕜} (hv : v.IsWordOf .bf16) :
    ∃ r, Fn2.evalVal env M0 (.shl ⟨bas, .w32⟩) v (.int 16) = some r := by
  rcases hv with ⟨z, rfl⟩ | ⟨p, q, rfl, hp, hq⟩
  · simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
      Thread.eval, Thread.set, Thread.setInt, Thread.next, RegFile.get, RegFile.set, Width.bits]
  · have h16 : (Val.int 16 : Val 𝕜).bits? .w32 = some 16 := rfl
    rcases hp with ⟨zp, rfl⟩ | ⟨yp, rfl⟩
    · cases hz : (Val.pair (.int zp) q).bits? .w32 with
      | some z =>
        simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
          Thread.eval, Thread.set, Thread.setInt, Thread.next, RegFile.get, RegFile.set, withIntOr, withInt,
          hz, h16, Width.half?, Width.bits]
      | none =>
        rcases hq with ⟨zq, rfl⟩ | ⟨yq, rfl⟩
        · simp [Val.bits?, Width.half?] at hz
        · have hw16 : FloatFormat.bf16.regWidth? = some Width.w16 := rfl
          simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
            Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, withIntOr, withInt,
            withSome, PtxSem.Semantics.upd, hz, h16, Width.half?, Width.bits, laneShift, Val.floatWidth?,
            hw16, Val.lanes, Val.ofLanes]
    · simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
        Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, withInt, withSome,
        PtxSem.Semantics.upd, h16, Width.half?, Width.bits]

theorem widen_and_mask_total (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (bas : Basic)
    {m : ℤ} (hm : m = 0xFFFF0000 ∨ m = -65536) {v : Val 𝕜} (hv : v.IsWordOf .bf16) :
    ∃ r, Fn2.evalVal env M0 (.ibin .and ⟨bas, .w32⟩) v (.int m) = some r := by
  rcases hv with ⟨z, rfl⟩ | ⟨p, q, rfl, hp, hq⟩
  · exact ⟨_, Fn2.evalVal_and_int env M0 bas z m⟩
  · cases hz : (Val.pair p q).bits? .w32 with
    | some z => exact ⟨_, Fn2.evalVal_and_pairBits env M0 bas hz⟩
    | none =>
      rw [Fn2.evalVal_and_pairLanes env M0 bas hz]
      rcases hm with rfl | rfl <;>
        (rcases hp with ⟨zp, rfl⟩ | ⟨yp, rfl⟩ <;> rcases hq with ⟨zq, rfl⟩ | ⟨yq, rfl⟩) <;>
        (first
          | (simp [Val.bits?, Width.half?] at hz; done)
          | simp [laneBin, laneWidth?, Val.floatWidth?, FloatFormat.regWidth?, FloatFormat.bf16, Val.lanes,
              Width.half?, Width.bits, laneLogic, floatMask, signMask, IBin.eval, bitsOf, Val.ofLanes,
              List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
              List.mapM_cons, List.mapM_nil])

/-- Both shift-reading and hardware-reading values of a 32-bit term are `.bf16` words (`Val.IsWordOf .bf16`). -/
def ShiftBf16Word (sites : List Nat) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : SymTerm) : Prop :=
  (∀ vE, shiftVal sites unspecified envS envHw M0 t = some vE → vE.IsWordOf .bf16) ∧
  (∀ vH, t.hwVal unspecified envHw M0 = some vH → vH.IsWordOf .bf16)

/-- Both 32-bit halves of a 64-bit quad term satisfy `ShiftBf16Word`. -/
def ShiftQuadWord (sites : List Nat) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (q : SymTerm) : Prop :=
  ShiftBf16Word sites unspecified envS envHw M0 (.app1 (.lo .b64) q) ∧
  ShiftBf16Word sites unspecified envS envHw M0 (.app1 (.hi .b64) q)

/-- General rule: exact `bf16 → fp32` low-lane bit-widening `shl.b32 x 16` from ANY `ShiftLaneHolds` + `ShiftBf16Word`. -/
theorem rule_shift_widenShl_laneWord {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {bas : Basic} {x : SymTerm} {el eh : DyEst}
    (hnm : readsMath (.app2 (.shl ⟨bas, .w32⟩) x (.const 16)) = false)
    (hx : ShiftLaneHolds sites (el, eh) unspecified envS envHw M0 .bf16x2 x)
    (hW : ShiftBf16Word sites unspecified envS envHw M0 x) :
    ShiftDyHolds sites el unspecified envS envHw M0 .fp32
      (.app2 (.shl ⟨bas, .w32⟩) x (.const 16)) := by
  have hnn := hx.1 false
  simp only [LaneDyEst.lane, Bool.false_eq_true, ↓reduceIte] at hnn
  refine ⟨hnn.1, hnn.2, fun vE hv => ?_⟩
  obtain ⟨vxE, v16, hvxE, hv16, hshlE⟩ := shiftVal_app2_some hnm hv
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hv16; subst hv16
  obtain ⟨vxH, hvxH, hlanes⟩ := hx.2 vxE hvxE
  obtain ⟨ex, hw, hofE, hofH, hlo, hhi, herr⟩ := hlanes false
  have hvxEW := hW.1 vxE hvxE
  have hvxHW := hW.2 vxH hvxH
  obtain ⟨uE, huE, hofEqE⟩ := widen_shl envS M0 bas hvxEW hshlE
  rw [← elem_bf16x2_of_lo hvxEW huE, hofE] at hofEqE
  obtain ⟨vH, hshlH⟩ := widen_shl_total envHw M0 bas hvxHW
  obtain ⟨uH, huH, hofEqH⟩ := widen_shl envHw M0 bas hvxHW hshlH
  rw [← elem_bf16x2_of_lo hvxHW huH, hofH] at hofEqH
  have hHw : (SymTerm.app2 (.shl ⟨bas, .w32⟩) x (.const 16)).hwVal unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hvxH, Option.bind_eq_bind, Option.bind_some]
    rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.shl ⟨bas, .w32⟩) rfl, hshlH]
  exact ⟨ex, hw, vH, hHw, hofEqE, hofEqH, by simpa [LaneDyEst.lane] using hlo,
    by simpa [LaneDyEst.lane] using hhi, by simpa [LaneDyEst.lane] using herr⟩

/-- General rule: exact `bf16 → fp32` high-lane bit-widening `and.b32 x mask` (`0xFFFF0000` / `-65536`)
from ANY `ShiftLaneHolds` + `ShiftBf16Word`. -/
theorem rule_shift_widenAnd_laneWord {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {bas : Basic} {m : ℤ} (hm : m = 0xFFFF0000 ∨ m = -65536) {x : SymTerm} {el eh : DyEst}
    (hnm : readsMath (.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)) = false)
    (hx : ShiftLaneHolds sites (el, eh) unspecified envS envHw M0 .bf16x2 x)
    (hW : ShiftBf16Word sites unspecified envS envHw M0 x) :
    ShiftDyHolds sites eh unspecified envS envHw M0 .fp32
      (.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)) := by
  have hnn := hx.1 true
  simp only [LaneDyEst.lane, ↓reduceIte] at hnn
  refine ⟨hnn.1, hnn.2, fun vE hv => ?_⟩
  obtain ⟨vxE, vm, hvxE, hvm, handE⟩ := shiftVal_app2_some hnm hv
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvm; subst hvm
  obtain ⟨vxH, hvxH, hlanes⟩ := hx.2 vxE hvxE
  obtain ⟨ex, hw, hofE, hofH, hlo, hhi, herr⟩ := hlanes true
  have hvxEW := hW.1 vxE hvxE
  have hvxHW := hW.2 vxH hvxH
  obtain ⟨uE, huE, hofEqE⟩ := widen_and_mask envS M0 bas hm hvxEW handE
  rw [← elem_bf16x2_of_hi hvxEW huE, hofE] at hofEqE
  obtain ⟨vH, handH⟩ := widen_and_mask_total envHw M0 bas hm hvxHW
  obtain ⟨uH, huH, hofEqH⟩ := widen_and_mask envHw M0 bas hm hvxHW handH
  rw [← elem_bf16x2_of_hi hvxHW huH, hofH] at hofEqH
  have hHw : (SymTerm.app2 (.ibin .and ⟨bas, .w32⟩) x (.const m)).hwVal unspecified envHw M0 = some vH := by
    simp only [SymTerm.hwVal, hvxH, Option.bind_eq_bind, Option.bind_some]
    rw [fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.ibin .and ⟨bas, .w32⟩) rfl, handH]
  exact ⟨ex, hw, vH, hHw, hofEqE, hofEqH, by simpa [LaneDyEst.lane] using hlo,
    by simpa [LaneDyEst.lane] using hhi, by simpa [LaneDyEst.lane] using herr⟩

private theorem hwVal_of_isOpaqueTerm_k {unspecified : Unspecified 𝕜} {envHw : Var → Option (Val 𝕜)}
    {M0 : Mem 𝕜} {t : SymTerm} (hop : isOpaqueTerm t = true) :
    t.hwVal unspecified envHw M0 = none := by
  cases t with
  | unknown => rfl
  | app1 f a =>
    cases f with
    | initShared wd =>
      simp only [SymTerm.hwVal, Option.bind_eq_bind]
      cases a.hwVal unspecified envHw M0 with
      | none => rfl
      | some v => cases v <;> simp [Fn1.hwEvalWithInf, Fn1.hwEval, Fn1.hwBeyond, Fn1.evalVal, Fn1.isData, Fn1.eval, Fn1.instr]
    | _ => simp [isOpaqueTerm] at hop
  | _ => simp [isOpaqueTerm] at hop

theorem rule_shift_word_opaque {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm}
    (hop : isOpaqueTerm t = true) :
    ShiftBf16Word sites unspecified envS envHw M0 t :=
  ⟨fun _ hv => by (rw [shiftVal_of_isOpaqueTerm hop] at hv; cases hv),
   fun _ hv => by (rw [hwVal_of_isOpaqueTerm_k hop] at hv; cases hv)⟩

theorem rule_shift_word_constZero {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ShiftBf16Word sites unspecified envS envHw M0 (.const 0) :=
  ⟨fun _ hv => by (simp [shiftVal, readExpShift, shiftEvalVal] at hv; subst hv; exact Or.inl ⟨0, rfl⟩),
   fun _ hv => by (simp [SymTerm.hwVal] at hv; subst hv; exact Or.inl ⟨0, rfl⟩)⟩

theorem rule_shift_word_readWord {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {r : ReadSummary} (hr : r ∈ reads) {x : SymTerm} (hx : x ∈ readWords r)
    {ρ : Numerics.InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hxSe : ShiftExact x) :
    ShiftBf16Word S.shiftSites unspecified envS envHw M0 x :=
  ⟨fun vE hv => by
     rw [shiftVal_of_noRounding hsh hxSe.1 hxSe.2] at hv
     exact hreads.2.2.1 r hr x hx .bf16 ρ hρ vE hv,
   fun vH hv => by
     rw [hwVal_eq_evalVal unspecified envHw M0 x hxSe.1] at hv
     exact hreads.2.2.1 r hr x hx .bf16 ρ hρ vH hv⟩

theorem rule_shift_word_cvtPack {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {a b : SymTerm} :
    ShiftBf16Word sites unspecified envS envHw M0 (.app2 (.cvtPack .bf16x2) a b) := by
  constructor
  · intro vE hv
    obtain ⟨va, vb, _, _, hf⟩ := shiftVal_app2_some (f := .cvtPack .bf16x2) (a := a) (b := b) rfl hv
    rw [PtxSem.Symbolic.Fn2.evalVal_cvtPack envS M0 .bf16x2 rfl] at hf
    cases ha : FP.ofVal .fp32 va <;> cases hb : FP.ofVal .fp32 vb <;>
      simp [ha, hb] at hf
    subst hf; exact Or.inr ⟨_, _, rfl, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩
  · intro vH hv
    simp only [SymTerm.hwVal, Option.bind_eq_bind] at hv
    cases hva : a.hwVal unspecified envHw M0 with
    | none => simp [hva] at hv
    | some va =>
      cases hvb : b.hwVal unspecified envHw M0 with
      | none => simp [hva, hvb] at hv
      | some vb =>
        simp only [hva, hvb, Option.bind_some, Fn2.hwEvalWithInf, Fn2.hwBeyond] at hv
        cases hhe : Fn2.hwEval unspecified envHw M0 (.cvtPack .bf16x2) va vb with
        | none => simp [hhe] at hv
        | some r =>
          simp only [hhe, Option.some.injEq] at hv; subst hv
          rw [hwEval_cvtPack unspecified envHw M0 .bf16x2 rfl] at hhe
          cases ha : FP.ofVal .fp32 va <;> cases hb : FP.ofVal .fp32 vb <;>
            simp [ha, hb] at hhe
          rename_i xA xB
          cases hfa : hwFit .bf16x2 {} xA <;> cases hfb : hwFit .bf16x2 {} xB <;>
            simp [hfa, hfb] at hhe
          subst hhe; exact Or.inr ⟨_, _, rfl, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩

theorem rule_shift_word_selp {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (ha : ShiftBf16Word sites unspecified envS envHw M0 a)
    (hb : ShiftBf16Word sites unspecified envS envHw M0 b) :
    ShiftBf16Word sites unspecified envS envHw M0 (.app3 .selp c a b) := by
  constructor
  · intro vE hv
    simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c a b) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
    have hcEq := shiftVal_of_noRounding (sites := sites) (unspecified := unspecified) (M0 := M0) hsh hcNoR hcNe
    simp only [shiftVal] at hcEq; rw [hcEq] at hv
    cases hc : c.evalVal envHw M0 with
    | none => simp [hc] at hv
    | some vc =>
      simp only [hc, Option.bind_some] at hv
      split_ifs at hv
      · exact ha.1 vE hv
      · exact hb.1 vE hv
  · intro vH hv
    conv_lhs at hv => unfold SymTerm.hwVal
    simp only [Option.bind_eq_bind] at hv
    cases hc : c.hwVal unspecified envHw M0 with
    | none => simp [hc] at hv
    | some vc =>
      simp only [hc, Option.bind_some] at hv
      split_ifs at hv
      · exact ha.2 vH hv
      · exact hb.2 vH hv

theorem rule_shift_word_of_quad {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {q : SymTerm} (isHi : Bool)
    (hq : ShiftQuadWord sites unspecified envS envHw M0 q) :
    ShiftBf16Word sites unspecified envS envHw M0 (.app1 (if isHi then .hi .b64 else .lo .b64) q) := by
  cases isHi
  · exact hq.1
  · exact hq.2

theorem rule_shift_quadWord_opaque {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm}
    (hop : isOpaqueTerm t = true) :
    ShiftQuadWord sites unspecified envS envHw M0 t := by
  have hSide (isHi : Bool) : ShiftBf16Word sites unspecified envS envHw M0
      (.app1 (if isHi then .hi .b64 else .lo .b64) t) := by
    have hnm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) t) = false := by cases isHi <;> rfl
    have hns : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) t) = false := by cases isHi <;> rfl
    refine ⟨fun _ hv => ?_, fun _ hv => ?_⟩
    · obtain ⟨vp, hvp, _⟩ := shiftVal_app1_some hnm hns hv
      rw [shiftVal_of_isOpaqueTerm hop] at hvp; cases hvp
    · simp only [SymTerm.hwVal, hwVal_of_isOpaqueTerm_k hop, Option.bind_eq_bind, Option.bind_none] at hv
      cases hv
  exact ⟨hSide false, hSide true⟩

theorem rule_shift_quadWord_constZero {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} :
    ShiftQuadWord sites unspecified envS envHw M0 (.const 0) := by
  have hSide (isHi : Bool) : ShiftBf16Word sites unspecified envS envHw M0
      (.app1 (if isHi then .hi .b64 else .lo .b64) (.const 0)) := by
    have hR : (if isHi then Fn1.hi .b64 else Fn1.lo .b64).rounds = false := by cases isHi <;> rfl
    have hEq : Fn1.evalVal (𝕜 := 𝕜) M0 (if isHi then .hi .b64 else .lo .b64) (.int 0) = some (.int 0) := by
      cases isHi <;> simp [Fn1.evalVal, Fn1.isData, Fn1.eval]
    have hnm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) (.const 0)) = false := by cases isHi <;> rfl
    have hns : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) (.const 0)) = false := by cases isHi <;> rfl
    refine ⟨fun _ hv => ?_, fun _ hv => ?_⟩
    · obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
      simp only [shiftVal, readExpShift, shiftEvalVal, Option.some.injEq] at hvp; subst hvp
      rw [hEq, Option.some.injEq] at hfe; subst hfe; exact Or.inl ⟨0, rfl⟩
    · conv_lhs at hv => unfold SymTerm.hwVal
      simp only [SymTerm.hwVal, Option.bind_eq_bind, Option.bind_some,
        fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hR, hEq, Option.some.injEq] at hv
      subst hv; exact Or.inl ⟨0, rfl⟩
  exact ⟨hSide false, hSide true⟩

theorem rule_shift_quadWord_readQuad {S : KernelNumericsSummary} {reads : List ReadSummary}
    {unspecified : Unspecified 𝕜} {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hreads : S.ReadsWithinList reads envHw M0) (hsh : EnvShiftAgree envS envHw)
    {r : ReadSummary} (hr : r ∈ reads) (hspan : r.span = 4) (hwidth : r.width = .w64)
    {ρ : Numerics.InputRange} (hρ : S.inputRange .bf16 r.view = some ρ)
    (hloSe : ShiftExact (.app1 (.lo .b64) (.app1 (.initCell .w64) r.addr)))
    (hhiSe : ShiftExact (.app1 (.hi .b64) (.app1 (.initCell .w64) r.addr))) :
    ShiftQuadWord S.shiftSites unspecified envS envHw M0 (.app1 (.initCell .w64) r.addr) := by
  have hloMem : .app1 (.lo .b64) (.app1 (.initCell .w64) r.addr) ∈ readWords r := by simp [readWords, hspan, hwidth]
  have hhiMem : .app1 (.hi .b64) (.app1 (.initCell .w64) r.addr) ∈ readWords r := by simp [readWords, hspan, hwidth]
  exact ⟨rule_shift_word_readWord hreads hsh hr hloMem hρ hloSe,
         rule_shift_word_readWord hreads hsh hr hhiMem hρ hhiSe⟩

private theorem pack64_half_isWordOf (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    {u w r : Val 𝕜} (isHi : Bool) (hu : u.IsWordOf .bf16) (hw : w.IsWordOf .bf16)
    (hr : (Fn2.evalVal env M0 (.pack .b64) u w).bind
      (Fn1.evalVal M0 (if isHi then .hi .b64 else .lo .b64)) = some r) :
    r.IsWordOf .bf16 := by
  cases u <;> cases w
  case int.int x y =>
    cases isHi <;>
      (simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
        Option.map_some, Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.eval, Option.some.injEq] at hr
       subst hr; exact Or.inl ⟨_, rfl⟩)
  all_goals
    rw [evalVal_pack_b64_pair env M0 _ _ (by simp), Option.bind_some] at hr
    cases isHi
    · simp only [Bool.false_eq_true, ↓reduceIte, evalVal_lo_b64_pair, Option.some.injEq] at hr
      subst hr; exact hu
    · simp only [↓reduceIte, evalVal_hi_b64_pair, Option.some.injEq] at hr
      subst hr; exact hw

theorem rule_shift_quadWord_pack64 {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {lo hi : SymTerm}
    (hlo : ShiftBf16Word sites unspecified envS envHw M0 lo)
    (hhi : ShiftBf16Word sites unspecified envS envHw M0 hi) :
    ShiftQuadWord sites unspecified envS envHw M0 (.app2 (.pack .b64) lo hi) := by
  have hSide (isHi : Bool) : ShiftBf16Word sites unspecified envS envHw M0
      (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) := by
    have hR : (if isHi then Fn1.hi .b64 else Fn1.lo .b64).rounds = false := by cases isHi <;> rfl
    have hnm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = false := by cases isHi <;> rfl
    have hns : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) (.app2 (.pack .b64) lo hi)) = false := by cases isHi <;> rfl
    constructor
    · intro vE hv
      obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
      obtain ⟨uE, wE, huE, hwE, hpackE⟩ := shiftVal_app2_some (f := .pack .b64) (a := lo) (b := hi) rfl hvp
      exact pack64_half_isWordOf envS M0 isHi (hlo.1 uE huE) (hhi.1 wE hwE) (by simp [hpackE, hfe])
    · intro vH hv
      conv_lhs at hv => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hv
      cases hpack : (SymTerm.app2 (.pack .b64) lo hi).hwVal unspecified envHw M0 with
      | none => simp [hpack] at hv
      | some vp =>
        simp only [hpack, Option.bind_some, fn1_hwEvalWithInf_of_rounds_false unspecified M0 _ hR] at hv
        conv_lhs at hpack => unfold SymTerm.hwVal
        simp only [Option.bind_eq_bind] at hpack
        cases hu : lo.hwVal unspecified envHw M0 with
        | none => simp [hu] at hpack
        | some uH =>
          cases hw : hi.hwVal unspecified envHw M0 with
          | none => simp [hu, hw] at hpack
          | some wH =>
            simp only [hu, hw, Option.bind_some,
              fn2_hwEvalWithInf_of_rounds_false unspecified envHw M0 (.pack .b64) rfl] at hpack
            exact pack64_half_isWordOf envHw M0 isHi (hlo.2 uH hu) (hhi.2 wH hw) (by simp [hpack, hv])
  exact ⟨hSide false, hSide true⟩

theorem rule_shift_quadWord_selp {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw) {c a b : SymTerm}
    (hcNoR : c.noRounding = true) (hcNe : noExactCallVars c = true)
    (ha : ShiftQuadWord sites unspecified envS envHw M0 a)
    (hb : ShiftQuadWord sites unspecified envS envHw M0 b) :
    ShiftQuadWord sites unspecified envS envHw M0 (.app3 .selp c a b) := by
  have hSide (isHi : Bool)
      (hA : ShiftBf16Word sites unspecified envS envHw M0 (.app1 (if isHi then .hi .b64 else .lo .b64) a))
      (hB : ShiftBf16Word sites unspecified envS envHw M0 (.app1 (if isHi then .hi .b64 else .lo .b64) b)) :
      ShiftBf16Word sites unspecified envS envHw M0 (.app1 (if isHi then .hi .b64 else .lo .b64) (.app3 .selp c a b)) := by
    have hnm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) (.app3 .selp c a b)) = false := by cases isHi <;> rfl
    have hns : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) (.app3 .selp c a b)) = false := by cases isHi <;> rfl
    have hnmA : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) a) = false := by cases isHi <;> rfl
    have hnsA : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) a) = false := by cases isHi <;> rfl
    have hnmB : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) b) = false := by cases isHi <;> rfl
    have hnsB : isShiftSiteNode sites (.app1 (if isHi then .hi .b64 else .lo .b64) b) = false := by cases isHi <;> rfl
    constructor
    · intro vE hv
      obtain ⟨vs, hvs, hfe⟩ := shiftVal_app1_some hnm hns hv
      simp only [shiftVal, readExpShift_of_readsMath_false (t := .app3 .selp c a b) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvs
      have hcEq := shiftVal_of_noRounding (sites := sites) (unspecified := unspecified) (M0 := M0) hsh hcNoR hcNe
      simp only [shiftVal] at hcEq; rw [hcEq] at hvs
      cases hc : c.evalVal envHw M0 with
      | none => simp [hc] at hvs
      | some vc =>
        simp only [hc, Option.bind_some] at hvs
        split_ifs at hvs
        · apply hA.1 vE
          simp only [shiftVal, readExpShift_of_readsMath_false hnmA hnsA, readExpShiftChildren]
          cases isHi <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢; change (shiftVal sites unspecified envS envHw M0 a).bind _ = some vE; simp [shiftVal, hvs, hfe])
        · apply hB.1 vE
          simp only [shiftVal, readExpShift_of_readsMath_false hnmB hnsB, readExpShiftChildren]
          cases isHi <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢; change (shiftVal sites unspecified envS envHw M0 b).bind _ = some vE; simp [shiftVal, hvs, hfe])
    · intro vH hv
      conv_lhs at hv => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hv
      cases hsel : (SymTerm.app3 .selp c a b).hwVal unspecified envHw M0 with
      | none => simp [hsel] at hv
      | some vs =>
        simp only [hsel, Option.bind_some] at hv
        conv_lhs at hsel => unfold SymTerm.hwVal
        simp only [Option.bind_eq_bind] at hsel
        cases hc : c.hwVal unspecified envHw M0 with
        | none => simp [hc] at hsel
        | some vc =>
          simp only [hc, Option.bind_some] at hsel
          split_ifs at hsel
          · exact hA.2 vH (by conv_lhs => unfold SymTerm.hwVal; simp [hsel, hv])
          · exact hB.2 vH (by conv_lhs => unfold SymTerm.hwVal; simp [hsel, hv])
  exact ⟨hSide false ha.1 hb.1, hSide true ha.2 hb.2⟩

theorem rule_shift_quadWord_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftQuadWord S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body) :
    ShiftQuadWord S.shiftSites unspecified envS envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  set call := SymTerm.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg
  have hSide (isHi : Bool) : ShiftBf16Word S.shiftSites unspecified envS envHw M0
      (.app1 (if isHi then .hi .b64 else .lo .b64) call) := by
    have hnm : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) call) = false := by cases isHi <;> rfl
    have hns : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi .b64 else .lo .b64) call) = false := by cases isHi <;> rfl
    have hnmB : readsMath (.app1 (if isHi then .hi .b64 else .lo .b64) d.body) = false := by cases isHi <;> rfl
    have hnsB : isShiftSiteNode S.shiftSites (.app1 (if isHi then .hi .b64 else .lo .b64) d.body) = false := by cases isHi <;> rfl
    constructor
    · intro vE hv
      obtain ⟨vp, hvp, hfe⟩ := shiftVal_app1_some hnm hns hv
      simp only [call, shiftVal, readExpShift_of_readsMath_false
        (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
        readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hvp
      have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
        shiftVal_of_noRounding hsh htNoR htNe
      have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
        shiftVal_of_noRounding hsh hkNoR hkNe
      simp only [shiftVal] at htEq hkEq
      rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hvp
      cases htE : tArg.evalVal envHw M0 with
      | none => simp [htE] at hvp
      | some vt =>
        cases hkE : kArg.evalVal envHw M0 with
        | none => simp [htE, hkE] at hvp
        | some vk =>
          cases hiE : iArg.indexInts envS with
          | none => simp [htE, hkE, hiE] at hvp
          | some isv =>
            simp only [htE, hkE, hiE, Option.bind_some] at hvp
            cases vt <;> try (simp at hvp)
            cases vk <;> try (simp at hvp)
            rename_i tv kv
            have hlen := indexInts_length_eq hiLen hiE
            rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
                hshRuns.2.1 d hd tv kv isv hlen] at hvp
            have hsub := rule_shift_word_of_quad isHi (hbody tv kv isv hlen)
            apply hsub.1 vE
            simp only [shiftVal, readExpShift_of_readsMath_false hnmB hnsB, readExpShiftChildren]
            cases isHi <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hfe ⊢; change (shiftVal S.shiftSites unspecified _ _ M0 d.body).bind _ = some vE; simp [hvp, hfe])
    · intro vH hv
      conv_lhs at hv => unfold SymTerm.hwVal
      simp only [Option.bind_eq_bind] at hv
      cases hfam : call.hwVal unspecified envHw M0 with
      | none => simp [hfam] at hv
      | some vf =>
        simp only [hfam, Option.bind_some] at hv
        conv_lhs at hfam => unfold SymTerm.hwVal
        simp only [Option.bind_eq_bind] at hfam
        cases ht : tArg.hwVal unspecified envHw M0 with
        | none => simp [ht] at hfam
        | some vt =>
          cases hk : kArg.hwVal unspecified envHw M0 with
          | none => simp [ht, hk] at hfam
          | some vk =>
            cases hi : iArg.indexInts envHw with
            | none => simp [ht, hk, hi] at hfam
            | some isv =>
              simp only [ht, hk, hi, Option.bind_some] at hfam
              cases vt <;> cases vk <;> try (simp at hfam)
              rename_i tv kv
              have hiS : iArg.indexInts envS = some isv := by rwa [indexInts_of_shiftAgree hsh hiNe]
              have hlen := indexInts_length_eq hiLen hiS
              rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl,
                  (hruns.2.1 d hd tv kv isv hlen).2] at hfam
              have hsub := rule_shift_word_of_quad isHi (hbody tv kv isv hlen)
              exact hsub.2 vH (by conv_lhs => unfold SymTerm.hwVal; simp [hfam, hv])
  exact ⟨hSide false, hSide true⟩

/-- General rule: calling a 32-bit packed `familyDef` at lane level (`ShiftLaneHolds`). -/
theorem rule_shift_lane_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    {pt : FTy} {el eh : DyEst}
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftLaneHolds S.shiftSites (el, eh) unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 pt d.body) :
    ShiftLaneHolds S.shiftSites (el, eh) unspecified envS envHw M0 pt
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) :=
  (rule_shift_writeFamilyCall_anyT (est := .pair pt (el, eh) none)
    hruns hshRuns hagS hagH hsh hd htNoR htNe hkNoR hkNe hiNoR hiNe hiLen
    fun tv kv isv hlen => ⟨hbody tv kv isv hlen, trivial⟩).1

/-- General rule: calling a 32-bit `bf16x2` `familyDef` preserves `ShiftBf16Word`. -/
theorem rule_shift_word_familyCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    (hsh : EnvShiftAgree envS envHw)
    {d : ReadDefSummary} (hd : d ∈ S.familyDefs)
    {tArg kArg iArg : SymTerm}
    (htNoR : tArg.noRounding = true) (htNe : noExactCallVars tArg = true)
    (hkNoR : kArg.noRounding = true) (hkNe : noExactCallVars kArg = true)
    (hiNoR : iArg.noRounding = true) (hiNe : noExactCallVars iArg = true)
    (hiLen : idxListLen iArg = some d.indices.length)
    (hbody : ∀ tv kv : ℤ, ∀ isv : List ℤ, isv.length = d.indices.length →
      ShiftBf16Word S.shiftSites unspecified
        (envAtIndices envS0 d.depth tv kv d.indices isv)
        (envAtIndices envHw0 d.depth tv kv d.indices isv) M0 d.body) :
    ShiftBf16Word S.shiftSites unspecified envS envHw M0
      (.app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) := by
  constructor
  · intro vE hv
    simp only [shiftVal, readExpShift_of_readsMath_false
      (t := .app3 (.familyReadOf d.group d.site d.part) tArg kArg iArg) rfl rfl,
      readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
    have htEq : shiftVal S.shiftSites unspecified envS envHw M0 tArg = tArg.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh htNoR htNe
    have hkEq : shiftVal S.shiftSites unspecified envS envHw M0 kArg = kArg.evalVal envHw M0 :=
      shiftVal_of_noRounding hsh hkNoR hkNe
    simp only [shiftVal] at htEq hkEq
    rw [htEq, hkEq, readExpShift_eq_self_of_noRounding hiNoR] at hv
    cases htE : tArg.evalVal envHw M0 with
    | none => simp [htE] at hv
    | some vt =>
      cases hkE : kArg.evalVal envHw M0 with
      | none => simp [htE, hkE] at hv
      | some vk =>
        cases hiE : iArg.indexInts envS with
        | none => simp [htE, hkE, hiE] at hv
        | some isv =>
          simp only [htE, hkE, hiE, Option.bind_some] at hv
          cases vt <;> try (simp at hv)
          cases vk <;> try (simp at hv)
          rename_i tv kv
          have hlen := indexInts_length_eq hiLen hiE
          rw [hagS (.familyAt d.group d.site d.part tv kv isv) rfl,
              hshRuns.2.1 d hd tv kv isv hlen] at hv
          exact (hbody tv kv isv hlen).1 vE hv
  · intro vH hv
    conv_lhs at hv => unfold SymTerm.hwVal
    simp only [Option.bind_eq_bind] at hv
    cases ht : tArg.hwVal unspecified envHw M0 with
    | none => simp [ht] at hv
    | some vt =>
      cases hk : kArg.hwVal unspecified envHw M0 with
      | none => simp [ht, hk] at hv
      | some vk =>
        cases hi : iArg.indexInts envHw with
        | none => simp [ht, hk, hi] at hv
        | some isv =>
          simp only [ht, hk, hi, Option.bind_some] at hv
          cases vt <;> cases vk <;> try (simp at hv)
          rename_i tv kv
          have hiS : iArg.indexInts envS = some isv := by rwa [indexInts_of_shiftAgree hsh hiNe]
          have hlen := indexInts_length_eq hiLen hiS
          rw [hagH (.familyHwAt d.group d.site d.part tv kv isv) rfl,
              (hruns.2.1 d hd tv kv isv hlen).2] at hv
          exact (hbody tv kv isv hlen).2 vH hv

end Bf16WidenAndQuad

section ExactCallRules

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Whether a binary operator `f` is non-rounding and does not look up exact-call variables (`readOf`/`carried`/`initElem`). -/
def _root_.PtxSem.Symbolic.Fn2.isExactPlain : Fn2 → Bool
  | .initElem .. | .carried .. | .readOf .. => false
  | f => !f.rounds

private theorem fn2_evalVal_of_shiftAgree_of_exactPlain
    {envS envHw : Var → Option (Val 𝕜)} (hsh : EnvShiftAgree envS envHw)
    {M0 : Mem 𝕜} {f : Fn2} (hf : f.isExactPlain = true) (u v : Val 𝕜) :
    f.evalVal envS M0 u v = f.evalVal envHw M0 u v := by
  cases f with
  | initElem _ _ | carried _ _ _ | readOf _ _ _ =>
    simp [Fn2.isExactPlain] at hf
  | cutValue s w =>
    cases u <;> cases v <;> simp only [Fn2.evalVal] <;> try rfl
    exact hsh (.cutAt s _ _) rfl
  | _ =>
    simp only [Fn2.isExactPlain, Fn2.rounds, Bool.not_true, Bool.false_eq_true] at hf <;>
      (cases u <;> cases v <;> rfl)

/-- Rule: non-rounding unary operation preserves exact shift-vs-hardware equality (`WriteDyEst.exact`). -/
theorem rule_shift_exact_app1 {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {f : Fn1} {a : SymTerm}
    (hf : f.rounds = false)
    (hns : isShiftSiteNode sites (.app1 f a) = false)
    (ha : ShiftWriteHolds sites unspecified envS envHw M0 .exact a) :
    ShiftWriteHolds sites unspecified envS envHw M0 .exact (.app1 f a) := by
  intro v hv
  have hre : readExpShift sites (.app1 f a) = .app1 f (readExpShift sites a) := by
    cases f with
    | assumed s => exact readExpShift_assumed_notMem hns a
    | _ =>
      simp only [Fn1.rounds, Bool.true_eq_false] at hf <;>
        simp [readExpShift]
  simp only [shiftVal, hre] at hv
  have hse : shiftEvalVal sites unspecified envS envHw M0 (.app1 f (readExpShift sites a)) =
      (shiftVal sites unspecified envS envHw M0 a).bind (f.evalVal M0) := by
    cases f with
    | assumed s =>
      simp only [isShiftSiteNode] at hns
      simp only [shiftEvalVal, shiftVal, hns, Bool.false_eq_true, ↓reduceIte]
      cases shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites a) <;>
        simp [Fn1.evalVal]
    | _ =>
      simp only [Fn1.rounds, Bool.true_eq_false] at hf <;>
        simp [shiftEvalVal, shiftVal, Option.bind_eq_bind]
  rw [hse] at hv
  cases haE : shiftVal sites unspecified envS envHw M0 a with
  | none => simp [haE] at hv
  | some va =>
    rw [haE] at hv
    simp only [Option.bind_some] at hv
    have haH := ha va haE
    simp only [SymTerm.hwVal, haH, Option.bind_eq_bind, Option.bind_some]
    cases f with
    | cvtData irnd m dt st dw sw =>
      cases dt with
      | flt t => simp only [Fn1.rounds, Bool.true_eq_false] at hf
      | int _ _ => simp only [Fn1.hwEvalWithInf, Fn1.hwEval, hv]
    | _ =>
      simp only [Fn1.rounds, Bool.true_eq_false] at hf <;>
        simp only [Fn1.hwEvalWithInf, Fn1.hwEval, hv]

/-- Rule: non-rounding binary operation preserves exact shift-vs-hardware equality (`WriteDyEst.exact`). -/
theorem rule_shift_exact_app2 {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hsh : EnvShiftAgree envS envHw)
    {f : Fn2} {a b : SymTerm}
    (hf : f.isExactPlain = true)
    (ha : ShiftWriteHolds sites unspecified envS envHw M0 .exact a)
    (hb : ShiftWriteHolds sites unspecified envS envHw M0 .exact b) :
    ShiftWriteHolds sites unspecified envS envHw M0 .exact (.app2 f a b) := by
  intro v hv
  have hnr : f.rounds = false := by
    cases f <;> simp [Fn2.isExactPlain] at hf <;> simp [Fn2.rounds] at hf ⊢
  have hre : readExpShift sites (.app2 f a b) = .app2 f (readExpShift sites a) (readExpShift sites b) := by
    cases f <;> simp only [Fn2.rounds, Bool.true_eq_false] at hnr <;> rfl
  simp only [shiftVal, hre, shiftEvalVal, Option.bind_eq_bind] at hv
  change ((shiftVal sites unspecified envS envHw M0 a).bind fun u =>
    (shiftVal sites unspecified envS envHw M0 b).bind fun w =>
      f.evalVal envS M0 u w) = some v at hv
  cases haE : shiftVal sites unspecified envS envHw M0 a with
  | none => simp [haE] at hv
  | some va =>
    cases hbE : shiftVal sites unspecified envS envHw M0 b with
    | none => simp [haE, hbE] at hv
    | some vb =>
      simp only [haE, hbE, Option.bind_some] at hv
      have haH := ha va haE
      have hbH := hb vb hbE
      have hshEq := fn2_evalVal_of_shiftAgree_of_exactPlain hsh (M0 := M0) hf va vb
      rw [hshEq] at hv
      cases f <;> simp only [Fn2.rounds, Bool.true_eq_false] at hnr <;>
        simp only [SymTerm.hwVal, haH, hbH, Option.bind_eq_bind, Option.bind_some,
          Fn2.hwEvalWithInf, Fn2.hwBeyond, Fn2.hwEval, hv]

/-- Rule: `selp` preserves exact shift-vs-hardware equality (`WriteDyEst.exact`). -/
theorem rule_shift_exact_selp {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {c a b : SymTerm}
    (hc : ShiftWriteHolds sites unspecified envS envHw M0 .exact c)
    (ha : ShiftWriteHolds sites unspecified envS envHw M0 .exact a)
    (hb : ShiftWriteHolds sites unspecified envS envHw M0 .exact b) :
    ShiftWriteHolds sites unspecified envS envHw M0 .exact (.app3 .selp c a b) := by
  intro v hv
  simp only [shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind] at hv
  change ((shiftVal sites unspecified envS envHw M0 c).bind fun cv =>
    if cv = .int 1 then shiftVal sites unspecified envS envHw M0 a
    else shiftVal sites unspecified envS envHw M0 b) = some v at hv
  cases hcE : shiftVal sites unspecified envS envHw M0 c with
  | none => simp [hcE] at hv
  | some vc =>
    simp only [hcE, Option.bind_some] at hv
    have hcH := hc vc hcE
    simp only [SymTerm.hwVal, hcH, Option.bind_eq_bind, Option.bind_some]
    split_ifs at hv ⊢
    · exact ha v hv
    · exact hb v hv

/-- Rule: plain non-rounding ternary op (`bfe`, `madLo`, `madWide`, `prmt`) preserves `WriteDyEst.exact`. -/
theorem rule_shift_exact_app3 {sites : List Nat} {unspecified : Unspecified 𝕜}
    {envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {f : Fn3} {a b c : SymTerm}
    (hplain : (match f with | .bfe _ | .madLo _ | .madWide _ | .prmt => true | _ => false) = true)
    (ha : ShiftWriteHolds sites unspecified envS envHw M0 .exact a)
    (hb : ShiftWriteHolds sites unspecified envS envHw M0 .exact b)
    (hc : ShiftWriteHolds sites unspecified envS envHw M0 .exact c) :
    ShiftWriteHolds sites unspecified envS envHw M0 .exact (.app3 f a b c) := by
  intro v hv
  cases f <;> simp only [Bool.false_eq_true] at hplain
  all_goals
    simp only [shiftVal, readExpShift, shiftEvalVal, Option.bind_eq_bind] at hv
    change ((shiftVal sites unspecified envS envHw M0 a).bind fun va =>
      (shiftVal sites unspecified envS envHw M0 b).bind fun vb =>
        (shiftVal sites unspecified envS envHw M0 c).bind fun vc =>
          Fn3.evalVal _ va vb vc) = some v at hv
    cases haE : shiftVal sites unspecified envS envHw M0 a with
    | none => simp [haE] at hv
    | some va =>
      cases hbE : shiftVal sites unspecified envS envHw M0 b with
      | none => simp [haE, hbE] at hv
      | some vb =>
        cases hcE : shiftVal sites unspecified envS envHw M0 c with
        | none => simp [haE, hbE, hcE] at hv
        | some vc =>
          simp only [haE, hbE, hcE, Option.bind_some] at hv
          simp only [SymTerm.hwVal, ha va haE, hb vb hbE, hc vc hcE,
            Option.bind_eq_bind, Option.bind_some, Fn3.hwEvalWithInf, Fn3.hwBeyond, Fn3.hwEval, hv]

/-- Rule: calling a `readDef` whose body is exact preserves `WriteDyEst.exact`. -/
theorem rule_shift_exact_readCall {S : KernelNumericsSummary} {unspecified : Unspecified 𝕜}
    {envS0 envHw0 envS envHw : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hruns : S.DefsRun unspecified envHw0 M0)
    (hshRuns : S.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw)
    {d : ReadDefSummary} (hd : d ∈ S.readDefs)
    {tArg kArg : SymTerm}
    (ht : ShiftWriteHolds S.shiftSites unspecified envS envHw M0 .exact tArg)
    (hk : ShiftWriteHolds S.shiftSites unspecified envS envHw M0 .exact kArg)
    (hbody : ∀ tv kv : ℤ,
      ShiftWriteHolds S.shiftSites unspecified
        (envAt envS0 d.depth tv kv) (envAt envHw0 d.depth tv kv) M0 .exact d.body) :
    ShiftWriteHolds S.shiftSites unspecified envS envHw M0 .exact
      (.app2 (.readOf d.group d.site d.part) tArg kArg) := by
  intro vE hv
  simp only [shiftVal, readExpShift_of_readsMath_false
    (t := .app2 (.readOf d.group d.site d.part) tArg kArg) rfl rfl,
    readExpShiftChildren, shiftEvalVal, Option.bind_eq_bind] at hv
  change ((shiftVal S.shiftSites unspecified envS envHw M0 tArg).bind fun vt =>
    (shiftVal S.shiftSites unspecified envS envHw M0 kArg).bind fun vk =>
      Fn2.evalVal envS M0 (.readOf d.group d.site d.part) vt vk) = some vE at hv
  cases htE : shiftVal S.shiftSites unspecified envS envHw M0 tArg with
  | none => simp [htE] at hv
  | some vt =>
    cases hkE : shiftVal S.shiftSites unspecified envS envHw M0 kArg with
    | none => simp [htE, hkE] at hv
    | some vk =>
      simp only [htE, hkE, Option.bind_some] at hv
      cases vt <;> try (simp [Fn2.evalVal] at hv)
      cases vk <;> try (simp at hv)
      rename_i tv kv
      change envS (.readAt d.group d.site d.part tv kv) = some vE at hv
      rw [hagS (.readAt d.group d.site d.part tv kv) rfl, hshRuns.1 d hd tv kv] at hv
      have hbH := hbody tv kv vE hv
      simp only [SymTerm.hwVal, ht _ htE, hk _ hkE, Option.bind_eq_bind, Option.bind_some,
        Fn2.hwEvalWithInf, Fn2.hwBeyond, Fn2.hwEval]
      rw [hagH (.readHwAt d.group d.site d.part tv kv) rfl, (hruns.1 d hd tv kv).2, hbH]

end ExactCallRules

end PtxSem.Symbolic.Reconstruct.Numerics
