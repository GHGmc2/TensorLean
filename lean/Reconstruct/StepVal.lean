import PtxSem.Symbolic.MetaTheory.GridSoundVal
import Reconstruct.GridBridge

/-!
# General Value-Level Single-Step Soundness (`StepVal`)

Zero-`sorry`, zero-ad-hoc value-level soundness infrastructure for symbolic execution of structured
PTX statements (`Stmt`), bridging `PtxSem.Semantics.exec` directly to `GridSoundVal.SymStmt` and
`CTAAuxSound`:

1. **Integer-only / totality bridge (`envIntOf`, `isIntOnly`, `isTotalInt`, `isTotalPred`,
   `readsVal_of_reads_intOnly`)**: universally lifts `StepSound.Reads` (all pure integer, bit,
   shift, multiply-add, predicate, address, and int→int conversion theorems) into full value-level
   `StepSoundVal.ReadsVal`, and mechanically discharges `SymStmt` guard/address totality conditions.
2. **Fast-path-free guarded choice (`mkSelpSimple`, `mergeSimple`, `stepGuardedSimple`)**: value-sound
   branch merging and predicated stepping with zero `fastDivOf?`/`fastRemOf?` side conditions.
3. **Always-`initCell` weak global loads (`globalInitCellTerm`)** and single-offset `.param` loads:
   zero-`sorry` soundness for `ld`/`ldv` in `.global`, `.generic`, and `.param` spaces (including
   `%tid`-dependent per-thread loads).
4. **Special-register block specialization (`sregTermBlock`)**, address bridge (`addr_evalVal_eq_of_intOnly`,
   `vecCellTerm_evalVal_eq`), and value-level step theorems for all pure integer/bit/predicate/pack/cvt
   instructions.
5. **Universal collective-free / async-free `CTAAuxSound`** (`Stmt.isNoCollAsync` →
   `ThreadSim.withNoCollAsync` + `ctaAuxSound_of_noCollAsync`): discharges `CTAAuxSound` via `by decide`
   for any collective-free, async-free PTX kernel.
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.StepVal
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.GridBridge PtxSem.Symbolic.Reconstruct.Summary

/-! ## 1. `envIntOf`, Pure-Integer Predicates, `Val.noNum`, and `Reads → ReadsVal` Bridge -/

section IntBridge
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Project a value environment `envV` to an integer environment for `StepSound.Reads`, omitting
`Var.initCell` so `ReadsVal.to_reads` applies unconditionally to any `envV` and `M₀`. -/
def envIntOf (envV : Var → Option (Val 𝕜)) : Var → Option ℤ
  | .initCell _ _ => none
  | v => match envV v with
    | some (.int z) => some z
    | _ => none

theorem envIntOf_some {envV : Var → Option (Val 𝕜)} {v : Var} {z : ℤ}
    (h : envIntOf envV v = some z) : envV v = some (.int z) := by
  cases v with
  | initCell _ _ => simp [envIntOf] at h
  | _ =>
    simp only [envIntOf] at h
    cases hv : envV _ with
    | none => simp [hv] at h
    | some val =>
      cases val with
      | int k => simp only [hv, Option.some.injEq] at h; subst h; rfl
      | num _ _ | pair _ _ => simp [hv] at h

theorem readsVal_to_reads_intOf {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {τ : Ty} {x : SymTerm} {v : τ.Holds 𝕜} (hv : ReadsVal envV M₀ τ x v) :
    Reads (envIntOf envV) τ x v :=
  hv.to_reads (fun _ _ h => envIntOf_some h) (fun _ _ _ h => by simp [envIntOf] at h)

theorem describesVal_to_describes_intOf {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {rf : RegFile 𝕜} (hr : r.DescribesVal envV M₀ rf) :
    r.Describes (envIntOf envV) rf :=
  fun τ k => readsVal_to_reads_intOf (hr τ k)

theorem baseReadsVal_to_baseReads_intOf {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th : Thread 𝕜} (hb : r.BaseReadsVal envV M₀ th) :
    r.BaseReads (envIntOf envV) th := by
  intro z hz
  have hv := SymTerm.evalVal_of_eval M₀ (fun _ _ h => envIntOf_some h)
    (fun _ _ _ h => by simp [envIntOf] at h) r.base hz
  obtain ⟨hag, _⟩ := hb.1.direct (.int z) hv
  cases hag
  rfl

/-- Pure non-data unary integer/bit/predicate functions. -/
def fn1IsIntOnly : Fn1 → Bool
  | .iun _ _ | .popc _ | .cvt .. | .lo _ | .hi _ | .pnot => true
  | _ => false

/-- Pure non-data binary integer/bit/predicate functions (excludes `cutValue`). -/
def fn2IsIntOnly : Fn2 → Bool
  | .ibin _ _ | .shl _ | .shr _ | .mulWide _ | .setp _ _ | .pbin _ | .pack _ | .addx2 _ => true
  | _ => false

/-- Pure non-data ternary integer/bit/choice functions. -/
def fn3IsIntOnly : Fn3 → Bool
  | .bfe _ | .madLo _ | .madWide _ | .selp | .prmt => true
  | _ => false

/-- Whether `x : SymTerm` is built exclusively from constants, `.unknown`, integer-valued variables
(`defInt`), and pure non-data integer/bit/predicate operators (so every defined `evalVal` is an
`.int z` matching `eval (envIntOf envV)`). -/
def isIntOnly (defInt : Var → Bool) : SymTerm → Bool
  | .const _ => true
  | .unknown => true
  | .var v => defInt v
  | .app1 f a => fn1IsIntOnly f && isIntOnly defInt a
  | .app2 f a b => fn2IsIntOnly f && isIntOnly defInt a && isIntOnly defInt b
  | .app3 f a b c => fn3IsIntOnly f && isIntOnly defInt a && isIntOnly defInt b && isIntOnly defInt c

/-- Variable-class soundness for `defInt`: no `initCell` variable, and any defined value is `.int`. -/
def DefIntSound (envV : Var → Option (Val 𝕜)) (defInt : Var → Bool) : Prop :=
  ∀ v, defInt v = true → (∀ a w, v ≠ .initCell a w) ∧ ∀ u, envV v = some u → ∃ z : ℤ, u = .int z

theorem envIntOf_eq_of_defInt {envV : Var → Option (Val 𝕜)} {defInt : Var → Bool}
    (hvar : DefIntSound envV defInt) {v : Var} (hv : defInt v = true) {u : Val 𝕜}
    (hu : envV v = some u) :
    ∃ z : ℤ, u = .int z ∧ envIntOf envV v = some z := by
  obtain ⟨hni, hint⟩ := hvar v hv
  obtain ⟨z, rfl⟩ := hint u hu
  refine ⟨z, rfl, ?_⟩
  cases v with
  | initCell a w => exact absurd rfl (hni a w)
  | _ => simp [envIntOf, hu]

/-- Core reflection lemma: for any `isIntOnly` term, `evalVal = some u` implies `u = .int z` and
`eval (envIntOf envV) = some z`. -/
theorem evalVal_eq_eval_of_isIntOnly {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt) :
    ∀ {x : SymTerm}, isIntOnly defInt x = true →
      ∀ {u : Val 𝕜}, x.evalVal envV M₀ = some u →
        ∃ z : ℤ, u = .int z ∧ x.eval (envIntOf envV) = some z
  | .const z, _, _, hu => by
    simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu
    exact ⟨z, rfl, rfl⟩
  | .unknown, _, _, hu => by simp [SymTerm.evalVal] at hu
  | .var v, hv, _, hu => envIntOf_eq_of_defInt hvar hv hu
  | .app1 f a, h, u, hu => by
    simp only [isIntOnly, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨ua, hua, hf⟩ := hu
    obtain ⟨za, rfl, hae⟩ := evalVal_eq_eval_of_isIntOnly hvar h.2 hua
    have hnd : f.isData = false := by cases f <;> simp_all [fn1IsIntOnly, Fn1.isData]
    rw [Fn1.evalVal_int hnd M₀ za] at hf
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hf
    refine ⟨z, rfl, ?_⟩
    simp only [SymTerm.eval, hae, Option.bind_eq_bind, Option.bind_some]
    rw [Fn1.evalIn_of_not_isData (envIntOf envV) (by simp [hnd]), hz]
  | .app2 f a b, h, u, hu => by
    simp only [isIntOnly, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨ua, hua, ub, hub, hf⟩ := hu
    obtain ⟨za, rfl, hae⟩ := evalVal_eq_eval_of_isIntOnly hvar h.1.2 hua
    obtain ⟨zb, rfl, hbe⟩ := evalVal_eq_eval_of_isIntOnly hvar h.2 hub
    have hnd : f.isData = false := by cases f <;> simp_all [fn2IsIntOnly, Fn2.isData]
    have hnc : ∀ s w, f ≠ .cutValue s w := by cases f <;> simp_all [fn2IsIntOnly]
    rw [Fn2.evalVal_int hnd hnc envV M₀ za zb] at hf
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨z, rfl, by simp [SymTerm.eval, hae, hbe, hz]⟩
  | .app3 f a b c, h, u, hu => by
    simp only [isIntOnly, Bool.and_eq_true] at h
    cases f with
    | selp =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, hua, hres⟩ := hu
      obtain ⟨za, rfl, hae⟩ := evalVal_eq_eval_of_isIntOnly hvar h.1.1.2 hua
      by_cases h1 : za = 1
      · simp only [h1, ↓reduceIte] at hres
        obtain ⟨zb, rfl, hbe⟩ := evalVal_eq_eval_of_isIntOnly hvar h.1.2 hres
        exact ⟨zb, rfl, by simp [SymTerm.eval, hae, h1, hbe]⟩
      · simp only [h1, Val.int.injEq, ↓reduceIte] at hres
        obtain ⟨zc, rfl, hce⟩ := evalVal_eq_eval_of_isIntOnly hvar h.2 hres
        exact ⟨zc, rfl, by simp [SymTerm.eval, hae, h1, hce]⟩
    | bfe _ | madLo _ | madWide _ | prmt =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, hua, ub, hub, uc, huc, hf⟩ := hu
      obtain ⟨za, rfl, hae⟩ := evalVal_eq_eval_of_isIntOnly hvar h.1.1.2 hua
      obtain ⟨zb, rfl, hbe⟩ := evalVal_eq_eval_of_isIntOnly hvar h.1.2 hub
      obtain ⟨zc, rfl, hce⟩ := evalVal_eq_eval_of_isIntOnly hvar h.2 huc
      rw [Fn3.evalVal_int rfl za zb zc] at hf
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hf
      exact ⟨z, rfl, by simp [SymTerm.eval, hae, hbe, hce, hz]⟩
    | _ => simp [fn3IsIntOnly] at h

/-- Whether unary `Fn1` is a total integer-to-integer function (never returns `none` on `.int z`). -/
def fn1IsTotalInt : Fn1 → Bool
  | .iun _ _ | .popc _ | .cvt .. | .lo _ | .hi _ | .pnot => true
  | _ => false

/-- Whether binary `Fn2` is a total integer-to-integer function (excludes `div`/`rem`). -/
def fn2IsTotalInt : Fn2 → Bool
  | .ibin .div _ | .ibin .rem _ => false
  | .ibin _ _ | .shl _ | .shr _ | .setp _ _ | .pbin _ | .pack _ | .addx2 _ => true
  | .mulWide t => t.width != .w64 && t.width != .w128
  | _ => false

/-- Whether ternary `Fn3` is a total integer-to-integer function. -/
def fn3IsTotalInt : Fn3 → Bool
  | .bfe _ | .madLo _ | .selp | .prmt => true
  | .madWide t => t.width != .w64 && t.width != .w128
  | _ => false

/-- Syntactic check that `x : SymTerm` always evaluates to `some (.int z)`. -/
def isTotalInt (defVar : Var → Bool) : SymTerm → Bool
  | .const _ => true
  | .var v => defVar v
  | .app1 f a => fn1IsTotalInt f && isTotalInt defVar a
  | .app2 f a b => fn2IsTotalInt f && isTotalInt defVar a && isTotalInt defVar b
  | .app3 f a b c => fn3IsTotalInt f && isTotalInt defVar a && isTotalInt defVar b && isTotalInt defVar c
  | .unknown => false

/-- Syntactic check that `x : SymTerm` always evaluates to `some (.int (if b then 1 else 0))`. -/
def isTotalPred (defVar : Var → Bool) : SymTerm → Bool
  | .const 0 | .const 1 => true
  | .app1 .pnot a => isTotalPred defVar a
  | .app2 (.pbin _) a b => isTotalPred defVar a && isTotalPred defVar b
  | .app2 (.setp _ t) a b => (t.basic != .f) && isTotalInt defVar a && isTotalInt defVar b
  | .app3 .selp c a b => isTotalInt defVar c && isTotalPred defVar a && isTotalPred defVar b
  | _ => false

theorem isIntOnly_of_isTotalInt {defVar : Var → Bool} :
    ∀ {x : SymTerm}, isTotalInt defVar x = true → isIntOnly defVar x = true
  | .const _, _ => rfl
  | .var _, h => h
  | .unknown, h => by simp [isTotalInt] at h
  | .app1 f a, h => by
    simp only [isTotalInt, Bool.and_eq_true] at h
    simp only [isIntOnly, Bool.and_eq_true]
    exact ⟨by cases f <;> simp_all [fn1IsTotalInt, fn1IsIntOnly], isIntOnly_of_isTotalInt h.2⟩
  | .app2 f a b, h => by
    simp only [isTotalInt, Bool.and_eq_true] at h
    simp only [isIntOnly, Bool.and_eq_true]
    exact ⟨⟨by cases f <;> simp_all [fn2IsTotalInt, fn2IsIntOnly], isIntOnly_of_isTotalInt h.1.2⟩,
      isIntOnly_of_isTotalInt h.2⟩
  | .app3 f a b c, h => by
    simp only [isTotalInt, Bool.and_eq_true] at h
    simp only [isIntOnly, Bool.and_eq_true]
    exact ⟨⟨⟨by cases f <;> simp_all [fn3IsTotalInt, fn3IsIntOnly], isIntOnly_of_isTotalInt h.1.1.2⟩,
      isIntOnly_of_isTotalInt h.1.2⟩, isIntOnly_of_isTotalInt h.2⟩

theorem isTotalInt_of_isTotalPred {defVar : Var → Bool} :
    ∀ {x : SymTerm}, isTotalPred defVar x = true → isTotalInt defVar x = true := by
  intro x
  induction x with
  | const _ => intro _; rfl
  | var _ | unknown => intro h; simp [isTotalPred] at h
  | app1 f a iha =>
    intro h
    cases f with
    | pnot => exact iha h
    | _ => simp [isTotalPred] at h
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | pbin _ =>
      simp only [isTotalPred, Bool.and_eq_true] at h
      simp [isTotalInt, fn2IsTotalInt, iha h.1, ihb h.2]
    | setp _ _ =>
      simp only [isTotalPred, Bool.and_eq_true] at h
      simp [isTotalInt, fn2IsTotalInt, h.1.2, h.2]
    | _ => simp [isTotalPred] at h
  | app3 f c a b _ iha ihb =>
    intro h
    cases f with
    | selp =>
      simp only [isTotalPred, Bool.and_eq_true] at h
      simp [isTotalInt, fn3IsTotalInt, h.1.1, iha h.1.2, ihb h.2]
    | _ => simp [isTotalPred] at h

theorem isIntOnly_of_isTotalPred {defVar : Var → Bool} {x : SymTerm}
    (h : isTotalPred defVar x = true) : isIntOnly defVar x = true :=
  isIntOnly_of_isTotalInt (isTotalInt_of_isTotalPred h)

theorem fn1_evalVal_isInt_of_total (M₀ : Mem 𝕜) {f : Fn1} (hf : fn1IsTotalInt f = true) (z : ℤ) :
    ∃ r : ℤ, f.evalVal M₀ (.int z) = some (.int r) := by
  cases f with
  | iun op t => cases op <;> exact ⟨_, rfl⟩
  | popc t => exact ⟨_, rfl⟩
  | cvt _ _ _ _ _ => exact ⟨_, rfl⟩
  | lo _ => exact ⟨_, rfl⟩
  | hi _ => exact ⟨_, rfl⟩
  | pnot => exact ⟨_, rfl⟩
  | _ => simp [fn1IsTotalInt] at hf

theorem fn2_evalVal_isInt_of_total (envV : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜)
    {f : Fn2} (hf : fn2IsTotalInt f = true) (x y : ℤ) :
    ∃ r : ℤ, f.evalVal envV M₀ (.int x) (.int y) = some (.int r) := by
  cases f with
  | ibin op t =>
    cases op with
    | div | rem => simp [fn2IsTotalInt] at hf
    | add | sub | mulLo | mulHi | min | max | maxRelu | and | or | xor => exact ⟨_, rfl⟩
  | shl _ => exact ⟨_, rfl⟩
  | shr _ => exact ⟨_, rfl⟩
  | mulWide t =>
    cases t with
    | mk bt w =>
      cases w with
      | w64 | w128 => simp [fn2IsTotalInt] at hf
      | w8 | w16 | w32 => exact ⟨_, rfl⟩
  | setp _ _ => exact ⟨_, rfl⟩
  | pbin op => cases op <;> exact ⟨_, rfl⟩
  | pack _ => exact ⟨_, rfl⟩
  | addx2 _ => exact ⟨_, rfl⟩
  | _ => simp [fn2IsTotalInt] at hf

theorem fn3_evalVal_isInt_of_total {f : Fn3} (hf : fn3IsTotalInt f = true) (hne : f ≠ .selp)
    (x y z : ℤ) :
    ∃ r : ℤ, f.evalVal (𝕜 := 𝕜) (.int x) (.int y) (.int z) = some (.int r) := by
  cases f with
  | bfe _ => exact ⟨_, rfl⟩
  | madLo _ => exact ⟨_, rfl⟩
  | madWide t =>
    cases t with
    | mk bt w =>
      cases w with
      | w64 | w128 => simp [fn3IsTotalInt] at hf
      | w8 | w16 | w32 => exact ⟨_, rfl⟩
  | prmt => exact ⟨_, rfl⟩
  | selp => exact absurd rfl hne
  | _ => simp [fn3IsTotalInt] at hf

/-- Total-variable soundness: every variable with `defVar v = true` is non-`initCell` and evaluates
to some `.int z`. -/
def DefTotalInt (envV : Var → Option (Val 𝕜)) (defVar : Var → Bool) : Prop :=
  ∀ v, defVar v = true → (∀ a w, v ≠ .initCell a w) ∧ ∃ z : ℤ, envV v = some (.int z)

theorem DefTotalInt.toDefIntSound {envV : Var → Option (Val 𝕜)} {defVar : Var → Bool}
    (h : DefTotalInt envV defVar) : DefIntSound envV defVar := by
  intro v hv
  obtain ⟨hni, z, hz⟩ := h v hv
  exact ⟨hni, fun u hu => by rw [hz, Option.some.injEq] at hu; exact ⟨z, hu.symm⟩⟩

/-- Universal integer totality theorem. -/
theorem evalVal_isInt_of_totalInt {envV : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar) :
    ∀ {x : SymTerm}, isTotalInt defVar x = true → ∃ z : ℤ, x.evalVal envV M₀ = some (.int z)
  | .const z, _ => ⟨z, rfl⟩
  | .var v, h => (hvar v h).2
  | .unknown, h => by simp [isTotalInt] at h
  | .app1 f a, h => by
    simp only [isTotalInt, Bool.and_eq_true] at h
    obtain ⟨za, ha⟩ := evalVal_isInt_of_totalInt M₀ hvar h.2
    obtain ⟨r, hr⟩ := fn1_evalVal_isInt_of_total M₀ h.1 za
    exact ⟨r, by simp [SymTerm.evalVal, ha, hr]⟩
  | .app2 f a b, h => by
    simp only [isTotalInt, Bool.and_eq_true] at h
    obtain ⟨za, ha⟩ := evalVal_isInt_of_totalInt M₀ hvar h.1.2
    obtain ⟨zb, hb⟩ := evalVal_isInt_of_totalInt M₀ hvar h.2
    obtain ⟨r, hr⟩ := fn2_evalVal_isInt_of_total envV M₀ h.1.1 za zb
    exact ⟨r, by simp [SymTerm.evalVal, ha, hb, hr]⟩
  | .app3 f a b c, h => by
    simp only [isTotalInt, Bool.and_eq_true] at h
    obtain ⟨za, ha⟩ := evalVal_isInt_of_totalInt M₀ hvar h.1.1.2
    obtain ⟨zb, hb⟩ := evalVal_isInt_of_totalInt M₀ hvar h.1.2
    obtain ⟨zc, hc⟩ := evalVal_isInt_of_totalInt M₀ hvar h.2
    cases f with
    | selp =>
      by_cases h1 : za = 1
      · exact ⟨zb, by simp [SymTerm.evalVal, ha, h1, hb]⟩
      · exact ⟨zc, by simp [SymTerm.evalVal, ha, h1, hc]⟩
    | bfe _ | madLo _ | madWide _ | prmt =>
      obtain ⟨r, hr⟩ := fn3_evalVal_isInt_of_total (𝕜 := 𝕜) h.1.1.1 (by simp) za zb zc
      exact ⟨r, by simp [SymTerm.evalVal, ha, hb, hc, hr]⟩
    | _ => simp [fn3IsTotalInt] at h

/-- Universal predicate totality theorem. -/
theorem evalVal_isBool_of_totalPred {envV : Var → Option (Val 𝕜)} (M₀ : Mem 𝕜)
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar) :
    ∀ {x : SymTerm}, isTotalPred defVar x = true →
      ∃ b : Bool, x.evalVal envV M₀ = some (.int (if b then 1 else 0)) := by
  intro x
  induction x with
  | const z =>
    intro h
    by_cases h0 : z = 0
    · subst h0; exact ⟨false, rfl⟩
    · by_cases h1 : z = 1
      · subst h1; exact ⟨true, rfl⟩
      · cases z with
        | ofNat n =>
          cases n with
          | zero => exact absurd rfl h0
          | succ m =>
            cases m with
            | zero => exact absurd rfl h1
            | succ _ => unfold isTotalPred at h; cases h
        | negSucc _ => unfold isTotalPred at h; cases h
  | var _ | unknown => intro h; simp [isTotalPred] at h
  | app1 f a iha =>
    intro h
    cases f with
    | pnot =>
      obtain ⟨b, hb⟩ := iha h
      refine ⟨!b, ?_⟩
      cases b <;> simp [SymTerm.evalVal, hb, Fn1.evalVal, Fn1.isData, Fn1.eval]
    | _ => simp [isTotalPred] at h
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | pbin op =>
      simp only [isTotalPred, Bool.and_eq_true] at h
      obtain ⟨ba, ha⟩ := iha h.1
      obtain ⟨bb, hb⟩ := ihb h.2
      refine ⟨match op with | .and => ba && bb | .or => ba || bb | .xor => ba != bb, ?_⟩
      cases op <;> cases ba <;> cases bb <;>
        simp [SymTerm.evalVal, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval]
    | setp cmp t =>
      simp only [isTotalPred, Bool.and_eq_true] at h
      obtain ⟨za, ha⟩ := evalVal_isInt_of_totalInt M₀ hvar h.1.2
      obtain ⟨zb, hb⟩ := evalVal_isInt_of_totalInt M₀ hvar h.2
      refine ⟨cmp.eval (t.read za) (t.read zb), ?_⟩
      cases ht : t.basic <;> simp [SymTerm.evalVal, ha, hb, Fn2.evalVal, Fn2.isData, Fn2.eval, ITy.read, ht]
    | _ => simp [isTotalPred] at h
  | app3 f c a b _ iha ihb =>
    intro h
    cases f with
    | selp =>
      simp only [isTotalPred, Bool.and_eq_true] at h
      obtain ⟨zc, hc⟩ := evalVal_isInt_of_totalInt M₀ hvar h.1.1
      obtain ⟨ba, ha⟩ := iha h.1.2
      obtain ⟨bb, hb⟩ := ihb h.2
      by_cases h1 : zc = 1
      · exact ⟨ba, by simp [SymTerm.evalVal, hc, h1, ha]⟩
      · exact ⟨bb, by simp [SymTerm.evalVal, hc, h1, hb]⟩
    | _ => simp [isTotalPred] at h

/-- Any `isIntOnly` term has `dataRoot = false`. -/
theorem dataRoot_false_of_isIntOnly {defInt : Var → Bool} :
    ∀ {x : SymTerm}, isIntOnly defInt x = true → x.dataRoot = false
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, _ => rfl
  | .app1 f _, h => by
    simp only [isIntOnly, Bool.and_eq_true] at h
    cases f <;> simp_all [fn1IsIntOnly, SymTerm.dataRoot, Fn1.isData]
  | .app2 f _ _, h => by
    simp only [isIntOnly, Bool.and_eq_true] at h
    cases f <;> simp_all [fn2IsIntOnly, SymTerm.dataRoot, Fn2.isData]
  | .app3 f _ a b, h => by
    simp only [isIntOnly, Bool.and_eq_true] at h
    cases f with
    | selp =>
      simp only [SymTerm.dataRoot, dataRoot_false_of_isIntOnly h.1.2,
        dataRoot_false_of_isIntOnly h.2, Bool.and_self]
    | bfe _ | madLo _ | madWide _ | prmt => simp [SymTerm.dataRoot, Fn3.isData]
    | _ => simp [fn3IsIntOnly] at h

/-- Whether a `Val 𝕜` contains no floating-point `.num` leaf (an `.int` or recursive `.pair` of ints). -/
def valNoNum : Val 𝕜 → Bool
  | .int _ => true
  | .num _ _ => false
  | .pair lo hi => valNoNum lo && valNoNum hi

theorem valAgree_noNum_of_int {w : Width} {u v : Val 𝕜} (ha : Val.Agree w u v) :
    ∀ {z : ℤ}, u = .int z → valNoNum v = true := by
  induction ha with
  | refl _ _ => intro z h; subst h; rfl
  | intPair _ _ _ _ _ _ _ ihl ihh =>
    intro _ _
    simp [valNoNum, ihl rfl, ihh rfl]

/-- For any `valNoNum` value fitting `w` with `v.bits? w = some z`, `Val.Agree w (.int z) v` holds! -/
theorem valAgree_of_bits_noNum :
    ∀ {w : Width} {v : Val 𝕜} {z : ℤ},
      valNoNum v = true → v.bits? w = some z → v.Fits w → Val.Agree w (.int z) v
  | w, .int r, z, _, hb, _ => by
    simp only [Val.bits?, Option.some.injEq] at hb
    subst hb; exact .refl w (.int r)
  | _, .num _ _, _, hnn, _, _ => by simp [valNoNum] at hnn
  | w, .pair lo hi, z, hnn, hb, hf => by
    simp only [valNoNum, Bool.and_eq_true] at hnn
    obtain ⟨h0, hh0, hlo_f, hhi_f⟩ := hf
    obtain ⟨h1, a, b, hh1, hba, hbb, rfl⟩ := Val.bits_pair hb
    rw [hh0, Option.some.injEq] at hh1; subst hh1
    have ra := hlo_f.bits_lt hba
    have rb := hhi_f.bits_lt hbb
    rw [Int.emod_eq_of_lt ra.1 ra.2, Int.emod_eq_of_lt rb.1 rb.2]
    exact .intPair w h0 hh0
      (valAgree_of_bits_noNum hnn.1 hba hlo_f)
      (valAgree_of_bits_noNum hnn.2 hbb hhi_f) ra rb

theorem valNoNum_half {v c : Val 𝕜} {h : Width} {hi : Bool}
    (hnn : valNoNum v = true) (hc : v.half h hi = some c) : valNoNum c = true := by
  cases v with
  | int z => simp only [Val.half, Option.some.injEq] at hc; subst hc; rfl
  | num _ _ => simp [valNoNum] at hnn
  | pair lo hi' =>
    simp only [valNoNum, Bool.and_eq_true] at hnn
    cases hi <;> simp only [Val.half, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc <;>
      subst hc <;> [exact hnn.1; exact hnn.2]

theorem valNoNum_chop {sw st : Width} {v c : Val 𝕜}
    (hnn : valNoNum v = true) (hc : Val.chop sw st v = some c) : valNoNum c = true := by
  have hfold : ∀ (hs : List Width) (u y : Val 𝕜),
      valNoNum u = true → hs.foldlM (fun x h => x.half h false) u = some y → valNoNum y = true := by
    intro hs
    induction hs with
    | nil => intro u y hu hy; simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hy; subst hy; exact hu
    | cons h rest ih =>
      intro u y hu hy
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hy
      obtain ⟨u', hu', hy⟩ := hy
      exact ih u' y (valNoNum_half hu hu') hy
  unfold Val.chop at hc
  cases hf : (sw.halves.filter (st.bits ≤ ·.bits)).foldlM (fun x h => x.half h false) v with
  | some y =>
    rw [hf] at hc; simp only [Option.orElse_eq_orElse, Option.orElse_some, Option.some.injEq] at hc; subst hc
    exact hfold _ v y hnn hf
  | none =>
    rw [hf] at hc; simp only [Option.orElse_eq_orElse, Option.orElse_none, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, rfl⟩ := hc; rfl

theorem valNoNum_orHalves {w : Width} {u v r : Val 𝕜}
    (hu : valNoNum u = true) (hv : valNoNum v = true) (hr : orHalves w u v = some r) :
    valNoNum r = true := by
  rw [orHalves_eq] at hr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨h, _, lo, ⟨ul, hul, vl, hvl, hlo⟩, hi, ⟨uh, huh, vh, hvh, hhi⟩, hres⟩ := hr
  have horHalf : ∀ {a b c : Val 𝕜}, valNoNum a = true → valNoNum b = true → orHalf h a b = some c → valNoNum c = true := by
    intro a b c ha hb hc
    unfold orHalf at hc
    split_ifs at hc with h1 h2
    · simp only [Option.pure_def, Option.some.injEq] at hc; subst hc; exact ha
    · simp only [Option.pure_def, Option.some.injEq] at hc; subst hc; exact hb
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
      obtain ⟨_, _, _, _, rfl⟩ := hc; rfl
  have hlo' := horHalf (valNoNum_half hu hul) (valNoNum_half hv hvl) hlo
  have hhi' := horHalf (valNoNum_half hu huh) (valNoNum_half hv hvh) hhi
  cases lo <;> cases hi <;> simp only [Option.pure_def, Option.some.injEq] at hres <;>
    subst hres <;> simp_all [valNoNum]

/-- Direct value-level reading from integer `Reads` on any `isIntOnly` term. -/
theorem readsValDirect_of_reads_intOnly {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {τ : Ty} {x : SymTerm} {v : τ.Holds 𝕜}
    (hint : isIntOnly defInt x = true)
    (hr : Reads (envIntOf envV) τ x v)
    (hnn : match τ, v with | .pred, _ => True | .bits _, v => valNoNum v = true) :
    ReadsValDirect envV M₀ τ x v := by
  cases τ with
  | pred =>
    intro u hu
    obtain ⟨z, rfl, hze⟩ := evalVal_eq_eval_of_isIntOnly hvar hint hu
    rw [hr z hze]
  | bits w =>
    intro u hu
    obtain ⟨z, rfl, hze⟩ := evalVal_eq_eval_of_isIntOnly hvar hint hu
    obtain ⟨hb, hf⟩ := hr z hze
    exact ⟨valAgree_of_bits_noNum hnn hb hf, hf.bits_lt hb⟩

/-- `SymTerm.mk1 (.lo p)` and `SymTerm.mk1 (.hi p)` preserve `isIntOnly`. -/
theorem isIntOnly_mk1_half {defInt : Var → Bool} {f : Fn1}
    (hf : (∃ p, f = .lo p) ∨ (∃ p, f = .hi p)) :
    ∀ {x : SymTerm}, isIntOnly defInt x = true → isIntOnly defInt (SymTerm.mk1 f x) = true := by
  have hfn : fn1IsIntOnly f = true := by rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hnd : f.isData = false := by rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  intro x hx
  cases x with
  | const z =>
    simp only [SymTerm.mk1]
    cases f.eval z <;> simp [isIntOnly, hnd, Fn1.uninterpreted]
    rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  | unknown => rfl
  | var v => simp_all [SymTerm.mk1, isIntOnly]
  | app1 g a =>
    simp only [isIntOnly, Bool.and_eq_true] at hx
    have hnt : ∀ g', SymTerm.truncOfZext f g' = false := by
      intro g'; rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    cases g with
    | iun _ _ | popc _ | cvt _ _ _ _ _ | lo _ | hi _ | pnot =>
      simp [SymTerm.mk1, hnt, isIntOnly, hfn, hx.1, hx.2]
    | _ => simp [fn1IsIntOnly] at hx
  | app2 g a b =>
    simp only [isIntOnly, Bool.and_eq_true] at hx
    cases g with
    | pack q =>
      simp only [SymTerm.mk1, SymTerm.halfOfPack]
      rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · dsimp only
        split_ifs <;> simp [isIntOnly, fn1IsIntOnly, fn2IsIntOnly, hx.1.2, hx.2]
      · dsimp only
        split_ifs <;> simp [isIntOnly, fn1IsIntOnly, fn2IsIntOnly, hx.1.2, hx.2]
    | ibin op t =>
      cases op with
      | or =>
        simp only [SymTerm.mk1, SymTerm.halfOfOr]
        have hpairNone : SymTerm.pairOfOr a b = none := by
          have hz : ∀ y : SymTerm, isIntOnly defInt y = true → SymTerm.zextOf? y = none := by
            intro y hy; cases y with
            | app1 g' _ => cases g' <;> simp_all [isIntOnly, fn1IsIntOnly, SymTerm.zextOf?]
            | _ => rfl
          have hs : ∀ y : SymTerm, isIntOnly defInt y = true → SymTerm.shiftedOf? y = none := by
            intro y hy; cases y with
            | app2 g' y1 y2 =>
              cases g' with
              | shl t' =>
                simp only [isIntOnly, Bool.and_eq_true] at hy
                cases t' with
                | mk bt w =>
                  cases w with
                  | w64 =>
                    cases y2 with
                    | const z =>
                      by_cases hz32 : z = 32
                      · subst hz32; simp [SymTerm.shiftedOf?, hz y1 hy.1.2]
                      · unfold SymTerm.shiftedOf?; simp [hz32]
                    | _ => rfl
                  | w8 | w16 | w32 | w128 => rfl
              | _ => rfl
            | _ => rfl
          simp [SymTerm.pairOfOr, hz a hx.1.2, hs b hx.2, hs a hx.1.2, hz b hx.2]
        rw [hpairNone]
        rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [isIntOnly, fn1IsIntOnly, fn2IsIntOnly, hx.1.2, hx.2]
      | _ => simp [SymTerm.mk1, isIntOnly, hfn, fn2IsIntOnly, hx.1.2, hx.2]
    | shl _ | shr _ | mulWide _ | setp _ _ | pbin _ | addx2 _ =>
      simp [SymTerm.mk1, isIntOnly, hfn, fn2IsIntOnly, hx.1.2, hx.2]
    | _ => simp [fn2IsIntOnly] at hx
  | app3 g a b c =>
    simp only [isIntOnly, Bool.and_eq_true] at hx
    cases g with
    | bfe _ | madLo _ | madWide _ | selp | prmt =>
      simp [SymTerm.mk1, isIntOnly, hfn, fn3IsIntOnly, hx.1.1.2, hx.1.2, hx.2]
    | _ => simp [fn3IsIntOnly] at hx

/-- `SymTerm.mk1 trunc16Fn x` does not rewrite any `isIntOnly` term `x ≠ .unknown`. -/
theorem mk1_trunc16_of_isIntOnly {defInt : Var → Bool} :
    ∀ {x : SymTerm}, isIntOnly defInt x = true →
      (x = .unknown ∧ SymTerm.mk1 trunc16Fn x = .unknown) ∨
      SymTerm.mk1 trunc16Fn x = .app1 trunc16Fn x := by
  intro x hx
  cases x with
  | unknown => exact Or.inl ⟨rfl, rfl⟩
  | const z => exact Or.inr (by simp [SymTerm.mk1, trunc16Fn, Fn1.eval, Fn1.isData])
  | var _ => exact Or.inr rfl
  | app1 g a =>
    simp only [isIntOnly, Bool.and_eq_true] at hx
    cases g <;> simp_all [fn1IsIntOnly, SymTerm.mk1, SymTerm.truncOfZext, trunc16Fn]
  | app2 g a b =>
    simp only [isIntOnly, Bool.and_eq_true] at hx
    cases g with
    | pack _ => exact Or.inr (by simp [SymTerm.mk1, SymTerm.halfOfPack, trunc16Fn])
    | ibin op _ => cases op <;> exact Or.inr (by simp [SymTerm.mk1, SymTerm.halfOfOr, trunc16Fn])
    | shl _ | shr _ | mulWide _ | setp _ _ | pbin _ | addx2 _ => exact Or.inr rfl
    | _ => simp [fn2IsIntOnly] at hx
  | app3 g a b c =>
    simp only [isIntOnly, Bool.and_eq_true] at hx
    cases g with
    | bfe _ | madLo _ | madWide _ | selp | prmt => exact Or.inr rfl
    | _ => simp [fn3IsIntOnly] at hx

private theorem reads_mk1_half {env : Var → Option ℤ} {p : PackTy} {x : SymTerm} {v c : Val 𝕜}
    (hr : Reads env (.bits p.whole) x v) (hi : Bool) (hc : v.half p.part hi = some c) :
    Reads env (.bits p.part) (SymTerm.mk1 (if hi then .hi p else .lo p) x) c := by
  intro z hz
  rw [SymTerm.eval_mk1] at hz
  obtain ⟨zx, hzx, hfz⟩ := SymRegs.eval_app1_some hz (by intro _ h; cases hi <;> cases h)
  obtain ⟨hb, hf⟩ := hr zx hzx
  obtain ⟨hbc, hfc⟩ := Val.half_reads p.whole_half hb hf hc
  cases hi <;> simp_all [Fn1.eval]

private theorem readsValDirect_trunc16_of_isIntOnly {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {x : SymTerm} {v c : Val 𝕜} (hint : isIntOnly defInt x = true)
    (hdir : ReadsValDirect envV M₀ (.bits .w32) x v) (hc : Val.chop .w32 .w16 v = some c) :
    ReadsValDirect envV M₀ (.bits .w16) (SymTerm.mk1 trunc16Fn x) c := by
  rcases mk1_trunc16_of_isIntOnly hint with ⟨_, hmk⟩ | hmk
  · rw [hmk]; intro u hu; simp [SymTerm.evalVal] at hu
  · rw [hmk]
    intro u hu
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨ux, hux, hf⟩ := hu
    obtain ⟨hag, hfit⟩ := hdir ux hux
    have hrun : Fn1.evalVal M₀ trunc16Fn ux =
        Scratch.run (.cvt none {} (.int false .w16) (.int false .w32) .w16 .w32 ⟨0⟩ (Scratch.r 1))
          (.bits .w16) 0 [ux] := by
      cases ux <;> rfl
    rw [hrun] at hf
    obtain ⟨z, rfl, _⟩ := evalVal_eq_eval_of_isIntOnly hvar hint hux
    have hrunz : Scratch.run
        (.cvt none {} (.int false .w16) (.int false .w32) .w16 .w32 ⟨0⟩ (Scratch.r 1))
        (.bits .w16) 0 [Val.int (𝕜 := 𝕜) z] = some (.int (z % 2 ^ Width.w16.bits)) := by
      simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, RegFile.get,
        Val.chop_self, withSome, CTy.width, CTy.ity, Val.bits?, ITy.widen, Thread.next, Thread.set,
        RegFile.set, PtxSem.Semantics.upd]
    rw [hrunz, Option.some.injEq] at hf
    subst hf
    have hch := hag.chop_agree_of_le (sw := .w32) (st := .w16) (by decide) hfit
    rw [hc] at hch
    have hchU : Val.chop (𝕜 := 𝕜) .w32 .w16 (.int z) = some (.int (z % 2 ^ Width.w16.bits)) := by
      simp [Val.chop, Width.halves, Width.bits, Val.half]
    rw [hchU] at hch
    exact hch

/-- Type-indexed `valNoNum` predicate (`True` on `.pred`, `valNoNum v = true` on `.bits w`). -/
def valNoNumTy : ∀ (τ : Ty), τ.Holds 𝕜 → Prop
  | .pred, _ => True
  | .bits _, v => valNoNum v = true

private theorem readsValBits64_of_reads_intOnly {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {x : SymTerm} {v : Val 𝕜}
    (hint : isIntOnly defInt x = true)
    (hr : Reads (envIntOf envV) (.bits .w64) x v)
    (hnn : valNoNum v = true) :
    ReadsValBits64 envV M₀ x v := by
  have hdir : ReadsValDirect envV M₀ (.bits .w64) x v :=
    readsValDirect_of_reads_intOnly hvar hint hr hnn
  refine ⟨hdir, ?_, ?_⟩
  · intro c hc
    have hintLo := isIntOnly_mk1_half (Or.inl ⟨.b64, rfl⟩) hint
    have hrLo := reads_mk1_half (p := .b64) hr false hc
    have hnnLo := valNoNum_half hnn hc
    have hdirLo : ReadsValDirect envV M₀ (.bits .w32) _ c :=
      readsValDirect_of_reads_intOnly hvar hintLo hrLo hnnLo
    refine ⟨hdirLo, ?_, ?_, ?_⟩
    · intro c' hc'
      exact readsValDirect_of_reads_intOnly hvar
        (isIntOnly_mk1_half (Or.inl ⟨.b32, rfl⟩) hintLo)
        (reads_mk1_half (p := .b32) hrLo false hc')
        (valNoNum_half hnnLo hc')
    · intro c' hc'
      exact readsValDirect_of_reads_intOnly hvar
        (isIntOnly_mk1_half (Or.inr ⟨.b32, rfl⟩) hintLo)
        (reads_mk1_half (p := .b32) hrLo true hc')
        (valNoNum_half hnnLo hc')
    · intro c' hc'
      exact readsValDirect_trunc16_of_isIntOnly hvar hintLo hdirLo hc'
  · intro c hc
    have hintHi := isIntOnly_mk1_half (Or.inr ⟨.b64, rfl⟩) hint
    have hrHi := reads_mk1_half (p := .b64) hr true hc
    have hnnHi := valNoNum_half hnn hc
    have hdirHi : ReadsValDirect envV M₀ (.bits .w32) _ c :=
      readsValDirect_of_reads_intOnly hvar hintHi hrHi hnnHi
    refine ⟨hdirHi, ?_, ?_, ?_⟩
    · intro c' hc'
      exact readsValDirect_of_reads_intOnly hvar
        (isIntOnly_mk1_half (Or.inl ⟨.b32, rfl⟩) hintHi)
        (reads_mk1_half (p := .b32) hrHi false hc')
        (valNoNum_half hnnHi hc')
    · intro c' hc'
      exact readsValDirect_of_reads_intOnly hvar
        (isIntOnly_mk1_half (Or.inr ⟨.b32, rfl⟩) hintHi)
        (reads_mk1_half (p := .b32) hrHi true hc')
        (valNoNum_half hnnHi hc')
    · intro c' hc'
      exact readsValDirect_trunc16_of_isIntOnly hvar hintHi hdirHi hc'

/-- **Universal Lifting Theorem (`Reads → ReadsVal`)**: any integer-only symbolic term `x` that
satisfies `StepSound.Reads (envIntOf envV) τ x v` (with `valNoNum v = true` for bit registers)
automatically satisfies full value-level `StepSoundVal.ReadsVal envV M₀ τ x v`! -/
theorem readsVal_of_reads_intOnly {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {τ : Ty} {x : SymTerm} {v : τ.Holds 𝕜}
    (hint : isIntOnly defInt x = true)
    (hr : Reads (envIntOf envV) τ x v)
    (hnn : valNoNumTy τ v) :
    ReadsVal envV M₀ τ x v := by
  cases τ with
  | pred => exact readsValDirect_of_reads_intOnly hvar hint hr trivial
  | bits w =>
    cases w with
    | w8 | w16 => exact readsValDirect_of_reads_intOnly hvar hint hr hnn
    | w32 =>
      have hdir : ReadsValDirect envV M₀ (.bits .w32) x v :=
        readsValDirect_of_reads_intOnly hvar hint hr hnn
      refine ⟨hdir, ?_, ?_, ?_⟩
      · intro c hc
        exact readsValDirect_of_reads_intOnly hvar
          (isIntOnly_mk1_half (Or.inl ⟨.b32, rfl⟩) hint)
          (reads_mk1_half (p := .b32) hr false hc)
          (valNoNum_half hnn hc)
      · intro c hc
        exact readsValDirect_of_reads_intOnly hvar
          (isIntOnly_mk1_half (Or.inr ⟨.b32, rfl⟩) hint)
          (reads_mk1_half (p := .b32) hr true hc)
          (valNoNum_half hnn hc)
      · intro c hc
        exact readsValDirect_trunc16_of_isIntOnly hvar hint hdir hc
    | w64 => exact readsValBits64_of_reads_intOnly hvar hint hr hnn
    | w128 =>
      have hdir : ReadsValDirect envV M₀ (.bits .w128) x v :=
        readsValDirect_of_reads_intOnly hvar hint hr hnn
      refine ⟨hdir, ?_, ?_⟩
      · intro c hc
        exact readsValBits64_of_reads_intOnly hvar
          (isIntOnly_mk1_half (Or.inl ⟨.b128, rfl⟩) hint)
          (reads_mk1_half (p := .b128) hr false hc)
          (valNoNum_half hnn hc)
      · intro c hc
        exact readsValBits64_of_reads_intOnly hvar
          (isIntOnly_mk1_half (Or.inr ⟨.b128, rfl⟩) hint)
          (reads_mk1_half (p := .b128) hr true hc)
          (valNoNum_half hnn hc)

/-- An undefined variable reads vacuously as any value in any register class. -/
theorem readsVal_of_var_none {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {v : Var} (hnone : envV v = none) (τ : Ty) (val : τ.Holds 𝕜) :
    ReadsVal envV M₀ τ (.var v) val := by
  cases τ with
  | pred => intro u hu; simp [SymTerm.evalVal, hnone] at hu
  | bits w =>
    apply readsValBits_of_app1_eq
    · intro u hu; simp [SymTerm.evalVal, hnone] at hu
    · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
    · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩
    · intro _; exact ⟨by simp [SymTerm.mk1], by simp [SymTerm.mk1]⟩

/-- Initial symbolic registers `{ map := {}, base := .const 0 }` for any non-clustered launch
(`L.cluster = ⟨1, 1, 1⟩`). -/
def initSymRegs0 : SymRegs := { map := {}, base := .const 0 }

theorem initSymRegs0_init_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    (hinitNone : ∀ c k, envV (.initReg c k) = none)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (rf : RegFile 𝕜) :
    initSymRegs0.DescribesVal envV M₀ rf ∧
    initSymRegs0.BaseReadsVal envV M₀ { pc := 0, regs := rf, status := .running, sharedBase := L.sharedBase tid } := by
  have hcl : L.clustered = false := by simp [Launch.clustered, hcluster, Dim3.size]
  have hsb : L.sharedBase tid = 0 := by simp [Launch.sharedBase, hcl]
  refine ⟨fun τ k => ?_, ?_, by rw [hsb]; norm_num [Width.bits], fun w hw => by simp [initSymRegs0, SymTerm.intWidth?] at hw⟩
  · simpa [initSymRegs0, SymRegs.get] using readsVal_of_var_none (hinitNone (tyCode τ) k) τ (rf.get ⟨k⟩)
  · rw [hsb]
    exact readsVal_const_int envV M₀ .w32 0 ⟨le_refl 0, by decide⟩

end IntBridge

/-! ## 2. Simple Guarded Choice (`mkSelpSimple`), `mergeSimple`, `stepGuardedSimple`, and Loads -/

section CoreHelpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Fast-path-free conditional choice: collapses `.const 1` / `.const 0` and identical branches,
otherwise builds `.app3 .selp c a b` with zero `fastDivOf?`/`fastRemOf?` side conditions. -/
def mkSelpSimple (c a b : SymTerm) : SymTerm :=
  match c with
  | .const 1 => a
  | .const 0 => b
  | _ => if a == b then a else .app3 .selp c a b

theorem readsVal_mkSelpSimple {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {τ : Ty}
    {c a b : SymTerm} {p : Bool} {u v : τ.Holds 𝕜}
    (hc : ReadsVal envV M₀ .pred c p)
    (ha : p = true → ReadsVal envV M₀ τ a u)
    (hb : p = false → ReadsVal envV M₀ τ b v) :
    ReadsVal envV M₀ τ (mkSelpSimple c a b) (if p then u else v) := by
  have happ : ReadsVal envV M₀ τ (.app3 .selp c a b) (if p then u else v) := by
    cases τ with
    | pred =>
      intro w hw
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hw
      obtain ⟨cv, hcv, hw⟩ := hw
      have hce := hc cv hcv
      subst hce
      cases p with
      | true => simp only [↓reduceIte] at hw ⊢; exact ha rfl w hw
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hw ⊢; exact hb rfl w hw
    | bits w =>
      apply readsValBits_of_app1_eq
      · intro x hx
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
        obtain ⟨cv, hcv, hx⟩ := hx
        have hce := hc cv hcv
        subst hce
        cases p with
        | true => simp only [↓reduceIte] at hx ⊢; exact (ha rfl).direct x hx
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Val.int.injEq, zero_ne_one] at hx ⊢; exact (hb rfl).direct x hx
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · intro _; exact ⟨rfl, rfl⟩
      · intro _; exact ⟨rfl, rfl⟩
  unfold mkSelpSimple
  split
  · have h1 := hc (.int 1) rfl
    cases p
    · simp at h1
    · simpa using ha rfl
  · have h0 := hc (.int 0) rfl
    cases p
    · simpa using hb rfl
    · simp at h0
  · split
    · rename_i heq
      have hab : a = b := eq_of_beq heq
      subst hab
      cases p <;> simp_all
    · exact happ

/-- Fast-path-free branch merge using `mkSelpSimple` (zero `hfast` obligation). -/
def mergeSimple (c : SymTerm) (a b : SymRegs) : SymRegs :=
  let keys := (a.map.toList.map (·.1)) ++ (b.map.toList.map (·.1))
  { a with map := keys.foldl (init := {}) fun m k =>
      m.insert k (mkSelpSimple c (a.map.getD k (.var (.initReg k.1 k.2)))
                                 (b.map.getD k (.var (.initReg k.1 k.2)))) }

theorem base_mergeSimple (c : SymTerm) (a b : SymRegs) : (mergeSimple c a b).base = a.base := rfl

private theorem getD_foldl_insert {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (ks : List α) (f : α → β) (m : Std.HashMap α β) (k : α) (d : β) :
    (ks.foldl (fun m k => m.insert k (f k)) m).getD k d = if k ∈ ks then f k else m.getD k d := by
  induction ks generalizing m with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons, ih]
    by_cases h : k ∈ rest
    · simp [h]
    · by_cases hka : k = a
      · subst hka; simp [h]
      · have hne : a ≠ k := Ne.symm hka
        simp [h, hka, hne, Std.HashMap.getD_insert]

theorem describesVal_mergeSimple {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c : SymTerm} {p : Bool}
    {a b : SymRegs} {rf : RegFile 𝕜}
    (hc : ReadsVal envV M₀ .pred c p)
    (ha : p = true → a.DescribesVal envV M₀ rf)
    (hb : p = false → b.DescribesVal envV M₀ rf) :
    (mergeSimple c a b).DescribesVal envV M₀ rf := by
  intro τ k
  simp only [mergeSimple, SymRegs.get]
  rw [getD_foldl_insert]
  split
  · exact cast (by cases p <;> rfl) (readsVal_mkSelpSimple (u := rf.get ⟨k⟩) (v := rf.get ⟨k⟩) hc
      (fun h => ha h τ k) (fun h => hb h τ k))
  · rename_i hk
    simp only [Std.HashMap.getD_empty]
    simp only [Std.HashMap.map_fst_toList_eq_keys, List.mem_append, Std.HashMap.mem_keys, not_or] at hk
    cases p with
    | false => simpa only [SymRegs.get, Std.HashMap.getD_eq_fallback hk.2] using hb rfl τ k
    | true => simpa only [SymRegs.get, Std.HashMap.getD_eq_fallback hk.1] using ha rfl τ k

/-- Fast-path-free guarded step: bypasses HashMap updates when `gt = .const 1`, otherwise wraps
each destination register with `mkSelpSimple`. -/
def stepGuardedSimple (gt : SymTerm) (r rStep : SymRegs) (dsts : List (Ty × Nat)) : SymRegs :=
  if gt == .const 1 then rStep
  else dsts.foldl (fun acc (τ, k) => acc.set τ k (mkSelpSimple gt (rStep.get τ k) (r.get τ k))) r

theorem base_stepGuardedSimple {gt : SymTerm} {r rStep : SymRegs} {dsts : List (Ty × Nat)}
    (hb : rStep.base = r.base) :
    (stepGuardedSimple gt r rStep dsts).base = r.base := by
  unfold stepGuardedSimple
  split_ifs
  · exact hb
  · exact SymRegs.base_foldl_set dsts (fun (τ, k) => (τ, k, mkSelpSimple gt (rStep.get τ k) (r.get τ k))) r

theorem stepGuardedSimple_sound_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r rStep : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {gi : GInstr} {gt : SymTerm}
    (hgt : ReadsVal envV M₀ .pred gt (gi.guard.all (·.holds th.regs)))
    (hr : r.DescribesVal envV M₀ th.regs)
    (hstep : gi.guard.all (·.holds th.regs) = true →
      ∀ th'', exec L tid gi.instr th sh = .next th'' sh' →
      rStep.DescribesVal envV M₀ th''.regs)
    (h : execG L tid gi th sh = .next th' sh') :
    (stepGuardedSimple gt r rStep gi.instr.dsts).DescribesVal envV M₀ th'.regs := by
  unfold stepGuardedSimple
  split_ifs with h1
  · have hgt1 : gt = .const 1 := eq_of_beq h1
    subst hgt1
    have hp : gi.guard.all (·.holds th.regs) = true := by
      have h1' := hgt (.int 1) rfl
      cases hb : gi.guard.all (·.holds th.regs) <;> simp_all
    rcases execG_next_full h with ⟨_, th'', he, hregs⟩ | ⟨hf, _, _⟩
    · rw [hregs]; exact hstep hp th'' he
    · simp [hp] at hf
  · intro τ k
    rw [SymRegs.get_setAll gi.instr.dsts (fun τ k => mkSelpSimple gt (rStep.get τ k) (r.get τ k))]
    rcases execG_next_full h with ⟨hp, th'', he, hregs⟩ | ⟨hp, hregs, _⟩
    · split
      · have hnew := hstep hp th'' he τ k
        have hsel := readsVal_mkSelpSimple (a := rStep.get τ k) (b := r.get τ k)
          (u := th''.regs.get ⟨k⟩) (v := th.regs.get ⟨k⟩) hgt
          (fun _ => hnew) (fun h' => by simp [hp] at h')
        simpa [hp, hregs] using hsel
      · rename_i hk
        rw [hregs, exec_frame he ⟨k⟩ hk]
        exact hr τ k
    · split
      · have hsel := readsVal_mkSelpSimple (a := rStep.get τ k) (b := r.get τ k)
          (u := th.regs.get ⟨k⟩) (v := th.regs.get ⟨k⟩) hgt
          (fun h' => by simp [hp] at h') (fun _ => hr τ k)
        simpa [hp, hregs] using hsel
      · rw [hregs]; exact hr τ k

/-- Always-`initCell` symbolic term for a weak global load of element type `t` into a `w`-bit
register at address term `addr` (even when `addr` depends on `%tid`). -/
def globalInitCellTerm (t : ITy) (w : Width) (addr : SymTerm) : SymTerm :=
  let c := SymTerm.mk1 (.initCell t.width) addr
  if w = t.width then c else SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w) c

private theorem mk1_initCell_cases_val (w : Width) (x : SymTerm) :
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

theorem readsVal_globalInitCellTerm {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {w : Width} {A : SymTerm} {p : Nat} {v v' : Val 𝕜}
    (haddr : ∀ u, A.evalVal envV M₀ = some u → u = .int p)
    (hM0 : M₀.load p t.width = some v)
    (hfit : v.IntFits t.width)
    (hw : t.widen w v = some v') :
    ReadsVal envV M₀ (.bits w) (globalInitCellTerm t w A) v' := by
  unfold globalInitCellTerm
  rcases mk1_initCell_cases_val t.width A with ⟨_, hmk⟩ | ⟨_, hmk⟩
  · rw [hmk]
    by_cases hweq : w = t.width
    · simp only [hweq, ↓reduceIte]; exact ReadsVal.unknown envV M₀ (.bits w) v'
    · simp only [hweq, ↓reduceIte, SymTerm.mk1]; exact ReadsVal.unknown envV M₀ (.bits w) v'
  · rw [hmk]
    have hdir : ReadsValDirect envV M₀ (.bits t.width) (.app1 (.initCell t.width) A) v := by
      intro u hu
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, hua, hf⟩ := hu
      have := haddr ua hua
      subst this
      simp only [Fn1.evalVal, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hM0, Option.some.injEq] at hf
      subst hf
      exact ⟨.refl _ _, hfit⟩
    exact readsVal_widen_atomic (Or.inr ⟨t.width, A, rfl⟩) hdir hw

/-- Soundness of scalar weak global load `ld.global` with `globalInitCellTerm`. -/
theorem step_ld_global_initCell_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {d : Reg (.bits w)} {a : Address Space.global.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .global a = some p →
      ∀ u, (r.addr a).evalVal envV M₀ = some u → u = .int p)
    (hunmod : ∀ p : Nat, th.addrIn? .global a = some p → p % t.width.bytes = 0 →
      sh.global.load p t.width = M₀.load p t.width)
    (hfitM0 : ∀ p : Nat, th.addrIn? .global a = some p → p % t.width.bytes = 0 →
      ∀ v, M₀.load p t.width = some v → v.IntFits t.width)
    (h : exec L tid (.ld .global t w d a) th sh = .next th' sh') :
    (r.set (.bits w) d.idx (globalInitCellTerm t w (r.addr a))).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h
  cases ha : th.addrIn? .global a with
  | none => simp [ha] at h
  | some p =>
    simp only [ha, Launch.placeOf, withSome, Launch.spaceAt, Launch.read, reduceCtorEq,
      false_and, ↓reduceIte] at h
    by_cases hmod : p % t.width.bytes = 0
    · simp only [hmod, ne_eq, not_true_eq_false, ↓reduceIte] at h
      cases hld : sh.global.load p t.width with
      | none => simp [hld] at h
      | some v =>
        simp only [hld] at h
        obtain ⟨vw, hvw, h⟩ := withSome_next h
        cases h
        have hM0 : M₀.load p t.width = some v := (hunmod p ha hmod).symm.trans hld
        exact hr.set d (readsVal_globalInitCellTerm (haddr p ha) hM0 (hfitM0 p ha hmod v hM0) hvw)
    · simp [hmod] at h

/-- Soundness of scalar weak generic load `ld.generic` (non-param) with `globalInitCellTerm`. -/
theorem step_ld_generic_initCell_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {d : Reg (.bits w)} {a : Address Space.generic.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .generic a = some p →
      ∀ u, (r.addr a).evalVal envV M₀ = some u → u = .int p)
    (hglob : ∀ p : Nat, th.addrIn? .generic a = some p → p % t.width.bytes = 0 →
      L.spaceAt .generic p t.width.bytes = .global)
    (hunmod : ∀ p : Nat, th.addrIn? .generic a = some p → p % t.width.bytes = 0 →
      sh.global.load p t.width = M₀.load p t.width)
    (hfitM0 : ∀ p : Nat, th.addrIn? .generic a = some p → p % t.width.bytes = 0 →
      ∀ v, M₀.load p t.width = some v → v.IntFits t.width)
    (h : exec L tid (.ld .generic t w d a) th sh = .next th' sh') :
    (r.set (.bits w) d.idx (globalInitCellTerm t w (r.addr a))).DescribesVal envV M₀ th'.regs := by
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
        rw [hglob p ha hmod] at h
        simp only [Launch.read] at h
        cases hld : sh.global.load p t.width with
        | none => simp [hld] at h
        | some v =>
          simp only [hld] at h
          obtain ⟨vw, hvw, h⟩ := withSome_next h
          cases h
          have hM0 : M₀.load p t.width = some v := (hunmod p ha hmod).symm.trans hld
          exact hr.set d (readsVal_globalInitCellTerm (haddr p ha) hM0 (hfitM0 p ha hmod v hM0) hvw)
    · simp [hmod] at h

private theorem describesVal_foldl_regs {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {w : Width}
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
    apply describesVal_foldl_regs termOf ds vs (n + 1) _ _ (by simpa using hl)
    · intro j hj
      have h1 := hv (j + 1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h1
    · have h0 := hv 0 (by simp)
      simp only [Nat.add_zero] at h0
      exact hr.set d h0

/-- Soundness of vector weak global load `ldv.global` with `globalInitCellTerm`. -/
theorem step_ldv_global_initCell_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {ds : List (Reg (.bits w))} {a : Address Space.global.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .global a = some p → p % (ds.length * t.width.bytes) = 0 →
      ∀ j < ds.length, ∀ u, (vecCellTerm (r.addr a) t j).evalVal envV M₀ = some u →
        u = .int (p + j * t.width.bytes))
    (hunmod : ∀ p : Nat, th.addrIn? .global a = some p → p % (ds.length * t.width.bytes) = 0 →
      ∀ j < ds.length, sh.global.load (p + j * t.width.bytes) t.width = M₀.load (p + j * t.width.bytes) t.width)
    (hfitM0 : ∀ p : Nat, th.addrIn? .global a = some p → p % (ds.length * t.width.bytes) = 0 →
      ∀ j < ds.length, ∀ v, M₀.load (p + j * t.width.bytes) t.width = some v → v.IntFits t.width)
    (h : exec L tid (.ldv .global t w ds a) th sh = .next th' sh') :
    (ds.zipIdx.foldl (fun r' (d, j) => r'.set (.bits w) d.idx
        (globalInitCellTerm t w (vecCellTerm (r.addr a) t j))) r).DescribesVal envV M₀ th'.regs := by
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
        apply describesVal_foldl_regs (fun j => globalInitCellTerm t w (vecCellTerm (r.addr a) t j))
          ds vs' 0 r th (by omega)
        · intro j hj
          have h1 := hldi j (by simpa using hj)
          have h2 := hwdi j (by omega)
          simp only [List.getElem_range] at h1
          have hM0 : M₀.load (p + j * t.width.bytes) t.width = some (vs[j]'(by omega)) :=
            (hunmod p ha hmod j hj).symm.trans h1
          rw [Nat.zero_add]
          exact readsVal_globalInitCellTerm (haddr p ha hmod j hj) hM0 (hfitM0 p ha hmod j hj _ hM0) h2
        · exact hr
    · simp [hmod] at h

/-- Soundness of vector weak generic load `ldv.generic` (non-param) with `globalInitCellTerm`. -/
theorem step_ldv_generic_initCell_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {ds : List (Reg (.bits w))} {a : Address Space.generic.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .generic a = some p → p % (ds.length * t.width.bytes) = 0 →
      ∀ j < ds.length, ∀ u, (vecCellTerm (r.addr a) t j).evalVal envV M₀ = some u →
        u = .int (p + j * t.width.bytes))
    (hglob : ∀ p : Nat, th.addrIn? .generic a = some p → p % (ds.length * t.width.bytes) = 0 →
      L.spaceAt .generic p (ds.length * t.width.bytes) = .global)
    (hunmod : ∀ p : Nat, th.addrIn? .generic a = some p → p % (ds.length * t.width.bytes) = 0 →
      ∀ j < ds.length, sh.global.load (p + j * t.width.bytes) t.width = M₀.load (p + j * t.width.bytes) t.width)
    (hfitM0 : ∀ p : Nat, th.addrIn? .generic a = some p → p % (ds.length * t.width.bytes) = 0 →
      ∀ j < ds.length, ∀ v, M₀.load (p + j * t.width.bytes) t.width = some v → v.IntFits t.width)
    (h : exec L tid (.ldv .generic t w ds a) th sh = .next th' sh') :
    (ds.zipIdx.foldl (fun r' (d, j) => r'.set (.bits w) d.idx
        (globalInitCellTerm t w (vecCellTerm (r.addr a) t j))) r).DescribesVal envV M₀ th'.regs := by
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
        rw [hglob p ha hmod] at h
        simp only [Launch.read] at h
        cases hld : (List.range ds.length).mapM (fun i => sh.global.load (p + i * t.width.bytes) t.width) with
        | none => simp [hld] at h
        | some vs =>
          simp only [hld] at h
          obtain ⟨vs', hvs', h⟩ := withSome_next h
          cases h
          obtain ⟨hl, hldi⟩ := List.mapM_option_some hld
          obtain ⟨hl', hwdi⟩ := List.mapM_option_some hvs'
          simp only [List.length_range] at hl
          apply describesVal_foldl_regs (fun j => globalInitCellTerm t w (vecCellTerm (r.addr a) t j))
            ds vs' 0 r th (by omega)
          · intro j hj
            have h1 := hldi j (by simpa using hj)
            have h2 := hwdi j (by omega)
            simp only [List.getElem_range] at h1
            have hM0 : M₀.load (p + j * t.width.bytes) t.width = some (vs[j]'(by omega)) :=
              (hunmod p ha hmod j hj).symm.trans h1
            rw [Nat.zero_add]
            exact readsVal_globalInitCellTerm (haddr p ha hmod j hj) hM0 (hfitM0 p ha hmod j hj _ hM0) h2
          · exact hr
    · simp [hmod] at h

/-- Single-offset `readsVal_paramValue`: needs `paramVal` only at `(p₀ + part * t.width.bytes, t.width)`. -/
theorem readsVal_paramValue_at {L : Launch 𝕜} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {t : ITy} {w : Width} {A : SymTerm} {p₀ part : Nat} {v v' : Val 𝕜}
    (hA : ∀ p, A = .const p → p₀ = p.toNat)
    (hparam : ∀ c, A = .const c →
      ∀ u, envV (.param (c.toNat + part * t.width.bytes) t.width) = some u →
        L.param.load (c.toNat + part * t.width.bytes) t.width = some u ∧ u.IntFits t.width)
    (hv : L.param.load (p₀ + part * t.width.bytes) t.width = some v)
    (hw : t.widen w v = some v') :
    ReadsVal envV M₀ (.bits w) (SymRegs.paramValue t w A part) v' := by
  unfold SymRegs.paramValue
  cases A with
  | const c =>
    dsimp only
    have hp₀ := hA c rfl
    have hdir : ReadsValDirect envV M₀ (.bits t.width)
        (.var (.param (c.toNat + part * t.width.bytes) t.width)) v := by
      intro u hu
      simp only [SymTerm.evalVal] at hu
      obtain ⟨hld, hfit⟩ := hparam c rfl u hu
      rw [← hp₀, hv, Option.some.injEq] at hld
      subst hld
      exact ⟨.refl _ _, hfit⟩
    exact readsVal_widen_atomic (Or.inl ⟨_, rfl⟩) hdir hw
  | var _ | unknown | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
    exact ReadsVal.unknown envV M₀ (.bits w) v'

/-- Soundness of `ld.param` needing `paramVal` only at the loaded offset. -/
theorem step_ld_param_at_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {d : Reg (.bits w)} {a : Address Space.param.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .param a = some p → ∀ c, r.addr a = .const c → p = c.toNat)
    (hparam : ∀ c, r.addr a = .const c →
      ∀ u, envV (.param c.toNat t.width) = some u →
        L.param.load c.toNat t.width = some u ∧ u.IntFits t.width)
    (h : exec L tid (.ld .param t w d a) th sh = .next th' sh') :
    (r.set (.bits w) d.idx (SymRegs.paramValue t w (r.addr a) 0)).DescribesVal envV M₀ th'.regs := by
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
        exact hr.set d (readsVal_paramValue_at (part := 0) (haddr p ha)
          (by simpa using hparam) (by simpa using hld) hvw)
    · simp [hmod] at h

/-- Soundness of `ldv.param` needing `paramVal` only at the loaded offsets. -/
theorem step_ldv_param_at_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {w : Width} {ds : List (Reg (.bits w))} {a : Address Space.param.addrTy}
    (hr : r.DescribesVal envV M₀ th.regs)
    (haddr : ∀ p : Nat, th.addrIn? .param a = some p → ∀ c, r.addr a = .const c → p = c.toNat)
    (hparam : ∀ c, r.addr a = .const c → ∀ j < ds.length,
      ∀ u, envV (.param (c.toNat + j * t.width.bytes) t.width) = some u →
        L.param.load (c.toNat + j * t.width.bytes) t.width = some u ∧ u.IntFits t.width)
    (h : exec L tid (.ldv .param t w ds a) th sh = .next th' sh') :
    (ds.zipIdx.foldl (fun r' (d, j) => r'.set (.bits w) d.idx
        (SymRegs.paramValue t w (r.addr a) j)) r).DescribesVal envV M₀ th'.regs := by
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
        apply describesVal_foldl_regs (SymRegs.paramValue t w (r.addr a)) ds vs' 0 r th (by omega)
        · intro j hj
          have h1 := hldi j (by simpa using hj)
          have h2 := hwdi j (by omega)
          simp only [List.getElem_range] at h1
          rw [Nat.zero_add]
          exact readsVal_paramValue_at (haddr p ha) (fun c hc => hparam c hc j hj) h1 h2
        · exact hr
    · simp [hmod] at h

end CoreHelpers

/-! ## 3. Address Bridge, `sregTermBlock`, and Pure Integer / Bit / Predicate / Pack / Cvt Steps -/

section PureIntOps
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- General address bridge across ALL spaces (`global`, `generic`, `param`, `shared`) and ALL
`Address` forms (`reg`, `imm`, `wide`, `shared`): any `isIntOnly` address term evaluates to `.int p`
whenever `th.addrIn? sp a = some p`. -/
theorem addr_evalVal_eq_of_intOnly {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th : Thread 𝕜} {sp : Space}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    {a : Address sp.addrTy} (hint : isIntOnly defInt (r.addr a) = true)
    {p : Nat} (ha : th.addrIn? sp a = some p)
    {u : Val 𝕜} (hu : (r.addr a).evalVal envV M₀ = some u) :
    u = .int p := by
  obtain ⟨z, rfl, hze⟩ := evalVal_eq_eval_of_isIntOnly hvar hint hu
  have hpz : z = p := by
    cases sp with
    | global | generic | param | shared =>
      exact (SymRegs.addr_reads (describesVal_to_describes_intOf hr)
        (baseReadsVal_to_baseReads_intOf hbase) a hze ha).symm
  rw [hpz]

/-- Total address bridge: if `isTotalInt defVar (r.addr a) = true` and `th.addrIn? sp a = some p`,
then `(r.addr a).evalVal envV M₀ = some (.int p)`! -/
theorem addr_evalVal_of_totalInt {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar)
    {r : SymRegs} {th : Thread 𝕜} {sp : Space}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    {a : Address sp.addrTy} (htot : isTotalInt defVar (r.addr a) = true)
    {p : Nat} (ha : th.addrIn? sp a = some p) :
    (r.addr a).evalVal envV M₀ = some (.int p) := by
  obtain ⟨z, hz⟩ := evalVal_isInt_of_totalInt M₀ hvar htot
  have heq := addr_evalVal_eq_of_intOnly hvar.toDefIntSound hr hbase (isIntOnly_of_isTotalInt htot) ha hz
  rwa [heq] at hz

/-- Helper: `Thread.addr?` always returns an address `< 2 ^ w.bits`. -/
theorem thread_addr?_lt {th : Thread 𝕜} {w : Width} {a : Address (.bits w)} {p : Nat}
    (ha : th.addr? a = some p) : p < 2 ^ w.bits := by
  have hpos : (0 : ℤ) < 2 ^ w.bits := by positivity
  have hlt : ∀ z : ℤ, (z % 2 ^ w.bits).toNat < 2 ^ w.bits := fun z =>
    (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt hpos))).mpr (by exact_mod_cast Int.emod_lt_of_pos _ hpos)
  cases a with
  | reg r off =>
    simp only [Thread.addr?, Option.map_eq_some_iff] at ha
    obtain ⟨z, _, rfl⟩ := ha; exact hlt _
  | imm c =>
    simp only [Thread.addr?, Option.some.injEq] at ha; subst ha; exact hlt _
  | wide r off =>
    simp only [Thread.addr?, Option.map_eq_some_iff] at ha
    obtain ⟨z, _, rfl⟩ := ha; exact hlt _
  | shared off =>
    simp only [Thread.addr?, Option.some.injEq] at ha; subst ha; exact hlt _

/-- No-wrap lemma for aligned PTX vector accesses (`n ∈ {1, 2, 4}`): since `n * w.bytes ∣ 2^64`,
any aligned 64-bit base address `p < 2^64` satisfies `p + j * w.bytes < 2^64` for all `j < n`! -/
theorem addr_add_lt_two_pow_64 {p n j : Nat} {w : Width}
    (hp : p < 2 ^ 64) (hn : n = 1 ∨ n = 2 ∨ n = 4)
    (hmod : p % (n * w.bytes) = 0) (hj : j < n) :
    p + j * w.bytes < 2 ^ 64 := by
  have hpos : 0 < w.bytes := w.bytes_pos
  have hdvd : n * w.bytes ∣ 2 ^ 64 := by
    rcases hn with rfl | rfl | rfl <;> cases w <;> decide
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  obtain ⟨M, hM⟩ := hdvd
  have hqM : q < M := by
    by_contra hge
    have : M * (n * w.bytes) ≤ q * (n * w.bytes) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm] at hq hM
    omega
  have hpk : p + n * w.bytes ≤ 2 ^ 64 := by
    rw [hq, hM]
    have : (n * w.bytes) * (q + 1) ≤ (n * w.bytes) * M := Nat.mul_le_mul_left _ (by omega)
    omega
  have hjlt : j * w.bytes < n * w.bytes := Nat.mul_lt_mul_of_pos_right hj hpos
  omega

/-- Vector-element address evaluation (`vecCellTerm`): exact without any overflow side condition
for any aligned PTX vector access (`n ∈ {1, 2, 4}`). -/
theorem vecCellTerm_evalVal_of_totalInt {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar)
    {r : SymRegs} {th : Thread 𝕜} {sp : Space} (hsp : sp.addrTy = B64)
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    {a : Address sp.addrTy} (htot : isTotalInt defVar (r.addr a) = true)
    {p n : Nat} {t : ITy} (ha : th.addrIn? sp a = some p)
    (hn : n = 1 ∨ n = 2 ∨ n = 4) (hmod : p % (n * t.width.bytes) = 0)
    {j : Nat} (hj : j < n) :
    (vecCellTerm (r.addr a) t j).evalVal envV M₀ = some (.int (p + j * t.width.bytes)) := by
  have hA := addr_evalVal_of_totalInt hvar hr hbase htot ha
  unfold vecCellTerm
  by_cases hj0 : j = 0
  · subst hj0; simpa using hA
  · simp only [hj0, ↓reduceIte]
    have hp64 : p < 2 ^ 64 := by
      cases sp with
      | global | generic | param => exact thread_addr?_lt (w := .w64) ha
      | shared => cases hsp
    have hlt := addr_add_lt_two_pow_64 hp64 hn hmod hj
    have hA_eval : (r.addr a).eval (envIntOf envV) = some (p : ℤ) := by
      obtain ⟨z, hz, he⟩ := evalVal_eq_eval_of_isIntOnly hvar.toDefIntSound (isIntOnly_of_isTotalInt htot) hA
      injection hz with hz
      subst hz
      exact he
    have hmk_eval : (SymTerm.mk2 (.ibin .add ⟨.b, .w64⟩) (r.addr a) (.const (j * t.width.bytes))).eval (envIntOf envV) =
        some ((p + j * t.width.bytes : Nat) : ℤ) := by
      rw [SymTerm.eval_mk2_of_not_pbin _ (by simp)]
      simp only [SymTerm.eval, hA_eval, Option.bind_eq_bind, Option.bind_some, Fn2.eval,
        IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.map_some, Width.bits]
      congr 1
      have hcast : ((p : ℤ) + (j : ℤ) * (t.width.bytes : ℤ)) = ((p + j * t.width.bytes : Nat) : ℤ) := by
        push_cast; rfl
      rw [hcast]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
    exact SymTerm.evalVal_of_eval M₀ (fun _ _ h => envIntOf_some h)
      (fun _ _ _ h => by simp [envIntOf] at h) _ hmk_eval

/-- Block-specialized special-register term for non-clustered launches (`L.ntid = some block`,
`L.cluster = ⟨1, 1, 1⟩`): depends only on compile-time `block : Dim3`, matching `SymRegs.sregTerm`. -/
def sregTermBlock (block : Dim3) (s : SReg) : SymTerm :=
  let u32 : ITy := ⟨.u, .w32⟩
  match s with
  | .tidX => if block.y * block.z = 1 then .var .tid else SymTerm.mk2 (.ibin .rem u32) (.var .tid) (.const block.x)
  | .tidY => if block.y = 1 then .const 0
      else SymTerm.mk2 (.ibin .rem u32) (SymTerm.mk2 (.ibin .div u32) (.var .tid) (.const block.x)) (.const block.y)
  | .tidZ => if block.z = 1 then .const 0 else SymTerm.mk2 (.ibin .div u32) (.var .tid) (.const (block.x * block.y))
  | .ntidX => .const block.x
  | .ntidY => .const block.y
  | .ntidZ => .const block.z
  | .laneid => SymTerm.mk2 (.ibin .rem u32) (.var .tid) (.const 32)
  | .clusterCtarank | .clusterCtaidX | .clusterCtaidY | .clusterCtaidZ => .const 0
  | .clusterNctarank | .clusterNctaidX | .clusterNctaidY | .clusterNctaidZ => .const 1
  | .ctaidX => .var (.sreg .ctaidX)
  | .ctaidY => .var (.sreg .ctaidY)
  | .ctaidZ => .var (.sreg .ctaidZ)
  | .nctaidX => .var (.sreg .nctaidX)
  | .nctaidY => .var (.sreg .nctaidY)
  | .nctaidZ => .var (.sreg .nctaidZ)
  | .clusteridX => .var (.sreg .ctaidX)
  | .clusteridY => .var (.sreg .ctaidY)
  | .clusteridZ => .var (.sreg .ctaidZ)
  | .nclusteridX => .var (.sreg .nctaidX)
  | .nclusteridY => .var (.sreg .nctaidY)
  | .nclusteridZ => .var (.sreg .nctaidZ)
  | .gridid => .var (.sreg .gridid)

/-- Zero-`sorry` soundness of `movSReg` with `sregTermBlock` for any non-clustered grid launch
(`L.ntid = some block`, `L.cluster = ⟨1, 1, 1⟩`, CUDA grid/CTA limits). -/
theorem step_movSReg_block_val {L : Launch 𝕜} {block : Dim3} {c : Fin L.nctaid.size}
    {i : Fin block.size} {M₀ : Mem 𝕜}
    (hntid : L.ntid = some block)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hx : L.nctaid.x < 2 ^ 31) (hy : L.nctaid.y < 2 ^ 16) (hz : L.nctaid.z < 2 ^ 16)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {d : Reg B32} {s : SReg}
    (hr : r.DescribesVal (gridEnvV L block.size c i) M₀ th.regs)
    (h : exec (L.cta c.val) i.val (.movSReg d s) th sh = .next th' sh') :
    (r.set B32 d.idx (sregTermBlock block s)).DescribesVal (gridEnvV L block.size c i) M₀ th'.regs := by
  have hclSize : L.cluster.size = 1 := by simp [hcluster, Dim3.size]
  have hcta : L.cta c.val = { L with ctaid := L.nctaid.pos c.val } := by
    simp [Launch.cta, hclSize]
  have hclustered : ({ L with ctaid := L.nctaid.pos c.val } : Launch 𝕜).clustered = false := by
    simp [Launch.clustered, hcluster, Dim3.size]
  have hloc : ({ L with ctaid := L.nctaid.pos c.val } : Launch 𝕜).localTid i.val = i.val := by
    simp [Launch.localTid, hclustered]
  have hrank : ({ L with ctaid := L.nctaid.pos c.val } : Launch 𝕜).rankOf i.val = 0 := by
    simp [Launch.rankOf, hclustered]
  have hpos_lt := inGrid_of_fin (L := L) (n := block.size) c i
  have htid32 : i.val < 2 ^ 32 := lt_trans i.isLt hbsize
  have hcx32 : (L.nctaid.pos c.val).x < 2 ^ 32 := by have := hpos_lt.1; omega
  have hcy32 : (L.nctaid.pos c.val).y < 2 ^ 32 := by have := hpos_lt.2.1; omega
  have hcz32 : (L.nctaid.pos c.val).z < 2 ^ 32 := by have := hpos_lt.2.2.1; omega
  have hnx32 : L.nctaid.x < 2 ^ 32 := by omega
  have hny32 : L.nctaid.y < 2 ^ 32 := by omega
  have hnz32 : L.nctaid.z < 2 ^ 32 := by omega
  have hbx0 : block.x ≠ 0 := by intro h0; have := i.isLt; simp [Dim3.size, h0] at this
  have hby0 : block.y ≠ 0 := by intro h0; have := i.isLt; simp [Dim3.size, h0] at this
  have hbz0 : block.z ≠ 0 := by intro h0; have := i.isLt; simp [Dim3.size, h0] at this
  simp only [exec] at h
  split_ifs at h with hw
  obtain ⟨v, hv, h⟩ := withSome_next h
  cases h
  refine hr.set d ?_
  -- Use `readsVal_of_reads_intOnly` with `defInt` covering `.tid` and `.sreg _`.
  let defSreg : Var → Bool := fun
    | .tid | .sreg _ => true
    | _ => false
  have hdefSreg : DefIntSound (gridEnvV L block.size c i) defSreg := by
    intro var hvar
    cases var with
    | tid =>
      refine ⟨(fun _ _ h => by cases h), fun u hu => ?_⟩
      simp [gridEnvV, threadEnv] at hu; exact ⟨_, hu.symm⟩
    | sreg sr =>
      refine ⟨(fun _ _ h => by cases h), fun u hu => ?_⟩
      cases sr with
      | ctaidX | ctaidY | ctaidZ =>
        simp [gridEnvV, threadEnv] at hu; exact ⟨_, hu.symm⟩
      | _ =>
        simp only [gridEnvV, threadEnv, Option.map_eq_some_iff] at hu
        obtain ⟨n, _, rfl⟩ := hu
        exact ⟨_, rfl⟩
    | _ => simp [defSreg] at hvar
  have hmk2_int : ∀ op (a b : SymTerm), isIntOnly defSreg a = true → isIntOnly defSreg b = true →
      isIntOnly defSreg (SymTerm.mk2 (.ibin op ⟨.u, .w32⟩) a b) = true := by
    intro op a b ha hb
    unfold SymTerm.mk2
    split
    · rename_i f a' b' x y
      cases (Fn2.ibin op ⟨.u, .w32⟩).eval x y <;> rfl
    all_goals (try split_ifs) <;> simp_all [isIntOnly, fn2IsIntOnly]
  have htermInt : isIntOnly defSreg (sregTermBlock block s) = true := by
    cases s with
    | tidX =>
      simp only [sregTermBlock]; split_ifs
      · rfl
      · exact hmk2_int .rem (.var .tid) (.const block.x) rfl rfl
    | tidY =>
      simp only [sregTermBlock]; split_ifs
      · rfl
      · exact hmk2_int .rem _ (.const block.y) (hmk2_int .div (.var .tid) (.const block.x) rfl rfl) rfl
    | tidZ =>
      simp only [sregTermBlock]; split_ifs
      · rfl
      · exact hmk2_int .div (.var .tid) (.const (block.x * block.y)) rfl rfl
    | laneid =>
      simp only [sregTermBlock]
      exact hmk2_int .rem (.var .tid) (.const 32) rfl rfl
    | _ => rfl
  refine readsVal_of_reads_intOnly (τ := B32) hdefSreg htermInt ?_ (by rfl)
  apply SymRegs.reads_int
  intro z hz
  have htidE : ∀ z', (SymTerm.var .tid).eval (envIntOf (gridEnvV L block.size c i)) = some z' → z' = i.val := by
    intro z' hz'; simp [SymTerm.eval, envIntOf, gridEnvV, threadEnv] at hz'; exact hz'.symm
  have hmod32 : ∀ n : Nat, n < 2 ^ 32 → ((n : ℤ) % 2 ^ Width.w32.bits) = n := fun n hn =>
    Int.emod_eq_of_lt (by positivity) (by simp only [Width.bits]; exact_mod_cast hn)
  rw [hcta] at hv
  cases s with
  | tidX =>
    simp only [Launch.sreg] at hv; rw [hloc] at hv; simp only [hntid, Option.some.injEq] at hv; subst hv
    rw [hmod32 _ (lt_of_le_of_lt (Nat.mod_le _ _) htid32)]
    simp only [sregTermBlock] at hz
    split_ifs at hz with h1
    · have hlt : i.val < block.x := by
        have hsz : block.size = block.x := by simp only [Dim3.size]; rw [Nat.mul_assoc, h1, Nat.mul_one]
        have hi := i.isLt; omega
      rw [htidE z hz, Nat.mod_eq_of_lt hlt]
    · simpa using SymRegs.imp_divrem htidE htid32 hbx0 (Or.inr rfl) z hz
  | tidY =>
    simp only [Launch.sreg] at hv; rw [hloc] at hv; simp only [hntid, Option.some.injEq] at hv; subst hv
    rw [hmod32 _ (lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt (Nat.div_le_self _ _) htid32))]
    simp only [sregTermBlock] at hz
    split_ifs at hz with h1
    · simp only [SymTerm.eval, Option.some.injEq] at hz; rw [← hz, h1, Nat.mod_one]; rfl
    · have e1 := SymRegs.imp_divrem htidE htid32 hbx0 (Or.inl rfl)
      simp only [ite_true] at e1
      simpa using SymRegs.imp_divrem e1 (lt_of_le_of_lt (Nat.div_le_self _ _) htid32) hby0 (Or.inr rfl) z hz
  | tidZ =>
    simp only [Launch.sreg] at hv; rw [hloc] at hv; simp only [hntid, Option.some.injEq] at hv; subst hv
    rw [hmod32 _ (lt_of_le_of_lt (Nat.div_le_self _ _) htid32)]
    simp only [sregTermBlock] at hz
    split_ifs at hz with h1
    · simp only [SymTerm.eval, Option.some.injEq] at hz
      have hlt : i.val < block.x * block.y := by
        have hsz : block.size = block.x * block.y := by simp only [Dim3.size, h1, Nat.mul_one]
        have hi := i.isLt; omega
      rw [← hz, Nat.div_eq_of_lt hlt]; rfl
    · simpa using SymRegs.imp_divrem htidE htid32 (Nat.mul_ne_zero hbx0 hby0) (Or.inl rfl) z hz
  | laneid =>
    simp only [Launch.sreg] at hv; rw [hloc] at hv; simp only [Option.some.injEq] at hv; subst hv
    rw [hmod32 _ (lt_of_le_of_lt (Nat.mod_le _ _) htid32)]
    simp only [sregTermBlock] at hz
    simpa using SymRegs.imp_divrem htidE htid32 (by decide) (Or.inr rfl) z hz
  | ntidX =>
    simp only [Launch.sreg, hntid, Option.map_some, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hbx]
  | ntidY =>
    simp only [Launch.sreg, hntid, Option.map_some, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hby]
  | ntidZ =>
    simp only [Launch.sreg, hntid, Option.map_some, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hbz]
  | ctaidX =>
    simp only [Launch.sreg] at hv; rw [hrank] at hv; simp only [Dim3.pos_zero, Nat.add_zero, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hcx32]
  | ctaidY =>
    simp only [Launch.sreg] at hv; rw [hrank] at hv; simp only [Dim3.pos_zero, Nat.add_zero, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hcy32]
  | ctaidZ =>
    simp only [Launch.sreg] at hv; rw [hrank] at hv; simp only [Dim3.pos_zero, Nat.add_zero, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hcz32]
  | nctaidX =>
    simp only [Launch.sreg, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Launch.sreg] at hz
    injection hz with hz; rw [← hz, hmod32 _ hnx32]
  | nctaidY =>
    simp only [Launch.sreg, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Launch.sreg] at hz
    injection hz with hz; rw [← hz, hmod32 _ hny32]
  | nctaidZ =>
    simp only [Launch.sreg, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Launch.sreg] at hz
    injection hz with hz; rw [← hz, hmod32 _ hnz32]
  | clusterCtarank =>
    simp only [Launch.sreg] at hv; rw [hrank] at hv; simp only [Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, Option.some.injEq] at hz
    rw [← hz]; rfl
  | clusterCtaidX | clusterCtaidY | clusterCtaidZ =>
    simp only [Launch.sreg] at hv; rw [hrank] at hv; simp only [Dim3.pos_zero, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, Option.some.injEq] at hz
    rw [← hz]; rfl
  | clusterNctarank =>
    simp only [Launch.sreg, hclSize, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, Option.some.injEq] at hz
    rw [← hz]; rfl
  | clusterNctaidX | clusterNctaidY | clusterNctaidZ =>
    simp only [Launch.sreg, hcluster, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, Option.some.injEq] at hz
    rw [← hz]; rfl
  | clusteridX =>
    simp only [Launch.sreg, hcluster, Nat.div_one, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hcx32]
  | clusteridY =>
    simp only [Launch.sreg, hcluster, Nat.div_one, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hcy32]
  | clusteridZ =>
    simp only [Launch.sreg, hcluster, Nat.div_one, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Option.some.injEq] at hz
    rw [← hz, hmod32 _ hcz32]
  | nclusteridX =>
    simp only [Launch.sreg, Launch.nclusterid, hcluster, Nat.div_one, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Launch.sreg] at hz
    injection hz with hz; rw [← hz, hmod32 _ hnx32]
  | nclusteridY =>
    simp only [Launch.sreg, Launch.nclusterid, hcluster, Nat.div_one, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Launch.sreg] at hz
    injection hz with hz; rw [← hz, hmod32 _ hny32]
  | nclusteridZ =>
    simp only [Launch.sreg, Launch.nclusterid, hcluster, Nat.div_one, Option.some.injEq] at hv; subst hv
    simp only [sregTermBlock, SymTerm.eval, envIntOf, gridEnvV, threadEnv, Launch.sreg] at hz
    injection hz with hz; rw [← hz, hmod32 _ hnz32]
  | gridid => simp [SReg.width] at hw

/-- Helper: any `isTotalInt` operand evaluates concretely to a `valNoNum` value (so integer instructions
never enter float-only fallbacks). -/
theorem opnd_noNum_of_totalInt {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar)
    {r : SymRegs} {th : Thread 𝕜} (hr : r.DescribesVal envV M₀ th.regs)
    (hbase : r.BaseReadsVal envV M₀ th) {w : Width} {a : Operand (.bits w)}
    (htot : isTotalInt defVar (r.opnd a) = true) :
    valNoNum (th.eval a) = true := by
  obtain ⟨z, hz⟩ := evalVal_isInt_of_totalInt M₀ hvar htot
  obtain ⟨hag, _⟩ := (hr.opnd hbase a).direct (.int z) hz
  exact valAgree_noNum_of_int hag rfl

/-- Helper: lift single-destination `StepSound.Describes` to `DescribesVal` when the new register
holds a `valNoNum` value (or predicate) and its symbolic term is `isIntOnly`. -/
theorem describesVal_set_of_reads_intOnly {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {rf rf' : RegFile 𝕜} {τ : Ty} (d : Reg τ) {x : SymTerm}
    (hr : r.DescribesVal envV M₀ rf)
    (hframe : ∀ (τ' : Ty) (k : Nat), (τ', k) ≠ (τ, d.idx) → rf'.get (⟨k⟩ : Reg τ') = rf.get (⟨k⟩ : Reg τ'))
    (hint : isIntOnly defInt x = true)
    (hreads : Reads (envIntOf envV) τ x (rf'.get d))
    (hnn : valNoNumTy τ (rf'.get d)) :
    (r.set τ d.idx x).DescribesVal envV M₀ rf' := by
  cases d with
  | mk idx =>
    intro τ' k
    rw [SymRegs.get_set]
    split
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := heq
      exact readsVal_of_reads_intOnly hvar hint hreads hnn
    · rename_i hne
      have hne' : (τ', k) ≠ (τ, idx) := fun h => hne (Prod.mk.inj h |>.elim fun h1 h2 => ⟨h1.symm, h2.symm⟩)
      rw [hframe τ' k hne']
      exact hr τ' k

/-- Helper: extract destination `Reads` from `StepSound` single-register step theorems. -/
private theorem reads_of_step_set {L : Launch 𝕜} {site : Nat} {env : Var → Option ℤ}
    {r : SymRegs} {i : Instr} {th' : Thread 𝕜}
    {τ : Ty} {d : Reg τ} {x : SymTerm}
    (hstepEq : r.step L i site = r.set τ d.idx x)
    (hdesc : (r.step L i site).Describes env th'.regs) :
    Reads env τ x (th'.regs.get d) := by
  have h1 := hdesc τ d.idx
  rw [hstepEq, SymRegs.get_set] at h1
  simpa using h1

private theorem frame_of_exec_single {L : Launch 𝕜} {tid : Nat} {i : Instr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜} {τ : Ty} {d : Reg τ}
    (hd : i.dsts = [(τ, d.idx)]) (h : exec L tid i th sh = .next th' sh') :
    ∀ (τ' : Ty) (k : Nat), (τ', k) ≠ (τ, d.idx) → th'.regs.get (⟨k⟩ : Reg τ') = th.regs.get (⟨k⟩ : Reg τ') := by
  intro τ' k hne
  exact exec_frame h ⟨k⟩ (by rw [hd]; simpa using hne)

/-- Value-level soundness of `ibin` on integer-only operands. -/
theorem step_ibin_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {op : IBin} {t : ITy} {d : Reg (.bits t.width)} {a b : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (ha : isTotalInt defVar (r.opnd a) = true) (hb : isTotalInt defVar (r.opnd b) = true)
    (hout : isIntOnly defVar (SymTerm.mk2 (.ibin op t) (r.opnd a) (r.opnd b)) = true)
    (h : exec L tid (.ibin op t d a b) th sh = .next th' sh') :
    (r.set (.bits t.width) d.idx (SymTerm.mk2 (.ibin op t) (r.opnd a) (r.opnd b))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_ibin (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .ibin op t d a b) (d := d) rfl hdesc
  have hnn_a := opnd_noNum_of_totalInt hvar hr hbase ha
  have hnn_b := opnd_noNum_of_totalInt hvar hr hbase hb
  have hnn_d : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h
    split at h
    · rename_i v hv
      cases h
      simp only [Thread.next, Thread.set, RegFile.get_set_self]
      split at hv
      · cases hv
      · split_ifs at hv
        exact valNoNum_orHalves hnn_a hnn_b hv
    · have hba : ∃ xa, (th.eval a).bits? t.width = some xa := by
        obtain ⟨za, hza⟩ := evalVal_isInt_of_totalInt M₀ hvar ha
        obtain ⟨hag, _⟩ := (hr.opnd hbase a).direct (.int za) hza
        exact ⟨za, hag.bits_eq.symm⟩
      have hbb : ∃ xb, (th.eval b).bits? t.width = some xb := by
        obtain ⟨zb, hzb⟩ := evalVal_isInt_of_totalInt M₀ hvar hb
        obtain ⟨hag, _⟩ := (hr.opnd hbase b).direct (.int zb) hzb
        exact ⟨zb, hag.bits_eq.symm⟩
      obtain ⟨xa, hxa⟩ := hba
      obtain ⟨xb, hxb⟩ := hbb
      simp only [withIntOr, hxa, hxb] at h
      obtain ⟨c, _, h⟩ := withSome_next h
      cases h
      simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar.toDefIntSound d hr
    (frame_of_exec_single rfl h) hout hreads hnn_d

/-- Value-level soundness of `iun` on integer-only operand. -/
theorem step_iun_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {op : IUn} {t : ITy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (SymTerm.mk1 (.iun op t) (r.opnd a)) = true)
    (h : exec L tid (.iun op t d a) th sh = .next th' sh') :
    (r.set (.bits t.width) d.idx (SymTerm.mk1 (.iun op t) (r.opnd a))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_iun (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .iun op t d a) (d := d) rfl hdesc
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h; obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `shl` on integer-only operands. -/
theorem step_shl_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)} {n : Operand B32}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (ha : isTotalInt defVar (r.opnd a) = true)
    (hout : isIntOnly defVar (SymTerm.mk2 (.shl t) (r.opnd a) (r.opnd n)) = true)
    (h : exec L tid (.shl t d a n) th sh = .next th' sh') :
    (r.set (.bits t.width) d.idx (SymTerm.mk2 (.shl t) (r.opnd a) (r.opnd n))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_shl (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .shl t d a n) (d := d) rfl hdesc
  have hnn_a := opnd_noNum_of_totalInt hvar hr hbase ha
  have hba : ∃ xa, (th.eval a).bits? t.width = some xa := by
    obtain ⟨za, hza⟩ := evalVal_isInt_of_totalInt M₀ hvar ha
    obtain ⟨hag, _⟩ := (hr.opnd hbase a).direct (.int za) hza
    exact ⟨za, hag.bits_eq.symm⟩
  obtain ⟨xa, hxa⟩ := hba
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h
    obtain ⟨k, _, h⟩ := withInt_next h
    simp only [withIntOr, hxa] at h
    cases heva : th.eval a with
    | pair lo hi =>
      rw [heva] at hnn_a h
      cases lo with
      | num _ _ => simp [valNoNum] at hnn_a
      | int _ | pair _ _ =>
        dsimp only at h
        cases h; simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
    | int _ | num _ _ =>
      rw [heva] at h
      dsimp only at h
      cases h; simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar.toDefIntSound d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `shr` on integer-only operands. -/
theorem step_shr_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)} {n : Operand B32}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (ha : isTotalInt defVar (r.opnd a) = true)
    (hout : isIntOnly defVar (SymTerm.mk2 (.shr t) (r.opnd a) (r.opnd n)) = true)
    (h : exec L tid (.shr t d a n) th sh = .next th' sh') :
    (r.set (.bits t.width) d.idx (SymTerm.mk2 (.shr t) (r.opnd a) (r.opnd n))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_shr (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .shr t d a n) (d := d) rfl hdesc
  have hba : ∃ xa, (th.eval a).bits? t.width = some xa := by
    obtain ⟨za, hza⟩ := evalVal_isInt_of_totalInt M₀ hvar ha
    obtain ⟨hag, _⟩ := (hr.opnd hbase a).direct (.int za) hza
    exact ⟨za, hag.bits_eq.symm⟩
  obtain ⟨xa, hxa⟩ := hba
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec, withIntOr, hxa] at h
    obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar.toDefIntSound d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `mulWide`. -/
theorem step_mulWide_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg (.bits t.width.dbl)} {a b : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (SymTerm.mk2 (.mulWide t) (r.opnd a) (r.opnd b)) = true)
    (h : exec L tid (.mulWide t d a b) th sh = .next th' sh') :
    (r.set (.bits t.width.dbl) d.idx (SymTerm.mk2 (.mulWide t) (r.opnd a) (r.opnd b))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_mulWide (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .mulWide t d a b) (d := d) rfl hdesc
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h; split_ifs at h
    obtain ⟨_, _, h⟩ := withInt_next h; obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `madLo`. -/
theorem step_madLo_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg (.bits t.width)} {a b c : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (SymTerm.mk3 (.madLo t) (r.opnd a) (r.opnd b) (r.opnd c)) = true)
    (h : exec L tid (.madLo t d a b c) th sh = .next th' sh') :
    (r.set (.bits t.width) d.idx (SymTerm.mk3 (.madLo t) (r.opnd a) (r.opnd b) (r.opnd c))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_madLo (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .madLo t d a b c) (d := d) rfl hdesc
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h
    obtain ⟨_, _, h⟩ := withInt_next h; obtain ⟨_, _, h⟩ := withInt_next h; obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `madWide`. -/
theorem step_madWide_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg (.bits t.width.dbl)} {a b : Operand (.bits t.width)} {c : Operand (.bits t.width.dbl)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (SymTerm.mk3 (.madWide t) (r.opnd a) (r.opnd b) (r.opnd c)) = true)
    (h : exec L tid (.madWide t d a b c) th sh = .next th' sh') :
    (r.set (.bits t.width.dbl) d.idx (SymTerm.mk3 (.madWide t) (r.opnd a) (r.opnd b) (r.opnd c))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_madWide (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .madWide t d a b c) (d := d) rfl hdesc
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h; split_ifs at h
    obtain ⟨_, _, h⟩ := withInt_next h; obtain ⟨_, _, h⟩ := withInt_next h; obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `bfe` on integer-only operand. -/
theorem step_bfe_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg (.bits t.width)} {a : Operand (.bits t.width)} {p l : Operand B32}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (ha : isTotalInt defVar (r.opnd a) = true)
    (hout : isIntOnly defVar (SymTerm.mk3 (.bfe t) (r.opnd a) (r.opnd p) (r.opnd l)) = true)
    (h : exec L tid (.bfe t d a p l) th sh = .next th' sh') :
    (r.set (.bits t.width) d.idx (SymTerm.mk3 (.bfe t) (r.opnd a) (r.opnd p) (r.opnd l))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_bfe (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .bfe t d a p l) (d := d) rfl hdesc
  have hba : ∃ xa, (th.eval a).bits? t.width = some xa := by
    obtain ⟨za, hza⟩ := evalVal_isInt_of_totalInt M₀ hvar ha
    obtain ⟨hag, _⟩ := (hr.opnd hbase a).direct (.int za) hza
    exact ⟨za, hag.bits_eq.symm⟩
  obtain ⟨xa, hxa⟩ := hba
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec, withIntOr, hxa] at h
    obtain ⟨_, _, h⟩ := withInt_next h; obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar.toDefIntSound d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `popc`. -/
theorem step_popc_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg B32} {a : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (SymTerm.mk1 (.popc t) (r.opnd a)) = true)
    (h : exec L tid (.popc t d a) th sh = .next th' sh') :
    (r.set B32 d.idx (SymTerm.mk1 (.popc t) (r.opnd a))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_popc (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .popc t d a) (d := d) rfl hdesc
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h; obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `setp` (predicate destination: always `ReadsVal` when output is `isIntOnly`). -/
theorem step_setp_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {c : Cmp} {t : ITy} {d : Reg .pred} {a b : Operand (.bits t.width)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (SymTerm.mk2 (.setp c t) (r.opnd a) (r.opnd b)) = true)
    (h : exec L tid (.setp c t d a b) th sh = .next th' sh') :
    (r.set .pred d.idx (SymTerm.mk2 (.setp c t) (r.opnd a) (r.opnd b))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_setp (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .setp c t d a b) (d := d) rfl hdesc
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads trivial

/-- Value-level soundness of `pbin`. -/
theorem step_pbin_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {op : PBin} {d : Reg .pred} {a b : Operand .pred}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (SymTerm.mk2 (.pbin op) (r.opnd a) (r.opnd b)) = true)
    (h : exec L tid (.pbin op d a b) th sh = .next th' sh') :
    (r.set .pred d.idx (SymTerm.mk2 (.pbin op) (r.opnd a) (r.opnd b))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_pbin (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .pbin op d a b) (d := d) rfl hdesc
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads trivial

/-- Value-level soundness of `pnot`. -/
theorem step_pnot_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {d : Reg .pred} {a : Operand .pred}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (SymTerm.mk1 .pnot (r.opnd a)) = true)
    (h : exec L tid (.pnot d a) th sh = .next th' sh') :
    (r.set .pred d.idx (SymTerm.mk1 .pnot (r.opnd a))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_pnot (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .pnot d a) (d := d) rfl hdesc
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads trivial

/-- Value-level soundness of integer-to-integer `cvt` on `isTotalInt` operand. -/
theorem step_cvt_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defVar : Var → Bool} (hvar : DefTotalInt envV defVar)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {irnd : Option IRnd} {m : FMods} {sd ss : Bool} {dt st dw sw : Width}
    {d : Reg (.bits dw)} {a : Operand (.bits sw)}
    (ha : isTotalInt defVar (r.opnd a) = true)
    (hndep : (r.opnd a).dependsOnRun = false)
    (hle : st.bits ≤ sw.bits)
    (hout : isIntOnly defVar (SymTerm.mk1 (.cvt ss st sd dt dw) (r.opnd a)) = true)
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.cvt irnd m (.int sd dt) (.int ss st) dw sw d a) th sh = .next th' sh') :
    (r.set (.bits dw) d.idx (SymTerm.mk1 (.cvt ss st sd dt dw) (r.opnd a))).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_cvt_int (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hstepEq : r.step L (.cvt irnd m (.int sd dt) (.int ss st) dw sw d a) 0 =
      r.set (.bits dw) d.idx (SymTerm.mk1 (.cvt ss st sd dt dw) (r.opnd a)) := by
    simp [SymRegs.step, hndep, hle]
  have hreads := reads_of_step_set hstepEq hdesc
  have hnn_a := opnd_noNum_of_totalInt hvar hr hbase ha
  have hnn_d : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h
    obtain ⟨v, hv, h⟩ := withSome_next h
    have hnn_v := valNoNum_chop hnn_a hv
    cases hsat : m.sat
    · simp only [hsat, Bool.false_eq_true, ↓reduceIte] at h
      have hwid_noNum : ∀ {u res : Val 𝕜}, valNoNum u = true → (CTy.int sd dt).ity.widen dw u = some res → valNoNum res = true := by
        intro u res hu hw
        unfold ITy.widen at hw
        split_ifs at hw
        · injection hw with hw; subst hw; exact hu
        · cases u with
          | int _ => injection hw with hw; subst hw; rfl
          | num _ _ | pair _ _ => cases hw
        · cases u <;> cases hw
      cases v with
      | int z =>
        dsimp only at h
        simp only [Val.bits?, withSome] at h
        obtain ⟨res, hres, h⟩ := withSome_next h; cases h
        simp only [Thread.next, Thread.set, RegFile.get_set_self]
        exact hwid_noNum rfl hres
      | num _ _ => simp [valNoNum] at hnn_v
      | pair lo hi =>
        dsimp only at h
        simp only [valNoNum, Bool.and_eq_true] at hnn_v
        by_cases hdbl : dt.double? = some st
        · simp only [hdbl, ↓reduceIte] at h
          obtain ⟨res, hres, h⟩ := withSome_next h; cases h
          simp only [Thread.next, Thread.set, RegFile.get_set_self]
          exact hwid_noNum hnn_v.1 hres
        · simp only [hdbl, ↓reduceIte] at h
          obtain ⟨z, _, h⟩ := withSome_next h
          obtain ⟨res, hres, h⟩ := withSome_next h; cases h
          simp only [Thread.next, Thread.set, RegFile.get_set_self]
          exact hwid_noNum rfl hres
    · simp [hsat] at h
  exact describesVal_set_of_reads_intOnly hvar.toDefIntSound d hr (frame_of_exec_single rfl h) hout hreads hnn_d

/-- Value-level soundness of `cvtaToGlobal` on `isTotalInt` operand. -/
theorem step_cvtaToGlobal_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {d : Reg B64} {s : Operand B64}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (r.opnd s) = true)
    (h : exec L tid (.cvtaToGlobal d s) th sh = .next th' sh') :
    (r.set B64 d.idx (r.opnd s)).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_cvtaToGlobal (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .cvtaToGlobal d s) (d := d) rfl hdesc
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h; obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `cvtaParam` on `isTotalInt` operand. -/
theorem step_cvtaParam_int_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {defInt : Var → Bool} (hvar : DefIntSound envV defInt)
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {d : Reg B64} {s : Operand B64}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hout : isIntOnly defInt (r.opnd s) = true)
    (h : exec L tid (.cvtaParam d s) th sh = .next th' sh') :
    (r.set B64 d.idx (r.opnd s)).DescribesVal envV M₀ th'.regs := by
  have hdesc := SymRegs.step_cvtaParam (site := 0) (describesVal_to_describes_intOf hr) (baseReadsVal_to_baseReads_intOf hbase) h
  have hreads := reads_of_step_set (i := .cvtaParam d s) (d := d) rfl hdesc
  have hnn : valNoNum (th'.regs.get d) = true := by
    simp only [exec] at h; obtain ⟨_, _, h⟩ := withInt_next h; cases h
    simp [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self, valNoNum]
  exact describesVal_set_of_reads_intOnly hvar d hr (frame_of_exec_single rfl h) hout hreads hnn

/-- Value-level soundness of `selp` using `mkSelpSimple` (zero `hfast` obligation). -/
theorem step_selp_simple_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {t : ITy} {d : Reg (.bits t.width)} {a b : Operand (.bits t.width)} {c : Operand .pred}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (h : exec L tid (.selp t d a b c) th sh = .next th' sh') :
    (r.set (.bits t.width) d.idx (mkSelpSimple (r.opnd c) (r.opnd a) (r.opnd b))).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h; cases h
  exact hr.set d (readsVal_mkSelpSimple (hr.opnd hbase c) (fun _ => hr.opnd hbase a) (fun _ => hr.opnd hbase b))

/-- Value-level soundness of `noEffect` (membar, prefetch, nanosleep, fence.proxy.async). -/
theorem step_noEffect_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜} {s : String}
    (hr : r.DescribesVal envV M₀ th.regs)
    (h : exec L tid (.noEffect s) th sh = .next th' sh') :
    r.DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h; cases h; exact hr

theorem step_fenceProxyAsync_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜} {s : Option Space}
    (hr : r.DescribesVal envV M₀ th.regs)
    (h : exec L tid (.fenceProxyAsync s) th sh = .next th' sh') :
    r.DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h; cases h; exact hr

/-! ### Value-level soundness for `pack` (over non-integer data terms) and 32-bit float/int bitwise logic (`and`/`or`/`xor`) -/

private theorem exactLanes_ne_int {ft : FTy} {f : Bool → Option (ExtReal 𝕜)} {z : ℤ} :
    FP.exactLanes ft f ≠ some (.int z) := by
  unfold FP.exactLanes; split_ifs
  · intro h; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, _, _, _, heq⟩ := h; cases heq
  · intro h; simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, heq⟩ := h; cases heq

private theorem exactLanes_f32_eq_num {f : Bool → Option (ExtReal 𝕜)} {v : Val 𝕜}
    (h : FP.exactLanes .f32 f = some v) : ∃ r, v = .num .fp32 r := by
  simp only [FP.exactLanes, FTy.packed, Bool.false_eq_true, ↓reduceIte, FTy.fmt,
    Option.map_eq_some_iff] at h
  obtain ⟨r, _, rfl⟩ := h; exact ⟨r, rfl⟩

private theorem widen_num_eq {t : ITy} {dw : Width} {fmt : Spec.Numerics.FloatFormat} {x : ExtReal 𝕜} {v : Val 𝕜}
    (h : t.widen dw (.num fmt x) = some v) : v = .num fmt x := by
  simp only [ITy.widen, Option.ite_none_right_eq_some, Option.some.injEq] at h
  exact h.2.symm

/-- Pure check that a `SymTerm` is a non-integer data root (always evaluating to `.num` or `.pair`,
never `.int`, with `dataRoot = true`). -/
def isDataNonIntTerm : SymTerm → Bool
  | .app1 (.cvtData _ _ (.flt _) _ _ _) _ => true
  | .app1 (.fun1 _ _ _) _ => true
  | .app2 (.fbin _ _ _) _ _ => true
  | .app3 (.ffma _ _) _ _ _ => true
  | .app3 (.ffmaMix _ _ _) _ _ _ => true
  | .app2 (.cvtPack _) _ _ => true
  | _ => false

private theorem isDataNonIntTerm_dataRoot {x : SymTerm} (h : isDataNonIntTerm x = true) :
    x.dataRoot = true := by
  cases x with
  | app1 f a => cases f <;> simp_all [isDataNonIntTerm, SymTerm.dataRoot, Fn1.isData]
  | app2 f a b => cases f <;> simp_all [isDataNonIntTerm, SymTerm.dataRoot, Fn2.isData, Fn2.isMathInteger]
  | app3 f a b c => cases f <;> simp_all [isDataNonIntTerm, SymTerm.dataRoot, Fn3.isData]
  | _ => simp [isDataNonIntTerm] at h

private theorem isDataNonIntTerm_ne_unknown {x : SymTerm} (h : isDataNonIntTerm x = true) :
    x ≠ .unknown := by
  intro heq; subst heq; simp [isDataNonIntTerm] at h

private theorem isDataNonIntTerm_not_int {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {x : SymTerm} (h : isDataNonIntTerm x = true) {u : Val 𝕜} (hu : x.evalVal envV M₀ = some u) :
    ∀ z, u ≠ .int z := by
  intro z hzu; subst hzu
  cases x with
  | app1 f a =>
    cases f with
    | cvtData irnd m dt st dw sw =>
      cases dt with
      | flt ft =>
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, _, hf⟩ := hu
        have hrun : Fn1.evalVal M₀ (.cvtData irnd m (.flt ft) st dw sw) ua =
            Scratch.run (.cvt irnd m (.flt ft) st dw sw ⟨0⟩ (Scratch.r 1)) (.bits dw) 0 [ua] := by
          cases ua <;> rfl
        rw [hrun] at hf; unfold Scratch.run at hf
        cases hexec : exec Scratch.launch 0 (.cvt irnd m (.flt ft) st dw sw ⟨0⟩ (Scratch.r 1))
            (Scratch.thread [ua]) Scratch.shared with
        | next th' sh' =>
          rw [hexec] at hf
          simp only [Option.some.injEq] at hf
          cases st with
          | int ss sw' =>
            simp only [exec] at hexec
            obtain ⟨v, _, hexec⟩ := withSome_next hexec
            cases hpk : ft.packed with
            | true => simp [hpk] at hexec
            | false =>
              simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hexec
              obtain ⟨_, _, hexec⟩ := withSome_next hexec
              obtain ⟨r', hr', hexec⟩ := withSome_next hexec
              cases hexec
              simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
              have := widen_num_eq hr'; rw [hf] at this; cases this
          | flt fs =>
            simp only [exec] at hexec
            obtain ⟨v, _, hexec⟩ := withSome_next hexec
            cases hpk : ft.packed with
            | true => simp [hpk] at hexec
            | false =>
              simp only [hpk, Bool.false_eq_true, ↓reduceIte] at hexec
              obtain ⟨_, _, hexec⟩ := withSome_next hexec
              obtain ⟨r', hr', hexec⟩ := withSome_next hexec
              cases hexec
              simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
              have := widen_num_eq hr'; rw [hf] at this; cases this
        | _ => rw [hexec] at hf; simp at hf
      | int _ _ => simp [isDataNonIntTerm] at h
    | fun1 op m ft =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, _, hf⟩ := hu
      have hrun : Fn1.evalVal M₀ (.fun1 op m ft) ua =
          Scratch.run (.fun1 op m ft ⟨0⟩ (Scratch.r 1)) (.bits ft.width) 0 [ua] := by
        cases ua <;> rfl
      rw [hrun] at hf; unfold Scratch.run at hf
      cases hexec : exec Scratch.launch 0 (.fun1 op m ft ⟨0⟩ (Scratch.r 1))
          (Scratch.thread [ua]) Scratch.shared with
      | next th' sh' =>
        rw [hexec] at hf; simp only [Option.some.injEq] at hf
        simp only [exec] at hexec
        obtain ⟨r', hr', hexec⟩ := withSome_next hexec
        cases hexec
        simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
        rw [hf] at hr'; exact exactLanes_ne_int hr'
      | _ => rw [hexec] at hf; simp at hf
    | _ => simp [isDataNonIntTerm] at h
  | app2 f a b =>
    cases f with
    | fbin op m ft =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, _, ub, _, hf⟩ := hu
      have hrun : Fn2.evalVal envV M₀ (.fbin op m ft) ua ub =
          Scratch.run (.fbin op m ft ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits ft.width) 0 [ua, ub] := by
        cases ua <;> cases ub <;> rfl
      rw [hrun] at hf; unfold Scratch.run at hf
      cases hexec : exec Scratch.launch 0 (.fbin op m ft ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
          (Scratch.thread [ua, ub]) Scratch.shared with
      | next th' sh' =>
        rw [hexec] at hf; simp only [Option.some.injEq] at hf
        simp only [exec] at hexec
        obtain ⟨r', hr', hexec⟩ := withSome_next hexec
        cases hexec
        simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
        rw [hf] at hr'; exact exactLanes_ne_int hr'
      | _ => rw [hexec] at hf; simp at hf
    | cvtPack ft =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, _, ub, _, hf⟩ := hu
      have hrun : Fn2.evalVal envV M₀ (.cvtPack ft) ua ub =
          Scratch.run (.cvtPack ft ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [ua, ub] := by
        cases ua <;> cases ub <;> rfl
      rw [hrun] at hf; unfold Scratch.run at hf
      cases hexec : exec Scratch.launch 0 (.cvtPack ft ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
          (Scratch.thread [ua, ub]) Scratch.shared with
      | next th' sh' =>
        rw [hexec] at hf; simp only [Option.some.injEq] at hf
        simp only [exec] at hexec
        cases hpk : ft.packed with
        | false => simp [hpk] at hexec
        | true =>
          simp only [hpk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
          obtain ⟨_, _, hexec⟩ := withSome_next hexec
          obtain ⟨_, _, hexec⟩ := withSome_next hexec
          obtain ⟨r', hr', hexec⟩ := withSome_next hexec
          cases hexec
          simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
          rw [hf] at hr'; exact exactLanes_ne_int hr'
      | _ => rw [hexec] at hf; simp at hf
    | _ => simp [isDataNonIntTerm] at h
  | app3 f a b c =>
    cases f with
    | ffma m ft =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, _, ub, _, uc, _, hf⟩ := hu
      have hrun : Fn3.evalVal (.ffma m ft) ua ub uc =
          Scratch.run (.ffma m ft ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) (.bits ft.width) 0 [ua, ub, uc] := by
        cases ua <;> cases ub <;> cases uc <;> rfl
      rw [hrun] at hf; unfold Scratch.run at hf
      cases hexec : exec Scratch.launch 0 (.ffma m ft ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3))
          (Scratch.thread [ua, ub, uc]) Scratch.shared with
      | next th' sh' =>
        rw [hexec] at hf; simp only [Option.some.injEq] at hf
        simp only [exec] at hexec
        obtain ⟨r', hr', hexec⟩ := withSome_next hexec
        cases hexec
        simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
        rw [hf] at hr'; exact exactLanes_ne_int hr'
      | _ => rw [hexec] at hf; simp at hf
    | ffmaMix m ft s =>
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ua, _, ub, _, uc, _, hf⟩ := hu
      have hrun : Fn3.evalVal (.ffmaMix m ft s) ua ub uc =
          Scratch.run (.ffmaMix m ft s ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) (.bits ft.width) 0 [ua, ub, uc] := by
        cases ua <;> cases ub <;> cases uc <;> rfl
      rw [hrun] at hf; unfold Scratch.run at hf
      cases hexec : exec Scratch.launch 0 (.ffmaMix m ft s ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3))
          (Scratch.thread [ua, ub, uc]) Scratch.shared with
      | next th' sh' =>
        rw [hexec] at hf; simp only [Option.some.injEq] at hf
        simp only [exec] at hexec
        obtain ⟨r', hr', hexec⟩ := withSome_next hexec
        cases hexec
        simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
        rw [hf] at hr'
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr'
        obtain ⟨_, _, _, _, _, _, _, _, heq⟩ := hr'
        cases heq
      | _ => rw [hexec] at hf; simp at hf
    | _ => simp [isDataNonIntTerm] at h
  | _ => simp [isDataNonIntTerm] at h

/-- Value-level soundness of `pack` (`mov.b32 %r, {%rs1, %rs2}` / `mov.b64 %rd, {%r1, %r2}`) when
both halves are non-integer data terms (e.g. floats or packed floats). -/
theorem step_pack_data_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {p : PackTy} {d : Reg (.bits p.whole)} {lo hi : Operand (.bits p.part)}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (hlo : isDataNonIntTerm (r.opnd lo) = true) (hhi : isDataNonIntTerm (r.opnd hi) = true)
    (h : exec L tid (.pack p d lo hi) th sh = .next th' sh') :
    (r.set (.bits p.whole) d.idx (SymTerm.mk2 (.pack p) (r.opnd lo) (r.opnd hi))).DescribesVal envV M₀ th'.regs := by
  simp only [exec] at h; cases h
  have hrl := hr.opnd hbase lo
  have hrh := hr.opnd hbase hi
  have hmk : SymTerm.mk2 (.pack p) (r.opnd lo) (r.opnd hi) = .app2 (.pack p) (r.opnd lo) (r.opnd hi) := by
    cases h1 : r.opnd lo with
    | app1 f₁ _ =>
      cases f₁ <;> simp_all [SymTerm.mk2, isDataNonIntTerm]
    | _ =>
      cases h2 : r.opnd hi <;> simp_all [SymTerm.mk2, isDataNonIntTerm]
  have hdir : ReadsValDirect envV M₀ (.bits p.whole) (SymTerm.mk2 (.pack p) (r.opnd lo) (r.opnd hi))
      (.pair (th.eval lo) (th.eval hi)) := by
    rw [hmk]
    intro u hu
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨ul, hul, uh, huh, hf⟩ := hu
    obtain ⟨hagl, hfitl⟩ := hrl.direct ul hul
    obtain ⟨hagh, hfith⟩ := hrh.direct uh huh
    have hnl := isDataNonIntTerm_not_int hlo hul
    have hnh := isDataNonIntTerm_not_int hhi huh
    have heql : ul = th.eval lo := match hagl with
      | .refl _ _ => rfl
      | .intPair .. => absurd rfl (hnl _)
    have heqh : uh = th.eval hi := match hagh with
      | .refl _ _ => rfl
      | .intPair .. => absurd rfl (hnh _)
    have hrun : Fn2.evalVal envV M₀ (.pack p) ul uh = some (.pair ul uh) := by
      cases ul with
      | int z => exact absurd rfl (hnl z)
      | num _ _ | pair _ _ =>
        cases uh with
        | int z => exact absurd rfl (hnh z)
        | num _ _ | pair _ _ =>
          cases p <;> rfl
    rw [hrun, Option.some.injEq] at hf; subst hf
    subst heql; subst heqh
    refine ⟨.refl p.whole _, p.part, ?_, hfitl, hfith⟩
    cases p <;> rfl
  apply hr.set d
  cases p with
  | b32 =>
    refine ⟨hdir, ?_, ?_, ?_⟩
    · intro c hc
      simp only [Val.half, PackTy.part, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc; rw [hmk]
      simpa [SymTerm.mk1, SymTerm.halfOfPack, isDataNonIntTerm_dataRoot hlo] using hrl.direct
    · intro c hc
      simp only [Val.half, PackTy.part, ↓reduceIte, Option.some.injEq] at hc
      subst hc; rw [hmk]
      simpa [SymTerm.mk1, SymTerm.halfOfPack, isDataNonIntTerm_dataRoot hhi] using hrh.direct
    · intro c hc
      have hch : Val.chop (𝕜 := 𝕜) .w32 .w16 (.pair (th.eval lo) (th.eval hi)) = some (th.eval lo) := by
        simp [Val.chop, Width.halves, Width.bits, Val.half]
      rw [hch, Option.some.injEq] at hc; subst hc
      intro u hu
      rw [hmk] at hu
      have hmk_tr : SymTerm.mk1 trunc16Fn (.app2 (.pack .b32) (r.opnd lo) (r.opnd hi)) =
          .app1 trunc16Fn (.app2 (.pack .b32) (r.opnd lo) (r.opnd hi)) := rfl
      rw [hmk_tr] at hu
      unfold SymTerm.evalVal at hu
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨ux, hux, hf⟩ := hu
      obtain ⟨hag, hfit⟩ := hdir ux (by rw [hmk]; exact hux)
      have hfn : Fn1.evalVal M₀ trunc16Fn ux =
          Scratch.run (.cvt none {} (.int false .w16) (.int false .w32) .w16 .w32 ⟨0⟩ (Scratch.r 1))
            (.bits .w16) 0 [ux] := by cases ux <;> rfl
      rw [hfn] at hf; unfold Scratch.run at hf
      cases hexec : exec Scratch.launch 0 (.cvt none {} (.int false .w16) (.int false .w32) .w16 .w32 ⟨0⟩ (Scratch.r 1))
          (Scratch.thread [ux]) Scratch.shared with
      | next th'' sh'' =>
        rw [hexec] at hf; simp only [Option.some.injEq] at hf
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hux
        obtain ⟨ul, hul, uh, huh, hf2⟩ := hux
        have hnl := isDataNonIntTerm_not_int hlo hul
        have hnh := isDataNonIntTerm_not_int hhi huh
        have hrun2 : Fn2.evalVal envV M₀ (.pack .b32) ul uh = some (.pair ul uh) := by
          cases ul with
          | int z => exact absurd rfl (hnl z)
          | num _ _ | pair _ _ =>
            cases uh with
            | int z => exact absurd rfl (hnh z)
            | num _ _ | pair _ _ => rfl
        rw [hrun2, Option.some.injEq] at hf2; subst hf2
        have hag_eq : Val.pair ul uh = Val.pair (th.eval lo) (th.eval hi) := match hag with | .refl _ _ => rfl
        injection hag_eq with huleq huheq
        subst huleq; subst huheq
        have hev1 : (Scratch.thread [Val.pair (th.eval lo) (th.eval hi)]).eval (Scratch.r 1 : Operand B32) =
            Val.pair (th.eval lo) (th.eval hi) := rfl
        simp only [exec, hev1, Val.chop_self, withSome, Bool.false_eq_true, ↓reduceIte,
          CTy.width, CTy.ity, Width.double?, ITy.widen] at hexec
        cases hexec
        simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
        subst hf
        obtain ⟨w', hw', hfl, _⟩ := hfit
        cases hw'
        exact ⟨.refl .w16 _, hfl⟩
      | _ => rw [hexec] at hf; simp at hf
  | b64 | b128 =>
    refine ⟨hdir, ?_, ?_⟩
    · intro c hc
      simp only [Val.half, PackTy.part, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc; rw [hmk]
      simpa [SymTerm.mk1, SymTerm.halfOfPack, isDataNonIntTerm_dataRoot hlo] using hrl
    · intro c hc
      simp only [Val.half, PackTy.part, ↓reduceIte, Option.some.injEq] at hc
      subst hc; rw [hmk]
      simpa [SymTerm.mk1, SymTerm.halfOfPack, isDataNonIntTerm_dataRoot hhi] using hrh

/-- Pure check that a 32-bit `SymTerm` only ever evaluates to a scalar `.int` or `.num .fp32`
(never a `.pair`), e.g. constants, scalar f32 arithmetic, scalar f32 converts, 32-bit bitwise ops,
and `selp` between them. -/
def isScalar32ValTerm : SymTerm → Bool
  | .const _ => true
  | .app1 (.fun1 _ _ .f32) _ => true
  | .app2 (.fbin _ _ .f32) _ _ => true
  | .app3 (.ffma _ .f32) _ _ _ => true
  | .app3 (.ffmaMix _ .f32 _) _ _ _ => true
  | .app1 (.cvtData _ _ (.flt .f32) _ .w32 _) _ => true
  | .app2 (.ibin .and ⟨.b, .w32⟩) a b => isScalar32ValTerm a && isScalar32ValTerm b
  | .app2 (.ibin .or ⟨.b, .w32⟩) a b => isScalar32ValTerm a && isScalar32ValTerm b
  | .app2 (.ibin .xor ⟨.b, .w32⟩) a b => isScalar32ValTerm a && isScalar32ValTerm b
  | .app3 .selp _ a b => isScalar32ValTerm a && isScalar32ValTerm b
  | _ => false

private theorem isScalar32ValTerm_ne_unknown {x : SymTerm} (h : isScalar32ValTerm x = true) :
    x ≠ .unknown := by
  intro heq; subst heq; simp [isScalar32ValTerm] at h

private theorem floatMask_fp32_intFits {op : IBin} {x : ExtReal 𝕜} {m : ℤ} {v : Val 𝕜}
    (h : floatMask op .w32 .fp32 x m = some v) :
    ((∃ z, v = .int z) ∨ (∃ y, v = .num .fp32 y)) ∧ v.IntFits .w32 := by
  unfold floatMask at h
  cases op with
  | and =>
    dsimp only at h
    split_ifs at h
    · cases h; exact ⟨Or.inr ⟨_, rfl⟩, trivial⟩
    · cases h; exact ⟨Or.inl ⟨_, rfl⟩, by decide, by decide⟩
    · cases h; exact ⟨Or.inl ⟨_, rfl⟩, by decide, by decide⟩
    · cases h; exact ⟨Or.inl ⟨_, rfl⟩, by decide, by decide⟩
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨Or.inr ⟨_, rfl⟩, trivial⟩
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨y, _, rfl⟩ := h
      refine ⟨Or.inl ⟨_, rfl⟩, Nat.cast_nonneg _, ?_⟩
      have hm : (m % 2 ^ Width.w32.bits).toNat < 2 ^ 32 := by
        have h32 : (2 ^ Width.w32.bits : ℤ) = 2 ^ 32 := rfl
        rw [h32]
        have := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 2 ^ 32)
        omega
      have hlt : (signExpBits .fp32 y &&& (m % 2 ^ Width.w32.bits).toNat) < 2 ^ 32 :=
        Nat.lt_of_le_of_lt Nat.and_le_right hm
      exact_mod_cast hlt
  | or =>
    dsimp only at h
    split_ifs at h
    · cases h; exact ⟨Or.inr ⟨_, rfl⟩, trivial⟩
    · cases h; exact ⟨Or.inr ⟨_, rfl⟩, trivial⟩
  | xor =>
    dsimp only at h
    split_ifs at h
    · cases h; exact ⟨Or.inr ⟨_, rfl⟩, trivial⟩
    · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; exact ⟨Or.inr ⟨_, rfl⟩, trivial⟩
  | _ => cases h

private theorem exec_ibin_logic32_scalar_intFits
    {op : IBin} (_hop : op = .and ∨ op = .or ∨ op = .xor)
    {ua ub res : Val 𝕜} {th' : Thread 𝕜} {sh' : CTAShared 𝕜}
    (hua : (∃ z, ua = .int z) ∨ (∃ x, ua = .num .fp32 x))
    (hub : (∃ z, ub = .int z) ∨ (∃ x, ub = .num .fp32 x))
    (h : exec Scratch.launch 0 (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
      (Scratch.thread [ua, ub]) Scratch.shared = .next th' sh')
    (hres : th'.regs.get (⟨0⟩ : Reg B32) = res) :
    ((∃ z, res = .int z) ∨ (∃ x, res = .num .fp32 x)) ∧ res.IntFits .w32 := by
  have hpos32 : (0 : ℤ) < 2 ^ Width.w32.bits := by decide
  have hev1 : (Scratch.thread [ua, ub]).eval (Scratch.r 1 : Operand B32) = ua := rfl
  have hev2 : (Scratch.thread [ua, ub]).eval (Scratch.r 2 : Operand B32) = ub := rfl
  simp only [exec] at h
  split at h
  · rename_i r' hr'
    rw [hev1, hev2] at hr'
    rcases hua with ⟨za, rfl⟩ | ⟨xa, rfl⟩ <;> rcases hub with ⟨zb, rfl⟩ | ⟨xb, rfl⟩ <;>
      simp [orHalves, Val.half] at hr'
  · simp only [withIntOr, hev1, hev2] at h
    cases hba : ua.bits? .w32 with
    | some za =>
      rw [hba] at h
      cases hbb : ub.bits? .w32 with
      | some zb =>
        rw [hbb] at h
        obtain ⟨r0, _, h⟩ := withSome_next h
        cases h; rw [← hres]; simp only [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self]
        exact ⟨Or.inl ⟨_, rfl⟩, Int.emod_nonneg _ (ne_of_gt hpos32), Int.emod_lt_of_pos _ hpos32⟩
      | none =>
        rw [hbb] at h
        obtain ⟨r0, hr0, h⟩ := withSome_next h
        cases h; rw [← hres]; simp only [Thread.next, Thread.set, RegFile.get_set_self]
        rcases hua with ⟨za', rfl⟩ | ⟨xa, rfl⟩ <;> rcases hub with ⟨zb', rfl⟩ | ⟨xb, rfl⟩
        · simp [Val.bits?] at hbb
        · have hlw : laneWidth? (Val.int za' : Val 𝕜) (.num .fp32 xb) = some .w32 := rfl
          simp only [laneBin, hlw, Option.bind_eq_bind, Option.bind_some, Val.lanes, ↓reduceIte,
            List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.pure_def] at hr0
          cases hll : laneLogic op .w32 (.int za') (.num .fp32 xb) with
          | none => simp [hll] at hr0
          | some v0 =>
            simp only [hll, Option.bind_some, Val.ofLanes, ↓reduceIte, Option.some.injEq] at hr0; subst hr0
            exact floatMask_fp32_intFits hll
        · simp [Val.bits?] at hbb
        · have hlw : laneWidth? (Val.num .fp32 xa : Val 𝕜) (.num .fp32 xb) = some .w32 := rfl
          simp only [laneBin, hlw, Option.bind_eq_bind, Option.bind_some, Val.lanes, ↓reduceIte,
            List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.pure_def] at hr0
          cases hll : laneLogic op .w32 (.num .fp32 xa) (.num .fp32 xb) with
          | none => simp [hll] at hr0
          | some v0 =>
            simp only [hll, Option.bind_some, Val.ofLanes, ↓reduceIte, Option.some.injEq] at hr0; subst hr0
            simp only [laneLogic] at hll; split_ifs at hll <;> cases hll <;> exact ⟨Or.inr ⟨_, rfl⟩, trivial⟩
    | none =>
      rw [hba] at h
      obtain ⟨r0, hr0, h⟩ := withSome_next h
      cases h; rw [← hres]; simp only [Thread.next, Thread.set, RegFile.get_set_self]
      rcases hua with ⟨za', rfl⟩ | ⟨xa, rfl⟩ <;> rcases hub with ⟨zb', rfl⟩ | ⟨xb, rfl⟩
      · simp [Val.bits?] at hba
      · simp [Val.bits?] at hba
      · have hlw : laneWidth? (Val.num .fp32 xa : Val 𝕜) (.int zb') = some .w32 := rfl
        simp only [laneBin, hlw, Option.bind_eq_bind, Option.bind_some, Val.lanes, ↓reduceIte,
          List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.pure_def] at hr0
        cases hll : laneLogic op .w32 (.num .fp32 xa) (.int zb') with
        | none => simp [hll] at hr0
        | some v0 =>
          simp only [hll, Option.bind_some, Val.ofLanes, ↓reduceIte, Option.some.injEq] at hr0; subst hr0
          exact floatMask_fp32_intFits hll
      · have hlw : laneWidth? (Val.num .fp32 xa : Val 𝕜) (.num .fp32 xb) = some .w32 := rfl
        simp only [laneBin, hlw, Option.bind_eq_bind, Option.bind_some, Val.lanes, ↓reduceIte,
          List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.pure_def] at hr0
        cases hll : laneLogic op .w32 (.num .fp32 xa) (.num .fp32 xb) with
        | none => simp [hll] at hr0
        | some v0 =>
          simp only [hll, Option.bind_some, Val.ofLanes, ↓reduceIte, Option.some.injEq] at hr0; subst hr0
          simp only [laneLogic] at hll; split_ifs at hll <;> cases hll <;> exact ⟨Or.inr ⟨_, rfl⟩, trivial⟩

private theorem isScalar32ValTerm_eval {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} :
    ∀ {x : SymTerm}, isScalar32ValTerm x = true → ∀ {u : Val 𝕜}, x.evalVal envV M₀ = some u →
      (∃ z, u = .int z) ∨ (∃ r, u = .num .fp32 r)
  | .const z, _, u, hu => by
    simp only [SymTerm.evalVal, Option.some.injEq] at hu; subst hu; exact Or.inl ⟨z, rfl⟩
  | .var _, h, _, _ | .unknown, h, _, _ => by simp [isScalar32ValTerm] at h
  | .app1 f a, h, u, hu => by
    cases f with
    | fun1 op m ft =>
      cases ft with
      | f32 =>
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, _, hf⟩ := hu
        have hrun : Fn1.evalVal M₀ (.fun1 op m .f32) ua =
            Scratch.run (.fun1 op m .f32 ⟨0⟩ (Scratch.r 1)) B32 0 [ua] := by cases ua <;> rfl
        rw [hrun] at hf; unfold Scratch.run at hf
        cases hexec : exec Scratch.launch 0 (.fun1 op m .f32 ⟨0⟩ (Scratch.r 1))
            (Scratch.thread [ua]) Scratch.shared with
        | next th' sh' =>
          rw [hexec] at hf; simp only [Option.some.injEq] at hf
          simp only [exec] at hexec
          obtain ⟨r', hr', hexec⟩ := withSome_next hexec
          cases hexec
          simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
          rw [← hf]; exact Or.inr (exactLanes_f32_eq_num hr')
        | _ => rw [hexec] at hf; simp at hf
      | _ => simp [isScalar32ValTerm] at h
    | cvtData irnd m dt st dw sw =>
      cases dt with
      | flt ft =>
        cases ft with
        | f32 =>
          cases dw with
          | w32 =>
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
            obtain ⟨ua, _, hf⟩ := hu
            have hrun : Fn1.evalVal M₀ (.cvtData irnd m (.flt .f32) st .w32 sw) ua =
                Scratch.run (.cvt irnd m (.flt .f32) st .w32 sw ⟨0⟩ (Scratch.r 1)) B32 0 [ua] := by
              cases ua <;> rfl
            rw [hrun] at hf; unfold Scratch.run at hf
            cases hexec : exec Scratch.launch 0 (.cvt irnd m (.flt .f32) st .w32 sw ⟨0⟩ (Scratch.r 1))
                (Scratch.thread [ua]) Scratch.shared with
            | next th' sh' =>
              rw [hexec] at hf; simp only [Option.some.injEq] at hf
              simp only [exec] at hexec
              obtain ⟨_, _, hexec⟩ := withSome_next hexec
              cases st with
              | int ss sw' =>
                simp only [FTy.packed, Bool.false_eq_true, ↓reduceIte] at hexec
                obtain ⟨_, _, hexec⟩ := withSome_next hexec
                obtain ⟨r', hr', hexec⟩ := withSome_next hexec
                cases hexec
                simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
                rw [← hf]; exact Or.inr ⟨_, widen_num_eq hr'⟩
              | flt fs =>
                simp only [FTy.packed, Bool.false_eq_true, ↓reduceIte] at hexec
                obtain ⟨_, _, hexec⟩ := withSome_next hexec
                obtain ⟨r', hr', hexec⟩ := withSome_next hexec
                cases hexec
                simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
                rw [← hf]; exact Or.inr ⟨_, widen_num_eq hr'⟩
            | _ => rw [hexec] at hf; simp at hf
          | _ => simp [isScalar32ValTerm] at h
        | _ => simp [isScalar32ValTerm] at h
      | int _ _ => simp [isScalar32ValTerm] at h
    | _ => simp [isScalar32ValTerm] at h
  | .app2 f a b, h, u, hu => by
    cases f with
    | fbin op m ft =>
      cases ft with
      | f32 =>
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, _, ub, _, hf⟩ := hu
        have hrun : Fn2.evalVal envV M₀ (.fbin op m .f32) ua ub =
            Scratch.run (.fbin op m .f32 ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [ua, ub] := by
          cases ua <;> cases ub <;> rfl
        rw [hrun] at hf; unfold Scratch.run at hf
        cases hexec : exec Scratch.launch 0 (.fbin op m .f32 ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
            (Scratch.thread [ua, ub]) Scratch.shared with
        | next th' sh' =>
          rw [hexec] at hf; simp only [Option.some.injEq] at hf
          simp only [exec] at hexec
          obtain ⟨r', hr', hexec⟩ := withSome_next hexec
          cases hexec
          simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
          rw [← hf]; exact Or.inr (exactLanes_f32_eq_num hr')
        | _ => rw [hexec] at hf; simp at hf
      | _ => simp [isScalar32ValTerm] at h
    | ibin op t =>
      cases t with
      | mk bas wid =>
        cases bas <;> cases wid
        all_goals try simp [isScalar32ValTerm] at h
        have hop : op = .and ∨ op = .or ∨ op = .xor := by
          cases op <;> simp [isScalar32ValTerm] at h <;> simp
        have ⟨ha, hb⟩ : isScalar32ValTerm a = true ∧ isScalar32ValTerm b = true := by
          rcases hop with rfl | rfl | rfl <;> simpa [isScalar32ValTerm, Bool.and_eq_true] using h
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, hua, ub, hub, hf⟩ := hu
        have hsa := isScalar32ValTerm_eval ha hua
        have hsb := isScalar32ValTerm_eval hb hub
        cases ua with
        | int za =>
          cases ub with
          | int zb =>
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hf
            obtain ⟨z, _, rfl⟩ := hf; exact Or.inl ⟨z, rfl⟩
          | num fmt x =>
            have hrun : Fn2.evalVal envV M₀ (.ibin op ⟨.b, .w32⟩) (.int za) (.num fmt x) =
                Scratch.run (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [.int za, .num fmt x] := rfl
            rw [hrun] at hf; unfold Scratch.run at hf
            cases hex : exec Scratch.launch 0 (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
                (Scratch.thread [.int za, .num fmt x]) Scratch.shared with
            | next th' sh' =>
              rw [hex] at hf; simp only [Option.some.injEq] at hf
              exact (exec_ibin_logic32_scalar_intFits hop hsa hsb hex hf).1
            | _ => rw [hex] at hf; simp at hf
          | pair _ _ => rcases hsb with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
        | num fmt x =>
          have hrun : Fn2.evalVal envV M₀ (.ibin op ⟨.b, .w32⟩) (.num fmt x) ub =
              Scratch.run (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [.num fmt x, ub] := by
            cases ub <;> rfl
          rw [hrun] at hf; unfold Scratch.run at hf
          cases hex : exec Scratch.launch 0 (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
              (Scratch.thread [.num fmt x, ub]) Scratch.shared with
          | next th' sh' =>
            rw [hex] at hf; simp only [Option.some.injEq] at hf
            exact (exec_ibin_logic32_scalar_intFits hop hsa hsb hex hf).1
          | _ => rw [hex] at hf; simp at hf
        | pair _ _ => rcases hsa with ⟨_, hc⟩ | ⟨_, hc⟩ <;> cases hc
    | _ => simp [isScalar32ValTerm] at h
  | .app3 f a b c, h, u, hu => by
    cases f with
    | ffma m ft =>
      cases ft with
      | f32 =>
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, _, ub, _, uc, _, hf⟩ := hu
        have hrun : Fn3.evalVal (.ffma m .f32) ua ub uc =
            Scratch.run (.ffma m .f32 ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) B32 0 [ua, ub, uc] := by
          cases ua <;> cases ub <;> cases uc <;> rfl
        rw [hrun] at hf; unfold Scratch.run at hf
        cases hexec : exec Scratch.launch 0 (.ffma m .f32 ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3))
            (Scratch.thread [ua, ub, uc]) Scratch.shared with
        | next th' sh' =>
          rw [hexec] at hf; simp only [Option.some.injEq] at hf
          simp only [exec] at hexec
          obtain ⟨r', hr', hexec⟩ := withSome_next hexec
          cases hexec
          simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
          rw [← hf]; exact Or.inr (exactLanes_f32_eq_num hr')
        | _ => rw [hexec] at hf; simp at hf
      | _ => simp [isScalar32ValTerm] at h
    | ffmaMix m ft s =>
      cases ft with
      | f32 =>
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨ua, _, ub, _, uc, _, hf⟩ := hu
        have hrun : Fn3.evalVal (.ffmaMix m .f32 s) ua ub uc =
            Scratch.run (.ffmaMix m .f32 s ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) B32 0 [ua, ub, uc] := by
          cases ua <;> cases ub <;> cases uc <;> rfl
        rw [hrun] at hf; unfold Scratch.run at hf
        cases hexec : exec Scratch.launch 0 (.ffmaMix m .f32 s ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3))
            (Scratch.thread [ua, ub, uc]) Scratch.shared with
        | next th' sh' =>
          rw [hexec] at hf; simp only [Option.some.injEq] at hf
          simp only [exec] at hexec
          obtain ⟨r', hr', hexec⟩ := withSome_next hexec
          cases hexec
          simp only [Thread.next, Thread.set, RegFile.get_set_self] at hf
          rw [← hf]
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hr'
          obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hr'
          exact Or.inr ⟨_, rfl⟩
        | _ => rw [hexec] at hf; simp at hf
      | _ => simp [isScalar32ValTerm] at h
    | selp =>
      simp only [isScalar32ValTerm, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
      obtain ⟨uc, _, hf⟩ := hu
      split_ifs at hf
      · exact isScalar32ValTerm_eval h.1 hf
      · exact isScalar32ValTerm_eval h.2 hf
    | _ => simp [isScalar32ValTerm] at h

private theorem nat_add_mul_two_pow_testBit (x y k i : ℕ) (hx : x < 2 ^ k) :
    (x + y * 2 ^ k).testBit i = if i < k then x.testBit i else y.testBit (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte]
    have hsplit : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
    have hdiv : (x + y * 2 ^ k) / 2 ^ i = x / 2 ^ i + (y * 2 ^ (k - i)) := by
      rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm y (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have heven : 2 ∣ 2 ^ (k - i) := by
      obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
      rw [hm, Nat.pow_succ]; exact ⟨2 ^ m, by ring⟩
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_comm 1, Nat.and_one_is_mod]
    obtain ⟨q, hq⟩ := heven
    rw [hq, ← Nat.mul_assoc, Nat.mul_comm y 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte]
    have hge : k ≤ i := Nat.le_of_not_lt hi
    have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    have hdiv : (x + y * 2 ^ k) / 2 ^ i = y / 2 ^ (i - k) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hx, Nat.zero_add]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem nat_or_split16 {a b : ℕ} (_ha : a < 2 ^ 32) (_hb : b < 2 ^ 32) :
    (a % 2 ^ 16 ||| b % 2 ^ 16) + (a / 2 ^ 16 ||| b / 2 ^ 16) * 2 ^ 16 = a ||| b := by
  have hlo : (a % 2 ^ 16 ||| b % 2 ^ 16) < 2 ^ 16 :=
    Nat.or_lt_two_pow (Nat.mod_lt a (by decide)) (Nat.mod_lt b (by decide))
  apply Nat.eq_of_testBit_eq; intro i
  rw [nat_add_mul_two_pow_testBit _ _ 16 i hlo]
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 16
  · simp [hi]
  · have heq : i - 16 + 16 = i := by omega
    simp [hi, heq]

private theorem orHalves_w32_agree {va vb r : Val 𝕜} {za zb : ℤ}
    (ha : Val.Agree .w32 (.int za) va) (hfa : 0 ≤ za ∧ za < 2 ^ Width.w32.bits)
    (hb : Val.Agree .w32 (.int zb) vb) (hfb : 0 ≤ zb ∧ zb < 2 ^ Width.w32.bits)
    (hor : orHalves .w32 va vb = some r) :
    Val.Agree .w32 (.int ((bitsOf .w32 za ||| bitsOf .w32 zb : ℕ) : ℤ)) r := by
  have hhalf : ∀ (hi : Bool) (rp : Val 𝕜),
      (do let a ← va.half .w16 hi; let b ← vb.half .w16 hi
          if b = .int 0 then pure a else if a = .int 0 then pure b
          else pure (.int (bitsOf .w16 (← a.bits? .w16) ||| bitsOf .w16 (← b.bits? .w16) : ℕ))) = some rp →
      let xa : ℕ := if hi then za.toNat / 2 ^ 16 else za.toNat % 2 ^ 16
      let xb : ℕ := if hi then zb.toNat / 2 ^ 16 else zb.toNat % 2 ^ 16
      Val.Agree .w16 (.int ((xa ||| xb : ℕ) : ℤ)) rp ∧ ((xa ||| xb : ℕ) : ℤ) < 2 ^ Width.w16.bits := by
    intro hi rp hrp
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hrp
    obtain ⟨ca, hca, cb, hcb, hif⟩ := hrp
    have hma := ha.half_agree (w := .w32) (h := .w16) rfl hfa hi
    have hmb := hb.half_agree (w := .w32) (h := .w16) rfl hfb hi
    rw [hca] at hma; rw [hcb] at hmb
    have hza_lt : za.toNat < 2 ^ 32 := by simp only [Width.bits] at hfa; omega
    have hzb_lt : zb.toNat < 2 ^ 32 := by simp only [Width.bits] at hfb; omega
    have hca_eq : (if hi then za / 2 ^ Width.w16.bits % 2 ^ Width.w16.bits else za % 2 ^ Width.w16.bits) =
        ((if hi then za.toNat / 2 ^ 16 else za.toNat % 2 ^ 16 : ℕ) : ℤ) := by
      cases hi <;> simp only [Width.bits, ↓reduceIte, Bool.false_eq_true] <;> omega
    have hcb_eq : (if hi then zb / 2 ^ Width.w16.bits % 2 ^ Width.w16.bits else zb % 2 ^ Width.w16.bits) =
        ((if hi then zb.toNat / 2 ^ 16 else zb.toNat % 2 ^ 16 : ℕ) : ℤ) := by
      cases hi <;> simp only [Width.bits, ↓reduceIte, Bool.false_eq_true] <;> omega
    simp only [Val.half, hca_eq] at hma
    simp only [Val.half, hcb_eq] at hmb
    set xa : ℕ := if hi then za.toNat / 2 ^ 16 else za.toNat % 2 ^ 16
    set xb : ℕ := if hi then zb.toNat / 2 ^ 16 else zb.toNat % 2 ^ 16
    have hxa_lt : xa < 2 ^ 16 := by cases hi <;> dsimp [xa] <;> omega
    have hxb_lt : xb < 2 ^ 16 := by cases hi <;> dsimp [xb] <;> omega
    have hor_lt : (xa ||| xb) < 2 ^ 16 := Nat.or_lt_two_pow hxa_lt hxb_lt
    refine ⟨?_, by exact_mod_cast hor_lt⟩
    split_ifs at hif with hb0 ha0
    · subst hb0
      simp only [Option.some.injEq] at hif; subst hif
      have hxb0 : xb = 0 := by
        have hbits := hmb.1.bits_eq
        simp only [Val.bits?, Option.some.injEq] at hbits; omega
      rw [hxb0, Nat.or_zero]; exact hma.1
    · subst ha0
      simp only [Option.some.injEq] at hif; subst hif
      have hxa0 : xa = 0 := by
        have hbits := hma.1.bits_eq
        simp only [Val.bits?, Option.some.injEq] at hbits; omega
      rw [hxa0, Nat.zero_or]; exact hmb.1
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hif
      obtain ⟨ba, hba, bb, hbb, rfl⟩ := hif
      have hba_eq : ba = (xa : ℤ) := by
        have := hma.1.bits_eq; simp only [Val.bits?, hba, Option.some.injEq] at this; exact this.symm
      have hbb_eq : bb = (xb : ℤ) := by
        have := hmb.1.bits_eq; simp only [Val.bits?, hbb, Option.some.injEq] at this; exact this.symm
      subst hba_eq; subst hbb_eq
      have hba_b : bitsOf .w16 (xa : ℤ) = xa := by simp [bitsOf, Width.bits]; omega
      have hbb_b : bitsOf .w16 (xb : ℤ) = xb := by simp [bitsOf, Width.bits]; omega
      rw [hba_b, hbb_b]; exact .refl .w16 _
  unfold orHalves at hor
  simp only [Width.half?, Option.bind_eq_bind, Option.bind_some] at hor
  obtain ⟨rlo, hrlo, hor⟩ := Option.bind_eq_some_iff.mp hor
  obtain ⟨rhi, hrhi, hcomb⟩ := Option.bind_eq_some_iff.mp hor
  have ⟨hlo_ag, hlo_lt⟩ := hhalf false rlo hrlo
  have ⟨hhi_ag, hhi_lt⟩ := hhalf true rhi hrhi
  simp only [Bool.false_eq_true, ↓reduceIte] at hlo_ag hlo_lt
  simp only [↓reduceIte] at hhi_ag hhi_lt
  have hza_lt : za.toNat < 2 ^ 32 := by simp only [Width.bits] at hfa; omega
  have hzb_lt : zb.toNat < 2 ^ 32 := by simp only [Width.bits] at hfb; omega
  have hsplit : (((za.toNat % 2 ^ 16 ||| zb.toNat % 2 ^ 16 : ℕ) : ℤ) +
      ((za.toNat / 2 ^ 16 ||| zb.toNat / 2 ^ 16 : ℕ) : ℤ) * 2 ^ Width.w16.bits) =
      ((bitsOf .w32 za ||| bitsOf .w32 zb : ℕ) : ℤ) := by
    have hbza : bitsOf .w32 za = za.toNat := by simp [bitsOf, Width.bits]; omega
    have hbz_b : bitsOf .w32 zb = zb.toNat := by simp [bitsOf, Width.bits]; omega
    rw [hbza, hbz_b, Width.bits]
    exact_mod_cast nat_or_split16 hza_lt hzb_lt
  rw [← hsplit]
  cases rlo with
  | int zl =>
    cases rhi with
    | int zh =>
      simp only [Option.pure_def, Option.some.injEq] at hcomb; subst hcomb
      have hzl : zl = ((za.toNat % 2 ^ 16 ||| zb.toNat % 2 ^ 16 : ℕ) : ℤ) := by
        have := hlo_ag.bits_eq; simp only [Val.bits?, Option.some.injEq] at this; exact this.symm
      have hzh : zh = ((za.toNat / 2 ^ 16 ||| zb.toNat / 2 ^ 16 : ℕ) : ℤ) := by
        have := hhi_ag.bits_eq; simp only [Val.bits?, Option.some.injEq] at this; exact this.symm
      rw [hzl, hzh]; exact .refl .w32 _
    | num _ _ | pair _ _ =>
      simp only [Option.pure_def, Option.some.injEq] at hcomb; subst hcomb
      exact .intPair .w32 .w16 rfl hlo_ag hhi_ag ⟨Nat.cast_nonneg _, hlo_lt⟩ ⟨Nat.cast_nonneg _, hhi_lt⟩
  | num _ _ | pair _ _ =>
    simp only [Option.pure_def, Option.some.injEq] at hcomb; subst hcomb
    exact .intPair .w32 .w16 rfl hlo_ag hhi_ag ⟨Nat.cast_nonneg _, hlo_lt⟩ ⟨Nat.cast_nonneg _, hhi_lt⟩

private theorem laneBin_pair_num32_none (op : IBin) (l hi : Val 𝕜) (x : ExtReal 𝕜) :
    laneBin op .w32 (.pair l hi) (.num .fp32 x) = none := by
  unfold laneBin
  cases hg : laneWidth? (.pair l hi) (.num .fp32 x) with
  | none => rfl
  | some g => cases g <;> simp [Val.lanes, laneLogic]

private theorem laneBin_num32_pair_none (op : IBin) (x : ExtReal 𝕜) (l hi : Val 𝕜) :
    laneBin op .w32 (.num .fp32 x) (.pair l hi) = none := by
  unfold laneBin
  cases hg : laneWidth? (.num .fp32 x) (.pair l hi) with
  | none => rfl
  | some g => cases g <;> simp [Val.lanes, laneLogic]

private theorem exec_ibin_logic32_float_scratch
    {L : Launch 𝕜} {tid : Nat} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {op : IBin} (hop : op = .and ∨ op = .or ∨ op = .xor)
    {d : Reg B32} {a b : Operand B32} {ua ub : Val 𝕜}
    (haga : Val.Agree .w32 ua (th.eval a)) (hagb : Val.Agree .w32 ub (th.eval b))
    (hua : (∃ z, ua = .int z) ∨ (∃ x, ua = .num .fp32 x))
    (hub : (∃ z, ub = .int z) ∨ (∃ x, ub = .num .fp32 x))
    (hflt : (∃ x, ua = .num .fp32 x) ∨ (∃ x, ub = .num .fp32 x))
    (h : exec L tid (.ibin op ⟨.b, .w32⟩ d a b) th sh = .next th' sh') :
    Scratch.run (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [ua, ub] =
      some (th'.regs.get d) ∧ (th'.regs.get d).IntFits .w32 := by
  have hev1 : (Scratch.thread [ua, ub]).eval (Scratch.r 1 : Operand B32) = ua := rfl
  have hev2 : (Scratch.thread [ua, ub]).eval (Scratch.r 2 : Operand B32) = ub := rfl
  have hbits_a : (th.eval a).bits? .w32 = ua.bits? .w32 := haga.bits_eq.symm
  have hbits_b : (th.eval b).bits? .w32 = ub.bits? .w32 := hagb.bits_eq.symm
  simp only [exec] at h
  split at h
  · rename_i r' hr'
    rcases hflt with ⟨xa, rfl⟩ | ⟨xb, rfl⟩
    · rw [haga.eq_of_num] at hr'; cases th.eval b <;> simp [orHalves, Val.half] at hr'
    · rw [hagb.eq_of_num] at hr'; cases th.eval a <;> simp [orHalves, Val.half] at hr'
  · simp only [withIntOr] at h
    have hex_sc : exec Scratch.launch 0 (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2))
        (Scratch.thread [ua, ub]) Scratch.shared =
        .next ((Scratch.thread [ua, ub]).set ⟨0⟩ (th'.regs.get d)).next Scratch.shared := by
      cases hba : ua.bits? .w32 with
      | some za =>
        cases hbb : ub.bits? .w32 with
        | some zb =>
          rw [hbits_a, hba, hbits_b, hbb] at h
          obtain ⟨r0, hr0, h⟩ := withSome_next h
          cases h
          simp only [exec, hev1, hev2]
          split
          · rename_i r1 hr1
            rcases hflt with ⟨xa, rfl⟩ | ⟨xb, rfl⟩
            · cases ub <;> simp [orHalves, Val.half] at hr1
            · cases ua <;> simp [orHalves, Val.half] at hr1
          · simp only [withIntOr, hev1, hev2, hba, hbb, hr0, withSome,
              Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self]
        | none =>
          rw [hbits_a, hba, hbits_b, hbb] at h
          obtain ⟨r', hr', h⟩ := withSome_next h
          cases h
          have heq_a : th.eval a = ua := by
            rcases hua with ⟨za', rfl⟩ | ⟨xa, rfl⟩
            · cases hva : th.eval a with
              | int z =>
                have := haga.bits_eq; simp [Val.bits?, hva] at this; rw [this]
              | num _ _ => rw [hva] at haga; cases haga
              | pair l hi =>
                rcases hflt with ⟨_, hc⟩ | ⟨xb, rfl⟩
                · cases hc
                · rw [hva, hagb.eq_of_num, laneBin_pair_num32_none] at hr'; cases hr'
            · exact haga.eq_of_num
          have heq_b : th.eval b = ub := by
            rcases hub with ⟨zb', rfl⟩ | ⟨xb, rfl⟩
            · simp [Val.bits?] at hbb
            · exact hagb.eq_of_num
          rw [heq_a, heq_b] at hr'
          simp only [exec, hev1, hev2]
          split
          · rename_i r1 hr1
            rcases hflt with ⟨xa, rfl⟩ | ⟨xb, rfl⟩
            · cases ub <;> simp [orHalves, Val.half] at hr1
            · cases ua <;> simp [orHalves, Val.half] at hr1
          · simp only [withIntOr, hev1, hev2, hba, hbb, hr', withSome,
              Thread.next, Thread.set, RegFile.get_set_self]
      | none =>
        rw [hbits_a, hba] at h
        obtain ⟨r', hr', h⟩ := withSome_next h
        cases h
        have heq_a : th.eval a = ua := by
          rcases hua with ⟨za', rfl⟩ | ⟨xa, rfl⟩
          · simp [Val.bits?] at hba
          · exact haga.eq_of_num
        have heq_b : th.eval b = ub := by
          rcases hub with ⟨zb', rfl⟩ | ⟨xb, rfl⟩
          · cases hvb : th.eval b with
            | int z =>
              have := hagb.bits_eq; simp [Val.bits?, hvb] at this; rw [this]
            | num _ _ => rw [hvb] at hagb; cases hagb
            | pair l hi =>
              rcases hua with ⟨za', rfl⟩ | ⟨xa, rfl⟩
              · simp [Val.bits?] at hba
              · rw [heq_a, hvb, laneBin_num32_pair_none] at hr'; cases hr'
          · exact hagb.eq_of_num
        rw [heq_a, heq_b] at hr'
        simp only [exec, hev1, hev2]
        split
        · rename_i r1 hr1
          rcases hflt with ⟨xa, rfl⟩ | ⟨xb, rfl⟩
          · cases ub <;> simp [orHalves, Val.half] at hr1
          · cases ua <;> simp [orHalves, Val.half] at hr1
        · simp only [withIntOr, hev1, hba, hr', withSome,
            Thread.next, Thread.set, RegFile.get_set_self]
    refine ⟨?_, ?_⟩
    · simp [Scratch.run, hex_sc, Thread.next, Thread.set, RegFile.get_set_self]
    · exact (exec_ibin_logic32_scalar_intFits hop hua hub hex_sc
        (by simp [Thread.next, Thread.set, RegFile.get_set_self])).2

/-- Value-level soundness of 32-bit bitwise logic (`and.b32`, `or.b32`, `xor.b32`) on ANY scalar
32-bit values (integers or `f32` floats, including sign-bit `copysign`, `fabs`, `fneg`). -/
theorem step_ibin_logic32_val {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {r : SymRegs} {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    {op : IBin} (hop : op = .and ∨ op = .or ∨ op = .xor)
    {d : Reg B32} {a b : Operand B32}
    (hr : r.DescribesVal envV M₀ th.regs) (hbase : r.BaseReadsVal envV M₀ th)
    (ha : isScalar32ValTerm (r.opnd a) = true) (hb : isScalar32ValTerm (r.opnd b) = true)
    (h : exec L tid (.ibin op ⟨.b, .w32⟩ d a b) th sh = .next th' sh') :
    (r.set B32 d.idx (SymTerm.mk2 (.ibin op ⟨.b, .w32⟩) (r.opnd a) (r.opnd b))).DescribesVal envV M₀ th'.regs := by
  have hra := hr.opnd hbase a
  have hrb := hr.opnd hbase b
  have hne_a := isScalar32ValTerm_ne_unknown ha
  have hne_b := isScalar32ValTerm_ne_unknown hb
  have h_eval_mk2 : ∀ u, (SymTerm.mk2 (.ibin op ⟨.b, .w32⟩) (r.opnd a) (r.opnd b)).evalVal envV M₀ = some u →
      (SymTerm.app2 (.ibin op ⟨.b, .w32⟩) (r.opnd a) (r.opnd b)).evalVal envV M₀ = some u := by
    intro u hu
    generalize h1 : r.opnd a = ta at hu hne_a ⊢
    generalize h2 : r.opnd b = tb at hu hne_b ⊢
    cases ta with
    | unknown => exact absurd rfl hne_a
    | const za =>
      cases tb with
      | unknown => exact absurd rfl hne_b
      | const zb =>
        simp only [SymTerm.mk2] at hu
        cases hev : Fn2.eval (.ibin op ⟨.b, .w32⟩) za zb with
        | none => rw [hev] at hu; simp [Fn2.isData, SymTerm.evalVal] at hu
        | some z =>
          rw [hev] at hu
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some,
            Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, hev, Option.map_some] at hu ⊢
          exact hu
      | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
        rcases hop with rfl | rfl | rfl <;>
          (simp only [SymTerm.mk2, reduceCtorEq, or_self, ↓reduceIte] at hu; exact hu)
    | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
      cases tb with
      | unknown => exact absurd rfl hne_b
      | const _ | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
        rcases hop with rfl | rfl | rfl <;>
          (simp only [SymTerm.mk2, reduceCtorEq, or_self, ↓reduceIte] at hu; exact hu)
  have hdir : ReadsValDirect envV M₀ B32 (SymTerm.mk2 (.ibin op ⟨.b, .w32⟩) (r.opnd a) (r.opnd b))
      (th'.regs.get d) := by
    intro u hu
    have hu' := h_eval_mk2 u hu
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu'
    obtain ⟨ua, hua, ub, hub, hf⟩ := hu'
    obtain ⟨haga, hfita⟩ := hra.direct ua hua
    obtain ⟨hagb, hfitb⟩ := hrb.direct ub hub
    have hsa := isScalar32ValTerm_eval ha hua
    have hsb := isScalar32ValTerm_eval hb hub
    rcases hsa with ⟨za, rfl⟩ | ⟨xa, rfl⟩ <;> rcases hsb with ⟨zb, rfl⟩ | ⟨xb, rfl⟩
    · simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_eq_some_iff] at hf
      obtain ⟨zres, ⟨araw, haraw, rfl⟩, rfl⟩ := hf
      have hba : (th.eval a).bits? .w32 = some za := by simpa [Val.bits?] using haga.bits_eq.symm
      have hbb : (th.eval b).bits? .w32 = some zb := by simpa [Val.bits?] using hagb.bits_eq.symm
      have haraw_eq : araw = ((match op with
          | .and => bitsOf .w32 za &&& bitsOf .w32 zb
          | .or => bitsOf .w32 za ||| bitsOf .w32 zb
          | .xor => bitsOf .w32 za ^^^ bitsOf .w32 zb
          | _ => 0 : ℕ) : ℤ) ∧ 0 ≤ araw ∧ araw < 2 ^ Width.w32.bits := by
        have ha_lt : bitsOf .w32 za < 2 ^ 32 := by simp [bitsOf, Width.bits]; omega
        have hb_lt : bitsOf .w32 zb < 2 ^ 32 := by simp [bitsOf, Width.bits]; omega
        rcases hop with rfl | rfl | rfl
        · simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.some.injEq] at haraw
          rcases haraw with rfl
          refine ⟨rfl, Nat.cast_nonneg _, ?_⟩
          have hlt : (bitsOf .w32 za &&& bitsOf .w32 zb) < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left ha_lt
          exact_mod_cast hlt
        · simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.some.injEq] at haraw
          rcases haraw with rfl
          refine ⟨rfl, Nat.cast_nonneg _, ?_⟩
          have hlt := Nat.or_lt_two_pow ha_lt hb_lt
          exact_mod_cast hlt
        · simp only [IBin.eval, ITy.read, reduceCtorEq, ↓reduceIte, Option.some.injEq] at haraw
          rcases haraw with rfl
          refine ⟨rfl, Nat.cast_nonneg _, ?_⟩
          have hlt := Nat.xor_lt_two_pow ha_lt hb_lt
          exact_mod_cast hlt
      have hmod_eq : araw % 2 ^ Width.w32.bits = araw := Int.emod_eq_of_lt haraw_eq.2.1 haraw_eq.2.2
      simp only [exec] at h
      split at h
      · rename_i r' hr'
        cases h; simp only [Thread.next, Thread.set, RegFile.get_set_self]
        split at hr'
        · cases hr'
        · split_ifs at hr' with hor_op
          subst hor_op
          have hag := orHalves_w32_agree haga hfita hagb hfitb hr'
          rw [hmod_eq, haraw_eq.1]; exact ⟨hag, by rw [← haraw_eq.1]; exact haraw_eq.2⟩
      · simp only [ITy.read, reduceCtorEq, ↓reduceIte] at haraw
        simp only [withIntOr, hba, hbb, withSome, ITy.read, reduceCtorEq, ↓reduceIte] at h
        rw [haraw] at h
        cases h; simp only [Thread.next, Thread.setInt, Thread.set, RegFile.get_set_self]
        rw [hmod_eq]
        exact ⟨.refl .w32 _, haraw_eq.2⟩
    · have hrun : Fn2.evalVal envV M₀ (.ibin op ⟨.b, .w32⟩) (.int za) (.num .fp32 xb) =
          Scratch.run (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [.int za, .num .fp32 xb] := rfl
      obtain ⟨hsc, hfit_r⟩ := exec_ibin_logic32_float_scratch hop haga hagb
        (Or.inl ⟨za, rfl⟩) (Or.inr ⟨xb, rfl⟩) (Or.inr ⟨xb, rfl⟩) h
      rw [hrun, hsc, Option.some.injEq] at hf; subst hf
      exact ⟨.refl .w32 _, hfit_r⟩
    · have hrun : Fn2.evalVal envV M₀ (.ibin op ⟨.b, .w32⟩) (.num .fp32 xa) (.int zb) =
          Scratch.run (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [.num .fp32 xa, .int zb] := rfl
      obtain ⟨hsc, hfit_r⟩ := exec_ibin_logic32_float_scratch hop haga hagb
        (Or.inr ⟨xa, rfl⟩) (Or.inl ⟨zb, rfl⟩) (Or.inl ⟨xa, rfl⟩) h
      rw [hrun, hsc, Option.some.injEq] at hf; subst hf
      exact ⟨.refl .w32 _, hfit_r⟩
    · have hrun : Fn2.evalVal envV M₀ (.ibin op ⟨.b, .w32⟩) (.num .fp32 xa) (.num .fp32 xb) =
          Scratch.run (.ibin op ⟨.b, .w32⟩ ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [.num .fp32 xa, .num .fp32 xb] := rfl
      obtain ⟨hsc, hfit_r⟩ := exec_ibin_logic32_float_scratch hop haga hagb
        (Or.inr ⟨xa, rfl⟩) (Or.inr ⟨xb, rfl⟩) (Or.inl ⟨xa, rfl⟩) h
      rw [hrun, hsc, Option.some.injEq] at hf; subst hf
      exact ⟨.refl .w32 _, hfit_r⟩
  have hbits : ReadsVal envV M₀ B32 (SymTerm.mk2 (.ibin op ⟨.b, .w32⟩) (r.opnd a) (r.opnd b)) (th'.regs.get d) := by
    cases hmk : SymTerm.mk2 (.ibin op ⟨.b, .w32⟩) (r.opnd a) (r.opnd b) with
    | const z =>
      have ⟨hag, hfit⟩ := hdir (.int z) (by rw [hmk]; rfl)
      cases hval_d : th'.regs.get d with
      | int z' =>
        have hzeq : z' = z := by
          have := hag.bits_eq; simp [Val.bits?, hval_d] at this; exact this.symm
        rw [hzeq]; exact readsVal_const_int envV M₀ .w32 z hfit
      | num _ _ =>
        rw [hval_d] at hag; exact absurd hag (by intro hc; cases hc)
      | pair lo hi =>
        rw [hval_d] at hag
        refine ⟨by rw [← hmk, ← hval_d]; exact hdir, ?_, ?_, ?_⟩
        · intro c hc u hu
          simp only [Val.half, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          simp only [SymTerm.mk1, Fn1.eval, PackTy.part, SymTerm.evalVal, Option.some.injEq] at hu
          subst hu
          have hm := hag.half_agree (w := .w32) (h := .w16) rfl hfit false
          simpa [Val.half] using hm
        · intro c hc u hu
          simp only [Val.half, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          simp only [SymTerm.mk1, Fn1.eval, PackTy.part, SymTerm.evalVal, Option.some.injEq] at hu
          subst hu
          have hm := hag.half_agree (w := .w32) (h := .w16) rfl hfit true
          simpa [Val.half] using hm
        · intro c hc u hu
          have hch := hag.chop_agree (sw := .w32) (st := .w16) hfit
          rw [hc] at hch
          have hchU : Val.chop (𝕜 := 𝕜) .w32 .w16 (.int z) = some (.int (z % 2 ^ Width.w16.bits)) := by
            simp [Val.chop, Width.halves, Width.bits, Val.half]
          rw [hchU] at hch
          simp only [Width.bits, Nat.reduceLeDiff, ↓reduceIte] at hch
          have hmk_tr : SymTerm.mk1 trunc16Fn (.const z) = .app1 trunc16Fn (.const z) := rfl
          rw [hmk_tr] at hu
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_some] at hu
          have htr_val : Fn1.evalVal M₀ trunc16Fn (.int z) = some (.int (z % 2 ^ Width.w16.bits)) := by
            have hev1 : (Scratch.thread ([.int z] : List (Val 𝕜))).eval (Scratch.r 1 : Operand B32) = .int z := rfl
            simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, hev1, Val.chop_self,
              withSome, Val.bits?, ITy.widen, CTy.ity, CTy.width, Thread.next, Thread.set,
              RegFile.get_set_self, Width.bits]
          rw [htr_val, Option.some.injEq] at hu; subst hu
          exact hch
    | unknown => exact ReadsVal.unknown envV M₀ B32 _
    | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
      have hmk' : SymTerm.mk2 (.ibin op ⟨.b, .w32⟩) (r.opnd a) (r.opnd b) =
          .app2 (.ibin op ⟨.b, .w32⟩) (r.opnd a) (r.opnd b) := by
        generalize h1 : r.opnd a = ta at hne_a hmk ⊢
        generalize h2 : r.opnd b = tb at hne_b hmk ⊢
        cases ta with
        | unknown => exact absurd rfl hne_a
        | const z1 =>
          cases tb with
          | unknown => exact absurd rfl hne_b
          | const z2 =>
            simp only [SymTerm.mk2] at hmk
            cases hev : Fn2.eval (.ibin op ⟨.b, .w32⟩) z1 z2 <;>
              simp [hev, Fn2.isData] at hmk
          | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
            rcases hop with rfl | rfl | rfl <;>
              simp only [SymTerm.mk2, reduceCtorEq, or_self, ↓reduceIte]
        | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
          cases tb with
          | unknown => exact absurd rfl hne_b
          | const _ | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ =>
            rcases hop with rfl | rfl | rfl <;>
              simp only [SymTerm.mk2, reduceCtorEq, or_self, ↓reduceIte]
      rw [hmk'] at hmk
      cases hmk
      all_goals (
        change ReadsValBits envV M₀ .w32 _ _
        apply readsValBits_of_app1_eq
        · rw [← hmk']; exact hdir
        · intro _
          exact ⟨by rcases hop with rfl | rfl | rfl <;> simp [SymTerm.mk1, SymTerm.halfOfOr],
                 by rcases hop with rfl | rfl | rfl <;> simp [SymTerm.mk1, SymTerm.halfOfOr],
                 by rcases hop with rfl | rfl | rfl <;> simp [SymTerm.mk1, SymTerm.halfOfOr]⟩
        · intro h'; cases h'
        · intro h'; cases h')
  have hframe := frame_of_exec_single (i := .ibin op ⟨.b, .w32⟩ d a b) (d := d) rfl h
  intro τ' k
  simp only [SymRegs.get_set]
  split
  · rename_i heq; obtain ⟨rfl, rfl⟩ := heq; exact hbits
  · rename_i hne
    rw [hframe τ' k (fun heq => hne (by rcases heq with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩))]
    exact hr τ' k

end PureIntOps

/-! ## 4. Universal Collective-Free & Async-Free `CTAAuxSound` (`Stmt.isNoCollAsync`) -/

section NoCollAsync
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- Computable check that an instruction is neither a warp/CTA collective nor an async-queue
producer (`inflight` stays invariant and `collective? = none`). -/
def instrIsNoCollAsync : Instr → Bool
  | .shfl .. | .elect .. | .warpSync .. | .vote .. | .ballot .. | .redux ..
  | .ldmatrix .. | .stmatrix .. | .bar .. | .mmaSync .. | .wgmma .. | .wgmmaFence | .wgmmaCommit
  | .wgmmaWait _ | .tcAlloc .. | .tcDealloc .. | .tcRelinquish _ | .tcLd .. | .tcSt .. | .tcWait _
  | .clusterArrive _ | .clusterWait
  | .cpAsyncBulk .. | .tmaLoad .. | .tmaStore .. | .bulkReduce .. | .bulkStore ..
  | .cpAsync .. | .cpAsyncArrive .. | .cpAsyncCommit | .bulkCommit
  | .tcMma .. | .tcCp .. | .tcCommit .. | .cpAsyncBulkCluster .. | .clcTryCancel .. => false
  | _ => true

/-- Computable check that every instruction anywhere in structured statement `s : Stmt` satisfies
`instrIsNoCollAsync`. -/
def stmtIsNoCollAsync : Stmt → Bool
  | .skip => true
  | .instr g => instrIsNoCollAsync g.instr
  | .seq s₁ s₂ => stmtIsNoCollAsync s₁ && stmtIsNoCollAsync s₂
  | .ite _ s₁ s₂ => stmtIsNoCollAsync s₁ && stmtIsNoCollAsync s₂
  | .doWhile b _ => stmtIsNoCollAsync b

theorem collective?_none_of_isNoCollAsync {i : Instr} (h : instrIsNoCollAsync i = true) :
    i.collective? = none := by
  cases i <;> simp_all [instrIsNoCollAsync, Instr.collective?]

theorem exec_inflight_eq_of_isNoCollAsync {L : Launch 𝕜} {tid : Nat} {i : Instr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hnc : instrIsNoCollAsync i = true)
    (h : exec L tid i th sh = .next th' sh') :
    sh'.inflight = sh.inflight := by
  cases i
  all_goals try (simp [instrIsNoCollAsync] at hnc; done)
  case st sp t w a v =>
    simp only [exec, withSome] at h
    (repeat' split at h) <;> (try (cases h; done))
    rename_i hwr
    cases h; simp only [CTAShared.write] at hwr
    split at hwr <;> cases hwr <;> rfl
  case stv sp t w a vs =>
    have hfold : ∀ (xs : List (Nat × Val 𝕜)) (sp' : Space) (q sz : Nat) (w' : Width) (sh0 sh1 : CTAShared 𝕜),
        xs.foldlM (fun sh (i, x) => sh.write sp' (q + i * sz) w' x) sh0 = some sh1 →
        sh1.inflight = sh0.inflight := by
      intro xs sp' q sz w'
      induction xs with
      | nil => intro sh0 sh1 hf; simp at hf; subst hf; rfl
      | cons p rest ih =>
        intro sh0 sh1 hf
        simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
        obtain ⟨sh_mid, h1, h2⟩ := hf
        have hmid : sh_mid.inflight = sh0.inflight := by
          simp only [CTAShared.write] at h1; split at h1 <;> cases h1 <;> rfl
        exact (ih _ _ h2).trans hmid
    simp only [exec, withSome] at h
    (repeat' split at h) <;> (try (cases h; done))
    rename_i hwr; cases h; exact hfold _ _ _ _ _ _ _ hwr
  case atom sp op t d a vs u =>
    have hfold : ∀ (xs : List (Nat × Val 𝕜)) (sp' : Space) (q sz : Nat) (w' : Width) (sh0 sh1 : CTAShared 𝕜),
        xs.foldlM (fun sh (i, x) => sh.write sp' (q + i * sz) w' x) sh0 = some sh1 →
        sh1.inflight = sh0.inflight := by
      intro xs sp' q sz w'
      induction xs with
      | nil => intro sh0 sh1 hf; simp at hf; subst hf; rfl
      | cons p rest ih =>
        intro sh0 sh1 hf
        simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
        obtain ⟨sh_mid, h1, h2⟩ := hf
        have hmid : sh_mid.inflight = sh0.inflight := by
          simp only [CTAShared.write] at h1; split at h1 <;> cases h1 <;> rfl
        exact (ih _ _ h2).trans hmid
    simp only [exec, withSome] at h
    (repeat' split at h) <;> (try (cases h; done))
    rename_i hwr; cases h; exact hfold _ _ _ _ _ _ _ hwr
  all_goals
    simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
    (repeat' split at h) <;> (cases h; try rfl)

set_option maxHeartbeats 800000 in
/-- Every non-`ret` instruction leaves `th.status` unchanged! -/
theorem exec_status_eq_of_ne_ret {L : Launch 𝕜} {tid : Nat} {i : Instr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hne : i ≠ .ret) (h : exec L tid i th sh = .next th' sh') :
    th'.status = th.status := by
  have hfold : ∀ {w : Width} (ds : List (Reg (.bits w))) (vs : List (Val 𝕜)) (th0 : Thread 𝕜),
      ((ds.zip vs).foldl (fun th (p : Reg (.bits w) × Val 𝕜) =>
        { th with regs := th.regs.set p.1 p.2 }) th0).status = th0.status := by
    intro w ds
    induction ds with
    | nil => intro vs th0; simp
    | cons d rest ih =>
      intro vs th0
      cases vs with
      | nil => rfl
      | cons v vs => simp only [List.zip_cons_cons, List.foldl_cons, ih]
  have hopt : ∀ {τ : Ty} (o : Option (Reg τ)) (v : τ.Holds 𝕜) (th0 : Thread 𝕜),
      (th0.setOpt o v).status = th0.status := fun o _ _ => by cases o <;> rfl
  cases i
  case ret => exact absurd rfl hne
  all_goals simp only [exec, withInt, withIntOr, withAddr, withSome, withCell] at h
  all_goals (repeat' split at h) <;> (cases h; try rfl)
  all_goals simp only [Thread.next, Thread.set, hfold, hopt]

theorem execG_inflight_eq_of_isNoCollAsync {L : Launch 𝕜} {tid : Nat} {gi : GInstr}
    {th th' : Thread 𝕜} {sh sh' : CTAShared 𝕜}
    (hnc : instrIsNoCollAsync gi.instr = true)
    (h : execG L tid gi th sh = .next th' sh') :
    sh'.inflight = sh.inflight := by
  rcases execG_next_full h with ⟨_, th'', he, _⟩ | ⟨_, _, rfl⟩
  · exact exec_inflight_eq_of_isNoCollAsync hnc he
  · rfl

theorem sexec_preserves_isNoCollAsync {L : Launch 𝕜} {tid : Nat}
    {st st' : SThread 𝕜} {sh sh' : CTAShared 𝕜}
    (hcont : ∀ s ∈ st.cont, stmtIsNoCollAsync s = true)
    (hstep : sexec L tid st sh = some (.next st' sh')) :
    (∀ s ∈ st'.cont, stmtIsNoCollAsync s = true) ∧ sh'.inflight = sh.inflight := by
  cases st with
  | mk th cont =>
    cases cont with
    | nil => simp [sexec] at hstep
    | cons hd tl =>
      have hhd : stmtIsNoCollAsync hd = true := hcont hd List.mem_cons_self
      have htl : ∀ s ∈ tl, stmtIsNoCollAsync s = true := fun s hs => hcont s (List.mem_cons_of_mem _ hs)
      cases hd with
      | skip =>
        simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        exact ⟨htl, rfl⟩
      | instr gi =>
        simp only [sexec] at hstep
        split at hstep
        · cases hstep
        · cases hge : execG L tid gi th sh with
          | next th1 sh1 =>
            rw [hge] at hstep
            simp only [Option.some.injEq, SOutcome.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            exact ⟨htl, execG_inflight_eq_of_isNoCollAsync hhd hge⟩
          | block | wrong _ => rw [hge] at hstep; cases hstep
      | seq s₁ s₂ =>
        simp only [stmtIsNoCollAsync, Bool.and_eq_true] at hhd
        simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨fun s hs => ?_, rfl⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hhd.1
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact hhd.2
          · exact htl s hs
      | ite c s₁ s₂ =>
        simp only [stmtIsNoCollAsync, Bool.and_eq_true] at hhd
        simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨fun s hs => ?_, rfl⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · split_ifs <;> [exact hhd.1; exact hhd.2]
        · exact htl s hs
      | doWhile b c =>
        simp only [sexec, Option.some.injEq, SOutcome.next.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨fun s hs => ?_, rfl⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hhd
        · rcases List.mem_cons.mp hs with rfl | hs
          · simpa [stmtIsNoCollAsync] using hhd
          · exact htl s hs

/-- Strengthen any `ThreadSim` for a collective-free, async-free `body` with the continuation
invariant `∀ s ∈ st.cont, stmtIsNoCollAsync s = true`. -/
def withNoCollAsync {L : Launch 𝕜} {tid : Nat} {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Nat → Width → Prop} {W_all : List SymGlobalWrite} {body : Stmt}
    (hbody : stmtIsNoCollAsync body = true)
    (sim : ThreadSim L tid envV M₀ R_env W_all body) :
    ThreadSim L tid envV M₀ R_env W_all body where
  State := sim.State
  init := sim.init
  inv σ st := sim.inv σ st ∧ ∀ s ∈ st.cont, stmtIsNoCollAsync s = true
  execd := sim.execd
  init_inv rf := ⟨sim.init_inv rf, fun s hs => by simp only [List.mem_singleton] at hs; subst hs; exact hbody⟩
  init_execd := sim.init_execd
  step_sound σ st st' sh sh' hinv hstat hreads hstep := by
    obtain ⟨σ', ops, hinv', hglob', hops, hexecd⟩ := sim.step_sound σ st st' sh sh' hinv.1 hstat hreads hstep
    exact ⟨σ', ops, ⟨hinv', (sexec_preserves_isNoCollAsync hinv.2 hstep).1⟩, hglob', hops, hexecd⟩
  bar_resume σ st b hinv hbar := ⟨sim.bar_resume σ st b hinv.1 hbar, hinv.2⟩
  done_complete σ st hinv := sim.done_complete σ st hinv.1

/-- Universal `CTAAuxSound` builder for ANY collective-free, async-free PTX kernel (`stmtIsNoCollAsync body = true`). -/
def ctaAuxSound_of_noCollAsync {n : Nat} {L : Launch 𝕜}
    {envV : Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Fin n → Nat → Width → Prop} {W_all : Fin n → List SymGlobalWrite} {body : Stmt}
    (hbody : stmtIsNoCollAsync body = true)
    (sim : ∀ i : Fin n, ThreadSim L i.val (envV i) M₀ (R_env i) (W_all i) body) :
    CTAAuxSound L envV M₀ R_env W_all body (fun i => withNoCollAsync hbody (sim i)) :=
  CTAAuxSound.ofNoWarpAsync
    (fun _ _ _ g _ hinv hcont =>
      collective?_none_of_isNoCollAsync (hinv.2 (.instr g) (by rw [hcont]; exact List.mem_cons_self)))
    (fun s i _ t' sh' hinv hinf hstep => by
      unfold SCTAConfig.step? at hstep
      split at hstep
      · exact (sexec_preserves_isNoCollAsync hinv.2 hstep).2.trans hinf
      · cases hstep)

/-- `ctaAuxSound_of_noCollAsync` keeps `inflight = []`, discharging `sgrid_finished_finalMem_sound_of_noClc`'s
non-CLC obligation unconditionally. -/
theorem noClc_of_ctaAuxSound_of_noCollAsync {m n : Nat} {L : Launch 𝕜}
    {envV : Fin m → Fin n → Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {R_env : Fin m → Fin n → Nat → Width → Prop} {W_all : Fin m → Fin n → List SymGlobalWrite} {body : Stmt}
    (hbody : stmtIsNoCollAsync body = true)
    (sim : ∀ (c : Fin m) (i : Fin n), ThreadSim (L.cta c.val) i.val (envV c i) M₀ (R_env c i) (W_all c i) body) :
    ∀ c loc, (ctaAuxSound_of_noCollAsync hbody (sim c)).localInv loc →
      ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false := by
  intro c loc hloc op hop
  change loc.inflight = [] at hloc
  rw [hloc] at hop
  cases hop

end NoCollAsync

end PtxSem.Symbolic.Reconstruct.StepVal
