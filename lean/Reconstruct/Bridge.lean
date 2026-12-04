import Reconstruct.Tactic
import Spec.Lowering.MemSpec
import PtxSem.Symbolic.MetaTheory.ValueEval
import PtxSem.Symbolic.MetaTheory.StepSoundVal

/-! Semantic bridge connecting `PtxSem.Semantics.exec`, `SymTerm.evalVal`, and `Reconstruct`:

1. **Bottom-up operational semantics (`PtxSem.Semantics.exec` / `StepSoundVal`)**:
   General `exec`-derived evaluation lemmas for `Fn1.evalVal`, `Fn2.evalVal`, `Fn3.evalVal`
   (scalar & packed `fbin`, `fun1`, `ffma`, and float-to-float `cvtData`), plus the universal
   IEEE float literal decoding `simproc` `fpScalarIntLit`.
2. **Grounding `Reconstruct` in `PtxSem.Semantics.exec`**:
   `SymInterp.ofExec` constructs a canonical `SymInterp` from a concrete value environment
   `env : Var → Option (Val ℝ)` and initial memory `M₀ : Mem ℝ`, and `exactFloatInterp_ofExec`
   discharges `ExactFloatInterp (SymInterp.ofExec env M₀ elem)` directly from `PtxSem.Semantics.exec`.
3. **Spec-lowering & `SrcValue` decoding helpers**:
   General `SrcValue.Same` / `SrcType.decode` bridge lemmas and `subst_const_hyps` (the
   `Check.Checks.PropGoals`-dependent tactics live in `Reconstruct.PostBridge` so the core
   `Reconstruct` library stays decoupled from `Check/`). -/

namespace PtxSem.Symbolic.Reconstruct.Bridge
open PtxSem.Semantics PtxSem.Symbolic

/-! ## 1. General `PtxSem.Semantics.exec` → `Fn*.evalVal` lemmas -/

section ExecEvalVal
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn1.evalVal_fun1 (M : Mem 𝕜) (op : FUn) (m : FMods) (t : FTy) (ht : t.packed = false) (u : Val 𝕜) :
    Fn1.evalVal M (.fun1 op m t) u = (FP.scalar t u).bind fun x => (FP.un op x).map (.num t.fmt) := by
  have hrun : Fn1.evalVal M (.fun1 op m t) u =
      Scratch.run (.fun1 op m t ⟨0⟩ (Scratch.r 1)) (.bits t.width) 0 [u] := by
    cases u <;> rfl
  rw [hrun]
  cases t <;> simp only [FTy.packed, Bool.true_eq_false] at ht <;>
  cases hu : FP.scalar _ u <;> simp only [FP.scalar, FTy.packed, Bool.false_eq_true, ↓reduceIte] at hu <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FP.exactLanes, FP.elem, FTy.packed, FTy.width, withSome, hu]
  all_goals
    rename_i x
    cases hr : FP.un op x <;> simp [PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn1.evalVal_fun1_packed (M : Mem 𝕜) (op : FUn) (m : FMods) (t : FTy) (ht : t.packed = true)
    (a0 a1 : Val 𝕜) :
    Fn1.evalVal M (.fun1 op m t) (.pair a0 a1) =
      (FP.ofVal t.fmt a0).bind fun x0 => (FP.un op x0).bind fun r0 =>
      (FP.ofVal t.fmt a1).bind fun x1 => (FP.un op x1).map fun r1 =>
        .pair (.num t.fmt r0) (.num t.fmt r1) := by
  have hrun : Fn1.evalVal M (.fun1 op m t) (.pair a0 a1) =
      Scratch.run (.fun1 op m t ⟨0⟩ (Scratch.r 1)) (.bits t.width) 0 [.pair a0 a1] := rfl
  rw [hrun]
  cases t <;> simp only [FTy.packed, Bool.false_eq_true] at ht <;>
    simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FP.exactLanes, FP.elem, FTy.packed, FTy.width, FTy.part, Val.half,
      Bool.false_eq_true, ↓reduceIte]
  all_goals
    cases ha0 : FP.ofVal _ a0 with
    | none => simp [ha0, withSome]
    | some x0 =>
    cases hr0 : FP.un op x0 with
    | none => simp [ha0, hr0, withSome]
    | some r0 =>
    cases ha1 : FP.ofVal _ a1 with
    | none => simp [ha0, hr0, ha1, withSome]
    | some x1 =>
    cases hr1 : FP.un op x1 with
    | none => simp [ha0, hr0, ha1, hr1, withSome]
    | some r1 => simp [ha0, hr0, ha1, hr1, withSome, PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn2.evalVal_fbin_nosat (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (op : FBin) (m : FMods)
    (hm : m.sat = false) (t : FTy) (ht : t.packed = false) (u v : Val 𝕜) :
    Fn2.evalVal env M (.fbin op m t) u v =
      (FP.scalar t u).bind fun x => (FP.scalar t v).bind fun y => (FP.bin op x y).map (.num t.fmt) := by
  have hrun : Fn2.evalVal env M (.fbin op m t) u v =
      Scratch.run (.fbin op m t ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits t.width) 0 [u, v] := by
    cases u <;> cases v <;> rfl
  rw [hrun]
  cases t <;> simp only [FTy.packed, Bool.true_eq_false] at ht <;>
  cases hu : FP.scalar _ u <;> cases hv : FP.scalar _ v <;>
    simp only [FP.scalar, FTy.packed, Bool.false_eq_true, ↓reduceIte] at hu hv <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FP.exactLanes, FP.elem, FTy.packed, FTy.width, withSome, hu, hv, hm]
  all_goals
    rename_i x y
    cases hr : FP.bin op x y <;> simp [PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn2.evalVal_fbin_packed (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (op : FBin) (m : FMods)
    (hm : m.sat = false) (t : FTy) (ht : t.packed = true)
    (a0 a1 b0 b1 : Val 𝕜) :
    Fn2.evalVal env M (.fbin op m t) (.pair a0 a1) (.pair b0 b1) =
      (FP.ofVal t.fmt a0).bind fun x0 => (FP.ofVal t.fmt b0).bind fun y0 => (FP.bin op x0 y0).bind fun r0 =>
      (FP.ofVal t.fmt a1).bind fun x1 => (FP.ofVal t.fmt b1).bind fun y1 => (FP.bin op x1 y1).map fun r1 =>
        .pair (.num t.fmt r0) (.num t.fmt r1) := by
  have hrun : Fn2.evalVal env M (.fbin op m t) (.pair a0 a1) (.pair b0 b1) =
      Scratch.run (.fbin op m t ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits t.width) 0 [.pair a0 a1, .pair b0 b1] := rfl
  rw [hrun]
  cases t <;> simp only [FTy.packed, Bool.false_eq_true] at ht <;>
    simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FP.exactLanes, FP.elem, FTy.packed, FTy.width, FTy.part, Val.half,
      hm, Bool.false_eq_true, ↓reduceIte]
  all_goals
    cases ha0 : FP.ofVal _ a0 with
    | none => simp [ha0, withSome]
    | some x0 =>
    cases hb0 : FP.ofVal _ b0 with
    | none => simp [ha0, hb0, withSome]
    | some y0 =>
    cases hr0 : FP.bin op x0 y0 with
    | none => simp [ha0, hb0, hr0, withSome]
    | some r0 =>
    cases ha1 : FP.ofVal _ a1 with
    | none => simp [ha0, hb0, hr0, ha1, withSome]
    | some x1 =>
    cases hb1 : FP.ofVal _ b1 with
    | none => simp [ha0, hb0, hr0, ha1, hb1, withSome]
    | some y1 =>
    cases hr1 : FP.bin op x1 y1 with
    | none => simp [ha0, hb0, hr0, ha1, hb1, hr1, withSome]
    | some r1 => simp [ha0, hb0, hr0, ha1, hb1, hr1, withSome, PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn3.evalVal_ffma (m : FMods) (hm : m.sat = false) (t : FTy) (ht : t.packed = false)
    (u v w : Val 𝕜) :
    Fn3.evalVal (.ffma m t) u v w =
      (FP.scalar t u).bind fun a => (FP.scalar t v).bind fun b => (FP.scalar t w).bind fun c =>
        (FP.fma a b c).map (.num t.fmt) := by
  have hrun : Fn3.evalVal (.ffma m t) u v w =
      Scratch.run (.ffma m t ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) (.bits t.width) 0 [u, v, w] := by
    cases u <;> cases v <;> cases w <;> rfl
  rw [hrun]
  cases t <;> simp only [FTy.packed, Bool.true_eq_false] at ht <;>
  cases hu : FP.scalar _ u <;> cases hv : FP.scalar _ v <;> cases hw : FP.scalar _ w <;>
    simp only [FP.scalar, FTy.packed, Bool.false_eq_true, ↓reduceIte] at hu hv hw <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FP.exactLanes, FP.elem, FTy.packed, FTy.width, withSome, hu, hv, hw, hm]
  all_goals
    rename_i a b c
    cases hr : FP.fma a b c <;> simp [PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn3.evalVal_ffma_packed (m : FMods) (hm : m.sat = false) (t : FTy) (ht : t.packed = true)
    (a0 a1 b0 b1 c0 c1 : Val 𝕜) :
    Fn3.evalVal (.ffma m t) (.pair a0 a1) (.pair b0 b1) (.pair c0 c1) =
      (FP.ofVal t.fmt a0).bind fun x0 => (FP.ofVal t.fmt b0).bind fun y0 => (FP.ofVal t.fmt c0).bind fun z0 =>
      (FP.fma x0 y0 z0).bind fun r0 =>
      (FP.ofVal t.fmt a1).bind fun x1 => (FP.ofVal t.fmt b1).bind fun y1 => (FP.ofVal t.fmt c1).bind fun z1 =>
      (FP.fma x1 y1 z1).map fun r1 =>
        .pair (.num t.fmt r0) (.num t.fmt r1) := by
  have hrun : Fn3.evalVal (.ffma m t) (.pair a0 a1) (.pair b0 b1) (.pair c0 c1) =
      Scratch.run (.ffma m t ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) (.bits t.width) 0
        [.pair a0 a1, .pair b0 b1, .pair c0 c1] := rfl
  rw [hrun]
  cases t <;> simp only [FTy.packed, Bool.false_eq_true] at ht <;>
    simp only [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FP.exactLanes, FP.elem, FTy.packed, FTy.width, FTy.part, Val.half,
      hm, Bool.false_eq_true, ↓reduceIte]
  all_goals
    cases ha0 : FP.ofVal _ a0 with
    | none => simp [ha0, withSome]
    | some x0 =>
    cases hb0 : FP.ofVal _ b0 with
    | none => simp [ha0, hb0, withSome]
    | some y0 =>
    cases hc0 : FP.ofVal _ c0 with
    | none => simp [ha0, hb0, hc0, withSome]
    | some z0 =>
    cases hr0 : FP.fma x0 y0 z0 with
    | none => simp [ha0, hb0, hc0, hr0, withSome]
    | some r0 =>
    cases ha1 : FP.ofVal _ a1 with
    | none => simp [ha0, hb0, hc0, hr0, ha1, withSome]
    | some x1 =>
    cases hb1 : FP.ofVal _ b1 with
    | none => simp [ha0, hb0, hc0, hr0, ha1, hb1, withSome]
    | some y1 =>
    cases hc1 : FP.ofVal _ c1 with
    | none => simp [ha0, hb0, hc0, hr0, ha1, hb1, hc1, withSome]
    | some z1 =>
    cases hr1 : FP.fma x1 y1 z1 with
    | none => simp [ha0, hb0, hc0, hr0, ha1, hb1, hc1, hr1, withSome]
    | some r1 => simp [ha0, hb0, hc0, hr0, ha1, hb1, hc1, hr1, withSome, PtxSem.Semantics.upd]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn1.evalVal_cvtData_flt_nosat (M : Mem 𝕜) (m : FMods) (hm : m.sat = false)
    (t u : FTy) (ht : t.packed = false) (hu : u.packed = false) {dw sw : Width}
    (hdw : dw = t.width) (hsw : sw = u.width) (v : Val 𝕜) :
    Fn1.evalVal M (.cvtData none m (.flt t) (.flt u) dw sw) v =
      (FP.scalar u v).map (.num t.fmt) := by
  subst hdw hsw
  have hrun : Fn1.evalVal M (.cvtData none m (.flt t) (.flt u) t.width u.width) v =
      Scratch.run (.cvt none m (.flt t) (.flt u) t.width u.width ⟨0⟩ (Scratch.r 1)) (.bits t.width) 0 [v] := by
    cases v <;> rfl
  rw [hrun]
  have hchop := Val.chop_self (𝕜 := 𝕜) u.width v
  cases t <;> simp only [FTy.packed, Bool.true_eq_false] at ht <;> cases u <;>
    simp only [FTy.packed, Bool.true_eq_false] at hu <;>
  cases hx : FP.scalar _ v <;> simp only [FP.scalar, FTy.packed, Bool.false_eq_true, ↓reduceIte] at hx <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FTy.packed, CTy.width, FP.scalar, withSome, hx, hchop, hm,
      CTy.ity, ITy.widen, PtxSem.Semantics.upd] at hchop ⊢

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem FP.ofVal_num_self (F : Spec.Numerics.FloatFormat) (x : ExtReal 𝕜) :
    FP.ofVal F (.num F x) = some x := by
  simp [FP.ofVal]

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem FP.scalar_num (t : FTy) (ht : t.packed = false) (x : ExtReal 𝕜) :
    FP.scalar t (.num t.fmt x) = some x := by
  simp [FP.scalar, ht, FP.ofVal]

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
theorem FP.scalar_ofBits {t : FTy} (ht : t.packed = false) {z : ℤ} {x : ExtReal 𝕜}
    (h : FP.ofBits (𝕜 := 𝕜) t.fmt z = some x) :
    FP.scalar t (.int z) = some x := by
  simp [FP.scalar, ht, FP.ofVal, h]

open Lean Meta Simp Elab Tactic in
/-- General kernel-checked `simproc` decoding `FP.scalar t (.int z)` for any concrete scalar
`FTy` (`f16`, `bf16`, `f32`, `f64`) and any concrete integer bit-pattern literal `z : ℤ`
(finite values, `±∞`, or `NaN`), replacing per-constant bit-pattern lemmas. -/
simproc fpScalarIntLit (FP.scalar _ (.int _)) := fun e => do
  let args := e.getAppArgs
  -- `@FP.scalar 𝕜 _ _ _ t (.int z)`
  if args.size < 6 then return .continue
  let kTy := args[0]!
  let tExpr ← whnf args[4]!
  let fmt? : Option Spec.Numerics.FloatFormat :=
    if tExpr.isConstOf ``FTy.f32 then some .fp32
    else if tExpr.isConstOf ``FTy.f16 then some .fp16
    else if tExpr.isConstOf ``FTy.bf16 then some .bf16
    else if tExpr.isConstOf ``FTy.f64 then some .fp64
    else none
  let some fmt := fmt? | return .continue
  let vExpr := args[5]!
  unless vExpr.isAppOfArity ``Val.int 2 do return .continue
  let some z := (vExpr.getArg! 1).int? | return .continue
  -- Decode exactly in `ℚ` to compute the target RHS expression in `Option (ExtReal 𝕜)`.
  let extKTy ← mkAppM ``ExtReal #[kTy]
  let rhs : Expr ← match (FP.ofBits (𝕜 := ℚ) fmt z : Option (ExtReal ℚ)) with
    | none => mkAppOptM ``Option.none #[extKTy]
    | some (x : ExtReal ℚ) =>
      let valExt : Expr ← match (x : Option (Option ℚ)) with
        | none => mkAppOptM ``Bot.bot #[extKTy, none]
        | some none => mkAppOptM ``Top.top #[extKTy, none]
        | some (some q) =>
          let nE ← mkNumeral kTy q.num.natAbs
          let nE ← if q.num < 0 then mkAppM ``Neg.neg #[nE] else pure nE
          let valK ← if q.den == 1 then pure nE else mkAppM ``HDiv.hDiv #[nE, ← mkNumeral kTy q.den]
          let wt ← mkAppOptM ``WithTop.some #[kTy, valK]
          mkAppOptM ``WithBot.some #[← mkAppM ``WithTop #[kTy], wt]
      mkAppM ``Option.some #[valExt]
  let eqTy ← mkEq e rhs
  let saved ← Meta.saveState
  try
    let mvar ← mkFreshExprMVar eqTy
    let (_, _) ← Elab.runTactic mvar.mvarId! (← `(tactic| (
      simp only [FP.scalar, FTy.packed, Bool.false_eq_true, ↓reduceIte, FP.ofVal, FP.ofBits,
        FTy.fmt, FloatBits.decode, FloatBits.width, FP.negInf, FP.posInf,
        Spec.Numerics.FloatFormat.fp32, Spec.Numerics.FloatFormat.fp16,
        Spec.Numerics.FloatFormat.bf16, Spec.Numerics.FloatFormat.fp64,
        BitVec.toNat_ofInt]
      norm_num)))
    let prf ← instantiateMVars mvar
    if prf.hasExprMVar then
      saved.restore
      return .continue
    return .done { expr := rhs, proof? := some prf }
  catch _ =>
    saved.restore
    return .continue

end ExecEvalVal

/-! ## 2. Grounding `SymInterp` & `ExactFloatInterp` in `PtxSem.Semantics.exec` -/

section ExecToDenote
open SymValue PtxSem.Symbolic.Reconstruct

/-- Total embedding of runtime `Val ℝ` (integers, exact floats, and packed pairs) into `SymValue`. -/
def valToSym : Val ℝ → SymValue
  | .int z => .int z
  | .num _ x => .real x
  | .pair lo hi => .pair (valToSym lo) (valToSym hi)

/-- Inverse lifting of `SymValue` into `Val ℝ` at float format `F`. -/
def symToVal (F : Spec.Numerics.FloatFormat) : SymValue → Option (Val ℝ)
  | .int z => some (.int z)
  | .real x => some (.num F x)
  | .pair lo hi => (symToVal F lo).bind fun u => (symToVal F hi).map fun v => .pair u v
  | .idx _ => none

/-- Every float inside `v` carries format `F` (no cross-format bit-punning). -/
def valHasFmt (F : Spec.Numerics.FloatFormat) : Val ℝ → Prop
  | .int _ => True
  | .num F' _ => F' = F
  | .pair lo hi => valHasFmt F lo ∧ valHasFmt F hi

theorem symToVal_valToSym {F : Spec.Numerics.FloatFormat} {u : Val ℝ} (h : valHasFmt F u) :
    symToVal F (valToSym u) = some u := by
  induction u with
  | int _ => rfl
  | num F' x =>
    simp only [valHasFmt] at h; subst h; rfl
  | pair lo hi ihlo ihhi =>
    simp only [valHasFmt] at h
    simp [valToSym, symToVal, ihlo h.1, ihhi h.2]

/-- Canonical `SymInterp` backed directly by `PtxSem.Semantics.exec` (`Fn*.evalVal`), a concrete
value environment `env : Var → Option (Val ℝ)`, and initial global memory `M₀ : Mem ℝ`. -/
noncomputable def SymInterp.ofExec (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (elem : String → SpecElemTy → List ℤ → SymValue) : SymInterp where
  var
    | .initCell a w => if 0 ≤ a then (M₀.load a.toNat w).map valToSym else none
    | v => (env v).map valToSym
  elem := elem
  app1 f a := match f with
    | .fun1 op m t => (symToVal t.fmt a).bind fun u => (Fn1.evalVal M₀ (.fun1 op m t) u).map valToSym
    | .cvtData ir m (.flt dt) (.flt st) dw sw =>
      (symToVal st.fmt a).bind fun u =>
        (Fn1.evalVal M₀ (.cvtData ir m (.flt dt) (.flt st) dw sw) u).map valToSym
    | .cvtFromF8x2 g =>
      (symToVal g.fmt a).bind fun u => (Fn1.evalVal M₀ (.cvtFromF8x2 g) u).map valToSym
    | _ => none
  app2 f a b := match f with
    | .fbin op m t =>
      (symToVal t.fmt a).bind fun u => (symToVal t.fmt b).bind fun v =>
        (Fn2.evalVal env M₀ (.fbin op m t) u v).map valToSym
    | .cvtPack t =>
      (symToVal .fp32 a).bind fun u => (symToVal .fp32 b).bind fun v =>
        (Fn2.evalVal env M₀ (.cvtPack t) u v).map valToSym
    | .cvtToF8x2 g =>
      (symToVal .fp32 a).bind fun u => (symToVal .fp32 b).bind fun v =>
        (Fn2.evalVal env M₀ (.cvtToF8x2 g) u v).map valToSym
    | _ => none
  app3 f a b c := match f with
    | .ffma m t =>
      (symToVal t.fmt a).bind fun u => (symToVal t.fmt b).bind fun v => (symToVal t.fmt c).bind fun w =>
        (Fn3.evalVal (.ffma m t) u v w).map valToSym
    | .ffmaMix m t s =>
      (symToVal s.fmt a).bind fun u => (symToVal s.fmt b).bind fun v => (symToVal t.fmt c).bind fun w =>
        (Fn3.evalVal (.ffmaMix m t s) u v w).map valToSym
    | _ => none

theorem FP.scalar_symToVal_of_decodesAs {t : FTy} (ht : t.packed = false)
    {u : SymValue} {r : ℝ} (hu : u.decodesAs t.fmt r) :
    ∃ v : Val ℝ, symToVal t.fmt u = some v ∧ FP.scalar t v = some (ofReal r) := by
  cases u with
  | real x =>
    simp only [SymValue.decodesAs] at hu; subst hu
    exact ⟨.num t.fmt (ofReal r), rfl, FP.scalar_num t ht _⟩
  | int z =>
    exact ⟨.int z, rfl, FP.scalar_ofBits ht hu⟩
  | pair _ _ => cases hu
  | idx _ => cases hu

/-- `ExactFloatInterp` holds unconditionally for `SymInterp.ofExec`, proved directly from
`PtxSem.Semantics.exec` (discharging the exact-float assumption of `Reconstruct` against the
operational semantics). -/
theorem exactFloatInterp_ofExec (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ)
    (elem : String → SpecElemTy → List ℤ → SymValue) :
    ExactFloatInterp (SymInterp.ofExec env M₀ elem) where
  fbin op m t u v r₁ r₂ r hm ht hu hv hres := by
    obtain ⟨u', hu', hsu⟩ := FP.scalar_symToVal_of_decodesAs ht hu
    obtain ⟨v', hv', hsv⟩ := FP.scalar_symToVal_of_decodesAs ht hv
    simp only [SymInterp.ofExec, hu', hv', Option.bind_some,
      Fn2.evalVal_fbin_nosat _ _ _ _ hm _ ht, hsu, hsv, hres, Option.map_some, valToSym]
  fun1 op m t u r₁ r _hm ht hu hres := by
    obtain ⟨u', hu', hsu⟩ := FP.scalar_symToVal_of_decodesAs ht hu
    simp only [SymInterp.ofExec, hu', Option.bind_some,
      Fn1.evalVal_fun1 _ _ _ _ ht, hsu, hres, Option.map_some, valToSym]
  ffma m t u v w r₁ r₂ r₃ hm ht hu hv hw := by
    obtain ⟨u', hu', hsu⟩ := FP.scalar_symToVal_of_decodesAs ht hu
    obtain ⟨v', hv', hsv⟩ := FP.scalar_symToVal_of_decodesAs ht hv
    obtain ⟨w', hw', hsw⟩ := FP.scalar_symToVal_of_decodesAs ht hw
    simp only [SymInterp.ofExec, hu', hv', hw', Option.bind_some,
      Fn3.evalVal_ffma _ hm _ ht, hsu, hsv, hsw, FP.fma, FP.mul, FP.add]
    rfl
  cvt_flt m dt st dw sw u r hm hdt hst hdw hsw hu := by
    obtain ⟨u', hu', hsu⟩ := FP.scalar_symToVal_of_decodesAs hst hu
    simp only [SymInterp.ofExec, hu', Option.bind_some,
      Fn1.evalVal_cvtData_flt_nosat _ _ hm _ _ hdt hst hdw hsw, hsu, Option.map_some, valToSym]

/-! ### Connecting `SymTerm.evalVal` to `SymTerm.denote (SymInterp.ofExec ...)` -/

theorem denote_ofExec_initCell (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (elem)
    (w : Width) {a : SymTerm} {addr : ℤ} {v : Val ℝ}
    (ha : a.denote (SymInterp.ofExec env M₀ elem) [] = some (.int addr))
    (h0 : 0 ≤ addr) (hload : M₀.load addr.toNat w = some v) :
    (SymTerm.app1 (.initCell w) a).denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym v) := by
  rw [SymTerm.denote, ha]
  simp [SymValue.app1, SymValue.asInt, SymInterp.ofExec, h0, hload]

theorem denote_ofExec_lo_pair (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (elem)
    (p : PackTy) {a : SymTerm} {lo hi : Val ℝ}
    (ha : a.denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym (.pair lo hi))) :
    (SymTerm.app1 (.lo p) a).denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym lo) := by
  rw [SymTerm.denote, ha]
  rfl

theorem denote_ofExec_hi_pair (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (elem)
    (p : PackTy) {a : SymTerm} {lo hi : Val ℝ}
    (ha : a.denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym (.pair lo hi))) :
    (SymTerm.app1 (.hi p) a).denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym hi) := by
  rw [SymTerm.denote, ha]
  rfl

theorem denote_ofExec_fun1 (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (elem)
    (op : FUn) (m : FMods) (t : FTy) {a : SymTerm} {u r : Val ℝ}
    (ha : a.denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym u))
    (hu : valHasFmt t.fmt u) (hr : Fn1.evalVal M₀ (.fun1 op m t) u = some r) :
    (SymTerm.app1 (.fun1 op m t) a).denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym r) := by
  rw [SymTerm.denote, ha]
  simp [SymValue.app1, SymInterp.ofExec, symToVal_valToSym hu, hr]

theorem denote_ofExec_fbin (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (elem)
    (op : FBin) (m : FMods) (t : FTy) {a b : SymTerm} {u v r : Val ℝ}
    (ha : a.denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym u))
    (hb : b.denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym v))
    (hu : valHasFmt t.fmt u) (hv : valHasFmt t.fmt v) (hr : Fn2.evalVal env M₀ (.fbin op m t) u v = some r) :
    (SymTerm.app2 (.fbin op m t) a b).denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym r) := by
  rw [SymTerm.denote, ha, hb]
  simp [SymValue.app2, SymInterp.ofExec, symToVal_valToSym hu, symToVal_valToSym hv, hr]

theorem denote_ofExec_ffma (env : Var → Option (Val ℝ)) (M₀ : Mem ℝ) (elem)
    (m : FMods) (t : FTy) {a b c : SymTerm} {u v w r : Val ℝ}
    (ha : a.denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym u))
    (hb : b.denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym v))
    (hc : c.denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym w))
    (hu : valHasFmt t.fmt u) (hv : valHasFmt t.fmt v) (hw : valHasFmt t.fmt w)
    (hr : Fn3.evalVal (.ffma m t) u v w = some r) :
    (SymTerm.app3 (.ffma m t) a b c).denote (SymInterp.ofExec env M₀ elem) [] = some (valToSym r) := by
  simp only [SymTerm.denote, ha, hb, hc]
  simp [SymValue.app3, SymInterp.ofExec, symToVal_valToSym hu, symToVal_valToSym hv, symToVal_valToSym hw, hr]

/-- Bridge from `StepSoundVal`'s `ReadsValDirect`: whenever a symbolic term evaluates to an exact
float `Val.num F r`, the concrete thread register holds that identical `Val.num F r`. -/
theorem concrete_num_of_readsVal {envV : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {w : Width}
    {x : SymTerm} {v : Val ℝ} {F : Spec.Numerics.FloatFormat} {r : ExtReal ℝ}
    (hr : ReadsVal envV M₀ (.bits w) x v) (he : x.evalVal envV M₀ = some (.num F r)) :
    v = .num F r :=
  (hr.direct (.num F r) he).1.eq_of_num

/-- Bridge from `StepSoundVal`'s `ReadsValDirect`: whenever a symbolic term evaluates to a packed
pair `Val.pair lo hi`, the concrete thread register holds that identical `Val.pair lo hi`. -/
theorem concrete_pair_of_readsVal {envV : Var → Option (Val ℝ)} {M₀ : Mem ℝ} {w : Width}
    {x : SymTerm} {v lo hi : Val ℝ}
    (hr : ReadsVal envV M₀ (.bits w) x v) (he : x.evalVal envV M₀ = some (.pair lo hi)) :
    v = .pair lo hi :=
  (hr.direct (.pair lo hi) he).1.eq_of_pair

end ExecToDenote

/-! ## 3. General `PropGoals.FinalValuesAt` reconstruction helpers & tactics -/

section PropGoalsBridge

theorem int_natCast_mul_toNat (n k : ℕ) : ((n : ℤ) * (k : ℤ)).toNat = n * k := by omega

theorem same_bind_decode_float_iff {u : Option (Val ℝ)} {F : Spec.Numerics.FloatFormat} {r : ExtReal ℝ} :
    Spec.Lowering.SrcValue.Same (u.bind (Spec.Lowering.SrcType.float F).decode) (some (.real r)) ↔
      u = some (.num F r) := by
  constructor
  · intro h
    rcases u with _ | v
    · simp [Spec.Lowering.SrcValue.Same] at h
    · cases v with
      | num f x =>
        simp only [Option.bind_some, Spec.Lowering.SrcType.decode] at h
        split at h <;> simp_all [Spec.Lowering.SrcValue.Same]
      | _ => simp [Spec.Lowering.SrcType.decode, Spec.Lowering.SrcValue.Same] at h
  · rintro rfl; simp [Spec.Lowering.SrcType.decode, Spec.Lowering.SrcValue.Same]

theorem srcValue_some_real (x : ℝ) :
    Spec.Lowering.srcValue (𝕜 := ℝ) (some (x : Spec.Tensor ℝ [])) = some (.real ((x : ℝ) : ExtReal ℝ)) := by
  simp [Spec.Lowering.srcValue, Spec.HasSpecEntryType.specEntryType, Spec.SpecEntryType.type, Spec.SpecEntryType.lower]
  rfl

open Lean Meta Elab Tactic in
/-- Substitute local hypotheses of the form `lhs = c` (where `c` is any `Nat` or `Int` literal and
`lhs` is non-literal) into all OTHER local hypotheses and the goal without self-rewriting. -/
elab "subst_const_hyps" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut constHyps : Array FVarId := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    match ty.eq? with
    | some (α, lhs, rhs) =>
      if (α.isConstOf ``Nat && rhs.nat?.isSome && lhs.nat?.isNone) ||
         (α.isConstOf ``Int && rhs.int?.isSome && lhs.int?.isNone) then
        constHyps := constHyps.push ldecl.fvarId
    | none => pure ()
  for fvar in constHyps do
    let lctx ← getLCtx
    let some decl := lctx.find? fvar | continue
    let name := decl.userName
    let mut others : Array Ident := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail || ldecl.fvarId == fvar then continue
      if !ldecl.userName.hasMacroScopes then
        others := others.push (mkIdent ldecl.userName)
    if !others.isEmpty then
      try
        evalTactic (← `(tactic| simp only [$(mkIdent name):ident] at $[$others:ident]* ⊢))
      catch _ => pure ()

end PropGoalsBridge

end PtxSem.Symbolic.Reconstruct.Bridge
