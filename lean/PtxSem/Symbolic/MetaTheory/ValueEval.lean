import PtxSem.Symbolic.ValueEval
import PtxSem.Symbolic.MetaTheory.TermEval

/-! The two meanings of a term agree: where it has an integer value (`eval`), its value (`evalVal`)
is that integer, its variables valued alike. -/

namespace PtxSem.Symbolic
open PtxSem.Semantics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn1.evalVal_int {f : Fn1} (hd : f.isData = false) (M0 : Mem 𝕜) (z : ℤ) :
    f.evalVal M0 (.int z) = (f.eval z).map .int := by
  cases f <;> simp_all [Fn1.evalVal, Fn1.isData] <;> rfl

omit [IsStrictOrderedRing 𝕜] in
theorem Fn2.evalVal_int {f : Fn2} (hd : f.isData = false) (hcut : ∀ s w, f ≠ .cutValue s w)
    (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x y : ℤ) :
    f.evalVal env M0 (.int x) (.int y) = (f.eval x y).map .int := by
  -- (an assert's value: the launch's valuation's, `Fn2.evalVal`; no integer function)
  by_cases hc : ∃ s w, f = .cutValue s w
  · obtain ⟨s, w, rfl⟩ := hc; exact absurd rfl (hcut s w)
  · cases f <;> simp_all [Fn2.evalVal, Fn2.isData]

omit [IsStrictOrderedRing 𝕜] in
theorem Fn3.evalVal_int {f : Fn3} (hd : f.isData = false) (x y z : ℤ) :
    f.evalVal (.int x : Val 𝕜) (.int y) (.int z) = (f.eval x y z).map .int := by
  simp [Fn3.evalVal, hd]

omit [IsStrictOrderedRing 𝕜] [Spec.Transcendental 𝕜] in
/-- A value of a register as wide as its type: nothing to chop. -/
theorem _root_.PtxSem.Semantics.Val.chop_self (w : Width) (v : Val 𝕜) : Val.chop w w v = some v := by
  cases w <;> simp [Val.chop, Width.halves, Width.bits]

omit [IsStrictOrderedRing 𝕜] in
/-- A `cvt` between scalar float types (no rounding to a whole number, no `.sat`, no `.ftz`, rounding to
nearest), as the semantics computes it: the value read as the source type, exact in the destination's
format. -/
theorem Fn1.evalVal_cvtData_flt [IsStrictOrderedRing 𝕜] (M : Mem 𝕜) (m : FMods) (hm : m.sat = false)
    (hftz : m.ftz = false) (hrnd : m.rnd = none) (t u : FTy)
    (ht : t.packed = false) (hu : u.packed = false) {dw sw : Width} (hdw : dw = t.width) (hsw : sw = u.width)
    (v : Val 𝕜) :
    Fn1.evalVal M (.cvtData none m (.flt t) (.flt u) dw sw) v =
      (FP.scalar u v).map (.num t.fmt) := by
  subst hdw hsw
  have hrun : Fn1.evalVal M (.cvtData none m (.flt t) (.flt u) t.width u.width) v =
      Scratch.run (.cvt none { sat := false } (.flt t) (.flt u) t.width u.width ⟨0⟩ (Scratch.r 1)) (.bits t.width) 0
        [v] := by
    obtain ⟨rnd, ftz, sat, _, _⟩ := m
    simp only at hm hftz hrnd
    subst hm hftz hrnd
    cases v <;> rfl
  rw [hrun]
  have hchop := Val.chop_self (𝕜 := 𝕜) u.width v
  cases t <;> simp only [FTy.packed, Bool.true_eq_false] at ht <;> cases u <;>
    simp only [FTy.packed, Bool.true_eq_false] at hu <;>
  cases hx : FP.scalar _ v <;> simp only [FP.scalar, FTy.packed, Bool.false_eq_true, ↓reduceIte] at hx <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FTy.packed, CTy.width, FP.scalar, withSome, hx, hchop,
      CTy.ity, ITy.widen, PtxSem.Semantics.upd] at hchop ⊢

omit [IsStrictOrderedRing 𝕜] in
/-- Two f32 values in a packed type, exact, and packed (`cvt.rn.bf16x2.f32 d, a, b`): `b` the lower
half, `a` the upper. -/
theorem Fn2.evalVal_cvtPack [IsStrictOrderedRing 𝕜] (env : Var → Option (Val 𝕜)) (M : Mem 𝕜) (t : FTy)
    (ht : t.packed = true) (u v : Val 𝕜) :
    Fn2.evalVal env M (.cvtPack t) u v =
      (FP.ofVal .fp32 u).bind fun x => (FP.ofVal .fp32 v).bind fun y =>
        some (.pair (.num t.fmt y) (.num t.fmt x)) := by
  have hrun : Fn2.evalVal env M (.cvtPack t) u v =
      Scratch.run (.cvtPack t ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) B32 0 [u, v] := by
    cases u <;> cases v <;> rfl
  rw [hrun]
  cases t <;> simp only [FTy.packed, Bool.false_eq_true] at ht <;>
  cases hu : FP.ofVal .fp32 u <;> cases hv : FP.ofVal .fp32 v <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FP.exactLanes, FTy.packed, withSome, hu, hv, PtxSem.Semantics.upd]

namespace SymTerm

omit [IsStrictOrderedRing 𝕜] in
/-- Where a term has an integer value, its value is that integer: the variables valued alike, and
each cell of memory at launch `env` values (`Var.initCell`) holding that value in `M0`. -/
theorem evalVal_of_eval {env : Var → Option ℤ} {envV : Var → Option (Val 𝕜)} (M0 : Mem 𝕜)
    (henv : ∀ v z, env v = some z → envV v = some (.int z))
    (hcell : ∀ a w z, env (.initCell a w) = some z → 0 ≤ a ∧ M0.load a.toNat w = some (.int z)) :
    ∀ (x : SymTerm) {z : ℤ}, x.eval env = some z → x.evalVal envV M0 = some (.int z) := by
  intro x
  induction x with
  | const c => intro z h; simp only [eval, Option.some.injEq] at h; simp [evalVal, h]
  | var v => intro z h; exact henv v z h
  | unknown => intro z h; simp [eval] at h
  | app1 f a ih =>
    intro z h
    simp only [eval, Option.bind_eq_bind] at h
    obtain ⟨za, ha, hf⟩ := Option.bind_eq_some_iff.1 h
    simp only [evalVal, ih ha, Option.bind_eq_bind, Option.bind_some]
    cases hd : f.isData
    · rw [Fn1.evalIn_of_not_isData env (by simp [hd])] at hf
      rw [Fn1.evalVal_int hd, hf, Option.map_some]
    · cases f
      case initCell w =>
        obtain ⟨h0, hl⟩ := hcell za w z (by simpa [Fn1.evalIn] using hf)
        simp [Fn1.evalVal, h0, hl]
      all_goals (rw [Fn1.evalIn_of_ne env (by intro w h; cases h), Fn1.eval_of_isData hd] at hf; cases hf)
  | app2 f a b iha ihb =>
    intro z h
    simp only [eval, Option.bind_eq_bind] at h
    obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨zb, hb, hf⟩ := Option.bind_eq_some_iff.1 h
    simp only [evalVal, iha ha, ihb hb, Option.bind_eq_bind, Option.bind_some]
    cases hd : f.isData
    · rw [Fn2.evalVal_int hd (fun s w h => by subst h; simp [Fn2.eval] at hf), hf, Option.map_some]
    · -- (a data symbol: no integer value, a mathematical integer operation or comparison aside, whose value both
      -- readings give, `ZBin.evalInt`, a comparison's `0` or `1`)
      cases f
      case zbin op t =>
        simp only [Fn2.eval] at hf
        simp [Fn2.evalVal, hf]
      case zcmp c =>
        simp only [Fn2.eval, Option.some.injEq] at hf
        subst hf
        simp [Fn2.evalVal]
      all_goals (rw [Fn2.eval_of_isData hd rfl] at hf; cases hf)
  | app3 f a b c iha ihb ihc =>
    intro z h
    cases f
    case selp =>
      simp only [eval, Option.bind_eq_bind] at h
      obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [evalVal, iha ha, Option.bind_eq_bind, Option.bind_some, Val.int.injEq]
      split_ifs at h ⊢
      · exact ihb h
      · exact ihc h
    -- (a reduction: no integer value, `Fn3.eval`; `evalVal` reads a tensor core's sum apart, so before the rest)
    case reduce =>
      simp only [eval, Option.bind_eq_bind] at h
      obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zb, hb, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zc, hc, hf⟩ := Option.bind_eq_some_iff.1 h
      simp [Fn3.eval] at hf
    all_goals
      simp only [eval, Option.bind_eq_bind] at h
      obtain ⟨za, ha, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zb, hb, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨zc, hc, hf⟩ := Option.bind_eq_some_iff.1 h
      simp only [evalVal, iha ha, ihb hb, ihc hc, Option.bind_eq_bind, Option.bind_some]
    case ffma => simp [Fn3.eval] at hf
    case ffmaMix => simp [Fn3.eval] at hf
    case wgElemOf => simp [Fn3.eval] at hf
    case familyReadOf => simp [Fn3.eval] at hf
    case substHoles => simp [Fn3.eval] at hf
    all_goals rw [Fn3.evalVal_int rfl, hf, Option.map_some]

end SymTerm

end PtxSem.Symbolic
