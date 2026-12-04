import PtxSem.Symbolic.SymTerm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-! What a term of the rewriting's language denotes, the one meaning its rules are proved sound against.

A term denotes an integer (a predicate its `0` or `1`), an extended real (`ExtReal ℝ`: `⊥` is `-∞`, `⊤` is `+∞`)
or a list of indices (`Fn2.idxCons`'s), or nothing. Machine integer operations have their bits' values, as `eval`
gives them (`denote_of_eval`). Each operation on the extended reals is the SMT encoding's (`Check.SpecReal`): IEEE's
`±∞` (`exp (-∞) = 0`, `-∞ + x = -∞`, `x / ±∞ = 0`), nothing where IEEE has a NaN (`-∞ + +∞`, `0 · ∞`, `∞ / 0`,
`∞ / ∞`), a real over `0` the field's `0`. A conjunction or disjunction is Kleene's (`c ∧ 0` is `0` whatever `c`), a
choice reads only the side it takes. A reduction's index is a de Bruijn index (`Var.bound 0` the nearest's): its
value at each key of `[lo, hi)`, the reduction nothing where one of them has nothing. The data symbols this module
does not define (a spec's elements, the kernel's float instructions, calls) are an interpretation's (`SymInterp`). -/

namespace PtxSem.Symbolic
open PtxSem.Semantics

/-- A value a term denotes: an integer, an extended real, a list of indices, or a packed pair of values. -/
inductive SymValue where
  | int (z : ℤ)
  | real (x : ExtReal ℝ)
  | idx (is : List ℤ)
  | pair (lo hi : SymValue)

instance : Inhabited SymValue := ⟨.int 0⟩

/-- The symbols the denotation leaves open: each variable's value (a reduction's index past the ones bound around a
term too, de Bruijn), each spec element's at its indices, each other data symbol's at its operands' values. -/
structure SymInterp where
  var  : Var → Option SymValue
  elem : String → SpecElemTy → List ℤ → SymValue
  app1 : Fn1 → SymValue → Option SymValue
  app2 : Fn2 → SymValue → SymValue → Option SymValue
  app3 : Fn3 → SymValue → SymValue → SymValue → Option SymValue

/-- An extended real by its kind. -/
inductive ExtRealView where
  | negInf
  | fin (r : ℝ)
  | posInf

namespace SymValue

/-- The real `r` as an extended real. -/
def ofReal (r : ℝ) : ExtReal ℝ := ((r : ℝ) : ExtReal ℝ)

/-- `x`'s kind: `-∞`, a real, `+∞`. -/
def view (x : ExtReal ℝ) : ExtRealView :=
  match (x : Option (Option ℝ)) with
  | none => .negInf
  | some none => .posInf
  | some (some r) => .fin r

@[simp] theorem view_bot : view ⊥ = .negInf := rfl
@[simp] theorem view_top : view ⊤ = .posInf := rfl
@[simp] theorem view_ofReal (r : ℝ) : view (ofReal r) = .fin r := rfl
@[simp] theorem ofReal_ne_bot (r : ℝ) : ofReal r ≠ ⊥ := nofun
@[simp] theorem ofReal_ne_top (r : ℝ) : ofReal r ≠ ⊤ := nofun
@[simp] theorem toReal?_ofReal (r : ℝ) : (ofReal r).toReal? = some r := rfl
theorem ofReal_injective : Function.Injective ofReal := ExtReal.coe_injective
@[simp] theorem ofReal_inj {r s : ℝ} : ofReal r = ofReal s ↔ r = s := ofReal_injective.eq_iff

/-- The infinity of sign `pos`. -/
def infOf (pos : Bool) : ExtReal ℝ := if pos then ⊤ else ⊥

def asInt : SymValue → Option ℤ
  | .int z => some z
  | _ => none

/-- An integer read as a real too (a literal of the reals' is a `const`). -/
def asReal : SymValue → Option (ExtReal ℝ)
  | .int z => some (ofReal z)
  | .real x => some x
  | .idx _ => none
  | .pair _ _ => none

/-- A spec element's operand: its list of indices, `0` the empty one (`idxCons`'s end). -/
def asIdx : SymValue → Option (List ℤ)
  | .idx is => some is
  | .int 0 => some []
  | _ => none

/-! ## The extended reals' operations -/

def negE (x : ExtReal ℝ) : ExtReal ℝ :=
  match view x with
  | .negInf => ⊤
  | .fin r => ofReal (-r)
  | .posInf => ⊥

def addE (x y : ExtReal ℝ) : Option (ExtReal ℝ) :=
  match view x, view y with
  | .fin r, .fin s => some (ofReal (r + s))
  | .negInf, .posInf | .posInf, .negInf => none
  | .negInf, _ | _, .negInf => some ⊥
  | .posInf, _ | _, .posInf => some ⊤

noncomputable def mulE (x y : ExtReal ℝ) : Option (ExtReal ℝ) :=
  match view x, view y with
  | .fin r, .fin s => some (ofReal (r * s))
  | .fin r, .negInf | .negInf, .fin r => if r = 0 then none else some (infOf (r < 0))
  | .fin r, .posInf | .posInf, .fin r => if r = 0 then none else some (infOf (0 < r))
  | .negInf, .negInf | .posInf, .posInf => some ⊤
  | .negInf, .posInf | .posInf, .negInf => some ⊥

noncomputable def divE (x y : ExtReal ℝ) : Option (ExtReal ℝ) :=
  match view x, view y with
  | .fin r, .fin s => some (ofReal (r / s))
  | .fin _, _ => some (ofReal 0)
  | .negInf, .fin s => if s = 0 then none else some (infOf (s < 0))
  | .posInf, .fin s => if s = 0 then none else some (infOf (0 < s))
  | _, _ => none

noncomputable def realUnary : RUn → ExtReal ℝ → Option (ExtReal ℝ)
  | .neg, x => some (negE x)
  | .abs, x => some (match view x with | .fin r => ofReal |r| | _ => ⊤)
  | .exp, x => some (match view x with | .negInf => ofReal 0 | .fin r => ofReal (Real.exp r) | .posInf => ⊤)
  | .log, x => match view x with
    | .negInf => none
    | .fin r => if r < 0 then none else if r = 0 then some ⊥ else some (ofReal (Real.log r))
    | .posInf => some ⊤
  | .sqrt, x => match view x with
    | .negInf => none
    | .fin r => if r < 0 then none else some (ofReal (Real.sqrt r))
    | .posInf => some ⊤
  | .tanh, x => some (match view x with
    | .negInf => ofReal (-1) | .fin r => ofReal (Real.tanh r) | .posInf => ofReal 1)
  | .pow n, x => some (if n = 0 then ofReal 1 else match view x with
    | .fin r => ofReal (r ^ n) | .posInf => ⊤ | .negInf => if n % 2 = 1 then ⊥ else ⊤)
  | .ofInt, x => some x
  | .negInf, _ => some ⊥
  | .posInf, _ => some ⊤
  | .pi, _ => some (ofReal Real.pi)

noncomputable def realBinary : RBin → ExtReal ℝ → ExtReal ℝ → Option (ExtReal ℝ)
  | .add, x, y => addE x y
  | .sub, x, y => addE x (negE y)
  | .mul, x, y => mulE x y
  | .div, x, y => divE x y
  | .max, x, y => some (max x y)
  | .min, x, y => some (min x y)

/-- The real of a finite value, `0` of an infinity. -/
def realOf (x : ExtReal ℝ) : ℝ := x.toReal?.getD 0

@[simp] theorem realOf_ofReal (r : ℝ) : realOf (ofReal r) = r := rfl

open Classical in
/-- A sum over `keys` of extended reals: `-∞` where a term is, `+∞` where a term is, nothing where both are. -/
noncomputable def sumE (keys : Finset ℤ) (g : ℤ → ExtReal ℝ) : Option (ExtReal ℝ) :=
  let anyBot := ∃ j ∈ keys, g j = ⊥
  let anyTop := ∃ j ∈ keys, g j = ⊤
  if anyBot ∧ anyTop then none else if anyBot then some ⊥ else if anyTop then some ⊤
  else some (ofReal (∑ j ∈ keys, realOf (g j)))

/-! ## Operations on values -/

/-- A conjunction or disjunction where an operand may have no value (Kleene's): `c ∧ 0` is `0`, `c ∨ 1` is `1`. -/
def pbinKleene : PBin → Option ℤ → Option ℤ → Option ℤ
  | op, some x, some y => Fn2.eval (.pbin op) x y
  | .and, some x, none | .and, none, some x => if x = 1 then none else some 0
  | .or, some x, none | .or, none, some x => if x = 1 then some 1 else none
  | _, _, _ => none

open Classical in
/-- The body's values at every key of `keys`, or nothing where one has none. -/
noncomputable def everyValued {α : Type} [Inhabited α] (keys : Finset ℤ) (g : ℤ → Option α) : Option (ℤ → α) :=
  if ∀ j ∈ keys, (g j).isSome then some fun j => (g j).getD default else none

open Classical in
/-- Reduction `op` of the values `f j`, `j ∈ [l, h)`. -/
noncomputable def reduceValues (op : RedOp) (l h : ℤ) (f : ℤ → Option SymValue) : Option SymValue :=
  let keys := Finset.Ico l h
  let ints := everyValued keys fun j => (f j).bind asInt
  let reals := everyValued keys fun j => (f j).bind asReal
  match op with
  | .iadd => ints.map fun g => .int (∑ j ∈ keys, g j)
  | .imul => ints.map fun g => .int (∏ j ∈ keys, g j)
  | .imax => ints.bind fun g => if hk : keys.Nonempty then some (.int (keys.sup' hk g)) else none
  | .imin => ints.bind fun g => if hk : keys.Nonempty then some (.int (keys.inf' hk g)) else none
  | .and => ints.map fun g => .int (if ∀ j ∈ keys, g j = 1 then 1 else 0)
  | .or => ints.map fun g => .int (if ∃ j ∈ keys, g j = 1 then 1 else 0)
  | .radd | .msum => reals.bind fun g => (sumE keys g).map .real
  | .rmax => reals.map fun g => .real (keys.sup g)
  | .rmin => reals.bind fun g => if keys.Nonempty then some (.real (keys.inf g)) else none
  | .rmul => reals.bind fun g =>
    if ∀ j ∈ keys, (g j).toReal?.isSome then some (.real (ofReal (∏ j ∈ keys, realOf (g j)))) else none

noncomputable def app1 (I : SymInterp) : Fn1 → Option SymValue → Option SymValue
  | .real .negInf, _ => some (.real ⊥)
  | .real .posInf, _ => some (.real ⊤)
  | .real .pi, _ => some (.real (ofReal Real.pi))
  | .real .ofInt, a => (a.bind asInt).map fun z => .real (ofReal z)
  | .real op, a => (a.bind asReal).bind fun x => (realUnary op x).map .real
  | .specElem n ty, a => (a.bind asIdx).map (I.elem n ty)
  | .initCell w, a => (a.bind asInt).bind fun x => I.var (.initCell x w)
  | .assumed _, a => a
  | .decodeFloat F, a => (a.bind asInt).bind fun z => (FP.ofBits (𝕜 := ℝ) F z).map .real
  | .roundInt r, a => (a.bind asReal).bind fun x => x.toReal?.map fun y => .int (FP.roundInt r y)
  | .lo _, some (.pair lo _) => some lo
  | .hi _, some (.pair _ hi) => some hi
  | f@(.iun ..), a | f@(.popc _), a | f@(.cvt ..), a | f@(.lo _), a | f@(.hi _), a | f@.pnot, a =>
    (a.bind asInt).bind fun x => (f.eval x).map .int
  | f, a => a.bind (I.app1 f)

noncomputable def app2 (I : SymInterp) : Fn2 → Option SymValue → Option SymValue → Option SymValue
  | .real op, a, b => (a.bind asReal).bind fun x => (b.bind asReal).bind fun y => (realBinary op x y).map .real
  | .realCmp c, a, b => (a.bind asReal).bind fun x => (b.bind asReal).map fun y => .int (if c.eval x y then 1 else 0)
  | .pbin op, a, b => (pbinKleene op (a.bind asInt) (b.bind asInt)).map .int
  | .idxCons, a, b => (a.bind asInt).bind fun i => (b.bind asIdx).map fun is => .idx (i :: is)
  | f@(.ibin ..), a, b | f@(.shl _), a, b | f@(.shr _), a, b | f@(.mulWide _), a, b | f@(.setp ..), a, b
  | f@(.pack _), a, b | f@(.addx2 _), a, b | f@(.zbin ..), a, b | f@(.zcmp _), a, b =>
    (a.bind asInt).bind fun x => (b.bind asInt).bind fun y => (f.eval x y).map .int
  | f, a, b => a.bind fun x => b.bind fun y => I.app2 f x y

/-- A ternary operation other than a choice and a reduction (`SymTerm.denote` reads those itself). -/
noncomputable def app3 (I : SymInterp) : Fn3 → Option SymValue → Option SymValue → Option SymValue → Option SymValue
  | f@(.bfe _), a, b, c | f@(.madLo _), a, b, c | f@(.madWide _), a, b, c | f@.prmt, a, b, c =>
    (a.bind asInt).bind fun x => (b.bind asInt).bind fun y => (c.bind asInt).bind fun z => (f.eval x y z).map .int
  | f, a, b, c => a.bind fun x => b.bind fun y => c.bind fun z => I.app3 f x y z

end SymValue

/-- What `x` denotes under interpretation `I`, `s` the keys of the reductions around it (the nearest first). -/
noncomputable def SymTerm.denote (I : SymInterp) (s : List ℤ) : SymTerm → Option SymValue
  | .const z => some (.int z)
  | .var (.bound i) => if h : i < s.length then some (.int s[i]) else I.var (.bound (i - s.length))
  | .var v => I.var v
  | .unknown => none
  | .app1 f a => SymValue.app1 I f (a.denote I s)
  | .app2 f a b => SymValue.app2 I f (a.denote I s) (b.denote I s)
  | .app3 .selp c a b => (c.denote I s).bind SymValue.asInt |>.bind fun k => if k = 1 then a.denote I s else b.denote I s
  | .app3 (.reduce op _) lo hi body =>
    (lo.denote I s).bind SymValue.asInt |>.bind fun l => (hi.denote I s).bind SymValue.asInt |>.bind fun h =>
      SymValue.reduceValues op l h fun j => body.denote I (j :: s)
  | .app3 f a b c => SymValue.app3 I f (a.denote I s) (b.denote I s) (c.denote I s)

/-- Where `eval` gives a term an integer, the term denotes it, under an interpretation whose variables are `eval`'s. -/
theorem SymTerm.denote_of_eval {env : Var → Option ℤ} {I : SymInterp} (hI : ∀ v, I.var v = (env v).map .int)
    (x : SymTerm) {v : ℤ} (h : x.eval env = some v) : x.denote I [] = some (.int v) := by
  induction x generalizing v with
  | const z => simp_all [eval, denote]
  | var w => cases w <;> simp_all [eval, denote]
  | unknown => simp [eval] at h
  | app1 f a iha =>
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hf⟩ := h
    simp only [denote, iha hu]
    cases f <;> simp_all [SymValue.app1, SymValue.asInt, Fn1.evalIn, Fn1.eval]
  | app2 f a b iha ihb =>
    simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, w, hw, hf⟩ := h
    simp only [denote, iha hu, ihb hw]
    cases f <;> simp_all [SymValue.app2, SymValue.asInt, SymValue.pbinKleene, Fn2.eval]
  | app3 f a b c iha ihb ihc =>
    cases f
    case selp =>
      simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, hb⟩ := h
      simp only [denote, iha hk, Option.bind_some, SymValue.asInt]
      split_ifs at hb ⊢
      · exact ihb hb
      · exact ihc hb
    all_goals
      simp only [eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw, z, hz, hf⟩ := h
      simp_all [denote, SymValue.app3, SymValue.asInt, Fn3.eval]

end PtxSem.Symbolic
