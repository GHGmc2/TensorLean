import Reconstruct.Numerics.Dyadic
import Reconstruct.Numerics.FloatSemantics
import Reconstruct.Numerics.Approximate
import Reconstruct.Numerics.Perturbation
import Reconstruct.Numerics.TensorCore
import Reconstruct.Numerics.Widening
import PtxSem.Symbolic.Rounding
import PtxSem.Symbolic.ReadExp
import PtxSem.Symbolic.MetaTheory.ValueEval
import Spec.Lowering.Layout

/-!
# Release-Clean Numerics Proof Core (`Reconstruct.Numerics.Core`)

Pure, zero-`Check`, zero-`ErrorBound`, zero-SMT core definitions and semantic bridge lemmas
for independent Lean-kernel verification (`decide` / step-by-step replay — zero `native_decide`,
zero `sorryAx`) of floating-point rounding error bounds on compiled PTX kernels.

Contains:
1. `CheckTree`: balanced binary tree of boolean checks enabling O(log N) projection from a single
   kernel-verified `by decide` over fast `Dy` arithmetic.
2. `DyEst`, `LaneDyEst`, `WriteDyEst`: exact dyadic error estimates, tolerance checks (`Fits`), and
   their real/field semantics (`Holds`, `fitsAllclose_sound`).
3. `KernelNumericsSummary`, `ReadsWithin`, `ParamsWithin`, `ThreadIn`, `WriteErrorsFit`: static
   summary records and end-to-end Numerics contract stated purely over `PtxSem.Semantics`,
   `SymTerm`, `Spec.Numerics`, and `Spec.Tolerance`.
4. Exact IEEE bit-pattern decoding to `Dy` (`decodeDy`, `decodeDy_sound`) and pure PTX exact vs
   hardware evaluation bridges (`exactVal`, `hwVal_eq_evalVal`, `fit_some_of_abs_le`,
   `hwFit_some_of_abs_le`, `DyEst.flush_sound`, `Fn1`/`Fn2`/`Fn3` exact evaluation lemmas). -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound

/-! ## 1. Balanced Binary Check Tree (O(log N) Projection from One `by decide`) -/

/-- Balanced binary tree of boolean checks: verified once by `by decide`, projected in O(log N)
steps without `List.get` quadratic blowup. -/
inductive CheckTree where
  | leaf (b : Bool)
  | node (l r : CheckTree)
  deriving DecidableEq, Repr

/-- Conjunction of all leaves in a `CheckTree`. -/
def CheckTree.allTrue : CheckTree → Bool
  | .leaf b => b
  | .node l r => l.allTrue && r.allTrue

theorem CheckTree.leaf_of {b : Bool} (h : (CheckTree.leaf b).allTrue = true) : b = true := h

theorem CheckTree.left_of {l r : CheckTree} (h : (CheckTree.node l r).allTrue = true) :
    l.allTrue = true := (Bool.and_eq_true _ _).mp h |>.1

theorem CheckTree.right_of {l r : CheckTree} (h : (CheckTree.node l r).allTrue = true) :
    r.allTrue = true := (Bool.and_eq_true _ _).mp h |>.2

/-! ## 2. Dyadic Error Estimates (`DyEst`, `LaneDyEst`, `WriteDyEst`) -/

/-- Dyadic error & value-range estimate for a scalar float term:
`lo ≤ exact ≤ hi` and `|hw - exact| ≤ rel · |exact| + abs`, with `0 ≤ rel, 0 ≤ abs`. -/
structure DyEst where
  rel : Dy
  abs : Dy
  lo  : Dy
  hi  : Dy
  deriving DecidableEq, Repr, Inhabited

/-- Magnitude upper bound `max(|lo|, |hi|)`. -/
def DyEst.size (e : DyEst) : Dy := e.lo.abs.max e.hi.abs

/-- Magnitude lower bound (`0` when `0 ∈ [lo, hi]`, else `min(|lo|, |hi|)`). -/
def DyEst.magLo (e : DyEst) : Dy :=
  if e.lo.le Dy.zero && Dy.zero.le e.hi then Dy.zero else e.lo.abs.min e.hi.abs

/-- Negated range estimate. -/
def DyEst.neg (e : DyEst) : DyEst := ⟨e.rel, e.abs, e.hi.neg, e.lo.neg⟩

/-- Well-formedness check (`0 ≤ rel ∧ 0 ≤ abs ∧ lo ≤ hi`). -/
def DyEst.valid (e : DyEst) : Bool :=
  e.rel.nonneg && e.abs.nonneg && e.lo.le e.hi

/-- Check whether `src` is at least as tight as `dst` (`dst` weakens `src`). -/
def DyEst.leWeaken (src dst : DyEst) : Bool :=
  dst.rel.nonneg && dst.abs.nonneg &&
  src.rel.le dst.rel && src.abs.le dst.abs &&
  dst.lo.le src.lo && src.hi.le dst.hi

/-- Operand `.ftz` flush transform on `DyEst` (mirrors `ErrorBound.Estimate.flush`). -/
def DyEst.flush (F : FloatFormat) (ftz : Bool) (e : DyEst) : DyEst :=
  let normal : Dy := ⟨1, F.emin⟩
  if ftz && !(e.lo.m == 0 && e.hi.m == 0 && e.abs.m == 0) then
    ⟨e.rel,
      e.abs.add (normal.mul (Dy.one.add e.rel)),
      if normal.le e.lo then e.lo else e.lo.min Dy.zero,
      if e.hi.le normal.neg then e.hi else e.hi.max Dy.zero⟩
  else e

/-- Pure kernel-reducible tolerance check (zero `ℚ` GCD, uses `Dy.leRatLinear` / `Dy.leRat`). -/
def DyEst.fitsTol (e : DyEst) : Option Tolerance → Bool
  | none => e.rel.m == 0 && e.abs.m == 0
  | some .intermediate => true
  | some (.allclose atol rtol) =>
    let mLo := e.magLo
    let mHi := e.size
    Dy.leRatLinear ((e.rel.mul mLo).add e.abs) mLo atol rtol &&
    Dy.leRatLinear ((e.rel.mul mHi).add e.abs) mHi atol rtol
  | some (.relMax maxtol rmstol) =>
    e.abs.m == 0 && e.rel.leRat maxtol && e.rel.leRat rmstol
  | some (.calcDiff δ) =>
    e.abs.m == 0 && (e.rel.mul e.rel).leRat δ
  | some (.scaled _ _) => false
  | some (.byFormat _) => false

/-- Dyadic magnitude-scaled error bound: `|hw - exact| ≤ mag · M + abs` for a term magnitude `M`
satisfying `|exact| ≤ M ≤ magHi`. -/
structure MagDyEst where
  mag   : Dy
  abs   : Dy
  magHi : Dy
  deriving DecidableEq, Repr, Inhabited

def MagDyEst.valid (m : MagDyEst) : Bool :=
  m.mag.nonneg && m.abs.nonneg && m.magHi.nonneg

def MagDyEst.fitsScaled (m : MagDyEst) (tol floor : ℚ) : Bool :=
  m.mag.leRat tol && m.abs.leRat floor

def MagDyEst.leWeaken (src dst : MagDyEst) : Bool :=
  dst.valid && src.mag.le dst.mag && src.abs.le dst.abs && src.magHi.le dst.magHi

/-- Paired lane estimates `(lo, hi)` for packed `f16x2` / `bf16x2` terms. -/
abbrev LaneDyEst := DyEst × DyEst

def LaneDyEst.lane (lanes : LaneDyEst) (hi : Bool) : DyEst :=
  if hi then lanes.2 else lanes.1

/-- Dyadic error estimate supporting `-∞` and `+∞` values alongside finite `DyEst`:
where `exactVal` is defined, either both exact & hw are `-∞` (`negInf`), both are `+∞` (`posInf`),
or both are finite as `fin` specifies. -/
structure InfDyEst where
  fin    : Option DyEst
  negInf : Bool := false
  posInf : Bool := false
  deriving DecidableEq, Repr, Inhabited

def InfDyEst.valid (ie : InfDyEst) : Bool :=
  (ie.fin.all DyEst.valid) && (ie.fin.isSome || ie.negInf || ie.posInf)

def InfDyEst.nonnegB (ie : InfDyEst) : Bool :=
  ie.fin.all fun e => e.rel.nonneg && e.abs.nonneg

def InfDyEst.leWeaken (a b : InfDyEst) : Bool :=
  b.nonnegB &&
  (!a.negInf || b.negInf) &&
  (!a.posInf || b.posInf) &&
  match a.fin, b.fin with
  | none, _ => true
  | some _, none => false
  | some e1, some e2 => DyEst.leWeaken e1 e2

def InfDyEst.ofDy (e : DyEst) : InfDyEst := ⟨some e, false, false⟩
def InfDyEst.onlyNegInf : InfDyEst := ⟨none, true, false⟩
def InfDyEst.onlyPosInf : InfDyEst := ⟨none, false, true⟩

/-- Structured per-write dyadic error certificate (mirrors `ErrorBound.WriteEstimate`). -/
inductive WriteDyEst where
  | exact
  | one (F : FloatFormat) (e : DyEst) (mag : Option MagDyEst := none)
  | pair (ty : FTy) (lanes : LaneDyEst) (mags : Option (MagDyEst × MagDyEst) := none)
  | halves (p : PackTy) (lo hi : WriteDyEst)
  | inf (F : FloatFormat) (ie : InfDyEst)
  | orExactFp (F : FloatFormat) (w : WriteDyEst)
  deriving DecidableEq, Repr

/-- Whether a `WriteDyEst` fits the output view's tolerance. -/
def WriteDyEst.Fits : WriteDyEst → Option Tolerance → Bool
  | .exact, _ => true
  | .one _ _ (some m), some (.scaled tol floor) => m.valid && m.fitsScaled tol floor
  | .one _ e _, tol => e.valid && e.fitsTol tol
  | .pair _ _ (some (ml, mh)), some (.scaled tol floor) =>
    ml.valid && mh.valid && ml.fitsScaled tol floor && mh.fitsScaled tol floor
  | .pair _ (lo, hi) _, tol => lo.valid && hi.valid && lo.fitsTol tol && hi.fitsTol tol
  | .halves _ lo hi, tol => lo.Fits tol && hi.Fits tol
  | .inf _ ie, tol => ie.valid && (ie.fin.all fun e => e.fitsTol tol)
  | .orExactFp _ w, tol => w.Fits tol

/-! ## 3. Exact IEEE Bit-Pattern Decoding to `Dy` (Zero `ℚ`) -/

/-- Decode an IEEE-754 finite bit pattern `z` in format `F` directly into an exact dyadic `m * 2^e`.
Returns `none` for infinities and NaNs. Matches `FloatBits.decode` identically. -/
def decodeDy (F : FloatFormat) (z : ℤ) : Option Dy :=
  let w := FloatBits.width F
  let n : Nat := (z % (2 ^ w : ℤ)).toNat
  let m := n % 2 ^ F.mbits
  let e := (n / 2 ^ F.mbits) % 2 ^ F.ebits
  let neg := decide (n / 2 ^ (F.mbits + F.ebits) = 1)
  let nonFinite := match F.nonFinite with
    | .ieee => decide (e = 2 ^ F.ebits - 1)
    | .fn => decide (e = 2 ^ F.ebits - 1 ∧ m = 2 ^ F.mbits - 1)
    | .fnuz => decide (neg ∧ e = 0 ∧ m = 0)
    | .none => false
  if nonFinite then none
  else
    let sign : Int := if neg then -1 else 1
    if e == 0 then
      some ⟨sign * (m : Int), F.emin - (F.mbits : Int)⟩
    else
      some ⟨sign * (((2 ^ F.mbits : Nat) + m : Nat) : Int), (e : Int) - (F.bias : Int) - (F.mbits : Int)⟩

/-! ## 4. Static Kernel Numerics Summary & Semantic Contracts -/

/-- Input value range from `Spec.Pre`. -/
structure InputRange where
  lo : ℚ
  hi : ℚ
  negInf : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Static view descriptor (mirrors `Check.ViewAddress` metadata without `Check` imports). -/
structure ViewInfo where
  position : Nat
  name     : String
  fmt      : Option FloatFormat := none
  intInfo  : Option (Bool × Width) := none
  deriving DecidableEq, Repr, Inhabited

/-- Static read descriptor referenced by a write's `ptxValue`. -/
structure ReadSummary where
  addr  : SymTerm
  width : Width
  span  : Nat
  view  : Nat
  deriving Repr

/-- Static write descriptor for Numerics verification. -/
structure WriteSummary where
  site       : Nat
  outputView : Nat
  outputName : String
  span       : Nat
  guard      : SymTerm
  ptxValue   : SymTerm
  ptxReads   : List ReadSummary
  tolerance  : Option Tolerance

/-- Static read-definition / read-family / wgmma-element descriptor (shared-memory or cross-thread values). -/
structure ReadDefSummary where
  group   : Nat
  site    : Nat
  part    : Nat
  depth   : Nat
  indices : List Var := []
  body    : SymTerm
  reads   : List ReadSummary
  elems   : Nat := 0
  deriving Repr

/-- Static loop-carried fold descriptor (mirrors `Check.SymFold` without `Check` imports). -/
structure FoldSummary where
  group  : Nat
  site   : Nat
  reg    : Nat × Nat
  depth  : Nat
  thread : SymTerm
  init   : SymTerm
  update : SymTerm
  trips  : Option SymTerm := none
  reads  : List ReadSummary := []
  deriving Repr

/-- Complete static, zero-`Check` kernel summary for Numerics proofs. -/
structure KernelNumericsSummary where
  ntid               : Nat
  inputViews         : List ViewInfo
  inputRanges        : List (String × InputRange)
  floatParams        : List (Nat × Width × FloatFormat × ℚ × ℚ)
  intParams          : List (Nat × Width × ℤ × ℤ)
  sregRanges         : List (SReg × ℤ × ℤ)
  cutValueRanges     : List (Nat × ℤ × ℤ) := []
  cutValueSets       : List (Nat × List ℤ) := []
  readDefs           : List ReadDefSummary := []
  familyDefs         : List ReadDefSummary := []
  wgDefs             : List ReadDefSummary := []
  folds              : List FoldSummary := []
  shiftSites         : List Nat := []
  averageSites       : List (Nat × SymTerm × SymTerm) := []
  zeroOrAtLeastSites : List (Nat × ℚ × SymTerm) := []
  assumedIntRanges   : List (Nat × Width × Bool × ℤ × ℤ × SymTerm) := []
  assumedFloatRanges : List (Nat × FloatFormat × ℚ × ℚ × SymTerm) := []
  writes             : List WriteSummary

/-- Element type of a tensor core multiplicand widened to f32 (`cvt.f32.{bf16,f16}`) or a raw f32 TF32 `wgElemOf`. -/
def widenedElem? : SymTerm → Option FTy
  | .app1 (.cvtData none m (.flt .f32) (.flt ty) _ _) _ =>
    if m = {} ∧ (ty = .bf16 ∨ ty = .f16) then some ty else none
  | .app3 (.wgElemOf ..) _ _ _ => some .f32
  | _ => none

/-- Tensor core dot product (`mmaSum` / `reduce .msum` / `selp` of f32 products of widened `bf16`/`f16` elements). -/
def dotPairs : SymTerm → Option (FTy × List (SymTerm × SymTerm))
  | .app2 .mmaSum a b => do
    let (ty, l) ← dotPairs a
    let (ty', r) ← dotPairs b
    if ty = ty' then pure (ty, l ++ r) else none
  | .app3 (.reduce .msum k) (.const lo) (.const hi) body => do
    let (ty, ps) ← dotPairs body
    let at_ (i : Nat) (x : SymTerm) : SymTerm :=
      x.replace fun v => if v == .bound k then some (.const (lo + i)) else none
    pure (ty, (List.range (hi - lo).toNat).flatMap fun i => ps.map fun (x, y) => (at_ i x, at_ i y))
  | .app2 (.fbin .mul m .f32) x y => do
    guard (m = {})
    let ty ← widenedElem? x
    guard (widenedElem? y = some ty)
    pure (ty, [(x, y)])
  | .app3 .selp c a b => do
    let (ty, l) ← dotPairs a
    let (ty', r) ← dotPairs b
    guard (ty = ty' ∧ l.length = r.length)
    pure (ty, (l.zip r).map fun ((x, y), (x', y')) => (.app3 .selp c x x', .app3 .selp c y y'))
  | _ => none

/-- Integer code of a dot product's element type (`0` = f16, `1` = bf16, `2` = f32/tf32), matching `hwProducts`. -/
def dotTyCode : FTy → Option ℤ
  | .f16 => some 0
  | .bf16 => some 1
  | .f32 => some 2
  | _ => none

/-- Element format of an FP8 tensor core multiplicand decoded to f32 (`decode.e4m3`/`decode.e5m2`). -/
def widenedFp8Elem? : SymTerm → Option FloatFormat
  | .app1 (.decodeFloat F) _ => if F = .e4m3fn ∨ F = .e5m2 then some F else none
  | _ => none

/-- FP8 tensor core dot product (`mmaSum` / `reduce .msum` / `selp` of f32 products of decoded FP8 elements). -/
def dotPairsFp8 : SymTerm → Option (FloatFormat × List (SymTerm × SymTerm))
  | .app2 .mmaSum a b => do
    let (fmt, l) ← dotPairsFp8 a
    let (fmt', r) ← dotPairsFp8 b
    if fmt = fmt' then pure (fmt, l ++ r) else none
  | .app3 (.reduce .msum k) (.const lo) (.const hi) body => do
    let (fmt, ps) ← dotPairsFp8 body
    let at_ (i : Nat) (x : SymTerm) : SymTerm :=
      x.replace fun v => if v == .bound k then some (.const (lo + i)) else none
    pure (fmt, (List.range (hi - lo).toNat).flatMap fun i => ps.map fun (x, y) => (at_ i x, at_ i y))
  | .app2 (.fbin .mul m .f32) x y => do
    guard (m = {})
    let fmt ← widenedFp8Elem? x
    guard (widenedFp8Elem? y = some fmt)
    pure (fmt, [(x, y)])
  | .app3 .selp c a b => do
    let (fmt, l) ← dotPairsFp8 a
    let (fmt', r) ← dotPairsFp8 b
    guard (fmt = fmt' ∧ l.length = r.length)
    pure (fmt, (l.zip r).map fun ((x, y), (x', y')) => (.app3 .selp c x x', .app3 .selp c y y'))
  | _ => none

/-- Integer code of an FP8 dot product's element format (`3` = e4m3fn, `4` = e5m2), matching `hwProductsFp8`. -/
def dotFmtCode (F : FloatFormat) : Option ℤ :=
  if F = .e4m3fn then some 3 else if F = .e5m2 then some 4 else none

/-- Denominator `L` of an inverse term (`rcp(L)`, `rcp(selp _ L 1.0)`, `rcp(selp _ 1.0 L)`, or `selp _ _ (rcp L)`). -/
def denomOf : SymTerm → Option SymTerm
  | .app1 (.fun1 .rcp _ _) (.app3 .selp _ L (.const 1065353216)) => some L
  | .app1 (.fun1 .rcp _ _) (.app3 .selp _ (.const 1065353216) L) => some L
  | .app1 (.fun1 .rcp _ _) L => some L
  | .app3 .selp _ _ r => denomOf r
  | _ => none

mutual
/-- `SymTerm.readExp` keeping raw (un-rewritten) operands beneath `.app1 (.assumed s) a` when `s ∈ sites`,
so `shiftVal` evaluates those shift sites directly with hardware `a.hwVal`. When `sites = []`, equals `readExp`. -/
def readExpShift (sites : List Nat) : SymTerm → SymTerm
  | .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) t (.const c)) =>
    if c = fp32Log2e then .app1 (.fun1 .exp m .f32) (readExpShift sites t)
    else .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (readExpShift sites t) (.const c))
  | .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) t) =>
    if c = fp32Log2e then .app1 (.fun1 .exp m .f32) (readExpShift sites t)
    else .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) (readExpShift sites t))
  | .app2 (.fbin .mul m .f32) (.app1 (.fun1 .lg2 m' .f32) t) (.const c) =>
    if c = fp32Ln2 then .app1 (.fun1 .log m' .f32) (readExpShift sites t)
    else .app2 (.fbin .mul m .f32) (.app1 (.fun1 .lg2 m' .f32) (readExpShift sites t)) (.const c)
  | .app2 (.fbin .mul m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) t) =>
    if c = fp32Ln2 then .app1 (.fun1 .log m' .f32) (readExpShift sites t)
    else .app2 (.fbin .mul m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) (readExpShift sites t))
  | .app3 (.ffma m .f32) (.app1 (.fun1 .lg2 m' .f32) t) (.const c) d =>
    if c = fp32Ln2 then .app2 (.fbin .add m .f32) (.app1 (.fun1 .log m' .f32) (readExpShift sites t)) (readExpShift sites d)
    else .app3 (.ffma m .f32) (.app1 (.fun1 .lg2 m' .f32) (readExpShift sites t)) (.const c) (readExpShift sites d)
  | .app3 (.ffma m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) t) d =>
    if c = fp32Ln2 then .app2 (.fbin .add m .f32) (.app1 (.fun1 .log m' .f32) (readExpShift sites t)) (readExpShift sites d)
    else .app3 (.ffma m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) (readExpShift sites t)) (readExpShift sites d)
  | .app1 (.assumed s) a =>
    if sites.contains s then .app1 (.assumed s) a
    else .app1 (.assumed s) (readExpShift sites a)
  | .app1 g a =>
    match g, log2eMultipleShift sites a with
    | .fun1 .ex2 m .f32, some (z, true) => .app1 (.fun1 .exp m .f32) z
    | _, _ => .app1 g (readExpShift sites a)
  | .app2 g a b => .app2 g (readExpShift sites a) (readExpShift sites b)
  | .app3 g a b c => .app3 g (readExpShift sites a) (readExpShift sites b) (readExpShift sites c)
  | x => x

/-- `SymTerm.log2eMultiple` companion for `readExpShift`. -/
def log2eMultipleShift (sites : List Nat) : SymTerm → Option (SymTerm × Bool)
  | .app2 (.fbin .mul _ .f32) t (.const c) => if c = fp32Log2e then some (readExpShift sites t, true) else none
  | .app2 (.fbin .mul _ .f32) (.const c) t => if c = fp32Log2e then some (readExpShift sites t, true) else none
  | .app2 (.fbin .sub m .f32) a b =>
    match log2eMultipleShift sites a, log2eMultipleShift sites b with
    | some (a', ka), some (b', kb) => some (.app2 (.fbin .sub m .f32) a' b', ka || kb)
    | _, _ => none
  | .app2 (.fbin .add m .f32) a b =>
    match log2eMultipleShift sites a, log2eMultipleShift sites b with
    | some (a', ka), some (b', kb) => some (.app2 (.fbin .add m .f32) a' b', ka || kb)
    | _, _ => none
  | .app3 .selp c a b =>
    match log2eMultipleShift sites a, log2eMultipleShift sites b with
    | some (a', ka), some (b', kb) => some (.app3 .selp (readExpShift sites c) a' b', ka || kb)
    | _, _ => none
  | .const 0 => some (.const 0, false)
  | _ => none
end

/-- Words of 16-bit elements read by `r`. -/
def readWords (r : ReadSummary) : List SymTerm :=
  let cell := SymTerm.app1 (.initCell r.width) r.addr
  if r.span = 2 ∧ r.width = .w32 then [cell]
  else if r.span = 4 ∧ r.width = .w64 then [.app1 (.lo .b64) cell, .app1 (.hi .b64) cell]
  else []

/-- Element terms read by `r`, low first. -/
def readElements (r : ReadSummary) : List SymTerm :=
  let cell := SymTerm.app1 (.initCell r.width) r.addr
  if r.span = 1 then [cell]
  else if r.span = 2 ∧ r.width = .w64 then [.app1 (.lo .b64) cell, .app1 (.hi .b64) cell]
  else (readWords r).flatMap fun x => [.app1 (.lo .b32) x, .app1 (.hi .b32) x]

/-- Signed or unsigned reading of an integer's bits. -/
def signedRead (signed : Bool) (w : Width) (z : ℤ) : ℤ :=
  if signed then toSigned w z else z

/-- Look up float input range of view `pos` in format `F`. -/
def KernelNumericsSummary.inputRange (S : KernelNumericsSummary) (F : FloatFormat) (pos : Nat) :
    Option InputRange := do
  let v ← S.inputViews.find? fun v => v.position == pos
  if v.fmt != some F then none
  S.inputRanges.lookup v.name

/-- Look up integer input range of view `pos`. -/
def KernelNumericsSummary.inputIntRange (S : KernelNumericsSummary) (signed : Bool) (wd : Width) (pos : Nat) :
    Option InputRange := do
  let v ← S.inputViews.find? fun v => v.position == pos
  if v.intInfo != some (signed, wd) then none
  S.inputRanges.lookup v.name

/-- Look up per-byte range of an unsigned 32-bit packed scale view `pos` (key `name ++ ".byte"`). -/
def KernelNumericsSummary.inputByteRange (S : KernelNumericsSummary) (pos : Nat) :
    Option InputRange := do
  let v ← S.inputViews.find? fun v => v.position == pos
  if v.intInfo != some (false, .w32) then none
  S.inputRanges.lookup (v.name ++ ".byte")

/-- Look up float `.param` range `(lo, hi)` at `(off, wd, F)`. -/
def KernelNumericsSummary.paramRange (S : KernelNumericsSummary) (off : Nat) (wd : Width) (F : FloatFormat) :
    Option (ℚ × ℚ) :=
  (S.floatParams.find? fun (o, w, f, _, _) => o == off && w == wd && f == F).map fun (_, _, _, lo, hi) => (lo, hi)

/-- Look up integer `.param` range `(lo, hi)` at `(off, wd)`. -/
def KernelNumericsSummary.intParamRange (S : KernelNumericsSummary) (off : Nat) (wd : Width) :
    Option (ℤ × ℤ) :=
  (S.intParams.find? fun (o, w, _, _) => o == off && w == wd).map fun (_, _, lo, hi) => (lo, hi)

/-! ## 5. Exact/Hardware Semantic Predicates & Pure Bridge Lemmas -/

section Semantics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Exact mathematical value of `t` (interpreting `ex2(x * log2e)` as `exp x`, `lg2(x) * ln2` as `log x`). -/
def exactVal (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : SymTerm) : Option (Val 𝕜) :=
  t.readExp.evalVal env M0

/-- `DyEst.Holds`: exact value is finite in `[lo, hi]` and hardware value is finite within
`rel · |exact| + abs` of it. -/
def DyEst.Holds (e : DyEst) (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (F : FloatFormat) (t : SymTerm) : Prop :=
  (0 : 𝕜) ≤ e.rel.toField ∧ (0 : 𝕜) ≤ e.abs.toField ∧
  ∀ vExact : Val 𝕜, exactVal env M0 t = some vExact →
    ∃ (exact hw : 𝕜) (vHw : Val 𝕜), t.hwVal unspecified env M0 = some vHw ∧
      FP.ofVal F vExact = some (exact : ExtReal 𝕜) ∧
      FP.ofVal F vHw = some (hw : ExtReal 𝕜) ∧
      e.lo.toField ≤ exact ∧ exact ≤ e.hi.toField ∧
      |hw - exact| ≤ e.rel.toField * |exact| + e.abs.toField

/-- `LaneDyEst.Holds`: packed float term holds its low and high lane estimates. -/
def LaneDyEst.Holds (lanes : LaneDyEst) (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (ty : FTy) (t : SymTerm) : Prop :=
  (∀ hi : Bool, (0 : 𝕜) ≤ (lanes.lane hi).rel.toField ∧ (0 : 𝕜) ≤ (lanes.lane hi).abs.toField) ∧
  ∀ vExact : Val 𝕜, exactVal env M0 t = some vExact →
    ∃ vHw : Val 𝕜, t.hwVal unspecified env M0 = some vHw ∧
      ∀ hi : Bool, ∃ exact hw : 𝕜,
        FP.elem ty hi vExact = some (exact : ExtReal 𝕜) ∧
        FP.elem ty hi vHw = some (hw : ExtReal 𝕜) ∧
        (lanes.lane hi).lo.toField ≤ exact ∧ exact ≤ (lanes.lane hi).hi.toField ∧
        |hw - exact| ≤ (lanes.lane hi).rel.toField * |exact| + (lanes.lane hi).abs.toField

/-- `MagDyEst.Holds`: exact and hardware values are finite, with a term magnitude `M` in
`[|exact|, magHi]` such that `|hw - exact| ≤ mag · M + abs`. -/
def MagDyEst.Holds (m : MagDyEst) (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (F : FloatFormat) (t : SymTerm) : Prop :=
  (0 : 𝕜) ≤ m.mag.toField ∧ (0 : 𝕜) ≤ m.abs.toField ∧ (0 : 𝕜) ≤ m.magHi.toField ∧
  ∀ vExact : Val 𝕜, exactVal env M0 t = some vExact →
    ∃ (exact hw M : 𝕜) (vHw : Val 𝕜), t.hwVal unspecified env M0 = some vHw ∧
      FP.ofVal F vExact = some (exact : ExtReal 𝕜) ∧
      FP.ofVal F vHw = some (hw : ExtReal 𝕜) ∧
      |exact| ≤ M ∧ M ≤ m.magHi.toField ∧
      |hw - exact| ≤ m.mag.toField * M + m.abs.toField

/-- `InfDyEst.Holds`: where `exactVal` is defined, both readings are `-∞` (`negInf`), both are `+∞`
(`posInf`), or both are finite satisfying `fin`. -/
def InfDyEst.Holds (ie : InfDyEst) (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (F : FloatFormat) (t : SymTerm) : Prop :=
  (∀ e, ie.fin = some e → (0 : 𝕜) ≤ e.rel.toField ∧ (0 : 𝕜) ≤ e.abs.toField) ∧
  ∀ vExact : Val 𝕜, exactVal env M0 t = some vExact →
    ∃ vHw : Val 𝕜, t.hwVal unspecified env M0 = some vHw ∧
      ((ie.negInf = true ∧ FP.ofVal F vExact = some ⊥ ∧ FP.ofVal F vHw = some ⊥) ∨
       (ie.posInf = true ∧ FP.ofVal F vExact = some ⊤ ∧ FP.ofVal F vHw = some ⊤) ∨
       (∃ e, ie.fin = some e ∧ ∃ exact hw : 𝕜,
         FP.ofVal F vExact = some (exact : ExtReal 𝕜) ∧
         FP.ofVal F vHw = some (hw : ExtReal 𝕜) ∧
         e.lo.toField ≤ exact ∧ exact ≤ e.hi.toField ∧
         |hw - exact| ≤ e.rel.toField * |exact| + e.abs.toField))

/-- `WriteDyEst.Holds`: write estimate holds of write value term `t`. -/
def WriteDyEst.Holds (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) :
    WriteDyEst → SymTerm → Prop
  | .exact, t => ∀ v, exactVal env M0 t = some v → t.hwVal unspecified env M0 = some v
  | .one F e m?, t =>
    e.Holds unspecified env M0 F t ∧ (match m? with | some m => m.Holds unspecified env M0 F t | none => True)
  | .pair ty lanes m?, t =>
    lanes.Holds unspecified env M0 ty t ∧
    (match m? with
     | some (ml, mh) =>
       (0 : 𝕜) ≤ ml.mag.toField ∧ (0 : 𝕜) ≤ ml.abs.toField ∧ (0 : 𝕜) ≤ ml.magHi.toField ∧
       (0 : 𝕜) ≤ mh.mag.toField ∧ (0 : 𝕜) ≤ mh.abs.toField ∧ (0 : 𝕜) ≤ mh.magHi.toField ∧
       ∀ vExact, exactVal env M0 t = some vExact →
         ∃ vHw, t.hwVal unspecified env M0 = some vHw ∧
           (∃ ex hw M : 𝕜, FP.elem ty false vExact = some (ex : ExtReal 𝕜) ∧
             FP.elem ty false vHw = some (hw : ExtReal 𝕜) ∧ |ex| ≤ M ∧ M ≤ ml.magHi.toField ∧
             |hw - ex| ≤ ml.mag.toField * M + ml.abs.toField) ∧
           (∃ ex hw M : 𝕜, FP.elem ty true vExact = some (ex : ExtReal 𝕜) ∧
             FP.elem ty true vHw = some (hw : ExtReal 𝕜) ∧ |ex| ≤ M ∧ M ≤ mh.magHi.toField ∧
             |hw - ex| ≤ mh.mag.toField * M + mh.abs.toField)
     | none => True)
  | .halves p lo hi, t =>
    lo.Holds unspecified env M0 (.app1 (.lo p) t) ∧ hi.Holds unspecified env M0 (.app1 (.hi p) t)
  | .inf F ie, t => ie.Holds unspecified env M0 F t
  | .orExactFp F w, t =>
    (∀ v, exactVal env M0 t = some v →
      ∃ vH, t.hwVal unspecified env M0 = some vH ∧ FP.ofVal F vH = FP.ofVal F v) ∨
    w.Holds unspecified env M0 t

/-- Thread index `tid` lies in `[0, ntid)`. -/
def ThreadIn (ntid : ℕ) (env : Var → Option (Val 𝕜)) : Prop :=
  ∃ t : ℤ, env .tid = some (.int t) ∧ 0 ≤ t ∧ t < ntid

/-- Every element read by a list of `ReadSummary`s satisfies its input view's spec range & word invariant. -/
def KernelNumericsSummary.ReadsWithinList (S : KernelNumericsSummary) (reads : List ReadSummary)
    (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  (∀ r ∈ reads, ∀ s ∈ readElements r, ∀ F ρ, S.inputRange F r.view = some ρ →
    ∀ v, s.evalVal env M0 = some v → (ρ.negInf = true ∧ FP.ofVal F v = some ⊥) ∨
      ∃ x : 𝕜, FP.ofVal F v = some (x : ExtReal 𝕜) ∧ (ρ.lo : 𝕜) ≤ x ∧ x ≤ ρ.hi) ∧
  (∀ r ∈ reads, ∀ s ∈ readElements r, ∀ signed wd ρ, S.inputIntRange signed wd r.view = some ρ →
    ∀ v, s.evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ wd.bits ∧
      (ρ.lo : 𝕜) ≤ (signedRead signed wd z : 𝕜) ∧ (signedRead signed wd z : 𝕜) ≤ ρ.hi) ∧
  (∀ r ∈ reads, ∀ x ∈ readWords r, ∀ F ρ, S.inputRange F r.view = some ρ →
    ∀ v, x.evalVal env M0 = some v → v.IsWordOf F) ∧
  ∀ r ∈ reads, ∀ s ∈ readElements r, ∀ ρ, S.inputByteRange r.view = some ρ →
    ∀ v, s.evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ 32 ∧
      ∀ j : Fin 4, (ρ.lo : 𝕜) ≤ ((z / 256 ^ (j : ℕ) % 256 : ℤ) : 𝕜) ∧
        ((z / 256 ^ (j : ℕ) % 256 : ℤ) : 𝕜) ≤ ρ.hi

/-- Every element read by write `w` satisfies its input view's spec range & word invariant. -/
def KernelNumericsSummary.ReadsWithin (S : KernelNumericsSummary) (w : WriteSummary)
    (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  S.ReadsWithinList w.ptxReads env M0

/-- Valuation `env` with thread index `t` and iteration `k` at loop depth `d`. -/
def envAt (env : Var → Option (Val 𝕜)) (d : ℕ) (t k : ℤ) : Var → Option (Val 𝕜) := fun v =>
  if v = .tid then some (.int t) else if v = .iter d then some (.int k) else env v

/-- Valuation `env` with thread `t`, iteration `k` at depth `d`, and family indices `vs` at `is`. -/
def envAtIndices (env : Var → Option (Val 𝕜)) (d : ℕ) (t k : ℤ) (vs : List Var) (is : List ℤ) :
    Var → Option (Val 𝕜) := fun v =>
  match (vs.zip is).lookup v with
  | some z => some (.int z)
  | none => envAt env d t k v

/-- Valuation `env` with thread `t`, iteration `k` at depth `d`, and wgmma box element index `n`. -/
def envAtElem (env : Var → Option (Val 𝕜)) (d : ℕ) (t k n : ℤ) : Var → Option (Val 𝕜) := fun v =>
  if v = .boxElem then some (.int n) else envAt env d t k v

/-- Whether a variable is CTA/iteration/family/box-local (modified by `envAt`/`envAtIndices`/`envAtElem`). -/
def isLocalVar : Var → Bool
  | .tid | .iter _ | .partIndex _ _ | .boxElem => true
  | _ => false

/-- Whether `t` mentions no local variables (`tid`, `iter`, `partIndex`, `boxElem`) and no `familyReadOf`/`wgElemOf`/`reduce`/`substHoles` calls. -/
def noLocalVars : SymTerm → Bool
  | .var v => !isLocalVar v
  | .const _ | .unknown => true
  | .app1 _ a => noLocalVars a
  | .app2 _ a b => noLocalVars a && noLocalVars b
  | .app3 (.familyReadOf ..) _ _ _ | .app3 (.wgElemOf ..) _ _ _
  | .app3 (.reduce ..) _ _ _ | .app3 (.substHoles ..) _ _ _ => false
  | .app3 _ a b c => noLocalVars a && noLocalVars b && noLocalVars c

/-- Two environments agree on all global / call variables (`.param`, `.sreg`, `.carriedAt/HwAt`,
`.readAt/HwAt`, `.familyAt/HwAt`, `.wgElemAt/HwAt`). -/
def EnvGlobalAgree (env0 env : Var → Option (Val 𝕜)) : Prop :=
  ∀ v : Var, isLocalVar v = false → env v = env0 v

theorem EnvGlobalAgree.refl (env0 : Var → Option (Val 𝕜)) : EnvGlobalAgree env0 env0 :=
  fun _ _ => rfl

theorem EnvGlobalAgree.envAt {env0 env : Var → Option (Val 𝕜)} (h : EnvGlobalAgree env0 env)
    (d : ℕ) (t k : ℤ) : EnvGlobalAgree env0 (envAt env d t k) := by
  intro v hv
  have h1 : v ≠ .tid := by intro heq; subst heq; simp [isLocalVar] at hv
  have h2 : v ≠ .iter d := by intro heq; subst heq; simp [isLocalVar] at hv
  simp only [Numerics.envAt, h1, h2, ↓reduceIte]
  exact h v hv

theorem EnvGlobalAgree.envAtIndices {env0 env : Var → Option (Val 𝕜)} (h : EnvGlobalAgree env0 env)
    (d : ℕ) (t k : ℤ) {vs : List Var} (hvs : vs.all isLocalVar = true) (is : List ℤ) :
    EnvGlobalAgree env0 (envAtIndices env d t k vs is) := by
  intro v hv
  unfold Numerics.envAtIndices
  have hlook : (vs.zip is).lookup v = none := by
    induction vs generalizing is with
    | nil => rfl
    | cons a as ih =>
      cases is with
      | nil => rfl
      | cons z zs =>
        simp only [List.all_cons, Bool.and_eq_true] at hvs
        have hne : (v == a) = false := by
          cases hba : (v == a) with
          | false => rfl
          | true =>
            have heq : v = a := beq_iff_eq.mp hba
            subst heq; rw [hv] at hvs; cases hvs.1
        simp only [List.zip_cons_cons, List.lookup, hne]
        exact ih hvs.2 zs
  rw [hlook]
  exact h.envAt d t k v hv

theorem EnvGlobalAgree.envAtElem {env0 env : Var → Option (Val 𝕜)} (h : EnvGlobalAgree env0 env)
    (d : ℕ) (t k n : ℤ) : EnvGlobalAgree env0 (envAtElem env d t k n) := by
  intro v hv
  have h1 : v ≠ .boxElem := by intro heq; subst heq; simp [isLocalVar] at hv
  simp only [Numerics.envAtElem, h1, ↓reduceIte]
  exact h.envAt d t k v hv

/-- Whether `v` stores an exact call value (differs between original exact env and shift-reading `envS`). -/
def isExactCallVar : Var → Bool
  | .carriedAt .. | .readAt .. | .familyAt .. | .wgElemAt .. => true
  | _ => false

/-- `envS` agrees with `envHw` on every non-exact-call variable (locals, `.param`, `.sreg`, `*HwAt`, `*Dot*`). -/
def EnvShiftAgree (envS envHw : Var → Option (Val 𝕜)) : Prop :=
  ∀ v : Var, isExactCallVar v = false → envS v = envHw v

theorem EnvShiftAgree.refl (env : Var → Option (Val 𝕜)) : EnvShiftAgree env env :=
  fun _ _ => rfl

theorem EnvShiftAgree.envAt {envS envHw : Var → Option (Val 𝕜)} (h : EnvShiftAgree envS envHw)
    (d : ℕ) (t k : ℤ) : EnvShiftAgree (envAt envS d t k) (envAt envHw d t k) := by
  intro v hv
  simp only [Numerics.envAt]
  split_ifs
  · rfl
  · rfl
  · exact h v hv

theorem EnvShiftAgree.envAtIndices {envS envHw : Var → Option (Val 𝕜)} (h : EnvShiftAgree envS envHw)
    (d : ℕ) (t k : ℤ) (vs : List Var) (is : List ℤ) :
    EnvShiftAgree (envAtIndices envS d t k vs is) (envAtIndices envHw d t k vs is) := by
  intro v hv
  simp only [Numerics.envAtIndices]
  cases (vs.zip is).lookup v with
  | some z => rfl
  | none => exact h.envAt d t k v hv

theorem EnvShiftAgree.envAtElem {envS envHw : Var → Option (Val 𝕜)} (h : EnvShiftAgree envS envHw)
    (d : ℕ) (t k n : ℤ) : EnvShiftAgree (envAtElem envS d t k n) (envAtElem envHw d t k n) := by
  intro v hv
  simp only [Numerics.envAtElem]
  split_ifs
  · rfl
  · exact h.envAt d t k v hv

/-- Exact-mode evaluation where `.app1 (.assumed s) a` with `s ∈ sites` yields hardware `a.hwVal`. -/
def shiftEvalVal (sites : List Nat) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : SymTerm → Option (Val 𝕜)
  | .const z => some (.int z)
  | .var v => envS v
  | .app1 (.assumed s) a =>
    if sites.contains s then a.hwVal unspecified envHw M0
    else shiftEvalVal sites unspecified envS envHw M0 a
  | .app1 f a => do f.evalVal M0 (← shiftEvalVal sites unspecified envS envHw M0 a)
  | .app2 f a b => do
    f.evalVal envS M0 (← shiftEvalVal sites unspecified envS envHw M0 a)
      (← shiftEvalVal sites unspecified envS envHw M0 b)
  | .app3 .selp c a b => do
    if (← shiftEvalVal sites unspecified envS envHw M0 c) = .int 1 then
      shiftEvalVal sites unspecified envS envHw M0 a
    else shiftEvalVal sites unspecified envS envHw M0 b
  | .app3 (.wgElemOf g s w) a b c => do
    match ← shiftEvalVal sites unspecified envS envHw M0 a,
          ← shiftEvalVal sites unspecified envS envHw M0 b,
          ← shiftEvalVal sites unspecified envS envHw M0 c with
    | .int t, .int k, .int n => envS (.wgElemAt g s w t k n)
    | _, _, _ => none
  | .app3 (.familyReadOf g s f) a b c => do
    match ← shiftEvalVal sites unspecified envS envHw M0 a,
          ← shiftEvalVal sites unspecified envS envHw M0 b, c.indexInts envS with
    | .int t, .int k, some is => envS (.familyAt g s f t k is)
    | _, _, _ => none
  | .app3 (.reduce .msum k) lo hi body | .app3 (.reduce .radd k) lo hi body => do
    let .int l ← shiftEvalVal sites unspecified envS envHw M0 lo | none
    let .int h ← shiftEvalVal sites unspecified envS envHw M0 hi | none
    msumOf (fun a b => Fn2.mmaSum.evalVal envS M0 a b)
      ((List.range (h - l).toNat).map fun i =>
        shiftEvalVal sites unspecified
          (fun v => if v == .bound k then some (.int (l + i)) else envS v)
          (fun v => if v == .bound k then some (.int (l + i)) else envHw v) M0 body)
  | .app3 f a b c => do
    f.evalVal (← shiftEvalVal sites unspecified envS envHw M0 a)
      (← shiftEvalVal sites unspecified envS envHw M0 b)
      (← shiftEvalVal sites unspecified envS envHw M0 c)
  | .unknown => none

/-- Shift-reading mathematical value of `t`: reads `exp`/`log` via `readExpShift` while preserving raw
operands beneath `sites` so `shiftEvalVal` takes `a.hwVal` at each shift assert site. -/
def shiftVal (sites : List Nat) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : SymTerm) : Option (Val 𝕜) :=
  shiftEvalVal sites unspecified envS envHw M0 (readExpShift sites t)

/-- Exact sum of left-hand weights of a dot-product factor list under shift-reading. -/
def dotLeftSum (sites : List Nat) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : List (SymTerm × SymTerm) → Option 𝕜
  | [] => some 0
  | (x, _) :: rest => do
    let vx ← shiftVal sites unspecified envS envHw M0 x
    let some rx := (← FP.ofVal .fp32 vx).toReal? | none
    let rrest ← dotLeftSum sites unspecified envS envHw M0 rest
    pure (rx + rrest)

/-- Deterministic exact weight sum `W(O)` of a weighted-MMA accumulator term `O` (transparent,
zero `opaque`, zero free existentials). -/
def weightSumVal (sites : List Nat) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (envW : Var → Option 𝕜) (M0 : Mem 𝕜) : SymTerm → Option 𝕜
  | .app2 .mmaAcc c d => do
    let wc ← match c with
      | .const 0 => some 0
      | _ => weightSumVal sites unspecified envS envHw envW M0 c
    let wd ← match d with
      | .app2 (.readOf g s j) t k => do
        let .int tv ← shiftVal sites unspecified envS envHw M0 t | none
        let .int kv ← shiftVal sites unspecified envS envHw M0 k | none
        envW (.readAt g s j tv kv)
      | .app3 (.familyReadOf g s f) t k i => do
        let .int tv ← shiftVal sites unspecified envS envHw M0 t | none
        let .int kv ← shiftVal sites unspecified envS envHw M0 k | none
        let is ← i.indexInts envS
        envW (.familyAt g s f tv kv is)
      | _ =>
        match dotPairs d with
        | some (_, ps) => dotLeftSum sites unspecified envS envHw M0 ps
        | none => none
    pure (wc + wd)
  | .app2 (.fbin .mul _ .f32) a b =>
    match weightSumVal sites unspecified envS envHw envW M0 a with
    | some wa => do
      let vb ← shiftVal sites unspecified envS envHw M0 b
      let some sb := (← FP.ofVal .fp32 vb).toReal? | none
      pure (wa * sb)
    | none => do
      let wb ← weightSumVal sites unspecified envS envHw envW M0 b
      let va ← shiftVal sites unspecified envS envHw M0 a
      let some sa := (← FP.ofVal .fp32 va).toReal? | none
      pure (sa * wb)
  | .app3 .selp c a b => do
    if (← shiftVal sites unspecified envS envHw M0 c) = .int 1 then
      weightSumVal sites unspecified envS envHw envW M0 a
    else
      weightSumVal sites unspecified envS envHw envW M0 b
  | .app2 (.carried s c i) t k => do
    let .int tv ← shiftVal sites unspecified envS envHw M0 t | none
    let .int kv ← shiftVal sites unspecified envS envHw M0 k | none
    envW (.carriedAt s c i tv kv)
  | .app1 (.assumed _) a =>
    weightSumVal sites unspecified envS envHw envW M0 a
  | .const 0 => some 0
  | _ => none

/-- A `readDef` evaluates identically to its body at every `(t, k)` in both exact and hw readings. -/
def ReadDefSummary.ReadRuns (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (d : ReadDefSummary) : Prop :=
  ∀ t k : ℤ,
    env (.readAt d.group d.site d.part t k) = exactVal (envAt env d.depth t k) M0 d.body ∧
    env (.readHwAt d.group d.site d.part t k) = d.body.hwVal unspecified (envAt env d.depth t k) M0

/-- A `familyDef` evaluates identically to its body at every `(t, k, is)` in both exact and hw readings. -/
def ReadDefSummary.FamilyRuns (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (d : ReadDefSummary) : Prop :=
  ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
    env (.familyAt d.group d.site d.part t k is) =
      exactVal (envAtIndices env d.depth t k d.indices is) M0 d.body ∧
    env (.familyHwAt d.group d.site d.part t k is) =
      d.body.hwVal unspecified (envAtIndices env d.depth t k d.indices is) M0

/-- A `wgDef` evaluates identically to its body at every `(t, k, n)` in both exact and hw readings. -/
def ReadDefSummary.ElementRuns (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (d : ReadDefSummary) : Prop :=
  ∀ t k n : ℤ,
    env (.wgElemAt d.group d.site d.part t k n) = exactVal (envAtElem env d.depth t k n) M0 d.body ∧
    env (.wgElemHwAt d.group d.site d.part t k n) = d.body.hwVal unspecified (envAtElem env d.depth t k n) M0

/-- A dot-product `readDef` exposes its hardware factor values to `hwProducts` (or `hwProductsFp8`). -/
def ReadDefSummary.DotRuns (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (d : ReadDefSummary) : Prop :=
  (∀ ty ps, dotPairs d.body = some (ty, ps) →
    (∃ c, dotTyCode ty = some c ∧ env (.dotTyAt d.group d.site d.part) = some (.int c)) ∧
    env (.dotLenAt d.group d.site d.part) = some (.int ps.length) ∧
    ∀ t k : ℤ, ∀ i (h : i < ps.length),
      env (.dotFactorHwAt d.group d.site d.part t k i false) = ps[i].1.hwVal unspecified (envAt env d.depth t k) M0 ∧
      env (.dotFactorHwAt d.group d.site d.part t k i true) = ps[i].2.hwVal unspecified (envAt env d.depth t k) M0) ∧
  (∀ fmt ps, dotPairsFp8 d.body = some (fmt, ps) →
    (∃ c, dotFmtCode fmt = some c ∧ env (.dotTyAt d.group d.site d.part) = some (.int c)) ∧
    env (.dotLenAt d.group d.site d.part) = some (.int ps.length) ∧
    ∀ t k : ℤ, ∀ i (h : i < ps.length),
      env (.dotFactorHwAt d.group d.site d.part t k i false) = ps[i].1.hwVal unspecified (envAt env d.depth t k) M0 ∧
      env (.dotFactorHwAt d.group d.site d.part t k i true) = ps[i].2.hwVal unspecified (envAt env d.depth t k) M0)

/-- A dot-product `familyDef` exposes its hardware factor values to `hwProducts` (or `hwProductsFp8`). -/
def ReadDefSummary.FamilyDotRuns (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (d : ReadDefSummary) : Prop :=
  (∀ ty ps, dotPairs d.body = some (ty, ps) →
    (∃ c, dotTyCode ty = some c ∧ env (.familyDotTyAt d.group d.site d.part) = some (.int c)) ∧
    env (.familyDotLenAt d.group d.site d.part) = some (.int ps.length) ∧
    ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length → ∀ i (h : i < ps.length),
      env (.familyDotFactorHwAt d.group d.site d.part t k is i false) =
        ps[i].1.hwVal unspecified (envAtIndices env d.depth t k d.indices is) M0 ∧
      env (.familyDotFactorHwAt d.group d.site d.part t k is i true) =
        ps[i].2.hwVal unspecified (envAtIndices env d.depth t k d.indices is) M0) ∧
  (∀ fmt ps, dotPairsFp8 d.body = some (fmt, ps) →
    (∃ c, dotFmtCode fmt = some c ∧ env (.familyDotTyAt d.group d.site d.part) = some (.int c)) ∧
    env (.familyDotLenAt d.group d.site d.part) = some (.int ps.length) ∧
    ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length → ∀ i (h : i < ps.length),
      env (.familyDotFactorHwAt d.group d.site d.part t k is i false) =
        ps[i].1.hwVal unspecified (envAtIndices env d.depth t k d.indices is) M0 ∧
      env (.familyDotFactorHwAt d.group d.site d.part t k is i true) =
        ps[i].2.hwVal unspecified (envAtIndices env d.depth t k d.indices is) M0)

/-- Outer loop iteration packing matching `LoopFold.ownAt` / `iterationOperand`:
`iterPack base 0 = base`; for `d > 0`, adds `2^(64*(i+1)) · iter i` for `i = 0 .. d - 1`. -/
def iterPack (base : SymTerm) : ℕ → SymTerm
  | 0 => base
  | d + 1 => .app2 (.zbin .add .int) (iterPack base d)
      (.app2 (.zbin .mul .int) (.const (2 ^ (64 * (d + 1)))) (.var (.iter d)))

/-- Evaluation of the outer-loop packing offset in `env` (`0` when `d = 0`). -/
def outerIterOffset (env : Var → Option (Val 𝕜)) : ℕ → ℤ
  | 0 => 0
  | d + 1 =>
    outerIterOffset env d + (2 : ℤ) ^ (64 * (d + 1)) * (match env (.iter d) with | some (.int z) => z | _ => 0)

/-- Carried-value key for depth `d` and inner iteration `k`: definitionally `k` when `d = 0`,
and `k + outerIterOffset env d` for nested loops (`d > 0`), matching `LoopFold.ownAt`. -/
def foldKey (env : Var → Option (Val 𝕜)) (d : ℕ) (k : ℤ) : ℤ :=
  match d with
  | 0 => k
  | _ => k + outerIterOffset env d

theorem outerIterOffset_congr {env₁ env₂ : Var → Option (Val 𝕜)} {d : ℕ}
    (h : ∀ i < d, env₁ (.iter i) = env₂ (.iter i)) :
    outerIterOffset env₁ d = outerIterOffset env₂ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [outerIterOffset, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h d (Nat.lt_succ_self d)]

theorem foldKey_congr {env₁ env₂ : Var → Option (Val 𝕜)} {d : ℕ} (k : ℤ)
    (h : ∀ i < d, env₁ (.iter i) = env₂ (.iter i)) :
    foldKey env₁ d k = foldKey env₂ d k := by
  cases d with
  | zero => rfl
  | succ d => simp only [foldKey, outerIterOffset_congr h]

theorem outerIterOffset_envAt (env : Var → Option (Val 𝕜)) (d : ℕ) (t k : ℤ) :
    outerIterOffset (envAt env d t k) d = outerIterOffset env d :=
  outerIterOffset_congr fun i hi => by
    have h1 : Var.iter i ≠ .tid := by intro h; cases h
    have h2 : Var.iter i ≠ .iter d := by intro h; cases h; omega
    simp [envAt, h1, h2]

theorem foldKey_envAt (env : Var → Option (Val 𝕜)) (d : ℕ) (t k m : ℤ) :
    foldKey (envAt env d t k) d m = foldKey env d m := by
  cases d with
  | zero => rfl
  | succ d => simp only [foldKey, outerIterOffset_envAt]

theorem evalVal_iterPack {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {base : SymTerm} {d : ℕ} {z : ℤ}
    (h : (iterPack base d).evalVal env M0 = some (.int z)) :
    ∃ kb : ℤ, base.evalVal env M0 = some (.int kb) ∧ z = foldKey env d kb ∧
      ∀ i < d, ∃ zi : ℤ, env (.iter i) = some (.int zi) := by
  induction d generalizing z with
  | zero =>
    exact ⟨z, h, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ d ih =>
    simp only [iterPack, SymTerm.evalVal, Option.bind_eq_bind] at h
    cases hA : (iterPack base d).evalVal env M0 with
    | none => simp [hA] at h
    | some vA =>
      cases hI : env (.iter d) with
      | none => simp [hA, hI] at h
      | some vI =>
        simp only [hA, hI, Option.bind_some] at h
        cases vA <;> try (simp [Fn2.evalVal] at h)
        cases vI <;> try (simp [Fn2.evalVal] at h)
        rename_i zA zI
        simp only [Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.bind_some, Option.some.injEq,
          Val.int.injEq] at h
        obtain ⟨kb, hkb, hzA, hout⟩ := ih hA
        refine ⟨kb, hkb, ?_, fun i hi => ?_⟩
        · cases d with
          | zero =>
            simp only [foldKey, outerIterOffset, hI, zero_add] at hzA ⊢
            rw [← h, hzA]
          | succ d' =>
            simp only [foldKey, outerIterOffset, hI] at hzA ⊢
            rw [← h, hzA]; push_cast; ring
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hout i hlt
          · exact ⟨zI, hI⟩

theorem evalVal_iterPack_of {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {base : SymTerm} {d : ℕ} {kb : ℤ}
    (hb : base.evalVal env M0 = some (.int kb))
    (hout : ∀ i < d, ∃ zi : ℤ, env (.iter i) = some (.int zi)) :
    (iterPack base d).evalVal env M0 = some (.int (foldKey env d kb)) := by
  induction d with
  | zero => exact hb
  | succ d ih =>
    obtain ⟨zd, hzd⟩ := hout d (Nat.lt_succ_self d)
    have hprev := ih (fun i hi => hout i (Nat.lt_succ_of_lt hi))
    simp only [iterPack, SymTerm.evalVal, Option.bind_eq_bind, hprev, hzd, Option.bind_some,
      Fn2.evalVal, ZBin.evalInt, ZTy.holds, Bool.and_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Option.map_some]
    congr 2
    cases d with
    | zero => simp [foldKey, outerIterOffset, hzd]
    | succ d' => simp [foldKey, outerIterOffset, hzd]; push_cast; ring

theorem iterPack_noRounding {base : SymTerm} {d : ℕ} (h : base.noRounding = true) :
    (iterPack base d).noRounding = true := by
  induction d with
  | zero => exact h
  | succ d ih => simp [iterPack, SymTerm.noRounding, Fn2.rounds, ih]

/-- A loop fold evaluates from `init` at `k = 0` and steps via `update` at `k + 1` for every `0 ≤ k < trips`. -/
def FoldSummary.FoldRuns (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (f : FoldSummary) : Prop :=
  f.thread = .var .tid → ∀ t : ℤ,
    env (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey env f.depth 0)) = exactVal (envAt env f.depth t 0) M0 f.init ∧
    env (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env f.depth 0)) = f.init.hwVal unspecified (envAt env f.depth t 0) M0 ∧
    ∀ k : ℤ, 0 ≤ k →
      (∀ n, (f.trips.bind fun c => c.evalVal (envAt env f.depth t k) M0) = some (.int n) → k < n) →
      env (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey env f.depth (k + 1))) = exactVal (envAt env f.depth t k) M0 f.update ∧
      env (.carriedHwAt f.site f.reg.1 f.reg.2 t (foldKey env f.depth (k + 1))) = f.update.hwVal unspecified (envAt env f.depth t k) M0

/-- Shift-reading evaluation equations for every `readDef`, `familyDef`, `wgDef`, and `fold` of `S`. -/
def KernelNumericsSummary.DefsRunShift (S : KernelNumericsSummary) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  (∀ d ∈ S.readDefs, ∀ t k : ℤ,
    envS (.readAt d.group d.site d.part t k) =
      shiftVal S.shiftSites unspecified (envAt envS d.depth t k) (envAt envHw d.depth t k) M0 d.body) ∧
  (∀ d ∈ S.familyDefs, ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
    envS (.familyAt d.group d.site d.part t k is) =
      shiftVal S.shiftSites unspecified
        (envAtIndices envS d.depth t k d.indices is) (envAtIndices envHw d.depth t k d.indices is) M0 d.body) ∧
  (∀ d ∈ S.wgDefs, ∀ t k n : ℤ,
    envS (.wgElemAt d.group d.site d.part t k n) =
      shiftVal S.shiftSites unspecified (envAtElem envS d.depth t k n) (envAtElem envHw d.depth t k n) M0 d.body) ∧
  (∀ f ∈ S.folds, f.thread = .var .tid → ∀ t : ℤ,
    envS (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw f.depth 0)) =
      shiftVal S.shiftSites unspecified (envAt envS f.depth t 0) (envAt envHw f.depth t 0) M0 f.init ∧
    ∀ k : ℤ, 0 ≤ k →
      (∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw f.depth t k) M0) = some (.int n) → k < n) →
      envS (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw f.depth (k + 1))) =
        shiftVal S.shiftSites unspecified (envAt envS f.depth t k) (envAt envHw f.depth t k) M0 f.update)

/-- Companion exact weight-sum equations for every dot definition and fold of `S`. -/
def KernelNumericsSummary.DefsRunWeight (S : KernelNumericsSummary) (unspecified : Unspecified 𝕜)
    (envS envHw : Var → Option (Val 𝕜)) (envW : Var → Option 𝕜) (M0 : Mem 𝕜) : Prop :=
  (∀ d ∈ S.readDefs, ∀ ty ps, dotPairs d.body = some (ty, ps) → ∀ t k : ℤ,
    envW (.readAt d.group d.site d.part t k) =
      dotLeftSum S.shiftSites unspecified (envAt envS d.depth t k) (envAt envHw d.depth t k) M0 ps) ∧
  (∀ d ∈ S.familyDefs, ∀ ty ps, dotPairs d.body = some (ty, ps) →
    ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
      envW (.familyAt d.group d.site d.part t k is) =
        dotLeftSum S.shiftSites unspecified
          (envAtIndices envS d.depth t k d.indices is) (envAtIndices envHw d.depth t k d.indices is) M0 ps) ∧
  (∀ f ∈ S.folds, f.thread = .var .tid → ∀ t : ℤ,
    envW (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw f.depth 0)) =
      weightSumVal S.shiftSites unspecified (envAt envS f.depth t 0) (envAt envHw f.depth t 0) envW M0 f.init ∧
    ∀ k : ℤ, 0 ≤ k →
      (∀ n, (f.trips.bind fun c => c.evalVal (envAt envHw f.depth t k) M0) = some (.int n) → k < n) →
      envW (.carriedAt f.site f.reg.1 f.reg.2 t (foldKey envHw f.depth (k + 1))) =
        weightSumVal S.shiftSites unspecified (envAt envS f.depth t k) (envAt envHw f.depth t k) envW M0 f.update)

/-- Transparent integer-range assert contract (`Spec.KernelAssert.exactRange` on integer expressions). -/
def KernelNumericsSummary.AssumedIntRangesHold (S : KernelNumericsSummary)
    (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  ∀ s wd signed lo hi a, (s, wd, signed, lo, hi, a) ∈ S.assumedIntRanges →
    ∀ env' : Var → Option (Val 𝕜), EnvGlobalAgree env env' →
      ∀ v : Val 𝕜, (SymTerm.app1 (.assumed s) a).evalVal env' M0 = some v →
        ∃ z : ℤ, v = .int z ∧ 0 ≤ z ∧ z < 2 ^ wd.bits ∧
          lo ≤ signedRead signed wd z ∧ signedRead signed wd z ≤ hi

/-- Transparent float-range assert contract (`Spec.KernelAssert.exactRange` on float expressions). -/
def KernelNumericsSummary.AssumedFloatRangesHold (S : KernelNumericsSummary) (unspecified : Unspecified 𝕜)
    (envS env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  ∀ s F lo hi a, (s, F, lo, hi, a) ∈ S.assumedFloatRanges →
    ∀ envS' env' : Var → Option (Val 𝕜),
      EnvGlobalAgree envS envS' → EnvGlobalAgree env env' → EnvShiftAgree envS' env' → ThreadIn S.ntid env' →
      ∀ v : Val 𝕜, shiftVal S.shiftSites unspecified envS' env' M0 (.app1 (.assumed s) a) = some v →
        ∃ x : 𝕜, FP.ofVal F v = some (x : ExtReal 𝕜) ∧ (lo : 𝕜) ≤ x ∧ x ≤ hi

/-- Transparent zero-or-at-least assert contract (`Spec.KernelAssert.zeroOrAtLeast`):
at each tagged operand, exact (shift-reading) and hardware finite values are either both `0` or both `≥ c`. -/
def KernelNumericsSummary.ZeroOrAtLeastShift (S : KernelNumericsSummary) (unspecified : Unspecified 𝕜)
    (envS env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  ∀ s c a, (s, c, a) ∈ S.zeroOrAtLeastSites →
    ∀ envS' env' : Var → Option (Val 𝕜),
      EnvGlobalAgree envS envS' → EnvGlobalAgree env env' → EnvShiftAgree envS' env' → ThreadIn S.ntid env' →
      ∀ vE vH : Val 𝕜, ∀ xE xH : 𝕜,
        shiftVal S.shiftSites unspecified envS' env' M0 (.app1 (.assumed s) a) = some vE →
        (SymTerm.app1 (.assumed s) a).hwVal unspecified env' M0 = some vH →
        FP.ofVal .fp32 vE = some (xE : ExtReal 𝕜) →
        FP.ofVal .fp32 vH = some (xH : ExtReal 𝕜) →
        (xE = 0 ∧ xH = 0) ∨ ((c : 𝕜) ≤ xE ∧ (c : 𝕜) ≤ xH)

/-- Transparent weighted-average assert contract (`Spec.KernelAssert.weightedAverage`):
at each tagged `(site, O, L)` pair, `O`'s exact weight sum equals `L`'s shift-reading value. -/
def KernelNumericsSummary.AverageShift (S : KernelNumericsSummary) (unspecified : Unspecified 𝕜)
    (envS env : Var → Option (Val 𝕜)) (envW : Var → Option 𝕜) (M0 : Mem 𝕜) : Prop :=
  ∀ s oTerm lTerm, (s, oTerm, lTerm) ∈ S.averageSites →
    ∀ envS' env' : Var → Option (Val 𝕜),
      EnvGlobalAgree envS envS' → EnvGlobalAgree env env' → EnvShiftAgree envS' env' → ThreadIn S.ntid env' →
      ∀ vL : Val 𝕜, ∀ xL : 𝕜,
        shiftVal S.shiftSites unspecified envS' env' M0 lTerm = some vL →
        FP.ofVal .fp32 vL = some (xL : ExtReal 𝕜) →
        weightSumVal S.shiftSites unspecified envS' env' envW M0 oTerm = some xL

/-- Transparent assert contracts (`CutsHold`): zero `opaque`, zero custom axioms. Trivially `True` when
all assert lists are empty (100% backward-compatible with kernels without numerics asserts). -/
def KernelNumericsSummary.CutsHold (S : KernelNumericsSummary) (unspecified : Unspecified 𝕜)
    (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  S.AssumedIntRangesHold env M0 ∧
  ((S.shiftSites ≠ [] ∨ S.averageSites ≠ [] ∨ S.zeroOrAtLeastSites ≠ [] ∨ S.assumedFloatRanges ≠ []) →
    ∃ (envS : Var → Option (Val 𝕜)) (envW : Var → Option 𝕜),
      EnvShiftAgree envS env ∧
      (S.shiftSites = [] → envS = env) ∧
      S.DefsRunShift unspecified envS env M0 ∧
      S.DefsRunWeight unspecified envS env envW M0 ∧
      (∀ w ∈ S.writes,
        shiftVal S.shiftSites unspecified envS env M0 w.ptxValue = exactVal env M0 w.ptxValue) ∧
      S.AssumedFloatRangesHold unspecified envS env M0 ∧
      S.ZeroOrAtLeastShift unspecified envS env M0 ∧
      S.AverageShift unspecified envS env envW M0)

/-- Every read definition, read-family definition, loop fold, wgmma-element definition, dot-product
exposure, wgmma read ranges, and kernel numerics assert of `S` holds in `env`. -/
def KernelNumericsSummary.DefsRun (S : KernelNumericsSummary) (unspecified : Unspecified 𝕜)
    (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  (∀ d ∈ S.readDefs, d.ReadRuns unspecified env M0) ∧
  (∀ d ∈ S.familyDefs, d.FamilyRuns unspecified env M0) ∧
  (∀ f ∈ S.folds, f.FoldRuns unspecified env M0) ∧
  (∀ d ∈ S.wgDefs, d.ElementRuns unspecified env M0) ∧
  (∀ d ∈ S.wgDefs, ∀ t k n : ℤ, S.ReadsWithinList d.reads (envAtElem env d.depth t k n) M0) ∧
  (∀ d ∈ S.readDefs, d.DotRuns unspecified env M0) ∧
  (∀ d ∈ S.familyDefs, d.FamilyDotRuns unspecified env M0) ∧
  S.CutsHold unspecified env M0

/-- Every read inside every read definition, read-family definition, and fold satisfies its input range. -/
def KernelNumericsSummary.DefsReadsWithin (S : KernelNumericsSummary)
    (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  (∀ d ∈ S.readDefs, ∀ t k : ℤ, S.ReadsWithinList d.reads (envAt env d.depth t k) M0) ∧
  (∀ d ∈ S.familyDefs, ∀ t k : ℤ, ∀ is : List ℤ, is.length = d.indices.length →
    S.ReadsWithinList d.reads (envAtIndices env d.depth t k d.indices is) M0) ∧
  (∀ f ∈ S.folds, ∀ t k : ℤ, S.ReadsWithinList f.reads (envAt env f.depth t k) M0)

/-- Whether `t` is an opaque term whose exact evaluation is unconditionally `none`. -/
def isOpaqueTerm : SymTerm → Bool
  | .unknown => true
  | .app1 (.initShared _) _ => true
  | _ => false

theorem exactVal_of_isOpaqueTerm {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm}
    (h : isOpaqueTerm t = true) : exactVal env M0 t = none := by
  cases t with
  | unknown => rfl
  | app1 f a =>
    cases f <;> simp only [isOpaqueTerm, Bool.false_eq_true] at h
    rename_i wd
    change (SymTerm.app1 (.initShared wd) a.readExp).evalVal env M0 = none
    simp only [SymTerm.evalVal, Option.bind_eq_bind]
    cases a.readExp.evalVal env M0 with
    | none => rfl
    | some v =>
      cases v <;> simp [Fn1.evalVal, Fn1.isData, Fn1.eval, Fn1.instr]
  | _ => simp [isOpaqueTerm] at h

theorem fn2_evalVal_eq_of_agree {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hagree : EnvGlobalAgree env0 env) (f : Fn2) (u v : Val 𝕜) :
    f.evalVal env M0 u v = f.evalVal env0 M0 u v := by
  cases f with
  | initElem t wd =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal, TensorRef.cell]
    cases t with
    | tmap a => simp only [hagree (.tmapBase a) rfl, hagree (.tmapStride a 1) rfl]
    | ptr p ss =>
      cases ss with
      | nil => simp only [hagree (.param p .w64) rfl]
      | cons s₁ r₁ =>
        cases r₁ with
        | nil => rfl
        | cons s₂ r₂ =>
          cases r₂ with
          | nil => simp only [hagree (.param p .w64) rfl, hagree (.param s₁ .w32) rfl, hagree (.param s₂ .w32) rfl]
          | cons _ _ => rfl
  | carried s c i =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal]; exact hagree (.carriedAt s c i _ _) rfl
  | cutValue s w =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal]; exact hagree (.cutAt s _ _) rfl
  | readOf g s j =>
    cases u <;> cases v <;> try rfl
    simp only [Fn2.evalVal]; exact hagree (.readAt g s j _ _) rfl
  | _ =>
    cases u <;> cases v <;> rfl

theorem evalVal_eq_of_noLocalVars {env0 env : Var → Option (Val 𝕜)}
    (hagree : EnvGlobalAgree env0 env) :
    ∀ {t : SymTerm} {M0 : Mem 𝕜}, noLocalVars t = true → t.evalVal env M0 = t.evalVal env0 M0 := by
  intro t
  induction t with
  | const _ | unknown => intro _ _; rfl
  | var v =>
    intro _ h
    simp only [noLocalVars, Bool.not_eq_true'] at h
    exact hagree v h
  | app1 f a iha =>
    intro M0 h
    simp only [noLocalVars] at h
    simp only [SymTerm.evalVal, iha h]
  | app2 f a b iha ihb =>
    intro M0 h
    simp only [noLocalVars, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal, iha h.1, ihb h.2]
    cases a.evalVal env0 M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
    cases b.evalVal env0 M0 <;> simp only [Option.bind_none, Option.bind_some]
    exact fn2_evalVal_eq_of_agree hagree f _ _
  | app3 f a b c iha ihb ihc =>
    intro M0 h
    cases f with
    | familyReadOf _ _ _ | wgElemOf _ _ _ | reduce _ _ | substHoles _ => simp [noLocalVars] at h
    | selp =>
      simp only [noLocalVars, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]
    | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [noLocalVars, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]

/-- Every kernel parameter, special register & cut value satisfies its spec range/set. -/
def KernelNumericsSummary.ParamsWithin (S : KernelNumericsSummary)
    (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  (∀ off wd F lo hi, S.paramRange off wd F = some (lo, hi) →
    ∀ v, (SymTerm.var (.param off wd)).evalVal env M0 = some v →
      ∃ x : 𝕜, FP.ofVal F v = some (x : ExtReal 𝕜) ∧ (lo : 𝕜) ≤ x ∧ x ≤ hi) ∧
  (∀ off wd lo hi, S.intParamRange off wd = some (lo, hi) →
    ∀ v, (SymTerm.var (.param off wd)).evalVal env M0 = some v →
      ∃ n : ℤ, v = .int n ∧ lo ≤ n ∧ n ≤ hi) ∧
  (∀ r lo hi, (r, lo, hi) ∈ S.sregRanges →
    ∀ v, (SymTerm.var (.sreg r)).evalVal env M0 = some v →
      ∃ n : ℤ, v = .int n ∧ lo ≤ n ∧ n ≤ hi) ∧
  (∀ s lo hi, (s, lo, hi) ∈ S.cutValueRanges →
    ∀ a t v, env (.cutAt s a t) = some v →
      ∃ n : ℤ, v = .int n ∧ lo ≤ n ∧ n ≤ hi) ∧
  (∀ s vs, (s, vs) ∈ S.cutValueSets →
    ∀ a t v, env (.cutAt s a t) = some v →
      ∃ n : ℤ, v = .int n ∧ n ∈ vs)

theorem KernelNumericsSummary.ParamsWithin.of_agree {S : KernelNumericsSummary}
    {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hagree : EnvGlobalAgree env0 env) (hp : S.ParamsWithin env0 M0) :
    S.ParamsWithin env M0 := by
  refine ⟨fun off wd F lo hi hR v hv => hp.1 off wd F lo hi hR v ?_,
          fun off wd lo hi hR v hv => hp.2.1 off wd lo hi hR v ?_,
          fun r lo hi hR v hv => hp.2.2.1 r lo hi hR v ?_,
          fun s lo hi hR a t v hv => hp.2.2.2.1 s lo hi hR a t v ?_,
          fun s vs hR a t v hv => hp.2.2.2.2 s vs hR a t v ?_⟩
  · simpa only [SymTerm.evalVal, hagree (.param off wd) rfl] using hv
  · simpa only [SymTerm.evalVal, hagree (.param off wd) rfl] using hv
  · simpa only [SymTerm.evalVal, hagree (.sreg r) rfl] using hv
  · simpa only [hagree (.cutAt s a t) rfl] using hv
  · simpa only [hagree (.cutAt s a t) rfl] using hv

/-- **Top-level Numerics Correctness Contract** (`ProofCore`-only, zero `Check`, zero `ErrorBound`,
zero SMT): every global store of `S` has valid dyadic error bounds fitting its spec tolerance, and
under any ISA-compliant & TensorCore-compliant hardware execution model, the hardware floating-point
value of every store satisfies those bounds against its exact real value. -/
def KernelNumericsSummary.WriteErrorsFit (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    (S : KernelNumericsSummary) : Prop :=
  ∀ w ∈ S.writes, ∃ ests : List WriteDyEst,
    !ests.isEmpty ∧
    ests.all (·.Fits w.tolerance) = true ∧
    ∀ (unspecified : Unspecified 𝕜), unspecified.WithinIsa → unspecified.TensorCoreModel →
      ∀ env M0, S.ReadsWithin w env M0 → S.ParamsWithin env M0 → ThreadIn S.ntid env →
        S.DefsRun unspecified env M0 → S.DefsReadsWithin env M0 →
        w.guard.evalVal env M0 = some (.int 1) →
        ∃ est ∈ ests, est.Holds unspecified env M0 w.ptxValue

/-- Exact-reading 32-bit word of two finite `bf16` values both bounded in `[lo, hi]`. -/
def Bf16WordHolds (lo hi : Dy) (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (x : SymTerm) : Prop :=
  ∀ v : Val 𝕜, exactVal env M0 x = some v →
    x.hwVal unspecified env M0 = some v ∧
    v.IsWordOf .bf16 ∧
    (∀ u, Fn1.evalVal M0 (.lo .b32) v = some u →
      ∃ val : 𝕜, FP.ofVal .bf16 u = some (val : ExtReal 𝕜) ∧ lo.toField ≤ val ∧ val ≤ hi.toField) ∧
    (∀ u, Fn1.evalVal M0 (.hi .b32) v = some u →
      ∃ val : 𝕜, FP.ofVal .bf16 u = some (val : ExtReal 𝕜) ∧ lo.toField ≤ val ∧ val ≤ hi.toField)

/-- Exact-reading 64-bit quad of four finite `bf16` values all bounded in `[lo, hi]`:
both 32-bit halves `.lo .b64` and `.hi .b64` satisfy `Bf16WordHolds lo hi`. -/
def Bf16QuadHolds (lo hi : Dy) (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (x : SymTerm) : Prop :=
  Bf16WordHolds lo hi unspecified env M0 (.app1 (.lo .b64) x) ∧
  Bf16WordHolds lo hi unspecified env M0 (.app1 (.hi .b64) x)

/-- Number of elements in an `idxCons`-encoded index list (`0` = empty, `idxCons a rest` = `1 + idxLen rest`). -/
def idxListLen : SymTerm → Option Nat
  | .const z => if z == 0 then some 0 else none
  | .app2 .idxCons _ rest => (idxListLen rest).map (· + 1)
  | _ => none

theorem indexInts_length_eq {env : Var → Option (Val 𝕜)} :
    ∀ {t : SymTerm} {n : Nat} {is : List ℤ},
      idxListLen t = some n → t.indexInts env = some is → is.length = n := by
  intro t
  induction t with
  | const z =>
    intro n is hlen hint
    unfold idxListLen at hlen
    cases hz : (z == 0) with
    | false => simp [hz] at hlen
    | true =>
      have hz0 : z = 0 := beq_iff_eq.mp hz
      subst hz0
      simp only [hz, ↓reduceIte, Option.some.injEq] at hlen; subst hlen
      simp only [SymTerm.indexInts, Option.some.injEq] at hint; subst hint; rfl
  | app2 f a rest _ ih =>
    intro n is hlen hint
    cases f <;> simp only [idxListLen, reduceCtorEq] at hlen
    simp only [Option.map_eq_some_iff] at hlen
    obtain ⟨n', hn', rfl⟩ := hlen
    simp only [SymTerm.indexInts, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at hint
    obtain ⟨z, _, is', his', rfl⟩ := hint
    simp [ih hn' his']
  | _ => intro _ _ hlen _; simp [idxListLen] at hlen

/-! ## 6. Pure Real-Analysis Soundness of `DyEst` Bounds & Tolerance Checks -/

theorem DyEst.abs_le_size {e : DyEst} {x : 𝕜} (hlo : e.lo.toField ≤ x) (hhi : x ≤ e.hi.toField) :
    |x| ≤ (e.size.toField : 𝕜) := by
  unfold DyEst.size
  rw [Dy.toField_max, Dy.toField_abs, Dy.toField_abs]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -(e.lo.toField : 𝕜) ≤ |(e.lo.toField : 𝕜)| := neg_le_abs _
    have h2 : |(e.lo.toField : 𝕜)| ≤ max |(e.lo.toField : 𝕜)| |(e.hi.toField : 𝕜)| := le_max_left _ _
    linarith
  · have h1 : (e.hi.toField : 𝕜) ≤ |(e.hi.toField : 𝕜)| := le_abs_self _
    have h2 : |(e.hi.toField : 𝕜)| ≤ max |(e.lo.toField : 𝕜)| |(e.hi.toField : 𝕜)| := le_max_right _ _
    linarith

theorem DyEst.abs_mem_magBounds {e : DyEst} {x : 𝕜} (hlo : e.lo.toField ≤ x) (hhi : x ≤ e.hi.toField) :
    (e.magLo.toField : 𝕜) ≤ |x| ∧ |x| ≤ (e.size.toField : 𝕜) := by
  refine ⟨?_, DyEst.abs_le_size hlo hhi⟩
  unfold DyEst.magLo
  cases hc : (e.lo.le Dy.zero && Dy.zero.le e.hi)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Dy.toField_min, Dy.toField_abs, Dy.toField_abs]
    rw [Bool.and_eq_false_iff] at hc
    rcases hc with h1 | h2
    · have hpos : (0 : 𝕜) < e.lo.toField := by simpa using Dy.le_false_sound (𝕜 := 𝕜) h1
      have hx0 : 0 ≤ x := le_trans hpos.le hlo
      calc min |(e.lo.toField : 𝕜)| |(e.hi.toField : 𝕜)| ≤ |(e.lo.toField : 𝕜)| := min_le_left _ _
        _ = e.lo.toField := abs_of_pos hpos
        _ ≤ x := hlo
        _ = |x| := (abs_of_nonneg hx0).symm
    · have hneg : (e.hi.toField : 𝕜) < 0 := by simpa using Dy.le_false_sound (𝕜 := 𝕜) h2
      have hx0 : x ≤ 0 := le_trans hhi hneg.le
      calc min |(e.lo.toField : 𝕜)| |(e.hi.toField : 𝕜)| ≤ |(e.hi.toField : 𝕜)| := min_le_right _ _
        _ = -e.hi.toField := abs_of_neg hneg
        _ ≤ -x := neg_le_neg hhi
        _ = |x| := (abs_of_nonpos hx0).symm
  · simp only [↓reduceIte, Dy.toField_zero, abs_nonneg]

/-- Soundness of `DyEst.fitsTol` for `.allclose atol rtol`: every `(exact, hw)` meeting `e` satisfies
`|hw - exact| ≤ atol + rtol · |exact|`. -/
theorem DyEst.fitsAllclose_sound {e : DyEst} {atol rtol : ℚ} {exact hw : 𝕜}
    (hfit : e.fitsTol (some (.allclose atol rtol)) = true)
    (hlo : e.lo.toField ≤ exact) (hhi : exact ≤ e.hi.toField)
    (herr : |hw - exact| ≤ e.rel.toField * |exact| + e.abs.toField) :
    |hw - exact| ≤ (atol : 𝕜) + (rtol : 𝕜) * |exact| := by
  simp only [DyEst.fitsTol, Bool.and_eq_true] at hfit
  have hm1 := Dy.leRatLinear_sound (𝕜 := 𝕜) hfit.1
  have hm2 := Dy.leRatLinear_sound (𝕜 := 𝕜) hfit.2
  rw [Dy.toField_add, Dy.toField_mul] at hm1 hm2
  obtain ⟨hmagLo, hmagHi⟩ := DyEst.abs_mem_magBounds hlo hhi
  rcases le_or_gt (0 : 𝕜) ((rtol : 𝕜) - e.rel.toField) with hd | hd
  · have hmul := mul_le_mul_of_nonneg_left hmagLo hd
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hmagHi (by linarith : (0 : 𝕜) ≤ e.rel.toField - (rtol : 𝕜))
    linarith

theorem DyEst.weaken_sound {src dst : DyEst} {unspecified : Unspecified 𝕜}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {F : FloatFormat} {t : SymTerm}
    (hle : src.leWeaken dst = true) (h : src.Holds unspecified env M0 F t) :
    dst.Holds unspecified env M0 F t := by
  simp only [DyEst.leWeaken, Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨hdR, hdA⟩, hr⟩, ha⟩, hlo⟩, hhi⟩ := hle
  have hrel : (src.rel.toField : 𝕜) ≤ dst.rel.toField := Dy.le_sound hr
  have habs : (src.abs.toField : 𝕜) ≤ dst.abs.toField := Dy.le_sound ha
  have hLo : (dst.lo.toField : 𝕜) ≤ src.lo.toField := Dy.le_sound hlo
  have hHi : (src.hi.toField : 𝕜) ≤ dst.hi.toField := Dy.le_sound hhi
  refine ⟨Dy.nonneg_sound hdR, Dy.nonneg_sound hdA, fun vExact hv => ?_⟩
  obtain ⟨exact, hw, vHw, hhw, hofE, hofH, heLo, heHi, herr⟩ := h.2.2 vExact hv
  refine ⟨exact, hw, vHw, hhw, hofE, hofH, hLo.trans heLo, heHi.trans hHi, ?_⟩
  have := mul_le_mul_of_nonneg_right hrel (abs_nonneg exact)
  linarith

/-! ## 7. Pure Semantic Bridge Lemmas (`readExp`, `noRounding`, `hwVal`, `FP.fit`) -/

def isLg2 : SymTerm → Bool
  | .app1 (.fun1 .lg2 _ .f32) _ => true
  | _ => false

/-- Whether `readExp` transforms `t`'s root directly (`exp`/`log` recognition). -/
def readsMath : SymTerm → Bool
  | .app1 (.fun1 .ex2 _ .f32) (.app2 (.fbin .mul _ .f32) t (.const c)) =>
    c == fp32Log2e || (isLg2 t && c == fp32Ln2)
  | .app1 (.fun1 .ex2 _ .f32) (.app2 (.fbin .mul _ .f32) (.const c) t) =>
    c == fp32Log2e || (isLg2 t && c == fp32Ln2)
  | .app2 (.fbin .mul _ .f32) (.app1 (.fun1 .lg2 _ .f32) _) (.const c) => c == fp32Ln2
  | .app2 (.fbin .mul _ .f32) (.const c) (.app1 (.fun1 .lg2 _ .f32) _) => c == fp32Ln2
  | .app3 (.ffma _ .f32) (.app1 (.fun1 .lg2 _ .f32) _) (.const c) _ => c == fp32Ln2
  | .app3 (.ffma _ .f32) (.const c) (.app1 (.fun1 .lg2 _ .f32) _) _ => c == fp32Ln2
  | .app1 g t => match g, t.log2eMultiple with
    | .fun1 .ex2 _ .f32, some (_, true) => true
    | _, _ => false
  | _ => false

def readExpChildren : SymTerm → SymTerm
  | .app1 g a => .app1 g a.readExp
  | .app2 g a b => .app2 g a.readExp b.readExp
  | .app3 g a b c => .app3 g a.readExp b.readExp c.readExp
  | x => x

theorem readExp_of_readsMath_false {t : SymTerm} (h : readsMath t = false) :
    t.readExp = readExpChildren t := by
  cases t with
  | const _ | var _ | unknown => rfl
  | app3 g x y z =>
    unfold SymTerm.readExp
    split
    all_goals first
      | rfl
      | (rename_i hne; exact (hne _ _ _ _ rfl).elim)
      | (rename_i heq; obtain ⟨rfl, rfl, rfl, rfl⟩ := heq <;>
          first | rfl | (split_ifs with hc <;> first | rfl | (simp [readsMath, hc] at h)))
      | simp_all [readExpChildren]
  | app1 g x =>
    have hmul (m' : FMods) (y : SymTerm) (c : ℤ) (hln : isLg2 y = true → c ≠ fp32Ln2) :
        (SymTerm.app2 (.fbin .mul m' .f32) y (.const c)).readExp = .app2 (.fbin .mul m' .f32) y.readExp (.const c) ∧
        (SymTerm.app2 (.fbin .mul m' .f32) (.const c) y).readExp = .app2 (.fbin .mul m' .f32) (.const c) y.readExp := by
      cases y with
      | app1 g' a' =>
        cases g' <;> try exact ⟨rfl, rfl⟩
        rename_i op m'' ty
        cases op <;> try exact ⟨rfl, rfl⟩
        cases ty <;> try exact ⟨rfl, rfl⟩
        have := hln rfl
        constructor <;> (unfold SymTerm.readExp; simp [this])
      | _ => exact ⟨rfl, rfl⟩
    unfold SymTerm.readExp
    split
    · rename_i m m' y c heq
      cases heq
      have hc : c ≠ fp32Log2e := by intro hc; simp [readsMath, hc] at h
      have hln : isLg2 y = true → c ≠ fp32Ln2 := by intro hy hcl; simp [readsMath, hy, hcl] at h
      simp only [hc, ↓reduceIte, readExpChildren, (hmul m' y c hln).1]
    · rename_i m m' c y hy heq
      cases heq
      have hc : c ≠ fp32Log2e := by
        intro hc; cases y <;> simp_all [readsMath]
      have hln : isLg2 y = true → c ≠ fp32Ln2 := by
        intro hl hcl; cases y <;> simp_all [readsMath]
      simp only [hc, ↓reduceIte, readExpChildren, (hmul m' y c hln).2]
    all_goals first
      | rfl
      | (rename_i heq; cases heq; rfl)
      | (rename_i heq; obtain ⟨rfl, rfl⟩ := heq
         split <;> simp_all [readsMath, readExpChildren])
      | simp_all
  | app2 g x y =>
    unfold SymTerm.readExp
    split
    · rename_i heq; cases heq
    · rename_i heq; cases heq
    · rename_i m m' z c heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hc : c ≠ fp32Ln2 := by intro hc; simp [readsMath, hc] at h
      simp only [hc, ↓reduceIte, readExpChildren]; rfl
    · rename_i m c m' z heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      have hc : c ≠ fp32Ln2 := by intro hc; simp [readsMath, hc] at h
      simp only [hc, ↓reduceIte, readExpChildren]; rfl
    all_goals first | rfl | (rename_i heq; obtain ⟨rfl, rfl, rfl⟩ := heq; rfl) | simp_all

theorem readsMath_of_noRounding {t : SymTerm} (h : t.noRounding = true) : readsMath t = false := by
  unfold readsMath
  split <;> (try split) <;> simp_all [SymTerm.noRounding, Fn1.rounds, Fn2.rounds]

theorem readExp_of_noRounding : ∀ t : SymTerm, t.noRounding = true → t.readExp = t
  | .const _, _ | .var _, _ | .unknown, _ => rfl
  | .app1 f a, h => by
    rw [readExp_of_readsMath_false (readsMath_of_noRounding h)]
    simp only [SymTerm.noRounding, Bool.and_eq_true] at h
    simp [readExpChildren, readExp_of_noRounding a h.2]
  | .app2 f a b, h => by
    rw [readExp_of_readsMath_false (readsMath_of_noRounding h)]
    simp only [SymTerm.noRounding, Bool.and_eq_true] at h
    simp [readExpChildren, readExp_of_noRounding a h.1.2, readExp_of_noRounding b h.2]
  | .app3 f a b c, h => by
    rw [readExp_of_readsMath_false (readsMath_of_noRounding h)]
    simp only [SymTerm.noRounding, Bool.and_eq_true] at h
    simp [readExpChildren, readExp_of_noRounding a h.1.1.2, readExp_of_noRounding b h.1.2,
      readExp_of_noRounding c h.2]

theorem exactVal_of_noRounding {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm}
    (h : t.noRounding = true) : exactVal env M0 t = t.evalVal env M0 := by
  simp only [exactVal, readExp_of_noRounding t h]

theorem exactVal_app1_some {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn1} {a : SymTerm} {v : Val 𝕜}
    (hm : readsMath (.app1 f a) = false) (h : exactVal env M0 (.app1 f a) = some v) :
    ∃ va, exactVal env M0 a = some va ∧ f.evalVal M0 va = some v := by
  simp only [exactVal, readExp_of_readsMath_false hm, readExpChildren, SymTerm.evalVal,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  exact h

theorem exactVal_app2_some {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {f : Fn2} {a b : SymTerm} {v : Val 𝕜}
    (hm : readsMath (.app2 f a b) = false) (h : exactVal env M0 (.app2 f a b) = some v) :
    ∃ va vb, exactVal env M0 a = some va ∧ exactVal env M0 b = some vb ∧ f.evalVal env M0 va vb = some v := by
  simp only [exactVal, readExp_of_readsMath_false hm, readExpChildren, SymTerm.evalVal,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, hva, vb, hvb, hf⟩ := h
  exact ⟨va, vb, hva, hvb, hf⟩

theorem exactVal_ffma_some {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {m : FMods} {ty : FTy}
    {a b c : SymTerm} {v : Val 𝕜} (hm : readsMath (.app3 (.ffma m ty) a b c) = false)
    (h : exactVal env M0 (.app3 (.ffma m ty) a b c) = some v) :
    ∃ va vb vc, exactVal env M0 a = some va ∧ exactVal env M0 b = some vb ∧
      exactVal env M0 c = some vc ∧ Fn3.evalVal (.ffma m ty) va vb vc = some v := by
  simp only [exactVal, readExp_of_readsMath_false hm, readExpChildren, SymTerm.evalVal,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨va, hva, vb, hvb, vc, hvc, hf⟩ := h
  exact ⟨va, vb, vc, hva, hvb, hvc, hf⟩

theorem exactVal_selp_some {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {c a b : SymTerm} {v : Val 𝕜}
    (h : exactVal env M0 (.app3 .selp c a b) = some v) :
    ∃ cv, exactVal env M0 c = some cv ∧ (if cv = .int 1 then exactVal env M0 a else exactVal env M0 b) = some v := by
  simp only [exactVal, readExp_of_readsMath_false (t := .app3 .selp c a b) rfl, readExpChildren,
    SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  exact h

theorem fn1_hwEval_of_rounds_false (unspecified : Unspecified 𝕜) (M0 : Mem 𝕜) (f : Fn1)
    (hf : f.rounds = false) (v : Val 𝕜) : f.hwEval unspecified M0 v = f.evalVal M0 v := by
  rcases f with _ | _ | _ | _ | _ | _ | ⟨_, _, dt, _, _, _⟩ | _ | _ | _ | _ | _
  all_goals first | rfl | simp [Fn1.rounds] at hf
  cases dt
  · rfl
  · simp at hf

theorem fn2_hwEval_of_rounds_false (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (f : Fn2) (hf : f.rounds = false) (u v : Val 𝕜) :
    f.hwEval unspecified env M0 u v = f.evalVal env M0 u v := by
  cases f <;> first | rfl | simp [Fn2.rounds] at hf

theorem fn3_hwEval_of_rounds_false (f : Fn3) (hf : f.rounds = false) (u v w : Val 𝕜) :
    f.hwEval u v w = f.evalVal u v w := by
  cases f <;> first | rfl | simp [Fn3.rounds] at hf

theorem fn1_hwEvalWithInf_of_some {unspecified : Unspecified 𝕜} {M0 : Mem 𝕜} {f : Fn1} {v r : Val 𝕜}
    (h : f.hwEval unspecified M0 v = some r) : f.hwEvalWithInf unspecified M0 v = some r := by
  simp [Fn1.hwEvalWithInf, h]

theorem fn2_hwEvalWithInf_of_some {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {f : Fn2} {u v r : Val 𝕜} (h : f.hwEval unspecified env M0 u v = some r) :
    f.hwEvalWithInf unspecified env M0 u v = some r := by
  simp [Fn2.hwEvalWithInf, h]

theorem fn3_hwEvalWithInf_of_some {f : Fn3} {u v w r : Val 𝕜} (h : f.hwEval u v w = some r) :
    f.hwEvalWithInf u v w = some r := by
  simp [Fn3.hwEvalWithInf, h]

theorem fn1_hwEvalWithInf_of_rounds_false (unspecified : Unspecified 𝕜) (M0 : Mem 𝕜) (f : Fn1)
    (hf : f.rounds = false) (v : Val 𝕜) : f.hwEvalWithInf unspecified M0 v = f.evalVal M0 v := by
  unfold Fn1.hwEvalWithInf
  rw [fn1_hwEval_of_rounds_false unspecified M0 f hf]
  cases f.evalVal M0 v with
  | some _ => rfl
  | none => cases f <;> first | rfl | simp [Fn1.rounds] at hf

theorem fn2_hwEvalWithInf_of_rounds_false (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜))
    (M0 : Mem 𝕜) (f : Fn2) (hf : f.rounds = false) (u v : Val 𝕜) :
    f.hwEvalWithInf unspecified env M0 u v = f.evalVal env M0 u v := by
  unfold Fn2.hwEvalWithInf
  rw [fn2_hwEval_of_rounds_false unspecified env M0 f hf]
  cases f.evalVal env M0 u v with
  | some _ => rfl
  | none => cases f <;> first | rfl | simp [Fn2.rounds] at hf

theorem fn3_hwEvalWithInf_of_rounds_false (f : Fn3) (hf : f.rounds = false) (u v w : Val 𝕜) :
    f.hwEvalWithInf u v w = f.evalVal u v w := by
  unfold Fn3.hwEvalWithInf
  rw [fn3_hwEval_of_rounds_false f hf]
  cases f.evalVal u v w with
  | some _ => rfl
  | none => cases f <;> first | rfl | simp [Fn3.rounds] at hf

/-- Where no symbol rounds, hardware evaluation equals exact evaluation. -/
theorem hwVal_eq_evalVal (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) :
    ∀ t : SymTerm, t.noRounding = true → t.hwVal unspecified env M0 = t.evalVal env M0
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .unknown, _ => rfl
  | .app1 f a, h => by
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    simp only [SymTerm.hwVal, SymTerm.evalVal, hwVal_eq_evalVal unspecified env M0 a h.2,
      fn1_hwEvalWithInf_of_rounds_false unspecified M0 f h.1]
  | .app2 f a b, h => by
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    have ha := hwVal_eq_evalVal unspecified env M0 a h.1.2
    have hb := hwVal_eq_evalVal unspecified env M0 b h.2
    have hf := fn2_hwEvalWithInf_of_rounds_false unspecified env M0 f h.1.1
    cases f <;> simp only [Fn2.rounds, Bool.true_eq_false, false_and] at h <;>
      simp only [SymTerm.hwVal, SymTerm.evalVal, ha, hb, hf] <;> rfl
  | .app3 f a b c, h => by
    simp only [SymTerm.noRounding, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    have ha := hwVal_eq_evalVal unspecified env M0 a h.1.1.2
    have hb := hwVal_eq_evalVal unspecified env M0 b h.1.2
    have hc := hwVal_eq_evalVal unspecified env M0 c h.2
    have hf := fn3_hwEvalWithInf_of_rounds_false (𝕜 := 𝕜) f h.1.1.1
    cases f
    case reduce op k =>
      cases op <;> simp only [Fn3.rounds, Bool.true_eq_false, false_and] at h <;>
        simp only [SymTerm.hwVal, SymTerm.evalVal, ha, hb, hc, hf] <;> rfl
    all_goals simp only [Fn3.rounds, Bool.true_eq_false, false_and] at h <;>
      simp only [SymTerm.hwVal, SymTerm.evalVal, ha, hb, hc, hf] <;> rfl

/-- Soundness of `decodeDy`: any decoded dyadic matches `FP.ofVal F (.int z)` exactly in `𝕜`. -/
theorem decodeDy_sound {F : FloatFormat} {z : ℤ} {d : Dy} (h : decodeDy F z = some d) :
    FP.ofVal (𝕜 := 𝕜) F (.int z) = some ((d.toField : 𝕜) : ExtReal 𝕜) := by
  unfold decodeDy at h
  dsimp only at h
  set w := FloatBits.width F
  set n : Nat := (z % (2 ^ w : ℤ)).toNat
  set m := n % 2 ^ F.mbits
  set e := (n / 2 ^ F.mbits) % 2 ^ F.ebits
  set neg := decide (n / 2 ^ (F.mbits + F.ebits) = 1)
  have hwPos : 0 < (2 ^ w : ℤ) := by positivity
  have hnMod : (BitVec.ofInt w z).toNat = n := by simp [n, BitVec.toNat_ofInt]
  have hModEq : (n : ℤ) = z % (2 ^ w : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hwPos.ne')
  set nonFinite := match F.nonFinite with
    | .ieee => decide (e = 2 ^ F.ebits - 1)
    | .fn => decide (e = 2 ^ F.ebits - 1 ∧ m = 2 ^ F.mbits - 1)
    | .fnuz => decide (neg ∧ e = 0 ∧ m = 0)
    | .none => false
  have hnfFalse : nonFinite = false := by
    cases hnf : nonFinite with
    | false => rfl
    | true => rw [hnf] at h; simp at h
  have hdec : FloatBits.decode (α := 𝕜) F (BitVec.ofInt w z) = some d.toField := by
    unfold FloatBits.decode
    dsimp only
    rw [hnMod]
    change (let sign : 𝕜 := if neg then -1 else 1
      if nonFinite then none
      else if e = 0 then some (sign * (m : 𝕜) * (2 : 𝕜) ^ (F.emin - (F.mbits : ℤ)))
      else some (sign * ((2 : 𝕜) ^ F.mbits + (m : 𝕜)) * (2 : 𝕜) ^ ((e : ℤ) - (F.bias : ℤ) - (F.mbits : ℤ)))) = some d.toField
    simp only [hnfFalse, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases he0 : e = 0
    · simp only [he0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      cases neg <;> simp [Dy.toField]
    · simp only [he0, beq_iff_eq, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h
      cases neg <;> simp [Dy.toField]
  have hNotInf : F.nonFinite = .ieee →
      z % (2 ^ w : ℤ) ≠ (FP.negInf F : ℤ) ∧ z % (2 ^ w : ℤ) ≠ (FP.posInf F : ℤ) := by
    intro hieee
    have hexpNe : e ≠ 2 ^ F.ebits - 1 := by
      simpa [nonFinite, hieee] using hnfFalse
    have hpowPos : 0 < 2 ^ F.mbits := by positivity
    have hposInfExp : ((FP.posInf F) / 2 ^ F.mbits) % 2 ^ F.ebits = 2 ^ F.ebits - 1 := by
      unfold FP.posInf
      rw [Nat.mul_div_cancel _ hpowPos, Nat.mod_eq_of_lt]
      exact Nat.sub_lt (by positivity) (by omega)
    have hnegInfExp : ((FP.negInf F) / 2 ^ F.mbits) % 2 ^ F.ebits = 2 ^ F.ebits - 1 := by
      unfold FP.negInf
      rw [pow_add, ← Nat.add_mul, Nat.mul_div_cancel _ hpowPos, Nat.add_mod_left, Nat.mod_eq_of_lt]
      exact Nat.sub_lt (by positivity) (by omega)
    constructor
    · intro hneg
      have : n = FP.negInf F := by omega
      exact hexpNe (by simp only [e, this, hnegInfExp])
    · intro hpos
      have : n = FP.posInf F := by omega
      exact hexpNe (by simp only [e, this, hposInfExp])
  change FP.ofBits (𝕜 := 𝕜) F z = _
  unfold FP.ofBits
  split_ifs with hneg hpos
  · exact absurd hneg.2 (hNotInf hneg.1).1
  · exact absurd hpos.2 (hNotInf hpos.1).2
  · simp only [Option.map_eq_some_iff]
    exact ⟨d.toField, hdec, rfl⟩

/-- Operand flush value under `.ftz` (mirrors `ErrorBound.flushVal`). -/
def flushVal (F : FloatFormat) (ftz : Bool) (x : 𝕜) : 𝕜 :=
  if ftz = true ∧ |x| < (2 : 𝕜) ^ F.emin then 0 else x

theorem flushIn_coe (t : FTy) (m : FMods) (x : 𝕜) :
    FP.flushIn t m (x : ExtReal 𝕜) = ((flushVal t.fmt m.ftz x : 𝕜) : ExtReal 𝕜) := by
  simp only [FP.flushIn, flushVal, ExtReal.toReal?_coe]
  split_ifs with h
  · simp [h]
  · rfl

theorem DyEst.flush_sound (F : FloatFormat) (ftz : Bool) {e : DyEst} {x xHw : 𝕜}
    (hrel : (0 : 𝕜) ≤ e.rel.toField) (habs : (0 : 𝕜) ≤ e.abs.toField)
    (hlo : e.lo.toField ≤ x) (hhi : x ≤ e.hi.toField)
    (herr : |xHw - x| ≤ e.rel.toField * |x| + e.abs.toField) :
    (0 : 𝕜) ≤ (e.flush F ftz).rel.toField ∧ (0 : 𝕜) ≤ (e.flush F ftz).abs.toField ∧
      (e.flush F ftz).lo.toField ≤ x ∧ x ≤ (e.flush F ftz).hi.toField ∧
      |flushVal F ftz xHw - x| ≤ (e.flush F ftz).rel.toField * |x| + (e.flush F ftz).abs.toField := by
  cases ftz
  · simp only [DyEst.flush, flushVal, Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨hrel, habs, hlo, hhi, herr⟩
  by_cases hzero : e.lo.m = 0 ∧ e.hi.m = 0 ∧ e.abs.m = 0
  · have he : e.flush F true = e := by
      simp [DyEst.flush, hzero.1, hzero.2.1, hzero.2.2]
    rw [he]
    have hlo0 : (e.lo.toField : 𝕜) = 0 := by simp [Dy.toField, hzero.1]
    have hhi0 : (e.hi.toField : 𝕜) = 0 := by simp [Dy.toField, hzero.2.1]
    have habs0 : (e.abs.toField : 𝕜) = 0 := by simp [Dy.toField, hzero.2.2]
    rw [hlo0] at hlo; rw [hhi0] at hhi; rw [habs0] at herr
    have hx : x = 0 := le_antisymm hhi hlo
    subst hx
    have hxHw : xHw = 0 := by
      simp only [abs_zero, mul_zero, add_zero, sub_zero] at herr
      exact abs_nonpos_iff.mp herr
    subst hxHw
    have hf : flushVal F true (0 : 𝕜) = 0 := by unfold flushVal; split_ifs <;> rfl
    refine ⟨hrel, habs, by rw [hlo0], by rw [hhi0], ?_⟩
    rw [hf, habs0]; simp
  · have hc : (true && !(e.lo.m == 0 && e.hi.m == 0 && e.abs.m == 0)) = true := by
      simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_contra h
      push_neg at h
      exact hzero ⟨h.1.1, h.1.2, h.2⟩
    have hN : (0 : 𝕜) < (2 : 𝕜) ^ F.emin := zpow_pos (by norm_num) _
    simp only [DyEst.flush, hc, ↓reduceIte]
    refine ⟨hrel, ?_, ?_, ?_, ?_⟩
    · rw [Dy.toField_add, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
      have : ((⟨1, F.emin⟩ : Dy).toField : 𝕜) = (2 : 𝕜) ^ F.emin := by simp [Dy.toField]
      rw [this]; positivity
    · split_ifs
      · exact hlo
      · rw [Dy.toField_min, Dy.toField_zero]; exact min_le_of_left_le hlo
    · split_ifs
      · exact hhi
      · rw [Dy.toField_max, Dy.toField_zero]; exact le_max_of_le_left hhi
    · have hflush : |flushVal F true xHw - xHw| ≤ (2 : 𝕜) ^ F.emin := by
        unfold flushVal
        split_ifs with h
        · rw [zero_sub, abs_neg]; exact h.2.le
        · rw [sub_self, abs_zero]; exact hN.le
      have htri := abs_sub_le (flushVal F true xHw) xHw x
      rw [Dy.toField_add, Dy.toField_mul, Dy.toField_add, Dy.toField_one]
      have hNorm : ((⟨1, F.emin⟩ : Dy).toField : 𝕜) = (2 : 𝕜) ^ F.emin := by simp [Dy.toField]
      rw [hNorm]
      have : (0 : 𝕜) ≤ e.rel.toField * (2 : 𝕜) ^ F.emin := mul_nonneg hrel hN.le
      nlinarith

theorem fty_fmt_range (ty : FTy) : ty.fmt.emin ≤ ty.fmt.emax := by cases ty <;> decide
theorem fty_fmt_fn (ty : FTy) : ty.fmt.nonFinite = .fn → 1 ≤ ty.fmt.mbits := by cases ty <;> decide

theorem roundBy_zero (F : FloatFormat) (rnd : Option FRnd) : roundBy F rnd (0 : 𝕜) = 0 := by
  rcases rnd with _ | ⟨_ | _ | _ | _⟩ <;>
    simp [roundBy, roundTo_zero, roundDown_zero, roundUp_zero, roundTowardZero_zero]

theorem hwFit_zero (t : FTy) (ftz : Bool) :
    hwFit t { ftz := ftz } ((0 : 𝕜) : ExtReal 𝕜) = some ((0 : 𝕜) : ExtReal 𝕜) := by
  have hh : (0 : 𝕜) < FP.halfSubnormal t.fmt := zpow_pos (by norm_num) _
  have hm : ExtReal.map (roundBy t.fmt (none : Option FRnd)) ((0 : 𝕜) : ExtReal 𝕜) = ((0 : 𝕜) : ExtReal 𝕜) := by
    simp [ExtReal.map, roundBy_zero]
  unfold hwFit
  rw [show ({ ftz := ftz } : FMods).rnd = none from rfl, hm]
  unfold FP.fit
  rw [ExtReal.toReal?_coe]
  simp [hh.le]

theorem fit_some_of_abs_le (ty : FTy) (ftz : Bool) {y : 𝕜} (hy : |y| ≤ ty.fmt.maxFinite) :
    ∃ r : 𝕜, FP.fit ty { ftz := ftz } (y : ExtReal 𝕜) = some (r : ExtReal 𝕜) := by
  have hhalf : (0 : 𝕜) < FP.halfUlpMax ty.fmt := zpow_pos (by norm_num) _
  rw [abs_le] at hy
  unfold FP.fit
  cases ftz <;>
  · simp only [ExtReal.toReal?_coe, true_and, reduceCtorEq, false_and, or_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hzero hover hunder
    · exact ⟨0, rfl⟩
    · linarith
    · linarith
    · exact ⟨y, rfl⟩

theorem hwFit_some_of_abs_le (ty : FTy) (ftz : Bool) {z : 𝕜} (hz : |z| ≤ ty.fmt.maxFinite) :
    ∃ r : 𝕜, hwFit ty { ftz := ftz } (z : ExtReal 𝕜) = some (r : ExtReal 𝕜) := by
  have hpos : (0 : 𝕜) < 2 ^ (ty.fmt.emax - ty.fmt.p) := zpow_pos (by norm_num) _
  have hround := FloatFormat.abs_round_le_maxFinite ty.fmt (fty_fmt_range ty) (fty_fmt_fn ty) z (by linarith)
  exact fit_some_of_abs_le ty ftz hround

theorem fit_exact_le (ty : FTy) (ftz : Bool) {y r : 𝕜} (hy : |y| ≤ ty.fmt.maxFinite)
    (hfit : FP.fit ty { ftz := ftz } (y : ExtReal 𝕜) = some (r : ExtReal 𝕜)) :
    |r - y| ≤ ((Dy.flushEta ty.fmt ftz).toField : 𝕜) := by
  rw [Dy.flushEta_toField]
  have hhalf : (0 : 𝕜) < FP.halfSubnormal ty.fmt := zpow_pos (by norm_num) _
  have hsub : (2 : 𝕜) ^ (ty.fmt.emin - (ty.fmt.p : ℤ) + 1) = 2 * FP.halfSubnormal ty.fmt := by
    unfold FP.halfSubnormal; rw [zpow_add_one₀ two_ne_zero, mul_comm]
  rw [hsub]
  have hftzNn : (0 : 𝕜) ≤ if ftz = true then (2 : 𝕜) ^ ty.fmt.emin else 0 := by
    split_ifs <;> positivity
  rcases fit_eq_coe_cases ty { ftz := ftz } hfit with ⟨hr, hsmall | ⟨hftz, hsmall⟩⟩ | hr | hr
  · rw [hr, zero_sub, abs_neg]; linarith
  · simp only at hftz; subst hftz; rw [hr, zero_sub, abs_neg]; simp only [↓reduceIte]; linarith
  · rw [hr, sub_self, abs_zero]; linarith
  · rw [abs_le] at hy
    rw [hr, min_eq_right hy.2, max_eq_right hy.1, sub_self, abs_zero]; linarith

theorem fit_eq_ftz_nearest (t : FTy) {m : FMods} (hrnd : m.rnd = none ∨ m.rnd = some .rn) :
    (FP.fit t m : ExtReal 𝕜 → _) = FP.fit t { ftz := m.ftz } := by
  rcases hrnd with hrnd | hrnd
  · obtain ⟨rnd, ftz, sat, approx, full⟩ := m; simp only at hrnd; subst hrnd; rfl
  · obtain ⟨rnd, ftz, sat, approx, full⟩ := m; simp only at hrnd; subst hrnd; funext x; simp [FP.fit]

theorem hwFit_eq_ftz_nearest (t : FTy) {m : FMods} (hrnd : m.rnd = none ∨ m.rnd = some .rn) :
    (hwFit t m : ExtReal 𝕜 → _) = hwFit t { ftz := m.ftz } := by
  rcases hrnd with hrnd | hrnd
  · obtain ⟨rnd, ftz, sat, approx, full⟩ := m; simp only at hrnd; subst hrnd; rfl
  · funext z
    have hr : (roundBy t.fmt m.rnd : 𝕜 → 𝕜) = roundBy t.fmt none := by rw [hrnd]; rfl
    simp only [hwFit, hr, fit_eq_ftz_nearest t (Or.inr hrnd)]

theorem exactLanes_scalar (t : FTy) (lane : Bool → Option (ExtReal 𝕜)) (hscalar : t.packed = false) :
    FP.exactLanes t lane = (lane false).map (.num t.fmt) := by
  unfold FP.exactLanes; rw [hscalar]; simp

theorem elem_of_ofVal {ty : FTy} (hty : ty.packed = false) {v : Val 𝕜} {x : ExtReal 𝕜}
    (h : FP.ofVal ty.fmt v = some x) : FP.elem ty false v = some x := by
  simp [FP.elem, hty, h]

theorem evalVal_fun1_exact (M0 : Mem 𝕜) (op : FUn) (m : FMods) (ty : FTy) (v : Val 𝕜) :
    Fn1.evalVal M0 (.fun1 op m ty) v = FP.exactLanes ty (fun i => (FP.elem ty i v).bind fun x => FP.un op x) := by
  have hrun : Fn1.evalVal M0 (.fun1 op m ty) v =
      Scratch.run (.fun1 op m ty ⟨0⟩ (Scratch.r 1)) (.bits ty.width) 0 [v] := by
    cases v <;> rfl
  rw [hrun]
  cases ty <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FTy.width, withSome]
  all_goals
    generalize FP.exactLanes (𝕜 := 𝕜) _ _ = o
    cases o <;> simp [PtxSem.Semantics.upd]

theorem evalVal_fbin_exact (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (op : FBin) (m : FMods)
    (hsat : m.sat = false) (ty : FTy) (u v : Val 𝕜) :
    Fn2.evalVal env M0 (.fbin op m ty) u v =
      FP.exactLanes ty (fun i => (FP.elem ty i u).bind fun x => (FP.elem ty i v).bind fun y => FP.bin op x y) := by
  have hrun : Fn2.evalVal env M0 (.fbin op m ty) u v =
      Scratch.run (.fbin op m ty ⟨0⟩ (Scratch.r 1) (Scratch.r 2)) (.bits ty.width) 0 [u, v] := by
    cases u <;> cases v <;> rfl
  rw [hrun]
  cases ty <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FTy.width, withSome, hsat]
  all_goals
    generalize FP.exactLanes (𝕜 := 𝕜) _ _ = o
    cases o <;> simp [PtxSem.Semantics.upd]

theorem evalVal_ffma_exact (m : FMods) (hsat : m.sat = false) (ty : FTy) (u v w : Val 𝕜) :
    Fn3.evalVal (.ffma m ty) u v w =
      FP.exactLanes ty (fun i => (FP.elem ty i u).bind fun x => (FP.elem ty i v).bind fun y =>
        (FP.elem ty i w).bind fun z => FP.fma x y z) := by
  have hrun : Fn3.evalVal (.ffma m ty) u v w =
      Scratch.run (.ffma m ty ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3)) (.bits ty.width) 0 [u, v, w] := by
    cases u <;> cases v <;> cases w <;> rfl
  rw [hrun]
  cases ty <;>
    simp [Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next,
      RegFile.get, RegFile.set, FTy.width, withSome, hsat]
  all_goals
    generalize FP.exactLanes (𝕜 := 𝕜) _ _ = o
    cases o <;> simp [PtxSem.Semantics.upd]

theorem hwLanes_packed (t : FTy) (m : FMods) (lane : Bool → Option (ExtReal 𝕜)) (hp : t.packed = true) :
    hwLanes t m lane =
      (lane false).bind fun a => (hwFit t m a).bind fun lo =>
      (lane true).bind fun b => (hwFit t m b).map fun hi => .pair (.num t.fmt lo) (.num t.fmt hi) := by
  unfold hwLanes FP.lanes hwFit
  rw [hp]
  simp only [↓reduceIte, Option.bind_eq_bind]
  cases lane false <;> cases lane true <;> simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some]
  case some.some a b =>
    cases FP.fit t m (ExtReal.map (roundBy t.fmt m.rnd) a) <;>
    cases FP.fit t m (ExtReal.map (roundBy t.fmt m.rnd) b) <;> rfl

theorem evalVal_pack_b64_pair (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (u w : Val 𝕜)
    (h : ∀ x y, ¬(u = .int x ∧ w = .int y)) :
    Fn2.evalVal env M0 (.pack .b64) u w = some (.pair u w) := by
  cases u <;> cases w <;>
    first
    | exact absurd ⟨rfl, rfl⟩ (h _ _)
    | simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval,
        Thread.set, Thread.next, RegFile.get, RegFile.set, PackTy.whole, PtxSem.Semantics.upd]

theorem evalVal_lo_b64_pair (M0 : Mem 𝕜) (u w : Val 𝕜) :
    Fn1.evalVal M0 (.lo .b64) (.pair u w) = some u := by
  simp [PackTy.whole, PackTy.part, Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
    Scratch.r, Thread.eval, Thread.set, Thread.setOpt, Thread.next, RegFile.get, RegFile.set, Val.half, withSome,
    PtxSem.Semantics.upd]

theorem evalVal_hi_b64_pair (M0 : Mem 𝕜) (u w : Val 𝕜) :
    Fn1.evalVal M0 (.hi .b64) (.pair u w) = some w := by
  simp [PackTy.whole, PackTy.part, Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs,
    Scratch.r, Thread.eval, Thread.set, Thread.setOpt, Thread.next, RegFile.get, RegFile.set, Val.half, withSome,
    PtxSem.Semantics.upd]

theorem ofBits_emod (F : FloatFormat) (z : ℤ) :
    FP.ofBits (𝕜 := 𝕜) F (z % 2 ^ FloatBits.width F) = FP.ofBits F z := by
  have hbits : BitVec.ofInt (FloatBits.width F) (z % 2 ^ FloatBits.width F) = BitVec.ofInt _ z := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]
  simp only [FP.ofBits, hbits, Int.emod_emod]

theorem ofVal_lo_pack_b64 (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (u w : Val 𝕜) :
    ∃ r, (Fn2.evalVal env M0 (.pack .b64) u w).bind (Fn1.evalVal M0 (.lo .b64)) = some r ∧
      FP.ofVal .fp32 r = FP.ofVal .fp32 u := by
  have hwidth : FloatBits.width FloatFormat.fp32 = 32 := rfl
  cases u <;> cases w
  case int.int x y =>
    refine ⟨.int (x % 2 ^ 32), ?_, ?_⟩
    · have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
      have h1 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
        Option.map_some, Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.eval, PackTy.part]
      congr 2; omega
    · simp only [FP.ofVal, ← hwidth, ofBits_emod]
  all_goals
    exact ⟨_, by rw [evalVal_pack_b64_pair env M0 _ _ (by simp), Option.bind_some, evalVal_lo_b64_pair], rfl⟩

theorem ofVal_hi_pack_b64 (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (u w : Val 𝕜) :
    ∃ r, (Fn2.evalVal env M0 (.pack .b64) u w).bind (Fn1.evalVal M0 (.hi .b64)) = some r ∧
      FP.ofVal .fp32 r = FP.ofVal .fp32 w := by
  have hwidth : FloatBits.width FloatFormat.fp32 = 32 := rfl
  cases u <;> cases w
  case int.int x y =>
    refine ⟨.int (y % 2 ^ 32), ?_, ?_⟩
    · have h0 : 0 ≤ x % 2 ^ 32 := Int.emod_nonneg _ (by norm_num)
      have h1 : x % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by norm_num)
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits,
        Option.map_some, Option.bind_some, Fn1.evalVal, Fn1.isData, Fn1.eval, PackTy.part]
      congr 2; omega
    · simp only [FP.ofVal, ← hwidth, ofBits_emod]
  all_goals
    exact ⟨_, by rw [evalVal_pack_b64_pair env M0 _ _ (by simp), Option.bind_some, evalVal_hi_b64_pair], rfl⟩

theorem hwEval_cvtPack (unspecified : Unspecified 𝕜) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : FTy)
    (hp : t.packed = true) (u v : Val 𝕜) :
    Fn2.hwEval unspecified env M0 (.cvtPack t) u v =
      (FP.ofVal .fp32 u).bind fun x => (FP.ofVal .fp32 v).bind fun y =>
        (hwFit t {} y).bind fun lo => (hwFit t {} x).map fun hi => .pair (.num t.fmt lo) (.num t.fmt hi) := by
  simp only [Fn2.hwEval, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases FP.ofVal .fp32 u <;> cases FP.ofVal .fp32 v <;> simp [hwLanes_packed _ _ _ hp]

theorem hwCvtToFloat_scalar (ty src : FTy) (hty : ty.packed = false) (v : Val 𝕜) :
    hwCvtToFloat none {} ty (.flt src) ty.width src.width v =
      (FP.scalar src v).bind fun x => (hwFit ty {} x).map (.num ty.fmt) := by
  simp only [hwCvtToFloat, hty, Val.chop_self, CTy.width]
  cases hx : FP.scalar src v with
  | none => simp [hx]
  | some x => cases hfit : hwFit ty {} x <;> simp [hx, hfit, CTy.ity, ITy.widen]

theorem hwFit_rn (t : FTy) : (hwFit t { rnd := some .rn } : ExtReal 𝕜 → _) = hwFit t {} := by
  simpa using hwFit_eq_ftz_nearest (𝕜 := 𝕜) t (m := { rnd := some .rn }) (Or.inr rfl)

theorem hwCvtToFloat_rn (irnd : Option IRnd) (t : FTy) (st : CTy) (dw sw : Width) (v : Val 𝕜) :
    hwCvtToFloat irnd { rnd := some .rn } t st dw sw v = hwCvtToFloat irnd {} t st dw sw v := by
  simp only [hwCvtToFloat, hwFit_rn]
  rfl

theorem evalVal_cvtData_rn (M0 : Mem 𝕜) (irnd : Option IRnd) (dt st : CTy) (dw sw : Width) (v : Val 𝕜) :
    Fn1.evalVal M0 (.cvtData irnd { rnd := some .rn } dt st dw sw) v =
      Fn1.evalVal M0 (.cvtData irnd {} dt st dw sw) v := by
  cases v <;> rfl

theorem evalVal_pack_elem (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (ty : FTy)
    (hty : ty = .f16x2 ∨ ty = .bf16x2) (u v : Val 𝕜) :
    ∃ w, Fn2.evalVal env M0 (.pack .b32) u v = some w ∧
      ∀ hi : Bool, FP.elem ty hi w = FP.ofVal ty.fmt (if hi then v else u) := by
  have hp : ty.packed = true := by rcases hty with rfl | rfl <;> rfl
  have hpart : ty.part = .w16 := by rcases hty with rfl | rfl <;> rfl
  have hwidth : FloatBits.width ty.fmt = 16 := by rcases hty with rfl | rfl <;> rfl
  have hpair : ∀ a b : Val 𝕜, (∀ x y, ¬(a = .int x ∧ b = .int y)) →
      ∃ w, Fn2.evalVal env M0 (.pack .b32) a b = some w ∧
        ∀ hi : Bool, FP.elem ty hi w = FP.ofVal ty.fmt (if hi then b else a) := by
    intro a b hab
    refine ⟨.pair a b, ?_, fun hi => by cases hi <;> simp [FP.elem, hp, Val.half]⟩
    cases a <;> cases b <;>
      first
      | exact absurd ⟨rfl, rfl⟩ (hab _ _)
      | simp [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r, Thread.eval,
          Thread.set, Thread.next, RegFile.get, RegFile.set, PackTy.whole, PtxSem.Semantics.upd]
  cases u with
  | int x =>
    cases v with
    | int y =>
      refine ⟨.int (x % 2 ^ 16 + y % 2 ^ 16 * 2 ^ 16), rfl, fun hi => ?_⟩
      have hx0 : 0 ≤ x % 2 ^ 16 := Int.emod_nonneg _ (by norm_num)
      have hx1 : x % 2 ^ 16 < 2 ^ 16 := Int.emod_lt_of_pos _ (by norm_num)
      cases hi
      · simp only [FP.elem, hp, hpart, ↓reduceIte, Val.half, Width.bits, Option.bind_some, FP.ofVal,
          Bool.false_eq_true]
        rw [Int.add_mul_emod_self_right, Int.emod_emod, ← hwidth, ofBits_emod]
      · simp only [FP.elem, hp, hpart, ↓reduceIte, Val.half, Width.bits, Option.bind_some, FP.ofVal]
        rw [Int.add_mul_ediv_right _ _ (by norm_num), Int.ediv_eq_zero_of_lt hx0 hx1, zero_add, Int.emod_emod,
          ← hwidth, ofBits_emod]
    | num _ _ => exact hpair _ _ (by simp)
    | pair _ _ => exact hpair _ _ (by simp)
  | num _ _ => exact hpair _ _ (by simp)
  | pair _ _ => exact hpair _ _ (by simp)

/-! ## 8. Thread-Index Substitution (`substTid`) for DAG-Shared Butterfly Expressions -/

/-- Replace every occurrence of `Var.tid` with `σ` inside a `SymTerm`. -/
def substTid (σ : SymTerm) : SymTerm → SymTerm
  | .var .tid => σ
  | .app1 f a => .app1 f (substTid σ a)
  | .app2 f a b => .app2 f (substTid σ a) (substTid σ b)
  | .app3 f a b c => .app3 f (substTid σ a) (substTid σ b) (substTid σ c)
  | x => x

/-- Whether `t` contains no `mmaAcc`, `reduce`, `substHoles`, or `familyReadOf` whose index list
depends on `.tid` — ensuring `substTid` commutes cleanly with both `evalVal` and `hwVal`. -/
def substTidSafe : SymTerm → Bool
  | .const _ | .var _ | .unknown => true
  | .app1 _ a => substTidSafe a
  | .app2 .mmaAcc _ _ => false
  | .app2 _ a b => substTidSafe a && substTidSafe b
  | .app3 (.reduce ..) _ _ _ | .app3 (.substHoles ..) _ _ _ => false
  | .app3 (.familyReadOf ..) a b c => substTidSafe a && substTidSafe b && noLocalVars c
  | .app3 _ a b c => substTidSafe a && substTidSafe b && substTidSafe c

/-- Whether `t` contains no transcendental/math rewrite roots (`ex2`, `lg2`, `fbin .mul`, `ffma`),
so `t.readExp = t`. -/
def noMathOps : SymTerm → Bool
  | .const _ | .var _ | .unknown => true
  | .app1 (.fun1 .ex2 _ _) _ | .app1 (.fun1 .lg2 _ _) _ => false
  | .app1 _ a => noMathOps a
  | .app2 (.fbin .mul _ _) _ _ => false
  | .app2 _ a b => noMathOps a && noMathOps b
  | .app3 (.ffma _ _) _ _ _ => false
  | .app3 _ a b c => noMathOps a && noMathOps b && noMathOps c

theorem noMathOps_substTid {σ : SymTerm} (hσ : noMathOps σ = true) :
    ∀ {t : SymTerm}, noMathOps t = true → noMathOps (substTid σ t) = true := by
  intro t
  induction t with
  | const _ | unknown => intro _; rfl
  | var v => intro _; cases v <;> simpa [substTid, noMathOps] using hσ
  | app1 f a iha =>
    intro h
    cases f with
    | fun1 op m ty =>
      cases op <;> simp only [substTid, noMathOps, Bool.false_eq_true] at h ⊢
      all_goals exact iha h
    | _ => exact iha h
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | fbin op m ty =>
      cases op <;> simp only [substTid, noMathOps, Bool.false_eq_true, Bool.and_eq_true] at h ⊢
      all_goals exact ⟨iha h.1, ihb h.2⟩
    | _ =>
      simp only [substTid, noMathOps, Bool.and_eq_true] at h ⊢
      exact ⟨iha h.1, ihb h.2⟩
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f with
    | ffma _ _ => simp [noMathOps] at h
    | _ =>
      simp only [substTid, noMathOps, Bool.and_eq_true] at h ⊢
      exact ⟨⟨iha h.1.1, ihb h.1.2⟩, ihc h.2⟩

theorem readExp_of_noMathOps : ∀ {t : SymTerm}, noMathOps t = true → t.readExp = t
  | .const _, _ | .var _, _ | .unknown, _ => rfl
  | .app1 f a, h => by
    have hnm : readsMath (.app1 f a) = false := by
      cases f with
      | fun1 op m ty =>
        cases op <;> first | rfl | (simp [noMathOps] at h)
      | _ => rfl
    have ha : noMathOps a = true := by
      cases f with
      | fun1 op m ty => cases op <;> first | exact h | (simp [noMathOps] at h)
      | _ => exact h
    rw [readExp_of_readsMath_false hnm, readExpChildren, readExp_of_noMathOps ha]
  | .app2 f a b, h => by
    have hnm : readsMath (.app2 f a b) = false := by
      cases f with
      | fbin op m ty => cases op <;> first | rfl | (simp [noMathOps] at h)
      | _ => rfl
    have hab : noMathOps a = true ∧ noMathOps b = true := by
      cases f with
      | fbin op m ty => cases op <;> first | (simpa [noMathOps] using h) | (simp [noMathOps] at h)
      | _ => simpa [noMathOps] using h
    rw [readExp_of_readsMath_false hnm, readExpChildren, readExp_of_noMathOps hab.1, readExp_of_noMathOps hab.2]
  | .app3 f a b c, h => by
    have hnm : readsMath (.app3 f a b c) = false := by
      cases f <;> first | rfl | (simp [noMathOps] at h)
    have habc : (noMathOps a = true ∧ noMathOps b = true) ∧ noMathOps c = true := by
      cases f <;> first | (simpa [noMathOps] using h) | (simp [noMathOps] at h)
    rw [readExp_of_readsMath_false hnm, readExpChildren, readExp_of_noMathOps habc.1.1,
        readExp_of_noMathOps habc.1.2, readExp_of_noMathOps habc.2]

/-- Environment `env` with `.tid` updated to `.int t'`. -/
def envSetTid (env : Var → Option (Val 𝕜)) (t' : ℤ) : Var → Option (Val 𝕜) :=
  fun v => if v = .tid then some (.int t') else env v

theorem EnvGlobalAgree.setTid {env0 env : Var → Option (Val 𝕜)} (h : EnvGlobalAgree env0 env) (t' : ℤ) :
    EnvGlobalAgree env0 (envSetTid env t') := by
  intro v hv
  have hne : v ≠ .tid := by intro heq; subst heq; simp [isLocalVar] at hv
  simp only [envSetTid, hne, ↓reduceIte]
  exact h v hv

theorem substTid_of_noLocalVars {σ : SymTerm} :
    ∀ {t : SymTerm}, noLocalVars t = true → substTid σ t = t
  | .const _, _ | .unknown, _ => rfl
  | .var v, h => by
    simp only [noLocalVars, Bool.not_eq_true'] at h
    cases v <;> first | rfl | (simp [isLocalVar] at h)
  | .app1 f a, h => by
    simp only [noLocalVars] at h
    simp [substTid, substTid_of_noLocalVars h]
  | .app2 f a b, h => by
    simp only [noLocalVars, Bool.and_eq_true] at h
    simp [substTid, substTid_of_noLocalVars h.1, substTid_of_noLocalVars h.2]
  | .app3 f a b c, h => by
    cases f with
    | familyReadOf _ _ _ | wgElemOf _ _ _ | reduce _ _ | substHoles _ => simp [noLocalVars] at h
    | _ =>
      simp only [noLocalVars, Bool.and_eq_true] at h
      simp [substTid, substTid_of_noLocalVars h.1.1, substTid_of_noLocalVars h.1.2, substTid_of_noLocalVars h.2]

private def envInts (env : Var → Option (Val 𝕜)) (v : Var) : Option ℤ :=
  match env v with | some (.int z) => some z | _ => none

private theorem eval_int_eq_of_noLocalVars {env0 env : Var → Option (Val 𝕜)}
    (hagree : EnvGlobalAgree env0 env) :
    ∀ {t : SymTerm}, noLocalVars t = true →
      t.eval (envInts env) = t.eval (envInts env0) := by
  intro t
  induction t with
  | const _ | unknown => intro _; rfl
  | var v =>
    intro h
    simp only [noLocalVars, Bool.not_eq_true'] at h
    simp only [SymTerm.eval, envInts, hagree v h]
  | app1 f a iha =>
    intro h
    simp only [noLocalVars] at h
    simp only [SymTerm.eval, iha h, Option.bind_eq_bind]
    cases a.eval (envInts env0) with
    | none => rfl
    | some z =>
      cases f with
      | initCell w => simp only [Option.bind_some, Fn1.evalIn, envInts, hagree (.initCell z w) rfl]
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

theorem indexInts_substTid_of_noLocalVars {env : Var → Option (Val 𝕜)} {σ : SymTerm} {t' : ℤ} :
    ∀ {c : SymTerm}, noLocalVars c = true →
      (substTid σ c).indexInts env = c.indexInts (envSetTid env t') := by
  intro c
  induction c with
  | const z =>
    intro _
    cases z with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl
  | var v =>
    intro h
    rw [substTid_of_noLocalVars h]
    cases v <;> rfl
  | unknown => intro _; rfl
  | app1 f a _ => intro h; rw [substTid_of_noLocalVars h]; rfl
  | app2 f a b _ ihb =>
    intro h
    cases f with
    | idxCons =>
      simp only [noLocalVars, Bool.and_eq_true] at h
      have hsubA : substTid σ a = a := substTid_of_noLocalVars h.1
      have haEq := (eval_int_eq_of_noLocalVars ((EnvGlobalAgree.refl env).setTid t') h.1).symm
      rw [substTid, hsubA]
      simp only [SymTerm.indexInts, ihb h.2, Option.bind_eq_bind]
      exact congrArg (Option.bind · _) haEq
    | _ => rw [substTid_of_noLocalVars h]; rfl
  | app3 _ _ _ _ _ _ _ => intro h; rw [substTid_of_noLocalVars h]; rfl

theorem evalVal_substTid {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {σ : SymTerm} {t' : ℤ}
    (hσ : σ.evalVal env M0 = some (.int t')) :
    ∀ {t : SymTerm}, substTidSafe t = true →
      (substTid σ t).evalVal env M0 = t.evalVal (envSetTid env t') M0 := by
  intro t
  have hagree : EnvGlobalAgree env (envSetTid env t') := (EnvGlobalAgree.refl env).setTid t'
  induction t with
  | const _ | unknown => intro _; rfl
  | var v =>
    intro _
    cases v <;> simp [substTid, SymTerm.evalVal, envSetTid, hσ]
  | app1 f a iha =>
    intro h
    simp only [substTid, SymTerm.evalVal, iha h]
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | mmaAcc => simp [substTidSafe] at h
    | _ =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.evalVal, iha h.1, ihb h.2]
      cases a.evalVal (envSetTid env t') M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases b.evalVal (envSetTid env t') M0 <;> simp only [Option.bind_none, Option.bind_some]
      exact (fn2_evalVal_eq_of_agree hagree _ _ _).symm
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f with
    | reduce _ _ | substHoles _ => simp [substTidSafe] at h
    | familyReadOf g s p =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.evalVal, iha h.1.1, ihb h.1.2,
        indexInts_substTid_of_noLocalVars (t' := t') h.2]
      cases a.evalVal (envSetTid env t') M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases b.evalVal (envSetTid env t') M0 <;> simp only [Option.bind_none, Option.bind_some]
      rename_i va vb
      cases va <;> cases vb <;> rfl
    | wgElemOf g s p =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]
      cases a.evalVal (envSetTid env t') M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases b.evalVal (envSetTid env t') M0 <;> simp only [Option.bind_none, Option.bind_some]
      cases c.evalVal (envSetTid env t') M0 <;> simp only [Option.bind_none, Option.bind_some]
      rename_i va vb vc
      cases va <;> cases vb <;> cases vc <;> rfl
    | selp =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]
    | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]

theorem fn2_hwEval_eq_of_agree {unspecified : Unspecified 𝕜} {env0 env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hagree : EnvGlobalAgree env0 env) (f : Fn2) (u v : Val 𝕜) :
    f.hwEval unspecified env M0 u v = f.hwEval unspecified env0 M0 u v := by
  cases f with
  | carried s c i =>
    cases u <;> cases v <;> try rfl
    exact hagree (.carriedHwAt s c i _ _) rfl
  | readOf g s j =>
    cases u <;> cases v <;> try rfl
    exact hagree (.readHwAt g s j _ _) rfl
  | fbin _ _ _ | cvtPack _ | cvtToF8x2 _ | mmaAcc | mmaSum => rfl
  | _ =>
    simp only [Fn2.hwEval]
    exact fn2_evalVal_eq_of_agree hagree _ u v

theorem hwVal_substTid {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {σ : SymTerm} {t' : ℤ} (hσHw : σ.hwVal unspecified env M0 = some (.int t')) :
    ∀ {t : SymTerm}, substTidSafe t = true →
      (substTid σ t).hwVal unspecified env M0 = t.hwVal unspecified (envSetTid env t') M0 := by
  intro t
  have hagree : EnvGlobalAgree env (envSetTid env t') := (EnvGlobalAgree.refl env).setTid t'
  induction t with
  | const _ | unknown => intro _; rfl
  | var v =>
    intro _
    cases v <;> simp [substTid, SymTerm.hwVal, envSetTid, hσHw]
  | app1 f a iha =>
    intro h
    simp only [substTid, SymTerm.hwVal, iha h]
  | app2 f a b iha ihb =>
    intro h
    cases f with
    | mmaAcc => simp [substTidSafe] at h
    | _ =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, iha h.1, ihb h.2]
      cases a.hwVal unspecified (envSetTid env t') M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases b.hwVal unspecified (envSetTid env t') M0 <;> simp only [Option.bind_none, Option.bind_some]
      unfold Fn2.hwEvalWithInf
      rw [fn2_hwEval_eq_of_agree hagree]
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f with
    | reduce _ _ | substHoles _ => simp [substTidSafe] at h
    | familyReadOf g s p =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, iha h.1.1, ihb h.1.2,
        indexInts_substTid_of_noLocalVars (t' := t') h.2]
      cases a.hwVal unspecified (envSetTid env t') M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases b.hwVal unspecified (envSetTid env t') M0 <;> simp only [Option.bind_none, Option.bind_some]
      rename_i va vb
      cases va <;> cases vb <;> rfl
    | wgElemOf g s p =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, iha h.1.1, ihb h.1.2, ihc h.2]
      cases a.hwVal unspecified (envSetTid env t') M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases b.hwVal unspecified (envSetTid env t') M0 <;> simp only [Option.bind_none, Option.bind_some]
      cases c.hwVal unspecified (envSetTid env t') M0 <;> simp only [Option.bind_none, Option.bind_some]
      rename_i va vb vc
      cases va <;> cases vb <;> cases vc <;> rfl
    | selp =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, iha h.1.1, ihb h.1.2, ihc h.2]
    | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [substTidSafe, Bool.and_eq_true] at h
      simp only [substTid, SymTerm.hwVal, iha h.1.1, ihb h.1.2, ihc h.2]

end Semantics

end PtxSem.Symbolic.Reconstruct.Numerics
