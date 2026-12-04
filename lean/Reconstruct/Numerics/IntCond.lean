import Reconstruct.Numerics.Core

/-!
# Sound Kernel-Reducible Integer Affine & Dead-Branch Evaluator (`Reconstruct.Numerics.IntCond`)

Pure `ProofCore`-only (zero `Check`, zero `ErrorBound`, zero SMT, zero `sorry`) integer interval,
exact affine-form, Euclidean div/rem/shift/bitmask simplifier, and Kleene 3-valued boolean condition
evaluator.

Designed for discharging unreachable shared-memory writer / loop-unrolling branches inside Lean's
kernel via `by decide` (without enumerating millions of concrete points), e.g.:
- Shared-memory overwrite guards (`¬(writer_j covers addr)` under `0 ≤ k < param[444]`),
- Unrolled loop trip bounds (`(((param[444] & 2147483644) - 4) / 4) + 1`, `param[444] & 3`),
- Piecewise-segmented range partitions (`checkCondFalseSplit` over e.g. 4 segments of 32). -/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.Numerics

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound

/-! ## 1. Variable Bounds & Exact Affine Expressions -/

/-- Variable integer bounds `[lo, hi]`. -/
abbrev IntBndMap := List (Var × ℤ × ℤ)

/-- Lookup variable bounds in `m`. -/
def IntBndMap.find (m : IntBndMap) (v : Var) : Option (ℤ × ℤ) :=
  (m.find? fun p => p.1 == v).map (·.2)

/-- Prepend a tightened bound `[lo, hi]` for variable `v` to `m`. -/
def IntBndMap.set (m : IntBndMap) (v : Var) (lo hi : ℤ) : IntBndMap :=
  (v, lo, hi) :: m

/-- Build variable bounds from a `KernelNumericsSummary` plus optional extra local bounds
(e.g. `(.tid, 0, ntid - 1)`, `(.iter d, lo, hi)`, `(.partIndex .., lo, hi)`). -/
def summaryBnds (S : KernelNumericsSummary) (extra : IntBndMap := []) : IntBndMap :=
  extra ++
  (S.intParams.map fun (o, wd, lo, hi) => (Var.param o wd, lo, hi)) ++
  (S.sregRanges.map fun (r, lo, hi) => (Var.sreg r, lo, hi))

/-- Kernel-reducible structural equality on `SymTerm` (avoids `withPtrEqDecEq` / `structHash`
so `by decide` reduces cleanly inside Lean's kernel). -/
def symTermEq : SymTerm → SymTerm → Bool
  | .const a, .const b => a == b
  | .var a, .var b => a == b
  | .unknown, .unknown => true
  | .app1 f a, .app1 g b => f == g && symTermEq a b
  | .app2 f a1 a2, .app2 g b1 b2 => f == g && symTermEq a1 b1 && symTermEq a2 b2
  | .app3 f a1 a2 a3, .app3 g b1 b2 b3 =>
    f == g && symTermEq a1 b1 && symTermEq a2 b2 && symTermEq a3 b3
  | _, _ => false

theorem symTermEq_eq : ∀ {a b : SymTerm}, symTermEq a b = true → a = b := by
  intro a
  induction a with
  | const x =>
    intro b h; cases b <;> simp only [symTermEq, reduceCtorEq, Bool.false_eq_true, beq_iff_eq] at h; rw [h]
  | var x =>
    intro b h; cases b <;> simp only [symTermEq, reduceCtorEq, Bool.false_eq_true, beq_iff_eq] at h; rw [h]
  | unknown =>
    intro b h; cases b <;> simp only [symTermEq, reduceCtorEq, Bool.false_eq_true] at h; rfl
  | app1 f a iha =>
    intro b h; cases b with
    | app1 g b1 =>
      simp only [symTermEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, iha h.2]
    | _ => simp [symTermEq] at h
  | app2 f a1 a2 ih1 ih2 =>
    intro b h; cases b with
    | app2 g b1 b2 =>
      simp only [symTermEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, ih1 h.1.2, ih2 h.2]
    | _ => simp [symTermEq] at h
  | app3 f a1 a2 a3 ih1 ih2 ih3 =>
    intro b h; cases b with
    | app3 g b1 b2 b3 =>
      simp only [symTermEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, ih1 h.1.1.2, ih2 h.1.2, ih3 h.2]
    | _ => simp [symTermEq] at h

/-- An exact affine combination `∑ c_i * atom_i + k` over integer `SymTerm` atoms. -/
abbrev AffForm := List (SymTerm × ℤ) × ℤ

/-- Add `scale * B` into `A`, merging identical atoms and dropping zero coefficients. -/
def AffForm.plus (A B : AffForm) (scale : ℤ) : AffForm :=
  let merged := B.1.foldl (init := A.1) fun acc (y, m) =>
    let sm := scale * m
    if sm == 0 then acc
    else
      match acc.findIdx? (fun p => symTermEq p.1 y) with
      | some i =>
        let old := acc[i]!
        acc.set i (y, old.2 + sm)
      | none => acc ++ [(y, sm)]
  (merged.filter (fun p => p.2 != 0), A.2 + scale * B.2)

/-- Scale an affine form by integer `c`. -/
def AffForm.scale (A : AffForm) (c : ℤ) : AffForm :=
  if c == 0 then ([], 0)
  else (A.1.map fun (y, m) => (y, c * m), c * A.2)

/-- Check if two affine forms are identical up to atom ordering. -/
def AffForm.same (A B : AffForm) : Bool :=
  A.2 == B.2 && A.1.length == B.1.length &&
  A.1.all (fun p => B.1.any (fun q => symTermEq p.1 q.1 && p.2 == q.2)) &&
  B.1.all (fun q => A.1.any (fun p => symTermEq p.1 q.1 && p.2 == q.2))

/-- Whether `d` is a positive power of two `2^b` (`b ≥ 1`), returning `some b`. -/
def pow2Log (d : ℤ) : Option Nat :=
  if d ≤ 1 then none
  else
    let n := d.toNat
    let b := Nat.log2 n
    if (2 ^ b : Nat) == n then some b else none

/-- Check whether mask `m` on width `w` is a low-bits mask `2^b - 1` (`1 ≤ b < w`), returning `some b`. -/
def isLowMask (w : Nat) (m : ℤ) : Option Nat :=
  let m' := m % (2 ^ w : ℤ)
  match pow2Log (m' + 1) with
  | some b => if b < w then some b else none
  | none => none

/-- Lowest set bit index of positive natural number `n` (`n > 0`): largest `b` with `2^b ∣ n`. -/
def lowBitLog (n : Nat) : Nat :=
  let rec go (fuel b k : Nat) : Nat :=
    match fuel with
    | 0 => b
    | fuel' + 1 => if k % 2 == 1 then b else go fuel' (b + 1) (k / 2)
  go 64 0 n

/-- Check whether mask `m` on width `w` is a contiguous bit-window mask `2^n - 2^b` (`1 ≤ b < n ≤ w`),
returning `some (b, 2^n)` where for any `0 ≤ x < 2^n`, `x &&& m = (x / 2^b) * 2^b`. -/
def isHighMask (w : Nat) (m : ℤ) : Option (Nat × ℤ) :=
  let m' := m % (2 ^ w : ℤ)
  if m' ≤ 0 then none
  else
    let b := lowBitLog m'.toNat
    if b == 0 || w ≤ b then none
    else
      match pow2Log (m' + (2 ^ b : ℤ)) with
      | some n => if b < n && n ≤ w then some (b, (2 ^ n : ℤ)) else none
      | none => none

/-- Compute interval of an affine form given a bound lookup on atoms. -/
def spanAff (bndOf : SymTerm → Option (ℤ × ℤ)) (F : AffForm) : Option (ℤ × ℤ) :=
  F.1.foldlM (init := (F.2, F.2)) fun (lo, hi) (y, c) => do
    let (yl, yh) ← bndOf y
    pure (if 0 ≤ c then (lo + c * yl, hi + c * yh) else (lo + c * yh, hi + c * yl))

/-- Intersect two optional intervals. -/
def meetIvl : Option (ℤ × ℤ) → Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | some (l1, h1), some (l2, h2) => some (max l1 l2, min h1 h2)
  | some p, none | none, some p => some p
  | none, none => none

/-- Hull of two optional intervals. -/
def hullIvl : Option (ℤ × ℤ) → Option (ℤ × ℤ) → Option (ℤ × ℤ)
  | some (l1, h1), some (l2, h2) => some (min l1 l2, max h1 h2)
  | _, _ => none

/-- Signed-safe upper cap `2^(w-1)` for width `w`: values in `[0, 2^(w-1))` have identical signed,
unsigned, and mathematical integer readings without wrapping. -/
def halfCap (w : Width) : ℤ := (2 : ℤ) ^ (w.bits - 1)

/-- Full unsigned cap `2^w`. -/
def fullCap (w : Width) : ℤ := (2 : ℤ) ^ w.bits

/-- Exact non-negative upper cap for `ty.read` being the identity: `2^(w-1)` for signed `.s`,
`2^w` for unsigned `.u` / untyped `.b`. -/
def readCap (ty : ITy) : ℤ :=
  if ty.basic == .s then halfCap ty.width else fullCap ty.width

/-- Whether `0 ≤ z` has zero bits below `2^k` where `ha < 2^k` (so for all `0 ≤ za ≤ ha`,
bitwise OR `za ||| z` has no overlapping bits and equals `za + z` identically). -/
def isDisjointOrConst (ha z : ℤ) : Bool :=
  if ha < 0 || z < 0 then false
  else
    let k := if ha == 0 then 0 else Nat.log2 ha.toNat + 1
    (z % (2 ^ k : ℤ)) == 0

/-- Exact non-negative range check `0 ≤ lo ∧ hi < cap`. -/
def inNonnegCap (ivl : Option (ℤ × ℤ)) (cap : ℤ) : Bool :=
  match ivl with
  | some (lo, hi) => decide (0 ≤ lo ∧ hi < cap)
  | none => false

/-! ## 2. Mutual Interval + Exact Affine + Kleene-3 Condition Evaluator -/

/-- Split affine form `F = (ts, k)` modulo `d > 0` into `(Q, R)` where `F = d * Q + R`,
returning `some (Q, R)` if `R`'s interval `[rlo, rhi]` under `bndOf` lies within a single
modulus bucket `[shift * d, (shift + 1) * d)` (`rlo / d = rhi / d`), shifting `Q` by `+shift`
and `R` by `-shift * d` so `0 ≤ R < d` holds identically. -/
def euclidSplitAff (bndOf : SymTerm → Option (ℤ × ℤ)) (F : AffForm) (d : ℤ) :
    Option (AffForm × AffForm) :=
  if d ≤ 0 then none
  else
    let qTs := (F.1.map fun (y, c) => (y, (c / d))).filter (fun p => p.2 != 0)
    let rTs := (F.1.map fun (y, c) => (y, (c % d))).filter (fun p => p.2 != 0)
    let R0 : AffForm := (rTs, (F.2 % d))
    match spanAff bndOf R0 with
    | some (rlo, rhi) =>
      let shift := rlo / d
      if shift == rhi / d then
        some ((qTs, (F.2 / d) + shift), (rTs, (F.2 % d) - shift * d))
      else none
    | none => none

/-- Decide integer comparison `cmp` from two intervals `[alo, ahi]` and `[blo, bhi]`. -/
def cmpByIntervals (cmp : Cmp) (alo ahi blo bhi : ℤ) : Option Bool :=
  let apart := decide (ahi < blo) || decide (bhi < alo)
  let same := decide (alo = ahi ∧ blo = bhi ∧ alo = blo)
  match cmp with
  | .lt => if ahi < blo then some true else if bhi ≤ alo then some false else none
  | .le => if ahi ≤ blo then some true else if bhi < alo then some false else none
  | .gt => if bhi < alo then some true else if ahi ≤ blo then some false else none
  | .ge => if bhi ≤ alo then some true else if ahi < blo then some false else none
  | .eq => if same then some true else if apart then some false else none
  | .ne => if same then some false else if apart then some true else none
  | .num => some true
  | .nan => some false

/-- Find a positive integer multiplier `s > 0` such that `D + s * E` (when `addSign = true`) or
`D - s * E` (when `addSign = false`) exactly cancels a shared atom of `D` and `E`; `0` if none. -/
def cancelScale (D E : AffForm) (addSign : Bool) : ℤ :=
  let rec go : List (SymTerm × ℤ) → ℤ
    | [] => 0
    | (y, cD) :: rest =>
      match E.1.find? (fun p => symTermEq p.1 y) with
      | some (_, cE) =>
        if addSign then
          if cD > 0 && cE < 0 && (cD % (-cE)) == 0 then (cD / (-cE))
          else if cD < 0 && cE > 0 && ((-cD) % cE) == 0 then ((-cD) / cE)
          else go rest
        else
          if cD > 0 && cE > 0 && (cD % cE) == 0 then (cD / cE)
          else if cD < 0 && cE < 0 && ((-cD) % (-cE)) == 0 then ((-cD) / (-cE))
          else go rest
      | none => go rest
  go D.1

/-- Decide integer comparison `cmp` on affine forms `fa, fb` using difference `D = fa - fb`
tightened by non-negative conic combinations of affine facts `facts` (`E ≥ 0`: so `D ≤ D + ∑ s_i E_i`
and `D ≥ D - ∑ t_i E_i` for `s_i, t_i ≥ 0`). -/
def cmpByDiff (bndOf : SymTerm → Option (ℤ × ℤ)) (facts : List AffForm) (cmp : Cmp)
    (fa fb : AffForm) : Option Bool :=
  let D := AffForm.plus fa fb (-1)
  if (cmp == .eq || cmp == .ne) && D.1.isEmpty && D.2 == 0 then
    some (cmp == .eq)
  else
    match spanAff bndOf D with
    | none => none
    | some (lo0, hi0) =>
      let step (st : ℤ × ℤ × AffForm × AffForm) (E : AffForm) : ℤ × ℤ × AffForm × AffForm :=
        let (lo, hi, dUp, dDn) := st
        let hi1 := match (spanAff bndOf (AffForm.plus D E 1)).map (·.2) with
          | some h => min hi h | none => hi
        let lo1 := match (spanAff bndOf (AffForm.plus D E (-1))).map (·.1) with
          | some l => max lo l | none => lo
        let su := cancelScale dUp E true
        let (hi2, dUp') :=
          if 0 < su then
            let du := AffForm.plus dUp E su
            let h' := match (spanAff bndOf du).map (·.2) with | some h => min hi1 h | none => hi1
            (h', du)
          else (hi1, dUp)
        let sd := cancelScale dDn E false
        let (lo2, dDn') :=
          if 0 < sd then
            let dd := AffForm.plus dDn E (-sd)
            let l' := match (spanAff bndOf dd).map (·.1) with | some l => max lo1 l | none => lo1
            (l', dd)
          else (lo1, dDn)
        (lo2, hi2, dUp', dDn')
      let (lo, hi, _, _) := (facts ++ facts).foldl step (lo0, hi0, D, D)
      cmpByIntervals cmp lo hi 0 0

/-- Pure structural integer interval bound (without recursion into `AffForm`, used as `bndOf`
inside `spanAff` so termination is structural and evaluation is fast!). -/
def fastIvl (m : IntBndMap) : SymTerm → Option (ℤ × ℤ)
  | .const z => some (z, z)
  | .var v => m.find v
  | .app1 (.cvt ss st sd dt dw) a => do
    let (la, ha) ← fastIvl m a
    let capS := if ss then halfCap st else fullCap st
    let capD := if sd && dw != dt then halfCap dt else fullCap dt
    if 0 ≤ la && ha < capS && ha < capD && dt.bits ≤ dw.bits then some (la, ha) else none
  | .app1 (.assumed _) a => fastIvl m a
  | .app2 (.ibin op ty) a b => do
    let (la, ha) ← fastIvl m a
    let (lb, hb) ← fastIvl m b
    let rcap := readCap ty
    let fcap := fullCap ty.width
    if !(0 ≤ la && ha < rcap && 0 ≤ lb && hb < rcap) then
      if op == .and && 0 ≤ la && ha < rcap then
        match b with
        | .const z =>
          match isLowMask ty.width.bits z with
          | some k => some (0, min ha ((2 ^ k : ℤ) - 1))
          | none =>
            match isHighMask ty.width.bits z with
            | some (k, lim) =>
              let d : ℤ := (2 ^ k : ℤ)
              if ha < lim then some (((la / d)) * d, ((ha / d)) * d)
              else some (0, lim - d)
            | none => some (0, ha)
        | _ => none
      else none
    else match op with
      | .add => if ha + hb < fcap then some (la + lb, ha + hb) else none
      | .sub =>
        if 0 ≤ la - hb && ha - lb < fcap then some (la - hb, ha - lb)
        else if -fcap ≤ la - hb && ha - lb < 0 then some (la - hb + fcap, ha - lb + fcap)
        else none
      | .mulLo => if ha * hb < fcap then some (la * lb, ha * hb) else none
      | .div => if 0 < lb then some ((la / hb), (ha / lb)) else none
      | .rem => if 0 < lb then some (0, min ha (hb - 1)) else none
      | .max => some (max la lb, max ha hb)
      | .min => some (min la lb, min ha hb)
      | .and =>
        match b with
        | .const z =>
          match isLowMask ty.width.bits z with
          | some k => some (0, min ha ((2 ^ k : ℤ) - 1))
          | none =>
            match isHighMask ty.width.bits z with
            | some (k, lim) =>
              let d : ℤ := (2 ^ k : ℤ)
              if ha < lim then some (((la / d)) * d, ((ha / d)) * d)
              else some (0, lim - d)
            | none => some (0, min ha hb)
        | _ => some (0, min ha hb)
      | .or =>
        match a, b with
        | _, .const z =>
          if isDisjointOrConst ha z && ha + z < fcap then some (la + z, ha + z) else none
        | .const z, _ =>
          if isDisjointOrConst hb z && z + hb < fcap then some (z + lb, z + hb) else none
        | _, _ => none
      | _ => none
  | .app2 (.shl ty) a (.const j) => do
    let (la, ha) ← fastIvl m a
    if 0 ≤ la && 0 ≤ j && j < ty.width.bits then
      let s : ℤ := (2 ^ j.toNat : ℤ)
      if ha * s < fullCap ty.width then some (la * s, ha * s) else none
    else none
  | .app2 (.shr ty) a (.const j) => do
    let (la, ha) ← fastIvl m a
    if 0 ≤ la && ha < readCap ty && 0 ≤ j && j < ty.width.bits then
      let s : ℤ := (2 ^ j.toNat : ℤ)
      some ((la / s), (ha / s))
    else none
  | .app3 (.madLo ty) a b c => do
    let (la, ha) ← fastIvl m a
    let (lb, hb) ← fastIvl m b
    let (lc, hc) ← fastIvl m c
    let fcap := fullCap ty.width
    if 0 ≤ la && 0 ≤ lb && 0 ≤ lc && ha * hb + hc < fcap then
      some (la * lb + lc, ha * hb + hc)
    else none
  | .app3 .selp _ a b => hullIvl (fastIvl m a) (fastIvl m b)
  | _ => none

/-- Tighten an affine form's span using non-negative affine facts (`E ≥ 0`: `F - E ≤ F ≤ F + E`). -/
def spanAffFacts (bndOf : SymTerm → Option (ℤ × ℤ)) (facts : List AffForm) (F : AffForm) : Option (ℤ × ℤ) :=
  match spanAff bndOf F with
  | none => none
  | some (lo0, hi0) =>
    some <| facts.foldl (init := (lo0, hi0)) fun (lo, hi) E =>
      let lo' := match (spanAff bndOf (AffForm.plus F E (-1))).map (·.1) with | some l => max lo l | none => lo
      let hi' := match (spanAff bndOf (AffForm.plus F E 1)).map (·.2) with | some h => min hi h | none => hi
      (lo', hi')

/-- Extract tightest `[lo, hi]` interval for an arbitrary term `t` from unary affine facts
`([(y, 1)], k)` (`t ≥ -k`) and `([(y, -1)], k)` (`t ≤ k`) in `facts`. -/
def atomIvlOfFacts (facts : List AffForm) (t : SymTerm) : Option (ℤ × ℤ) :=
  let (lo?, hi?) := facts.foldl (init := (none, none)) fun (lo?, hi?) F =>
    match F with
    | ([(y, c)], k) =>
      if symTermEq y t then
        if c == 1 then (match lo? with | some l => some (max l (-k)) | none => some (-k), hi?)
        else if c == -1 then (lo?, match hi? with | some h => some (min h k) | none => some k)
        else (lo?, hi?)
      else (lo?, hi?)
    | _ => (lo?, hi?)
  match lo?, hi? with
  | some l, some h => some (l, h)
  | _, _ => none

/-- Tighten an initial optional interval `ivl` for affine form `F` using `spanAff` and `facts`
(`E ≥ 0`: `F - E ≤ F ≤ F + E`, working even when `spanAff bndOf F = none` as long as `ivl = some _`). -/
def tightenIvl (bndOf : SymTerm → Option (ℤ × ℤ)) (facts : List AffForm)
    (ivl : Option (ℤ × ℤ)) (F : AffForm) : Option (ℤ × ℤ) :=
  match meetIvl ivl (spanAff bndOf F) with
  | none => none
  | some (lo0, hi0) =>
    some <| facts.foldl (init := (lo0, hi0)) fun (lo, hi) E =>
      let lo' := match (spanAff bndOf (AffForm.plus F E (-1))).map (·.1) with | some l => max lo l | none => lo
      let hi' := match (spanAff bndOf (AffForm.plus F E 1)).map (·.2) with | some h => min hi h | none => hi
      (lo', hi')

/-- Exact interval + affine form for `a & const(z)` under `0 ≤ la ∧ ha < halfCap ty.width`,
without requiring `z < halfCap ty.width` (covers negative/high bitmasks like `0xFFFFFFFC`). -/
def evalAffAndConst (m : IntBndMap) (facts : List AffForm) (ty : ITy) (a : SymTerm)
    (ivA : Option (ℤ × ℤ)) (fA : AffForm) (z : ℤ) (fallback : Option (ℤ × ℤ) × AffForm) :
    Option (ℤ × ℤ) × AffForm :=
  let bndOf := fastIvl m
  let tighten (ivl : Option (ℤ × ℤ)) (F : AffForm) : Option (ℤ × ℤ) × AffForm :=
    (tightenIvl bndOf facts ivl F, F)
  let rcap := readCap ty
  match ivA with
  | some (la, ha) =>
    if 0 ≤ la && ha < rcap then
      match isLowMask ty.width.bits z with
      | some k =>
        let d : ℤ := (2 ^ k : ℤ)
        if ha < d then
          tighten (some (la, ha)) fA
        else
          match euclidSplitAff bndOf fA d with
          | some (_, R) => tighten (some (0, min ha (d - 1))) R
          | none =>
            if d < rcap then
              let qAtom : SymTerm := .app2 (.ibin .div ty) a (.const d)
              let F := AffForm.plus fA ([(qAtom, d)], 0) (-1)
              tighten (some (0, min ha (d - 1))) F
            else (some (0, min ha (d - 1)), fallback.2)
      | none =>
        match isHighMask ty.width.bits z with
        | some (k, lim) =>
          let d : ℤ := (2 ^ k : ℤ)
          if ha < lim then
            match euclidSplitAff bndOf fA d with
            | some (Q, _) => tighten (some (((la / d)) * d, ((ha / d)) * d)) (Q.scale d)
            | none =>
              if d < rcap then
                let qAtom : SymTerm := .app2 (.ibin .div ty) a (.const d)
                (some (((la / d)) * d, ((ha / d)) * d), ([(qAtom, d)], 0))
              else (some (((la / d)) * d, ((ha / d)) * d), fallback.2)
          else
            match euclidSplitAff bndOf fA lim with
            | some (_, Rn) =>
              match euclidSplitAff bndOf Rn d with
              | some (Q, _) => tighten (some (0, lim - d)) (Q.scale d)
              | none => (some (0, lim - d), fallback.2)
            | none => (some (0, lim - d), fallback.2)
        | none => (some (0, ha), fallback.2)
    else fallback
  | none => fallback

/-- Compute `(interval, exact affine form)` for integer term `t` under bounds `m` and facts `facts`,
using `fuel` only to allow `selp` condition evaluation without non-structural recursion. -/
def evalAffGo (m : IntBndMap) (facts : List AffForm) : Nat → SymTerm → Option (ℤ × ℤ) × AffForm
  | 0, t => (fastIvl m t, ([(t, 1)], 0))
  | fuel + 1, t =>
    let bndOf (y : SymTerm) : Option (ℤ × ℤ) := fastIvl m y
    let tighten (ivl : Option (ℤ × ℤ)) (F : AffForm) : Option (ℤ × ℤ) × AffForm :=
      (meetIvl ivl (spanAffFacts bndOf facts F), F)
    let fallback : Option (ℤ × ℤ) × AffForm := (fastIvl m t, ([(t, 1)], 0))
    match t with
    | .const z => (some (z, z), ([], z))
    | .var v => (m.find v, ([(t, 1)], 0))
    | .app1 (.cvt ss st sd dt dw) a =>
      let (ivA, fA) := evalAffGo m facts fuel a
      let capS := if ss then halfCap st else fullCap st
      let capD := if sd && dw != dt then halfCap dt else fullCap dt
      if inNonnegCap ivA capS && inNonnegCap ivA capD && decide (dt.bits ≤ dw.bits) then
        tighten ivA fA
      else fallback
    | .app1 (.assumed _) a => evalAffGo m facts fuel a
    | .app2 (.ibin op ty) a b =>
      let (ivA, fA) := evalAffGo m facts fuel a
      let (ivB, fB) := evalAffGo m facts fuel b
      let rcap := readCap ty
      let fcap := fullCap ty.width
      if !(inNonnegCap ivA rcap && inNonnegCap ivB rcap) then
        match op, b with
        | .and, .const z => evalAffAndConst m facts ty a ivA fA z fallback
        | .add, .const z =>
          if inNonnegCap ivA rcap && decide (halfCap ty.width ≤ z ∧ z < fcap) then
            match ivA with
            | some (la, ha) =>
              let d := fcap - z
              if d ≤ la then
                let F := AffForm.plus fA ([], -d) 1
                (tightenIvl bndOf facts (some (la - d, ha - d)) F, F)
              else fallback
            | none => fallback
          else fallback
        | _, _ => fallback
      else match ivA, ivB with
        | some (la, ha), some (lb, hb) =>
          match op with
          | .add =>
            let F := AffForm.plus fA fB 1
            let iv := meetIvl (some (la + lb, ha + hb)) (spanAffFacts bndOf facts F)
            if inNonnegCap iv fcap then (iv, F) else fallback
          | .sub =>
            let F := AffForm.plus fA fB (-1)
            let lowClear? : Option (ℤ × ℤ) :=
              match b with
              | .app2 (.ibin .and ty') a' (.const z) =>
                if symTermEq a a' && decide (ty'.width = ty.width) && inNonnegCap ivA (readCap ty') then
                  match isLowMask ty'.width.bits z with
                  | some k =>
                    let d : ℤ := (2 ^ k : ℤ)
                    some ((la / d) * d, (ha / d) * d)
                  | none => none
                else none
              | _ => none
            match lowClear? with
            | some (lc, hc) => (tightenIvl bndOf facts (some (lc, hc)) F, F)
            | none =>
              let iv := meetIvl (some (la - hb, ha - lb)) (spanAffFacts bndOf facts F)
              if inNonnegCap iv fcap then (iv, F)
              else match iv with
                | some (lo, hi) =>
                  if -fcap ≤ lo && hi < 0 then
                    (some (lo + fcap, hi + fcap), AffForm.plus F ([], fcap) 1)
                  else fallback
                | none => fallback
          | .mulLo =>
            match a, b with
            | _, .const c =>
              let F := fA.scale c
              let iv := meetIvl (some (la * c, ha * c)) (spanAffFacts bndOf facts F)
              if inNonnegCap iv fcap then (iv, F) else fallback
            | .const c, _ =>
              let F := fB.scale c
              let iv := meetIvl (some (c * lb, c * hb)) (spanAffFacts bndOf facts F)
              if inNonnegCap iv fcap then (iv, F) else fallback
            | _, _ =>
              if ha * hb < fcap then (some (la * lb, ha * hb), ([(t, 1)], 0)) else fallback
          | .div =>
            match b with
            | .const d =>
              if 0 < d then
                match euclidSplitAff bndOf fA d with
                | some (Q, _) => tighten (some ((la / d), (ha / d))) Q
                | none => (some ((la / d), (ha / d)), ([(t, 1)], 0))
              else fallback
            | _ => if 0 < lb then (some ((la / hb), (ha / lb)), ([(t, 1)], 0)) else fallback
          | .rem =>
            match b with
            | .const d =>
              if 0 < d then
                match euclidSplitAff bndOf fA d with
                | some (_, R) => tighten (some (0, min ha (d - 1))) R
                | none => (some (0, min ha (d - 1)), ([(t, 1)], 0))
              else fallback
            | _ => if 0 < lb then (some (0, min ha (hb - 1)), ([(t, 1)], 0)) else fallback
          | .and =>
            match b with
            | .const z => evalAffAndConst m facts ty a ivA fA z fallback
            | _ => (some (0, min ha hb), ([(t, 1)], 0))
          | .or =>
            match a, b with
            | _, .const z =>
              if isDisjointOrConst ha z && ha + z < fcap then
                tighten (some (la + z, ha + z)) (AffForm.plus fA ([], z) 1)
              else fallback
            | .const z, _ =>
              if isDisjointOrConst hb z && z + hb < fcap then
                tighten (some (z + lb, z + hb)) (AffForm.plus fB ([], z) 1)
              else fallback
            | _, _ => fallback
          | .max =>
            if ha ≤ lb then (ivB, fB)
            else if hb ≤ la then (ivA, fA)
            else (some (max la lb, max ha hb), ([(t, 1)], 0))
          | .min =>
            if ha ≤ lb then (ivA, fA)
            else if hb ≤ la then (ivB, fB)
            else (some (min la lb, min ha hb), ([(t, 1)], 0))
          | .xor =>
            if la == ha && lb == hb then
              let x : ℤ := ((la.toNat ^^^ lb.toNat : ℕ) : ℤ)
              if x < fcap then (some (x, x), ([], x)) else fallback
            else
              let k : Nat := Nat.log2 (max ha.toNat hb.toNat) + 1
              let lim : ℤ := (2 ^ k : ℤ)
              if ha < lim && hb < lim && lim ≤ fcap then
                (some (0, lim - 1), ([(t, 1)], 0))
              else fallback
          | _ => fallback
        | _, _ => fallback
    | .app2 (.shl ty) a (.const j) =>
      let (ivA, fA) := evalAffGo m facts fuel a
      let fcap := fullCap ty.width
      if inNonnegCap ivA fcap && decide (0 ≤ j ∧ j < ty.width.bits) then
        match ivA with
        | some (la, ha) =>
          let s : ℤ := (2 ^ j.toNat : ℤ)
          let F := fA.scale s
          let iv := meetIvl (some (la * s, ha * s)) (spanAff bndOf F)
          if inNonnegCap iv fcap then (iv, F) else fallback
        | none => fallback
      else fallback
    | .app2 (.shr ty) a (.const j) =>
      let (ivA, fA) := evalAffGo m facts fuel a
      let rcap := readCap ty
      if inNonnegCap ivA rcap && decide (0 ≤ j ∧ j < ty.width.bits) then
        match ivA with
        | some (la, ha) =>
          let d : ℤ := (2 ^ j.toNat : ℤ)
          match euclidSplitAff bndOf fA d with
          | some (Q, _) => tighten (some ((la / d), (ha / d))) Q
          | none => (some ((la / d), (ha / d)), ([(t, 1)], 0))
        | none => fallback
      else fallback
    | .app3 (.madLo ty) a b c =>
      let (ivA, fA) := evalAffGo m facts fuel a
      let (ivB, fB) := evalAffGo m facts fuel b
      let (ivC, fC) := evalAffGo m facts fuel c
      let fcap := fullCap ty.width
      if !(inNonnegCap ivA fcap && inNonnegCap ivB fcap && inNonnegCap ivC fcap) then fallback
      else match ivA, ivB, ivC with
        | some (la, ha), some (lb, hb), some (lc, hc) =>
          if ha * hb + hc < fcap then
            match a, b with
            | _, .const k => tighten (some (la * k + lc, ha * k + hc)) (AffForm.plus (fA.scale k) fC 1)
            | .const k, _ => tighten (some (k * lb + lc, k * hb + hc)) (AffForm.plus (fB.scale k) fC 1)
            | _, _ => (some (la * lb + lc, ha * hb + hc), ([(t, 1)], 0))
          else fallback
        | _, _, _ => fallback
    | .app3 .selp c a b =>
      let cond? := match c with
        | .app2 (.setp cmp ty) x y =>
          let (ivX, fX) := evalAffGo m facts fuel x
          let (ivY, fY) := evalAffGo m facts fuel y
          let rcap := readCap ty
          if inNonnegCap ivX rcap && inNonnegCap ivY rcap then
            match ivX, ivY with
            | some (lx, hx), some (ly, hy) =>
              match cmpByIntervals cmp lx hx ly hy with
              | some r => some r
              | none => cmpByDiff bndOf facts cmp fX fY
            | _, _ => none
          else none
        | _ => none
      match cond? with
      | some true => evalAffGo m facts fuel a
      | some false => evalAffGo m facts fuel b
      | none =>
        let (ivA, _) := evalAffGo m facts fuel a
        let (ivB, _) := evalAffGo m facts fuel b
        (hullIvl ivA ivB, ([(t, 1)], 0))
    | .app2 (.cutValue _ _) _ _ => (atomIvlOfFacts facts t, ([(t, 1)], 0))
    | _ => fallback

/-- Whether `t` is a pure integer expression whose leaves are constants or variables bounded in `m`
(so every defined `evalVal` is guaranteed to be `Val.int _`, never `.num` or `.pair`). -/
def isPureInt (m : IntBndMap) : SymTerm → Bool
  | .const _ => true
  | .var v => (m.find v).isSome
  | .app1 (.cvt _ _ _ _ _) a => isPureInt m a
  | .app1 (.assumed _) a => isPureInt m a
  | .app1 .pnot a => isPureInt m a
  | .app2 (.ibin _ _) a b => isPureInt m a && isPureInt m b
  | .app2 (.shl _) a b => isPureInt m a && isPureInt m b
  | .app2 (.shr _) a b => isPureInt m a && isPureInt m b
  | .app2 (.setp _ _) a b => isPureInt m a && isPureInt m b
  | .app2 (.pbin _) a b => isPureInt m a && isPureInt m b
  | .app3 (.madLo _) a b c => isPureInt m a && isPureInt m b && isPureInt m c
  | .app3 .selp c a b => isPureInt m c && isPureInt m a && isPureInt m b
  | _ => false

/-- Whether `t` is syntactically guaranteed to evaluate to `Val.int z` with `0 ≤ z`,
because PTX integer ops on pure-integer operands reduce modulo `2 ^ w`. -/
def isNonnegIntTerm (m : IntBndMap) : SymTerm → Bool
  | .const z => decide (0 ≤ z)
  | .app2 (.ibin _ _) a b => isPureInt m a && isPureInt m b
  | .app2 (.shl _) a b => isPureInt m a && isPureInt m b
  | .app2 (.shr _) a b => isPureInt m a && isPureInt m b
  | .app3 (.madLo _) a b c => isPureInt m a && isPureInt m b && isPureInt m c
  | _ => false

/-- Replace every syntactic occurrence of `needle` inside `t` with `repl`. -/
def replaceTerm (needle repl : SymTerm) : SymTerm → SymTerm
  | .const z => if symTermEq (SymTerm.const z) needle then repl else .const z
  | .var v => if symTermEq (SymTerm.var v) needle then repl else .var v
  | .unknown => if symTermEq SymTerm.unknown needle then repl else .unknown
  | .app1 f a =>
    if symTermEq (SymTerm.app1 f a) needle then repl else .app1 f (replaceTerm needle repl a)
  | .app2 f a b =>
    if symTermEq (SymTerm.app2 f a b) needle then repl
    else .app2 f (replaceTerm needle repl a) (replaceTerm needle repl b)
  | .app3 f a b c =>
    if symTermEq (SymTerm.app3 f a b c) needle then repl
    else .app3 f (replaceTerm needle repl a) (replaceTerm needle repl b) (replaceTerm needle repl c)

/-- Whether variable `v` is free from `t` and `t` contains no `familyReadOf`/`wgElemOf`/`reduce`/`substHoles`. -/
def varFreeSimple (v : Var) : SymTerm → Bool
  | .var w => w != v
  | .app1 _ a => varFreeSimple v a
  | .app2 _ a b => varFreeSimple v a && varFreeSimple v b
  | .app3 (.familyReadOf ..) _ _ _ | .app3 (.wgElemOf ..) _ _ _
  | .app3 (.reduce ..) _ _ _ | .app3 (.substHoles ..) _ _ _ => false
  | .app3 _ a b c => varFreeSimple v a && varFreeSimple v b && varFreeSimple v c
  | _ => true

/-- Whether `v` is fresh for `m`, `facts`, and `b`. -/
def freshVarFor (v : Var) (m : IntBndMap) (facts : List AffForm) (b : SymTerm) : Bool :=
  m.find v == none && varFreeSimple v b && facts.all (fun F => F.1.all fun p => varFreeSimple v p.1)

/-- Extract unsigned upper-bound constraints `(x, 0, hi)` implied by a conjunction `a` evaluating to `1`. -/
def extractTermBounds (m : IntBndMap) : SymTerm → List (SymTerm × ℤ × ℤ)
  | .app2 (.pbin .and) a1 a2 => extractTermBounds m a1 ++ extractTermBounds m a2
  | .app2 (.setp .lt ty) x (.const K) =>
    if ty.basic != .s && 0 < K && K < halfCap ty.width && isNonnegIntTerm m x then [(x, 0, K - 1)] else []
  | .app2 (.setp .le ty) x (.const K) =>
    if ty.basic != .s && 0 ≤ K && K < halfCap ty.width && isNonnegIntTerm m x then [(x, 0, K)] else []
  | _ => []

/-- Structurally recursive Kleene 3-valued boolean condition evaluator (kernel-reducible under
`by decide`, zero `WellFounded.fix`). Includes conjunction-under-bound propagation
(`a = 1 → x ∈ [0, hi]` injected into `b` for `false`). -/
def evalCondAffGo (m : IntBndMap) (facts : List AffForm) (fuel : Nat) : Nat → SymTerm → Option Bool
  | 0, _ => none
  | cFuel + 1, c =>
    match c with
    | .const z => if z == 1 then some true else if z == 0 then some false else none
    | .app1 .pnot a => (evalCondAffGo m facts fuel cFuel a).map (!·)
    | .app2 (.pbin .and) a b =>
      match evalCondAffGo m facts fuel cFuel a with
      | some false => some false
      | some true => evalCondAffGo m facts fuel cFuel b
      | none =>
        match evalCondAffGo m facts fuel cFuel b with
        | some false => some false
        | _ =>
          let h : Var := .hole 900000
          match extractTermBounds m a with
          | (x, lo, hi) :: _ =>
            if freshVarFor h m facts b &&
               (evalCondAffGo (m.set h lo hi) facts fuel cFuel (replaceTerm x (.var h) b) == some false)
            then some false else none
          | [] => none
    | .app2 (.pbin .or) a b =>
      match evalCondAffGo m facts fuel cFuel a with
      | some true => some true
      | some false => evalCondAffGo m facts fuel cFuel b
      | none => match evalCondAffGo m facts fuel cFuel b with
        | some true => some true
        | _ => none
    | .app2 (.setp cmp ty) a b =>
      let (ivA, fA) := evalAffGo m facts fuel a
      let (ivB, fB) := evalAffGo m facts fuel b
      let rcap := readCap ty
      if inNonnegCap ivA rcap && inNonnegCap ivB rcap then
        match ivA, ivB with
        | some (la, ha), some (lb, hb) =>
          match cmpByIntervals cmp la ha lb hb with
          | some r => some r
          | none => cmpByDiff (fastIvl m) facts cmp fA fB
        | _, _ => none
      else none
    | _ => none

/-- Evaluate a predicate/boolean `SymTerm` in Kleene 3-valued logic (`some true` = always `1`,
`some false` = always `0`, `none` = unknown) under bounds `m` and non-negative affine facts `facts`. -/
def evalCondAff (m : IntBndMap) (facts : List AffForm) (fuel : Nat) (c : SymTerm) : Option Bool :=
  evalCondAffGo m facts fuel 64 c

/-! ## 3. Soundness Proofs (Zero `sorry`, Pure Integer Arithmetic) -/

section Soundness

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Semantic satisfaction of variable bounds `m`. -/
def IntBndsHold (m : IntBndMap) (env : Var → Option (Val 𝕜)) : Prop :=
  ∀ v lo hi, m.find v = some (lo, hi) →
    ∀ val, env v = some val → ∃ z : ℤ, val = .int z ∧ lo ≤ z ∧ z ≤ hi

/-- Single step of `AffForm.eval`. -/
def affStep (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (acc : ℤ) (p : SymTerm × ℤ) : Option ℤ :=
  match p.1.evalVal env M0 with
  | some (.int z) => some (acc + p.2 * z)
  | _ => none

/-- Exact integer evaluation of an `AffForm`. -/
def AffForm.eval (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (F : AffForm) : Option ℤ :=
  F.1.foldlM (affStep env M0) F.2

/-- Semantic satisfaction of non-negative affine facts `facts`. -/
def AffFactsHold (facts : List AffForm) (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : Prop :=
  ∀ F ∈ facts, ∃ z : ℤ, F.eval env M0 = some z ∧ 0 ≤ z

/-! ### Helper Bit/Integer Lemmas -/

private theorem width_bits_pos (w : Width) : 1 ≤ w.bits := by cases w <;> decide

private theorem halfCap_pos (w : Width) : 0 < halfCap w := by
  unfold halfCap; positivity

private theorem halfCap_twice (w : Width) : 2 * halfCap w = (2 : ℤ) ^ w.bits := by
  unfold halfCap
  have h1 := width_bits_pos w
  have heq : w.bits = (w.bits - 1) + 1 := by omega
  conv_rhs => rw [heq, pow_succ]
  ring

private theorem halfCap_lt_fullCap (w : Width) : 2 * halfCap w = fullCap w := halfCap_twice w

private theorem readCap_le_fullCap (ty : ITy) : readCap ty ≤ fullCap ty.width := by
  unfold readCap fullCap; split_ifs
  · have := halfCap_twice ty.width; have := halfCap_pos ty.width; omega
  · exact le_refl _

private theorem int_ediv_le_self {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : a / b ≤ a := by
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := Int.emod_nonneg a hb.ne'
  have h3 := Int.ediv_nonneg ha hb.le
  nlinarith

private theorem itype_read_of_nonneg_lt (ty : ITy) {z : ℤ} (h0 : 0 ≤ z) (h1 : z < halfCap ty.width) :
    ty.read z = z := by
  have h2 := halfCap_twice ty.width
  have hfull : z < (2 : ℤ) ^ ty.width.bits := by omega
  unfold ITy.read toSigned
  have hmod : z % (2 ^ ty.width.bits : ℤ) = z := Int.emod_eq_of_lt h0 hfull
  cases hbas : ty.basic <;> simp only [hbas, reduceCtorEq, ↓reduceIte, hmod]
  unfold halfCap at h1
  split_ifs with hge
  · omega
  · rfl

private theorem itype_read_of_nonneg_lt_readCap (ty : ITy) {z : ℤ} (h0 : 0 ≤ z) (h1 : z < readCap ty) :
    ty.read z = z := by
  have hfull : z < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le h1 (readCap_le_fullCap ty)
  unfold ITy.read toSigned
  have hmod : z % (2 ^ ty.width.bits : ℤ) = z := Int.emod_eq_of_lt h0 hfull
  cases hbas : ty.basic <;> simp only [hbas, reduceCtorEq, ↓reduceIte, hmod]
  unfold readCap halfCap at h1
  simp only [hbas, beq_self_eq_true, ↓reduceIte] at h1
  split_ifs with hge
  · omega
  · rfl

private theorem nat_testBit_two_pow_mul_add {k q x i : Nat} (hx : x < 2 ^ k) :
    (2 ^ k * q + x).testBit i = if i < k then x.testBit i else q.testBit (i - k) := by
  have htb : ∀ n j, n.testBit j = decide ((n / 2 ^ j) % 2 = 1) := by
    intro n j
    have h1 := Nat.testBit_div_two_pow (x := n) (i := 0) (n := j)
    rw [Nat.zero_add] at h1
    rw [← h1, Nat.testBit_zero]
  rw [htb]
  split_ifs with hik
  · rw [htb]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hik)]
    have hdiv : (2 ^ k * q + x) / 2 ^ i = 2 ^ (k - i) * q + x / 2 ^ i := by
      rw [hpow, Nat.mul_assoc, Nat.mul_add_div (by positivity : 0 < 2 ^ i)]
    have h2 : 2 ∣ 2 ^ (k - i) := by
      have hk1 : k - i = (k - i - 1) + 1 := by omega
      rw [hk1, Nat.pow_succ]; exact ⟨2 ^ (k - i - 1), by ring⟩
    obtain ⟨m, hm⟩ := h2
    rw [hdiv, hm, Nat.mul_assoc, Nat.mul_add_mod]
  · rw [htb]
    have hge : k ≤ i := by omega
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have hdiv1 : (2 ^ k * q + x) / 2 ^ k = q := by
      rw [Nat.mul_add_div (by positivity : 0 < 2 ^ k), Nat.div_eq_of_lt hx, Nat.add_zero]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

private theorem nat_or_eq_add_of_lt_dvd {x y k : Nat} (hx : x < 2 ^ k) (hy : 2 ^ k ∣ y) :
    x ||| y = x + y := by
  obtain ⟨q, rfl⟩ := hy
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.add_comm x (2 ^ k * q), nat_testBit_two_pow_mul_add hx]
  have hyb : (2 ^ k * q).testBit i = if i < k then false else q.testBit (i - k) := by
    have h0 := nat_testBit_two_pow_mul_add (k := k) (q := q) (x := 0) (i := i) (by positivity)
    simpa only [Nat.add_zero, Nat.zero_testBit] using h0
  rw [hyb]
  split_ifs with hik
  · simp
  · have hx0 : x.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hx0]

private theorem eval_or_disjoint_const {ty : ITy} {x z ha : ℤ}
    (hx0 : 0 ≤ x) (hxha : x ≤ ha) (hz0 : 0 ≤ z) (hxFull : x + z < (2 : ℤ) ^ ty.width.bits)
    (hdisj : isDisjointOrConst ha z = true) :
    ((bitsOf ty.width x ||| bitsOf ty.width z : ℕ) : ℤ) % (2 ^ ty.width.bits : ℤ) = x + z := by
  unfold isDisjointOrConst at hdisj
  have hneg : (ha < 0 || z < 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega
  simp only [hneg, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hdisj
  set k : Nat := if ha = 0 then 0 else Nat.log2 ha.toNat + 1
  have hxk : x.toNat < 2 ^ k := by
    dsimp only [k]
    by_cases h0 : ha = 0
    · simp only [h0, ↓reduceIte]; omega
    · simp only [h0, ↓reduceIte]
      have hne : ha.toNat ≠ 0 := by omega
      have hlt : ha.toNat < 2 ^ (Nat.log2 ha.toNat + 1) :=
        (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
      have hle : x.toNat ≤ ha.toNat := by omega
      exact lt_of_le_of_lt hle hlt
  have hzdvd : 2 ^ k ∣ z.toNat := by
    have hzEq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    have hm : ((z.toNat % 2 ^ k : Nat) : ℤ) = 0 := by
      have : ((z.toNat % 2 ^ k : Nat) : ℤ) = (z.toNat : ℤ) % (2 ^ k : ℤ) := by exact_mod_cast rfl
      rw [this, hzEq]; exact hdisj
    exact Nat.dvd_of_mod_eq_zero (by exact_mod_cast hm)
  have hbx : bitsOf ty.width x = x.toNat := by
    unfold bitsOf; rw [Int.emod_eq_of_lt hx0 (by omega)]
  have hbz : bitsOf ty.width z = z.toNat := by
    unfold bitsOf; rw [Int.emod_eq_of_lt hz0 (by omega)]
  rw [hbx, hbz, nat_or_eq_add_of_lt_dvd hxk hzdvd]
  have hsum : ((x.toNat + z.toNat : Nat) : ℤ) = x + z := by
    push_cast; rw [Int.toNat_of_nonneg hx0, Int.toNat_of_nonneg hz0]
  rw [hsum, Int.emod_eq_of_lt (by omega) hxFull]

private theorem toSigned_of_nonneg_lt (w : Width) {z : ℤ} (h0 : 0 ≤ z) (h1 : z < halfCap w) :
    toSigned w z = z := by
  have h2 := halfCap_twice w
  have hmod : z % (2 ^ w.bits : ℤ) = z := Int.emod_eq_of_lt h0 (by omega)
  unfold toSigned
  unfold halfCap at h1
  split_ifs with hge
  · omega
  · rfl

private theorem bitsOf_of_nonneg_lt (w : Width) {z : ℤ} (h0 : 0 ≤ z) (h1 : z < (2 : ℤ) ^ w.bits) :
    (bitsOf w z : ℤ) = z := by
  unfold bitsOf
  have hmod : z % (2 ^ w.bits : ℤ) = z := Int.emod_eq_of_lt h0 h1
  rw [hmod]
  exact Int.toNat_of_nonneg h0

private theorem nat_and_highMask (x b n : Nat) (hbn : b ≤ n) (hx : x < 2 ^ n) :
    x &&& (2 ^ n - 2 ^ b) = (x / 2 ^ b) * 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hpow : 2 ^ b ∣ 2 ^ n := Nat.pow_dvd_pow 2 hbn
  have hmul : (x / 2 ^ b) * 2 ^ b = (x / 2 ^ b) <<< b := by rw [Nat.shiftLeft_eq]
  rw [hmul, Nat.testBit_shiftLeft]
  by_cases hi : i < b
  · have hmaskBit : (2 ^ n - 2 ^ b).testBit i = false := by
      have hdvd : 2 ^ b ∣ (2 ^ n - 2 ^ b) := Nat.dvd_sub hpow (dvd_refl _)
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [show ¬(b ≤ i) by omega]
    simp [hmaskBit, show ¬(b ≤ i) by omega]
  · have hge : b ≤ i := by omega
    by_cases hin : i < n
    · have hmaskBit : (2 ^ n - 2 ^ b).testBit i = true := by
        have hsub : 2 ^ n - 2 ^ b = (2 ^ (n - b) - 1) * 2 ^ b := by
          rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel hbn]
        rw [hsub, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp only [hge, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      rw [hmaskBit, Bool.and_true, decide_eq_true hge, Bool.true_and, Nat.testBit_div_two_pow,
          Nat.sub_add_cancel hge]
    · have hxBit : x.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      have hqBit : (x / 2 ^ b).testBit (i - b) = false := by
        rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hge]; exact hxBit
      simp [hxBit, hqBit]

private theorem pow2Log_sound {d : ℤ} {b : Nat} (h : pow2Log d = some b) :
    1 ≤ b ∧ d = (2 ^ b : ℤ) := by
  unfold pow2Log at h
  by_cases h1 : d ≤ 1
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : ((2 ^ Nat.log2 d.toNat : Nat) == d.toNat) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h
      simp only [beq_iff_eq] at h2
      have hnn : 0 ≤ d := by omega
      have hEq : ((2 ^ Nat.log2 d.toNat : Nat) : ℤ) = d := by
        rw [h2]; exact Int.toNat_of_nonneg hnn
      have hb1 : 1 ≤ Nat.log2 d.toNat := by
        have : 2 ≤ d.toNat := by omega
        exact Nat.le_log2 (by omega) |>.mpr (by simpa using this)
      exact ⟨hb1, by simpa using hEq.symm⟩
    · simp [h2] at h

private theorem isLowMask_sound {w : Nat} {m : ℤ} {b : Nat} (h : isLowMask w m = some b) :
    1 ≤ b ∧ b < w ∧ m % (2 ^ w : ℤ) = (2 ^ b : ℤ) - 1 := by
  unfold isLowMask at h
  cases hp : pow2Log (m % (2 ^ w : ℤ) + 1) with
  | none => simp [hp] at h
  | some k =>
    simp only [hp] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hb1, hEq⟩ := pow2Log_sound hp
    exact ⟨hb1, hlt, by omega⟩

private theorem bitsOf_read (ty : ITy) (z : ℤ) : bitsOf ty.width (ty.read z) = bitsOf ty.width z := by
  unfold ITy.read toSigned bitsOf
  cases ty.basic <;> simp only [reduceCtorEq, ↓reduceIte]
  split_ifs
  · congr 1; rw [Int.sub_emod_right]
  · rfl

private theorem isHighMask_sound {w : Nat} {m : ℤ} {b : Nat} {lim : ℤ} (h : isHighMask w m = some (b, lim)) :
    1 ≤ b ∧ ∃ n : Nat, b ≤ n ∧ n ≤ w ∧ lim = (2 ^ n : ℤ) ∧ m % (2 ^ w : ℤ) = (2 ^ n : ℤ) - (2 ^ b : ℤ) := by
  unfold isHighMask at h
  dsimp only at h
  split_ifs at h with hle hbad
  cases hp : pow2Log (m % (2 ^ w : ℤ) + (2 ^ lowBitLog (m % (2 ^ w : ℤ)).toNat : ℤ)) with
  | none => simp [hp] at h
  | some n =>
    simp only [hp] at h
    split_ifs at h with hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, hEq⟩ := pow2Log_sound hp
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
    exact ⟨by omega, n, by omega, hlt.2, rfl, by omega⟩

private theorem eval_and_lowMask {ty : ITy} {x m : ℤ} {b : Nat}
    (hx0 : 0 ≤ x) (hx1 : x < (2 : ℤ) ^ ty.width.bits) (hm : isLowMask ty.width.bits m = some b) :
    ((bitsOf ty.width x &&& bitsOf ty.width m : ℕ) : ℤ) % (2 ^ ty.width.bits : ℤ) = (x % (2 ^ b : ℤ)) := by
  obtain ⟨_, hbw, hmEq⟩ := isLowMask_sound hm
  have hxm : bitsOf ty.width x = x.toNat := by
    unfold bitsOf; rw [Int.emod_eq_of_lt hx0 hx1]
  have hmm : bitsOf ty.width m = 2 ^ b - 1 := by
    unfold bitsOf; rw [hmEq]
    have hp : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have : ((2 ^ b - 1 : Nat) : ℤ) = (2 ^ b : ℤ) - 1 := by exact_mod_cast (Int.ofNat_sub hp)
    rw [← this, Int.toNat_natCast]
  rw [hxm, hmm, Nat.and_two_pow_sub_one_eq_mod]
  have hmodLt : x.toNat % 2 ^ b < 2 ^ ty.width.bits := by
    have h1 : x.toNat % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
    have h2 : 2 ^ b ≤ 2 ^ ty.width.bits := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hmodInt : ((x.toNat % 2 ^ b : ℕ) : ℤ) = (x % (2 ^ b : ℤ)) := by
    have hxEq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
    conv_rhs => rw [← hxEq]
    exact_mod_cast rfl
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hmodLt), hmodInt]

private theorem eval_and_highMask {ty : ITy} {x m lim : ℤ} {b : Nat}
    (hx0 : 0 ≤ x) (hx1 : x < lim) (hm : isHighMask ty.width.bits m = some (b, lim)) :
    ((bitsOf ty.width x &&& bitsOf ty.width m : ℕ) : ℤ) % (2 ^ ty.width.bits : ℤ) =
      (x / (2 ^ b : ℤ)) * (2 ^ b : ℤ) := by
  obtain ⟨_, n, hbn, hnw, rfl, hmEq⟩ := isHighMask_sound hm
  have hxFull : x < (2 : ℤ) ^ ty.width.bits := by
    have hpow : (2 ^ n : ℤ) ≤ (2 ^ ty.width.bits : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hnw
    omega
  have hxm : bitsOf ty.width x = x.toNat := by
    unfold bitsOf; rw [Int.emod_eq_of_lt hx0 hxFull]
  have hmm : bitsOf ty.width m = 2 ^ n - 2 ^ b := by
    unfold bitsOf; rw [hmEq]
    have hpow : 2 ^ b ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hbn
    have : ((2 ^ n - 2 ^ b : Nat) : ℤ) = (2 ^ n : ℤ) - (2 ^ b : ℤ) := by exact_mod_cast (Int.ofNat_sub hpow)
    rw [← this, Int.toNat_natCast]
  have hxNat : x.toNat < 2 ^ n := by
    have : (x.toNat : ℤ) < (2 ^ n : ℤ) := by rw [Int.toNat_of_nonneg hx0]; exact hx1
    exact_mod_cast this
  rw [hxm, hmm, nat_and_highMask x.toNat b n hbn hxNat]
  have hle : (x.toNat / 2 ^ b) * 2 ^ b < 2 ^ ty.width.bits := by
    have h1 : (x.toNat / 2 ^ b) * 2 ^ b ≤ x.toNat := Nat.div_mul_le_self _ _
    have h2 : 2 ^ n ≤ 2 ^ ty.width.bits := Nat.pow_le_pow_right (by omega) hnw
    omega
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hle)]
  have hxEq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
  conv_rhs => rw [← hxEq]
  push_cast; rfl

private theorem nat_and_highMask_mod (x b n : Nat) (hbn : b ≤ n) :
    x &&& (2 ^ n - 2 ^ b) = ((x % 2 ^ n) / 2 ^ b) * 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (by positivity)
  rw [← nat_and_highMask (x % 2 ^ n) b n hbn hlt, Nat.testBit_and, Nat.testBit_and]
  by_cases hin : i < n
  · rw [Nat.testBit_mod_two_pow, decide_eq_true hin, Bool.true_and]
  · have hpos : 0 < 2 ^ b := by positivity
    have hltm : 2 ^ n - 2 ^ b < 2 ^ n := Nat.sub_lt (by positivity) hpos
    have hmask : (2 ^ n - 2 ^ b).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hltm (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hmask]

private theorem eval_and_highMask_mod {ty : ITy} {x m lim : ℤ} {b : Nat}
    (hx0 : 0 ≤ x) (hxFull : x < (2 : ℤ) ^ ty.width.bits) (hm : isHighMask ty.width.bits m = some (b, lim)) :
    ((bitsOf ty.width x &&& bitsOf ty.width m : ℕ) : ℤ) % (2 ^ ty.width.bits : ℤ) =
      ((x % lim) / (2 ^ b : ℤ)) * (2 ^ b : ℤ) := by
  obtain ⟨_, n, hbn, hnw, rfl, hmEq⟩ := isHighMask_sound hm
  have hxm : bitsOf ty.width x = x.toNat := by
    unfold bitsOf; rw [Int.emod_eq_of_lt hx0 hxFull]
  have hmm : bitsOf ty.width m = 2 ^ n - 2 ^ b := by
    unfold bitsOf; rw [hmEq]
    have hpow : 2 ^ b ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hbn
    have : ((2 ^ n - 2 ^ b : Nat) : ℤ) = (2 ^ n : ℤ) - (2 ^ b : ℤ) := by exact_mod_cast (Int.ofNat_sub hpow)
    rw [← this, Int.toNat_natCast]
  rw [hxm, hmm, nat_and_highMask_mod x.toNat b n hbn]
  have hle : ((x.toNat % 2 ^ n) / 2 ^ b) * 2 ^ b < 2 ^ ty.width.bits := by
    have h1 : ((x.toNat % 2 ^ n) / 2 ^ b) * 2 ^ b ≤ x.toNat % 2 ^ n := Nat.div_mul_le_self _ _
    have h2 : x.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    have h3 : 2 ^ n ≤ 2 ^ ty.width.bits := Nat.pow_le_pow_right (by omega) hnw
    omega
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hle)]
  have hxEq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
  conv_rhs => rw [← hxEq]
  push_cast; rfl

private theorem highMask_mod_bounds {w b : Nat} {m lim za : ℤ}
    (hm : isHighMask w m = some (b, lim)) :
    0 ≤ ((za % lim) / (2 ^ b : ℤ)) * (2 ^ b : ℤ) ∧
    ((za % lim) / (2 ^ b : ℤ)) * (2 ^ b : ℤ) ≤ lim - (2 ^ b : ℤ) := by
  obtain ⟨_, n, hbn, _, rfl, _⟩ := isHighMask_sound hm
  have hpn : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
  have hpk : (0 : ℤ) < (2 ^ b : ℤ) := by positivity
  have hr0 : 0 ≤ za % (2 ^ n : ℤ) := Int.emod_nonneg za hpn.ne'
  have hrLt : za % (2 ^ n : ℤ) < (2 ^ n : ℤ) := Int.emod_lt_of_pos za hpn
  have hq0 : 0 ≤ (za % (2 ^ n : ℤ)) / (2 ^ b : ℤ) := Int.ediv_nonneg hr0 hpk.le
  have hpow : (2 ^ n : ℤ) = (2 ^ (n - b) : ℤ) * (2 ^ b : ℤ) := by
    rw [← pow_add, Nat.sub_add_cancel hbn]
  have hqLt : (za % (2 ^ n : ℤ)) / (2 ^ b : ℤ) < (2 ^ (n - b) : ℤ) :=
    (Int.ediv_lt_iff_lt_mul hpk).mpr (by rw [← hpow]; exact hrLt)
  exact ⟨mul_nonneg hq0 hpk.le, by nlinarith⟩

/-! ### `fastIvl` Soundness -/

theorem fastIvl_sound {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) :
    ∀ {t : SymTerm} {lo hi : ℤ}, fastIvl m t = some (lo, hi) →
      ∀ v, t.evalVal env M0 = some v → ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  intro t
  induction t with
  | const c =>
    intro lo hi h v hv
    simp only [fastIvl, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [SymTerm.evalVal, Option.some.injEq] at hv; subst hv
    exact ⟨c, rfl, le_refl c, le_refl c⟩
  | var x =>
    intro lo hi h v hv
    exact hb x lo hi h v hv
  | unknown => intro _ _ h; cases h
  | app1 f a iha =>
    intro lo hi h v hv
    cases f with
    | cvt ss st sd dt dw =>
      simp only [fastIvl, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨la, ha⟩, hfa, hrest⟩ := h
      set capS : ℤ := if ss = true then halfCap st else fullCap st
      set capD : ℤ := if (sd && dw != dt) = true then halfCap dt else fullCap dt
      by_cases hcond : (0 ≤ la && ha < capS && ha < capD && dt.bits ≤ dw.bits) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨h0, hcapS⟩, hcapD⟩, hdw⟩ := hcond
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, hfn⟩ := hv
        obtain ⟨za, rfl, hza1, hza2⟩ := iha hfa va hva
        have hz0 : 0 ≤ za := le_trans h0 hza1
        have hSt2 := halfCap_twice st
        have hDt2 := halfCap_twice dt
        have hpow2 : (2 ^ dt.bits : ℤ) ≤ (2 ^ dw.bits : ℤ) := by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdw
        have hzFullSt : za < (2 : ℤ) ^ st.bits := by
          dsimp only [capS] at hcapS
          cases ss <;> simp only [↓reduceIte, Bool.false_eq_true, fullCap] at hcapS <;> omega
        have hzFullDt : za < (2 : ℤ) ^ dt.bits := by
          dsimp only [capD] at hcapD
          by_cases hsdB : (sd && dw != dt) = true
          · simp only [hsdB, ↓reduceIte] at hcapD; omega
          · simp only [hsdB, ↓reduceIte, fullCap] at hcapD; omega
        have hmod1 : za % (2 ^ st.bits : ℤ) = za := Int.emod_eq_of_lt hz0 hzFullSt
        have hmod2 : za % (2 ^ dt.bits : ℤ) = za := Int.emod_eq_of_lt hz0 hzFullDt
        have hmod3 : za % (2 ^ dw.bits : ℤ) = za := Int.emod_eq_of_lt hz0 (lt_of_lt_of_le hzFullDt hpow2)
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Option.map_some,
          Option.some.injEq, hmod1] at hfn
        have hr : (if ss = true then toSigned st za else za) % (2 ^ dt.bits : ℤ) = za := by
          cases ss with
          | false => simp [hmod2]
          | true =>
            dsimp only [capS] at hcapS; simp only [↓reduceIte] at hcapS ⊢
            rw [toSigned_of_nonneg_lt st hz0 (lt_of_le_of_lt hza2 hcapS), hmod2]
        rw [hr] at hfn
        have hr2 : (if sd = true ∧ dw ≠ dt then toSigned dt za else za) % (2 ^ dw.bits : ℤ) = za := by
          split_ifs with hsd
          · have hsdB : (sd && dw != dt) = true := by
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact hsd
            dsimp only [capD] at hcapD; simp only [hsdB, ↓reduceIte] at hcapD
            rw [toSigned_of_nonneg_lt dt hz0 (lt_of_le_of_lt hza2 hcapD), hmod3]
          · exact hmod3
        rw [hr2] at hfn; subst hfn
        exact ⟨za, rfl, hza1, hza2⟩
      · simp only [hcond, ↓reduceIte, reduceCtorEq] at hrest
    | assumed _ =>
      simp only [fastIvl] at h
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, hfn⟩ := hv
      obtain ⟨za, rfl, hza1, hza2⟩ := iha h va hva
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Option.map_some,
        Option.some.injEq] at hfn
      subst hfn; exact ⟨za, rfl, hza1, hza2⟩
    | _ => simp [fastIvl] at h
  | app2 f a b iha ihb =>
    intro lo hi h v hv
    cases f with
    | ibin op ty =>
      simp only [fastIvl, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨la, ha⟩, hfa, ⟨lb, hb'⟩, hfb, hrest⟩ := h
      by_cases hcond : (0 ≤ la && ha < readCap ty && 0 ≤ lb && hb' < readCap ty) = true
      · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hla0, hhaC⟩, hlb0⟩, hhbC⟩ := hcond
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
        obtain ⟨za, rfl, hza1, hza2⟩ := iha hfa va hva
        obtain ⟨zb, rfl, hzb1, hzb2⟩ := ihb hfb vb hvb
        have hza0 : 0 ≤ za := le_trans hla0 hza1
        have hzb0 : 0 ≤ zb := le_trans hlb0 hzb1
        have hzaC : za < readCap ty := lt_of_le_of_lt hza2 hhaC
        have hzbC : zb < readCap ty := lt_of_le_of_lt hzb2 hhbC
        have hRCap := readCap_le_fullCap ty
        have hzaF : za < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le hzaC hRCap
        have hzbF : zb < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le hzbC hRCap
        have hra : ty.read za = za := itype_read_of_nonneg_lt_readCap ty hza0 hzaC
        have hrb : ty.read zb = zb := itype_read_of_nonneg_lt_readCap ty hzb0 hzbC
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra, hrb] at hfn
        cases op with
        | add =>
          dsimp only at hrest
          split_ifs at hrest with hcap
          simp only [Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
          unfold fullCap at hcap
          have hmod : (za + zb) % (2 ^ ty.width.bits : ℤ) = za + zb := Int.emod_eq_of_lt (by omega) (by omega)
          rw [hmod] at hfn; subst hfn
          exact ⟨za + zb, rfl, by omega, by omega⟩
        | sub =>
          dsimp only at hrest
          split_ifs at hrest with hcap hwrap
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
            simp only [Option.some.injEq, Prod.mk.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
            unfold fullCap at hcap
            have hmod : (za - zb) % (2 ^ ty.width.bits : ℤ) = za - zb :=
              Int.emod_eq_of_lt (by omega) (by omega)
            rw [hmod] at hfn; subst hfn
            exact ⟨za - zb, rfl, by omega, by omega⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwrap
            simp only [Option.some.injEq, Prod.mk.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
            unfold fullCap at hwrap ⊢
            have hmod : (za - zb) % (2 ^ ty.width.bits : ℤ) = za - zb + (2 ^ ty.width.bits : ℤ) := by
              rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [hmod] at hfn; subst hfn
            exact ⟨za - zb + (2 ^ ty.width.bits : ℤ), rfl, by omega, by omega⟩
        | mulLo =>
          dsimp only at hrest
          split_ifs at hrest with hcap
          simp only [Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
          unfold fullCap at hcap
          have h0 : 0 ≤ za * zb := mul_nonneg hza0 hzb0
          have h1 : la * lb ≤ za * zb := mul_le_mul hza1 hzb1 hlb0 hza0
          have h2 : za * zb ≤ ha * hb' := mul_le_mul hza2 hzb2 hzb0 (le_trans hza0 hza2)
          have hmod : (za * zb) % (2 ^ ty.width.bits : ℤ) = za * zb := Int.emod_eq_of_lt h0 (by omega)
          rw [hmod] at hfn; subst hfn
          exact ⟨za * zb, rfl, h1, h2⟩
        | div =>
          dsimp only at hrest
          split_ifs at hrest with hpos
          simp only [Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          have hzbPos : 0 < zb := by omega
          have hnotbad : ¬(zb = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ zb = -1)) := by omega
          simp only [IBin.eval, hnotbad, ↓reduceIte, Option.map_some, Option.some.injEq] at hfn
          rw [Int.tdiv_eq_ediv_of_nonneg hza0] at hfn
          have hdiv0 : 0 ≤ (za / zb) := Int.ediv_nonneg hza0 hzbPos.le
          have hdivLe : (za / zb) ≤ za := int_ediv_le_self hza0 hzbPos
          have hmod : (za / zb) % (2 ^ ty.width.bits : ℤ) = (za / zb) := Int.emod_eq_of_lt hdiv0 (by omega)
          rw [hmod] at hfn; subst hfn
          have hlo : (la / hb') ≤ (za / zb) := by
            calc (la / hb') ≤ (za / hb') := Int.ediv_le_ediv (by omega) hza1
              _ ≤ (za / zb) := by
                have h1 : (za / hb') * zb ≤ (za / hb') * hb' :=
                  mul_le_mul_of_nonneg_left hzb2 (Int.ediv_nonneg hza0 (by omega))
                have h2 : (za / hb') * hb' ≤ za := by
                  have := Int.mul_ediv_add_emod za hb'
                  have := Int.emod_nonneg za (by omega : hb' ≠ 0); nlinarith
                exact (Int.le_ediv_iff_mul_le hzbPos).mpr (le_trans h1 h2)
          have hhi : (za / zb) ≤ (ha / lb) := by
            calc (za / zb) ≤ (ha / zb) := Int.ediv_le_ediv hzbPos hza2
              _ ≤ (ha / lb) := by
                have h1 : (ha / zb) * lb ≤ (ha / zb) * zb :=
                  mul_le_mul_of_nonneg_left hzb1 (Int.ediv_nonneg (le_trans hza0 hza2) hzbPos.le)
                have h2 : (ha / zb) * zb ≤ ha := by
                  have := Int.mul_ediv_add_emod ha zb
                  have := Int.emod_nonneg ha hzbPos.ne'; nlinarith
                exact (Int.le_ediv_iff_mul_le hpos).mpr (le_trans h1 h2)
          exact ⟨(za / zb), rfl, hlo, hhi⟩
        | rem =>
          dsimp only at hrest
          split_ifs at hrest with hpos
          simp only [Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          have hzbPos : 0 < zb := by omega
          have hnotbad : ¬(zb = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ zb = -1)) := by omega
          simp only [IBin.eval, hnotbad, ↓reduceIte, reduceCtorEq, Option.map_some, Option.some.injEq] at hfn
          rw [Int.tmod_eq_emod_of_nonneg hza0] at hfn
          have hrem0 : 0 ≤ (za % zb) := Int.emod_nonneg za hzbPos.ne'
          have hremLt : (za % zb) < zb := Int.emod_lt_of_pos za hzbPos
          have hremLeA : (za % zb) ≤ za := by
            have := Int.mul_ediv_add_emod za zb
            have := Int.ediv_nonneg hza0 hzbPos.le
            nlinarith
          have hmod : (za % zb) % (2 ^ ty.width.bits : ℤ) = (za % zb) := Int.emod_eq_of_lt hrem0 (by omega)
          rw [hmod] at hfn; subst hfn
          exact ⟨(za % zb), rfl, hrem0, le_min (le_trans hremLeA hza2) (by omega)⟩
        | max =>
          dsimp only at hrest
          simp only [Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
          have hmod : max za zb % (2 ^ ty.width.bits : ℤ) = max za zb :=
            Int.emod_eq_of_lt (le_max_of_le_left hza0) (by omega)
          rw [hmod] at hfn; subst hfn
          exact ⟨max za zb, rfl, max_le_max hza1 hzb1, max_le_max hza2 hzb2⟩
        | min =>
          dsimp only at hrest
          simp only [Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
          have hmod : min za zb % (2 ^ ty.width.bits : ℤ) = min za zb :=
            Int.emod_eq_of_lt (le_min hza0 hzb0) (by omega)
          rw [hmod] at hfn; subst hfn
          exact ⟨min za zb, rfl, min_le_min hza1 hzb1, min_le_min hza2 hzb2⟩
        | and =>
          dsimp only at hrest
          simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
          have hba : (bitsOf ty.width za : ℤ) = za := bitsOf_of_nonneg_lt ty.width hza0 hzaF
          have hbb : (bitsOf ty.width zb : ℤ) = zb := bitsOf_of_nonneg_lt ty.width hzb0 hzbF
          set res : ℤ := ((bitsOf ty.width za &&& bitsOf ty.width zb : ℕ) : ℤ) % (2 ^ ty.width.bits : ℤ)
          have hgen : 0 ≤ res ∧ res ≤ min ha hb' := by
            have hle1 : bitsOf ty.width za &&& bitsOf ty.width zb ≤ bitsOf ty.width za := Nat.and_le_left
            have hle2 : bitsOf ty.width za &&& bitsOf ty.width zb ≤ bitsOf ty.width zb := Nat.and_le_right
            have hltFull : ((bitsOf ty.width za &&& bitsOf ty.width zb : ℕ) : ℤ) < 2 ^ ty.width.bits := by omega
            have hresEq : res = ((bitsOf ty.width za &&& bitsOf ty.width zb : ℕ) : ℤ) :=
              Int.emod_eq_of_lt (by positivity) hltFull
            rw [hresEq]
            exact ⟨by positivity, le_min (by omega) (by omega)⟩
          cases b with
          | const z =>
            simp only [SymTerm.evalVal, Option.some.injEq] at hvb
            injection hvb with hzeq; subst z
            dsimp only at hrest
            cases hlow : isLowMask ty.width.bits zb with
            | some k =>
              simp only [hlow, Option.some.injEq, Prod.mk.injEq] at hrest
              obtain ⟨rfl, rfl⟩ := hrest
              dsimp only [res] at hfn; rw [eval_and_lowMask hza0 hzaF hlow] at hfn; subst hfn
              have hpk : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
              have hrem0 : 0 ≤ (za % (2 ^ k : ℤ)) := Int.emod_nonneg za hpk.ne'
              have hremLt : (za % (2 ^ k : ℤ)) < (2 ^ k : ℤ) := Int.emod_lt_of_pos za hpk
              have hremLeA : (za % (2 ^ k : ℤ)) ≤ za := by
                have := Int.mul_ediv_add_emod za (2 ^ k : ℤ)
                have := Int.ediv_nonneg hza0 hpk.le
                nlinarith
              exact ⟨_, rfl, hrem0, le_min (le_trans hremLeA hza2) (by omega)⟩
            | none =>
              simp only [hlow] at hrest
              cases hhi : isHighMask ty.width.bits zb with
              | some p =>
                obtain ⟨k, lim⟩ := p
                simp only [hhi] at hrest
                split_ifs at hrest with hlim
                · simp only [Option.some.injEq, Prod.mk.injEq] at hrest
                  obtain ⟨rfl, rfl⟩ := hrest
                  dsimp only [res] at hfn; rw [eval_and_highMask hza0 (lt_of_le_of_lt hza2 hlim) hhi] at hfn; subst hfn
                  have hpk : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
                  exact ⟨_, rfl, mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hpk hza1) hpk.le,
                    mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hpk hza2) hpk.le⟩
                · simp only [Option.some.injEq, Prod.mk.injEq] at hrest
                  obtain ⟨rfl, rfl⟩ := hrest
                  dsimp only [res] at hfn; rw [eval_and_highMask_mod hza0 hzaF hhi] at hfn; subst hfn
                  have hbnd := highMask_mod_bounds (za := za) hhi
                  exact ⟨_, rfl, hbnd.1, hbnd.2⟩
              | none =>
                simp only [hhi, Option.some.injEq, Prod.mk.injEq] at hrest
                obtain ⟨rfl, rfl⟩ := hrest
                subst hfn; exact ⟨res, rfl, hgen.1, hgen.2⟩
          | _ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            subst hfn; exact ⟨res, rfl, hgen.1, hgen.2⟩
        | or =>
          dsimp only at hrest
          simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
          cases b with
          | const z =>
            simp only [SymTerm.evalVal, Option.some.injEq] at hvb; injection hvb with hzeq; subst z
            dsimp only at hrest
            split_ifs at hrest with hdisj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hdisj
            simp only [Option.some.injEq, Prod.mk.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            unfold fullCap at hdisj
            rw [eval_or_disjoint_const hza0 hza2 hzb0 (by omega) hdisj.1] at hfn; subst hfn
            exact ⟨za + zb, rfl, by omega, by omega⟩
          | _ =>
            cases a with
            | const z =>
              simp only [SymTerm.evalVal, Option.some.injEq] at hva; injection hva with hzeq; subst z
              dsimp only at hrest
              split_ifs at hrest with hdisj
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hdisj
              simp only [Option.some.injEq, Prod.mk.injEq] at hrest
              obtain ⟨rfl, rfl⟩ := hrest
              unfold fullCap at hdisj
              have hcomm : bitsOf ty.width za ||| bitsOf ty.width zb = bitsOf ty.width zb ||| bitsOf ty.width za := Nat.or_comm _ _
              rw [hcomm, eval_or_disjoint_const hzb0 hzb2 hza0 (by omega) hdisj.1] at hfn; subst hfn
              exact ⟨zb + za, rfl, by omega, by omega⟩
            | _ => cases hrest
        | _ => cases hrest
      · simp only [hcond, Bool.not_false, ↓reduceIte] at hrest
        split_ifs at hrest with hand
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hand
        obtain ⟨⟨rfl, hla0⟩, hhaC⟩ := hand
        cases b with
        | const zc =>
          dsimp only at hrest
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
          obtain ⟨za, rfl, hza1, hza2⟩ := iha hfa va hva
          simp only [Option.some.injEq] at hvb; subst hvb
          have hza0 : 0 ≤ za := le_trans hla0 hza1
          have hzaC : za < readCap ty := lt_of_le_of_lt hza2 hhaC
          have hzaF : za < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le hzaC (readCap_le_fullCap ty)
          have hra : ty.read za = za := itype_read_of_nonneg_lt_readCap ty hza0 hzaC
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra,
            IBin.eval, bitsOf_read, Option.map_some, Option.some.injEq] at hfn
          cases hlow : isLowMask ty.width.bits zc with
          | some k =>
            simp only [hlow, Option.some.injEq, Prod.mk.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            rw [eval_and_lowMask hza0 hzaF hlow] at hfn; subst hfn
            have hpk : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
            have hrem0 : 0 ≤ (za % (2 ^ k : ℤ)) := Int.emod_nonneg za hpk.ne'
            have hremLt : (za % (2 ^ k : ℤ)) < (2 ^ k : ℤ) := Int.emod_lt_of_pos za hpk
            have hremLeA : (za % (2 ^ k : ℤ)) ≤ za := by
              have := Int.mul_ediv_add_emod za (2 ^ k : ℤ)
              have := Int.ediv_nonneg hza0 hpk.le
              nlinarith
            exact ⟨_, rfl, hrem0, le_min (le_trans hremLeA hza2) (by omega)⟩
          | none =>
            simp only [hlow] at hrest
            cases hhi : isHighMask ty.width.bits zc with
            | some p =>
              obtain ⟨k, lim⟩ := p
              simp only [hhi] at hrest
              split_ifs at hrest with hlim
              · simp only [Option.some.injEq, Prod.mk.injEq] at hrest
                obtain ⟨rfl, rfl⟩ := hrest
                rw [eval_and_highMask hza0 (lt_of_le_of_lt hza2 hlim) hhi] at hfn; subst hfn
                have hpk : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
                exact ⟨_, rfl, mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hpk hza1) hpk.le,
                  mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hpk hza2) hpk.le⟩
              · simp only [Option.some.injEq, Prod.mk.injEq] at hrest
                obtain ⟨rfl, rfl⟩ := hrest
                rw [eval_and_highMask_mod hza0 hzaF hhi] at hfn; subst hfn
                have hbnd := highMask_mod_bounds (za := za) hhi
                exact ⟨_, rfl, hbnd.1, hbnd.2⟩
            | none =>
              simp only [hhi, Option.some.injEq, Prod.mk.injEq] at hrest
              obtain ⟨rfl, rfl⟩ := hrest
              have hba : (bitsOf ty.width za : ℤ) = za := bitsOf_of_nonneg_lt ty.width hza0 hzaF
              have hle1 : bitsOf ty.width za &&& bitsOf ty.width zc ≤ bitsOf ty.width za := Nat.and_le_left
              have hltFull : ((bitsOf ty.width za &&& bitsOf ty.width zc : ℕ) : ℤ) < 2 ^ ty.width.bits := by omega
              rw [Int.emod_eq_of_lt (by positivity) hltFull] at hfn; subst hfn
              exact ⟨_, rfl, by positivity, by omega⟩
        | _ => cases hrest
    | shl ty =>
      cases b with
      | const j =>
        simp only [fastIvl, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨la, ha⟩, hfa, hrest⟩ := h
        split_ifs at hrest with hc1 hc2
        simp only [Option.some.injEq, Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
        obtain ⟨⟨hla0, hj0⟩, hjw⟩ := hc1
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
        obtain ⟨za, rfl, hza1, hza2⟩ := iha hfa va hva
        simp only [Option.some.injEq] at hvb; subst hvb
        have hmin : min j.toNat ty.width.bits = j.toNat := Nat.min_eq_left (by omega)
        have hza0 : 0 ≤ za := le_trans hla0 hza1
        have hpow : (0 : ℤ) < (2 ^ j.toNat : ℤ) := by positivity
        have hle1 : la * (2 ^ j.toNat : ℤ) ≤ za * (2 ^ j.toNat : ℤ) := mul_le_mul_of_nonneg_right hza1 hpow.le
        have hle2 : za * (2 ^ j.toNat : ℤ) ≤ ha * (2 ^ j.toNat : ℤ) := mul_le_mul_of_nonneg_right hza2 hpow.le
        unfold fullCap at hc2
        have hmod : (za * (2 ^ j.toNat : ℤ)) % (2 ^ ty.width.bits : ℤ) = za * (2 ^ j.toNat : ℤ) :=
          Int.emod_eq_of_lt (mul_nonneg hza0 hpow.le) (by linarith)
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hmin, hmod,
          Option.map_some, Option.some.injEq] at hfn
        subst hfn; exact ⟨_, rfl, hle1, hle2⟩
      | _ => simp [fastIvl] at h
    | shr ty =>
      cases b with
      | const j =>
        simp only [fastIvl, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨la, ha⟩, hfa, hrest⟩ := h
        split_ifs at hrest with hc1
        simp only [Option.some.injEq, Prod.mk.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
        obtain ⟨⟨⟨hla0, hhaC⟩, hj0⟩, hjw⟩ := hc1
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
        obtain ⟨za, rfl, hza1, hza2⟩ := iha hfa va hva
        simp only [Option.some.injEq] at hvb; subst hvb
        have hmin : min j.toNat ty.width.bits = j.toNat := Nat.min_eq_left (by omega)
        have hza0 : 0 ≤ za := le_trans hla0 hza1
        have hzaC : za < readCap ty := lt_of_le_of_lt hza2 hhaC
        have hzaF : za < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le hzaC (readCap_le_fullCap ty)
        have hra : ty.read za = za := itype_read_of_nonneg_lt_readCap ty hza0 hzaC
        have hpow : (0 : ℤ) < (2 ^ j.toNat : ℤ) := by positivity
        have hd0 : 0 ≤ za / (2 ^ j.toNat : ℤ) := Int.ediv_nonneg hza0 hpow.le
        have hdLe : za / (2 ^ j.toNat : ℤ) ≤ za := int_ediv_le_self hza0 hpow
        have hmod : (za / (2 ^ j.toNat : ℤ)) % (2 ^ ty.width.bits : ℤ) = za / (2 ^ j.toNat : ℤ) :=
          Int.emod_eq_of_lt hd0 (by omega)
        simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hmin, hra, hmod,
          Option.map_some, Option.some.injEq] at hfn
        subst hfn
        exact ⟨_, rfl, Int.ediv_le_ediv hpow hza1, Int.ediv_le_ediv hpow hza2⟩
      | _ => simp [fastIvl] at h
    | _ => simp [fastIvl] at h
  | app3 f a b c iha ihb ihc =>
    intro lo hi h v hv
    cases f with
    | madLo ty =>
      simp only [fastIvl, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨la, ha⟩, hfa, ⟨lb, hb'⟩, hfb, ⟨lc, hc⟩, hfc, hrest⟩ := h
      split_ifs at hrest with hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at hrest
      obtain ⟨rfl, rfl⟩ := hrest
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hla0, hlb0⟩, hlc0⟩, hcap⟩ := hcond
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, vc, hvc, hfn⟩ := hv
      obtain ⟨za, rfl, hza1, hza2⟩ := iha hfa va hva
      obtain ⟨zb, rfl, hzb1, hzb2⟩ := ihb hfb vb hvb
      obtain ⟨zc, rfl, hzc1, hzc2⟩ := ihc hfc vc hvc
      have hza0 : 0 ≤ za := le_trans hla0 hza1
      have hzb0 : 0 ≤ zb := le_trans hlb0 hzb1
      have hzc0 : 0 ≤ zc := le_trans hlc0 hzc1
      have hm1 : la * lb ≤ za * zb := mul_le_mul hza1 hzb1 hlb0 hza0
      have hm2 : za * zb ≤ ha * hb' := mul_le_mul hza2 hzb2 hzb0 (le_trans hza0 hza2)
      unfold fullCap at hcap
      have hmod : (za * zb + zc) % (2 ^ ty.width.bits : ℤ) = za * zb + zc :=
        Int.emod_eq_of_lt (by nlinarith) (by linarith)
      simp only [Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Fn3.eval, hmod,
        Option.map_some, Option.some.injEq] at hfn
      subst hfn; exact ⟨_, rfl, by omega, by omega⟩
    | selp =>
      simp only [fastIvl] at h
      cases hfb : fastIvl m b with
      | none => simp [hullIvl, hfb] at h
      | some pb =>
        cases hfc : fastIvl m c with
        | none => simp [hullIvl, hfb, hfc] at h
        | some pc =>
          simp only [hullIvl, hfb, hfc, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨vc, _, hbr⟩ := hv
          split_ifs at hbr
          · obtain ⟨zb, rfl, h1, h2⟩ := ihb hfb v hbr
            exact ⟨zb, rfl, le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩
          · obtain ⟨zc, rfl, h1, h2⟩ := ihc hfc v hbr
            exact ⟨zc, rfl, le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩
    | _ => simp [fastIvl] at h

/-! ### `AffForm` Algebra & Soundness -/

private theorem foldlM_aff_shift (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (l : List (SymTerm × ℤ)) (k₁ k₂ : ℤ) :
    l.foldlM (affStep env M0) (k₁ + k₂) = (l.foldlM (affStep env M0) k₁).map (· + k₂) := by
  induction l generalizing k₁ with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨y, c⟩ := p
    simp only [List.foldlM_cons, affStep]
    cases hy : y.evalVal env M0 with
    | none => rfl
    | some vy =>
      cases vy with
      | num _ _ | pair _ _ => rfl
      | int z =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        have hrew : k₁ + k₂ + c * z = (k₁ + c * z) + k₂ := by ring
        rw [hrew]; exact ih (k₁ + c * z)

private theorem foldlM_aff_append (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (l₁ l₂ : List (SymTerm × ℤ)) (k : ℤ) :
    (l₁ ++ l₂).foldlM (affStep env M0) k =
      (l₁.foldlM (affStep env M0) k).bind (l₂.foldlM (affStep env M0)) := by
  induction l₁ generalizing k with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨y, c⟩ := p
    simp only [List.cons_append, List.foldlM_cons, affStep]
    cases hy : y.evalVal env M0 with
    | none => rfl
    | some vy =>
      cases vy with
      | num _ _ | pair _ _ => rfl
      | int z =>
        simp only [Option.bind_eq_bind, Option.bind_some]
        exact ih (k + c * z)

private theorem foldlM_aff_filter_nz (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (l : List (SymTerm × ℤ)) (k z : ℤ)
    (h : l.foldlM (affStep env M0) k = some z) :
    (l.filter fun p => p.2 != 0).foldlM (affStep env M0) k = some z := by
  induction l generalizing k with
  | nil => simpa using h
  | cons p ps ih =>
    obtain ⟨y, c⟩ := p
    simp only [List.foldlM_cons, affStep] at h
    cases hy : y.evalVal env M0 with
    | none => simp [hy] at h
    | some vy =>
      cases vy with
      | num _ _ | pair _ _ => simp [hy] at h
      | int zv =>
        simp only [hy, Option.bind_eq_bind, Option.bind_some] at h
        by_cases hc : c = 0
        · subst hc
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          simp only [zero_mul, add_zero] at h
          exact ih k h
        · have hne : (c != 0) = true := bne_iff_ne.mpr hc
          simp only [List.filter_cons, hne, ↓reduceIte, List.foldlM_cons, affStep, hy,
            Option.bind_eq_bind, Option.bind_some]
          exact ih (k + c * zv) h

private theorem foldlM_aff_set_add (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜)
    (l : List (SymTerm × ℤ)) (i : Nat) (y : SymTerm) (sm zv k z : ℤ)
    (hi : i < l.length) (hyEq : l[i].1 = y) (hyVal : y.evalVal env M0 = some (.int zv))
    (h : l.foldlM (affStep env M0) k = some z) :
    (l.set i (y, l[i].2 + sm)).foldlM (affStep env M0) k = some (z + sm * zv) := by
  induction l generalizing i k with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      obtain ⟨a, c⟩ := p
      simp only [List.getElem_cons_zero] at hyEq; subst hyEq
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.foldlM_cons, affStep, hyVal,
        Option.bind_eq_bind, Option.bind_some] at h ⊢
      have heq : k + (c + sm) * zv = (k + c * zv) + sm * zv := by ring
      rw [heq, foldlM_aff_shift, h]; rfl
    | succ j =>
      obtain ⟨a, c⟩ := p
      simp only [List.getElem_cons_succ] at hyEq
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.foldlM_cons, affStep] at h ⊢
      cases ha : a.evalVal env M0 with
      | none => simp [ha] at h
      | some va =>
        cases va with
        | num _ _ | pair _ _ => simp [ha] at h
        | int u =>
          simp only [ha, Option.bind_eq_bind, Option.bind_some] at h ⊢
          exact ih j (k + c * u) (Nat.lt_of_succ_lt_succ hi) hyEq h

private theorem findIdx?_spec {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Nat), l.findIdx? p = some i → ∃ hi : i < l.length, p l[i] = true := by
  intro l
  induction l with
  | nil => intro i h; simp [List.findIdx?, List.findIdx?.go] at h
  | cons x xs ih =>
    intro i h
    simp only [List.findIdx?_cons] at h
    cases hp : p x with
    | true =>
      simp only [hp, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨Nat.zero_lt_succ _, hp⟩
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      obtain ⟨hjl, hjp⟩ := ih j hj
      exact ⟨Nat.succ_lt_succ hjl, hjp⟩

theorem AffForm.eval_plus {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {A B : AffForm} {za zb : ℤ} (scale : ℤ)
    (ha : A.eval env M0 = some za) (hb : B.eval env M0 = some zb) :
    (AffForm.plus A B scale).eval env M0 = some (za + scale * zb) := by
  unfold AffForm.plus
  unfold AffForm.eval at ha hb ⊢
  obtain ⟨tsA, kA⟩ := A
  obtain ⟨tsB, kB⟩ := B
  dsimp only at ha hb ⊢
  apply foldlM_aff_filter_nz
  have hBsum : ∀ (l : List (SymTerm × ℤ)) (acc : List (SymTerm × ℤ)) (kInit zAcc zB : ℤ),
      acc.foldlM (affStep env M0) kInit = some zAcc →
      l.foldlM (affStep env M0) 0 = some zB →
      (l.foldl (init := acc) fun acc (y, m) =>
        let sm := scale * m
        if sm == 0 then acc
        else match acc.findIdx? (fun p => symTermEq p.1 y) with
          | some i => let old := acc[i]!; acc.set i (y, old.2 + sm)
          | none => acc ++ [(y, sm)]).foldlM (affStep env M0) kInit = some (zAcc + scale * zB) := by
    intro l
    induction l with
    | nil =>
      intro acc kInit zAcc zB hA h0
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h0; subst h0
      simpa using hA
    | cons p ps ih =>
      intro acc kInit zAcc zB hA hB
      obtain ⟨y, m⟩ := p
      simp only [List.foldlM_cons, affStep] at hB
      cases hy : y.evalVal env M0 with
      | none => simp [hy] at hB
      | some vy =>
        cases vy with
        | num _ _ | pair _ _ => simp [hy] at hB
        | int zv =>
          simp only [hy, Option.bind_eq_bind, Option.bind_some, zero_add] at hB
          have hBshift : ps.foldlM (affStep env M0) 0 = some (zB - m * zv) := by
            have hs := foldlM_aff_shift env M0 ps 0 (m * zv)
            rw [zero_add, hB] at hs
            cases hps : ps.foldlM (affStep env M0) 0 with
            | none => simp [hps] at hs
            | some r => simp [hps] at hs; congr 1; omega
          simp only [List.foldl_cons]
          by_cases hsm : scale * m = 0
          · have hsmB : (scale * m == 0) = true := beq_iff_eq.mpr hsm
            simp only [hsmB, ↓reduceIte]
            have hres := ih acc kInit zAcc (zB - m * zv) hA hBshift
            convert hres using 2; linear_combination zv * hsm
          · have hsmB : (scale * m == 0) = false := beq_false_of_ne hsm
            simp only [hsmB, Bool.false_eq_true, ↓reduceIte]
            cases hidx : acc.findIdx? (fun p => symTermEq p.1 y) with
            | none =>
              have hA' : (acc ++ [(y, scale * m)]).foldlM (affStep env M0) kInit = some (zAcc + scale * m * zv) := by
                rw [foldlM_aff_append, hA]; simp [affStep, hy]
              have hres := ih (acc ++ [(y, scale * m)]) kInit (zAcc + scale * m * zv) (zB - m * zv) hA' hBshift
              convert hres using 2; ring
            | some i =>
              obtain ⟨hiLt, hpred⟩ := findIdx?_spec (fun p => symTermEq p.1 y) acc i hidx
              have hyEq : acc[i].1 = y := symTermEq_eq hpred
              have hbang : acc[i]! = acc[i] := getElem!_pos acc i hiLt
              simp only [hidx, hbang]
              have hA' := foldlM_aff_set_add env M0 acc i y (scale * m) zv kInit zAcc hiLt hyEq hy hA
              have hres := ih (acc.set i (y, acc[i].2 + scale * m)) kInit (zAcc + scale * m * zv) (zB - m * zv) hA' hBshift
              convert hres using 2; ring
  have hB0 : tsB.foldlM (affStep env M0) 0 = some (zb - kB) := by
    have hs := foldlM_aff_shift env M0 tsB 0 kB
    rw [zero_add, hb] at hs
    cases h0 : tsB.foldlM (affStep env M0) 0 with
    | none => simp [h0] at hs
    | some r => simp [h0] at hs; congr 1; omega
  have hAshift : tsA.foldlM (affStep env M0) (kA + scale * kB) = some (za + scale * kB) := by
    rw [foldlM_aff_shift, ha]; rfl
  have hFinal := hBsum tsB tsA (kA + scale * kB) (za + scale * kB) (zb - kB) hAshift hB0
  convert hFinal using 2; ring

theorem AffForm.eval_scale {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {A : AffForm} {za : ℤ} (c : ℤ)
    (ha : A.eval env M0 = some za) :
    (A.scale c).eval env M0 = some (c * za) := by
  unfold AffForm.scale
  unfold AffForm.eval at ha ⊢
  by_cases hc : c = 0
  · subst hc; simp
  · have hne : (c == 0) = false := beq_false_of_ne hc
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ts, k⟩ := A
    dsimp only at ha ⊢
    suffices ∀ (l : List (SymTerm × ℤ)) (k0 z0 : ℤ),
        l.foldlM (affStep env M0) k0 = some z0 →
        (l.map fun (y, m) => (y, c * m)).foldlM (affStep env M0) (c * k0) = some (c * z0) from
      this ts k za ha
    intro l
    induction l with
    | nil => intro k0 z0 h; simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
    | cons p ps ih =>
      intro k0 z0 h
      obtain ⟨y, m⟩ := p
      simp only [List.foldlM_cons, affStep] at h
      cases hy : y.evalVal env M0 with
      | none => simp [hy] at h
      | some vy =>
        cases vy with
        | num _ _ | pair _ _ => simp [hy] at h
        | int u =>
          simp only [hy, Option.bind_eq_bind, Option.bind_some] at h
          simp only [List.map_cons, List.foldlM_cons, affStep, hy, Option.bind_eq_bind, Option.bind_some]
          have heq : c * k0 + c * m * u = c * (k0 + m * u) := by ring
          rw [heq]; exact ih (k0 + m * u) z0 h

theorem spanAff_sound {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) {F : AffForm} {lo hi z : ℤ}
    (hsp : spanAff (fastIvl m) F = some (lo, hi)) (hev : F.eval env M0 = some z) :
    lo ≤ z ∧ z ≤ hi := by
  unfold spanAff at hsp
  unfold AffForm.eval at hev
  obtain ⟨ts, k⟩ := F
  dsimp only at hsp hev
  suffices ∀ (l : List (SymTerm × ℤ)) (l0 h0 a0 z0 : ℤ),
      l0 ≤ a0 → a0 ≤ h0 →
      (l.foldlM (init := (l0, h0)) fun (lo, hi) (y, c) => do
        let (yl, yh) ← fastIvl m y
        pure (if 0 ≤ c then (lo + c * yl, hi + c * yh) else (lo + c * yh, hi + c * yl))) = some (lo, hi) →
      l.foldlM (affStep env M0) a0 = some z0 →
      lo ≤ z0 ∧ z0 ≤ hi from
    this ts k k k z (le_refl k) (le_refl k) hsp hev
  intro l
  induction l with
  | nil =>
    intro l0 h0 a0 z0 h1 h2 hsp' hev'
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hsp' hev'
    obtain ⟨rfl, rfl⟩ := hsp'; subst hev'; exact ⟨h1, h2⟩
  | cons p ps ih =>
    intro l0 h0 a0 z0 h1 h2 hsp' hev'
    obtain ⟨y, c⟩ := p
    simp only [List.foldlM_cons, Option.bind_eq_bind, affStep] at hsp' hev'
    cases hfy : fastIvl m y with
    | none => simp [hfy] at hsp'
    | some py =>
      obtain ⟨yl, yh⟩ := py
      simp only [hfy, Option.pure_def, Option.bind_some] at hsp'
      cases hy : y.evalVal env M0 with
      | none => simp [hy] at hev'
      | some vy =>
        cases vy with
        | num _ _ | pair _ _ => simp [hy] at hev'
        | int u =>
          simp only [hy, Option.bind_some] at hev'
          obtain ⟨u', huEq, hu1, hu2⟩ := fastIvl_sound hb hfy (.int u) hy
          injection huEq with huEq; subst huEq
          split_ifs at hsp' with hc
          · exact ih _ _ _ _ (by nlinarith) (by nlinarith) hsp' hev'
          · exact ih _ _ _ _ (by nlinarith) (by nlinarith) hsp' hev'

theorem euclidSplitAff_sound {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) {F Q R : AffForm} {d z : ℤ}
    (hsp : euclidSplitAff (fastIvl m) F d = some (Q, R))
    (hF : F.eval env M0 = some z) :
    0 < d ∧ Q.eval env M0 = some (z / d) ∧ R.eval env M0 = some (z % d) := by
  unfold euclidSplitAff at hsp
  by_cases hd0 : d ≤ 0
  · simp [hd0] at hsp
  simp only [hd0, ↓reduceIte] at hsp
  have hdPos : 0 < d := by omega
  cases hrsp : spanAff (fastIvl m) ((F.1.map fun (y, c) => (y, (c % d))).filter (fun p => p.2 != 0), (F.2 % d)) with
  | none => simp [hrsp] at hsp
  | some pr =>
    obtain ⟨rlo, rhi⟩ := pr
    simp only [hrsp] at hsp
    split_ifs at hsp with hrBnd
    simp only [Option.some.injEq, Prod.mk.injEq] at hsp
    obtain ⟨rfl, rfl⟩ := hsp
    simp only [beq_iff_eq] at hrBnd
    obtain ⟨ts, k⟩ := F
    have hRaw : ∀ (l : List (SymTerm × ℤ)) (k0 z0 : ℤ),
        l.foldlM (affStep env M0) k0 = some z0 →
        ∃ zQ zR : ℤ,
          (l.map fun (y, c) => (y, c / d)).foldlM (affStep env M0) (k0 / d) = some zQ ∧
          (l.map fun (y, c) => (y, c % d)).foldlM (affStep env M0) (k0 % d) = some zR ∧
          z0 = d * zQ + zR := by
      intro l
      induction l with
      | nil =>
        intro k0 z0 h
        simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; subst h
        exact ⟨k0 / d, k0 % d, rfl, rfl, (Int.mul_ediv_add_emod k0 d).symm⟩
      | cons p ps ih =>
        intro k0 z0 h
        obtain ⟨y, c⟩ := p
        simp only [List.foldlM_cons, affStep] at h
        cases hy : y.evalVal env M0 with
        | none => simp [hy] at h
        | some vy =>
          cases vy with
          | num _ _ | pair _ _ => simp [hy] at h
          | int u =>
            simp only [hy, Option.bind_eq_bind, Option.bind_some] at h
            obtain ⟨zQ', zR', hQ', hR', heq'⟩ := ih (k0 + c * u) z0 h
            have hdivC := Int.mul_ediv_add_emod c d
            have hdivK := Int.mul_ediv_add_emod k0 d
            have hdivSum := Int.mul_ediv_add_emod (k0 + c * u) d
            set delta : ℤ := (k0 + c * u) / d - (k0 / d + (c / d) * u)
            have hRdelta : (k0 + c * u) % d - (k0 % d + (c % d) * u) = -(d * delta) := by
              dsimp only [delta]; linear_combination hdivSum - hdivK - u * hdivC
            have hQfin : (ps.map fun (a, m) => (a, m / d)).foldlM (affStep env M0) (k0 / d + (c / d) * u) =
                some (zQ' - delta) := by
              have hs := foldlM_aff_shift env M0 (ps.map fun (a, m) => (a, m / d)) (k0 / d + (c / d) * u) delta
              have hrew : k0 / d + (c / d) * u + delta = (k0 + c * u) / d := by omega
              rw [hrew, hQ'] at hs
              cases hraw : (ps.map fun (a, m) => (a, m / d)).foldlM (affStep env M0) (k0 / d + (c / d) * u) with
              | none => simp [hraw] at hs
              | some q => simp [hraw] at hs; congr 1; omega
            have hRfin : (ps.map fun (a, m) => (a, m % d)).foldlM (affStep env M0) (k0 % d + (c % d) * u) =
                some (zR' + d * delta) := by
              have hs := foldlM_aff_shift env M0 (ps.map fun (a, m) => (a, m % d)) (k0 % d + (c % d) * u) (-(d * delta))
              have hrew : k0 % d + (c % d) * u + -(d * delta) = (k0 + c * u) % d := by linarith
              rw [hrew, hR'] at hs
              cases hraw : (ps.map fun (a, m) => (a, m % d)).foldlM (affStep env M0) (k0 % d + (c % d) * u) with
              | none => simp [hraw] at hs
              | some r => simp [hraw] at hs; congr 1; omega
            refine ⟨zQ' - delta, zR' + d * delta, ?_, ?_, by linear_combination heq'⟩
            · simp only [List.map_cons, List.foldlM_cons, affStep, hy, Option.bind_eq_bind, Option.bind_some]; exact hQfin
            · simp only [List.map_cons, List.foldlM_cons, affStep, hy, Option.bind_eq_bind, Option.bind_some]; exact hRfin
    obtain ⟨zQ, zR, hQraw, hRraw, hzEq⟩ := hRaw ts k z hF
    have hQfilt : AffForm.eval env M0 ((ts.map fun (y, c) => (y, c / d)).filter (fun p => p.2 != 0), k / d) = some zQ :=
      foldlM_aff_filter_nz env M0 _ _ _ hQraw
    have hRfilt : AffForm.eval env M0 ((ts.map fun (y, c) => (y, c % d)).filter (fun p => p.2 != 0), k % d) = some zR :=
      foldlM_aff_filter_nz env M0 _ _ _ hRraw
    obtain ⟨hzRlo, hzRhi⟩ := spanAff_sound hb hrsp hRfilt
    set shift : ℤ := rlo / d
    have hloDiv := Int.mul_ediv_add_emod rlo d
    have hloMod := Int.emod_nonneg rlo hdPos.ne'
    have hhiDiv := Int.mul_ediv_add_emod rhi d
    have hhiMod := Int.emod_lt_of_pos rhi hdPos
    have hRrange : 0 ≤ zR - shift * d ∧ zR - shift * d < d := by
      have h1 : d * shift ≤ rlo := by dsimp only [shift]; linarith
      have h2 : rhi < d * shift + d := by rw [← hrBnd] at hhiDiv; linarith
      constructor <;> nlinarith
    have hQshift : AffForm.eval env M0 ((ts.map fun (y, c) => (y, c / d)).filter (fun p => p.2 != 0), k / d + shift) =
        some (zQ + shift) := by
      unfold AffForm.eval at hQfilt ⊢
      rw [foldlM_aff_shift env M0 _ (k / d) shift, hQfilt]; rfl
    have hRshift : AffForm.eval env M0 ((ts.map fun (y, c) => (y, c % d)).filter (fun p => p.2 != 0), k % d - shift * d) =
        some (zR - shift * d) := by
      unfold AffForm.eval at hRfilt ⊢
      have heqSub : k % d - shift * d = k % d + -(shift * d) := by ring
      rw [heqSub, foldlM_aff_shift env M0 _ (k % d) (-(shift * d)), hRfilt]
      simp [sub_eq_add_neg]
    have hzEq' : z = d * (zQ + shift) + (zR - shift * d) := by linear_combination hzEq
    have hDivEq : z / d = zQ + shift := by
      rw [hzEq', Int.mul_comm d (zQ + shift), Int.mul_add_ediv_right _ _ hdPos.ne',
          Int.ediv_eq_zero_of_lt hRrange.1 hRrange.2, add_zero]
    have hModEq : z % d = zR - shift * d := by
      rw [hzEq', Int.mul_comm d (zQ + shift), Int.mul_add_emod_self_right,
          Int.emod_eq_of_lt hRrange.1 hRrange.2]
    exact ⟨hdPos, hDivEq.symm ▸ hQshift, hModEq.symm ▸ hRshift⟩

theorem cmpByIntervals_sound {cmp : Cmp} {alo ahi blo bhi za zb : ℤ} {r : Bool}
    (h : cmpByIntervals cmp alo ahi blo bhi = some r)
    (ha : alo ≤ za ∧ za ≤ ahi) (hb : blo ≤ zb ∧ zb ≤ bhi) :
    cmp.eval za zb = r := by
  unfold cmpByIntervals at h
  dsimp only at h
  cases cmp <;> simp only [Cmp.eval] at h ⊢
  all_goals try split_ifs at h
  all_goals simp only [Option.some.injEq, reduceCtorEq] at h; subst h
  all_goals simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at *
  all_goals first | rfl | omega | (apply decide_eq_true; omega) | (apply decide_eq_false; omega)

theorem cmpByDiff_sound {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    {cmp : Cmp} {fa fb : AffForm} {za zb : ℤ} {r : Bool}
    (h : cmpByDiff (fastIvl m) facts cmp fa fb = some r)
    (hfa : fa.eval env M0 = some za) (hfb : fb.eval env M0 = some zb) :
    cmp.eval za zb = r := by
  unfold cmpByDiff at h
  dsimp only at h
  have hD : (AffForm.plus fa fb (-1)).eval env M0 = some (za - zb) := by
    have := AffForm.eval_plus (-1) hfa hfb
    simpa [sub_eq_add_neg] using this
  split_ifs at h with hzero
  · simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hzero
    obtain ⟨⟨hcmp, hts⟩, hk0⟩ := hzero
    have hDeq : (AffForm.plus fa fb (-1)).eval env M0 = some 0 := by
      unfold AffForm.eval; rw [hts, hk0]; rfl
    rw [hD, Option.some.injEq] at hDeq
    have hEq : za = zb := by omega
    subst hEq
    rcases hcmp with rfl | rfl <;> simp [Cmp.eval]
  · cases hsp : spanAff (fastIvl m) (AffForm.plus fa fb (-1)) with
    | none => simp [hsp] at h
    | some p0 =>
      obtain ⟨lo0, hi0⟩ := p0
      simp only [hsp] at h
      have h0 : lo0 ≤ za - zb ∧ za - zb ≤ hi0 := spanAff_sound hb hsp hD
      set D := AffForm.plus fa fb (-1)
      let step (st : ℤ × ℤ × AffForm × AffForm) (E : AffForm) : ℤ × ℤ × AffForm × AffForm :=
        let (lo, hi, dUp, dDn) := st
        let hi1 := match (spanAff (fastIvl m) (AffForm.plus D E 1)).map (·.2) with
          | some h => min hi h | none => hi
        let lo1 := match (spanAff (fastIvl m) (AffForm.plus D E (-1))).map (·.1) with
          | some l => max lo l | none => lo
        let su := cancelScale dUp E true
        let (hi2, dUp') :=
          if 0 < su then
            let du := AffForm.plus dUp E su
            let h' := match (spanAff (fastIvl m) du).map (·.2) with | some h => min hi1 h | none => hi1
            (h', du)
          else (hi1, dUp)
        let sd := cancelScale dDn E false
        let (lo2, dDn') :=
          if 0 < sd then
            let dd := AffForm.plus dDn E (-sd)
            let l' := match (spanAff (fastIvl m) dd).map (·.1) with | some l => max lo1 l | none => lo1
            (l', dd)
          else (lo1, dDn)
        (lo2, hi2, dUp', dDn')
      have hInv : ∀ (fs : List AffForm) (st : ℤ × ℤ × AffForm × AffForm),
          (∀ E ∈ fs, ∃ zE, E.eval env M0 = some zE ∧ 0 ≤ zE) →
          (st.1 ≤ za - zb ∧ za - zb ≤ st.2.1 ∧
            (∃ zUp, st.2.2.1.eval env M0 = some zUp ∧ za - zb ≤ zUp) ∧
            (∃ zDn, st.2.2.2.eval env M0 = some zDn ∧ zDn ≤ za - zb)) →
          let res := fs.foldl step st
          res.1 ≤ za - zb ∧ za - zb ≤ res.2.1 ∧
            (∃ zUp, res.2.2.1.eval env M0 = some zUp ∧ za - zb ≤ zUp) ∧
            (∃ zDn, res.2.2.2.eval env M0 = some zDn ∧ zDn ≤ za - zb) := by
        intro fs
        induction fs with
        | nil => intro st _ hp; exact hp
        | cons E es ih =>
          intro st hEfs hp
          obtain ⟨lo, hi, dUp, dDn⟩ := st
          obtain ⟨hlo, hhi, ⟨zUp, hzUp, hleUp⟩, ⟨zDn, hzDn, hleDn⟩⟩ := hp
          obtain ⟨zE, hzE, hzE0⟩ := hEfs E (List.mem_cons_self ..)
          simp only [List.foldl_cons]
          apply ih _ (fun E' hE' => hEfs E' (List.mem_cons_of_mem _ hE'))
          dsimp only [step]
          have hhi1 : za - zb ≤ match (spanAff (fastIvl m) (AffForm.plus D E 1)).map (·.2) with
              | some h => min hi h | none => hi := by
            cases hs : spanAff (fastIvl m) (AffForm.plus D E 1) with
            | none => exact hhi
            | some q =>
              simp only [Option.map_some]
              have hEv := AffForm.eval_plus 1 hD hzE
              have hB := spanAff_sound hb hs hEv
              exact le_min hhi (by omega)
          have hlo1 : (match (spanAff (fastIvl m) (AffForm.plus D E (-1))).map (·.1) with
              | some l => max lo l | none => lo) ≤ za - zb := by
            cases hs : spanAff (fastIvl m) (AffForm.plus D E (-1)) with
            | none => exact hlo
            | some q =>
              simp only [Option.map_some]
              have hEv := AffForm.eval_plus (-1) hD hzE
              have hB := spanAff_sound hb hs hEv
              exact max_le hlo (by omega)
          set hi1 := match (spanAff (fastIvl m) (AffForm.plus D E 1)).map (·.2) with | some h => min hi h | none => hi
          set lo1 := match (spanAff (fastIvl m) (AffForm.plus D E (-1))).map (·.1) with | some l => max lo l | none => lo
          set su := cancelScale dUp E true
          set sd := cancelScale dDn E false
          have hUpStep :
              let p := if 0 < su then
                let du := AffForm.plus dUp E su
                (match (spanAff (fastIvl m) du).map (·.2) with | some h => min hi1 h | none => hi1, du)
                else (hi1, dUp)
              za - zb ≤ p.1 ∧ ∃ zUp', p.2.eval env M0 = some zUp' ∧ za - zb ≤ zUp' := by
            dsimp only
            split_ifs with hsu
            · have hEv := AffForm.eval_plus su hzUp hzE
              have hle' : za - zb ≤ zUp + su * zE := by nlinarith
              refine ⟨?_, zUp + su * zE, hEv, hle'⟩
              dsimp only
              cases hs : spanAff (fastIvl m) (AffForm.plus dUp E su) with
              | none => exact hhi1
              | some q =>
                simp only [Option.map_some]
                have hB := spanAff_sound hb hs hEv
                exact le_min hhi1 (le_trans hle' hB.2)
            · exact ⟨hhi1, zUp, hzUp, hleUp⟩
          have hDnStep :
              let p := if 0 < sd then
                let dd := AffForm.plus dDn E (-sd)
                (match (spanAff (fastIvl m) dd).map (·.1) with | some l => max lo1 l | none => lo1, dd)
                else (lo1, dDn)
              p.1 ≤ za - zb ∧ ∃ zDn', p.2.eval env M0 = some zDn' ∧ zDn' ≤ za - zb := by
            dsimp only
            split_ifs with hsd
            · have hEv := AffForm.eval_plus (-sd) hzDn hzE
              have hle' : zDn + (-sd) * zE ≤ za - zb := by nlinarith
              refine ⟨?_, zDn + (-sd) * zE, hEv, hle'⟩
              dsimp only
              cases hs : spanAff (fastIvl m) (AffForm.plus dDn E (-sd)) with
              | none => exact hlo1
              | some q =>
                simp only [Option.map_some]
                have hB := spanAff_sound hb hs hEv
                exact max_le hlo1 (le_trans hB.1 hle')
            · exact ⟨hlo1, zDn, hzDn, hleDn⟩
          exact ⟨hDnStep.1, hUpStep.1, hUpStep.2, hDnStep.2⟩
      have hff : ∀ E ∈ facts ++ facts, ∃ zE, E.eval env M0 = some zE ∧ 0 ≤ zE := by
        intro E hE
        rcases List.mem_append.mp hE with h1 | h2 <;> exact hfs E (by assumption)
      have hFin := hInv (facts ++ facts) (lo0, hi0, D, D) hff
        ⟨h0.1, h0.2, ⟨za - zb, hD, le_refl _⟩, ⟨za - zb, hD, le_refl _⟩⟩
      have hCmp0 := cmpByIntervals_sound h ⟨hFin.1, hFin.2.1⟩ ⟨le_refl 0, le_refl 0⟩
      cases cmp <;> simp only [Cmp.eval] at hCmp0 ⊢ <;>
        first | exact hCmp0 | (simpa [sub_lt_zero, sub_nonpos, sub_pos, sub_nonneg, sub_eq_zero] using hCmp0)

/-! ### `evalAffGo` & `evalCondAff` Soundness -/

private theorem meetIvl_sound {iv1 iv2 : Option (ℤ × ℤ)} {lo hi z : ℤ}
    (h : meetIvl iv1 iv2 = some (lo, hi))
    (h1 : ∀ l h', iv1 = some (l, h') → l ≤ z ∧ z ≤ h')
    (h2 : ∀ l h', iv2 = some (l, h') → l ≤ z ∧ z ≤ h') :
    lo ≤ z ∧ z ≤ hi := by
  cases iv1 with
  | none => cases iv2 with
    | none => simp [meetIvl] at h
    | some p2 =>
      obtain ⟨l2, h2'⟩ := p2
      simp only [meetIvl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact h2 _ _ rfl
  | some p1 => cases iv2 with
    | none =>
      obtain ⟨l1, h1'⟩ := p1
      simp only [meetIvl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact h1 _ _ rfl
    | some p2 =>
      obtain ⟨l1, h1'⟩ := p1; obtain ⟨l2, h2'⟩ := p2
      simp only [meetIvl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have a := h1 _ _ rfl; have b := h2 _ _ rfl
      exact ⟨max_le a.1 b.1, le_min a.2 b.2⟩

private theorem eval_atom_self {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : t.evalVal env M0 = some (.int z)) :
    AffForm.eval env M0 ([(t, 1)], 0) = some z := by
  simp [AffForm.eval, affStep, h]

theorem spanAffFacts_sound {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    {F : AffForm} {lo hi z : ℤ}
    (hsp : spanAffFacts (fastIvl m) facts F = some (lo, hi))
    (hev : F.eval env M0 = some z) :
    lo ≤ z ∧ z ≤ hi := by
  unfold spanAffFacts at hsp
  cases h0 : spanAff (fastIvl m) F with
  | none => simp [h0] at hsp
  | some p0 =>
    obtain ⟨lo0, hi0⟩ := p0
    simp only [h0, Option.some.injEq] at hsp
    have hBase := spanAff_sound hb h0 hev
    have hFold : ∀ (fs : List AffForm) (l h : ℤ),
        (∀ E ∈ fs, ∃ zE, E.eval env M0 = some zE ∧ 0 ≤ zE) →
        l ≤ z ∧ z ≤ h →
        let res := fs.foldl (init := (l, h)) fun (lo, hi) E =>
          let lo' := match (spanAff (fastIvl m) (AffForm.plus F E (-1))).map (·.1) with | some l => max lo l | none => lo
          let hi' := match (spanAff (fastIvl m) (AffForm.plus F E 1)).map (·.2) with | some h => min hi h | none => hi
          (lo', hi')
        res.1 ≤ z ∧ z ≤ res.2 := by
      intro fs
      induction fs with
      | nil => intro l h _ hp; exact hp
      | cons E es ih =>
        intro l h hEfs hp
        obtain ⟨zE, hzE, hzE0⟩ := hEfs E (List.mem_cons_self ..)
        simp only [List.foldl_cons]
        apply ih _ _ (fun E' hE' => hEfs E' (List.mem_cons_of_mem _ hE'))
        constructor
        · cases hs : spanAff (fastIvl m) (AffForm.plus F E (-1)) with
          | none => exact hp.1
          | some q =>
            simp only [Option.map_some]
            have hEv := AffForm.eval_plus (-1) hev hzE
            have hB := spanAff_sound hb hs hEv
            exact max_le hp.1 (by omega)
        · cases hs : spanAff (fastIvl m) (AffForm.plus F E 1) with
          | none => exact hp.2
          | some q =>
            simp only [Option.map_some]
            have hEv := AffForm.eval_plus 1 hev hzE
            have hB := spanAff_sound hb hs hEv
            exact le_min hp.2 (by omega)
    have hRes := hFold facts lo0 hi0 hfs hBase
    rw [hsp] at hRes
    exact hRes

theorem atomIvlOfFacts_sound {facts : List AffForm} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hfs : AffFactsHold facts env M0) {t : SymTerm} {lo hi : ℤ} {v : Val 𝕜}
    (h : atomIvlOfFacts facts t = some (lo, hi)) (hv : t.evalVal env M0 = some v) :
    ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi := by
  unfold atomIvlOfFacts at h
  have hFold : ∀ (fs : List AffForm) (st : Option ℤ × Option ℤ),
      (∀ F ∈ fs, ∃ zE, F.eval env M0 = some zE ∧ 0 ≤ zE) →
      (∀ l, st.1 = some l → ∃ z : ℤ, v = .int z ∧ l ≤ z) →
      (∀ u, st.2 = some u → ∃ z : ℤ, v = .int z ∧ z ≤ u) →
      let res := fs.foldl (init := st) fun (lo?, hi?) F =>
        match F with
        | ([(y, c)], k) =>
          if symTermEq y t then
            if c == 1 then (match lo? with | some l => some (max l (-k)) | none => some (-k), hi?)
            else if c == -1 then (lo?, match hi? with | some h => some (min h k) | none => some k)
            else (lo?, hi?)
          else (lo?, hi?)
        | _ => (lo?, hi?)
      (∀ l, res.1 = some l → ∃ z : ℤ, v = .int z ∧ l ≤ z) ∧
      (∀ u, res.2 = some u → ∃ z : ℤ, v = .int z ∧ z ≤ u) := by
    intro fs
    induction fs with
    | nil => intro st _ hL hU; exact ⟨hL, hU⟩
    | cons F rest ih =>
      intro st hFs hL hU
      obtain ⟨lo?, hi?⟩ := st
      simp only [List.foldl_cons]
      apply ih _ (fun E hE => hFs E (List.mem_cons_of_mem _ hE))
      · rcases F with ⟨ts, k⟩
        rcases ts with _ | ⟨⟨y, c⟩, tail⟩
        · exact hL
        · rcases tail with _ | _
          · dsimp only
            split_ifs with hy hc1 hc2
            · have hyEq : y = t := symTermEq_eq hy; subst hyEq
              have hcEq : c = 1 := beq_iff_eq.mp hc1; subst hcEq
              obtain ⟨zE, hzE, hzE0⟩ := hFs ([(y, 1)], k) (List.mem_cons_self ..)
              simp only [AffForm.eval, List.foldlM_cons, List.foldlM_nil, affStep, hv,
                Option.bind_eq_bind] at hzE
              cases v with
              | int z =>
                simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hzE
                intro l hl
                cases lo? with
                | none =>
                  simp only [Option.some.injEq] at hl; subst hl
                  exact ⟨z, rfl, by omega⟩
                | some l0 =>
                  simp only [Option.some.injEq] at hl; subst hl
                  obtain ⟨z0, hz0, hl0⟩ := hL l0 rfl
                  injection hz0 with hz0; subst hz0
                  exact ⟨z, rfl, max_le hl0 (by omega)⟩
              | num _ _ | pair _ _ => simp at hzE
            · exact hL
            · exact hL
            · exact hL
          · exact hL
      · rcases F with ⟨ts, k⟩
        rcases ts with _ | ⟨⟨y, c⟩, tail⟩
        · exact hU
        · rcases tail with _ | _
          · dsimp only
            split_ifs with hy hc1 hc2
            · exact hU
            · have hyEq : y = t := symTermEq_eq hy; subst hyEq
              have hcEq : c = -1 := beq_iff_eq.mp hc2; subst hcEq
              obtain ⟨zE, hzE, hzE0⟩ := hFs ([(y, -1)], k) (List.mem_cons_self ..)
              simp only [AffForm.eval, List.foldlM_cons, List.foldlM_nil, affStep, hv,
                Option.bind_eq_bind] at hzE
              cases v with
              | int z =>
                simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hzE
                intro u hu
                cases hi? with
                | none =>
                  simp only [Option.some.injEq] at hu; subst hu
                  exact ⟨z, rfl, by omega⟩
                | some u0 =>
                  simp only [Option.some.injEq] at hu; subst hu
                  obtain ⟨z0, hz0, hu0⟩ := hU u0 rfl
                  injection hz0 with hz0; subst hz0
                  exact ⟨z, rfl, le_min hu0 (by omega)⟩
              | num _ _ | pair _ _ => simp at hzE
            · exact hU
            · exact hU
          · exact hU
  have ⟨hL, hU⟩ := hFold facts (none, none) hfs (fun _ h => by cases h) (fun _ h => by cases h)
  dsimp only at h
  cases h1 : (facts.foldl (init := (none, none)) fun (lo?, hi?) F =>
      match F with
      | ([(y, c)], k) =>
        if symTermEq y t then
          if c == 1 then (match lo? with | some l => some (max l (-k)) | none => some (-k), hi?)
          else if c == -1 then (lo?, match hi? with | some h => some (min h k) | none => some k)
          else (lo?, hi?)
        else (lo?, hi?)
      | _ => (lo?, hi?)) with
  | mk lo? hi? =>
    rw [h1] at h hL hU
    cases lo? with
    | none => simp at h
    | some l =>
      cases hi? with
      | none => simp at h
      | some u =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨z1, hv1, hl1⟩ := hL l rfl
        obtain ⟨z2, hv2, hu2⟩ := hU u rfl
        rw [hv1] at hv2; injection hv2 with hzEq; subst hzEq
        exact ⟨z1, hv1, hl1, hu2⟩

theorem tightenIvl_sound {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    {ivl : Option (ℤ × ℤ)} {F : AffForm} {lo hi z : ℤ}
    (hivl : ∀ l h', ivl = some (l, h') → l ≤ z ∧ z ≤ h')
    (hsp : tightenIvl (fastIvl m) facts ivl F = some (lo, hi))
    (hev : F.eval env M0 = some z) :
    lo ≤ z ∧ z ≤ hi := by
  unfold tightenIvl at hsp
  cases h0 : meetIvl ivl (spanAff (fastIvl m) F) with
  | none => simp [h0] at hsp
  | some p0 =>
    obtain ⟨lo0, hi0⟩ := p0
    simp only [h0, Option.some.injEq] at hsp
    have hBase := meetIvl_sound h0 hivl (fun l h' hs => spanAff_sound hb hs hev)
    have hFold : ∀ (fs : List AffForm) (l h : ℤ),
        (∀ E ∈ fs, ∃ zE, E.eval env M0 = some zE ∧ 0 ≤ zE) →
        l ≤ z ∧ z ≤ h →
        let res := fs.foldl (init := (l, h)) fun (lo, hi) E =>
          let lo' := match (spanAff (fastIvl m) (AffForm.plus F E (-1))).map (·.1) with | some l => max lo l | none => lo
          let hi' := match (spanAff (fastIvl m) (AffForm.plus F E 1)).map (·.2) with | some h => min hi h | none => hi
          (lo', hi')
        res.1 ≤ z ∧ z ≤ res.2 := by
      intro fs
      induction fs with
      | nil => intro l h _ hp; exact hp
      | cons E es ih =>
        intro l h hEfs hp
        obtain ⟨zE, hzE, hzE0⟩ := hEfs E (List.mem_cons_self ..)
        simp only [List.foldl_cons]
        apply ih _ _ (fun E' hE' => hEfs E' (List.mem_cons_of_mem _ hE'))
        constructor
        · cases hs : spanAff (fastIvl m) (AffForm.plus F E (-1)) with
          | none => exact hp.1
          | some q =>
            simp only [Option.map_some]
            have hEv := AffForm.eval_plus (-1) hev hzE
            have hB := spanAff_sound hb hs hEv
            exact max_le hp.1 (by omega)
        · cases hs : spanAff (fastIvl m) (AffForm.plus F E 1) with
          | none => exact hp.2
          | some q =>
            simp only [Option.map_some]
            have hEv := AffForm.eval_plus 1 hev hzE
            have hB := spanAff_sound hb hs hEv
            exact le_min hp.2 (by omega)
    have hRes := hFold facts lo0 hi0 hfs hBase
    rw [hsp] at hRes
    exact hRes

private theorem evalAffAndConst_sound {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    {ty : ITy} {a : SymTerm} {ivA : Option (ℤ × ℤ)} {fA : AffForm} {zc : ℤ}
    {v : Val 𝕜} (hv : (SymTerm.app2 (.ibin .and ty) a (.const zc)).evalVal env M0 = some v)
    (hAok : ∀ va, a.evalVal env M0 = some va →
      (∀ lo hi, ivA = some (lo, hi) → ∃ z : ℤ, va = .int z ∧ lo ≤ z ∧ z ≤ hi) ∧
      (∀ z : ℤ, va = .int z → fA.eval env M0 = some z)) :
    let res := evalAffAndConst m facts ty a ivA fA zc
      (fastIvl m (.app2 (.ibin .and ty) a (.const zc)), ([(.app2 (.ibin .and ty) a (.const zc), 1)], 0))
    (∀ lo hi, res.1 = some (lo, hi) → ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi) ∧
    (∀ z : ℤ, v = .int z → res.2.eval env M0 = some z) := by
  have hfb :
      (∀ lo hi, fastIvl m (.app2 (.ibin .and ty) a (.const zc)) = some (lo, hi) →
        ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi) ∧
      (∀ z : ℤ, v = .int z →
        AffForm.eval env M0 ([(.app2 (.ibin .and ty) a (.const zc), 1)], 0) = some z) :=
    ⟨fun lo hi h => fastIvl_sound hb h v hv, fun z hz => eval_atom_self (hz ▸ hv)⟩
  have htighten : ∀ (zv : ℤ) (hvz : v = .int zv) (ivl : Option (ℤ × ℤ)) (F : AffForm),
      (∀ lo hi, ivl = some (lo, hi) → lo ≤ zv ∧ zv ≤ hi) →
      F.eval env M0 = some zv →
      (∀ lo hi, tightenIvl (fastIvl m) facts ivl F = some (lo, hi) →
        ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi) ∧
      (∀ z : ℤ, v = .int z → F.eval env M0 = some z) := by
    intro zv hvz ivl F hivl hF
    refine ⟨fun lo hi hm => ?_, fun z hz => by rw [hvz] at hz; injection hz with hEq; subst hEq; exact hF⟩
    have ⟨h1, h2⟩ := tightenIvl_sound hb hfs hivl hm hF
    exact ⟨zv, hvz, h1, h2⟩
  dsimp only [evalAffAndConst]
  cases ivA with
  | none => exact hfb
  | some pa =>
    obtain ⟨la, ha⟩ := pa
    dsimp only
    split_ifs with hcapA
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcapA
      obtain ⟨hla0, hhaC⟩ := hcapA
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
      obtain ⟨hIvA, hFA0⟩ := hAok va hva
      obtain ⟨za, rfl, hza1, hza2⟩ := hIvA la ha rfl
      have hFA := hFA0 za rfl
      simp only [Option.some.injEq] at hvb; subst hvb
      have hza0 : 0 ≤ za := le_trans hla0 hza1
      have hzaC : za < readCap ty := lt_of_le_of_lt hza2 hhaC
      have hzaF : za < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le hzaC (readCap_le_fullCap ty)
      have hra : ty.read za = za := itype_read_of_nonneg_lt_readCap ty hza0 hzaC
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra,
        IBin.eval, bitsOf_read, Option.map_some, Option.some.injEq] at hfn
      cases hlow : isLowMask ty.width.bits zc with
      | some k =>
        dsimp only
        rw [eval_and_lowMask hza0 hzaF hlow] at hfn; subst hfn
        have hpk : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
        by_cases hlt : ha < (2 ^ k : ℤ)
        · simp only [hlt, ↓reduceIte]
          have hmod : za % (2 ^ k : ℤ) = za := Int.emod_eq_of_lt hza0 (lt_of_le_of_lt hza2 hlt)
          exact htighten za (by rw [hmod]) (some (la, ha)) fA (fun l h' h => by cases h; exact ⟨hza1, hza2⟩) hFA
        · simp only [hlt, ↓reduceIte]
          have hIvl : ∀ l h', (some (0, min ha ((2 ^ k : ℤ) - 1)) : Option (ℤ × ℤ)) = some (l, h') →
              l ≤ (za % (2 ^ k : ℤ)) ∧ (za % (2 ^ k : ℤ)) ≤ h' := by
            intro l h' h; simp at h; obtain ⟨rfl, rfl⟩ := h
            have hr0 := Int.emod_nonneg za hpk.ne'
            have hrLt := Int.emod_lt_of_pos za hpk
            have hrLeA : (za % (2 ^ k : ℤ)) ≤ za := by
              have := Int.mul_ediv_add_emod za (2 ^ k : ℤ); have := Int.ediv_nonneg hza0 hpk.le; nlinarith
            exact ⟨hr0, le_min (le_trans hrLeA hza2) (by omega)⟩
          cases hsp : euclidSplitAff (fastIvl m) fA (2 ^ k : ℤ) with
          | some qr =>
            obtain ⟨_, _, hR⟩ := euclidSplitAff_sound hb hsp hFA
            exact htighten _ rfl _ _ hIvl hR
          | none =>
            split_ifs with hdk
            · have hdivRd : ty.read (2 ^ k : ℤ) = (2 ^ k : ℤ) := itype_read_of_nonneg_lt_readCap ty hpk.le hdk
              have hnotbad : ¬((2 ^ k : ℤ) = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ (2 ^ k : ℤ) = -1)) := by omega
              have hq0 : 0 ≤ (za / (2 ^ k : ℤ)) := Int.ediv_nonneg hza0 hpk.le
              have hqLe : (za / (2 ^ k : ℤ)) ≤ za := int_ediv_le_self hza0 hpk
              have hqMod : (za / (2 ^ k : ℤ)) % (2 ^ ty.width.bits : ℤ) = (za / (2 ^ k : ℤ)) :=
                Int.emod_eq_of_lt hq0 (by omega)
              have hqEval : (SymTerm.app2 (.ibin .div ty) a (.const (2 ^ k : ℤ))).evalVal env M0 =
                  some (.int ((za / (2 ^ k : ℤ)))) := by
                simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
                  Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra, hdivRd, IBin.eval, hnotbad,
                  Int.tdiv_eq_ediv_of_nonneg hza0, hqMod, Option.map_some]
              have hQaff : AffForm.eval env M0 ([(.app2 (.ibin .div ty) a (.const (2 ^ k : ℤ)), (2 ^ k : ℤ))], 0) =
                  some ((2 ^ k : ℤ) * (za / (2 ^ k : ℤ))) := by
                simp [AffForm.eval, affStep, hqEval]
              have hSub := AffForm.eval_plus (-1) hFA hQaff
              have hEq2 : za + (-1) * ((2 ^ k : ℤ) * (za / (2 ^ k : ℤ))) = (za % (2 ^ k : ℤ)) := by
                have := Int.mul_ediv_add_emod za (2 ^ k : ℤ); omega
              rw [hEq2] at hSub
              exact htighten _ rfl _ _ hIvl hSub
            · exact ⟨fun l h' h => ⟨_, rfl, (hIvl l h' h).1, (hIvl l h' h).2⟩, hfb.2⟩
      | none =>
        dsimp only
        cases hhi : isHighMask ty.width.bits zc with
        | some p =>
          obtain ⟨k, lim⟩ := p
          by_cases hlim : ha < lim
          · simp only [hlim, ↓reduceIte]
            rw [eval_and_highMask hza0 (lt_of_le_of_lt hza2 hlim) hhi] at hfn; subst hfn
            have hpk : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
            have hIvl : ∀ l h', (some ((la / (2 ^ k : ℤ)) * (2 ^ k : ℤ), (ha / (2 ^ k : ℤ)) * (2 ^ k : ℤ)) : Option (ℤ × ℤ)) = some (l, h') →
                l ≤ (za / (2 ^ k : ℤ)) * (2 ^ k : ℤ) ∧ (za / (2 ^ k : ℤ)) * (2 ^ k : ℤ) ≤ h' := by
              intro l h' h; simp at h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hpk hza1) hpk.le,
                     mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hpk hza2) hpk.le⟩
            cases hsp : euclidSplitAff (fastIvl m) fA (2 ^ k : ℤ) with
            | some qr =>
              obtain ⟨_, hQ, _⟩ := euclidSplitAff_sound hb hsp hFA
              have hQs : (qr.1.scale (2 ^ k : ℤ)).eval env M0 = some ((za / (2 ^ k : ℤ)) * (2 ^ k : ℤ)) := by
                have := AffForm.eval_scale (2 ^ k : ℤ) hQ; simpa [mul_comm] using this
              exact htighten _ rfl _ _ hIvl hQs
            | none =>
              split_ifs with hdk
              · refine ⟨fun l h' h => ⟨_, rfl, (hIvl l h' h).1, (hIvl l h' h).2⟩, fun z' hz' => ?_⟩
                injection hz' with hEq; subst hEq
                have hdivRd : ty.read (2 ^ k : ℤ) = (2 ^ k : ℤ) := itype_read_of_nonneg_lt_readCap ty hpk.le hdk
                have hnotbad : ¬((2 ^ k : ℤ) = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ (2 ^ k : ℤ) = -1)) := by omega
                have hq0 : 0 ≤ (za / (2 ^ k : ℤ)) := Int.ediv_nonneg hza0 hpk.le
                have hqLe : (za / (2 ^ k : ℤ)) ≤ za := int_ediv_le_self hza0 hpk
                have hqMod : (za / (2 ^ k : ℤ)) % (2 ^ ty.width.bits : ℤ) = (za / (2 ^ k : ℤ)) :=
                  Int.emod_eq_of_lt hq0 (by omega)
                have hqEval : (SymTerm.app2 (.ibin .div ty) a (.const (2 ^ k : ℤ))).evalVal env M0 =
                    some (.int ((za / (2 ^ k : ℤ)))) := by
                  simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
                    Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra, hdivRd, IBin.eval, hnotbad,
                    Int.tdiv_eq_ediv_of_nonneg hza0, hqMod, Option.map_some]
                simp [AffForm.eval, affStep, hqEval, mul_comm]
              · exact ⟨fun l h' h => ⟨_, rfl, (hIvl l h' h).1, (hIvl l h' h).2⟩, hfb.2⟩
          · simp only [hlim, ↓reduceIte]
            rw [eval_and_highMask_mod hza0 hzaF hhi] at hfn; subst hfn
            have hbnd := highMask_mod_bounds (za := za) hhi
            have hIvlMod : ∀ l h', (some (0, lim - (2 ^ k : ℤ)) : Option (ℤ × ℤ)) = some (l, h') →
                l ≤ ((za % lim) / (2 ^ k : ℤ)) * (2 ^ k : ℤ) ∧
                ((za % lim) / (2 ^ k : ℤ)) * (2 ^ k : ℤ) ≤ h' := by
              intro l h' h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact hbnd
            cases hsp1 : euclidSplitAff (fastIvl m) fA lim with
            | none => exact ⟨fun l h' h => ⟨_, rfl, (hIvlMod l h' h).1, (hIvlMod l h' h).2⟩, hfb.2⟩
            | some qr1 =>
              dsimp only
              obtain ⟨_, _, hRn⟩ := euclidSplitAff_sound hb hsp1 hFA
              cases hsp2 : euclidSplitAff (fastIvl m) qr1.2 (2 ^ k : ℤ) with
              | none => dsimp only; exact ⟨fun l h' h => ⟨_, rfl, (hIvlMod l h' h).1, (hIvlMod l h' h).2⟩, hfb.2⟩
              | some qr2 =>
                dsimp only
                obtain ⟨_, hQ2, _⟩ := euclidSplitAff_sound hb hsp2 hRn
                have hQs : (qr2.1.scale (2 ^ k : ℤ)).eval env M0 =
                    some (((za % lim) / (2 ^ k : ℤ)) * (2 ^ k : ℤ)) := by
                  have := AffForm.eval_scale (2 ^ k : ℤ) hQ2; simpa [mul_comm] using this
                exact htighten _ rfl _ _ hIvlMod hQs
        | none =>
          have hba : (bitsOf ty.width za : ℤ) = za := bitsOf_of_nonneg_lt ty.width hza0 hzaF
          have hle1 : bitsOf ty.width za &&& bitsOf ty.width zc ≤ bitsOf ty.width za := Nat.and_le_left
          have hltFull : ((bitsOf ty.width za &&& bitsOf ty.width zc : ℕ) : ℤ) < 2 ^ ty.width.bits := by omega
          rw [Int.emod_eq_of_lt (by positivity) hltFull] at hfn; subst hfn
          exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, by positivity, by omega⟩, hfb.2⟩
    · exact hfb

set_option maxHeartbeats 600000 in
theorem evalAffGo_sound {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) (hfs : AffFactsHold facts env M0) :
    ∀ (fuel : Nat) (t : SymTerm) (v : Val 𝕜),
      t.evalVal env M0 = some v →
      (∀ lo hi, (evalAffGo m facts fuel t).1 = some (lo, hi) → ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi) ∧
      (∀ z : ℤ, v = .int z → (evalAffGo m facts fuel t).2.eval env M0 = some z) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t v hv
    exact ⟨fun lo hi h => fastIvl_sound hb h v hv, fun z hz => eval_atom_self (hz ▸ hv)⟩
  | succ fuel ih =>
    intro t v hv
    have hfb :
        (∀ lo hi, (fastIvl m t) = some (lo, hi) → ∃ z : ℤ, v = .int z ∧ lo ≤ z ∧ z ≤ hi) ∧
        (∀ z : ℤ, v = .int z → AffForm.eval env M0 ([(t, 1)], 0) = some z) :=
      ⟨fun lo hi h => fastIvl_sound hb h v hv, fun z hz => eval_atom_self (hz ▸ hv)⟩
    have htighten (z : ℤ) (hvz : v = .int z) (iv : Option (ℤ × ℤ)) (F : AffForm)
        (hiv : ∀ l h', iv = some (l, h') → l ≤ z ∧ z ≤ h')
        (hF : F.eval env M0 = some z) :
        (∀ lo hi, (meetIvl iv (spanAffFacts (fastIvl m) facts F)) = some (lo, hi) →
          ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
        (∀ z' : ℤ, v = .int z' → F.eval env M0 = some z') := by
      subst hvz
      refine ⟨fun lo hi hm => ⟨z, rfl, meetIvl_sound hm hiv (fun l h' hsp => spanAffFacts_sound hb hfs hsp hF)⟩,
              fun z' hz' => by injection hz' with hEq; subst hEq; exact hF⟩
    cases t with
    | const c =>
      simp only [SymTerm.evalVal, Option.some.injEq] at hv; subst hv
      refine ⟨fun lo hi h => ?_, fun z hz => ?_⟩
      · simp only [evalAffGo, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨c, rfl, le_refl c, le_refl c⟩
      · injection hz with hEq; subst hEq; rfl
    | var x =>
      exact ⟨fun lo hi h => hb x lo hi h v hv, fun z hz => eval_atom_self (hz ▸ hv)⟩
    | unknown => simp [SymTerm.evalVal] at hv
    | app1 f a =>
      cases f with
      | cvt ss st sd dt dw =>
        simp only [evalAffGo]
        set capS : ℤ := if ss = true then halfCap st else fullCap st
        set capD : ℤ := if (sd && dw != dt) = true then halfCap dt else fullCap dt
        by_cases hcond : (inNonnegCap (evalAffGo m facts fuel a).1 capS &&
            inNonnegCap (evalAffGo m facts fuel a).1 capD && decide (dt.bits ≤ dw.bits)) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hcapS, hcapD⟩, hdw⟩ := hcond
          cases hA : (evalAffGo m facts fuel a).1 with
          | none => simp [inNonnegCap, hA] at hcapS
          | some pa =>
            obtain ⟨la, ha⟩ := pa
            simp only [inNonnegCap, hA, decide_eq_true_eq] at hcapS hcapD
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨va, hva, hfn⟩ := hv
            obtain ⟨hIvA, hFA0⟩ := ih a va hva
            obtain ⟨za, rfl, hza1, hza2⟩ := hIvA la ha hA
            have hFA := hFA0 za rfl
            have hz0 : 0 ≤ za := le_trans hcapS.1 hza1
            have hSt2 := halfCap_twice st
            have hDt2 := halfCap_twice dt
            have hpow2 : (2 ^ dt.bits : ℤ) ≤ (2 ^ dw.bits : ℤ) := by exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hdw
            have hzFullSt : za < (2 : ℤ) ^ st.bits := by
              have hhaS := hcapS.2; dsimp only [capS] at hhaS
              cases ss <;> simp only [↓reduceIte, Bool.false_eq_true, fullCap] at hhaS <;> omega
            have hzFullDt : za < (2 : ℤ) ^ dt.bits := by
              have hhaD := hcapD.2; dsimp only [capD] at hhaD
              by_cases hsdB : (sd && dw != dt) = true
              · simp only [hsdB, ↓reduceIte] at hhaD; omega
              · simp only [hsdB, ↓reduceIte, fullCap] at hhaD; omega
            have hmod1 : za % (2 ^ st.bits : ℤ) = za := Int.emod_eq_of_lt hz0 hzFullSt
            have hmod2 : za % (2 ^ dt.bits : ℤ) = za := Int.emod_eq_of_lt hz0 hzFullDt
            have hmod3 : za % (2 ^ dw.bits : ℤ) = za := Int.emod_eq_of_lt hz0 (lt_of_lt_of_le hzFullDt hpow2)
            simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Option.map_some,
              Option.some.injEq, hmod1] at hfn
            have hr : (if ss = true then toSigned st za else za) % (2 ^ dt.bits : ℤ) = za := by
              cases ss with
              | false => simp [hmod2]
              | true =>
                have hhaS := hcapS.2; dsimp only [capS] at hhaS; simp only [↓reduceIte] at hhaS
                simp only [↓reduceIte]
                rw [toSigned_of_nonneg_lt st hz0 (lt_of_le_of_lt hza2 hhaS), hmod2]
            rw [hr] at hfn
            have hr2 : (if sd = true ∧ dw ≠ dt then toSigned dt za else za) % (2 ^ dw.bits : ℤ) = za := by
              split_ifs with hsd
              · have hsdB : (sd && dw != dt) = true := by
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact hsd
                have hhaD := hcapD.2; dsimp only [capD] at hhaD; simp only [hsdB, ↓reduceIte] at hhaD
                rw [toSigned_of_nonneg_lt dt hz0 (lt_of_le_of_lt hza2 hhaD), hmod3]
              · exact hmod3
            rw [hr2] at hfn; subst hfn
            exact htighten za rfl (some (la, ha)) _ (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hza1, hza2⟩) hFA
        · simp only [hcond, ↓reduceIte]; exact hfb
      | assumed _ =>
        simp only [evalAffGo]
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, hfn⟩ := hv
        simp only [Fn1.evalVal, Option.some.injEq] at hfn; subst hfn
        exact ih a va hva
      | _ => exact hfb
    | app2 f a b =>
      cases f with
      | ibin op ty =>
        simp only [evalAffGo]
        by_cases hcond : (inNonnegCap (evalAffGo m facts fuel a).1 (readCap ty) &&
            inNonnegCap (evalAffGo m facts fuel b).1 (readCap ty)) = true
        · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.and_eq_true] at hcond
          cases hA : (evalAffGo m facts fuel a).1 with
          | none => simp [inNonnegCap, hA] at hcond
          | some pa =>
          cases hB : (evalAffGo m facts fuel b).1 with
          | none => simp [inNonnegCap, hB] at hcond
          | some pb =>
            obtain ⟨la, ha⟩ := pa; obtain ⟨lb, hb'⟩ := pb
            simp only [inNonnegCap, hA, hB, decide_eq_true_eq] at hcond
            obtain ⟨⟨hla0, hhaC⟩, ⟨hlb0, hhbC⟩⟩ := hcond
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
            obtain ⟨hIvA, hFA0⟩ := ih a va hva
            obtain ⟨hIvB, hFB0⟩ := ih b vb hvb
            obtain ⟨za, rfl, hza1, hza2⟩ := hIvA la ha hA
            obtain ⟨zb, rfl, hzb1, hzb2⟩ := hIvB lb hb' hB
            have hFA := hFA0 za rfl
            have hFB := hFB0 zb rfl
            have hza0 : 0 ≤ za := le_trans hla0 hza1
            have hzb0 : 0 ≤ zb := le_trans hlb0 hzb1
            have hzaC : za < readCap ty := lt_of_le_of_lt hza2 hhaC
            have hzbC : zb < readCap ty := lt_of_le_of_lt hzb2 hhbC
            have hRCap := readCap_le_fullCap ty
            have hzaF : za < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le hzaC hRCap
            have hzbF : zb < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le hzbC hRCap
            have hra : ty.read za = za := itype_read_of_nonneg_lt_readCap ty hza0 hzaC
            have hrb : ty.read zb = zb := itype_read_of_nonneg_lt_readCap ty hzb0 hzbC
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra, hrb] at hfn
            cases op with
            | add =>
              dsimp only
              split_ifs with hcap
              · have hFsum := AffForm.eval_plus 1 hFA hFB
                simp only [one_mul] at hFsum
                cases hIv : meetIvl (some (la + lb, ha + hb')) (spanAffFacts (fastIvl m) facts (AffForm.plus (evalAffGo m facts fuel a).2 (evalAffGo m facts fuel b).2 1)) with
                | none => simp [inNonnegCap, hIv] at hcap
                | some p =>
                  obtain ⟨lo, hi⟩ := p
                  simp only [inNonnegCap, hIv, decide_eq_true_eq] at hcap
                  unfold fullCap at hcap
                  have hBnd := meetIvl_sound hIv (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; omega)
                    (fun l h' hsp => spanAffFacts_sound hb hfs hsp hFsum)
                  simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
                  have hmod : (za + zb) % (2 ^ ty.width.bits : ℤ) = za + zb := Int.emod_eq_of_lt (by omega) (by omega)
                  rw [hmod] at hfn; subst hfn
                  exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨za + zb, rfl, hBnd.1, hBnd.2⟩,
                         fun z' hz' => by injection hz' with hEq; subst hEq; exact hFsum⟩
              · exact hfb
            | sub =>
              dsimp only
              have hFsub : (AffForm.plus (evalAffGo m facts fuel a).2 (evalAffGo m facts fuel b).2 (-1)).eval env M0 = some (za - zb) := by
                have := AffForm.eval_plus (-1) hFA hFB; simpa [sub_eq_add_neg] using this
              have hSubDef :
                  (let F := AffForm.plus (evalAffGo m facts fuel a).2 (evalAffGo m facts fuel b).2 (-1)
                   let iv := meetIvl (some (la - hb', ha - lb)) (spanAffFacts (fastIvl m) facts F)
                   if inNonnegCap iv (fullCap ty.width) = true then (iv, F)
                   else match iv with
                     | some (lo, hi) =>
                       if -fullCap ty.width ≤ lo && hi < 0 then
                         (some (lo + fullCap ty.width, hi + fullCap ty.width), AffForm.plus F ([], fullCap ty.width) 1)
                       else (fastIvl m (.app2 (.ibin .sub ty) a b), ([(.app2 (.ibin .sub ty) a b, 1)], 0))
                     | none => (fastIvl m (.app2 (.ibin .sub ty) a b), ([(.app2 (.ibin .sub ty) a b, 1)], 0))) |> fun res =>
                  (∀ lo hi, res.1 = some (lo, hi) → ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                  (∀ z' : ℤ, v = .int z' → res.2.eval env M0 = some z') := by
                dsimp only
                split_ifs with hcap
                · cases hIv : meetIvl (some (la - hb', ha - lb)) (spanAffFacts (fastIvl m) facts (AffForm.plus (evalAffGo m facts fuel a).2 (evalAffGo m facts fuel b).2 (-1))) with
                  | none => simp [inNonnegCap, hIv] at hcap
                  | some p =>
                    obtain ⟨lo, hi⟩ := p
                    simp only [inNonnegCap, hIv, decide_eq_true_eq] at hcap
                    unfold fullCap at hcap
                    have hBnd := meetIvl_sound hIv (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; omega)
                      (fun l h' hsp => spanAffFacts_sound hb hfs hsp hFsub)
                    simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
                    have hmod : (za - zb) % (2 ^ ty.width.bits : ℤ) = za - zb := Int.emod_eq_of_lt (by omega) (by omega)
                    rw [hmod] at hfn; subst hfn
                    exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨za - zb, rfl, hBnd.1, hBnd.2⟩,
                           fun z' hz' => by injection hz' with hEq; subst hEq; exact hFsub⟩
                · cases hIv : meetIvl (some (la - hb', ha - lb)) (spanAffFacts (fastIvl m) facts (AffForm.plus (evalAffGo m facts fuel a).2 (evalAffGo m facts fuel b).2 (-1))) with
                  | none => exact hfb
                  | some p =>
                    obtain ⟨lo, hi⟩ := p
                    dsimp only
                    split_ifs with hwrap
                    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwrap
                      unfold fullCap at hwrap
                      have hBnd := meetIvl_sound hIv (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; omega)
                        (fun l h' hsp => spanAffFacts_sound hb hfs hsp hFsub)
                      simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
                      have hmod : (za - zb) % (2 ^ ty.width.bits : ℤ) = za - zb + (2 ^ ty.width.bits : ℤ) := by
                        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
                      rw [hmod] at hfn; subst hfn
                      have hFwrap : (AffForm.plus (AffForm.plus (evalAffGo m facts fuel a).2 (evalAffGo m facts fuel b).2 (-1)) ([], fullCap ty.width) 1).eval env M0 =
                          some (za - zb + (2 ^ ty.width.bits : ℤ)) := by
                        have hFc : AffForm.eval env M0 ([], fullCap ty.width) = some (fullCap ty.width) := rfl
                        have := AffForm.eval_plus 1 hFsub hFc
                        simpa only [one_mul, fullCap] using this
                      exact ⟨fun l' h' h => by simp only [Option.some.injEq, Prod.mk.injEq, fullCap] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, by omega, by omega⟩,
                             fun z' hz' => by injection hz' with hEq; subst hEq; exact hFwrap⟩
                    · exact hfb
              cases b with
              | app2 fb' a' bz =>
                cases fb' with
                | ibin op' ty' =>
                  cases op' with
                  | and =>
                    cases bz with
                    | const zc =>
                      dsimp only
                      by_cases hlc : (symTermEq a a' && decide (ty'.width = ty.width) && inNonnegCap (some (la, ha)) (readCap ty')) = true
                      · simp only [hlc, ↓reduceIte]
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlc
                        obtain ⟨⟨haEq, hwdEq⟩, hcapA'⟩ := hlc
                        have ha' := symTermEq_eq haEq; subst ha'
                        cases hlow : isLowMask ty'.width.bits zc with
                        | none => exact hSubDef
                        | some k =>
                          dsimp only
                          simp only [inNonnegCap, decide_eq_true_eq] at hcapA'
                          have hzaC' : za < readCap ty' := lt_of_le_of_lt hza2 hcapA'.2
                          have hzaF' : za < (2 : ℤ) ^ ty'.width.bits := lt_of_lt_of_le hzaC' (readCap_le_fullCap ty')
                          have hra' : ty'.read za = za := itype_read_of_nonneg_lt_readCap ty' hza0 hzaC'
                          simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some,
                            Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra',
                            IBin.eval, bitsOf_read, Option.map_some, Option.some.injEq, Val.int.injEq] at hvb
                          rw [eval_and_lowMask hza0 hzaF' hlow] at hvb
                          have hzbEq : zb = za % (2 ^ k : ℤ) := hvb.symm
                          have hpk : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
                          have hdiff : za - zb = (za / (2 ^ k : ℤ)) * (2 ^ k : ℤ) := by
                            rw [hzbEq]; have := Int.mul_ediv_add_emod za (2 ^ k : ℤ); linarith
                          have hqLo : (la / (2 ^ k : ℤ)) * (2 ^ k : ℤ) ≤ za - zb := by
                            rw [hdiff]; exact mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hpk hza1) hpk.le
                          have hqHi : za - zb ≤ (ha / (2 ^ k : ℤ)) * (2 ^ k : ℤ) := by
                            rw [hdiff]; exact mul_le_mul_of_nonneg_right (Int.ediv_le_ediv hpk hza2) hpk.le
                          have hq0 : 0 ≤ za - zb := by
                            rw [hdiff]; exact mul_nonneg (Int.ediv_nonneg hza0 hpk.le) hpk.le
                          have hqLt : za - zb < (2 : ℤ) ^ ty.width.bits := by omega
                          simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
                          rw [Int.emod_eq_of_lt hq0 hqLt] at hfn; subst hfn
                          refine ⟨fun l' h' hm => ?_, fun z' hz' => by injection hz' with hEq; subst hEq; exact hFsub⟩
                          have ⟨h1, h2⟩ := tightenIvl_sound hb hfs
                            (fun l0 h0 h0eq => by simp at h0eq; obtain ⟨rfl, rfl⟩ := h0eq; exact ⟨hqLo, hqHi⟩) hm hFsub
                          exact ⟨za - zb, rfl, h1, h2⟩
                      · simp only [hlc, Bool.false_eq_true, ↓reduceIte]; exact hSubDef
                    | _ => exact hSubDef
                  | _ => exact hSubDef
                | _ => exact hSubDef
              | _ => exact hSubDef
            | mulLo =>
              dsimp only
              simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
              have hMulCase (c : ℤ) (hzc : zb = c) :
                  (if inNonnegCap (meetIvl (some (la * c, ha * c)) (spanAffFacts (fastIvl m) facts ((evalAffGo m facts fuel a).2.scale c))) (fullCap ty.width) = true then
                    (meetIvl (some (la * c, ha * c)) (spanAffFacts (fastIvl m) facts ((evalAffGo m facts fuel a).2.scale c)), (evalAffGo m facts fuel a).2.scale c)
                  else (fastIvl m (.app2 (.ibin .mulLo ty) a b), ([(.app2 (.ibin .mulLo ty) a b, 1)], 0))) |> fun r =>
                  (∀ lo hi, r.1 = some (lo, hi) → ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                  (∀ z' : ℤ, v = .int z' → r.2.eval env M0 = some z') := by
                subst hzc
                split_ifs with hcap
                · have hFs : ((evalAffGo m facts fuel a).2.scale zb).eval env M0 = some (za * zb) := by
                    have := AffForm.eval_scale zb hFA; simpa [mul_comm] using this
                  cases hIv : meetIvl (some (la * zb, ha * zb)) (spanAffFacts (fastIvl m) facts ((evalAffGo m facts fuel a).2.scale zb)) with
                  | none => simp [inNonnegCap, hIv] at hcap
                  | some p =>
                    obtain ⟨lo, hi⟩ := p
                    simp only [inNonnegCap, hIv, decide_eq_true_eq] at hcap
                    unfold fullCap at hcap
                    have hBnd := meetIvl_sound hIv
                      (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨mul_le_mul_of_nonneg_right hza1 hzb0, mul_le_mul_of_nonneg_right hza2 hzb0⟩)
                      (fun l h' hsp => spanAffFacts_sound hb hfs hsp hFs)
                    have hmod : (za * zb) % (2 ^ ty.width.bits : ℤ) = za * zb := Int.emod_eq_of_lt (by omega) (by omega)
                    rw [hmod] at hfn; subst hfn
                    exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨za * zb, rfl, hBnd.1, hBnd.2⟩,
                           fun z' hz' => by injection hz' with hEq; subst hEq; exact hFs⟩
                · exact hfb
              have hMulLeft (c : ℤ) (hzc : za = c) :
                  (if inNonnegCap (meetIvl (some (c * lb, c * hb')) (spanAffFacts (fastIvl m) facts ((evalAffGo m facts fuel b).2.scale c))) (fullCap ty.width) = true then
                    (meetIvl (some (c * lb, c * hb')) (spanAffFacts (fastIvl m) facts ((evalAffGo m facts fuel b).2.scale c)), (evalAffGo m facts fuel b).2.scale c)
                  else (fastIvl m (.app2 (.ibin .mulLo ty) a b), ([(.app2 (.ibin .mulLo ty) a b, 1)], 0))) |> fun r =>
                  (∀ lo hi, r.1 = some (lo, hi) → ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                  (∀ z' : ℤ, v = .int z' → r.2.eval env M0 = some z') := by
                subst hzc
                split_ifs with hcap
                · have hFs := AffForm.eval_scale za hFB
                  cases hIv : meetIvl (some (za * lb, za * hb')) (spanAffFacts (fastIvl m) facts ((evalAffGo m facts fuel b).2.scale za)) with
                  | none => simp [inNonnegCap, hIv] at hcap
                  | some p =>
                    obtain ⟨lo, hi⟩ := p
                    simp only [inNonnegCap, hIv, decide_eq_true_eq] at hcap
                    unfold fullCap at hcap
                    have hBnd := meetIvl_sound hIv
                      (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨mul_le_mul_of_nonneg_left hzb1 hza0, mul_le_mul_of_nonneg_left hzb2 hza0⟩)
                      (fun l h' hsp => spanAffFacts_sound hb hfs hsp hFs)
                    have hmod : (za * zb) % (2 ^ ty.width.bits : ℤ) = za * zb := Int.emod_eq_of_lt (by omega) (by omega)
                    rw [hmod] at hfn; subst hfn
                    exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨za * zb, rfl, hBnd.1, hBnd.2⟩,
                           fun z' hz' => by injection hz' with hEq; subst hEq; exact hFs⟩
                · exact hfb
              have hMulGen :
                  ((if ha * hb' < fullCap ty.width then (some (la * lb, ha * hb'), ([(SymTerm.app2 (.ibin .mulLo ty) a b, 1)], 0))
                  else (fastIvl m (SymTerm.app2 (.ibin .mulLo ty) a b), ([(SymTerm.app2 (.ibin .mulLo ty) a b, 1)], 0))) : Option (ℤ × ℤ) × AffForm) |> fun r =>
                  (∀ lo hi, r.1 = some (lo, hi) → ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                  (∀ z' : ℤ, v = .int z' → r.2.eval env M0 = some z') := by
                split_ifs with hcap
                · unfold fullCap at hcap
                  have hm1 : la * lb ≤ za * zb := mul_le_mul hza1 hzb1 hlb0 hza0
                  have hm2 : za * zb ≤ ha * hb' := mul_le_mul hza2 hzb2 hzb0 (le_trans hza0 hza2)
                  have hmod : (za * zb) % (2 ^ ty.width.bits : ℤ) = za * zb := Int.emod_eq_of_lt (mul_nonneg hza0 hzb0) (by linarith)
                  rw [hmod] at hfn; subst hfn
                  exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨za * zb, rfl, hm1, hm2⟩, hfb.2⟩
                · exact hfb
              cases b with
              | const c =>
                simp only [SymTerm.evalVal, Option.some.injEq] at hvb; injection hvb with hzc
                exact hMulCase c hzc.symm
              | _ =>
                cases a with
                | const c =>
                  simp only [SymTerm.evalVal, Option.some.injEq] at hva; injection hva with hzc
                  exact hMulLeft c hzc.symm
                | _ => exact hMulGen
            | div =>
              dsimp only
              cases b with
              | const d =>
                simp only [SymTerm.evalVal, Option.some.injEq] at hvb; injection hvb with hzd; subst d
                dsimp only
                split_ifs with hd0
                · have hnotbad : ¬(zb = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ zb = -1)) := by omega
                  simp only [IBin.eval, hnotbad, ↓reduceIte, Option.map_some, Option.some.injEq] at hfn
                  rw [Int.tdiv_eq_ediv_of_nonneg hza0] at hfn
                  have hd0' : 0 ≤ (za / zb) := Int.ediv_nonneg hza0 hd0.le
                  have hdLe : (za / zb) ≤ za := int_ediv_le_self hza0 hd0
                  have hmod : (za / zb) % (2 ^ ty.width.bits : ℤ) = (za / zb) := Int.emod_eq_of_lt hd0' (by omega)
                  rw [hmod] at hfn; subst hfn
                  have hIvl : ∀ l h', (some ((la / zb), (ha / zb)) : Option (ℤ × ℤ)) = some (l, h') →
                      l ≤ (za / zb) ∧ (za / zb) ≤ h' := by
                    intro l h' h; simp at h; obtain ⟨rfl, rfl⟩ := h
                    exact ⟨Int.ediv_le_ediv hd0 hza1, Int.ediv_le_ediv hd0 hza2⟩
                  cases hsp : euclidSplitAff (fastIvl m) (evalAffGo m facts fuel a).2 zb with
                  | none => exact ⟨fun l h' h => ⟨_, rfl, (hIvl l h' h).1, (hIvl l h' h).2⟩, hfb.2⟩
                  | some qr =>
                    obtain ⟨_, hQ, _⟩ := euclidSplitAff_sound hb hsp hFA
                    exact htighten _ rfl _ _ hIvl hQ
                · exact hfb
              | _ =>
                dsimp only
                split_ifs with hlbPos
                · have hzbPos : 0 < zb := by omega
                  have hnotbad : ¬(zb = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ zb = -1)) := by omega
                  simp only [IBin.eval, hnotbad, ↓reduceIte, Option.map_some, Option.some.injEq] at hfn
                  rw [Int.tdiv_eq_ediv_of_nonneg hza0] at hfn
                  have hd0' : 0 ≤ (za / zb) := Int.ediv_nonneg hza0 hzbPos.le
                  have hdLe : (za / zb) ≤ za := int_ediv_le_self hza0 hzbPos
                  have hmod : (za / zb) % (2 ^ ty.width.bits : ℤ) = (za / zb) := Int.emod_eq_of_lt hd0' (by omega)
                  rw [hmod] at hfn; subst hfn
                  refine ⟨fun l' h' h => ⟨_, rfl, ?_⟩, hfb.2⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  constructor
                  · calc (la / hb') ≤ (za / hb') := Int.ediv_le_ediv (by omega) hza1
                      _ ≤ (za / zb) := (Int.le_ediv_iff_mul_le hzbPos).mpr (by
                          have h1 := mul_le_mul_of_nonneg_left hzb2 (Int.ediv_nonneg hza0 (by omega : 0 ≤ hb'))
                          have := Int.mul_ediv_add_emod za hb'
                          have := Int.emod_nonneg za (by omega : hb' ≠ 0); nlinarith)
                  · calc (za / zb) ≤ (ha / zb) := Int.ediv_le_ediv hzbPos hza2
                      _ ≤ (ha / lb) := (Int.le_ediv_iff_mul_le hlbPos).mpr (by
                          have h1 := mul_le_mul_of_nonneg_left hzb1 (Int.ediv_nonneg (le_trans hza0 hza2) hzbPos.le)
                          have := Int.mul_ediv_add_emod ha zb
                          have := Int.emod_nonneg ha hzbPos.ne'; nlinarith)
                · exact hfb
            | rem =>
              dsimp only
              cases b with
              | const d =>
                simp only [SymTerm.evalVal, Option.some.injEq] at hvb; injection hvb with hzd; subst d
                dsimp only
                split_ifs with hd0
                · have hnotbad : ¬(zb = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ zb = -1)) := by omega
                  simp only [IBin.eval, hnotbad, ↓reduceIte, reduceCtorEq, Option.map_some, Option.some.injEq] at hfn
                  rw [Int.tmod_eq_emod_of_nonneg hza0] at hfn
                  have hr0 : 0 ≤ (za % zb) := Int.emod_nonneg za hd0.ne'
                  have hrLt : (za % zb) < zb := Int.emod_lt_of_pos za hd0
                  have hrLeA : (za % zb) ≤ za := by
                    have := Int.mul_ediv_add_emod za zb; have := Int.ediv_nonneg hza0 hd0.le; nlinarith
                  have hmod : (za % zb) % (2 ^ ty.width.bits : ℤ) = (za % zb) := Int.emod_eq_of_lt hr0 (by omega)
                  rw [hmod] at hfn; subst hfn
                  have hIvl : ∀ l h', (some (0, min ha (zb - 1)) : Option (ℤ × ℤ)) = some (l, h') →
                      l ≤ (za % zb) ∧ (za % zb) ≤ h' := by
                    intro l h' h; simp at h; obtain ⟨rfl, rfl⟩ := h
                    exact ⟨hr0, le_min (le_trans hrLeA hza2) (by omega)⟩
                  cases hsp : euclidSplitAff (fastIvl m) (evalAffGo m facts fuel a).2 zb with
                  | none => exact ⟨fun l h' h => ⟨_, rfl, (hIvl l h' h).1, (hIvl l h' h).2⟩, hfb.2⟩
                  | some qr =>
                    obtain ⟨_, _, hR⟩ := euclidSplitAff_sound hb hsp hFA
                    exact htighten _ rfl _ _ hIvl hR
                · exact hfb
              | _ =>
                dsimp only
                split_ifs with hlbPos
                · have hzbPos : 0 < zb := by omega
                  have hnotbad : ¬(zb = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ zb = -1)) := by omega
                  simp only [IBin.eval, hnotbad, ↓reduceIte, reduceCtorEq, Option.map_some, Option.some.injEq] at hfn
                  rw [Int.tmod_eq_emod_of_nonneg hza0] at hfn
                  have hr0 : 0 ≤ (za % zb) := Int.emod_nonneg za hzbPos.ne'
                  have hrLt : (za % zb) < zb := Int.emod_lt_of_pos za hzbPos
                  have hrLeA : (za % zb) ≤ za := by
                    have := Int.mul_ediv_add_emod za zb; have := Int.ediv_nonneg hza0 hzbPos.le; nlinarith
                  have hmod : (za % zb) % (2 ^ ty.width.bits : ℤ) = (za % zb) := Int.emod_eq_of_lt hr0 (by omega)
                  rw [hmod] at hfn; subst hfn
                  refine ⟨fun l' h' h => ⟨_, rfl, ?_⟩, hfb.2⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
                  exact ⟨hr0, le_min (le_trans hrLeA hza2) (by omega)⟩
                · exact hfb
            | and =>
              dsimp only
              cases b with
              | const zc =>
                simp only [SymTerm.evalVal, Option.some.injEq] at hvb
                injection hvb with hzeq; subst zc
                have hv0 : (SymTerm.app2 (.ibin .and ty) a (.const zb)).evalVal env M0 = some v := by
                  simp only [SymTerm.evalVal, hva, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
                    Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra, hrb]
                  exact hfn
                rw [← hA]
                exact evalAffAndConst_sound hb hfs hv0 (fun va hva => ih a va hva)
              | _ =>
                simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
                have hba : (bitsOf ty.width za : ℤ) = za := bitsOf_of_nonneg_lt ty.width hza0 hzaF
                have hbb : (bitsOf ty.width zb : ℤ) = zb := bitsOf_of_nonneg_lt ty.width hzb0 hzbF
                set res : ℤ := ((bitsOf ty.width za &&& bitsOf ty.width zb : ℕ) : ℤ) % (2 ^ ty.width.bits : ℤ)
                have hgen : 0 ≤ res ∧ res ≤ min ha hb' := by
                  have hle1 : bitsOf ty.width za &&& bitsOf ty.width zb ≤ bitsOf ty.width za := Nat.and_le_left
                  have hle2 : bitsOf ty.width za &&& bitsOf ty.width zb ≤ bitsOf ty.width zb := Nat.and_le_right
                  have hltFull : ((bitsOf ty.width za &&& bitsOf ty.width zb : ℕ) : ℤ) < 2 ^ ty.width.bits := by omega
                  have hresEq : res = ((bitsOf ty.width za &&& bitsOf ty.width zb : ℕ) : ℤ) :=
                    Int.emod_eq_of_lt (by positivity) hltFull
                  rw [hresEq]; exact ⟨by positivity, le_min (by omega) (by omega)⟩
                subst hfn
                exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨res, rfl, hgen.1, hgen.2⟩, hfb.2⟩
            | or =>
              dsimp only
              simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
              have hOrR (z : ℤ) (hzc : zb = z) :
                  (if (isDisjointOrConst ha z && decide (ha + z < fullCap ty.width)) = true then
                    (meetIvl (some (la + z, ha + z)) (spanAffFacts (fastIvl m) facts (AffForm.plus (evalAffGo m facts fuel a).2 ([], z) 1)),
                      AffForm.plus (evalAffGo m facts fuel a).2 ([], z) 1)
                  else (fastIvl m (.app2 (.ibin .or ty) a b), ([(.app2 (.ibin .or ty) a b, 1)], 0))) |> fun r =>
                  (∀ lo hi, r.1 = some (lo, hi) → ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                  (∀ z' : ℤ, v = .int z' → r.2.eval env M0 = some z') := by
                subst hzc
                split_ifs with hdisj
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdisj
                  unfold fullCap at hdisj
                  rw [eval_or_disjoint_const hza0 hza2 hzb0 (by omega) hdisj.1] at hfn; subst hfn
                  have hFor : (AffForm.plus (evalAffGo m facts fuel a).2 ([], zb) 1).eval env M0 = some (za + zb) := by
                    have hFc : AffForm.eval env M0 ([], zb) = some zb := rfl
                    simpa only [one_mul] using AffForm.eval_plus 1 hFA hFc
                  exact htighten (za + zb) rfl (some (la + zb, ha + zb)) _
                    (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; omega) hFor
                · exact hfb
              have hOrL (z : ℤ) (hzc : za = z) :
                  (if (isDisjointOrConst hb' z && decide (z + hb' < fullCap ty.width)) = true then
                    (meetIvl (some (z + lb, z + hb')) (spanAffFacts (fastIvl m) facts (AffForm.plus (evalAffGo m facts fuel b).2 ([], z) 1)),
                      AffForm.plus (evalAffGo m facts fuel b).2 ([], z) 1)
                  else (fastIvl m (.app2 (.ibin .or ty) a b), ([(.app2 (.ibin .or ty) a b, 1)], 0))) |> fun r =>
                  (∀ lo hi, r.1 = some (lo, hi) → ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                  (∀ z' : ℤ, v = .int z' → r.2.eval env M0 = some z') := by
                subst hzc
                split_ifs with hdisj
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hdisj
                  unfold fullCap at hdisj
                  have hcomm : bitsOf ty.width za ||| bitsOf ty.width zb = bitsOf ty.width zb ||| bitsOf ty.width za := Nat.or_comm _ _
                  rw [hcomm, eval_or_disjoint_const hzb0 hzb2 hza0 (by omega) hdisj.1] at hfn; subst hfn
                  have hFor : (AffForm.plus (evalAffGo m facts fuel b).2 ([], za) 1).eval env M0 = some (zb + za) := by
                    have hFc : AffForm.eval env M0 ([], za) = some za := rfl
                    simpa only [one_mul] using AffForm.eval_plus 1 hFB hFc
                  exact htighten (zb + za) rfl (some (za + lb, za + hb')) _
                    (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; omega) hFor
                · exact hfb
              cases b with
              | const z =>
                simp only [SymTerm.evalVal, Option.some.injEq] at hvb; injection hvb with hzeq
                exact hOrR z hzeq.symm
              | _ =>
                cases a with
                | const z =>
                  simp only [SymTerm.evalVal, Option.some.injEq] at hva; injection hva with hzeq
                  exact hOrL z hzeq.symm
                | _ => exact hfb
            | max =>
              dsimp only
              simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
              have hmod : max za zb % (2 ^ ty.width.bits : ℤ) = max za zb := Int.emod_eq_of_lt (le_max_of_le_left hza0) (by omega)
              rw [hmod] at hfn; subst hfn
              split_ifs with h1 h2
              · have heq : max za zb = zb := max_eq_right (by omega)
                rw [heq]; exact ⟨fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨zb, rfl, hzb1, hzb2⟩,
                                 fun z' hz' => by injection hz' with hEq; subst hEq; exact hFB⟩
              · have heq : max za zb = za := max_eq_left (by omega)
                rw [heq]; exact ⟨fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨za, rfl, hza1, hza2⟩,
                                 fun z' hz' => by injection hz' with hEq; subst hEq; exact hFA⟩
              · exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨max za zb, rfl, max_le_max hza1 hzb1, max_le_max hza2 hzb2⟩, hfb.2⟩
            | min =>
              dsimp only
              simp only [IBin.eval, Option.map_some, Option.some.injEq] at hfn
              have hmod : min za zb % (2 ^ ty.width.bits : ℤ) = min za zb := Int.emod_eq_of_lt (le_min hza0 hzb0) (by omega)
              rw [hmod] at hfn; subst hfn
              split_ifs with h1 h2
              · have heq : min za zb = za := min_eq_left (by omega)
                rw [heq]; exact ⟨fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨za, rfl, hza1, hza2⟩,
                                 fun z' hz' => by injection hz' with hEq; subst hEq; exact hFA⟩
              · have heq : min za zb = zb := min_eq_right (by omega)
                rw [heq]; exact ⟨fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨zb, rfl, hzb1, hzb2⟩,
                                 fun z' hz' => by injection hz' with hEq; subst hEq; exact hFB⟩
              · exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨min za zb, rfl, min_le_min hza1 hzb1, min_le_min hza2 hzb2⟩, hfb.2⟩
            | xor =>
              dsimp only
              have hba : bitsOf ty.width za = za.toNat := by
                have := bitsOf_of_nonneg_lt ty.width hza0 hzaF; omega
              have hbb : bitsOf ty.width zb = zb.toNat := by
                have := bitsOf_of_nonneg_lt ty.width hzb0 hzbF; omega
              simp only [IBin.eval, hba, hbb, Option.map_some, Option.some.injEq] at hfn
              split_ifs with hconst hlt hlim
              · simp only [Bool.and_eq_true, beq_iff_eq] at hconst
                obtain ⟨hEqA, hEqB⟩ := hconst
                have hzaEq : za.toNat = la.toNat := by omega
                have hzbEq : zb.toNat = lb.toNat := by omega
                rw [hzaEq, hzbEq] at hfn
                unfold fullCap at hlt
                have hmod : ((la.toNat ^^^ lb.toNat : ℕ) : ℤ) % (2 ^ ty.width.bits : ℤ) =
                    ((la.toNat ^^^ lb.toNat : ℕ) : ℤ) :=
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt
                rw [hmod] at hfn; subst hfn
                exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, le_rfl, le_rfl⟩,
                       fun z' hz' => by injection hz' with hEq; subst hEq; rfl⟩
              · exact hfb
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlim
                obtain ⟨⟨hhaL, hhbL⟩, hlimF⟩ := hlim
                unfold fullCap at hlimF
                have hltA : za.toNat < 2 ^ (Nat.log2 (max ha.toNat hb'.toNat) + 1) := by
                  have : (za.toNat : ℤ) < (2 ^ (Nat.log2 (max ha.toNat hb'.toNat) + 1) : ℤ) := by omega
                  exact_mod_cast this
                have hltB : zb.toNat < 2 ^ (Nat.log2 (max ha.toNat hb'.toNat) + 1) := by
                  have : (zb.toNat : ℤ) < (2 ^ (Nat.log2 (max ha.toNat hb'.toNat) + 1) : ℤ) := by omega
                  exact_mod_cast this
                have hxorLt : za.toNat ^^^ zb.toNat < 2 ^ (Nat.log2 (max ha.toNat hb'.toNat) + 1) :=
                  Nat.xor_lt_two_pow hltA hltB
                have hxorLtZ : ((za.toNat ^^^ zb.toNat : ℕ) : ℤ) < (2 ^ (Nat.log2 (max ha.toNat hb'.toNat) + 1) : ℤ) := by
                  exact_mod_cast hxorLt
                have hmod : ((za.toNat ^^^ zb.toNat : ℕ) : ℤ) % (2 ^ ty.width.bits : ℤ) =
                    ((za.toNat ^^^ zb.toNat : ℕ) : ℤ) :=
                  Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt_of_lt_of_le hxorLtZ hlimF)
                rw [hmod] at hfn; subst hfn
                exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, Int.natCast_nonneg _, by omega⟩, hfb.2⟩
              · exact hfb
            | _ => exact hfb
        · simp only [hcond, Bool.not_false, ↓reduceIte]
          cases op with
          | and =>
            cases b with
            | const zc => exact evalAffAndConst_sound hb hfs hv (fun va hva => ih a va hva)
            | _ => exact hfb
          | add =>
            cases b with
            | const zc =>
              dsimp only
              split_ifs with hneg
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hneg
                obtain ⟨hcapA, hzcLo, hzcHi⟩ := hneg
                cases hA : (evalAffGo m facts fuel a).1 with
                | none => simp [inNonnegCap, hA] at hcapA
                | some pa =>
                  obtain ⟨la, ha⟩ := pa
                  simp only [inNonnegCap, hA, decide_eq_true_eq] at hcapA
                  dsimp only
                  split_ifs with hdLe
                  · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
                    obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
                    simp only [Option.some.injEq] at hvb; subst hvb
                    obtain ⟨hIvA, hFA0⟩ := ih a va hva
                    obtain ⟨za, rfl, hza1, hza2⟩ := hIvA la ha hA
                    have hFA := hFA0 za rfl
                    have hza0 : 0 ≤ za := le_trans hcapA.1 hza1
                    have hzaC : za < readCap ty := lt_of_le_of_lt hza2 hcapA.2
                    have hzaF : za < fullCap ty.width := lt_of_lt_of_le hzaC (readCap_le_fullCap ty)
                    have hra : ty.read za = za := itype_read_of_nonneg_lt_readCap ty hza0 hzaC
                    have hCap2 := halfCap_twice ty.width
                    have hHalfPos := halfCap_pos ty.width
                    set d : ℤ := fullCap ty.width - zc
                    have hdPos : 0 < d := by omega
                    have hzaGeD : d ≤ za := le_trans hdLe hza1
                    have hFsub : (AffForm.plus (evalAffGo m facts fuel a).2 ([], -d) 1).eval env M0 = some (za - d) := by
                      have hFc : AffForm.eval env M0 ([], -d) = some (-d) := rfl
                      have := AffForm.eval_plus 1 hFA hFc
                      simpa [sub_eq_add_neg] using this
                    have hmod : (za + ty.read zc) % (2 ^ ty.width.bits : ℤ) = za - d := by
                      unfold ITy.read toSigned
                      cases ty.basic with
                      | s =>
                        simp only [↓reduceIte]
                        have hge : (2 : ℤ) ^ (ty.width.bits - 1) ≤ zc := hzcLo
                        simp only [hge, ↓reduceIte]
                        have heq : za + (zc - (2 : ℤ) ^ ty.width.bits) = za - d := by unfold d fullCap; omega
                        rw [heq]; exact Int.emod_eq_of_lt (by omega) (by unfold fullCap at hzaF; omega)
                      | u | b | f =>
                        simp only [reduceCtorEq, ↓reduceIte]
                        have heq : za + zc = (za - d) + (2 : ℤ) ^ ty.width.bits := by unfold d fullCap; omega
                        rw [heq, Int.add_emod_right]
                        exact Int.emod_eq_of_lt (by omega) (by unfold fullCap at hzaF; omega)
                    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
                      hra, IBin.eval, hmod, Option.map_some, Option.some.injEq] at hfn
                    subst hfn
                    refine ⟨fun l' h' hm => ?_, fun z' hz' => by injection hz' with hEq; subst hEq; exact hFsub⟩
                    have ⟨h1, h2⟩ := tightenIvl_sound hb hfs
                      (fun l0 h0 h0eq => by simp at h0eq; obtain ⟨rfl, rfl⟩ := h0eq; omega) hm hFsub
                    exact ⟨za - d, rfl, h1, h2⟩
                  · exact hfb
              · exact hfb
            | _ => exact hfb
          | _ => exact hfb
      | shl ty =>
        cases b with
        | const j =>
          simp only [evalAffGo]
          split_ifs with hcond
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨hcapA, hj0, hjw⟩ := hcond
            cases hA : (evalAffGo m facts fuel a).1 with
            | none => simp [inNonnegCap, hA] at hcapA
            | some pa =>
              obtain ⟨la, ha⟩ := pa
              simp only [inNonnegCap, hA, decide_eq_true_eq] at hcapA
              dsimp only
              split_ifs with hcap
              · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
                obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
                simp only [Option.some.injEq] at hvb; subst hvb
                obtain ⟨hIvA, hFA0⟩ := ih a va hva
                obtain ⟨za, rfl, hza1, hza2⟩ := hIvA la ha hA
                have hFA := hFA0 za rfl
                have hza0 : 0 ≤ za := le_trans hcapA.1 hza1
                have hs : (0 : ℤ) < (2 ^ j.toNat : ℤ) := by positivity
                have hFs : ((evalAffGo m facts fuel a).2.scale (2 ^ j.toNat : ℤ)).eval env M0 =
                    some (za * (2 ^ j.toNat : ℤ)) := by
                  have := AffForm.eval_scale (2 ^ j.toNat : ℤ) hFA; simpa [mul_comm] using this
                cases hIv : meetIvl (some (la * (2 ^ j.toNat : ℤ), ha * (2 ^ j.toNat : ℤ)))
                    (spanAff (fastIvl m) ((evalAffGo m facts fuel a).2.scale (2 ^ j.toNat : ℤ))) with
                | none => simp [inNonnegCap, hIv] at hcap
                | some p =>
                  obtain ⟨lo, hi⟩ := p
                  simp only [inNonnegCap, hIv, decide_eq_true_eq] at hcap
                  unfold fullCap at hcap
                  have hBnd := meetIvl_sound hIv
                    (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨mul_le_mul_of_nonneg_right hza1 hs.le, mul_le_mul_of_nonneg_right hza2 hs.le⟩)
                    (fun l h' hsp => spanAff_sound hb hsp hFs)
                  have hmin : min j.toNat ty.width.bits = j.toNat := Nat.min_eq_left (by omega)
                  have hmod : (za * (2 ^ j.toNat : ℤ)) % (2 ^ ty.width.bits : ℤ) = za * (2 ^ j.toNat : ℤ) :=
                    Int.emod_eq_of_lt (mul_nonneg hza0 hs.le) (by omega)
                  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hmin, hmod,
                    Option.map_some, Option.some.injEq] at hfn; subst hfn
                  exact ⟨fun l' h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, hBnd.1, hBnd.2⟩,
                         fun z' hz' => by injection hz' with hEq; subst hEq; exact hFs⟩
              · exact hfb
          · exact hfb
        | _ => exact hfb
      | shr ty =>
        cases b with
        | const j =>
          simp only [evalAffGo]
          split_ifs with hcond
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            obtain ⟨hcapA, hj0, hjw⟩ := hcond
            cases hA : (evalAffGo m facts fuel a).1 with
            | none => simp [inNonnegCap, hA] at hcapA
            | some pa =>
              obtain ⟨la, ha⟩ := pa
              simp only [inNonnegCap, hA, decide_eq_true_eq] at hcapA
              simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
              obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
              simp only [Option.some.injEq] at hvb; subst hvb
              obtain ⟨hIvA, hFA0⟩ := ih a va hva
              obtain ⟨za, rfl, hza1, hza2⟩ := hIvA la ha hA
              have hFA := hFA0 za rfl
              have hza0 : 0 ≤ za := le_trans hcapA.1 hza1
              have hzaC : za < readCap ty := lt_of_le_of_lt hza2 hcapA.2
              have hzaF : za < (2 : ℤ) ^ ty.width.bits := lt_of_lt_of_le hzaC (readCap_le_fullCap ty)
              have hra : ty.read za = za := itype_read_of_nonneg_lt_readCap ty hza0 hzaC
              have hd : (0 : ℤ) < (2 ^ j.toNat : ℤ) := by positivity
              have hmin : min j.toNat ty.width.bits = j.toNat := Nat.min_eq_left (by omega)
              have hd0 : 0 ≤ za / (2 ^ j.toNat : ℤ) := Int.ediv_nonneg hza0 hd.le
              have hdLe : za / (2 ^ j.toNat : ℤ) ≤ za := int_ediv_le_self hza0 hd
              have hmod : (za / (2 ^ j.toNat : ℤ)) % (2 ^ ty.width.bits : ℤ) = za / (2 ^ j.toNat : ℤ) :=
                Int.emod_eq_of_lt hd0 (by omega)
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hmin, hra, hmod,
                Option.map_some, Option.some.injEq] at hfn; subst hfn
              have hIvl : ∀ l h', (some ((la / (2 ^ j.toNat : ℤ)), (ha / (2 ^ j.toNat : ℤ))) : Option (ℤ × ℤ)) = some (l, h') →
                  l ≤ za / (2 ^ j.toNat : ℤ) ∧ za / (2 ^ j.toNat : ℤ) ≤ h' := by
                intro l h' h; simp at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨Int.ediv_le_ediv hd hza1, Int.ediv_le_ediv hd hza2⟩
              cases hsp : euclidSplitAff (fastIvl m) (evalAffGo m facts fuel a).2 (2 ^ j.toNat : ℤ) with
              | none => exact ⟨fun l h' h => ⟨_, rfl, (hIvl l h' h).1, (hIvl l h' h).2⟩, hfb.2⟩
              | some qr =>
                obtain ⟨_, hQ, _⟩ := euclidSplitAff_sound hb hsp hFA
                exact htighten _ rfl _ _ hIvl hQ
          · exact hfb
        | _ => exact hfb
      | cutValue _ _ =>
        exact ⟨fun lo hi h => atomIvlOfFacts_sound hfs h hv, fun z hz => eval_atom_self (hz ▸ hv)⟩
      | _ => exact hfb
    | app3 f a b c =>
      cases f with
      | madLo ty =>
        simp only [evalAffGo]
        by_cases hcond : (inNonnegCap (evalAffGo m facts fuel a).1 (fullCap ty.width) &&
            inNonnegCap (evalAffGo m facts fuel b).1 (fullCap ty.width) &&
            inNonnegCap (evalAffGo m facts fuel c).1 (fullCap ty.width)) = true
        · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [Bool.and_eq_true] at hcond
          cases hA : (evalAffGo m facts fuel a).1 with
          | none => simp [inNonnegCap, hA] at hcond
          | some pa =>
          cases hB : (evalAffGo m facts fuel b).1 with
          | none => simp [inNonnegCap, hB] at hcond
          | some pb =>
          cases hC : (evalAffGo m facts fuel c).1 with
          | none => simp [inNonnegCap, hC] at hcond
          | some pc =>
            obtain ⟨la, ha⟩ := pa; obtain ⟨lb, hb'⟩ := pb; obtain ⟨lc, hc⟩ := pc
            simp only [inNonnegCap, hA, hB, hC, decide_eq_true_eq] at hcond
            obtain ⟨⟨⟨hla0, _⟩, ⟨hlb0, _⟩⟩, ⟨hlc0, _⟩⟩ := hcond
            dsimp only
            split_ifs with hcap
            · simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
              obtain ⟨va, hva, vb, hvb, vc, hvc, hfn⟩ := hv
              obtain ⟨hIvA, hFA0⟩ := ih a va hva
              obtain ⟨hIvB, hFB0⟩ := ih b vb hvb
              obtain ⟨hIvC, hFC0⟩ := ih c vc hvc
              obtain ⟨za, rfl, hza1, hza2⟩ := hIvA la ha hA
              obtain ⟨zb, rfl, hzb1, hzb2⟩ := hIvB lb hb' hB
              obtain ⟨zc, rfl, hzc1, hzc2⟩ := hIvC lc hc hC
              have hFA := hFA0 za rfl; have hFB := hFB0 zb rfl; have hFC := hFC0 zc rfl
              have hza0 : 0 ≤ za := le_trans hla0 hza1
              have hzb0 : 0 ≤ zb := le_trans hlb0 hzb1
              have hzc0 : 0 ≤ zc := le_trans hlc0 hzc1
              have hm1 : la * lb ≤ za * zb := mul_le_mul hza1 hzb1 hlb0 hza0
              have hm2 : za * zb ≤ ha * hb' := mul_le_mul hza2 hzb2 hzb0 (le_trans hza0 hza2)
              unfold fullCap at hcap
              have hprod0 : 0 ≤ za * zb := mul_nonneg hza0 hzb0
              have hmod : (za * zb + zc) % (2 ^ ty.width.bits : ℤ) = za * zb + zc :=
                Int.emod_eq_of_lt (by omega) (by omega)
              simp only [Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Fn3.eval, hmod,
                Option.map_some, Option.some.injEq] at hfn; subst hfn
              have hIvl : ∀ l h', (some (la * lb + lc, ha * hb' + hc) : Option (ℤ × ℤ)) = some (l, h') →
                  l ≤ za * zb + zc ∧ za * zb + zc ≤ h' := by
                intro l h' h; simp at h; obtain ⟨rfl, rfl⟩ := h; omega
              have hMadR (k : ℤ) (hk : zb = k) :
                  (meetIvl (some (la * k + lc, ha * k + hc)) (spanAffFacts (fastIvl m) facts (AffForm.plus ((evalAffGo m facts fuel a).2.scale k) (evalAffGo m facts fuel c).2 1)),
                    AffForm.plus ((evalAffGo m facts fuel a).2.scale k) (evalAffGo m facts fuel c).2 1) |> fun r =>
                  (∀ lo hi, r.1 = some (lo, hi) → ∃ z' : ℤ, (Val.int (za * zb + zc) : Val 𝕜) = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                  (∀ z' : ℤ, (Val.int (za * zb + zc) : Val 𝕜) = .int z' → r.2.eval env M0 = some z') := by
                subst hk
                have hF1 : ((evalAffGo m facts fuel a).2.scale zb).eval env M0 = some (za * zb) := by
                  have := AffForm.eval_scale zb hFA; simpa [mul_comm] using this
                have hF2 := AffForm.eval_plus 1 hF1 hFC
                simp only [one_mul] at hF2
                have hmR1 := mul_le_mul_of_nonneg_right hza1 hzb0
                have hmR2 := mul_le_mul_of_nonneg_right hza2 hzb0
                exact htighten _ rfl _ _ (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; omega) hF2
              have hMadL (k : ℤ) (hk : za = k) :
                  (meetIvl (some (k * lb + lc, k * hb' + hc)) (spanAffFacts (fastIvl m) facts (AffForm.plus ((evalAffGo m facts fuel b).2.scale k) (evalAffGo m facts fuel c).2 1)),
                    AffForm.plus ((evalAffGo m facts fuel b).2.scale k) (evalAffGo m facts fuel c).2 1) |> fun r =>
                  (∀ lo hi, r.1 = some (lo, hi) → ∃ z' : ℤ, (Val.int (za * zb + zc) : Val 𝕜) = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                  (∀ z' : ℤ, (Val.int (za * zb + zc) : Val 𝕜) = .int z' → r.2.eval env M0 = some z') := by
                subst hk
                have hF1 := AffForm.eval_scale za hFB
                have hF2 := AffForm.eval_plus 1 hF1 hFC
                simp only [one_mul] at hF2
                have hmL1 := mul_le_mul_of_nonneg_left hzb1 hza0
                have hmL2 := mul_le_mul_of_nonneg_left hzb2 hza0
                exact htighten _ rfl _ _ (fun l h' h => by simp at h; obtain ⟨rfl, rfl⟩ := h; omega) hF2
              cases b with
              | const k =>
                simp only [SymTerm.evalVal, Option.some.injEq] at hvb; injection hvb with hzk
                exact hMadR k hzk.symm
              | _ =>
                cases a with
                | const k =>
                  simp only [SymTerm.evalVal, Option.some.injEq] at hva; injection hva with hzk
                  exact hMadL k hzk.symm
                | _ => exact ⟨fun l h' h => ⟨_, rfl, (hIvl l h' h).1, (hIvl l h' h).2⟩, hfb.2⟩
            · exact hfb
        · simp only [hcond, Bool.not_false, ↓reduceIte]; exact hfb
      | selp =>
        simp only [evalAffGo]
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨vc, hvc, hbr⟩ := hv
        have hHull :
            (∀ lo hi, hullIvl (evalAffGo m facts fuel b).1 (evalAffGo m facts fuel c).1 = some (lo, hi) →
              ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
            (∀ z' : ℤ, v = .int z' → AffForm.eval env M0 ([(.app3 .selp a b c, 1)], 0) = some z') := by
          refine ⟨fun lo hi h => ?_, hfb.2⟩
          cases hb1 : (evalAffGo m facts fuel b).1 with
          | none => simp [hullIvl, hb1] at h
          | some pb =>
          cases hc1 : (evalAffGo m facts fuel c).1 with
          | none => simp [hullIvl, hb1, hc1] at h
          | some pc =>
            simp only [hullIvl, hb1, hc1, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            split_ifs at hbr
            · obtain ⟨zb, rfl, h1, h2⟩ := (ih b v hbr).1 _ _ hb1
              exact ⟨zb, rfl, le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _)⟩
            · obtain ⟨zc, rfl, h1, h2⟩ := (ih c v hbr).1 _ _ hc1
              exact ⟨zc, rfl, le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩
        cases a with
        | app2 g x y =>
          cases g with
          | setp cmp ty =>
            dsimp only
            split_ifs with hcap
            · simp only [Bool.and_eq_true] at hcap
              cases hX : (evalAffGo m facts fuel x).1 with
              | none => simp [inNonnegCap, hX] at hcap
              | some px =>
              cases hY : (evalAffGo m facts fuel y).1 with
              | none => simp [inNonnegCap, hY] at hcap
              | some py =>
                obtain ⟨lx, hx⟩ := px; obtain ⟨ly, hy⟩ := py
                simp only [inNonnegCap, hX, hY, decide_eq_true_eq] at hcap
                simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvc
                obtain ⟨vx, hvx, vy, hvy, hfn⟩ := hvc
                obtain ⟨hIvX, hFX0⟩ := ih x vx hvx
                obtain ⟨hIvY, hFY0⟩ := ih y vy hvy
                obtain ⟨zx, rfl, hzx1, hzx2⟩ := hIvX lx hx hX
                obtain ⟨zy, rfl, hzy1, hzy2⟩ := hIvY ly hy hY
                have hFX := hFX0 zx rfl; have hFY := hFY0 zy rfl
                have hzx0 : 0 ≤ zx := le_trans hcap.1.1 hzx1
                have hzy0 : 0 ≤ zy := le_trans hcap.2.1 hzy1
                have hzxC : zx < readCap ty := lt_of_le_of_lt hzx2 hcap.1.2
                have hzyC : zy < readCap ty := lt_of_le_of_lt hzy2 hcap.2.2
                have hvcEq : vc = .int (if cmp.eval zx zy then 1 else 0) := by
                  simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
                    Option.some.injEq] at hfn
                  have hpair : (if ty.basic = .s then (toSigned ty.width zx, toSigned ty.width zy) else (zx, zy)) = (zx, zy) := by
                    split_ifs with hs
                    · have hcx : zx < halfCap ty.width := by
                        unfold readCap at hzxC; simp only [hs, beq_self_eq_true, ↓reduceIte] at hzxC; exact hzxC
                      have hcy : zy < halfCap ty.width := by
                        unfold readCap at hzyC; simp only [hs, beq_self_eq_true, ↓reduceIte] at hzyC; exact hzyC
                      rw [toSigned_of_nonneg_lt ty.width hzx0 hcx, toSigned_of_nonneg_lt ty.width hzy0 hcy]
                    · rfl
                  rw [hpair] at hfn; exact hfn.symm
                have hPick (r : Bool) (hcmp : cmp.eval zx zy = r) :
                    (match r with | true => evalAffGo m facts fuel b | false => evalAffGo m facts fuel c) |> fun res =>
                      (∀ lo hi, res.1 = some (lo, hi) → ∃ z' : ℤ, v = .int z' ∧ lo ≤ z' ∧ z' ≤ hi) ∧
                      (∀ z' : ℤ, v = .int z' → res.2.eval env M0 = some z') := by
                  rw [hvcEq, hcmp] at hbr
                  cases r with
                  | true => simp only [↓reduceIte] at hbr; exact ih b v hbr
                  | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbr; exact ih c v hbr
                cases hci : cmpByIntervals cmp lx hx ly hy with
                | some r =>
                  have hr := hPick r (cmpByIntervals_sound hci ⟨hzx1, hzx2⟩ ⟨hzy1, hzy2⟩)
                  cases r <;> simpa only [hX, hY, hci] using hr
                | none =>
                  cases hcd : cmpByDiff (fastIvl m) facts cmp (evalAffGo m facts fuel x).2 (evalAffGo m facts fuel y).2 with
                  | some r =>
                    have hr := hPick r (cmpByDiff_sound hb hfs hcd hFX hFY)
                    cases r <;> simpa only [hX, hY, hci, hcd] using hr
                  | none => simp only [hci]; exact hHull
            · exact hHull
          | _ => exact hHull
        | _ => exact hHull
      | _ => exact hfb

private theorem evalVal_pbin_and_zero_left (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (vb : Val 𝕜) :
    Fn2.evalVal env M0 (.pbin .and) (.int 0) vb = some (.int 0) := by
  cases vb <;>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd]

private theorem evalVal_pbin_and_zero_right (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (va : Val 𝕜) :
    Fn2.evalVal env M0 (.pbin .and) va (.int 0) = some (.int 0) := by
  cases va <;>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd]

private theorem evalVal_pbin_or_one_left (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (vb : Val 𝕜) :
    Fn2.evalVal env M0 (.pbin .or) (.int 1) vb = some (.int 1) := by
  cases vb <;>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd]

private theorem evalVal_pbin_or_one_right (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (va : Val 𝕜) :
    Fn2.evalVal env M0 (.pbin .or) va (.int 1) = some (.int 1) := by
  cases va <;>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd]

private theorem isPureInt_sound {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) :
    ∀ {t : SymTerm} {v : Val 𝕜}, isPureInt m t = true → t.evalVal env M0 = some v → ∃ z : ℤ, v = .int z := by
  intro t
  induction t with
  | const z => intro v _ hv; simp only [SymTerm.evalVal, Option.some.injEq] at hv; exact ⟨z, hv.symm⟩
  | var w =>
    intro v hp hv
    simp only [isPureInt, Option.isSome_iff_exists] at hp
    obtain ⟨⟨lo, hi⟩, hfind⟩ := hp
    obtain ⟨z, hz, _, _⟩ := hb w lo hi hfind v hv
    exact ⟨z, hz⟩
  | unknown => intro _ hp _; simp [isPureInt] at hp
  | app1 f a iha =>
    intro v hp hv
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, hfn⟩ := hv
    cases f with
    | cvt _ _ _ _ _ =>
      obtain ⟨za, rfl⟩ := iha hp hva
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
      obtain ⟨r, _, rfl⟩ := hfn; exact ⟨r, rfl⟩
    | assumed _ =>
      obtain ⟨za, rfl⟩ := iha hp hva
      simp only [Fn1.evalVal, Option.some.injEq] at hfn; exact ⟨za, hfn.symm⟩
    | pnot =>
      obtain ⟨za, rfl⟩ := iha hp hva
      simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
      obtain ⟨r, _, rfl⟩ := hfn; exact ⟨r, rfl⟩
    | _ => simp [isPureInt] at hp
  | app2 f a b iha ihb =>
    intro v hp hv
    simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
    cases f with
    | ibin _ _ | shl _ | shr _ | setp _ _ | pbin _ =>
      simp only [isPureInt, Bool.and_eq_true] at hp
      obtain ⟨za, rfl⟩ := iha hp.1 hva
      obtain ⟨zb, rfl⟩ := ihb hp.2 hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
      obtain ⟨r, _, rfl⟩ := hfn; exact ⟨r, rfl⟩
    | _ => simp [isPureInt] at hp
  | app3 f a b c iha ihb ihc =>
    intro v hp hv
    cases f with
    | madLo _ =>
      simp only [isPureInt, Bool.and_eq_true] at hp
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, vc, hvc, hfn⟩ := hv
      obtain ⟨za, rfl⟩ := iha hp.1.1 hva
      obtain ⟨zb, rfl⟩ := ihb hp.1.2 hvb
      obtain ⟨zc, rfl⟩ := ihc hp.2 hvc
      simp only [Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hfn
      obtain ⟨r, _, rfl⟩ := hfn; exact ⟨r, rfl⟩
    | selp =>
      simp only [isPureInt, Bool.and_eq_true] at hp
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨vc, _, hbr⟩ := hv
      split_ifs at hbr
      · exact ihb hp.1.2 hbr
      · exact ihc hp.2 hbr
    | _ => simp [isPureInt] at hp

private theorem isNonnegIntTerm_sound {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) {x : SymTerm} {v : Val 𝕜}
    (hnn : isNonnegIntTerm m x = true) (hv : x.evalVal env M0 = some v) :
    ∃ z : ℤ, v = .int z ∧ 0 ≤ z := by
  cases x with
  | const c =>
    simp only [isNonnegIntTerm, decide_eq_true_eq] at hnn
    simp only [SymTerm.evalVal, Option.some.injEq] at hv
    exact ⟨c, hv.symm, hnn⟩
  | app2 f a b =>
    cases f with
    | ibin op ty =>
      simp only [isNonnegIntTerm, Bool.and_eq_true] at hnn
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
      obtain ⟨za, rfl⟩ := isPureInt_sound hb hnn.1 hva
      obtain ⟨zb, rfl⟩ := isPureInt_sound hb hnn.2 hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_eq_some_iff] at hfn
      obtain ⟨r, ⟨r0, _, rfl⟩, rfl⟩ := hfn
      exact ⟨r0 % 2 ^ ty.width.bits, rfl, Int.emod_nonneg _ (by positivity)⟩
    | shl ty =>
      simp only [isNonnegIntTerm, Bool.and_eq_true] at hnn
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
      obtain ⟨za, rfl⟩ := isPureInt_sound hb hnn.1 hva
      obtain ⟨zb, rfl⟩ := isPureInt_sound hb hnn.2 hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq] at hfn
      exact ⟨_, hfn.symm, Int.emod_nonneg _ (by positivity)⟩
    | shr ty =>
      simp only [isNonnegIntTerm, Bool.and_eq_true] at hnn
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
      obtain ⟨za, rfl⟩ := isPureInt_sound hb hnn.1 hva
      obtain ⟨zb, rfl⟩ := isPureInt_sound hb hnn.2 hvb
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq] at hfn
      exact ⟨_, hfn.symm, Int.emod_nonneg _ (by positivity)⟩
    | _ => simp [isNonnegIntTerm] at hnn
  | app3 f a b c =>
    cases f with
    | madLo ty =>
      simp only [isNonnegIntTerm, Bool.and_eq_true] at hnn
      simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
      obtain ⟨va, hva, vb, hvb, vc, hvc, hfn⟩ := hv
      obtain ⟨za, rfl⟩ := isPureInt_sound hb hnn.1.1 hva
      obtain ⟨zb, rfl⟩ := isPureInt_sound hb hnn.1.2 hvb
      obtain ⟨zc, rfl⟩ := isPureInt_sound hb hnn.2 hvc
      simp only [Fn3.evalVal, Fn3.isData, Bool.false_eq_true, ↓reduceIte, Fn3.eval,
        Option.map_some, Option.some.injEq] at hfn
      exact ⟨_, hfn.symm, Int.emod_nonneg _ (by positivity)⟩
    | _ => simp [isNonnegIntTerm] at hnn
  | _ => simp [isNonnegIntTerm] at hnn

private theorem evalVal_pbin_and_eq_one {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {va vb : Val 𝕜}
    (h : Fn2.evalVal env M0 (.pbin .and) va vb = some (.int 1)) :
    va = .int 1 ∧ vb = .int 1 := by
  cases va with
  | int za =>
    cases vb with
    | int zb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq, Val.int.injEq] at h
      by_cases h1 : (za == 1 && zb == 1) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact ⟨by rw [h1.1], by rw [h1.2]⟩
      · simp [h1] at h
    | _ =>
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
        Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
  | _ =>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h

private theorem evalVal_pbin_and_ne_one_left {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {va vb v : Val 𝕜} (hne : va ≠ .int 1)
    (h : Fn2.evalVal env M0 (.pbin .and) va vb = some v) : v = .int 0 := by
  cases va with
  | int za =>
    cases vb with
    | int zb =>
      simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
        Option.map_some, Option.some.injEq] at h
      have hza : (za == 1) = false := beq_false_of_ne (fun heq => hne (by rw [heq]))
      simp [hza] at h; exact h.symm
    | _ =>
      simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
        Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
      exact h.symm
  | _ =>
    simp [Fn2.evalVal, Fn2.isData, Fn2.eval, Fn2.instr, Scratch.run, exec, Scratch.thread,
      Scratch.regs, Scratch.r, Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd] at h
    exact h.symm

private theorem extractTermBounds_sound {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hb : IntBndsHold m env) :
    ∀ {a x : SymTerm} {lo hi : ℤ},
      (x, lo, hi) ∈ extractTermBounds m a →
      a.evalVal env M0 = some (.int 1) →
      ∃ z : ℤ, x.evalVal env M0 = some (.int z) ∧ lo ≤ z ∧ z ≤ hi := by
  intro a
  induction a with
  | app2 f a1 a2 ih1 ih2 =>
    intro x lo hi hmem hv
    cases f with
    | pbin op =>
      cases op with
      | and =>
        simp only [extractTermBounds, List.mem_append] at hmem
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨v1, hv1, v2, hv2, hfn⟩ := hv
        obtain ⟨rfl, rfl⟩ := evalVal_pbin_and_eq_one hfn
        rcases hmem with h1 | h2
        · exact ih1 h1 hv1
        · exact ih2 h2 hv2
      | _ => simp [extractTermBounds] at hmem
    | setp cmp ty =>
      cases cmp with
      | lt =>
        cases a2 with
        | const K =>
          simp only [extractTermBounds] at hmem
          split_ifs at hmem with hc
          · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
            obtain ⟨rfl, rfl, rfl⟩ := hmem
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨hns, _⟩, _⟩, hnn⟩ := hc
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨vx, hvx, vK, hvK, hfn⟩ := hv
            simp only [Option.some.injEq] at hvK; subst hvK
            obtain ⟨z, rfl, hz0⟩ := isNonnegIntTerm_sound hb hnn hvx
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
              hns, Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
            have hzLt : z < K := by
              by_contra hge
              have : Cmp.lt.eval z K = false := by simp [Cmp.eval]; omega
              rw [this] at hfn; simp at hfn
            exact ⟨z, hvx, hz0, by omega⟩
          · simp at hmem
        | _ => simp [extractTermBounds] at hmem
      | le =>
        cases a2 with
        | const K =>
          simp only [extractTermBounds] at hmem
          split_ifs at hmem with hc
          · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
            obtain ⟨rfl, rfl, rfl⟩ := hmem
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨hns, _⟩, _⟩, hnn⟩ := hc
            simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
            obtain ⟨vx, hvx, vK, hvK, hfn⟩ := hv
            simp only [Option.some.injEq] at hvK; subst hvK
            obtain ⟨z, rfl, hz0⟩ := isNonnegIntTerm_sound hb hnn hvx
            simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
              hns, Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
            have hzLe : z ≤ hi := by
              by_contra hgt
              have : Cmp.le.eval z hi = false := by simp [Cmp.eval]; omega
              rw [this] at hfn; simp at hfn
            exact ⟨z, hvx, hz0, hzLe⟩
          · simp at hmem
        | _ => simp [extractTermBounds] at hmem
      | _ => simp [extractTermBounds] at hmem
    | _ => simp [extractTermBounds] at hmem
  | _ => intro _ _ _ hmem _; simp [extractTermBounds] at hmem

private theorem fn2_evalVal_upd_hole {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {idx : Nat} {val : Val 𝕜}
    (f : Fn2) (u v : Val 𝕜) :
    f.evalVal (fun w => if w = .hole idx then some val else env w) M0 u v = f.evalVal env M0 u v := by
  cases f with
  | initElem t wd =>
    cases u <;> cases v <;> rfl
  | carried _ _ _ | cutValue _ _ | readOf _ _ _ =>
    cases u <;> cases v <;> simp [Fn2.evalVal]
  | _ =>
    cases u <;> cases v <;> rfl

private theorem evalVal_upd_hole_eq {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {idx : Nat} {val : Val 𝕜} :
    ∀ {t : SymTerm}, varFreeSimple (.hole idx) t = true →
      t.evalVal (fun w => if w = .hole idx then some val else env w) M0 = t.evalVal env M0 := by
  intro t
  induction t with
  | const _ | unknown => intro _; rfl
  | var w =>
    intro h
    simp only [varFreeSimple, bne_iff_ne, ne_eq] at h
    simp [SymTerm.evalVal, h]
  | app1 f a iha =>
    intro h; simp only [varFreeSimple] at h
    simp only [SymTerm.evalVal, iha h]
  | app2 f a b iha ihb =>
    intro h; simp only [varFreeSimple, Bool.and_eq_true] at h
    simp only [SymTerm.evalVal, iha h.1, ihb h.2]
    cases a.evalVal env M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
    cases b.evalVal env M0 <;> simp only [Option.bind_none, Option.bind_some]
    exact fn2_evalVal_upd_hole f _ _
  | app3 f a b c iha ihb ihc =>
    intro h
    cases f with
    | familyReadOf _ _ _ | wgElemOf _ _ _ | reduce _ _ | substHoles _ => simp [varFreeSimple] at h
    | selp =>
      simp only [varFreeSimple, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]
    | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
      simp only [varFreeSimple, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]

private theorem evalVal_replaceTerm_hole {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {x : SymTerm} {idx : Nat} {vx : Val 𝕜} (hx : x.evalVal env M0 = some vx) :
    ∀ {t : SymTerm}, varFreeSimple (.hole idx) t = true →
      (replaceTerm x (.var (.hole idx)) t).evalVal
        (fun w => if w = .hole idx then some vx else env w) M0 = t.evalVal env M0 := by
  intro t
  induction t with
  | const _ | unknown =>
    intro h; simp only [replaceTerm]; split_ifs with heq
    · have hEq : _ = x := symTermEq_eq heq
      rw [hEq, hx]; simp [SymTerm.evalVal]
    · rfl
  | var w =>
    intro h; simp only [replaceTerm]; split_ifs with heq
    · have hEq : SymTerm.var w = x := symTermEq_eq heq
      rw [hEq, hx]; simp [SymTerm.evalVal]
    · exact evalVal_upd_hole_eq h
  | app1 f a iha =>
    intro h; simp only [replaceTerm]; split_ifs with heq
    · have hEq : SymTerm.app1 f a = x := symTermEq_eq heq
      rw [hEq, hx]; simp [SymTerm.evalVal]
    · simp only [varFreeSimple] at h
      simp only [SymTerm.evalVal, iha h]
  | app2 f a b iha ihb =>
    intro h; simp only [replaceTerm]; split_ifs with heq
    · have hEq : SymTerm.app2 f a b = x := symTermEq_eq heq
      rw [hEq, hx]; simp [SymTerm.evalVal]
    · simp only [varFreeSimple, Bool.and_eq_true] at h
      simp only [SymTerm.evalVal, iha h.1, ihb h.2]
      cases a.evalVal env M0 <;> simp only [Option.bind_eq_bind, Option.bind_none, Option.bind_some]
      cases b.evalVal env M0 <;> simp only [Option.bind_none, Option.bind_some]
      exact fn2_evalVal_upd_hole f _ _
  | app3 f a b c iha ihb ihc =>
    intro h; simp only [replaceTerm]; split_ifs with heq
    · have hEq : SymTerm.app3 f a b c = x := symTermEq_eq heq
      rw [hEq, hx]; simp [SymTerm.evalVal]
    · cases f with
      | familyReadOf _ _ _ | wgElemOf _ _ _ | reduce _ _ | substHoles _ => simp [varFreeSimple] at h
      | selp =>
        simp only [varFreeSimple, Bool.and_eq_true] at h
        simp only [SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]
      | bfe _ | madLo _ | madWide _ | prmt | ffma _ _ | ffmaMix _ _ _ =>
        simp only [varFreeSimple, Bool.and_eq_true] at h
        simp only [SymTerm.evalVal, iha h.1.1, ihb h.1.2, ihc h.2]

private theorem affForm_eval_upd_hole_eq {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {idx : Nat} {val : Val 𝕜}
    {F : AffForm} (hfree : F.1.all (fun p => varFreeSimple (.hole idx) p.1) = true) :
    F.eval (fun w => if w = .hole idx then some val else env w) M0 = F.eval env M0 := by
  rcases F with ⟨ts, c⟩
  unfold AffForm.eval
  suffices h : ∀ (acc : ℤ) (xs : List (SymTerm × ℤ)),
      xs.all (fun p => varFreeSimple (.hole idx) p.1) = true →
      xs.foldlM (affStep (fun w => if w = .hole idx then some val else env w) M0) acc =
        xs.foldlM (affStep env M0) acc from h c ts hfree
  intro acc xs hxs
  induction xs generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨tm, coeff⟩
    simp only [List.all_cons, Bool.and_eq_true] at hxs
    simp only [List.foldlM_cons, affStep, evalVal_upd_hole_eq hxs.1]
    cases tm.evalVal env M0 with
    | none => rfl
    | some v => cases v with
      | int z => exact ih (acc + coeff * z) hxs.2
      | _ => rfl

theorem evalCondAffGo_sound {M0 : Mem 𝕜} (fuel : Nat) :
    ∀ (cFuel : Nat) (env : Var → Option (Val 𝕜)) (c : SymTerm) {m : IntBndMap} {facts : List AffForm} {r : Bool},
      IntBndsHold m env → AffFactsHold facts env M0 →
      evalCondAffGo m facts fuel cFuel c = some r →
      ∀ v, c.evalVal env M0 = some v → v = .int (if r then 1 else 0)
  | 0, _, _, _, _, _, _, _, h, _, _ => by simp [evalCondAffGo] at h
  | cFuel + 1, env, c, m, facts, r, hb, hfs, h, v, hv => by
    cases c with
    | const z =>
      simp only [SymTerm.evalVal, Option.some.injEq] at hv; subst hv
      unfold evalCondAffGo at h
      by_cases h1 : (z == 1) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
        have := beq_iff_eq.mp h1; subst this; rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h0 : (z == 0) = true
        · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
          have := beq_iff_eq.mp h0; subst this; rfl
        · simp [h0] at h
    | var _ | unknown => simp [evalCondAffGo] at h
    | app1 f a =>
      cases f with
      | pnot =>
        simp only [evalCondAffGo, Option.map_eq_some_iff] at h
        obtain ⟨ra, hra, rfl⟩ := h
        simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨va, hva, hfn⟩ := hv
        have hvaEq := evalCondAffGo_sound fuel cFuel env a hb hfs hra va hva; subst hvaEq
        simp only [Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval, Option.map_some,
          Option.some.injEq] at hfn; subst hfn
        cases ra <;> rfl
      | _ => simp [evalCondAffGo] at h
    | app2 f a b =>
      cases f with
      | pbin op =>
        cases op with
        | and =>
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
          simp only [evalCondAffGo] at h
          cases ha : evalCondAffGo m facts fuel cFuel a with
          | some ra =>
            have hA := evalCondAffGo_sound fuel cFuel env a hb hfs ha va hva; subst hA
            cases ra with
            | false =>
              simp only [ha, Option.some.injEq] at h; subst h
              simp only [Bool.false_eq_true, ↓reduceIte] at hfn
              rw [evalVal_pbin_and_zero_left] at hfn
              injection hfn with hEq; exact hEq.symm
            | true =>
              simp only [ha] at h
              have hB := evalCondAffGo_sound fuel cFuel env b hb hfs h vb hvb; subst hB
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
                Option.some.injEq] at hfn; subst hfn
              cases r <;> rfl
          | none =>
            simp only [ha] at h
            cases hb' : evalCondAffGo m facts fuel cFuel b with
            | some rb =>
              cases rb with
              | false =>
                simp only [hb', Option.some.injEq] at h; subst h
                have hB := evalCondAffGo_sound fuel cFuel env b hb hfs hb' vb hvb; subst hB
                simp only [Bool.false_eq_true, ↓reduceIte] at hfn
                rw [evalVal_pbin_and_zero_right] at hfn
                injection hfn with hEq; exact hEq.symm
              | true =>
                simp only [hb'] at h
                cases htb : extractTermBounds m a with
                | nil => simp [htb] at h
                | cons p rest =>
                  rcases p with ⟨x, lo, hi⟩
                  simp only [htb] at h
                  split_ifs at h with hchk
                  simp only [Option.some.injEq] at h; subst h
                  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                  obtain ⟨hfr, hrepl⟩ := hchk
                  by_cases hva1 : va = .int 1
                  · subst hva1
                    obtain ⟨zx, hzx, hlo, hhi⟩ := extractTermBounds_sound hb (htb ▸ List.mem_cons_self ..) hva
                    let env' : Var → Option (Val 𝕜) := fun w => if w = .hole 900000 then some (.int zx) else env w
                    simp only [freshVarFor, Bool.and_eq_true, beq_iff_eq] at hfr
                    have hbm' : IntBndsHold (m.set (.hole 900000) lo hi) env' := by
                      intro w lw hw hfind val hval
                      unfold IntBndMap.set IntBndMap.find at hfind
                      simp only [List.find?_cons] at hfind
                      by_cases hwH : w = .hole 900000
                      · subst hwH
                        simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
                        obtain ⟨rfl, rfl⟩ := hfind
                        simp only [env', ↓reduceIte, Option.some.injEq] at hval
                        subst hval; exact ⟨zx, rfl, hlo, hhi⟩
                      · have hne : (Var.hole 900000 == w) = false := beq_false_of_ne (Ne.symm hwH)
                        simp only [hne] at hfind
                        simp only [env', hwH, ↓reduceIte] at hval
                        exact hb w lw hw hfind val hval
                    have hfs' : AffFactsHold facts env' M0 := by
                      intro F hF
                      have hFfr := List.all_eq_true.mp hfr.2 F hF
                      rw [affForm_eval_upd_hole_eq hFfr]; exact hfs F hF
                    have hvb' : (replaceTerm x (.var (.hole 900000)) b).evalVal env' M0 = some vb := by
                      rw [evalVal_replaceTerm_hole hzx hfr.1.2, hvb]
                    have hB0 := evalCondAffGo_sound fuel cFuel env' (replaceTerm x (.var (.hole 900000)) b) hbm' hfs' hrepl vb hvb'
                    simp only [Bool.false_eq_true, ↓reduceIte] at hB0 ⊢; subst hB0
                    rw [evalVal_pbin_and_zero_right] at hfn
                    injection hfn with hEq; exact hEq.symm
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact evalVal_pbin_and_ne_one_left hva1 hfn
            | none =>
              simp only [hb'] at h
              cases htb : extractTermBounds m a with
              | nil => simp [htb] at h
              | cons p rest =>
                rcases p with ⟨x, lo, hi⟩
                simp only [htb] at h
                split_ifs at h with hchk
                simp only [Option.some.injEq] at h; subst h
                simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                obtain ⟨hfr, hrepl⟩ := hchk
                by_cases hva1 : va = .int 1
                · subst hva1
                  obtain ⟨zx, hzx, hlo, hhi⟩ := extractTermBounds_sound hb (htb ▸ List.mem_cons_self ..) hva
                  let env' : Var → Option (Val 𝕜) := fun w => if w = .hole 900000 then some (.int zx) else env w
                  simp only [freshVarFor, Bool.and_eq_true, beq_iff_eq] at hfr
                  have hbm' : IntBndsHold (m.set (.hole 900000) lo hi) env' := by
                    intro w lw hw hfind val hval
                    unfold IntBndMap.set IntBndMap.find at hfind
                    simp only [List.find?_cons] at hfind
                    by_cases hwH : w = .hole 900000
                    · subst hwH
                      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hfind
                      obtain ⟨rfl, rfl⟩ := hfind
                      simp only [env', ↓reduceIte, Option.some.injEq] at hval
                      subst hval; exact ⟨zx, rfl, hlo, hhi⟩
                    · have hne : (Var.hole 900000 == w) = false := beq_false_of_ne (Ne.symm hwH)
                      simp only [hne] at hfind
                      simp only [env', hwH, ↓reduceIte] at hval
                      exact hb w lw hw hfind val hval
                  have hfs' : AffFactsHold facts env' M0 := by
                    intro F hF
                    have hFfr := List.all_eq_true.mp hfr.2 F hF
                    rw [affForm_eval_upd_hole_eq hFfr]; exact hfs F hF
                  have hvb' : (replaceTerm x (.var (.hole 900000)) b).evalVal env' M0 = some vb := by
                    rw [evalVal_replaceTerm_hole hzx hfr.1.2, hvb]
                  have hB0 := evalCondAffGo_sound fuel cFuel env' (replaceTerm x (.var (.hole 900000)) b) hbm' hfs' hrepl vb hvb'
                  simp only [Bool.false_eq_true, ↓reduceIte] at hB0 ⊢; subst hB0
                  rw [evalVal_pbin_and_zero_right] at hfn
                  injection hfn with hEq; exact hEq.symm
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact evalVal_pbin_and_ne_one_left hva1 hfn
        | or =>
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
          simp only [evalCondAffGo] at h
          cases ha : evalCondAffGo m facts fuel cFuel a with
          | some ra =>
            have hA := evalCondAffGo_sound fuel cFuel env a hb hfs ha va hva; subst hA
            cases ra with
            | true =>
              simp only [ha, Option.some.injEq] at h; subst h
              simp only [↓reduceIte] at hfn
              rw [evalVal_pbin_or_one_left] at hfn
              injection hfn with hEq; exact hEq.symm
            | false =>
              simp only [ha] at h
              have hB := evalCondAffGo_sound fuel cFuel env b hb hfs h vb hvb; subst hB
              simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
                Option.some.injEq] at hfn; subst hfn
              cases r <;> rfl
          | none =>
            simp only [ha] at h
            cases hb' : evalCondAffGo m facts fuel cFuel b with
            | some rb =>
              cases rb with
              | true =>
                simp only [hb', Option.some.injEq] at h; subst h
                have hB := evalCondAffGo_sound fuel cFuel env b hb hfs hb' vb hvb; subst hB
                simp only [↓reduceIte] at hfn
                rw [evalVal_pbin_or_one_right] at hfn
                injection hfn with hEq; exact hEq.symm
              | false => simp [hb'] at h
            | none => simp [hb'] at h
        | xor => simp [evalCondAffGo] at h
      | setp cmp ty =>
        simp only [evalCondAffGo] at h
        split_ifs at h with hcap
        simp only [Bool.and_eq_true] at hcap
        cases hA : (evalAffGo m facts fuel a).1 with
        | none => simp [inNonnegCap, hA] at hcap
        | some pa =>
        cases hB : (evalAffGo m facts fuel b).1 with
        | none => simp [inNonnegCap, hB] at hcap
        | some pb =>
          obtain ⟨la, ha⟩ := pa; obtain ⟨lb, hb'⟩ := pb
          simp only [inNonnegCap, hA, hB, decide_eq_true_eq] at hcap
          simp only [hA, hB] at h
          simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
          obtain ⟨va, hva, vb, hvb, hfn⟩ := hv
          obtain ⟨hIvA, hFA0⟩ := evalAffGo_sound hb hfs fuel a va hva
          obtain ⟨hIvB, hFB0⟩ := evalAffGo_sound hb hfs fuel b vb hvb
          obtain ⟨za, rfl, hza1, hza2⟩ := hIvA la ha hA
          obtain ⟨zb, rfl, hzb1, hzb2⟩ := hIvB lb hb' hB
          have hFA := hFA0 za rfl; have hFB := hFB0 zb rfl
          have hza0 : 0 ≤ za := le_trans hcap.1.1 hza1
          have hzb0 : 0 ≤ zb := le_trans hcap.2.1 hzb1
          have hzaC : za < readCap ty := lt_of_le_of_lt hza2 hcap.1.2
          have hzbC : zb < readCap ty := lt_of_le_of_lt hzb2 hcap.2.2
          simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
            Option.some.injEq] at hfn
          have hpair : (if ty.basic = .s then (toSigned ty.width za, toSigned ty.width zb) else (za, zb)) = (za, zb) := by
            split_ifs with hs
            · have hca : za < halfCap ty.width := by
                unfold readCap at hzaC; simp only [hs, beq_self_eq_true, ↓reduceIte] at hzaC; exact hzaC
              have hcb : zb < halfCap ty.width := by
                unfold readCap at hzbC; simp only [hs, beq_self_eq_true, ↓reduceIte] at hzbC; exact hzbC
              rw [toSigned_of_nonneg_lt ty.width hza0 hca, toSigned_of_nonneg_lt ty.width hzb0 hcb]
            · rfl
          rw [hpair] at hfn; subst hfn
          have hcmpEq : cmp.eval za zb = r := by
            cases hci : cmpByIntervals cmp la ha lb hb' with
            | some r' =>
              simp only [hci, Option.some.injEq] at h; subst h
              exact cmpByIntervals_sound hci ⟨hza1, hza2⟩ ⟨hzb1, hzb2⟩
            | none =>
              simp only [hci] at h
              exact cmpByDiff_sound hb hfs h hFA hFB
          rw [hcmpEq]
      | _ => simp [evalCondAffGo] at h
    | app3 _ _ _ _ => simp [evalCondAffGo] at h

theorem evalCondAff_sound {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (fuel : Nat) (c : SymTerm) :
    ∀ {m : IntBndMap} {facts : List AffForm} {r : Bool},
      IntBndsHold m env → AffFactsHold facts env M0 →
      evalCondAff m facts fuel c = some r →
      ∀ v, c.evalVal env M0 = some v → v = .int (if r then 1 else 0) :=
  fun hb hfs h v hv => evalCondAffGo_sound fuel 64 env c hb hfs h v hv

end Soundness

/-! ## 4. Piecewise Partitioning (`CondSplit`), Dead-Branch & Loop/Guard Fact Rules -/

/-- Recursive piecewise-range split tree for checking integer conditions across segmented domains
(e.g., splitting `k ∈ [0, 127]` into 4 segments of 32, or `param[444]` into `[2,3]` vs `[4,128]`). -/
inductive CondSplit
  | leaf (fuel : Nat)
  | split (v : Var) (segs : List (ℤ × ℤ × CondSplit))
  deriving Repr

/-- Verify that `segs` covers every integer in `[cur, hi]`. -/
def checkSegsCover (cur hi : ℤ) : List (ℤ × ℤ × CondSplit) → Bool
  | [] => decide (hi < cur)
  | (a, b, _) :: rest => decide (a ≤ cur ∧ a ≤ b) && checkSegsCover (b + 1) hi rest

/-- Check whether any affine fact in `facts` has upper bound `< 0` under `m` (unreachable domain). -/
def factsUnsat (m : IntBndMap) (facts : List AffForm) : Bool :=
  facts.any fun E => match spanAff (fastIvl m) E with | some (_, hi) => decide (hi < 0) | none => false

mutual
/-- Kernel-reducible checker verifying `c` evaluates to `r` across every leaf of `sp`. -/
def checkCondSplit (m : IntBndMap) (facts : List AffForm) (c : SymTerm) (r : Bool) : CondSplit → Bool
  | .leaf fuel => factsUnsat m facts || (evalCondAff m facts fuel c == some r)
  | .split v segs =>
    match m.find v with
    | none => false
    | some (lo, hi) =>
      !segs.isEmpty && checkSegsCover lo hi segs && checkCondSplitSegs m facts c r v segs

def checkCondSplitSegs (m : IntBndMap) (facts : List AffForm) (c : SymTerm) (r : Bool) (v : Var) :
    List (ℤ × ℤ × CondSplit) → Bool
  | [] => true
  | (a, b, sub) :: rest =>
    checkCondSplit (m.set v a b) facts c r sub && checkCondSplitSegs m facts c r v rest
end

/-- Affine fact `trips - iter d - 1 ≥ 0` produced from `evalAffGo` on loop trip count `trips`. -/
def tripLtFact (m : IntBndMap) (facts : List AffForm) (fuel : Nat) (d : Nat) (trips : SymTerm) : AffForm :=
  AffForm.plus (AffForm.plus (evalAffGo m facts fuel trips).2 ([(.var (.iter d), 1)], 0) (-1)) ([], -1) 1

/-- Affine fact `a - d * (a / d) ≥ 0` for non-negative Euclidean division. -/
def euclidDivGeFact (ty : ITy) (a : SymTerm) (d : ℤ) : AffForm :=
  ([(a, 1), (.app2 (.ibin .div ty) a (.const d), -d)], 0)

section SplitAndDeadBranch

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem IntBndsHold.set {m : IntBndMap} {env : Var → Option (Val 𝕜)} {v : Var} {lo hi : ℤ}
    (hm : IntBndsHold m env)
    (hv : ∀ val, env v = some val → ∃ z : ℤ, val = .int z ∧ lo ≤ z ∧ z ≤ hi) :
    IntBndsHold (m.set v lo hi) env := by
  intro w lw hw hfind val hval
  unfold IntBndMap.set IntBndMap.find at hfind
  simp only [List.find?_cons] at hfind
  cases hvw : (v == w) with
  | true =>
    have heq : v = w := beq_iff_eq.mp hvw
    subst heq
    simp only [hvw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
    obtain ⟨rfl, rfl⟩ := hfind
    exact hv val hval
  | false =>
    simp only [hvw] at hfind
    exact hm w lw hw hfind val hval

theorem IntBndsHold_nil (env : Var → Option (Val 𝕜)) : IntBndsHold [] env := by
  intro _ _ _ h; cases h

theorem IntBndsHold_summaryBnds {S : KernelNumericsSummary} {extra : IntBndMap}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hp : S.ParamsWithin env M0) (hex : IntBndsHold extra env) :
    IntBndsHold (summaryBnds S extra) env := by
  intro v lo hi hfind val hval
  unfold summaryBnds IntBndMap.find at hfind
  rw [List.append_assoc, List.find?_append] at hfind
  cases h1 : extra.find? (fun p => p.1 == v) with
  | some p =>
    obtain ⟨vp, lp, hp'⟩ := p
    simp only [h1, Option.some_or, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
    obtain ⟨rfl, rfl⟩ := hfind
    exact hex v lp hp' (by simp [IntBndMap.find, h1]) val hval
  | none =>
    simp only [h1, Option.none_or, List.find?_append] at hfind
    cases h2 : (S.intParams.map fun (o, wd, l, h) => (Var.param o wd, l, h)).find? (fun p => p.1 == v) with
    | some p =>
      obtain ⟨vp, lp, hp'⟩ := p
      simp only [h2, Option.some_or, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨rfl, rfl⟩ := hfind
      have hmem := List.mem_of_find?_eq_some h2
      have hvEq : vp = v := beq_iff_eq.mp (by simpa using List.find?_some h2)
      obtain ⟨⟨off, wd, l, h⟩, _, hpEq⟩ := List.mem_map.mp hmem
      have hvParam : v = .param off wd := by rw [← hvEq]; injection hpEq with hvP; exact hvP.symm
      subst hvParam
      have hRange : S.intParamRange off wd = some (lp, hp') := by
        unfold KernelNumericsSummary.intParamRange
        have hmapFind : ∀ (xs : List (Nat × Width × ℤ × ℤ)),
            (xs.map fun (o, w, l, h) => (Var.param o w, l, h)).find? (fun q => q.1 == Var.param off wd) =
            (xs.find? fun (o, w, _, _) => o == off && w == wd).map fun (_, _, l, h) => (Var.param off wd, l, h) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x rest ih =>
            obtain ⟨o, w, l', h'⟩ := x
            simp only [List.map_cons, List.find?_cons]
            by_cases he : o = off ∧ w = wd
            · obtain ⟨rfl, rfl⟩ := he; simp
            · have hb1 : (Var.param o w == Var.param off wd) = false := by
                simp only [beq_eq_false_iff_ne, ne_eq, Var.param.injEq]; exact he
              have hb2 : (o == off && w == wd) = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
              simp only [hb1, hb2]; exact ih
        rw [hmapFind] at h2
        cases hf : S.intParams.find? (fun (o, w, _, _) => o == off && w == wd) with
        | none => simp [hf] at h2
        | some q =>
          simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
          simp only [Option.map_some, h2.2]
      exact hp.2.1 off wd lp hp' hRange val hval
    | none =>
      simp only [h2, Option.none_or] at hfind
      cases h3 : (S.sregRanges.map fun (r, l, h) => (Var.sreg r, l, h)).find? (fun p => p.1 == v) with
      | none => simp [h3] at hfind
      | some p =>
        obtain ⟨vp, lp, hp'⟩ := p
        simp only [h3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfind
        obtain ⟨rfl, rfl⟩ := hfind
        have hmem := List.mem_of_find?_eq_some h3
        have hvEq : vp = v := beq_iff_eq.mp (by simpa using List.find?_some h3)
        obtain ⟨⟨r, l, h⟩, hrMem, hpEq⟩ := List.mem_map.mp hmem
        simp only [Prod.mk.injEq] at hpEq
        obtain ⟨hrEq, hlEq, hhEq⟩ := hpEq
        have hvSreg : v = .sreg r := by rw [← hvEq, ← hrEq]
        subst hvSreg; subst hlEq; subst hhEq
        exact hp.2.2.1 r l h hrMem val hval

theorem IntBndsHold_tid {m : IntBndMap} {env : Var → Option (Val 𝕜)} {ntid : Nat}
    (hm : IntBndsHold m env) (ht : ThreadIn ntid env) :
    IntBndsHold (m.set .tid 0 ((ntid : ℤ) - 1)) env := by
  apply hm.set
  intro val hval
  obtain ⟨t, htEq, h0, hlt⟩ := ht
  rw [htEq, Option.some.injEq] at hval; subst hval
  exact ⟨t, rfl, h0, by omega⟩

theorem IntBndsHold_iter {m : IntBndMap} {env : Var → Option (Val 𝕜)} {d : Nat} {k lo hi : ℤ}
    (hm : IntBndsHold m env) (hk : env (.iter d) = some (.int k)) (h1 : lo ≤ k) (h2 : k ≤ hi) :
    IntBndsHold (m.set (.iter d) lo hi) env := by
  apply hm.set
  intro val hval
  rw [hk, Option.some.injEq] at hval; subst hval
  exact ⟨k, rfl, h1, h2⟩

theorem AffFactsHold_nil (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) :
    AffFactsHold ([] : List AffForm) env M0 := by
  intro _ h; cases h

theorem AffFactsHold_cons {F : AffForm} {fs : List AffForm} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hF : ∃ z, F.eval env M0 = some z ∧ 0 ≤ z) (hfs : AffFactsHold fs env M0) :
    AffFactsHold (F :: fs) env M0 := by
  intro E hE
  rcases List.mem_cons.mp hE with rfl | hmem
  · exact hF
  · exact hfs E hmem

private theorem checkSegsCover_mem {cur hi z : ℤ} {segs : List (ℤ × ℤ × CondSplit)}
    (hcov : checkSegsCover cur hi segs = true) (hlo : cur ≤ z) (hhi : z ≤ hi) :
    ∃ a b sub, (a, b, sub) ∈ segs ∧ a ≤ z ∧ z ≤ b := by
  induction segs generalizing cur with
  | nil =>
    simp only [checkSegsCover, decide_eq_true_eq] at hcov; omega
  | cons seg rest ih =>
    obtain ⟨a, b, sub⟩ := seg
    simp only [checkSegsCover, Bool.and_eq_true, decide_eq_true_eq] at hcov
    by_cases hzb : z ≤ b
    · exact ⟨a, b, sub, List.mem_cons_self .., le_trans hcov.1.1 hlo, hzb⟩
    · obtain ⟨a', b', sub', hmem, h1, h2⟩ := ih hcov.2 (by omega)
      exact ⟨a', b', sub', List.mem_cons_of_mem _ hmem, h1, h2⟩

private theorem checkCondSplitSegs_mem {m : IntBndMap} {facts : List AffForm} {c : SymTerm}
    {r : Bool} {v : Var} {segs : List (ℤ × ℤ × CondSplit)}
    (hall : checkCondSplitSegs m facts c r v segs = true) :
    ∀ a b sub, (a, b, sub) ∈ segs → checkCondSplit (m.set v a b) facts c r sub = true := by
  induction segs with
  | nil => intro _ _ _ h; cases h
  | cons s rest ih =>
    obtain ⟨a0, b0, sub0⟩ := s
    simp only [checkCondSplitSegs, Bool.and_eq_true] at hall
    intro a b sub hmem
    rcases List.mem_cons.mp hmem with hEq | hIn
    · cases hEq; exact hall.1
    · exact ih hall.2 a b sub hIn

private theorem factsUnsat_sound {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hu : factsUnsat m facts = true) : False := by
  simp only [factsUnsat, List.any_eq_true] at hu
  obtain ⟨E, hEmem, hE⟩ := hu
  cases hsp : spanAff (fastIvl m) E with
  | none => simp [hsp] at hE
  | some p =>
    obtain ⟨lo, hi⟩ := p
    simp only [hsp, decide_eq_true_eq] at hE
    obtain ⟨z, hzEv, hz0⟩ := hfs E hEmem
    obtain ⟨_, hzhi⟩ := spanAff_sound hm hsp hzEv
    omega

theorem checkCondSplit_sound {facts : List AffForm} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hfs : AffFactsHold facts env M0) {c : SymTerm} {r : Bool} :
    ∀ (sp : CondSplit) (m : IntBndMap),
      IntBndsHold m env → checkCondSplit m facts c r sp = true →
      ∀ v, c.evalVal env M0 = some v → v = .int (if r then 1 else 0)
  | .leaf fuel, m, hm, hchk, val, hval => by
    simp only [checkCondSplit, Bool.or_eq_true, beq_iff_eq] at hchk
    rcases hchk with hu | hev
    · exact (factsUnsat_sound hm hfs hu).elim
    · exact evalCondAff_sound fuel c hm hfs hev val hval
  | .split v segs, m, hm, hchk, val, hval => by
    simp only [checkCondSplit] at hchk
    cases hfind : m.find v with
    | none => simp [hfind] at hchk
    | some p =>
      obtain ⟨lo, hi⟩ := p
      simp only [hfind, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hchk
      obtain ⟨⟨hne, hcov⟩, hall⟩ := hchk
      have hSize : ∀ a b sub, (a, b, sub) ∈ segs → sizeOf sub < 1 + sizeOf v + sizeOf segs := by
        intro a b sub hmem
        have h1 : sizeOf (a, b, sub) < sizeOf segs := List.sizeOf_lt_of_mem hmem
        have h2 : sizeOf sub < sizeOf (a, b, sub) := by simp; omega
        omega
      cases hv : env v with
      | none =>
        have hEx : ∃ a b sub, (a, b, sub) ∈ segs := by
          cases segs with
          | nil => exact absurd rfl hne
          | cons s rest => exact ⟨s.1, s.2.1, s.2.2, List.mem_cons_self ..⟩
        obtain ⟨a, b, sub, hmem⟩ := hEx
        have _ : sizeOf sub < 1 + sizeOf v + sizeOf segs := hSize a b sub hmem
        have hm' : IntBndsHold (m.set v a b) env := hm.set fun w hw => by rw [hv] at hw; cases hw
        exact checkCondSplit_sound hfs sub (m.set v a b) hm' (checkCondSplitSegs_mem hall a b sub hmem) val hval
      | some vv =>
        obtain ⟨z, rfl, hlo, hhi⟩ := hm v lo hi hfind vv hv
        obtain ⟨a, b, sub, hmem, haz, hzb⟩ := checkSegsCover_mem hcov hlo hhi
        have _ : sizeOf sub < 1 + sizeOf v + sizeOf segs := hSize a b sub hmem
        have hm' : IntBndsHold (m.set v a b) env := hm.set fun w hw => by
          rw [hv, Option.some.injEq] at hw; subst hw; exact ⟨z, rfl, haz, hzb⟩
        exact checkCondSplit_sound hfs sub (m.set v a b) hm' (checkCondSplitSegs_mem hall a b sub hmem) val hval
termination_by sp => sizeOf sp
decreasing_by all_goals (simp_wf; exact hSize _ _ _ hmem)

/-! ### Dead-Branch & Branch-Split Replay Rules -/

private theorem selp_deadThen_eq {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {facts : List AffForm} {c a b : SymTerm} {sp : CondSplit}
    (hcNoR : c.noRounding = true) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hchk : checkCondSplit m facts c false sp = true) {vExact : Val 𝕜}
    (hv : exactVal env M0 (.app3 .selp c a b) = some vExact) :
    exactVal env M0 b = some vExact ∧
    (SymTerm.app3 .selp c a b).hwVal unspecified env M0 = b.hwVal unspecified env M0 := by
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvEv : c.evalVal env M0 = some cv := by rwa [exactVal_of_noRounding hcNoR] at hcv
  have hcv0 : cv = .int 0 := checkCondSplit_sound hfs sp m hm hchk cv hcvEv
  subst hcv0
  simp only [show (Val.int 0 : Val 𝕜) ≠ .int 1 by simp, ↓reduceIte] at hbr
  refine ⟨hbr, ?_⟩
  have hcvHw : c.hwVal unspecified env M0 = some (.int 0) := by
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcvEv]
  simp [SymTerm.hwVal, hcvHw]

private theorem selp_deadElse_eq {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {facts : List AffForm} {c a b : SymTerm} {sp : CondSplit}
    (hcNoR : c.noRounding = true) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hchk : checkCondSplit m facts c true sp = true) {vExact : Val 𝕜}
    (hv : exactVal env M0 (.app3 .selp c a b) = some vExact) :
    exactVal env M0 a = some vExact ∧
    (SymTerm.app3 .selp c a b).hwVal unspecified env M0 = a.hwVal unspecified env M0 := by
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvEv : c.evalVal env M0 = some cv := by rwa [exactVal_of_noRounding hcNoR] at hcv
  have hcv1 : cv = .int 1 := checkCondSplit_sound hfs sp m hm hchk cv hcvEv
  subst hcv1
  simp only [↓reduceIte] at hbr
  refine ⟨hbr, ?_⟩
  have hcvHw : c.hwVal unspecified env M0 = some (.int 1) := by
    rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcvEv]
  simp [SymTerm.hwVal, hcvHw]

/-- Dead `then` branch elimination for `DyEst`: where `c` is provably false, `selp c a b` reduces to `b`. -/
theorem rule_selp_deadThen_dy {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {facts : List AffForm} {F : FloatFormat} {c a b : SymTerm} {eb : DyEst} {sp : CondSplit}
    (hcNoR : c.noRounding = true) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hchk : checkCondSplit m facts c false sp = true)
    (hb : eb.Holds unspecified env M0 F b) :
    eb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, hb.2.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadThen_eq (unspecified := unspecified) hcNoR hm hfs hchk hv
  obtain ⟨ex, hw, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := hb.2.2 vExact hbEx
  exact ⟨ex, hw, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

/-- Dead `else` branch elimination for `DyEst`: where `c` is provably true, `selp c a b` reduces to `a`. -/
theorem rule_selp_deadElse_dy {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {facts : List AffForm} {F : FloatFormat} {c a b : SymTerm} {ea : DyEst} {sp : CondSplit}
    (hcNoR : c.noRounding = true) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hchk : checkCondSplit m facts c true sp = true)
    (ha : ea.Holds unspecified env M0 F a) :
    ea.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨ha.1, ha.2.1, fun vExact hv => ?_⟩
  obtain ⟨haEx, hHwEq⟩ := selp_deadElse_eq (unspecified := unspecified) hcNoR hm hfs hchk hv
  obtain ⟨ex, hw, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := ha.2.2 vExact haEx
  exact ⟨ex, hw, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

/-- Dead `then` branch elimination for `InfDyEst`. -/
theorem rule_selp_deadThen_inf {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {facts : List AffForm} {F : FloatFormat} {c a b : SymTerm} {eb : InfDyEst} {sp : CondSplit}
    (hcNoR : c.noRounding = true) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hchk : checkCondSplit m facts c false sp = true)
    (hb : eb.Holds unspecified env M0 F b) :
    eb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadThen_eq (unspecified := unspecified) hcNoR hm hfs hchk hv
  obtain ⟨vHw, hhw, hrest⟩ := hb.2 vExact hbEx
  exact ⟨vHw, hHwEq.trans hhw, hrest⟩

/-- Dead `else` branch elimination for `InfDyEst`. -/
theorem rule_selp_deadElse_inf {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {facts : List AffForm} {F : FloatFormat} {c a b : SymTerm} {ea : InfDyEst} {sp : CondSplit}
    (hcNoR : c.noRounding = true) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hchk : checkCondSplit m facts c true sp = true)
    (ha : ea.Holds unspecified env M0 F a) :
    ea.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨ha.1, fun vExact hv => ?_⟩
  obtain ⟨haEx, hHwEq⟩ := selp_deadElse_eq (unspecified := unspecified) hcNoR hm hfs hchk hv
  obtain ⟨vHw, hhw, hrest⟩ := ha.2 vExact haEx
  exact ⟨vHw, hHwEq.trans hhw, hrest⟩

/-- Dead `then` branch elimination for `MagDyEst`. -/
theorem rule_selp_deadThen_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {facts : List AffForm} {F : FloatFormat} {c a b : SymTerm} {mb : MagDyEst} {sp : CondSplit}
    (hcNoR : c.noRounding = true) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hchk : checkCondSplit m facts c false sp = true)
    (hb : mb.Holds unspecified env M0 F b) :
    mb.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hb.1, hb.2.1, hb.2.2.1, fun vExact hv => ?_⟩
  obtain ⟨hbEx, hHwEq⟩ := selp_deadThen_eq (unspecified := unspecified) hcNoR hm hfs hchk hv
  obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := hb.2.2.2 vExact hbEx
  exact ⟨ex, hw, M, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

/-- Dead `else` branch elimination for `MagDyEst`. -/
theorem rule_selp_deadElse_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {m : IntBndMap} {facts : List AffForm} {F : FloatFormat} {c a b : SymTerm} {ma : MagDyEst} {sp : CondSplit}
    (hcNoR : c.noRounding = true) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    (hchk : checkCondSplit m facts c true sp = true)
    (ha : ma.Holds unspecified env M0 F a) :
    ma.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨ha.1, ha.2.1, ha.2.2.1, fun vExact hv => ?_⟩
  obtain ⟨haEx, hHwEq⟩ := selp_deadElse_eq (unspecified := unspecified) hcNoR hm hfs hchk hv
  obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, h1, h2, h3⟩ := ha.2.2.2 vExact haEx
  exact ⟨ex, hw, M, vHw, hHwEq.trans hhw, hofE, hofH, h1, h2, h3⟩

/-- Branch-splitting `selp c a b` for `DyEst`, exposing `c = 1` in `then` and `c ≠ 1` in `else`. -/
theorem rule_selpBranch_dy {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c a b : SymTerm} {ea eb out : DyEst}
    (hcNoR : c.noRounding = true)
    (hOutR : (0 : 𝕜) ≤ out.rel.toField) (hOutA : (0 : 𝕜) ≤ out.abs.toField)
    (hwa : ea.leWeaken out = true) (hwb : eb.leWeaken out = true)
    (ha : c.evalVal env M0 = some (.int 1) → ea.Holds unspecified env M0 F a)
    (hb : (∃ cv, c.evalVal env M0 = some cv ∧ cv ≠ .int 1) → eb.Holds unspecified env M0 F b) :
    out.Holds unspecified env M0 F (.app3 .selp c a b) := by
  refine ⟨hOutR, hOutA, fun vExact hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvEv : c.evalVal env M0 = some cv := by rwa [exactVal_of_noRounding hcNoR] at hcv
  have hcvHw : c.hwVal unspecified env M0 = some cv := by rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcvEv]
  split_ifs at hbr with h1
  · subst h1
    have hA := DyEst.weaken_sound hwa (ha hcvEv)
    obtain ⟨ex, hw, vHw, hhw, hofE, hofH, hlo, hhi, herr⟩ := hA.2.2 vExact hbr
    exact ⟨ex, hw, vHw, by simp [SymTerm.hwVal, hcvHw, hhw], hofE, hofH, hlo, hhi, herr⟩
  · have hB := DyEst.weaken_sound hwb (hb ⟨cv, hcvEv, h1⟩)
    obtain ⟨ex, hw, vHw, hhw, hofE, hofH, hlo, hhi, herr⟩ := hB.2.2 vExact hbr
    exact ⟨ex, hw, vHw, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH, hlo, hhi, herr⟩

/-- Branch-splitting `selp c a b` for `MagDyEst`, exposing `c = 1` in `then` and `c ≠ 1` in `else`. -/
theorem rule_selpBranch_mag {unspecified : Unspecified 𝕜} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {F : FloatFormat} {c a b : SymTerm} {ma mb out : MagDyEst}
    (hcNoR : c.noRounding = true)
    (hOut : out.valid = true)
    (hwa : ma.leWeaken out = true) (hwb : mb.leWeaken out = true)
    (ha : c.evalVal env M0 = some (.int 1) → ma.Holds unspecified env M0 F a)
    (hb : (∃ cv, c.evalVal env M0 = some cv ∧ cv ≠ .int 1) → mb.Holds unspecified env M0 F b) :
    out.Holds unspecified env M0 F (.app3 .selp c a b) := by
  simp only [MagDyEst.valid, Bool.and_eq_true] at hOut
  refine ⟨Dy.nonneg_sound hOut.1.1, Dy.nonneg_sound hOut.1.2, Dy.nonneg_sound hOut.2, fun vExact hv => ?_⟩
  obtain ⟨cv, hcv, hbr⟩ := exactVal_selp_some hv
  have hcvEv : c.evalVal env M0 = some cv := by rwa [exactVal_of_noRounding hcNoR] at hcv
  have hcvHw : c.hwVal unspecified env M0 = some cv := by rw [hwVal_eq_evalVal unspecified env M0 c hcNoR, hcvEv]
  split_ifs at hbr with h1
  · subst h1
    have hA := ha hcvEv
    obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, hxM, hMhi, herr⟩ := hA.2.2.2 vExact hbr
    simp only [MagDyEst.leWeaken, Bool.and_eq_true] at hwa
    have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hxM
    have hml := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hwa.1.1.2) hM0
    have hal := Dy.le_sound (𝕜 := 𝕜) hwa.1.2
    exact ⟨ex, hw, M, vHw, by simp [SymTerm.hwVal, hcvHw, hhw], hofE, hofH, hxM,
      hMhi.trans (Dy.le_sound hwa.2), by linarith⟩
  · have hB := hb ⟨cv, hcvEv, h1⟩
    obtain ⟨ex, hw, M, vHw, hhw, hofE, hofH, hxM, hMhi, herr⟩ := hB.2.2.2 vExact hbr
    simp only [MagDyEst.leWeaken, Bool.and_eq_true] at hwb
    have hM0 : 0 ≤ M := le_trans (abs_nonneg ex) hxM
    have hml := mul_le_mul_of_nonneg_right (Dy.le_sound (𝕜 := 𝕜) hwb.1.1.2) hM0
    have hal := Dy.le_sound (𝕜 := 𝕜) hwb.1.2
    exact ⟨ex, hw, M, vHw, by simp [SymTerm.hwVal, hcvHw, h1, hhw], hofE, hofH, hxM,
      hMhi.trans (Dy.le_sound hwb.2), by linarith⟩

/-! ### Loop & Guard Affine Fact Constructors -/

/-- Soundness of `tripLtFact`: from `0 ≤ k < n` and `trips = n`, `tripLtFact ≥ 0`. -/
theorem affFact_tripLt {m : IntBndMap} {facts : List AffForm} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0) (fuel d : Nat) {trips : SymTerm} {k n : ℤ}
    (hk : env (.iter d) = some (.int k)) (ht : trips.evalVal env M0 = some (.int n)) (hlt : k < n) :
    ∃ z, (tripLtFact m facts fuel d trips).eval env M0 = some z ∧ 0 ≤ z := by
  unfold tripLtFact
  have hFT := (evalAffGo_sound hm hfs fuel trips (.int n) ht).2 n rfl
  have hK : AffForm.eval env M0 ([(.var (.iter d), 1)], 0) = some k := by
    simp [AffForm.eval, affStep, SymTerm.evalVal, hk]
  have h1 := AffForm.eval_plus (-1) hFT hK
  have h2 := AffForm.eval_plus 1 h1 (show AffForm.eval env M0 ([], -1) = some (-1) from rfl)
  exact ⟨n + (-1) * k + 1 * (-1), h2, by omega⟩

/-- Soundness of `euclidDivGeFact`: where `a ∈ [0, halfCap ty.width)` and `0 < d < halfCap ty.width`,
`a - d * (a / d) ≥ 0`. -/
theorem affFact_euclidDivGe {m : IntBndMap} {facts : List AffForm} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0) (fuel : Nat) {ty : ITy} {a : SymTerm} {d : ℤ}
    {va : Val 𝕜} (hcapA : inNonnegCap (evalAffGo m facts fuel a).1 (halfCap ty.width) = true)
    (hd0 : 0 < d) (hdCap : d < halfCap ty.width) (ha : a.evalVal env M0 = some va) :
    ∃ z, (euclidDivGeFact ty a d).eval env M0 = some z ∧ 0 ≤ z := by
  cases hA : (evalAffGo m facts fuel a).1 with
  | none => simp [inNonnegCap, hA] at hcapA
  | some p =>
    obtain ⟨la, ha'⟩ := p
    simp only [inNonnegCap, hA, decide_eq_true_eq] at hcapA
    obtain ⟨za, rfl, h1, h2⟩ := (evalAffGo_sound hm hfs fuel a va ha).1 la ha' hA
    have hza0 : 0 ≤ za := le_trans hcapA.1 h1
    have hzaC : za < halfCap ty.width := lt_of_le_of_lt h2 hcapA.2
    have hCap2 := halfCap_twice ty.width
    have hra : ty.read za = za := itype_read_of_nonneg_lt ty hza0 hzaC
    have hrd : ty.read d = d := itype_read_of_nonneg_lt ty hd0.le hdCap
    have hnotbad : ¬(d = 0 ∨ (ty.basic = .s ∧ za = -2 ^ (ty.width.bits - 1) ∧ d = -1)) := by omega
    have hq0 : 0 ≤ (za / d) := Int.ediv_nonneg hza0 hd0.le
    have hqLe : (za / d) ≤ za := int_ediv_le_self hza0 hd0
    have hqMod : (za / d) % (2 ^ ty.width.bits : ℤ) = (za / d) := Int.emod_eq_of_lt hq0 (by omega)
    have hqEval : (SymTerm.app2 (.ibin .div ty) a (.const d)).evalVal env M0 = some (.int ((za / d))) := by
      simp only [SymTerm.evalVal, ha, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal,
        Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, hra, hrd, IBin.eval, hnotbad,
        Int.tdiv_eq_ediv_of_nonneg hza0, hqMod, Option.map_some]
    refine ⟨0 + 1 * za + (-d) * (za / d), by simp [euclidDivGeFact, AffForm.eval, affStep, ha, hqEval], ?_⟩
    have hdiv := Int.mul_ediv_add_emod za d
    have hrem := Int.emod_nonneg za hd0.ne'
    have hEq : d * (za / d) + (za % d) = za := hdiv
    nlinarith

/-- Tighten variable `v` upper bound from `setp.lt (.var v) (.const c) = 1`. -/
theorem intBndsHold_of_setp_lt_const_true {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : ITy} {v : Var} {lo hi c : ℤ}
    (hm : IntBndsHold m env) (hfind : m.find v = some (lo, hi))
    (hlo0 : 0 ≤ lo) (hhiC : hi < halfCap ty.width) (hc0 : 0 ≤ c) (hcC : c < halfCap ty.width)
    (hsetp : (SymTerm.app2 (.setp .lt ty) (.var v) (.const c)).evalVal env M0 = some (.int 1)) :
    IntBndsHold (m.set v lo (min hi (c - 1))) env := by
  apply hm.set
  intro val hval
  obtain ⟨z, rfl, h1, h2⟩ := hm v lo hi hfind val hval
  have hz0 : 0 ≤ z := le_trans hlo0 h1
  have hzC : z < halfCap ty.width := lt_of_le_of_lt h2 hhiC
  have htsZ : toSigned ty.width z = z := toSigned_of_nonneg_lt ty.width hz0 hzC
  have htsC : toSigned ty.width c = c := toSigned_of_nonneg_lt ty.width hc0 hcC
  simp only [SymTerm.evalVal, hval, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some, Option.some.injEq] at hsetp
  have hpair : (if ty.basic = .s then (toSigned ty.width z, toSigned ty.width c) else (z, c)) = (z, c) := by
    split_ifs <;> simp [htsZ, htsC]
  rw [hpair] at hsetp
  injection hsetp with hEq
  have hlt : z < c := by
    by_contra hge
    have hbf : Cmp.lt.eval z c = false := by simp [Cmp.eval]; omega
    rw [hbf] at hEq; simp at hEq
  exact ⟨z, rfl, h1, le_min h2 (by omega)⟩

/-- Tighten variable `v` lower bound from `setp.lt (.var v) (.const c) ≠ 1`. -/
theorem intBndsHold_of_setp_lt_const_false {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : ITy} {v : Var} {lo hi c : ℤ}
    (hm : IntBndsHold m env) (hfind : m.find v = some (lo, hi))
    (hlo0 : 0 ≤ lo) (hhiC : hi < halfCap ty.width) (hc0 : 0 ≤ c) (hcC : c < halfCap ty.width)
    (hsetp : ∃ cv, (SymTerm.app2 (.setp .lt ty) (.var v) (.const c)).evalVal env M0 = some cv ∧ cv ≠ .int 1) :
    IntBndsHold (m.set v (max lo c) hi) env := by
  apply hm.set
  intro val hval
  obtain ⟨z, rfl, h1, h2⟩ := hm v lo hi hfind val hval
  obtain ⟨cv, hcv, hne⟩ := hsetp
  have hz0 : 0 ≤ z := le_trans hlo0 h1
  have hzC : z < halfCap ty.width := lt_of_le_of_lt h2 hhiC
  have htsZ : toSigned ty.width z = z := toSigned_of_nonneg_lt ty.width hz0 hzC
  have htsC : toSigned ty.width c = c := toSigned_of_nonneg_lt ty.width hc0 hcC
  simp only [SymTerm.evalVal, hval, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some, Option.some.injEq] at hcv
  have hpair : (if ty.basic = .s then (toSigned ty.width z, toSigned ty.width c) else (z, c)) = (z, c) := by
    split_ifs <;> simp [htsZ, htsC]
  rw [hpair] at hcv; subst hcv
  have hge : c ≤ z := by
    by_contra hlt
    have hbt : Cmp.lt.eval z c = true := by simp [Cmp.eval]; omega
    rw [hbt] at hne; exact hne rfl
  exact ⟨z, rfl, max_le h1 hge, h2⟩

/-- Extract affine fact `fA - 1 ≥ 0` from `setp.eq ty a 0 ≠ 1` when `a ∈ [0, halfCap ty.width)`. -/
theorem affFact_of_setp_eq_zero_false {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0) (fuel : Nat) {ty : ITy} {a : SymTerm}
    (hcapA : inNonnegCap (evalAffGo m facts fuel a).1 (halfCap ty.width) = true)
    (hsetp : ∃ cv, (SymTerm.app2 (.setp .eq ty) a (.const 0)).evalVal env M0 = some cv ∧ cv ≠ .int 1) :
    ∃ z, (AffForm.plus (evalAffGo m facts fuel a).2 ([], -1) 1).eval env M0 = some z ∧ 0 ≤ z := by
  obtain ⟨cv, hcv, hne⟩ := hsetp
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
  obtain ⟨va, hva, v0, hv0, hfn⟩ := hcv
  simp only [Option.some.injEq] at hv0; subst hv0
  cases hA : (evalAffGo m facts fuel a).1 with
  | none => simp [inNonnegCap, hA] at hcapA
  | some p =>
    obtain ⟨la, ha'⟩ := p
    simp only [inNonnegCap, hA, decide_eq_true_eq] at hcapA
    obtain ⟨hIvA, hFA0⟩ := evalAffGo_sound hm hfs fuel a va hva
    obtain ⟨za, rfl, h1, h2⟩ := hIvA la ha' hA
    have hFA := hFA0 za rfl
    have hza0 : 0 ≤ za := le_trans hcapA.1 h1
    have hzaC : za < halfCap ty.width := lt_of_le_of_lt h2 hcapA.2
    have htsA : toSigned ty.width za = za := toSigned_of_nonneg_lt ty.width hza0 hzaC
    have hts0 : toSigned ty.width 0 = 0 := toSigned_of_nonneg_lt ty.width (le_refl 0) (halfCap_pos ty.width)
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some,
      Option.some.injEq] at hfn
    have hpair : (if ty.basic = .s then (toSigned ty.width za, toSigned ty.width 0) else (za, 0)) = (za, 0) := by
      split_ifs <;> simp [htsA, hts0]
    rw [hpair] at hfn; subst hfn
    have hnz : za ≠ 0 := by
      intro h0; subst h0; simp [Cmp.eval] at hne
    have hPlus := AffForm.eval_plus 1 hFA (show AffForm.eval env M0 ([], -1) = some (-1) from rfl)
    exact ⟨za + 1 * (-1), hPlus, by omega⟩

/-- Tighten variable `v` lower bound from `setp.gt (.var v) (.const c) = 1`. -/
theorem intBndsHold_of_setp_gt_const_true {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : ITy} {v : Var} {lo hi c : ℤ}
    (hm : IntBndsHold m env) (hfind : m.find v = some (lo, hi))
    (hlo0 : 0 ≤ lo) (hhiC : hi < halfCap ty.width) (hc0 : 0 ≤ c) (hcC : c < halfCap ty.width)
    (hsetp : (SymTerm.app2 (.setp .gt ty) (.var v) (.const c)).evalVal env M0 = some (.int 1)) :
    IntBndsHold (m.set v (max lo (c + 1)) hi) env := by
  apply hm.set
  intro val hval
  obtain ⟨z, rfl, h1, h2⟩ := hm v lo hi hfind val hval
  have hz0 : 0 ≤ z := le_trans hlo0 h1
  have hzC : z < halfCap ty.width := lt_of_le_of_lt h2 hhiC
  have htsZ : toSigned ty.width z = z := toSigned_of_nonneg_lt ty.width hz0 hzC
  have htsC : toSigned ty.width c = c := toSigned_of_nonneg_lt ty.width hc0 hcC
  simp only [SymTerm.evalVal, hval, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some, Option.some.injEq] at hsetp
  have hpair : (if ty.basic = .s then (toSigned ty.width z, toSigned ty.width c) else (z, c)) = (z, c) := by
    split_ifs <;> simp [htsZ, htsC]
  rw [hpair] at hsetp
  injection hsetp with hEq
  have hgt : c < z := by
    by_contra hle
    have hbf : Cmp.gt.eval z c = false := by simp [Cmp.eval]; omega
    rw [hbf] at hEq; simp at hEq
  exact ⟨z, rfl, max_le h1 (by omega), h2⟩

/-- Tighten variable `v` upper bound from `setp.gt (.var v) (.const c) ≠ 1`. -/
theorem intBndsHold_of_setp_gt_const_false {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    {ty : ITy} {v : Var} {lo hi c : ℤ}
    (hm : IntBndsHold m env) (hfind : m.find v = some (lo, hi))
    (hlo0 : 0 ≤ lo) (hhiC : hi < halfCap ty.width) (hc0 : 0 ≤ c) (hcC : c < halfCap ty.width)
    (hsetp : ∃ cv, (SymTerm.app2 (.setp .gt ty) (.var v) (.const c)).evalVal env M0 = some cv ∧ cv ≠ .int 1) :
    IntBndsHold (m.set v lo (min hi c)) env := by
  apply hm.set
  intro val hval
  obtain ⟨z, rfl, h1, h2⟩ := hm v lo hi hfind val hval
  obtain ⟨cv, hcv, hne⟩ := hsetp
  have hz0 : 0 ≤ z := le_trans hlo0 h1
  have hzC : z < halfCap ty.width := lt_of_le_of_lt h2 hhiC
  have htsZ : toSigned ty.width z = z := toSigned_of_nonneg_lt ty.width hz0 hzC
  have htsC : toSigned ty.width c = c := toSigned_of_nonneg_lt ty.width hc0 hcC
  simp only [SymTerm.evalVal, hval, Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData,
    Bool.false_eq_true, ↓reduceIte, Fn2.eval, Option.map_some, Option.some.injEq] at hcv
  have hpair : (if ty.basic = .s then (toSigned ty.width z, toSigned ty.width c) else (z, c)) = (z, c) := by
    split_ifs <;> simp [htsZ, htsC]
  rw [hpair] at hcv; subst hcv
  have hle : z ≤ c := by
    by_contra hgt
    have hbt : Cmp.gt.eval z c = true := by simp [Cmp.eval]; omega
    rw [hbt] at hne; exact hne rfl
  exact ⟨z, rfl, h1, le_min h2 hle⟩

/-- Split a bounded integer variable `v ∈ [lo, hi]` into `[lo, mid]` and `[mid + 1, hi]` for any `Prop`. -/
theorem rule_splitVar {env : Var → Option (Val 𝕜)} {m : IntBndMap} {v : Var} {lo mid hi : ℤ} {P : Prop}
    (hm : IntBndsHold m env) (hfind : m.find v = some (lo, hi))
    (hL : IntBndsHold (m.set v lo mid) env → P)
    (hR : IntBndsHold (m.set v (mid + 1) hi) env → P) : P := by
  cases hv : env v with
  | none => exact hL (hm.set fun _ h => by rw [hv] at h; cases h)
  | some val =>
    obtain ⟨z, rfl, hlo, hhi⟩ := hm v lo hi hfind val hv
    by_cases hle : z ≤ mid
    · exact hL (hm.set fun w hw => by rw [hv, Option.some.injEq] at hw; subst hw; exact ⟨z, rfl, hlo, hle⟩)
    · exact hR (hm.set fun w hw => by rw [hv, Option.some.injEq] at hw; subst hw; exact ⟨z, rfl, by omega, hhi⟩)

/-- Close any proof obligation on an unreachable segment where `factsUnsat m facts = true`. -/
theorem rule_factsUnsat {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜} {m : IntBndMap} {facts : List AffForm} {P : Prop}
    (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0) (hu : factsUnsat m facts = true) : P :=
  (factsUnsat_sound hm hfs hu).elim

/-- Whether a concrete cut value `z` satisfies `setp cmp ty z K = target`. -/
def cutValPasses (cmp : Cmp) (ty : ITy) (K : ℤ) (target : Bool) (z : ℤ) : Bool :=
  let (za, zb) := if ty.basic == .s then (toSigned ty.width z, toSigned ty.width K) else (z, K)
  cmp.eval za zb == target

/-- Whether `z` lies in optional prior interval `prev?`. -/
def inPrevOpt (prev? : Option (ℤ × ℤ)) (z : ℤ) : Bool :=
  match prev? with
  | some (l, h) => decide (l ≤ z ∧ z ≤ h)
  | none => true

/-- Filter finite cut value set `vs` by an optional prior `[lo0, hi0]` interval and a `setp` predicate,
returning `some (lo, hi)` of the surviving values (or `none` if none survive). -/
def filterCutSetStep (vs : List ℤ) (prev? : Option (ℤ × ℤ)) (cmp : Cmp) (ty : ITy) (K : ℤ) (target : Bool) :
    Option (ℤ × ℤ) :=
  match vs.filter (fun z => inPrevOpt prev? z && cutValPasses cmp ty K target z) with
  | [] => none
  | x :: xs => some (xs.foldl min x, xs.foldl max x)

private theorem list_foldl_min_max_mem {z : ℤ} :
    ∀ (xs : List ℤ) (a b : ℤ),
      (z = a ∨ z ∈ xs) → (z = b ∨ z ∈ xs) →
      xs.foldl min a ≤ z ∧ z ≤ xs.foldl max b := by
  intro xs
  induction xs with
  | nil =>
    intro a b h1 h2
    simp only [List.not_mem_nil, or_false] at h1 h2
    subst h1; subst h2; exact ⟨le_rfl, le_rfl⟩
  | cons y ys ih =>
    intro a b h1 h2
    simp only [List.foldl_cons]
    have hL : ys.foldl min (min a y) ≤ z := by
      have hfold : ∀ (l : List ℤ) (m : ℤ), m ≤ z → l.foldl min m ≤ z := by
        intro l; induction l with
        | nil => intro m hm; exact hm
        | cons w ws ihw => intro m hm; exact ihw (min m w) (le_trans (min_le_left _ _) hm)
      rcases h1 with rfl | hy
      · exact hfold ys (min z y) (min_le_left _ _)
      · rcases List.mem_cons.mp hy with rfl | hys
        · exact hfold ys (min a z) (min_le_right _ _)
        · exact (ih (min a y) (max b y) (Or.inr hys) (Or.inr hys)).1
    have hR : z ≤ ys.foldl max (max b y) := by
      have hfold : ∀ (l : List ℤ) (m : ℤ), z ≤ m → z ≤ l.foldl max m := by
        intro l; induction l with
        | nil => intro m hm; exact hm
        | cons w ws ihw => intro m hm; exact ihw (max m w) (le_trans hm (le_max_left _ _))
      rcases h2 with rfl | hy
      · exact hfold ys (max z y) (le_max_left _ _)
      · rcases List.mem_cons.mp hy with rfl | hys
        · exact hfold ys (max b z) (le_max_right _ _)
        · exact (ih (min a y) (max b y) (Or.inr hys) (Or.inr hys)).2
    exact ⟨hL, hR⟩

private theorem cutTerm_eval_mem {S : KernelNumericsSummary} {m : IntBndMap} {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hp : S.ParamsWithin env M0) (hm : IntBndsHold m env) {s : Nat} {wd : Width} {cta thr : SymTerm}
    {vs : List ℤ} {v : Val 𝕜}
    (hcta : isPureInt m cta = true) (hthr : isPureInt m thr = true)
    (hvs : (s, vs) ∈ S.cutValueSets)
    (hv : (SymTerm.app2 (.cutValue s wd) cta thr).evalVal env M0 = some v) :
    ∃ z : ℤ, v = .int z ∧ z ∈ vs := by
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨va, hva, vt, hvt, hfn⟩ := hv
  obtain ⟨a, rfl⟩ := isPureInt_sound hm hcta hva
  obtain ⟨t, rfl⟩ := isPureInt_sound hm hthr hvt
  simp only [Fn2.evalVal] at hfn
  exact hp.2.2.2.2 s vs hvs a t v hfn

/-- From `setp cmp ty (cutValue s wd cta thr) K = 1` and `(s, vs) ∈ S.cutValueSets`, tighten
the cut term's interval via `filterCutSetStep` and push `[lo, hi]` as affine facts. -/
theorem affFacts_of_cutSet_true {S : KernelNumericsSummary} {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hp : S.ParamsWithin env M0) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    {s : Nat} {wd : Width} {cta thr : SymTerm} {vs : List ℤ}
    {cmp : Cmp} {ty : ITy} {K lo hi : ℤ}
    (hcta : isPureInt m cta = true) (hthr : isPureInt m thr = true)
    (hvs : (s, vs) ∈ S.cutValueSets)
    (hfilt : filterCutSetStep vs (atomIvlOfFacts facts (.app2 (.cutValue s wd) cta thr)) cmp ty K true = some (lo, hi))
    (hsetp : (SymTerm.app2 (.setp cmp ty) (.app2 (.cutValue s wd) cta thr) (.const K)).evalVal env M0 = some (.int 1)) :
    AffFactsHold (([(.app2 (.cutValue s wd) cta thr, 1)], -lo) :: ([(.app2 (.cutValue s wd) cta thr, -1)], hi) :: facts) env M0 := by
  set cutT := SymTerm.app2 (.cutValue s wd) cta thr
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsetp
  obtain ⟨vc, hvc, vK, hvK, hfn⟩ := hsetp
  simp only [Option.some.injEq] at hvK; subst hvK
  obtain ⟨z, rfl, hzMem⟩ := cutTerm_eval_mem hp hm hcta hthr hvs hvc
  have hpass : cutValPasses cmp ty K true z = true := by
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      Option.map_some, Option.some.injEq, Val.int.injEq] at hfn
    unfold cutValPasses
    cases hbas : ty.basic <;> simp only [hbas, reduceCtorEq, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hfn ⊢
    all_goals (by_contra hne; simp [hne] at hfn)
  have hprev : inPrevOpt (atomIvlOfFacts facts cutT) z = true := by
    unfold inPrevOpt
    cases ha : atomIvlOfFacts facts cutT with
    | none => rfl
    | some p =>
      obtain ⟨l0, h0⟩ := p
      obtain ⟨z', hz', h1, h2⟩ := atomIvlOfFacts_sound hfs ha hvc
      injection hz' with hz'; subst hz'
      simp only [decide_eq_true_eq]; exact ⟨h1, h2⟩
  have hmemKept : z ∈ vs.filter (fun z => inPrevOpt (atomIvlOfFacts facts cutT) z && cutValPasses cmp ty K true z) :=
    List.mem_filter.mpr ⟨hzMem, by rw [hprev, hpass]; rfl⟩
  unfold filterCutSetStep at hfilt
  cases hkept : vs.filter (fun z => inPrevOpt (atomIvlOfFacts facts cutT) z && cutValPasses cmp ty K true z) with
  | nil => rw [hkept] at hmemKept; cases hmemKept
  | cons x xs =>
    rw [hkept] at hfilt hmemKept
    simp only [Option.some.injEq, Prod.mk.injEq] at hfilt
    obtain ⟨rfl, rfl⟩ := hfilt
    have hxz : z = x ∨ z ∈ xs := List.mem_cons.mp hmemKept
    obtain ⟨hlo, hhi⟩ := list_foldl_min_max_mem xs x x hxz hxz
    refine AffFactsHold_cons ⟨-xs.foldl min x + 1 * z, by simp [AffForm.eval, affStep, hvc], by omega⟩ ?_
    exact AffFactsHold_cons ⟨xs.foldl max x + (-1) * z, by simp [AffForm.eval, affStep, hvc], by omega⟩ hfs

/-- From `setp cmp ty (cutValue s wd cta thr) K ≠ 1` and `(s, vs) ∈ S.cutValueSets`, tighten
the cut term's interval via `filterCutSetStep` and push `[lo, hi]` as affine facts. -/
theorem affFacts_of_cutSet_false {S : KernelNumericsSummary} {m : IntBndMap} {facts : List AffForm}
    {env : Var → Option (Val 𝕜)} {M0 : Mem 𝕜}
    (hp : S.ParamsWithin env M0) (hm : IntBndsHold m env) (hfs : AffFactsHold facts env M0)
    {s : Nat} {wd : Width} {cta thr : SymTerm} {vs : List ℤ}
    {cmp : Cmp} {ty : ITy} {K lo hi : ℤ}
    (hcta : isPureInt m cta = true) (hthr : isPureInt m thr = true)
    (hvs : (s, vs) ∈ S.cutValueSets)
    (hfilt : filterCutSetStep vs (atomIvlOfFacts facts (.app2 (.cutValue s wd) cta thr)) cmp ty K false = some (lo, hi))
    (hsetp : ∃ cv, (SymTerm.app2 (.setp cmp ty) (.app2 (.cutValue s wd) cta thr) (.const K)).evalVal env M0 = some cv ∧ cv ≠ .int 1) :
    AffFactsHold (([(.app2 (.cutValue s wd) cta thr, 1)], -lo) :: ([(.app2 (.cutValue s wd) cta thr, -1)], hi) :: facts) env M0 := by
  set cutT := SymTerm.app2 (.cutValue s wd) cta thr
  obtain ⟨cv, hcv, hne⟩ := hsetp
  simp only [SymTerm.evalVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
  obtain ⟨vc, hvc, vK, hvK, hfn⟩ := hcv
  simp only [Option.some.injEq] at hvK; subst hvK
  obtain ⟨z, rfl, hzMem⟩ := cutTerm_eval_mem hp hm hcta hthr hvs hvc
  have hpass : cutValPasses cmp ty K false z = true := by
    simp only [Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
      Option.map_some, Option.some.injEq] at hfn
    subst hfn
    unfold cutValPasses
    cases hbas : ty.basic <;> simp only [hbas, reduceCtorEq, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hne ⊢
    all_goals (by_contra hne'; simp only [Bool.not_eq_false] at hne'; rw [hne'] at hne; exact hne rfl)
  have hprev : inPrevOpt (atomIvlOfFacts facts cutT) z = true := by
    unfold inPrevOpt
    cases ha : atomIvlOfFacts facts cutT with
    | none => rfl
    | some p =>
      obtain ⟨l0, h0⟩ := p
      obtain ⟨z', hz', h1, h2⟩ := atomIvlOfFacts_sound hfs ha hvc
      injection hz' with hz'; subst hz'
      simp only [decide_eq_true_eq]; exact ⟨h1, h2⟩
  have hmemKept : z ∈ vs.filter (fun z => inPrevOpt (atomIvlOfFacts facts cutT) z && cutValPasses cmp ty K false z) :=
    List.mem_filter.mpr ⟨hzMem, by rw [hprev, hpass]; rfl⟩
  unfold filterCutSetStep at hfilt
  cases hkept : vs.filter (fun z => inPrevOpt (atomIvlOfFacts facts cutT) z && cutValPasses cmp ty K false z) with
  | nil => rw [hkept] at hmemKept; cases hmemKept
  | cons x xs =>
    rw [hkept] at hfilt hmemKept
    simp only [Option.some.injEq, Prod.mk.injEq] at hfilt
    obtain ⟨rfl, rfl⟩ := hfilt
    have hxz : z = x ∨ z ∈ xs := List.mem_cons.mp hmemKept
    obtain ⟨hlo, hhi⟩ := list_foldl_min_max_mem xs x x hxz hxz
    refine AffFactsHold_cons ⟨-xs.foldl min x + 1 * z, by simp [AffForm.eval, affStep, hvc], by omega⟩ ?_
    exact AffFactsHold_cons ⟨xs.foldl max x + (-1) * z, by simp [AffForm.eval, affStep, hvc], by omega⟩ hfs

end SplitAndDeadBranch

end PtxSem.Symbolic.Reconstruct.Numerics
