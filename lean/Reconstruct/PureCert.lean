import Reconstruct.StmtCert

/-!
# Pure Kernel-Reducible Reflective PTX Certifier (`PureCert`)

A 100% kernel-reducible mirror of `StmtCert.symExecStmt` that avoids both `Std.HashMap` (opaque in
Lean 4's module system) and `SymTerm.decEqShared` (which calls `withPtrEqDecEq`, opaque in the
Lean kernel).

- `PureRegs`: association-list register file (`List (RegKey × SymTerm)`) with a propositional
  projection `PureRegs.toSymRegs : PureRegs → SymRegs` satisfying `(pr.toSymRegs).get τ k = pr.get τ k`.
- `pureMk1`, `pureMk2`, `pureMk3`, `mkSelpPure`, `mkAndPure`, `sregTermBlockPure`, `vecCellTermPure`:
  exact kernel-reducible mirrors of `SymTerm.mk1`/`mk2`/`mk3`, `mkSelpSimple`, `mkAndSimple`,
  `sregTermBlock`, `vecCellTerm`, proved **propositionally equal** to their originals (`pureMk1_eq`,
  `pureMk2_eq`, `pureMk3_eq`, ...).
- `pureExecStmt (block : Dim3) (ps : List ParamSpec) (pr : PureRegs) (body : Stmt) : Option PureExecResult`:
  reduces directly inside the Lean kernel (`by rfl` / `by decide` — **zero `native_decide`**,
  **zero `Lean.ofReduceBool`**) on real compiled PTX kernels, and `pureExecStmt_sound` compiles any
  successful run into `GridSoundVal.SymStmt`, `ThreadSim` (`simOfPureExec`), and `CTAAuxSound`
  (`auxOfPureExec`) with **zero `sorryAx`** and **zero SMT axioms**.
-/

set_option linter.unusedSectionVars false

namespace PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Semantics PtxSem.Symbolic PtxSem.Symbolic.GridSoundVal
open PtxSem.Symbolic.Reconstruct.StepVal PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.StmtCert
open PtxSem.Symbolic.Reconstruct.Summary Spec Spec.Lowering Frontend

/-! ## 1. Pure Structural `SymTerm` Operations (Zero `withPtrEqDecEq`) -/

/-- Pure pattern-matching test for `SymTerm.unknown` (avoids `DecidableEq SymTerm`). -/
def isUnknownTerm : SymTerm → Bool
  | .unknown => true
  | _ => false

theorem isUnknownTerm_iff (x : SymTerm) : isUnknownTerm x = true ↔ x = .unknown := by
  cases x <;> simp [isUnknownTerm]

theorem isUnknownTerm_false_iff (x : SymTerm) : isUnknownTerm x = false ↔ x ≠ .unknown := by
  cases x <;> simp [isUnknownTerm]

/-- Pure structural equality on `SymTerm` without `withPtrEqDecEq` (100% kernel-reducible). -/
def symTermEq : SymTerm → SymTerm → Bool
  | .const a, .const b => a == b
  | .var a, .var b => a == b
  | .unknown, .unknown => true
  | .app1 f a, .app1 g b => f == g && symTermEq a b
  | .app2 f a₁ a₂, .app2 g b₁ b₂ => f == g && symTermEq a₁ b₁ && symTermEq a₂ b₂
  | .app3 f a₁ a₂ a₃, .app3 g b₁ b₂ b₃ => f == g && symTermEq a₁ b₁ && symTermEq a₂ b₂ && symTermEq a₃ b₃
  | _, _ => false

theorem symTermEq_iff : ∀ (a b : SymTerm), symTermEq a b = true ↔ a = b
  | .const x, .const y => by simp [symTermEq]
  | .var x, .var y => by simp [symTermEq]
  | .unknown, .unknown => by simp [symTermEq]
  | .app1 f a, .app1 g b => by
    simp [symTermEq, symTermEq_iff a b]
  | .app2 f a₁ a₂, .app2 g b₁ b₂ => by
    simp [symTermEq, symTermEq_iff a₁ b₁, symTermEq_iff a₂ b₂, and_assoc]
  | .app3 f a₁ a₂ a₃, .app3 g b₁ b₂ b₃ => by
    simp [symTermEq, symTermEq_iff a₁ b₁, symTermEq_iff a₂ b₂, symTermEq_iff a₃ b₃, and_assoc]
  | .const _, .var _ | .const _, .unknown | .const _, .app1 _ _ | .const _, .app2 _ _ _ | .const _, .app3 _ _ _ _
  | .var _, .const _ | .var _, .unknown | .var _, .app1 _ _ | .var _, .app2 _ _ _ | .var _, .app3 _ _ _ _
  | .unknown, .const _ | .unknown, .var _ | .unknown, .app1 _ _ | .unknown, .app2 _ _ _ | .unknown, .app3 _ _ _ _
  | .app1 _ _, .const _ | .app1 _ _, .var _ | .app1 _ _, .unknown | .app1 _ _, .app2 _ _ _ | .app1 _ _, .app3 _ _ _ _
  | .app2 _ _ _, .const _ | .app2 _ _ _, .var _ | .app2 _ _ _, .unknown | .app2 _ _ _, .app1 _ _ | .app2 _ _ _, .app3 _ _ _ _
  | .app3 _ _ _ _, .const _ | .app3 _ _ _ _, .var _ | .app3 _ _ _ _, .unknown | .app3 _ _ _ _, .app1 _ _ | .app3 _ _ _ _, .app2 _ _ _ => by
    simp [symTermEq]

theorem symTermEq_eq_beq (a b : SymTerm) : symTermEq a b = (a == b) := by
  cases h : symTermEq a b
  · symm; rw [beq_eq_false_iff_ne]; intro heq; rw [← symTermEq_iff] at heq; rw [h] at heq; cases heq
  · symm; rw [beq_iff_eq]; exact (symTermEq_iff a b).mp h

/-- Kernel-reducible mirror of `SymTerm.neededBy`. -/
def pureNeededBy (y : SymTerm) : SymTerm → Bool
  | x@(.app1 _ a) => symTermEq y x || pureNeededBy y a
  | x@(.app2 _ a b) => symTermEq y x || pureNeededBy y a || pureNeededBy y b
  | x@(.app3 .selp c _ _) => symTermEq y x || pureNeededBy y c
  | x@(.app3 _ a b c) => symTermEq y x || pureNeededBy y a || pureNeededBy y b || pureNeededBy y c
  | x => symTermEq y x

theorem pureNeededBy_eq (y : SymTerm) : ∀ x : SymTerm, pureNeededBy y x = y.neededBy x
  | .const _ => by simp [pureNeededBy, SymTerm.neededBy, symTermEq_eq_beq]
  | .var _ => by simp [pureNeededBy, SymTerm.neededBy, symTermEq_eq_beq]
  | .unknown => by simp [pureNeededBy, SymTerm.neededBy, symTermEq_eq_beq]
  | .app1 f a => by simp [pureNeededBy, SymTerm.neededBy, symTermEq_eq_beq, pureNeededBy_eq y a]
  | .app2 f a b => by simp [pureNeededBy, SymTerm.neededBy, symTermEq_eq_beq, pureNeededBy_eq y a, pureNeededBy_eq y b]
  | .app3 f a b c => by
    cases f <;> simp [pureNeededBy, SymTerm.neededBy, symTermEq_eq_beq,
      pureNeededBy_eq y a, pureNeededBy_eq y b, pureNeededBy_eq y c]

/-- Kernel-reducible mirror of `SymTerm.valuedWhere`. -/
def pureValuedWhere (x : SymTerm) : SymTerm → Bool
  | y@(.app1 f a) => pureNeededBy y x || (f.valued && pureValuedWhere x a)
  | y@(.app2 f a b) => pureNeededBy y x || (f.valued && pureValuedWhere x a && pureValuedWhere x b)
  | y@(.app3 f a b c) => pureNeededBy y x || (f.valued && pureValuedWhere x a && pureValuedWhere x b && pureValuedWhere x c)
  | .const _ => true
  | y => pureNeededBy y x

theorem pureValuedWhere_eq (x : SymTerm) : ∀ y : SymTerm, pureValuedWhere x y = x.valuedWhere y
  | .const _ => rfl
  | .var _ => by simp [pureValuedWhere, SymTerm.valuedWhere, pureNeededBy_eq]
  | .unknown => by simp [pureValuedWhere, SymTerm.valuedWhere, pureNeededBy_eq]
  | .app1 f a => by simp [pureValuedWhere, SymTerm.valuedWhere, pureNeededBy_eq, pureValuedWhere_eq x a]
  | .app2 f a b => by simp [pureValuedWhere, SymTerm.valuedWhere, pureNeededBy_eq, pureValuedWhere_eq x a, pureValuedWhere_eq x b]
  | .app3 f a b c => by
    simp [pureValuedWhere, SymTerm.valuedWhere, pureNeededBy_eq,
      pureValuedWhere_eq x a, pureValuedWhere_eq x b, pureValuedWhere_eq x c]

/-- Kernel-reducible mirror of `SymTerm.halfOfPack`. -/
def pureHalfOfPack (f : Fn1) (q : PackTy) (x y : SymTerm) : SymTerm :=
  let lowBits (z : SymTerm) : SymTerm :=
    .app2 (.ibin .and ⟨.b, q.part⟩) z (.const ((2 : ℤ) ^ q.part.bits - 1))
  match f with
  | .lo p =>
    if p == q then (if x.dataRoot then x else if pureValuedWhere x y then lowBits x else .app1 f (.app2 (.pack q) x y))
    else .app1 f (.app2 (.pack q) x y)
  | .hi p =>
    if p == q then (if y.dataRoot then y else if pureValuedWhere y x then lowBits y else .app1 f (.app2 (.pack q) x y))
    else .app1 f (.app2 (.pack q) x y)
  | _ => .app1 f (.app2 (.pack q) x y)

theorem pureHalfOfPack_eq (f : Fn1) (q : PackTy) (x y : SymTerm) :
    pureHalfOfPack f q x y = SymTerm.halfOfPack f q x y := by
  cases f <;> simp [pureHalfOfPack, SymTerm.halfOfPack, pureValuedWhere_eq]

/-- Kernel-reducible mirror of `SymTerm.mk2` (zero `DecidableEq SymTerm`). -/
def pureMk2 (f : Fn2) (a b : SymTerm) : SymTerm :=
  match f, a, b with
  | f, .const x, .const y =>
    match f.eval x y with
    | some z => .const z
    | none => if f.isData then .app2 f (.const x) (.const y) else .unknown
  | .pbin .and, .const 0, _ | .pbin .and, _, .const 0 => .const 0
  | .pbin .or, .const 1, _ | .pbin .or, _, .const 1 => .const 1
  | .pbin .and, .const 1, c | .pbin .and, c, .const 1
  | .pbin .or, .const 0, c | .pbin .or, c, .const 0 => c
  | .pack q, .app1 (.lo q₁) x, .app1 (.hi q₂) y =>
    if q₁ == q && q₂ == q && symTermEq x y && x.intWidth? == some q.whole then x
    else .app2 (.pack q) (.app1 (.lo q₁) x) (.app1 (.hi q₂) y)
  | .pack q, a, b =>
    if isUnknownTerm a && isUnknownTerm b then .unknown else .app2 (.pack q) a b
  | .pbin op, a, b =>
    if isUnknownTerm a && isUnknownTerm b then .unknown
    else if op == .xor && (isUnknownTerm a || isUnknownTerm b) then .unknown
    else .app2 (.pbin op) a b
  | .ibin .rem t, .app2 (.ibin .rem t') x (.const c), .const d =>
    if t == t' && decide (0 < t.read c) && (t.read c == t.read d) && !isUnknownTerm x &&
        ((t.basic == .s && decide (t.read c ≤ 2 ^ (t.width.bits - 1))) ||
         (t.basic != .s && x.nonnegValue)) then
      .app2 (.ibin .rem t') x (.const c)
    else .app2 (.ibin .rem t) (.app2 (.ibin .rem t') x (.const c)) (.const d)
  | .ibin .add t, x, .const 0 =>
    if x.intWidth? == some t.width then x
    else if isUnknownTerm x then .unknown
    else .app2 (.ibin .add t) x (.const 0)
  | .ibin .add t, .const 0, x =>
    if x.intWidth? == some t.width then x
    else if isUnknownTerm x then .unknown
    else .app2 (.ibin .add t) (.const 0) x
  | f, a, b =>
    if isUnknownTerm a || isUnknownTerm b then .unknown else .app2 f a b

theorem pureMk2_eq (f : Fn2) (a b : SymTerm) : pureMk2 f a b = SymTerm.mk2 f a b := by
  unfold pureMk2 SymTerm.mk2
  split
  all_goals simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne,
    beq_iff_eq, decide_eq_true_eq, isUnknownTerm_iff, isUnknownTerm_false_iff, symTermEq_iff, and_assoc]
  all_goals rfl

/-- Kernel-reducible mirror of `SymTerm.mk3` for non-`.selp` operators (zero `DecidableEq SymTerm`). -/
def pureMk3 (f : Fn3) (a b c : SymTerm) : SymTerm :=
  match f, a, b, c with
  | f, .const x, .const y, .const z =>
    match f.eval x y z with
    | some r => .const r
    | none => if f.isData then .app3 f (.const x) (.const y) (.const z) else .unknown
  | .madLo t, .const x, .const y, c =>
    if isUnknownTerm c then .unknown else pureMk2 (.ibin .add t) (.const ((x * y) % 2 ^ t.width.bits)) c
  | .madWide t, .const x, .const y, c =>
    if isUnknownTerm c then .unknown
    else if t.width == .w64 then .app3 (.madWide t) (.const x) (.const y) c
    else pureMk2 (.ibin .add ⟨t.basic, t.width.dbl⟩) (.const ((t.read x * t.read y) % 2 ^ t.width.dbl.bits)) c
  | f, a, b, c =>
    if isUnknownTerm a || isUnknownTerm b || isUnknownTerm c then .unknown else .app3 f a b c

theorem pureMk3_eq {f : Fn3} (hf : f ≠ .selp) (a b c : SymTerm) :
    pureMk3 f a b c = SymTerm.mk3 f a b c := by
  cases f with
  | selp => exact absurd rfl hf
  | _ =>
    cases a <;> cases b <;> cases c <;>
      (simp only [pureMk3, SymTerm.mk3, isUnknownTerm, pureMk2_eq,
        Bool.or_false, Bool.or_true,
        beq_iff_eq, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, or_self, or_true, true_or]; try rfl)

/-- Kernel-reducible mirror of `SymTerm.mk1` (zero `DecidableEq SymTerm`). -/
def pureMk1 (f : Fn1) : SymTerm → SymTerm
  | .const x =>
    match f.eval x with
    | some z => .const z
    | none => if f.isData || f.uninterpreted then .app1 f (.const x) else .unknown
  | .unknown => .unknown
  | .app2 (.pack q) x y => pureHalfOfPack f q x y
  | .app2 (.ibin .or t) x y => SymTerm.halfOfOr f t x y
  | .app2 (.fbin op s t) x y =>
    if SymTerm.laneHalf f t then pureMk2 (.fbin op s t.lane) (pureMk1 f x) (pureMk1 f y)
    else .app1 f (.app2 (.fbin op s t) x y)
  | .app3 (.ffma s t) x y z =>
    if SymTerm.laneHalf f t then pureMk3 (.ffma s t.lane) (pureMk1 f x) (pureMk1 f y) (pureMk1 f z)
    else .app1 f (.app3 (.ffma s t) x y z)
  | .app1 (.fun1 op s t) x =>
    if SymTerm.laneHalf f t then
      match pureMk1 f x with
      | .unknown => .unknown
      | y => .app1 (.fun1 op s t.lane) y
    else .app1 f (.app1 (.fun1 op s t) x)
  | .app1 g x => if SymTerm.truncOfZext f g && x.dataRoot then x else .app1 f (.app1 g x)
  | a => .app1 f a

theorem pureMk1_eq (f : Fn1) : ∀ a : SymTerm, pureMk1 f a = SymTerm.mk1 f a
  | .const _ => rfl
  | .unknown => rfl
  | .var _ => rfl
  | .app1 g x => by
    cases g with
    | fun1 op s t =>
      simp only [pureMk1, SymTerm.mk1, pureMk1_eq f x]
      rfl
    | _ => rfl
  | .app2 g x y => by
    cases g with
    | pack q => exact pureHalfOfPack_eq f q x y
    | ibin op t => cases op <;> rfl
    | fbin op s t =>
      simp only [pureMk1, SymTerm.mk1, pureMk2_eq, pureMk1_eq f x, pureMk1_eq f y]
    | _ => rfl
  | .app3 g x y z => by
    cases g with
    | ffma s t =>
      simp only [pureMk1, SymTerm.mk1, pureMk3_eq (f := .ffma s t.lane) (by simp),
        pureMk1_eq f x, pureMk1_eq f y, pureMk1_eq f z]
    | _ => rfl

/-- Kernel-reducible mirror of `mkSelpSimple` (pattern-matches `.const 1` / `.const 0` and uses `symTermEq`). -/
def mkSelpPure (c t f : SymTerm) : SymTerm :=
  match c with
  | .const 1 => t
  | .const 0 => f
  | _ => if symTermEq t f then t else .app3 .selp c t f

theorem mkSelpPure_eq (c t f : SymTerm) : mkSelpPure c t f = mkSelpSimple c t f := by
  cases c with
  | const z =>
    by_cases h1 : z = 1
    · subst h1; rfl
    · by_cases h0 : z = 0
      · subst h0; rfl
      · simp [mkSelpPure, mkSelpSimple, h1, h0, symTermEq_eq_beq]
  | _ => simp [mkSelpPure, mkSelpSimple, symTermEq_eq_beq]

/-- Kernel-reducible mirror of `mkAndSimple` (pattern-matches `.const 1`). -/
def mkAndPure (a b : SymTerm) : SymTerm :=
  match a, b with
  | .const 1, b => b
  | a, .const 1 => a
  | a, b => .app2 (.pbin .and) a b

theorem mkAndPure_eq (a b : SymTerm) : mkAndPure a b = mkAndSimple a b := by
  cases a with
  | const x =>
    by_cases hx : x = 1
    · subst hx; simp [mkAndPure, mkAndSimple]
    · cases b with
      | const y =>
        by_cases hy : y = 1
        · subst hy; simp [mkAndPure, mkAndSimple, hx]
        · simp [mkAndPure, mkAndSimple, hx, hy]
      | _ => simp [mkAndPure, mkAndSimple, hx]
  | _ =>
    cases b with
    | const y =>
      by_cases hy : y = 1
      · subst hy; simp [mkAndPure, mkAndSimple]
      · simp [mkAndPure, mkAndSimple, hy]
    | _ => simp [mkAndPure, mkAndSimple]

/-- Kernel-reducible mirror of `guardReads`. -/
def guardReadsPure (g : SymTerm) (rs : List SymGlobalRead) : List SymGlobalRead :=
  rs.map fun sr => { sr with guard := mkAndPure g sr.guard }

theorem guardReadsPure_eq (g : SymTerm) (rs : List SymGlobalRead) :
    guardReadsPure g rs = guardReads g rs := by
  simp [guardReadsPure, guardReads, mkAndPure_eq]

/-- Kernel-reducible mirror of `sregTermBlock`. -/
def sregTermBlockPure (block : Dim3) : SReg → SymTerm
  | .tidX => if block.y * block.z == 1 then .var .tid else pureMk2 (.ibin .rem ⟨.u, .w32⟩) (.var .tid) (.const block.x)
  | .tidY => if block.y == 1 then .const 0 else pureMk2 (.ibin .rem ⟨.u, .w32⟩) (pureMk2 (.ibin .div ⟨.u, .w32⟩) (.var .tid) (.const block.x)) (.const block.y)
  | .tidZ => if block.z == 1 then .const 0 else pureMk2 (.ibin .div ⟨.u, .w32⟩) (.var .tid) (.const (block.x * block.y))
  | .laneid => pureMk2 (.ibin .rem ⟨.u, .w32⟩) (.var .tid) (.const 32)
  | .ntidX => .const block.x
  | .ntidY => .const block.y
  | .ntidZ => .const block.z
  | .ctaidX => .var (.sreg .ctaidX)
  | .ctaidY => .var (.sreg .ctaidY)
  | .ctaidZ => .var (.sreg .ctaidZ)
  | .nctaidX => .var (.sreg .nctaidX)
  | .nctaidY => .var (.sreg .nctaidY)
  | .nctaidZ => .var (.sreg .nctaidZ)
  | .clusterCtaidX | .clusterCtaidY | .clusterCtaidZ | .clusterCtarank => .const 0
  | .clusterNctaidX | .clusterNctaidY | .clusterNctaidZ | .clusterNctarank => .const 1
  | .clusteridX => .var (.sreg .ctaidX)
  | .clusteridY => .var (.sreg .ctaidY)
  | .clusteridZ => .var (.sreg .ctaidZ)
  | .nclusteridX => .var (.sreg .nctaidX)
  | .nclusteridY => .var (.sreg .nctaidY)
  | .nclusteridZ => .var (.sreg .nctaidZ)
  | .gridid => .var (.sreg .gridid)

theorem sregTermBlockPure_eq (block : Dim3) (s : SReg) :
    sregTermBlockPure block s = sregTermBlock block s := by
  cases s <;> simp [sregTermBlockPure, sregTermBlock, pureMk2_eq]

/-- Kernel-reducible mirror of `vecCellTerm`. -/
def vecCellTermPure (base : SymTerm) (t : ITy) (j : Nat) : SymTerm :=
  if j == 0 then base else pureMk2 (.ibin .add ⟨.b, .w64⟩) base (.const (j * t.width.bytes))

theorem vecCellTermPure_eq (base : SymTerm) (t : ITy) (j : Nat) :
    vecCellTermPure base t j = vecCellTerm base t j := by
  simp [vecCellTermPure, vecCellTerm, pureMk2_eq]

/-- Kernel-reducible mirror of `SymRegs.paramValue` (uses `pureMk1`). -/
def pureParamValue (t : ITy) (w : Width) (addr : SymTerm) (i : Nat) : SymTerm :=
  match addr with
  | .const off =>
    let v := .var (.param (off.toNat + i * t.width.bytes) t.width)
    if w == t.width then v else pureMk1 (.cvt (t.basic == .s) t.width false w w) v
  | _ => .unknown

theorem pureParamValue_eq (t : ITy) (w : Width) (addr : SymTerm) (i : Nat) :
    pureParamValue t w addr i = SymRegs.paramValue t w addr i := by
  cases addr with
  | const off =>
    cases htb : t.basic <;> (simp only [pureParamValue, SymRegs.paramValue, htb, pureMk1_eq, beq_iff_eq]; rfl)
  | _ => rfl

/-! ## 2. Pure Association-List Register File (`PureRegs`, Zero `Std.HashMap`) -/

/-- Association-list update (replaces in-place to keep list length bounded by distinct registers). -/
def assocSet : List (RegKey × SymTerm) → RegKey → SymTerm → List (RegKey × SymTerm)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
    if k' == k then (k, v) :: rest else (k', v') :: assocSet rest k v

theorem lookup_assocSet (l : List (RegKey × SymTerm)) (k k' : RegKey) (v : SymTerm) :
    (assocSet l k v).lookup k' = if k' == k then some v else l.lookup k' := by
  induction l with
  | nil => simp only [assocSet, List.lookup]; cases k' == k <;> rfl
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    simp only [assocSet]
    by_cases h0 : k0 == k
    · have hk0 : k0 = k := beq_iff_eq.mp h0
      subst hk0
      simp only [beq_self_eq_true, ↓reduceIte, List.lookup]
      cases k' == k0 <;> rfl
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, List.lookup]
      by_cases h'0 : k' == k0
      · have hk' : k' = k0 := beq_iff_eq.mp h'0
        subst hk'
        have hne : (k' == k) = false := by
          rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp at h0
        simp [hne]
      · simp only [h'0, ih]

/-- Pure list-backed symbolic register map (100% kernel-reducible). -/
structure PureRegs where
  entries : List (RegKey × SymTerm) := []
  base    : SymTerm := .const 0
  deriving Repr

def initPureRegs0 : PureRegs := {}

namespace PureRegs

def get (pr : PureRegs) (τ : Ty) (i : Nat) : SymTerm :=
  (pr.entries.lookup (tyCode τ, i)).getD (.var (.initReg (tyCode τ) i))

def set (pr : PureRegs) (τ : Ty) (i : Nat) (v : SymTerm) : PureRegs :=
  { pr with entries := assocSet pr.entries (tyCode τ, i) v }

def sharedAddr (pr : PureRegs) (w : Width) (off : Int) : SymTerm :=
  match pr.base with
  | .const b => .const ((b + off) % 2 ^ w.bits)
  | _ => pureMk2 (.ibin .add ⟨.b, w⟩) pr.base (.const (off % 2 ^ w.bits))

def opnd (pr : PureRegs) : {τ : Ty} → Operand τ → SymTerm
  | τ, .reg x => pr.get τ x.idx
  | .pred, .imm b => .const (if b then 1 else 0)
  | .bits w, .imm z => .const (z % 2 ^ w.bits)
  | .pred, .shared _ => .unknown
  | .bits w, .shared off => pr.sharedAddr w off

def addr (pr : PureRegs) : {τ : Ty} → Address τ → SymTerm
  | .bits w, .reg x off =>
    if off == 0 then pr.get (.bits w) x.idx
    else pureMk2 (.ibin .add ⟨.b, w⟩) (pr.get (.bits w) x.idx) (.const off)
  | .bits w, .imm a => .const (a % 2 ^ w.bits)
  | .bits w, .wide x off =>
    let a := if off == 0 then pr.get (.bits .w64) x.idx
             else pureMk2 (.ibin .add ⟨.b, .w64⟩) (pr.get (.bits .w64) x.idx) (.const off)
    pureMk1 (.cvt false .w64 false w w) a
  | .bits w, .shared off => pr.sharedAddr w off
  | .pred, _ => .unknown

def guard (pr : PureRegs) (g : Guard) : SymTerm :=
  let p := pr.get .pred g.pred.idx
  if g.neg then pureMk1 .pnot p else p

/-- Propositional projection from `PureRegs` to `SymRegs` (never reduced by the kernel!). -/
def toSymRegs (pr : PureRegs) : SymRegs :=
  { map := pr.entries.foldr (fun kv m => m.insert kv.1 kv.2) {}, base := pr.base }

theorem toSymRegs_base (pr : PureRegs) : pr.toSymRegs.base = pr.base := rfl

private theorem foldr_insert_getElem? (l : List (RegKey × SymTerm)) (k : RegKey) :
    (l.foldr (fun kv (m : Std.HashMap RegKey SymTerm) => m.insert kv.1 kv.2) {})[k]? = l.lookup k := by
  induction l with
  | nil => simp [List.lookup]
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    simp only [List.foldr_cons, List.lookup, Std.HashMap.getElem?_insert]
    by_cases h : k == k0
    · have hk : k = k0 := beq_iff_eq.mp h
      subst hk; simp
    · have h' : (k0 == k) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; subst heq; simp at h
      simp [h, h', ih]

theorem toSymRegs_get (pr : PureRegs) (τ : Ty) (i : Nat) :
    pr.toSymRegs.get τ i = pr.get τ i := by
  simp only [SymRegs.get, PureRegs.get, toSymRegs, Std.HashMap.getD_eq_getD_getElem?,
    foldr_insert_getElem?]

theorem toSymRegs_sharedAddr (pr : PureRegs) (w : Width) (off : Int) :
    pr.toSymRegs.sharedAddr w off = pr.sharedAddr w off := by
  unfold SymRegs.sharedAddr sharedAddr
  cases hb : pr.base <;> simp [toSymRegs_base, hb, pureMk2_eq]

theorem toSymRegs_opnd (pr : PureRegs) {τ : Ty} (a : Operand τ) :
    pr.toSymRegs.opnd a = pr.opnd a := by
  cases a with
  | reg x => exact pr.toSymRegs_get τ x.idx
  | imm _ => cases τ <;> rfl
  | shared off =>
    cases τ with
    | pred => rfl
    | bits w => exact pr.toSymRegs_sharedAddr w off

theorem toSymRegs_addr (pr : PureRegs) {τ : Ty} (a : Address τ) :
    pr.toSymRegs.addr a = pr.addr a := by
  cases a with
  | reg x off =>
    cases τ with
    | pred => rfl
    | bits w => simp [SymRegs.addr, addr, toSymRegs_get, pureMk2_eq]
  | imm a' => cases τ <;> rfl
  | wide x off =>
    cases τ with
    | pred => rfl
    | bits w => simp [SymRegs.addr, addr, toSymRegs_get, pureMk1_eq, pureMk2_eq]
  | shared off =>
    cases τ with
    | pred => rfl
    | bits w => exact pr.toSymRegs_sharedAddr w off

theorem toSymRegs_guard (pr : PureRegs) (g : Guard) :
    pr.toSymRegs.guard g = pr.guard g := by
  simp [SymRegs.guard, guard, toSymRegs_get, pureMk1_eq]

private theorem tyCode_inj_pure {τ₁ τ₂ : Ty} (h : tyCode τ₁ = tyCode τ₂) : τ₁ = τ₂ := by
  cases τ₁ with
  | pred => cases τ₂ with | pred => rfl | bits w => cases w <;> simp [tyCode] at h
  | bits w₁ =>
    cases τ₂ with
    | pred => cases w₁ <;> simp [tyCode] at h
    | bits w₂ => cases w₁ <;> cases w₂ <;> simp [tyCode] at h ⊢

theorem toSymRegs_set_get (pr : PureRegs) (τ : Ty) (i : Nat) (v : SymTerm) (τ' : Ty) (j : Nat) :
    (pr.set τ i v).toSymRegs.get τ' j = (pr.toSymRegs.set τ i v).get τ' j := by
  rw [toSymRegs_get, SymRegs.get_set]
  simp only [PureRegs.get, PureRegs.set, lookup_assocSet]
  by_cases h : (tyCode τ', j) = (tyCode τ, i)
  · have hbeq : ((tyCode τ', j) == (tyCode τ, i)) = true := beq_iff_eq.mpr h
    have h1 := Prod.mk.inj h
    have hτ : τ' = τ := tyCode_inj_pure h1.1
    have hj : j = i := h1.2
    subst hτ; subst hj
    simp
  · have hbeq : ((tyCode τ', j) == (tyCode τ, i)) = false := beq_eq_false_iff_ne.mpr h
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    split_ifs with heq
    · obtain ⟨rfl, rfl⟩ := heq
      exact absurd rfl h
    · rw [toSymRegs_get, PureRegs.get]

theorem describesVal_congr {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {r₁ r₂ : SymRegs} {rf : RegFile 𝕜}
    (hget : ∀ τ k, r₁.get τ k = r₂.get τ k)
    (h : r₁.DescribesVal envV M₀ rf) : r₂.DescribesVal envV M₀ rf :=
  fun τ k => (hget τ k) ▸ h τ k

theorem toSymRegs_init : initPureRegs0.toSymRegs = StepVal.initSymRegs0 := rfl

end PureRegs

/-- Pure guard term for a guarded instruction. -/
def gInstrGuardTermPure (pr : PureRegs) (gi : GInstr) : SymTerm :=
  match gi.guard with
  | none => .const 1
  | some g => pr.guard g

theorem gInstrGuardTermPure_eq (pr : PureRegs) (gi : GInstr) :
    gInstrGuardTermPure pr gi = gInstrGuardTerm pr.toSymRegs gi := by
  unfold gInstrGuardTermPure gInstrGuardTerm
  cases gi.guard with
  | none => rfl
  | some g => exact (pr.toSymRegs_guard g).symm

/-- Pure guarded step over destination registers (mirrors `stepGuardedSimple`). -/
def stepGuardedPure (g : SymTerm) (rOld rNew : PureRegs) (dsts : List (Ty × Nat)) : PureRegs :=
  match g with
  | .const 1 => rNew
  | _ => dsts.foldl (fun (r : PureRegs) (p : Ty × Nat) => r.set p.1 p.2 (mkSelpPure g (rNew.get p.1 p.2) (rOld.get p.1 p.2))) rOld

theorem stepGuardedPure_base {g : SymTerm} {rOld rNew : PureRegs} {dsts : List (Ty × Nat)}
    (hb : rNew.base = rOld.base) :
    (stepGuardedPure g rOld rNew dsts).base = rOld.base := by
  have hfold : ∀ (l : List (Ty × Nat)) (r0 : PureRegs), (l.foldl (fun (r : PureRegs) (p : Ty × Nat) =>
      r.set p.1 p.2 (mkSelpPure g (rNew.get p.1 p.2) (rOld.get p.1 p.2))) r0).base = r0.base := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ rest ih => intro _; exact ih _
  cases g with
  | const z =>
    by_cases h1 : z = 1
    · subst h1; exact hb
    · simp only [stepGuardedPure]; split <;> [exact hb; exact hfold dsts rOld]
  | _ => exact hfold dsts rOld

theorem stepGuardedPure_get_eq (g : SymTerm) (rOld rNew : PureRegs) (dsts : List (Ty × Nat)) (τ : Ty) (k : Nat) :
    (stepGuardedPure g rOld rNew dsts).toSymRegs.get τ k =
      (stepGuardedSimple g rOld.toSymRegs rNew.toSymRegs dsts).get τ k := by
  have hgen : ∀ (l : List (Ty × Nat)) (p0 : PureRegs) (s0 : SymRegs),
      (∀ τ' k', p0.toSymRegs.get τ' k' = s0.get τ' k') →
      ∀ τ' k',
        (l.foldl (fun (r : PureRegs) (p : Ty × Nat) =>
          r.set p.1 p.2 (mkSelpPure g (rNew.get p.1 p.2) (rOld.get p.1 p.2))) p0).toSymRegs.get τ' k' =
        (l.foldl (fun (r : SymRegs) (p : Ty × Nat) =>
          r.set p.1 p.2 (mkSelpSimple g (rNew.toSymRegs.get p.1 p.2) (rOld.toSymRegs.get p.1 p.2))) s0).get τ' k' := by
    intro l
    induction l with
    | nil => intro p0 s0 h; exact h
    | cons d rest ih =>
      intro p0 s0 h
      rcases d with ⟨τd, kd⟩
      simp only [List.foldl_cons]
      apply ih
      intro τ' k'
      rw [PureRegs.toSymRegs_set_get, SymRegs.get_set, SymRegs.get_set]
      rw [mkSelpPure_eq, ← PureRegs.toSymRegs_get rNew, ← PureRegs.toSymRegs_get rOld]
      split_ifs
      · rfl
      · exact h τ' k'
  unfold stepGuardedPure stepGuardedSimple
  by_cases hg1 : g = .const 1
  · subst hg1; simp
  · have hbeq : (g == .const 1) = false := beq_eq_false_iff_ne.mpr hg1
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases g with
    | const z => exact hgen dsts rOld rOld.toSymRegs (fun _ _ => rfl) τ k
    | _ => exact hgen dsts rOld rOld.toSymRegs (fun _ _ => rfl) τ k

/-- Pure fast-path-free branch merge over `PureRegs`. -/
def mergeSimplePure (c : SymTerm) (a b : PureRegs) : PureRegs :=
  let keys := (a.entries.map (·.1)) ++ (b.entries.map (·.1))
  { base := a.base
    entries := keys.foldl (init := []) fun acc k =>
      assocSet acc k (mkSelpPure c
        ((a.entries.lookup k).getD (.var (.initReg k.1 k.2)))
        ((b.entries.lookup k).getD (.var (.initReg k.1 k.2)))) }

theorem mergeSimplePure_base (c : SymTerm) (a b : PureRegs) :
    (mergeSimplePure c a b).base = a.base := rfl

private theorem lookup_foldl_assocSet (f : RegKey → SymTerm) :
    ∀ (ks : List RegKey) (acc : List (RegKey × SymTerm)) (k : RegKey),
      (ks.foldl (fun m k' => assocSet m k' (f k')) acc).lookup k =
        if k ∈ ks then some (f k) else acc.lookup k
  | [], acc, k => by simp
  | k0 :: rest, acc, k => by
    simp only [List.foldl_cons, List.mem_cons]
    rw [lookup_foldl_assocSet f rest _ k]
    by_cases hmem : k ∈ rest
    · simp [hmem]
    · simp only [hmem, ↓reduceIte, or_false, lookup_assocSet]
      by_cases hk : k = k0
      · subst hk; simp
      · have hbeq : (k == k0) = false := beq_eq_false_iff_ne.mpr hk
        simp [hk, hbeq]

private theorem mem_of_lookup_eq_some_pure {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k0, v0) :: rest, k, v, h => by
    simp only [List.lookup] at h
    by_cases hk : k == k0
    · have heq : k = k0 := beq_iff_eq.mp hk
      subst heq; simp only [beq_self_eq_true, Option.some.injEq] at h; subst h
      exact List.mem_cons_self
    · simp only [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_pure h)

theorem describesVal_mergeSimplePure {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {envV : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c : SymTerm} {p : Bool}
    {a b : PureRegs} {rf : RegFile 𝕜}
    (hc : ReadsVal envV M₀ .pred c p)
    (ha : p = true → a.toSymRegs.DescribesVal envV M₀ rf)
    (hb : p = false → b.toSymRegs.DescribesVal envV M₀ rf) :
    (mergeSimplePure c a b).toSymRegs.DescribesVal envV M₀ rf := by
  intro τ k
  rw [PureRegs.toSymRegs_get]
  simp only [PureRegs.get, mergeSimplePure]
  rw [lookup_foldl_assocSet]
  set key : RegKey := (tyCode τ, k)
  by_cases hmem : key ∈ a.entries.map (·.1) ++ b.entries.map (·.1)
  · simp only [hmem, ↓reduceIte, Option.getD_some, mkSelpPure_eq]
    have ha' : p = true → ReadsVal envV M₀ τ ((a.entries.lookup key).getD (.var (.initReg key.1 key.2))) (rf.get ⟨k⟩) := by
      intro hp; simpa [key, PureRegs.toSymRegs_get, PureRegs.get] using ha hp τ k
    have hb' : p = false → ReadsVal envV M₀ τ ((b.entries.lookup key).getD (.var (.initReg key.1 key.2))) (rf.get ⟨k⟩) := by
      intro hp; simpa [key, PureRegs.toSymRegs_get, PureRegs.get] using hb hp τ k
    simpa using readsVal_mkSelpSimple hc ha' hb'
  · simp only [hmem, ↓reduceIte, List.lookup, Option.getD_none]
    have hna : a.entries.lookup key = none := by
      cases hl : a.entries.lookup key with
      | none => rfl
      | some v =>
        exfalso; apply hmem
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(key, v), mem_of_lookup_eq_some_pure hl, rfl⟩)
    have hnb : b.entries.lookup key = none := by
      cases hl : b.entries.lookup key with
      | none => rfl
      | some v =>
        exfalso; apply hmem
        exact List.mem_append_right _ (List.mem_map.mpr ⟨(key, v), mem_of_lookup_eq_some_pure hl, rfl⟩)
    cases p
    · have := hb rfl τ k
      rw [PureRegs.toSymRegs_get, PureRegs.get] at this
      simpa [key, hnb] using this
    · have := ha rfl τ k
      rw [PureRegs.toSymRegs_get, PureRegs.get] at this
      simpa [key, hna] using this

/-! ## 3. Decoupled Parameter Specification (`ParamSpec`) & Kernel-Reducible `pureExecStmt` -/

/-- Compact parameter metadata `(offset, width, isInt)` so `pureExecStmt` never unfolds `KernelSummary`
during kernel reduction. -/
abbrev ParamSpec := Nat × Width × Bool

def paramSpecIntVar (ps : List ParamSpec) : Var → Bool
  | .tid => true
  | .sreg _ => true
  | .sharedWindowHigh => true
  | .param off w => ps.any fun p => p.1 == off && p.2.1 == w && p.2.2
  | _ => false

def paramSpecHas (ps : List ParamSpec) (off : Nat) (w : Width) : Bool :=
  ps.any fun p => p.1 == off && p.2.1 == w

/-- Check that every entry of `ps` is certified by `E : KernelSummary`. -/
def paramSpecsCheck (E : KernelSummary) (ps : List ParamSpec) : Bool :=
  ps.all fun p => E.params.contains (p.1, p.2.1) && (!p.2.2 || E.isIntParam p.1 p.2.1)

/-- Soundness predicate connecting compact `ps` to `E : KernelSummary`. -/
def ParamSpecsValid (E : KernelSummary) (ps : List ParamSpec) : Prop :=
  ∀ off w b, (off, w, b) ∈ ps → (off, w) ∈ E.params ∧ (b = true → E.isIntParam off w = true)

theorem paramSpecsValid_of_check {E : KernelSummary} {ps : List ParamSpec}
    (h : paramSpecsCheck E ps = true) : ParamSpecsValid E ps := by
  intro off w b hmem
  have hall := (List.all_eq_true.mp h) (off, w, b) hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_true_eq] at hall
  refine ⟨hall.1, fun hb => ?_⟩
  rcases hall.2 with hf | ht
  · rw [hb] at hf; cases hf
  · exact ht

theorem paramSpecHas_implies_mem {E : KernelSummary} {ps : List ParamSpec}
    (h : ParamSpecsValid E ps) {off : Nat} {w : Width}
    (hhas : paramSpecHas ps off w = true) : E.params.contains (off, w) = true := by
  simp only [paramSpecHas, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhas
  obtain ⟨⟨o', w', b'⟩, hmem, ho, hw⟩ := hhas
  subst ho; subst hw
  simp only [List.contains_eq_mem, decide_eq_true_eq]
  exact (h o' w' b' hmem).1

theorem paramSpecIntVar_le_defIntVar {E : KernelSummary} {ps : List ParamSpec}
    (h : ParamSpecsValid E ps) (v : Var) (hv : paramSpecIntVar ps v = true) :
    defIntVar E v = true := by
  cases v with
  | tid | sreg _ | sharedWindowHigh => rfl
  | param off w =>
    simp only [paramSpecIntVar, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨o', w', b'⟩, hmem, ⟨ho, hw⟩, hb⟩ := hv
    subst ho; subst hw; subst hb
    obtain ⟨hm, hi⟩ := h o' w' true hmem
    simp [defIntVar, List.contains_eq_mem, hm, hi rfl]
  | _ => simp [paramSpecIntVar] at hv

private theorem isIntOnly_mono {d₁ d₂ : Var → Bool} (h : ∀ v, d₁ v = true → d₂ v = true) :
    ∀ x : SymTerm, isIntOnly d₁ x = true → isIntOnly d₂ x = true
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, hv => h v hv
  | .app1 f a, ha => by
    simp only [isIntOnly, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, isIntOnly_mono h a ha.2⟩
  | .app2 f a b, hab => by
    simp only [isIntOnly, Bool.and_eq_true] at hab ⊢
    exact ⟨⟨hab.1.1, isIntOnly_mono h a hab.1.2⟩, isIntOnly_mono h b hab.2⟩
  | .app3 f a b c, habc => by
    simp only [isIntOnly, Bool.and_eq_true] at habc ⊢
    exact ⟨⟨⟨habc.1.1.1, isIntOnly_mono h a habc.1.1.2⟩, isIntOnly_mono h b habc.1.2⟩, isIntOnly_mono h c habc.2⟩

private theorem isTotalInt_mono {d₁ d₂ : Var → Bool} (h : ∀ v, d₁ v = true → d₂ v = true) :
    ∀ x : SymTerm, isTotalInt d₁ x = true → isTotalInt d₂ x = true
  | .const _, _ => rfl
  | .unknown, h' => by simp [isTotalInt] at h'
  | .var v, hv => h v hv
  | .app1 f a, ha => by
    simp only [isTotalInt, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, isTotalInt_mono h a ha.2⟩
  | .app2 f a b, hab => by
    simp only [isTotalInt, Bool.and_eq_true] at hab ⊢
    exact ⟨⟨hab.1.1, isTotalInt_mono h a hab.1.2⟩, isTotalInt_mono h b hab.2⟩
  | .app3 f a b c, habc => by
    simp only [isTotalInt, Bool.and_eq_true] at habc ⊢
    exact ⟨⟨⟨habc.1.1.1, isTotalInt_mono h a habc.1.1.2⟩, isTotalInt_mono h b habc.1.2⟩, isTotalInt_mono h c habc.2⟩

private theorem isTotalPred_mono {d₁ d₂ : Var → Bool} (h : ∀ v, d₁ v = true → d₂ v = true) :
    ∀ x : SymTerm, isTotalPred d₁ x = true → isTotalPred d₂ x = true := by
  intro x
  induction x with
  | const z =>
    intro hz; unfold isTotalPred at hz ⊢; split at hz <;> simp_all
  | var _ | unknown =>
    intro hz; simp [isTotalPred] at hz
  | app1 f a ih =>
    intro hz
    cases f with
    | pnot => exact ih hz
    | _ => simp [isTotalPred] at hz
  | app2 f a b iha ihb =>
    intro hz
    cases f with
    | pbin _ =>
      simp only [isTotalPred, Bool.and_eq_true] at hz ⊢
      exact ⟨iha hz.1, ihb hz.2⟩
    | setp _ t =>
      simp only [isTotalPred, Bool.and_eq_true] at hz ⊢
      exact ⟨⟨hz.1.1, isTotalInt_mono h a hz.1.2⟩, isTotalInt_mono h b hz.2⟩
    | _ => simp [isTotalPred] at hz
  | app3 f c a b _ iha ihb =>
    intro hz
    cases f with
    | selp =>
      simp only [isTotalPred, Bool.and_eq_true] at hz ⊢
      exact ⟨⟨isTotalInt_mono h c hz.1.1, iha hz.1.2⟩, ihb hz.2⟩
    | _ => simp [isTotalPred] at hz

/-- Kernel-reducible single-instruction symbolic stepper (zero `Std.HashMap`, zero `withPtrEqDecEq`). -/
def pureStepInstr (block : Dim3) (ps : List ParamSpec) (pr : PureRegs) (i : Instr) :
    Option (PureRegs × List SymGlobalRead) :=
  let defV := paramSpecIntVar ps
  match i with
  | .movSReg d s =>
    if s.width == .w32 then some (pr.set B32 d.idx (sregTermBlockPure block s), []) else none
  | .mov τ d s =>
    some (pr.set τ d.idx (pr.opnd s), [])
  | .unpack p lo hi s =>
    let x := pr.opnd s
    let r1 := match lo with | some d => pr.set (.bits p.part) d.idx (pureMk1 (.lo p) x) | none => pr
    let r2 := match hi with | some d => r1.set (.bits p.part) d.idx (pureMk1 (.hi p) x) | none => r1
    some (r2, [])
  | .pack p d lo hi =>
    if isDataNonIntTerm (pr.opnd lo) && isDataNonIntTerm (pr.opnd hi) then
      some (pr.set (.bits p.whole) d.idx (pureMk2 (.pack p) (pr.opnd lo) (pr.opnd hi)), [])
    else none
  | .selp t d a b c =>
    some (pr.set (.bits t.width) d.idx (mkSelpPure (pr.opnd c) (pr.opnd a) (pr.opnd b)), [])
  | .fbin op m t d a b =>
    some (pr.set (.bits t.width) d.idx (pureMk2 (.fbin op m.recorded t) (pr.opnd a) (pr.opnd b)), [])
  | .ffma m t d a b c =>
    some (pr.set (.bits t.width) d.idx (pureMk3 (.ffma m.recorded t) (pr.opnd a) (pr.opnd b) (pr.opnd c)), [])
  | .ffmaMix m t s d a b c =>
    some (pr.set (.bits t.width) d.idx (pureMk3 (.ffmaMix m.recorded t s) (pr.opnd a) (pr.opnd b) (pr.opnd c)), [])
  | .fun1 op m t d a =>
    some (pr.set (.bits t.width) d.idx (pureMk1 (.fun1 op m.recorded t) (pr.opnd a)), [])
  | .fsetp c u _ t p q a b =>
    let lo := pureMk2 (.fsetp c u t false) (pr.opnd a) (pr.opnd b)
    let hi := if t.packed then pureMk2 (.fsetp c u t true) (pr.opnd a) (pr.opnd b) else pureMk1 .pnot lo
    let r1 := pr.set .pred p.idx lo
    let r2 := match q with | some q' => r1.set .pred q'.idx hi | none => r1
    some (r2, [])
  | .cvtPack t d a b =>
    some (pr.set B32 d.idx (pureMk2 (.cvtPack t) (pr.opnd a) (pr.opnd b)), [])
  | .cvtToF8x2 f d a b =>
    some (pr.set (.bits .w16) d.idx (pureMk2 (.cvtToF8x2 f) (pr.opnd a) (pr.opnd b)), [])
  | .cvtFromF8x2 f d a =>
    some (pr.set B32 d.idx (pureMk1 (.cvtFromF8x2 f) (pr.opnd a)), [])
  | .cvt irnd m dt st dw sw d a =>
    match dt, st with
    | .int sd dtW, .int ss stW =>
      let out := pureMk1 (.cvt ss stW sd dtW dw) (pr.opnd a)
      if isTotalInt defV (pr.opnd a) && !(pr.opnd a).dependsOnRun &&
         decide (stW.bits ≤ sw.bits) && isIntOnly defV out then
        some (pr.set (.bits dw) d.idx out, [])
      else none
    | _, _ =>
      if decide (st.width.bits ≤ sw.bits) then
        some (pr.set (.bits dw) d.idx (pureMk1 (.cvtData irnd m.recorded dt st dw sw) (pr.opnd a)), [])
      else none
  | .ibin op t d a b =>
    let out := pureMk2 (.ibin op t) (pr.opnd a) (pr.opnd b)
    if isTotalInt defV (pr.opnd a) && isTotalInt defV (pr.opnd b) && isIntOnly defV out then
      some (pr.set (.bits t.width) d.idx out, [])
    else if (op == .and || op == .or || op == .xor) && t == ⟨.b, .w32⟩ &&
        isScalar32ValTerm (pr.opnd a) && isScalar32ValTerm (pr.opnd b) then
      some (pr.set (.bits t.width) d.idx out, [])
    else none
  | .iun op t d a =>
    let out := pureMk1 (.iun op t) (pr.opnd a)
    if isIntOnly defV out then some (pr.set (.bits t.width) d.idx out, []) else none
  | .shl t d a n =>
    let out := pureMk2 (.shl t) (pr.opnd a) (pr.opnd n)
    if isTotalInt defV (pr.opnd a) && isIntOnly defV out then
      some (pr.set (.bits t.width) d.idx out, [])
    else none
  | .shr t d a n =>
    let out := pureMk2 (.shr t) (pr.opnd a) (pr.opnd n)
    if isTotalInt defV (pr.opnd a) && isIntOnly defV out then
      some (pr.set (.bits t.width) d.idx out, [])
    else none
  | .mulWide t d a b =>
    let out := pureMk2 (.mulWide t) (pr.opnd a) (pr.opnd b)
    if isIntOnly defV out then some (pr.set (.bits t.width.dbl) d.idx out, []) else none
  | .madLo t d a b c =>
    let out := pureMk3 (.madLo t) (pr.opnd a) (pr.opnd b) (pr.opnd c)
    if isIntOnly defV out then some (pr.set (.bits t.width) d.idx out, []) else none
  | .madWide t d a b c =>
    let out := pureMk3 (.madWide t) (pr.opnd a) (pr.opnd b) (pr.opnd c)
    if isIntOnly defV out then some (pr.set (.bits t.width.dbl) d.idx out, []) else none
  | .bfe t d a p l =>
    let out := pureMk3 (.bfe t) (pr.opnd a) (pr.opnd p) (pr.opnd l)
    if isTotalInt defV (pr.opnd a) && isIntOnly defV out then
      some (pr.set (.bits t.width) d.idx out, [])
    else none
  | .popc t d a =>
    let out := pureMk1 (.popc t) (pr.opnd a)
    if isIntOnly defV out then some (pr.set B32 d.idx out, []) else none
  | .setp cmp t d a b =>
    let out := pureMk2 (.setp cmp t) (pr.opnd a) (pr.opnd b)
    if isIntOnly defV out then some (pr.set .pred d.idx out, []) else none
  | .pbin op d a b =>
    let out := pureMk2 (.pbin op) (pr.opnd a) (pr.opnd b)
    if isIntOnly defV out then some (pr.set .pred d.idx out, []) else none
  | .pnot d a =>
    let out := pureMk1 .pnot (pr.opnd a)
    if isIntOnly defV out then some (pr.set .pred d.idx out, []) else none
  | .cvtaToGlobal d s =>
    let out := pr.opnd s
    if isIntOnly defV out then some (pr.set B64 d.idx out, []) else none
  | .cvtaParam d s =>
    let out := pr.opnd s
    if isIntOnly defV out then some (pr.set B64 d.idx out, []) else none
  | .noEffect _ => some (pr, [])
  | .fenceProxyAsync _ => some (pr, [])
  | .ld .param t w d a =>
    match pr.addr a with
    | .const off =>
      if decide (0 ≤ off) && paramSpecHas ps off.toNat t.width then
        some (pr.set (.bits w) d.idx (pureParamValue t w (.const off) 0), [])
      else none
    | _ => none
  | .ldv .param t w ds a =>
    match pr.addr a with
    | .const off =>
      if decide (0 ≤ off) && (List.range ds.length).all (fun j => paramSpecHas ps (off.toNat + j * t.width.bytes) t.width) then
        let pr' := ds.zipIdx.foldl (fun acc (d, j) => acc.set (.bits w) d.idx (pureParamValue t w (.const off) j)) pr
        some (pr', [])
      else none
    | _ => none
  | .ld .global t w d a =>
    let aTerm := pr.addr a
    if isTotalInt defV aTerm then
      some (pr.set (.bits w) d.idx (globalInitCellTerm t w aTerm), [⟨.const 1, aTerm, t.width⟩])
    else none
  | .ldv .global t w ds a =>
    let aTerm := pr.addr a
    if (ds.length == 1 || ds.length == 2 || ds.length == 4) && isTotalInt defV aTerm then
      let pr' := ds.zipIdx.foldl (fun acc (d, j) =>
        acc.set (.bits w) d.idx (globalInitCellTerm t w (vecCellTermPure aTerm t j))) pr
      let rs := (List.range ds.length).map fun j => ⟨.const 1, vecCellTermPure aTerm t j, t.width⟩
      some (pr', rs)
    else none
  | _ => none

/-- Propositional simulation: whenever `pureStepInstr` succeeds on `pr`, `stepInstrVal` succeeds on
`pr.toSymRegs` with identical reads and register-equivalent output! -/
theorem pureStepInstr_sim {block : Dim3} {E : KernelSummary} {ps : List ParamSpec}
    (hps : ParamSpecsValid E ps) {pr pr' : PureRegs} {i : Instr} {rs : List SymGlobalRead}
    (h : pureStepInstr block ps pr i = some (pr', rs)) :
    ∃ rStep : SymRegs,
      stepInstrVal block E pr.toSymRegs i = some (rStep, rs) ∧
      pr'.base = pr.base ∧
      ∀ τ k, pr'.toSymRegs.get τ k = rStep.get τ k := by
  have hmono : ∀ v, paramSpecIntVar ps v = true → defIntVar E v = true :=
    paramSpecIntVar_le_defIntVar hps
  have hfold_eq : ∀ {w : Width} (ds : List (Reg (.bits w) × Nat)) (f : Reg (.bits w) × Nat → SymTerm)
      (p0 : PureRegs) (s0 : SymRegs),
      (∀ τ k, p0.toSymRegs.get τ k = s0.get τ k) →
      (ds.foldl (fun (acc : PureRegs) p => acc.set (.bits w) p.1.idx (f p)) p0).base = p0.base ∧
      ∀ τ k,
        (ds.foldl (fun (acc : PureRegs) p => acc.set (.bits w) p.1.idx (f p)) p0).toSymRegs.get τ k =
        (ds.foldl (fun (acc : SymRegs) p => acc.set (.bits w) p.1.idx (f p)) s0).get τ k := by
    intro w ds f
    induction ds with
    | nil => intro p0 s0 h0; exact ⟨rfl, h0⟩
    | cons dj rest ih =>
      intro p0 s0 h0
      simp only [List.foldl_cons]
      have hnext : ∀ τ k, (p0.set (.bits w) dj.1.idx (f dj)).toSymRegs.get τ k =
          (s0.set (.bits w) dj.1.idx (f dj)).get τ k := by
        intro τ k
        rw [PureRegs.toSymRegs_set_get, SymRegs.get_set, SymRegs.get_set]
        split_ifs
        · rfl
        · exact h0 τ k
      exact ih _ _ hnext
  cases i with
  | movSReg d s =>
    simp only [pureStepInstr] at h
    split_ifs at h with hw
    cases h
    exact ⟨_, by simp only [stepInstrVal, hw, ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [sregTermBlockPure_eq, PureRegs.toSymRegs_set_get]⟩
  | mov τ d s =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ' k => by
      rw [PureRegs.toSymRegs_set_get, PureRegs.toSymRegs_opnd]⟩
  | unpack p lo hi s =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · cases lo <;> cases hi <;> rfl
    · intro τ k
      cases lo <;> cases hi
      · rfl
      · simp only [PureRegs.toSymRegs_set_get, PureRegs.toSymRegs_opnd, pureMk1_eq]
      · simp only [PureRegs.toSymRegs_set_get, PureRegs.toSymRegs_opnd, pureMk1_eq]
      · simp only [PureRegs.toSymRegs_set_get, SymRegs.get_set, PureRegs.toSymRegs_opnd, pureMk1_eq]
  | pack p d lo hi =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    exact ⟨_, by simp only [stepInstrVal, PureRegs.toSymRegs_opnd, hc, ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq]⟩
  | selp t d a b c =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, mkSelpPure_eq, PureRegs.toSymRegs_opnd,
          PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | fbin op m t d a b =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | ffma m t d a b c =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk3_eq (f := .ffma m.recorded t) (by simp), PureRegs.toSymRegs_opnd,
          PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | ffmaMix m t s d a b c =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk3_eq (f := .ffmaMix m.recorded t s) (by simp), PureRegs.toSymRegs_opnd,
          PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | fun1 op m t d a =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk1_eq, PureRegs.toSymRegs_opnd]⟩
  | fsetp c u ftz t p q a b =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨_, rfl, by cases q <;> rfl, fun τ k => ?_⟩
    cases q with
    | none => simp only [PureRegs.toSymRegs_set_get, PureRegs.toSymRegs_opnd, pureMk2_eq]
    | some q' =>
      simp only [PureRegs.toSymRegs_set_get, SymRegs.get_set, PureRegs.toSymRegs_opnd, pureMk2_eq, pureMk1_eq]
  | cvtPack t d a b =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | cvtToF8x2 f d a b =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | cvtFromF8x2 f d a =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk1_eq, PureRegs.toSymRegs_opnd]⟩
  | cvt irnd m dt st dw sw d a =>
    cases dt with
    | int sd dtW =>
      cases st with
      | int ss stW =>
        simp only [pureStepInstr] at h
        split_ifs at h with hc
        cases h
        simp only [Bool.and_eq_true] at hc
        have hc' : (isTotalInt (defIntVar E) (pr.toSymRegs.opnd a) &&
            !(pr.toSymRegs.opnd a).dependsOnRun &&
            decide (stW.bits ≤ sw.bits) &&
            isIntOnly (defIntVar E) (SymTerm.mk1 (.cvt ss stW sd dtW dw) (pr.toSymRegs.opnd a))) = true := by
          simp only [Bool.and_eq_true, PureRegs.toSymRegs_opnd, ← pureMk1_eq]
          exact ⟨⟨⟨isTotalInt_mono hmono _ hc.1.1.1, hc.1.1.2⟩, hc.1.2⟩, isIntOnly_mono hmono _ hc.2⟩
        exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
          rw [PureRegs.toSymRegs_set_get, pureMk1_eq, PureRegs.toSymRegs_opnd]⟩
      | flt tf =>
        simp only [pureStepInstr] at h
        split_ifs at h with hc
        cases h
        exact ⟨_, by simp only [stepInstrVal, hc, ↓reduceIte]; rfl, rfl, fun τ k => by
          rw [PureRegs.toSymRegs_set_get, pureMk1_eq, PureRegs.toSymRegs_opnd]⟩
    | flt tf =>
      simp only [pureStepInstr] at h
      split_ifs at h with hc
      cases h
      exact ⟨_, by simp only [stepInstrVal, hc, ↓reduceIte]; rfl, rfl, fun τ k => by
        rw [PureRegs.toSymRegs_set_get, pureMk1_eq, PureRegs.toSymRegs_opnd]⟩
  | ibin op t d a b =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc1 hc2
    · cases h
      simp only [Bool.and_eq_true] at hc1
      have hc' : (isTotalInt (defIntVar E) (pr.toSymRegs.opnd a) &&
          isTotalInt (defIntVar E) (pr.toSymRegs.opnd b) &&
          isIntOnly (defIntVar E) (SymTerm.mk2 (.ibin op t) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd b))) = true := by
        simp only [Bool.and_eq_true, PureRegs.toSymRegs_opnd, ← pureMk2_eq]
        exact ⟨⟨isTotalInt_mono hmono _ hc1.1.1, isTotalInt_mono hmono _ hc1.1.2⟩, isIntOnly_mono hmono _ hc1.2⟩
      exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
        rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
    · cases h
      have hc2' : ((op == .and || op == .or || op == .xor) && t == ⟨.b, .w32⟩ &&
          isScalar32ValTerm (pr.toSymRegs.opnd a) && isScalar32ValTerm (pr.toSymRegs.opnd b)) = true := by
        simpa only [PureRegs.toSymRegs_opnd] using hc2
      exact ⟨_, by
        simp only [stepInstrVal, hc2', ↓reduceIte]
        split_ifs <;> rfl,
        rfl, fun τ k => by
        rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | iun op t d a =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (SymTerm.mk1 (.iun op t) (pr.toSymRegs.opnd a)) = true := by
      rw [PureRegs.toSymRegs_opnd, ← pureMk1_eq]; exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk1_eq, PureRegs.toSymRegs_opnd]⟩
  | shl t d a n =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    have hc' : (isTotalInt (defIntVar E) (pr.toSymRegs.opnd a) &&
        isIntOnly (defIntVar E) (SymTerm.mk2 (.shl t) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd n))) = true := by
      simp only [Bool.and_eq_true, PureRegs.toSymRegs_opnd, ← pureMk2_eq]
      exact ⟨isTotalInt_mono hmono _ hc.1, isIntOnly_mono hmono _ hc.2⟩
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | shr t d a n =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    have hc' : (isTotalInt (defIntVar E) (pr.toSymRegs.opnd a) &&
        isIntOnly (defIntVar E) (SymTerm.mk2 (.shr t) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd n))) = true := by
      simp only [Bool.and_eq_true, PureRegs.toSymRegs_opnd, ← pureMk2_eq]
      exact ⟨isTotalInt_mono hmono _ hc.1, isIntOnly_mono hmono _ hc.2⟩
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | mulWide t d a b =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (SymTerm.mk2 (.mulWide t) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd b)) = true := by
      rw [PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd, ← pureMk2_eq]; exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | madLo t d a b c =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (SymTerm.mk3 (.madLo t) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd b) (pr.toSymRegs.opnd c)) = true := by
      rw [PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd, ← pureMk3_eq (f := .madLo t) (by simp)]
      exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk3_eq (f := .madLo t) (by simp), PureRegs.toSymRegs_opnd,
          PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | madWide t d a b c =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (SymTerm.mk3 (.madWide t) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd b) (pr.toSymRegs.opnd c)) = true := by
      rw [PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd, ← pureMk3_eq (f := .madWide t) (by simp)]
      exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk3_eq (f := .madWide t) (by simp), PureRegs.toSymRegs_opnd,
          PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | bfe t d a p l =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    have hc' : (isTotalInt (defIntVar E) (pr.toSymRegs.opnd a) &&
        isIntOnly (defIntVar E) (SymTerm.mk3 (.bfe t) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd p) (pr.toSymRegs.opnd l))) = true := by
      simp only [Bool.and_eq_true, PureRegs.toSymRegs_opnd, ← pureMk3_eq (f := .bfe t) (by simp)]
      exact ⟨isTotalInt_mono hmono _ hc.1, isIntOnly_mono hmono _ hc.2⟩
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk3_eq (f := .bfe t) (by simp), PureRegs.toSymRegs_opnd,
          PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | popc t d a =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (SymTerm.mk1 (.popc t) (pr.toSymRegs.opnd a)) = true := by
      rw [PureRegs.toSymRegs_opnd, ← pureMk1_eq]; exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk1_eq, PureRegs.toSymRegs_opnd]⟩
  | setp cmp t d a b =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (SymTerm.mk2 (.setp cmp t) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd b)) = true := by
      rw [PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd, ← pureMk2_eq]; exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | pbin op d a b =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (SymTerm.mk2 (.pbin op) (pr.toSymRegs.opnd a) (pr.toSymRegs.opnd b)) = true := by
      rw [PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd, ← pureMk2_eq]; exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk2_eq, PureRegs.toSymRegs_opnd, PureRegs.toSymRegs_opnd]⟩
  | pnot d a =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (SymTerm.mk1 .pnot (pr.toSymRegs.opnd a)) = true := by
      rw [PureRegs.toSymRegs_opnd, ← pureMk1_eq]; exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, pureMk1_eq, PureRegs.toSymRegs_opnd]⟩
  | cvtaToGlobal d s =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (pr.toSymRegs.opnd s) = true := by
      rw [PureRegs.toSymRegs_opnd]; exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, PureRegs.toSymRegs_opnd]⟩
  | cvtaParam d s =>
    simp only [pureStepInstr] at h
    split_ifs at h with hc
    cases h
    have hc' : isIntOnly (defIntVar E) (pr.toSymRegs.opnd s) = true := by
      rw [PureRegs.toSymRegs_opnd]; exact isIntOnly_mono hmono _ hc
    exact ⟨_, by simp only [stepInstrVal, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
      rw [PureRegs.toSymRegs_set_get, PureRegs.toSymRegs_opnd]⟩
  | noEffect s =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun _ _ => rfl⟩
  | fenceProxyAsync s =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, fun _ _ => rfl⟩
  | ld sp t w d a =>
    cases sp with
    | param =>
      simp only [pureStepInstr] at h
      cases ha : pr.addr a with
      | const off =>
        rw [ha] at h; dsimp only at h
        split_ifs at h with hc
        cases h
        simp only [Bool.and_eq_true] at hc
        have hcont := paramSpecHas_implies_mem hps hc.2
        have hcond : (decide (0 ≤ off) && E.params.contains (off.toNat, t.width)) = true :=
          Bool.and_eq_true _ _ |>.mpr ⟨hc.1, hcont⟩
        exact ⟨_, by simp only [stepInstrVal, PureRegs.toSymRegs_addr, ha, hcond, ↓reduceIte]; rfl, rfl, fun τ k => by
          rw [PureRegs.toSymRegs_set_get, pureParamValue_eq]⟩
      | _ => rw [ha] at h; simp at h
    | global =>
      simp only [pureStepInstr] at h
      split_ifs at h with hc
      cases h
      have hc' : isTotalInt (defIntVar E) (pr.addr a) = true := isTotalInt_mono hmono _ hc
      exact ⟨_, by simp only [stepInstrVal, PureRegs.toSymRegs_addr, hc', ↓reduceIte]; rfl, rfl, fun τ k => by
        rw [PureRegs.toSymRegs_set_get]⟩
    | shared | generic => simp [pureStepInstr] at h
  | ldv sp t w ds a =>
    cases sp with
    | param =>
      simp only [pureStepInstr] at h
      cases ha : pr.addr a with
      | const off =>
        rw [ha] at h; dsimp only at h
        split_ifs at h with hc
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        have hall : (decide (0 ≤ off) && (List.range ds.length).all (fun j => E.params.contains (off.toNat + j * t.width.bytes, t.width))) = true := by
          simp only [Bool.and_eq_true, List.all_eq_true]
          exact ⟨hc.1, fun j hj => paramSpecHas_implies_mem hps (hc.2 j hj)⟩
        have hfe := hfold_eq ds.zipIdx (fun dj => SymRegs.paramValue t w (.const off) dj.2) pr pr.toSymRegs (fun _ _ => rfl)
        refine ⟨_, by simp only [stepInstrVal, PureRegs.toSymRegs_addr, ha, hall, ↓reduceIte]; rfl, ?_, ?_⟩
        · simpa only [pureParamValue_eq] using hfe.1
        · simpa only [pureParamValue_eq] using hfe.2
      | _ => rw [ha] at h; simp at h
    | global =>
      simp only [pureStepInstr] at h
      split_ifs at h with hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have hcond : ((ds.length == 1 || ds.length == 2 || ds.length == 4) && isTotalInt (defIntVar E) (pr.addr a)) = true :=
        Bool.and_eq_true _ _ |>.mpr ⟨hc.1, isTotalInt_mono hmono _ hc.2⟩
      have hfe := hfold_eq ds.zipIdx (fun dj => globalInitCellTerm t w (vecCellTerm (pr.addr a) t dj.2))
        pr pr.toSymRegs (fun _ _ => rfl)
      refine ⟨_, by simp only [stepInstrVal, PureRegs.toSymRegs_addr, hcond, ↓reduceIte, vecCellTermPure_eq]; rfl, ?_, ?_⟩
      · simpa only [vecCellTermPure_eq] using hfe.1
      · simpa only [PureRegs.toSymRegs_addr, vecCellTermPure_eq] using hfe.2
    | shared | generic => simp [pureStepInstr] at h
  | _ => simp [pureStepInstr] at h

/-- Pure kernel-reducible symbolic execution output. -/
structure PureExecResult where
  regs      : PureRegs
  writes    : List SymGlobalWrite
  reads     : List SymGlobalRead
  stvBases  : List SymStvBase
  iteGuards : List SymTerm := []
  mayExit   : Bool

/-- **100% Kernel-Reducible Compositional PTX `Stmt` Symbolic Executor (`pureExecStmt`)**:
reduces directly via `by rfl` inside the Lean kernel with zero `Std.HashMap` and zero
`withPtrEqDecEq`! -/
def pureExecStmt (block : Dim3) (ps : List ParamSpec) (pr : PureRegs) : Stmt → Option PureExecResult
  | .skip => some ⟨pr, [], [], [], [], false⟩
  | .instr gi =>
    let defV := paramSpecIntVar ps
    let gt := gInstrGuardTermPure pr gi
    match gi.instr with
    | .ret => some ⟨pr, [], [], [], [], true⟩
    | .st .global t w a v =>
      if w == t.width && isTotalPred defV gt && isTotalInt defV (pr.addr a) then
        some ⟨pr, [⟨gt, pr.addr a, t.width, pr.opnd v⟩], [], [], [], false⟩
      else none
    | .stv .global t w a vs =>
      if w == t.width && (vs.length == 1 || vs.length == 2 || vs.length == 4) &&
          isTotalPred defV gt && isTotalInt defV (pr.addr a) then
        let ws := vs.zipIdx.map fun (v, j) => ⟨gt, vecCellTermPure (pr.addr a) t j, t.width, pr.opnd v⟩
        some ⟨pr, ws, [], [⟨pr.addr a, t.width, vs.length⟩], [], false⟩
      else none
    | _ =>
      match pureStepInstr block ps pr gi.instr with
      | none => none
      | some (prStep, rs) =>
        if rs.isEmpty || isTotalPred defV gt then
          some ⟨stepGuardedPure gt pr prStep gi.instr.dsts, [], guardReadsPure gt rs, [], [], false⟩
        else none
  | .seq s₁ s₂ => do
    let o₁ ← pureExecStmt block ps pr s₁
    let o₂ ← pureExecStmt block ps o₁.regs s₂
    if o₁.mayExit && !o₂.writes.isEmpty then none
    else some ⟨o₂.regs, o₁.writes ++ o₂.writes, o₁.reads ++ o₂.reads,
               o₁.stvBases ++ o₂.stvBases, o₁.iteGuards ++ o₂.iteGuards,
               o₁.mayExit || o₂.mayExit⟩
  | .ite c s₁ s₂ => do
    let defV := paramSpecIntVar ps
    let gc := pr.guard c
    let o₁ ← pureExecStmt block ps pr s₁
    let o₂ ← pureExecStmt block ps pr s₂
    if o₁.writes.isEmpty && o₂.writes.isEmpty && o₁.mayExit == o₂.mayExit then
      let gs := (if isTotalPred defV gc then [] else [gc]) ++ o₁.iteGuards ++ o₂.iteGuards
      some ⟨mergeSimplePure gc o₁.regs o₂.regs, [],
            guardReadsPure gc o₁.reads ++ guardReadsPure (pureMk1 .pnot gc) o₂.reads,
            o₁.stvBases ++ o₂.stvBases, gs, o₁.mayExit⟩
    else none
  | .doWhile _ _ => none

private theorem pureStepInstr_base {block : Dim3} {ps : List ParamSpec} {pr pr' : PureRegs}
    {i : Instr} {rs : List SymGlobalRead}
    (h : pureStepInstr block ps pr i = some (pr', rs)) : pr'.base = pr.base := by
  cases i with
  | movSReg _ _ | mov _ _ _ | pack _ _ _ _ | selp _ _ _ _ _ | fbin _ _ _ _ _ _ | ffma _ _ _ _ _ _
  | ffmaMix _ _ _ _ _ _ _ | fun1 _ _ _ _ _ | cvtPack _ _ _ _ | cvtToF8x2 _ _ _ _ | cvtFromF8x2 _ _ _
  | ibin _ _ _ _ _ | iun _ _ _ _ | shl _ _ _ _ | shr _ _ _ _ | mulWide _ _ _ _
  | madLo _ _ _ _ _ | madWide _ _ _ _ _ | bfe _ _ _ _ _ | popc _ _ _ | setp _ _ _ _ _
  | pbin _ _ _ _ | pnot _ _ | cvtaToGlobal _ _ | cvtaParam _ _ | noEffect _ | fenceProxyAsync _ =>
    simp only [pureStepInstr] at h
    try split_ifs at h
    all_goals (cases h; rfl)
  | unpack p lo hi s =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; cases lo <;> cases hi <;> rfl
  | fsetp c u ftz t p q a b =>
    simp only [pureStepInstr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; cases q <;> rfl
  | cvt irnd m dt st dw sw d a =>
    simp only [pureStepInstr] at h
    cases dt <;> cases st <;> (dsimp only at h; split_ifs at h; cases h; rfl)
  | ld sp t w d a =>
    cases sp with
    | param =>
      simp only [pureStepInstr] at h
      cases ha : pr.addr a <;> rw [ha] at h <;> dsimp only at h
      · split_ifs at h; cases h; rfl
      all_goals cases h
    | global => simp only [pureStepInstr] at h; split_ifs at h; cases h; rfl
    | shared | generic => simp [pureStepInstr] at h
  | ldv sp t w ds a =>
    have hfl : ∀ (l : List (Reg (.bits w) × Nat)) (f : Reg (.bits w) × Nat → SymTerm) (r0 : PureRegs),
        (l.foldl (fun (acc : PureRegs) dj => acc.set (.bits w) dj.1.idx (f dj)) r0).base = r0.base := by
      intro l f; induction l with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
    cases sp with
    | param =>
      simp only [pureStepInstr] at h
      cases ha : pr.addr a <;> rw [ha] at h <;> dsimp only at h
      · split_ifs at h; cases h; exact hfl _ _ _
      all_goals cases h
    | global => simp only [pureStepInstr] at h; split_ifs at h; cases h; exact hfl _ _ _
    | shared | generic => simp [pureStepInstr] at h
  | _ => simp [pureStepInstr] at h

theorem pureExecStmt_base {block : Dim3} {ps : List ParamSpec} :
    ∀ {s : Stmt} {pr : PureRegs} {res : PureExecResult},
      pureExecStmt block ps pr s = some res → res.regs.base = pr.base
  | .skip, _, _, h => by simp [pureExecStmt] at h; subst h; rfl
  | .instr gi, pr, res, h => by
    simp only [pureExecStmt] at h
    cases hi : gi.instr with
    | ret => rw [hi] at h; simp at h; subst h; rfl
    | st sp t w a v =>
      rw [hi] at h
      cases sp with
      | global => dsimp only at h; split_ifs at h; cases h; rfl
      | shared | param | generic => simp [pureStepInstr] at h
    | stv sp t w a vs =>
      rw [hi] at h
      cases sp with
      | global => dsimp only at h; split_ifs at h; cases h; rfl
      | shared | param | generic => simp [pureStepInstr] at h
    | _ =>
      rw [hi] at h; dsimp only at h
      cases hs : pureStepInstr block ps pr _ with
      | none => rw [hs] at h; simp at h
      | some p =>
        rcases p with ⟨prStep, rs0⟩
        rw [hs] at h; dsimp only at h
        split_ifs at h; cases h
        exact stepGuardedPure_base (pureStepInstr_base hs)
  | .seq s₁ s₂, pr, res, h => by
    simp only [pureExecStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    split_ifs at hfin; cases hfin
    exact (pureExecStmt_base h2).trans (pureExecStmt_base h1)
  | .ite c s₁ s₂, pr, res, h => by
    simp only [pureExecStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    by_cases hc : (o₁.writes.isEmpty && o₂.writes.isEmpty && o₁.mayExit == o₂.mayExit) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hfin
      subst hfin
      exact (mergeSimplePure_base ..).trans (pureExecStmt_base h1)
    · simp only [hc, ↓reduceIte, reduceCtorEq] at hfin
  | .doWhile _ _, _, _, h => by simp [pureExecStmt] at h

private theorem symExecStmt_instr_of_step {block : Dim3} {E : KernelSummary} {r rStep : SymRegs}
    {gi : GInstr} {rs : List SymGlobalRead}
    (hstep : stepInstrVal block E r gi.instr = some (rStep, rs))
    (hguard : (rs.isEmpty || isTotalPred (defIntVar E) (gInstrGuardTerm r gi)) = true) :
    symExecStmt block E r (.instr gi) =
      some ⟨stepGuardedSimple (gInstrGuardTerm r gi) r rStep gi.instr.dsts,
            [], guardReads (gInstrGuardTerm r gi) rs, [], [], false⟩ := by
  obtain ⟨_, hnret, _⟩ := stepInstrVal_ne_bra_ret hstep
  unfold symExecStmt
  cases hi : gi.instr with
  | ret => exact absurd hi hnret
  | st sp _ _ _ _ => rw [hi] at hstep; simp [stepInstrVal] at hstep
  | stv sp _ _ _ _ => rw [hi] at hstep; simp [stepInstrVal] at hstep
  | _ => rw [hi] at hstep; simp [hstep, hguard]

/-- **Master Soundness Theorem for Kernel-Reducible `pureExecStmt`**: compiles any kernel-checked
`pureExecStmt block ps pr s = some res` directly into `GridSoundVal.SymStmt` with zero `sorryAx`
and zero `native_decide`! -/
theorem pureExecStmt_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    (hps : ParamSpecsValid E ps)
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (c : Fin L.nctaid.size) (i_th : Fin E.ntid) :
    ∀ {s : Stmt} {pr : PureRegs} {res : PureExecResult},
      pureExecStmt block ps pr s = some res →
      (∀ a_r w_r, readsFootprint (gridEnvV L E.ntid c i_th) M₀ res.reads a_r w_r →
        ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r) →
      (∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64) →
      (∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int (if b then 1 else 0))) →
      SymStmt (L.cta c.val) i_th.val (gridEnvV L E.ntid c i_th) M₀
        (readsFootprint (gridEnvV L E.ntid c i_th) M₀ res.reads)
        pr.toSymRegs s res.regs.toSymRegs res.writes res.mayExit
  | .skip, pr, res, h, _, _, _ => by
    simp only [pureExecStmt, Option.some.injEq] at h
    subst h
    exact .skip pr.toSymRegs
  | .instr gi, pr, res, h, hfitM0, hstv, _ => by
    have hmono : ∀ v, paramSpecIntVar ps v = true → defIntVar E v = true :=
      paramSpecIntVar_le_defIntVar hps
    have hvar : DefTotalInt (gridEnvV L E.ntid c i_th) (defIntVar E) :=
      defTotalInt_of_launchFits hL c i_th
    simp only [pureExecStmt] at h
    cases hi : gi.instr with
    | ret =>
      rw [hi] at h; simp only [Option.some.injEq] at h; subst h
      exact .instr_ret hi
    | st sp t w a v =>
      rw [hi] at h
      cases sp with
      | global =>
        dsimp only at h
        split_ifs at h with hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hweq, hgtot⟩, hatot⟩ := hc
        have hgtot' : isTotalPred (defIntVar E) (gInstrGuardTerm pr.toSymRegs gi) = true := by
          rw [← gInstrGuardTermPure_eq]; exact isTotalPred_mono hmono _ hgtot
        have hatot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr a) = true := by
          rw [PureRegs.toSymRegs_addr]; exact isTotalInt_mono hmono _ hatot
        have hsym := symExecStmt_sound (M₀ := M₀) (r := pr.toSymRegs) hL hcluster hbx hby hbz hbsize c i_th
          (s := .instr gi)
          (res := ⟨pr.toSymRegs, [⟨gInstrGuardTerm pr.toSymRegs gi, pr.toSymRegs.addr a, t.width, pr.toSymRegs.opnd v⟩], [], [], [], false⟩)
          (by simp [symExecStmt, hi, hweq, hgtot', hatot'])
          (fun _ _ hrf => by obtain ⟨_, hm, _⟩ := hrf; cases hm)
          (fun _ hm => by cases hm)
          (fun _ hm => by cases hm)
        simpa only [gInstrGuardTermPure_eq, PureRegs.toSymRegs_addr, PureRegs.toSymRegs_opnd] using hsym
      | shared | param | generic => simp [pureStepInstr] at h
    | stv sp t w a vs =>
      rw [hi] at h
      cases sp with
      | global =>
        dsimp only at h
        split_ifs at h with hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨hweq, hlen⟩, hgtot⟩, hatot⟩ := hc
        have hgtot' : isTotalPred (defIntVar E) (gInstrGuardTerm pr.toSymRegs gi) = true := by
          rw [← gInstrGuardTermPure_eq]; exact isTotalPred_mono hmono _ hgtot
        have hatot' : isTotalInt (defIntVar E) (pr.toSymRegs.addr a) = true := by
          rw [PureRegs.toSymRegs_addr]; exact isTotalInt_mono hmono _ hatot
        have hsym := symExecStmt_sound (M₀ := M₀) (r := pr.toSymRegs) hL hcluster hbx hby hbz hbsize c i_th
          (s := .instr gi)
          (res := ⟨pr.toSymRegs,
            vs.zipIdx.map fun (v, j) => ⟨gInstrGuardTerm pr.toSymRegs gi, vecCellTerm (pr.toSymRegs.addr a) t j, t.width, pr.toSymRegs.opnd v⟩,
            [], [⟨pr.toSymRegs.addr a, t.width, vs.length⟩], [], false⟩)
          (by simp [symExecStmt, hi, hweq, hlen, hgtot', hatot'])
          (fun _ _ hrf => by obtain ⟨_, hm, _⟩ := hrf; cases hm)
          (fun b hb => by
            simp only [List.mem_singleton] at hb; subst hb
            rw [PureRegs.toSymRegs_addr]
            exact hstv ⟨pr.addr a, t.width, vs.length⟩ List.mem_cons_self)
          (fun _ hm => by cases hm)
        simpa only [gInstrGuardTermPure_eq, PureRegs.toSymRegs_addr, PureRegs.toSymRegs_opnd,
          vecCellTermPure_eq] using hsym
      | shared | param | generic => simp [pureStepInstr] at h
    | _ =>
      rw [hi] at h; dsimp only at h
      cases hs : pureStepInstr block ps pr gi.instr with
      | none => rw [hi] at hs; rw [hs] at h; simp at h
      | some pair =>
        rcases pair with ⟨prStep, rs0⟩
        rw [← hi] at h
        rw [hs] at h; dsimp only at h
        split_ifs at h with hguard_ok
        cases h
        obtain ⟨rStep, hstepSym, hbase_step, hget_step⟩ := pureStepInstr_sim hps hs
        have hguard_ok' : (rs0.isEmpty || isTotalPred (defIntVar E) (gInstrGuardTerm pr.toSymRegs gi)) = true := by
          rcases Bool.or_eq_true _ _ |>.mp hguard_ok with hemp | hgtot
          · simp [hemp]
          · rw [← gInstrGuardTermPure_eq]
            simp [isTotalPred_mono hmono _ hgtot]
        have hsym_eq := symExecStmt_instr_of_step hstepSym hguard_ok'
        have hsym := symExecStmt_sound (M₀ := M₀) hL hcluster hbx hby hbz hbsize c i_th hsym_eq
          (fun a w hrf v hv => hfitM0 a w (by simpa only [gInstrGuardTermPure_eq, guardReadsPure_eq] using hrf) v hv)
          (fun _ hm => by cases hm)
          (fun _ hm => by cases hm)
        have hsym_r := symStmt_mono_reads (R₂ := readsFootprint (gridEnvV L E.ntid c i_th) M₀
            (guardReadsPure (gInstrGuardTermPure pr gi) rs0))
          (fun a w hrf => by simpa only [gInstrGuardTermPure_eq, guardReadsPure_eq] using hrf) hsym
        refine .weaken ?_ ?_ hsym_r
        · rw [PureRegs.toSymRegs_base, stepGuardedPure_base hbase_step, base_stepGuardedSimple (stepInstrVal_base hstepSym),
              PureRegs.toSymRegs_base]
        · intro rf hrf
          apply PureRegs.describesVal_congr (r₁ := stepGuardedSimple (gInstrGuardTerm pr.toSymRegs gi) pr.toSymRegs rStep gi.instr.dsts)
          · intro τ k
            rw [gInstrGuardTermPure_eq, stepGuardedPure_get_eq]
            -- show `stepGuardedSimple g rOld rStep1 dsts = stepGuardedSimple g rOld rStep2 dsts` when `rStep1.get = rStep2.get`
            have hcongr : ∀ (l : List (Ty × Nat)) (s0 : SymRegs),
                (l.foldl (fun (r : SymRegs) (p : Ty × Nat) =>
                  r.set p.1 p.2 (mkSelpSimple (gInstrGuardTerm pr.toSymRegs gi) (rStep.get p.1 p.2) (pr.toSymRegs.get p.1 p.2))) s0).get τ k =
                (l.foldl (fun (r : SymRegs) (p : Ty × Nat) =>
                  r.set p.1 p.2 (mkSelpSimple (gInstrGuardTerm pr.toSymRegs gi) (prStep.toSymRegs.get p.1 p.2) (pr.toSymRegs.get p.1 p.2))) s0).get τ k := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons d rest ih =>
                intro s0
                simp only [List.foldl_cons, hget_step d.1 d.2]
                exact ih _
            -- unfold stepGuardedSimple on both sides
            unfold stepGuardedSimple
            split_ifs
            · exact (hget_step τ k).symm
            · exact hcongr gi.instr.dsts pr.toSymRegs
          · exact hrf
  | .seq s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    simp only [pureExecStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    split_ifs at hfin with hbad
    cases hfin
    have hs1 := pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i_th h1
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_left _ hb))
      (fun g hg => hite g (List.mem_append_left _ hg))
    have hs2 := pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i_th h2
      (fun a w hr v hv => hfitM0 a w (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) v hv)
      (fun b hb => hstv b (List.mem_append_right _ hb))
      (fun g hg => hite g (List.mem_append_right _ hg))
    refine .seq (fun he1 sw hmem _ _ => ?_)
      (symStmt_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_left _ hm) hr) hs1)
      (symStmt_mono_reads (fun _ _ hr => readsFootprint_subset (fun _ hm => List.mem_append_right _ hm) hr) hs2)
    have hemp : o₂.writes = [] := by
      rw [he1, Bool.true_and, Bool.not_eq_true'] at hbad
      exact List.isEmpty_iff.mp (Bool.eq_true_of_not_eq_false hbad)
    rw [hemp] at hmem; cases hmem
  | .ite c_g s₁ s₂, pr, res, h, hfitM0, hstv, hite => by
    have hmono : ∀ v, paramSpecIntVar ps v = true → defIntVar E v = true :=
      paramSpecIntVar_le_defIntVar hps
    have hvar : DefTotalInt (gridEnvV L E.ntid c i_th) (defIntVar E) :=
      defTotalInt_of_launchFits hL c i_th
    simp only [pureExecStmt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨o₁, h1, o₂, h2, hfin⟩ := h
    by_cases hc : (o₁.writes.isEmpty && o₂.writes.isEmpty && o₁.mayExit == o₂.mayExit) = true
    swap
    · simp only [hc, ↓reduceIte, reduceCtorEq] at hfin
    simp only [hc, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
    obtain ⟨⟨hw1, hw2⟩, hexit_eq⟩ := hc
    obtain ⟨b, hb⟩ : ∃ b : Bool, (pr.guard c_g).evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int (if b then 1 else 0)) := by
      by_cases hgtot : isTotalPred (paramSpecIntVar ps) (pr.guard c_g) = true
      · exact evalVal_isBool_of_totalPred M₀ hvar (isTotalPred_mono hmono _ hgtot)
      · exact hite (pr.guard c_g) (by simp [hgtot])
    have hguard_eq : pr.toSymRegs.guard c_g = pr.guard c_g := pr.toSymRegs_guard c_g
    cases b with
    | true =>
      simp only [↓reduceIte] at hb
      have hs1 := pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i_th h1
        (fun a w hr v hv => hfitM0 a w
          (readsFootprint_subset (fun _ hm => List.mem_append_left _ hm)
            (by rw [guardReadsPure_eq]; exact readsFootprint_guardReads hb hr)) v hv)
        (fun b' hb' => hstv b' (List.mem_append_left _ hb'))
        (fun g hg => hite g (List.mem_append_left _ (List.mem_append_right _ hg)))
      have hpost : ∀ rf : RegFile 𝕜, o₁.regs.toSymRegs.DescribesVal (gridEnvV L E.ntid c i_th) M₀ rf →
          (mergeSimplePure (pr.guard c_g) o₁.regs o₂.regs).toSymRegs.DescribesVal (gridEnvV L E.ntid c i_th) M₀ rf :=
        fun rf hrf => describesVal_mergeSimplePure (p := true)
          (fun u hu => by rw [hb, Option.some.injEq] at hu; exact hu.symm)
          (fun _ => hrf) (fun h' => by cases h')
      have hs1' : SymStmt (L.cta c.val) i_th.val (gridEnvV L E.ntid c i_th) M₀
          (readsFootprint (gridEnvV L E.ntid c i_th) M₀
            (guardReadsPure (pr.guard c_g) o₁.reads ++ guardReadsPure (pureMk1 .pnot (pr.guard c_g)) o₂.reads))
          pr.toSymRegs s₁ o₁.regs.toSymRegs [] o₁.mayExit := by
        rw [← hw1]
        exact symStmt_mono_reads (fun _ _ hr =>
          readsFootprint_subset (fun _ hm => List.mem_append_left _ hm)
            (by rw [guardReadsPure_eq]; exact readsFootprint_guardReads hb hr)) hs1
      exact .weaken (by rw [PureRegs.toSymRegs_base, mergeSimplePure_base, PureRegs.toSymRegs_base])
        hpost (.ite_true (by rwa [hguard_eq]) hs1')
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      have hnot : (pureMk1 .pnot (pr.guard c_g)).evalVal (gridEnvV L E.ntid c i_th) M₀ = some (.int 1) := by
        rw [pureMk1_eq]
        have hmk : (SymTerm.mk1 .pnot (pr.guard c_g)).evalVal (gridEnvV L E.ntid c i_th) M₀ =
            (SymTerm.app1 .pnot (pr.guard c_g)).evalVal (gridEnvV L E.ntid c i_th) M₀ := by
          cases hg : pr.guard c_g with
          | const z => simp [SymTerm.mk1, SymTerm.evalVal, Fn1.evalVal, Fn1.isData, Fn1.eval]
          | unknown => simp [SymTerm.mk1, SymTerm.evalVal]
          | var _ => rfl
          | app1 f _ => cases f <;> simp [SymTerm.mk1, SymTerm.laneHalf, SymTerm.truncOfZext]
          | app2 f _ _ =>
            cases f with
            | ibin op _ => cases op <;> simp [SymTerm.mk1, SymTerm.halfOfOr]
            | _ => simp [SymTerm.mk1, SymTerm.halfOfPack, SymTerm.laneHalf]
          | app3 f _ _ _ => cases f <;> simp [SymTerm.mk1, SymTerm.laneHalf]
        rw [hmk]
        simp [SymTerm.evalVal, hb, Fn1.evalVal, Fn1.isData, Fn1.eval]
      have hs2 := pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i_th h2
        (fun a w hr v hv => hfitM0 a w
          (readsFootprint_subset (fun _ hm => List.mem_append_right _ hm)
            (by rw [guardReadsPure_eq]; exact readsFootprint_guardReads hnot hr)) v hv)
        (fun b' hb' => hstv b' (List.mem_append_right _ hb'))
        (fun g hg => hite g (List.mem_append_right _ hg))
      have hpost : ∀ rf : RegFile 𝕜, o₂.regs.toSymRegs.DescribesVal (gridEnvV L E.ntid c i_th) M₀ rf →
          (mergeSimplePure (pr.guard c_g) o₁.regs o₂.regs).toSymRegs.DescribesVal (gridEnvV L E.ntid c i_th) M₀ rf :=
        fun rf hrf => describesVal_mergeSimplePure (p := false)
          (fun u hu => by rw [hb, Option.some.injEq] at hu; exact hu.symm)
          (fun h' => by cases h') (fun _ => hrf)
      have hbase2 : (mergeSimplePure (pr.guard c_g) o₁.regs o₂.regs).toSymRegs.base = o₂.regs.toSymRegs.base := by
        rw [PureRegs.toSymRegs_base, mergeSimplePure_base, PureRegs.toSymRegs_base,
            pureExecStmt_base h1, ← pureExecStmt_base h2]
      have hs2' : SymStmt (L.cta c.val) i_th.val (gridEnvV L E.ntid c i_th) M₀
          (readsFootprint (gridEnvV L E.ntid c i_th) M₀
            (guardReadsPure (pr.guard c_g) o₁.reads ++ guardReadsPure (pureMk1 .pnot (pr.guard c_g)) o₂.reads))
          pr.toSymRegs s₂ o₂.regs.toSymRegs [] o₁.mayExit := by
        rw [← hw2, hexit_eq]
        exact symStmt_mono_reads (fun _ _ hr =>
          readsFootprint_subset (fun _ hm => List.mem_append_right _ hm)
            (by rw [guardReadsPure_eq]; exact readsFootprint_guardReads hnot hr)) hs2
      exact .weaken hbase2 hpost (.ite_false (by rwa [hguard_eq]) hs2')
  | .doWhile _ _, _, _, h, _, _, _ => by simp [pureExecStmt] at h

/-- Vacuous `iteGuards` obligation discharger when `res.iteGuards.isEmpty = true`. -/
theorem iteGuards_empty_sound {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {n : Nat} {M₀ : Mem 𝕜} {gs : List SymTerm}
    (h : gs.isEmpty = true) :
    ∀ (c : Fin L.nctaid.size) (i : Fin n) g, g ∈ gs →
      ∃ b : Bool, g.evalVal (gridEnvV L n c i) M₀ = some (.int (if b then 1 else 0)) := by
  rw [List.isEmpty_iff] at h; subst h; intro _ _ _ hg; cases hg

/-- One-shot `ThreadSim` builder from kernel-checked `pureExecStmt`. -/
def simOfPureExec {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {body : Stmt} {res : PureExecResult}
    (hps : ParamSpecsValid E ps)
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (hbody_nc : stmtIsNoCollAsync body = true)
    (hcert : pureExecStmt block ps initPureRegs0 body = some res)
    (hfitM0 : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) a_r w_r,
      readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads a_r w_r →
      ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hstv : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64)
    (hite : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0)))
    (c : Fin L.nctaid.size) (i : Fin E.ntid) :
    ThreadSim (L.cta c.val) i.val (gridEnvV L E.ntid c i) M₀
      (readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads) res.writes body :=
  withNoCollAsync hbody_nc
    ((pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i hcert (hfitM0 c i) (hstv c i) (hite c i)).toThreadSim
      (StmtCert.initSymRegs0_init_val hcluster c i M₀))

/-- Matching `CTAAuxSound` for `simOfPureExec`. -/
def auxOfPureExec {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {body : Stmt} {res : PureExecResult}
    (hps : ParamSpecsValid E ps)
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (hbody_nc : stmtIsNoCollAsync body = true)
    (hcert : pureExecStmt block ps initPureRegs0 body = some res)
    (hfitM0 : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) a_r w_r,
      readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads a_r w_r →
      ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hstv : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64)
    (hite : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0)))
    (c : Fin L.nctaid.size) :
    CTAAuxSound (L.cta c.val) (gridEnvV L E.ntid c) M₀
      (fun i => readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads)
      (fun _ => res.writes) body
      (simOfPureExec hps hL hcluster hbx hby hbz hbsize hbody_nc hcert hfitM0 hstv hite c) :=
  ctaAuxSound_of_noCollAsync hbody_nc fun i =>
    (pureExecStmt_sound hps hL hcluster hbx hby hbz hbsize c i hcert (hfitM0 c i) (hstv c i) (hite c i)).toThreadSim
      (StmtCert.initSymRegs0_init_val hcluster c i M₀)

/-- `auxOfPureExec` keeps `inflight = []`, discharging `sgrid_finished_finalMem_sound_of_noClc`'s
non-CLC obligation unconditionally. -/
theorem noClc_of_auxOfPureExec {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {block : Dim3} {E : KernelSummary} {ps : List ParamSpec} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {body : Stmt} {res : PureExecResult}
    (hps : ParamSpecsValid E ps)
    (hL : E.LaunchFits block L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hbx : block.x < 2 ^ 32) (hby : block.y < 2 ^ 32) (hbz : block.z < 2 ^ 32)
    (hbsize : block.size < 2 ^ 32)
    (hbody_nc : stmtIsNoCollAsync body = true)
    (hcert : pureExecStmt block ps initPureRegs0 body = some res)
    (hfitM0 : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid) a_r w_r,
      readsFootprint (gridEnvV L E.ntid c i) M₀ res.reads a_r w_r →
      ∀ v, M₀.load a_r w_r = some v → v.IntFits w_r)
    (hstv : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ b ∈ res.stvBases, ∀ p : Nat,
        b.addr.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int p) →
        p < 2 ^ 64 → ∀ j < b.len, p + j * b.width.bytes < 2 ^ 64)
    (hite : ∀ (c : Fin L.nctaid.size) (i : Fin E.ntid),
      ∀ g ∈ res.iteGuards,
        ∃ b : Bool, g.evalVal (gridEnvV L E.ntid c i) M₀ = some (.int (if b then 1 else 0))) :
    ∀ c loc, (auxOfPureExec hps hL hcluster hbx hby hbz hbsize hbody_nc hcert hfitM0 hstv hite c).localInv loc →
      ∀ op ∈ loc.inflight, (op matches .clcCancel ..) = false :=
  noClc_of_ctaAuxSound_of_noCollAsync hbody_nc _

/-! ## 4. General `ConcreteWritesMatch` and `WritesEvenPaired` Reflective Dischargers -/

/-- Pure kernel-reducible check that every concrete write in `ws` syntactically matches the
corresponding `E.writes[j]` in width, guard, and address (zero `withPtrEqDecEq`). -/
def writesMatchExactCheck (E : KernelSummary) (ws : List SymGlobalWrite) : Bool :=
  ws.length == E.writes.length &&
  (ws.zip E.writes).all fun (cw, ew) =>
    widthOfBytes ew.bytes == some cw.width &&
    symTermEq cw.guard ew.guard &&
    symTermEq cw.addr ew.addr

theorem concreteWritesMatch_of_exactCheck {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {E : KernelSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {ws : List SymGlobalWrite}
    (h : writesMatchExactCheck E ws = true) :
    ConcreteWritesMatch E L M₀ ws := by
  simp only [writesMatchExactCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hget : ∀ j (hj : j < E.writes.length),
      widthOfBytes E.writes[j].bytes = some (ws[j]'(hlen.symm ▸ hj)).width ∧
      (ws[j]'(hlen.symm ▸ hj)).guard = E.writes[j].guard ∧
      (ws[j]'(hlen.symm ▸ hj)).addr = E.writes[j].addr := by
    intro j hj
    have hmem : (ws[j]'(hlen.symm ▸ hj), E.writes[j]) ∈ ws.zip E.writes := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp [hlen, hj], by simp⟩
    have hj_ok := hall _ hmem
    simp only [symTermEq_iff] at hj_ok
    exact ⟨hj_ok.1.1, hj_ok.1.2, hj_ok.2⟩
  exact {
    len_eq := hlen
    width_eq := fun j hj => (hget j hj).1
    guard_eq := fun j hj _ _ => by rw [(hget j hj).2.1]
    addr_eq := fun j hj _ _ _ => by rw [(hget j hj).2.2]
  }

/-- `WritesEvenPaired` closes under list concatenation. -/
theorem writesEvenPaired_append {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {n : Nat} {M₀ : Mem 𝕜} {ws₁ ws₂ : List SymGlobalWrite}
    (h₁ : WritesEvenPaired L n M₀ ws₁) (h₂ : WritesEvenPaired L n M₀ ws₂) :
    WritesEvenPaired L n M₀ (ws₁ ++ ws₂) := by
  intro c i sw b d hmem hrun hd hd8 hmod
  rcases List.mem_append.mp hmem with hm | hm
  · obtain ⟨sw', hm', hr'⟩ := h₁ c i sw b d hm hrun hd hd8 hmod
    exact ⟨sw', List.mem_append_left _ hm', hr'⟩
  · obtain ⟨sw', hm', hr'⟩ := h₂ c i sw b d hm hrun hd hd8 hmod
    exact ⟨sw', List.mem_append_right _ hm', hr'⟩

/-- General `WritesEvenPaired` constructor for any write list whose `.w32` entries at 8-byte-aligned
addresses have a companion `.w32` entry at `b + 4`. -/
theorem writesEvenPaired_of_w32_pairs {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜]
    {L : Launch 𝕜} {n : Nat} {M₀ : Mem 𝕜} {ws : List SymGlobalWrite}
    (hall32 : ∀ sw ∈ ws, sw.width = .w32 ∨ sw.width = .w64)
    (hpair : ∀ (c : Fin L.nctaid.size) (i : Fin n) (sw : SymGlobalWrite) (b : Nat),
      sw ∈ ws → sw.RunsAt (gridEnvV L n c i) M₀ b →
      sw.width = .w32 → b % 8 = 0 →
      ∃ sw' ∈ ws, sw'.RunsAt (gridEnvV L n c i) M₀ (b + 4)) :
    WritesEvenPaired L n M₀ ws := by
  intro c i sw b d hmem hrun hd hd8 hmod
  rcases hall32 sw hmem with hw32 | hw64
  · rw [hw32] at hd ⊢
    cases d <;> simp only [Width.double?, Option.some.injEq, reduceCtorEq] at hd
    exact hpair c i sw b hmem hrun hw32 hmod
  · rw [hw64] at hd
    simp only [Width.double?, Option.some.injEq] at hd
    subst hd
    simp [Width.bytes] at hd8

end PtxSem.Symbolic.Reconstruct.PureCert
