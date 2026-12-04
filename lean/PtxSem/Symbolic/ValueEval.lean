module

public import PtxSem.Symbolic.SymTerm

public section

/-! The value of a term as the semantics has it (`Val`): integers, exact floats, pairs. A symbol on
integers is its integer function (`eval`'s); otherwise it is its instruction's case of `exec`, run on
a scratch thread whose registers 1, 2, 3 hold the operands, read at register 0. An initial cell is
the initial global memory's. Variables are valued by an environment: the launch's as integers, what
memory reads get as values. Where `eval` gives an integer, this gives it too
(`MetaTheory/ValueEval`). -/

namespace PtxSem.Symbolic
open PtxSem.Semantics

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜]

namespace Scratch

/-- Operand `i` (from 1) in every register class: `vs[i - 1]`, a predicate if it is 1. -/
def regs (vs : List (Val 𝕜)) : RegFile 𝕜 :=
  let v (i : Nat) : Val 𝕜 := if i = 0 then .int 0 else (vs[i - 1]?).getD (.int 0)
  { pred := fun i => v i == .int 1, b8 := v, b16 := v, b32 := v, b64 := v, b128 := v }

def thread (vs : List (Val 𝕜)) : Thread 𝕜 := { pc := 0, regs := regs vs, status := .running }

def shared : CTAShared 𝕜 := { global := Mem.empty, shared := Mem.empty, mbar := fun _ => none }

def launch : Launch 𝕜 := { param := Mem.empty }

def r {τ : Ty} (i : Nat) : Operand τ := .reg ⟨i⟩

/-- Instruction `i` on operands `vs`, read at register `d` of class `τ` (a predicate as 0 or 1);
`none` where it goes wrong. -/
def run (i : Instr) (τ : Ty) (d : Nat) (vs : List (Val 𝕜)) : Option (Val 𝕜) :=
  match exec launch 0 i (thread vs) shared with
  | .next th _ => some <| match τ with
    | .pred => .int (if th.regs.pred d then 1 else 0)
    | .bits w => th.regs.get (⟨d⟩ : Reg (.bits w))
  | _ => none

end Scratch

/-- The instruction a symbol stands for, its operands in registers 1, 2, 3, with the class and index
of the register it is read at; `none` for the integer `cvt` (of values of the launch only) and the
initial cell. -/
def Fn1.instr : Fn1 → Option (Instr × Ty × Nat)
  | .iun op t => some (.iun op t ⟨0⟩ (Scratch.r 1), .bits t.width, 0)
  | .popc t => some (.popc t ⟨0⟩ (Scratch.r 1), B32, 0)
  | .cvt .. => none
  | .lo p => some (.unpack p (some ⟨0⟩) none (Scratch.r 1), .bits p.part, 0)
  | .hi p => some (.unpack p none (some ⟨0⟩) (Scratch.r 1), .bits p.part, 0)
  | .pnot => some (.pnot ⟨0⟩ (Scratch.r 1), .pred, 0)
  | .cvtData irnd m dt st dw sw => some (.cvt irnd m dt st dw sw ⟨0⟩ (Scratch.r 1), .bits dw, 0)
  | .fun1 op m t => some (.fun1 op m t ⟨0⟩ (Scratch.r 1), .bits t.width, 0)
  | .cvtFromF8x2 f => some (.cvtFromF8x2 f ⟨0⟩ (Scratch.r 1), B32, 0)
  | .clcCanceled => some (.clcIsCanceled ⟨0⟩ (Scratch.r 1), .pred, 0)
  | .clcCtaid d => some (.clcFirstCtaid d ⟨0⟩ (Scratch.r 1), B32, 0)
  | .initCell _ | .initShared _ | .bufferCell .. | .e2m1Value | .real _ | .roundInt _ | .specElem .. | .finalCell _ | .decodeFloat _
  | .cellUnchanged
  | .byteOwner | .byteCoord .. | .cover _ | .coverIter _ => none
  | .nestSum _ | .nestTile .. | .swizzle .. => none
  | .assumed _ => none

def Fn2.instr : Fn2 → Instr × Ty × Nat
  | .ibin op t => (.ibin op t ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .bits t.width, 0)
  | .shl t => (.shl t ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .bits t.width, 0)
  | .shr t => (.shr t ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .bits t.width, 0)
  | .mulWide t => (.mulWide t ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .bits t.width.dbl, 0)
  | .setp c t => (.setp c t ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .pred, 0)
  | .pbin op => (.pbin op ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .pred, 0)
  | .pack p => (.pack p ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .bits p.whole, 0)
  | .fbin op m t => (.fbin op m t ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .bits t.width, 0)
  | .fsetp c u t hi => (.fsetp c u false t ⟨0⟩ (some ⟨9⟩) (Scratch.r 1) (Scratch.r 2), .pred, if hi then 9 else 0)
  | .cvtPack t => (.cvtPack t ⟨0⟩ (Scratch.r 1) (Scratch.r 2), B32, 0)
  | .cvtToF8x2 f => (.cvtToF8x2 f ⟨0⟩ (Scratch.r 1) (Scratch.r 2), .bits .w16, 0)
  -- their values `add.f32`'s
  | .mmaAcc | .mmaSum => (.fbin .add {} .f32 ⟨0⟩ (Scratch.r 1) (Scratch.r 2), B32, 0)
  | .addx2 s => (.addx2 s ⟨0⟩ (Scratch.r 1) (Scratch.r 2), B32, 0)
  -- an initial element, a read's definition, are no instructions: never run
  | .initElem .. | .readOf .. | .readIn .. | .carried .. | .real _ | .realCmp _ | .idxCons | .zbin .. | .zcmp _
  | .tripsOf _ | .cutValue .. => (.ret, B32, 0)

/-- `none` for the choice, which picks one operand's value as it is. -/
def Fn3.instr : Fn3 → Option (Instr × Ty × Nat)
  | .bfe t => some (.bfe t ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3), .bits t.width, 0)
  | .madLo t => some (.madLo t ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3), .bits t.width, 0)
  | .madWide t => some (.madWide t ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3), .bits t.width.dbl, 0)
  | .selp => none
  | .prmt => some (.prmt ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3), B32, 0)
  | .ffma m t => some (.ffma m t ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3), .bits t.width, 0)
  | .ffmaMix m t s => some (.ffmaMix m t s ⟨0⟩ (Scratch.r 1) (Scratch.r 2) (Scratch.r 3), .bits t.width, 0)
  | .wgElemOf .. | .familyReadOf .. | .reduce .. | .substHoles .. => none

/-- A symbol's value on values: its integer function on integers, else its instruction's. -/
def Fn1.evalVal (M0 : Mem 𝕜) (f : Fn1) (v : Val 𝕜) : Option (Val 𝕜) :=
  match f, v with
  -- (an assert's value, its operand itself in both readings)
  | .assumed _, v => some v
  | .initCell w, .int a => if 0 ≤ a then M0.load a.toNat w else none
  | .e2m1Value, .int z => (FP.ofBits (𝕜 := 𝕜) .e2m1 (z % 16)).map (.num .fp16)
  | .decodeFloat F, v => (FP.ofVal (𝕜 := 𝕜) F v).map (.num .fp32)
  | f, .int z => if f.isData then f.instr.bind fun (i, τ, d) => Scratch.run i τ d [v] else (f.eval z).map .int
  | f, v => f.instr.bind fun (i, τ, d) => Scratch.run i τ d [v]

/-- The initial cell of element `(i, j)` of tensor `t`, its address from the variables' values (a
contiguous array, a pointer without strides: element `i`). -/
def TensorRef.cell (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (t : TensorRef) (w : Width) (i j : ℤ) : Option (Val 𝕜) := do
  let int (v : Var) : Option ℤ := match env v with | some (.int z) => some z | _ => none
  let addr ← match t with
    | .tmap a => do pure ((← int (.tmapBase a)) + i * w.bytes + j * (← int (.tmapStride a 1)))
    | .ptr p [s₁, s₂] => do
      pure ((← int (.param p .w64)) + i * toSigned .w32 (← int (.param s₁ .w32)) + j * toSigned .w32 (← int (.param s₂ .w32)))
    | .ptr p [] => do pure ((← int (.param p .w64)) + i * w.bytes)
    | .ptr .. => none
  M0.load (addr % 2 ^ 64).toNat w

def Fn2.evalVal (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (f : Fn2) (u v : Val 𝕜) : Option (Val 𝕜) :=
  match f, u, v with
  | .initElem t w, .int i, .int j => t.cell env M0 w i j
  -- (a fold's call at a thread and an iteration: the value its run gives there, the launch's valuation's)
  | .carried s c i, .int t, .int k => env (.carriedAt s c i t k)
  -- (an assert's value at a CTA and a thread: the program's integer there, the launch's valuation's)
  | .cutValue s _, .int a, .int t => env (.cutAt s a t)
  -- (a read kept as a call at a thread and an iteration: its definition's value there, the launch's valuation's)
  | .readOf g s j, .int t, .int k => env (.readAt g s j t k)
  -- (a spec's operation on mathematical integers, a comparison of them: Lean's at `ℤ` or `ℕ`, as
  -- `SymTerm.evalMath` gives them; no instruction, no rounding)
  | .zbin op t, .int a, .int b => (op.evalInt t a b).map .int
  | .zcmp c, .int a, .int b => some (.int (if c.eval a b then 1 else 0))
  | .initElem .., _, _ | .readOf .., _, _ | .readIn .., _, _ | .carried .., _, _ | .real _, _, _ | .realCmp _, _, _ | .idxCons, _, _
  | .zbin .., _, _ | .zcmp _, _, _ => none
  | f, .int x, .int y => if f.isData then Scratch.run f.instr.1 f.instr.2.1 f.instr.2.2 [u, v] else (f.eval x y).map .int
  | f, u, v => Scratch.run f.instr.1 f.instr.2.1 f.instr.2.2 [u, v]

def Fn3.evalVal (f : Fn3) (u v w : Val 𝕜) : Option (Val 𝕜) :=
  match u, v, w with
  | .int x, .int y, .int z => if f.isData then f.instr.bind fun (i, τ, d) => Scratch.run i τ d [u, v, w] else (f.eval x y z).map .int
  | u, v, w => f.instr.bind fun (i, τ, d) => Scratch.run i τ d [u, v, w]

/-- Values `vs` (each a product's, `none` where it has none) added from the first by `add`: none where one is none
or the range is empty. -/
def msumOf (add : Val 𝕜 → Val 𝕜 → Option (Val 𝕜)) (vs : List (Option (Val 𝕜))) : Option (Val 𝕜) := do
  let v₀ :: rest := vs | none
  rest.foldlM (init := ← v₀) fun acc v => do add acc (← v)

/-- The integers of index list `i` (`Fn2.idxCons`, ending in `0`: a family call's indices), each its integer value
(`SymTerm.eval`) under `env`'s integers; none where one has none or `i` is no such list. -/
def SymTerm.indexInts (env : Var → Option (Val 𝕜)) : SymTerm → Option (List ℤ)
  | .const 0 => some []
  | .app2 .idxCons x rest => do
    let z ← x.eval fun v => match env v with | some (.int z) => some z | _ => none
    pure (z :: (← rest.indexInts env))
  | _ => none

/-- `evalVal`, each shared subterm valued once (a tensor core's sum's body afresh at each of its indices: its
values there of the index's environment). -/
partial def SymTerm.evalValShared (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) (x : SymTerm) : Option (Val 𝕜) :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (SymTerm.Memo (Option (Val 𝕜))) (Option (Val 𝕜)) := match x with
    | .const z => pure (some (.int z))
    | .var v => pure (env v)
    | .app3 (.reduce .msum k) lo hi body | .app3 (.reduce .radd k) lo hi body => SymTerm.memo x do
      let some (.int l) ← go lo | pure none
      let some (.int h) ← go hi | pure none
      let at_ (i : Nat) : Option (Val 𝕜) :=
        SymTerm.evalValShared (fun v => if v == .bound k then some (.int (l + i)) else env v) M0 body
      pure (msumOf (fun a b => Fn2.mmaSum.evalVal env M0 a b) ((List.range (h - l).toNat).map at_))
    | .app1 f a => SymTerm.memo x do
      let some u ← go a | pure none
      pure (f.evalVal M0 u)
    | .app2 f a b => SymTerm.memo x do
      let some u ← go a | pure none
      let some v ← go b | pure none
      pure (f.evalVal env M0 u v)
    | .app3 .selp c a b => SymTerm.memo x do
      let some cv ← go c | pure none
      if cv = .int 1 then go a else go b
    | .app3 (.wgElemOf g s w) a b c => SymTerm.memo x do
      let some u ← go a | pure none
      let some v ← go b | pure none
      let some u' ← go c | pure none
      match u, v, u' with
      | .int t, .int k, .int n => pure (env (.wgElemAt g s w t k n))
      | _, _, _ => pure none
    | .app3 (.familyReadOf g s f) a b c => SymTerm.memo x do
      let some u ← go a | pure none
      let some v ← go b | pure none
      match u, v, c.indexInts env with
      | .int t, .int k, some is => pure (env (.familyAt g s f t k is))
      | _, _, _ => pure none
    | .app3 f a b c => SymTerm.memo x do
      let some u ← go a | pure none
      let some v ← go b | pure none
      let some w ← go c | pure none
      pure (f.evalVal u v w)
    | .unknown => pure none

/-- The value of a term under `env` (the launch's variables as integers, what memory reads get as
values) and initial global memory `M0`; `none` where it reaches `unknown` or an unvalued variable,
or an instruction goes wrong. A choice evaluates only the operand it picks. -/
@[implemented_by SymTerm.evalValShared]
def SymTerm.evalVal (env : Var → Option (Val 𝕜)) (M0 : Mem 𝕜) : SymTerm → Option (Val 𝕜)
  | .const z => some (.int z)
  | .var v => env v
  | .app1 f a => do f.evalVal M0 (← a.evalVal env M0)
  | .app2 f a b => do f.evalVal env M0 (← a.evalVal env M0) (← b.evalVal env M0)
  | .app3 .selp c a b => do if (← c.evalVal env M0) = .int 1 then a.evalVal env M0 else b.evalVal env M0
  -- (a wgmma multiplicand's element kept as a call: the launch's valuation's, as a read kept as a call is)
  | .app3 (.wgElemOf g s w) a b c => do
    match ← a.evalVal env M0, ← b.evalVal env M0, ← c.evalVal env M0 with
    | .int t, .int k, .int n => env (.wgElemAt g s w t k n)
    | _, _, _ => none
  -- (a read family's call at a thread, an iteration and its indices (`SymTerm.indexInts`, integers of the
  -- variables): its definition's value there, the launch's valuation's, as a read kept as a call is)
  | .app3 (.familyReadOf g s f) a b c => do
    match ← a.evalVal env M0, ← b.evalVal env M0, c.indexInts env with
    | .int t, .int k, some is => env (.familyAt g s f t k is)
    | _, _, _ => none
  -- (a tensor core's sum (`RedOp.msum`, or a Blackwell `tcgen05.mma` TMEM loop sum `RedOp.radd`): its body at each
  -- index of its range, added from the first as `Fn2.mmaSum` adds, `((b₀ + b₁) + b₂) + …`)
  | .app3 (.reduce .msum k) lo hi body | .app3 (.reduce .radd k) lo hi body => do
    let .int l ← lo.evalVal env M0 | none
    let .int h ← hi.evalVal env M0 | none
    msumOf (fun a b => Fn2.mmaSum.evalVal env M0 a b)
      ((List.range (h - l).toNat).map fun i => body.evalVal (fun v => if v == .bound k then some (.int (l + i)) else env v) M0)
  | .app3 f a b c => do f.evalVal (← a.evalVal env M0) (← b.evalVal env M0) (← c.evalVal env M0)
  | .unknown => none

end PtxSem.Symbolic
