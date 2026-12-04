module

public import PtxSem.Semantics.Syntax

public section

/-! Operands before typing, and the names they refer to: registers (by scope), labels (by scope),
parameters and shared-memory symbols. -/

namespace Frontend
open PtxSem.Semantics

/-- An operand as written. -/
inductive POp where
  /-- a register, special register, symbol or label -/
  | name (s : String)
  | imm (n : Int)
  /-- the sink `_` -/
  | sink
  /-- `[base+off]` -/
  | mem (base : POp) (off : Int)
  /-- `{a, b, …}` -/
  | vec (es : List POp)
  /-- `p|q` -/
  | pipe (p q : POp)
  /-- a tensor address `[desc, {c, …}]` -/
  | coords (base : POp) (cs : List POp)
  deriving Repr, Inhabited

/-- A register declaration: `%r<n>` (a family of `n` names) or a single name; `base` is the index of
the first register in its class. -/
structure RegDecl where
  scope  : Nat
  name   : String
  family : Bool
  count  : Nat
  cls    : Ty
  base   : Nat
  deriving Repr

/-- The index of register `n`, if `d` declares it. -/
def RegDecl.index? (d : RegDecl) (n : String) : Option Nat :=
  if d.family then
    if n.startsWith d.name then
      match (n.drop d.name.length).toNat? with
      | some k => if k < d.count then some (d.base + k) else none
      | none => none
    else none
  else if n == d.name then some d.base else none

/-- What an instruction's names resolve to. -/
structure Env where
  regs   : List RegDecl
  /-- `(scope, name, index)` -/
  labels : List (Nat × String × Nat)
  /-- parameters (offset in `.param`) and module variables' addresses -/
  syms   : List (String × Nat)
  /-- shared-memory symbols: each one's offset in its CTA's shared memory (`Operand.shared`) -/
  shared : List (String × Nat) := []
  /-- module variables (`.global`, `.const`): known, but without memory -/
  vars   : List String := []
  /-- the local stack (`.local`) and call arguments (`.param` in a body): known, but unsupported -/
  locals : List String := []
  /-- the instruction's open scopes, innermost first -/
  scopes : List Nat

namespace Env

def reg? (e : Env) (n : String) : Option (Ty × Nat) :=
  e.scopes.findSome? fun s =>
    (e.regs.filter (·.scope == s)).findSome? fun d => (d.index? n).map (d.cls, ·)

def reg (e : Env) (τ : Ty) : POp → Except String (Reg τ)
  | .name n => match e.reg? n with
    | some (τ', i) => if τ' = τ then pure ⟨i⟩ else throw s!"{n} is a {repr τ'} register, not {repr τ}"
    | none => throw s!"unknown register {n}"
  | p => throw s!"expected a register, got {repr p}"

def regOrSink (e : Env) (τ : Ty) : POp → Except String (Option (Reg τ))
  | .sink => pure none
  | p => some <$> e.reg τ p

def sym (e : Env) (n : String) : Except String Int :=
  -- (`WARP_SZ`, PTX's predefined constant, usable wherever an immediate is: the warp size, "to date, all
  -- target architectures have a WARP_SZ value of 32" (§2.2.1, §4.5.1); the machine's warps, `laneid = tid % 32`)
  if n == "WARP_SZ" then pure 32 else
  match e.syms.lookup n with
  | some a => pure a
  | none => throw (if n ∈ e.vars then s!"module variable {n}: .global/.const variables are not supported"
                   else if n ∈ e.locals then "local memory (.local) and call arguments (.param) are not supported"
                   else s!"unknown symbol {n}")

/-- A source operand: a register, an immediate, or a symbol's address (a shared symbol's,
`Operand.shared`: its offset past its CTA's shared address). -/
def opnd (e : Env) : (τ : Ty) → POp → Except String (Operand τ)
  | τ, .name n => if (e.reg? n).isSome then Operand.reg <$> e.reg τ (.name n) else
    match τ, e.shared.lookup n with
    | .bits _, some a => pure (.shared a)
    | .bits _, none => Operand.imm <$> e.sym n
    | .pred, _ => throw s!"unknown predicate {n}"
  | .bits _, .imm z => pure (.imm z)
  | .pred, .imm z => pure (.imm (z != 0))
  | _, p => throw s!"bad operand {repr p}"

/-- An address `[reg+off]`, `[sym+off]` or `[imm]`; a 64-bit register's where the space's addresses
are narrower (`Address.wide`). -/
def addr (e : Env) (τ : Ty) : POp → Except String (Address τ)
  | .mem (.name n) off =>
    match e.reg? n with
    | some (.bits .w64, i) => if τ = .bits .w64 then pure (.reg ⟨i⟩ off) else pure (.wide ⟨i⟩ off)
    | some _ => (fun r => Address.reg r off) <$> e.reg τ (.name n)
    | none => match e.shared.lookup n with
      | some a => pure (.shared (a + off))
      | none => (fun a => Address.imm (a + off)) <$> e.sym n
  | .mem (.imm z) off => pure (.imm (z + off))
  | p => throw s!"expected an address, got {repr p}"

def label (e : Env) (n : String) : Except String Nat :=
  match e.scopes.findSome? fun s => e.labels.findSome? fun (s', n', i) => if s' == s ∧ n' == n then some i else none with
  | some i => pure i
  | none => throw s!"unknown label {n}"

end Env

end Frontend
