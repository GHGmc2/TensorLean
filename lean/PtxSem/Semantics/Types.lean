module

public import Mathlib.Algebra.Group.Int.Defs

@[expose] public section

/-! PTX types: register classes, instruction type suffixes, registers, operands. -/

/-- `2 ^ n` for `n ≤ 128`, computed once: the moduli of machine integers (`2 ^ w.bits`, `2 ^ w.dbl.bits`, a shift's
`2 ^ k`) read from it in compiled code, not computed again as big integers at every operation an evaluation does. -/
def pow2Table : Array Int := (Array.range 129).map fun n => Int.ofNat (2 ^ n)

/-- `Int.pow`, a power of 2 below `2 ^ 129` read from `pow2Table`. -/
def Int.powFast (m : Int) (n : Nat) : Int :=
  if m = 2 ∧ n < 129 then pow2Table[n]! else Int.pow m n

/-- The compiled code's `Int.pow` is `Int.powFast` (the same function: the definitions and their proofs unchanged).
FA3 FwdSm90 entry 2 write 0's value expansion, 2026-11-22: 7 of 15 stack samples in `Int.pow` (big integers' `2 ^ 64`)
under `bitsOf` and `Fn2.eval` at each thread of a read's range (`Check.Ctx.byEachThread`); a native loop of `% 2 ^ w`:
345 ms, 205 ms with the table. -/
@[csimp] theorem Int.pow_eq_powFast : @Int.pow = @Int.powFast := by
  funext m n
  unfold Int.powFast
  split
  · rename_i h
    obtain ⟨rfl, hn⟩ := h
    have : pow2Table[n]! = Int.ofNat (2 ^ n) := by simp [pow2Table, getElem!_pos, hn]
    rw [this]; rfl
  · rfl

/-- `NatPow Int` with `Int.powFast`: `x ^ n` of integers reaches `Int.pow` through this instance after the compiler's
`csimp` step, so the instance itself is replaced (`Int.instNatPow_eq_fast`). -/
@[instance_reducible] def Int.instNatPowFast : NatPow Int := ⟨Int.powFast⟩

@[csimp] theorem Int.instNatPow_eq_fast : @Int.instNatPow = @Int.instNatPowFast := by
  unfold Int.instNatPowFast; rw [← Int.pow_eq_powFast]; rfl

/-- Mathlib's `Monoid Int` (`Int.instMonoid`) with its power `Int.powFast`: under Mathlib, `x ^ n` of integers elaborates
through `Monoid.toNPow Int Int.instMonoid`, inlined to `Int.pow` after csimp's step, so that instance is replaced too
(`Int.instMonoid_eq_fast`; `PtxSem.Semantics.toSigned`'s and `Fn2.eval`'s `Int.pow` calls, r21's stacks). -/
@[instance_reducible] def Int.instMonoidFast : Monoid Int where
  toSemigroup := Int.instMonoid.toSemigroup
  toOne := Int.instMonoid.toOne
  one_mul := Int.instMonoid.one_mul
  mul_one := Int.instMonoid.mul_one
  npow n x := Int.powFast x n
  npow_zero x := by rw [← Int.pow_eq_powFast]; exact Int.instMonoid.npow_zero x
  npow_succ n x := by rw [← Int.pow_eq_powFast]; exact Int.instMonoid.npow_succ n x

@[csimp] theorem Int.instMonoid_eq_fast : @Int.instMonoid = @Int.instMonoidFast := by
  unfold Int.instMonoidFast
  simp only [← Int.pow_eq_powFast]
  rfl

namespace PtxSem.Semantics

/-- Size of a non-predicate register or access (`w128`: `.b128`, §5.2.1: only `mov`, `ld`, `st`, and
the instructions that name it, e.g. `clusterlaunchcontrol`). -/
inductive Width | w8 | w16 | w32 | w64 | w128
  deriving Repr, DecidableEq, Hashable

def Width.bits : Width → Nat
  | .w8 => 8 | .w16 => 16 | .w32 => 32 | .w64 => 64 | .w128 => 128

def Width.bytes : Width → Nat
  | .w8 => 1 | .w16 => 2 | .w32 => 4 | .w64 => 8 | .w128 => 16

theorem Width.bytes_pos (w : Width) : 0 < w.bytes := by
  cases w <;> decide

/-- The width of each half of a packed pair of this width. -/
def Width.half? : Width → Option Width
  | .w8 => none | .w16 => some .w8 | .w32 => some .w16 | .w64 => some .w32 | .w128 => some .w64

/-- The width of a packed pair of two values of this width. -/
def Width.double? : Width → Option Width
  | .w8 => some .w16 | .w16 => some .w32 | .w32 => some .w64 | .w64 => some .w128 | .w128 => none

/-- The wider widths, doubling, each with the halvings from it down to this one: `w16 ↦ [(1, w32),
(2, w64)]`. -/
def Width.wider : Width → List (Nat × Width)
  | .w8 => [(1, .w16), (2, .w32), (3, .w64), (4, .w128)] | .w16 => [(1, .w32), (2, .w64), (3, .w128)]
  | .w32 => [(1, .w64), (2, .w128)] | .w64 => [(1, .w128)] | .w128 => []

/-- The narrower widths, halving: `w32 ↦ [w16, w8]`. -/
def Width.halves : Width → List Width
  | .w8 => [] | .w16 => [.w8] | .w32 => [.w16, .w8] | .w64 => [.w32, .w16, .w8]
  | .w128 => [.w64, .w32, .w16, .w8]

/-- The width of a widening product (`mul.wide`); 64-bit has no wider integer type. -/
@[reducible] def Width.dbl : Width → Width
  | .w8 => .w16 | .w16 => .w32 | .w32 => .w64 | .w64 => .w64 | .w128 => .w128

/-- Register class. A `.reg` declaration's basic type (.u/.s/.f/.b) is checked statically
and never consulted at runtime, so only size and predicate-ness are kept. -/
inductive Ty | pred | bits (w : Width)
  deriving Repr, DecidableEq

/-- Immediate operands: a predicate constant, or an integer (a float literal is its bit pattern). -/
@[reducible] def Ty.Imm : Ty → Type
  | .pred => Bool
  | .bits _ => Int

/-- Basic type of an instruction suffix. -/
inductive Basic | b | s | u | f
  deriving Repr, DecidableEq

/-- Instruction type suffix, e.g. `.u32` = ⟨.u, .w32⟩. -/
structure ITy where
  basic : Basic
  width : Width
  deriving Repr, DecidableEq

structure Reg (τ : Ty) where
  idx : Nat
  deriving Repr, DecidableEq

/-- An operand: a register, a constant (a parameter's symbol is its `.param` offset), or `shared off`, a
shared-memory symbol's address: `off` past the thread's CTA's shared memory's own address
(`Thread.sharedBase`: in a cluster of CTAs, the CTA's rank above bit 24, as the hardware's). -/
inductive Operand (τ : Ty) where
  | reg (r : Reg τ)
  | imm (v : τ.Imm)
  | shared (off : Int)

/-- A memory address operand: `[reg+off]`, a constant `[a]` (a parameter's symbol is its offset),
`[sym+off]` of a shared-memory symbol (`shared`: as `Operand.shared`); `wide`: a 64-bit register's in a
space of narrower addresses, truncated to their width (§6.4.1.1: "truncated if the register width
exceeds the state space address width"). -/
inductive Address (τ : Ty) where
  | reg (r : Reg τ) (off : Int := 0)
  | imm (a : Int)
  | wide (r : Reg (.bits .w64)) (off : Int := 0)
  | shared (off : Int)

abbrev B32 := Ty.bits .w32
abbrev B64 := Ty.bits .w64

end PtxSem.Semantics
