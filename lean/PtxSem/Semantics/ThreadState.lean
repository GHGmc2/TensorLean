module

public import PtxSem.Semantics.InstrRegs
public import PtxSem.Semantics.Memory

@[expose] public section

/-! A thread's own state: its registers, program counter and status. -/

namespace PtxSem.Semantics

def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- What a register of class `τ` holds: a predicate, or a value. -/
@[reducible] def Ty.Holds (𝕜 : Type) : Ty → Type
  | .pred => Bool
  | .bits _ => Val 𝕜

structure RegFile (𝕜 : Type) where
  pred : Nat → Bool
  b8   : Nat → Val 𝕜
  b16  : Nat → Val 𝕜
  b32  : Nat → Val 𝕜
  b64  : Nat → Val 𝕜
  b128 : Nat → Val 𝕜

namespace RegFile
variable {𝕜 : Type}

def get (rf : RegFile 𝕜) : {τ : Ty} → Reg τ → τ.Holds 𝕜
  | .pred, r => rf.pred r.idx
  | .bits .w8, r => rf.b8 r.idx
  | .bits .w16, r => rf.b16 r.idx
  | .bits .w32, r => rf.b32 r.idx
  | .bits .w64, r => rf.b64 r.idx
  | .bits .w128, r => rf.b128 r.idx

def set (rf : RegFile 𝕜) : {τ : Ty} → Reg τ → τ.Holds 𝕜 → RegFile 𝕜
  | .pred, r, v => { rf with pred := upd rf.pred r.idx v }
  | .bits .w8, r, v => { rf with b8 := upd rf.b8 r.idx v }
  | .bits .w16, r, v => { rf with b16 := upd rf.b16 r.idx v }
  | .bits .w32, r, v => { rf with b32 := upd rf.b32 r.idx v }
  | .bits .w64, r, v => { rf with b64 := upd rf.b64 r.idx v }
  | .bits .w128, r, v => { rf with b128 := upd rf.b128 r.idx v }

end RegFile

/-- Does the guard hold under these registers? -/
def Guard.holds {𝕜 : Type} (g : Guard) (rf : RegFile 𝕜) : Bool := rf.get g.pred != g.neg

inductive Status | running | atBar (a : BarId) | exited
  deriving Repr, DecidableEq

/-- A thread's part in its warpgroup's wgmmas (§9.7.17.7), kept to tell the ISA's rules: a wgmma's
accumulators are not touched until a `wgmma.wait_group` covers it, and a `wgmma.fence` stands
between a register access and a wgmma that accesses the same register (wgmmas of one shape chaining
on an accumulator aside). Accumulators are `.b32` registers, by index. -/
structure WgState where
  /-- `wgmma.mma_async` instructions its warp has issued -/
  issued : Nat := 0
  /-- wgmma-groups its warp has committed -/
  groups : Nat := 0
  /-- whether a `wgmma.fence` came yet -/
  fenced : Bool := false
  /-- the `.b32` registers it accessed since its last `wgmma.fence` -/
  touched : List Nat := []
  /-- the accumulators of wgmmas since its last `wgmma.fence`, with their shape -/
  chained : List (Nat × WgShape) := []
  /-- the accumulators and A's registers of wgmmas no `wgmma.wait_group` covered yet, with their
  wgmma-group (`none` until committed) -/
  pending : List (Nat × Option Nat) := []

namespace WgState

/-- Instruction `i` accesses an accumulator or a register of A of a wgmma that no `wgmma.wait_group`
covered yet (UB, §9.7.17.7.3; the wgmma instructions check their own registers). -/
def clash (g : WgState) (i : Instr) : Bool :=
  match i with
  | .wgmma .. => false
  | _ => (i.srcs ++ i.dsts).any fun (τ, r) => τ = B32 && g.pending.any (·.1 = r)

/-- `i`'s `.b32` registers, noted as accessed since the last `wgmma.fence` (before the first fence,
nothing: a wgmma there is UB anyway). -/
def note (g : WgState) (i : Instr) : WgState :=
  if g.fenced then
    { g with touched := (i.srcs ++ i.dsts).filterMap (fun (τ, r) => if τ = B32 then some r else none) ++ g.touched }
  else g

end WgState

/-- A thread's tcgen05.ld/st not yet covered by a `tcgen05.wait` (§9.7.18.6): the `.b32` registers
an ld writes and an st reads when performed. -/
structure TcState where
  ldRegs : List Nat := []
  stRegs : List Nat := []

namespace TcState

/-- Instruction `i` writes a register of a tcgen05.ld or st before the `tcgen05.wait` that covers it
(UB: the ISA asks for the wait against such hazards). -/
def hazard (g : TcState) (i : Instr) : Bool :=
  i.dsts.any fun (τ, r) => τ = B32 && (g.ldRegs.contains r || g.stRegs.contains r)

end TcState

/-- Thread-local state (owned by one thread). -/
structure Thread (𝕜 : Type) where
  pc     : Nat
  regs   : RegFile 𝕜
  status : Status
  /-- bulk async-groups this thread has committed -/
  groups : Nat := 0
  /-- cp.async-groups this thread has committed -/
  cpGroups : Nat := 0
  wg : WgState := {}
  tc : TcState := {}
  /-- the carry flag `CC.CF` of `add.cc` and friends (a borrow for `sub`) -/
  carry : Bool := false
  /-- the shared address of its CTA's shared memory's first byte, what a shared symbol's address is
  past (`Operand.shared`): set at launch (`Launch.sharedBase`) -/
  sharedBase : Nat := 0

namespace Thread
variable {𝕜 : Type}

/-- An operand's content; an integer immediate or a shared symbol's address is reduced modulo `2^w`
(as a predicate, a shared symbol's address is whether it is not 0, as an integer immediate's). -/
def eval : {τ : Ty} → Thread 𝕜 → Operand τ → τ.Holds 𝕜
  | _, t, .reg r => t.regs.get r
  | .pred, _, .imm b => b
  | .bits w, _, .imm z => .int (z % 2 ^ w.bits)
  | .pred, t, .shared off => (t.sharedBase + off : ℤ) != 0
  | .bits w, t, .shared off => .int ((t.sharedBase + off) % 2 ^ w.bits)

def set {τ : Ty} (t : Thread 𝕜) (r : Reg τ) (v : τ.Holds 𝕜) : Thread 𝕜 :=
  { t with regs := t.regs.set r v }

/-- Write an integer result, reduced modulo `2^w`. -/
def setInt {w : Width} (t : Thread 𝕜) (r : Reg (.bits w)) (z : ℤ) : Thread 𝕜 :=
  t.set r (.int (z % 2 ^ w.bits))

/-- Write `v` to `r`, if there is a register (`none` is the sink `_`). -/
def setOpt {τ : Ty} (t : Thread 𝕜) : Option (Reg τ) → τ.Holds 𝕜 → Thread 𝕜
  | some r, v => t.set r v
  | none, _ => t

def next (t : Thread 𝕜) : Thread 𝕜 := { t with pc := t.pc + 1 }

/-- An operand that must hold integer data; `none` if it holds anything else. -/
def int? {w : Width} (t : Thread 𝕜) (a : Operand (.bits w)) : Option ℤ :=
  match t.eval a with
  | .int z => some z
  | _ => none

/-- An address operand: the base plus the offset, wrapping at the width. -/
def addr? {w : Width} (t : Thread 𝕜) : Address (.bits w) → Option Addr
  | .reg r off => (t.int? (.reg r)).map fun z => ((z + off) % 2 ^ w.bits).toNat
  | .imm a => some (a % 2 ^ w.bits).toNat
  | .wide r off => (t.int? (.reg r)).map fun z => ((z + off) % 2 ^ w.bits).toNat
  | .shared off => some ((t.sharedBase + off) % 2 ^ w.bits).toNat

/-- An address operand of space `sp`. -/
def addrIn? (t : Thread 𝕜) : (sp : Space) → Address sp.addrTy → Option Addr
  | .global, a => t.addr? a
  | .shared, a => t.addr? a
  | .param, a => t.addr? a
  | .generic, a => t.addr? a

end Thread

end PtxSem.Semantics
