module

public import PtxSem.Semantics.Structured.Syntax
public import PtxSem.Semantics.InstrRegs

public section

/-! Translation from flat programs (with `bra`) to structured statements, by control-flow analysis
rather than instruction order (LLVM may place a loop's blocks in any order). Blocks start at 0, at
branch targets and after every `bra`/`ret`; a spin on an mbarrier (`spinAt?`) is one block, the wait
`do try_wait p while !p`, without a back edge of its own. An `if` becomes `ite`, rejoining at the immediate
post-dominator. A natural loop (all back edges into one header, as LLVM's `LoopInfo`) becomes
`doWhile`:
- with one back edge and one exit, from a block every iteration passes: its exit test is the loop's
  condition. Where it is not at the bottom and code runs between it and the back edge, the loop is rotated (the
  part before the test copied in front of it) when that part only computes registers (`registerOnly`: a
  `while`'s test); otherwise it is one loop, the code after the test under the test's guard,
  `do (a; if c then rest) while c` (`c` copied to a fresh register first where `rest` writes it): an
  operation that touches memory or synchronizes is at one place in the structured program;
- otherwise (`continue`s, `break`s, `ret`s inside), as Spoq reconstructs loops (OSDI'23 §4, rules
  R5–R8; `control_flow_conversion_v2`): one iteration runs from the header until an edge back to it
  or out of the loop, each ending the iteration by setting fresh registers, `goOn` (back to the
  header) and `exitId` (which of the loop's exit targets, numbered); after the loop, a chain of
  `setp.eq`/`ite` on `exitId` runs from that target. Within an iteration, `ite`s rejoin at
  post-dominators towards one end-of-iteration node; an inner loop's exit that leaves the outer loop
  too sets the outer loop's registers from the inner chain (R7). Exits with the same target share a
  number; when every exit leads to the same code there is no `exitId` and no chain.
The fresh registers are numbered above every register the program names, so the flat program's
state is unchanged and each iteration runs exactly one trip around the loop. A loop that never exits
and irreducible control flow are errors. Trusted for now. -/

namespace Frontend.Translate
open PtxSem.Semantics

/-- Where control goes: a block (by index), the exit through the `ret` at `pc`, or the end of the
program. -/
inductive Target | blk (i : Nat) | ret (pc : Nat) | finish
  deriving DecidableEq, Inhabited

def Target.blk? : Target → Option Nat
  | .blk i => some i
  | _ => none

/-- How a block ends: a jump, or a branch to `t` if `c` holds and to `f` otherwise. -/
inductive Terminator | jump (t : Target) | cond (c : Guard) (t f : Target)
  deriving Inhabited

def Terminator.targets : Terminator → List Target
  | .jump t => [t]
  | .cond _ t f => [t, f]

def neg (c : Guard) : Guard := { c with neg := !c.neg }

/-- `a` then `b`, without `skip`s. -/
def andThen : Stmt → Stmt → Stmt
  | .skip, b => b
  | a, .skip => a
  | a, b => .seq a b

/-- Whether instruction `i` only computes registers: no memory, no synchronization, no warp collective. -/
def registerOnly : Instr → Bool
  | .cvtaToGlobal .. | .cvtaParam .. | .cvtaShared .. | .cvtaToShared .. | .movSReg .. | .movSReg64 .. | .mapa ..
  | .setp .. | .fsetp .. | .ibin .. | .iun .. | .shl .. | .shr .. | .bfe .. | .popc .. | .mulWide .. | .madLo ..
  | .madWide .. | .mov .. | .selp .. | .pbin .. | .pnot .. | .fbin .. | .ffma .. | .ffmaMix .. | .fun1 .. | .cvt ..
  | .cvtPack .. | .cvtFromF8x2 .. | .cvtToF8x2 .. | .pack .. | .unpack .. | .addc .. | .lop3 .. | .prmt .. | .addx2 ..
  | .shf .. | .bfi .. | .brev .. | .clz .. | .bfind .. | .fmax3 .. => true
  | _ => false

/-- A recognized spin-wait block on an mbarrier: the index of the `mbarrier.try_wait.parity`
instruction (`waitPc`), its completion predicate (`pred`), and the index of the first trailing
branch instruction (`branchPc`). Instructions in `[start, waitPc)` are loop-invariant register-only
setup (e.g. `mov.u32 %r7, 0` inside `<cuda/ptx>`'s spin loop); instructions in `(waitPc, branchPc)`
are post-test boolean conversion (`selp` + `setp`) evaluated once the spin succeeds (`pred = true`). -/
structure SpinBlock where
  waitPc   : Nat
  pred     : Reg .pred
  branchPc : Nat
  deriving BEq, Repr

/-- The control-flow graph: block `k` is `[start[k], stop[k])` and ends as `term[k]`; `spin[k]` the
spin on an mbarrier block `k` is (`spinAt?`), a wait. -/
structure CFG where
  start : Array Nat
  stop  : Array Nat
  term  : Array Terminator
  succ  : Array (List Nat)
  pred  : Array (List Nat)
  spin  : Array (Option SpinBlock)

def CFG.size (g : CFG) : Nat := g.start.size

/-- A spin on an mbarrier from `pc`, `L: try_wait p; @!p bra L`, (CUTLASS's) `L: try_wait p; @p bra D;
bra L; D:`, or (`<cuda/ptx>`'s) optional loop-invariant register-only setup followed by `try_wait p;
selp r, vT, vF, p; setp.eq/ne q, r, v; @q/@!q bra L` (or `@!q/@q bra D; bra L; D:`), where no branch
enters it but at `L`: its spin metadata and the first instruction after it. One operator, the wait
`do try_wait p while !p` (`Loop.spin?`): a block of its own without a back edge, so that a loop whose
header is the same instruction (FA4 sm100 backward's dQ loop, `$L__BB0_269` at its `LAB_WAIT`) is a
loop of its own around the wait, not one natural loop with the spin's back edge. -/
def spinAt? (prog : Program) (targets : Array Bool) (pc : Nat) : Option (SpinBlock × Nat) := Id.run do
  let entered (i : Nat) : Bool := targets[i]?.getD false
  -- allow up to 8 unguarded register-only setup instructions before `try_wait` (e.g. `mov.u32 %r7, 0`)
  let mut waitPc := pc
  for _ in [0:8] do
    if waitPc > pc && entered waitPc then return none
    match prog[waitPc]? with
    | some ⟨none, .mbarTryWaitParity .., _, _, _, _⟩ => break
    | some ⟨none, i, _, _, _, _⟩ =>
      if registerOnly i then waitPc := waitPc + 1 else return none
    | _ => return none
  if waitPc > pc && entered waitPc then return none
  let some ⟨none, .mbarTryWaitParity p _ _, _, _, _, _⟩ := prog[waitPc]? | return none
  -- check loop-invariance of prefix `[pc, waitPc)`: no prefix instruction may read a register written
  -- by itself, a later prefix instruction, `try_wait`, or the trailing conversion `[waitPc, branchPc)`
  let prefixInvariant (branchPc : Nat) : Bool :=
    (List.range (waitPc - pc)).all fun d =>
      let i := pc + d
      let srcs := (prog[i]?.map (·.instr.srcs)).getD []
      let writtenLater := (List.range (branchPc - i)).flatMap fun off =>
        (prog[i + off]?.map (·.instr.dsts)).getD []
      srcs.all fun s => !writtenLater.contains s
  let matchBranch (bPc : Nat) (q : Reg .pred) (retryNeg : Bool) : Option (SpinBlock × Nat) :=
    match prog[bPc]?, prog[bPc + 1]? with
    | some ⟨some ⟨q', neg⟩, .bra t, _, _, _, _⟩, next? =>
      if q' == q && neg == retryNeg && t == pc && !entered bPc && prefixInvariant bPc then
        some ({ waitPc, pred := p, branchPc := bPc }, bPc + 1)
      else match next? with
        | some ⟨none, .bra l, _, _, _, _⟩ =>
          if q' == q && neg == !retryNeg && t == bPc + 2 && l == pc &&
              !entered bPc && !entered (bPc + 1) && prefixInvariant bPc then
            some ({ waitPc, pred := p, branchPc := bPc }, bPc + 2)
          else none
        | _ => none
    | _, _ => none
  -- direct predicate branch (`@!p bra L` or `@p bra D; bra L`)
  if let some res := matchBranch (waitPc + 1) p true then return some res
  -- `<cuda/ptx>` boolean wrapper: `selp r, vT, vF, p; setp.eq/ne q, r, v; branch`
  match prog[waitPc + 1]?, prog[waitPc + 2]? with
  | some ⟨none, .selp t r (.imm vT) (.imm vF) (.reg p'), _, _, _, _⟩,
    some ⟨none, .setp cmp t2 q x y, _, _, _, _⟩ =>
    if p' != p || vT == vF || t2.width != t.width || entered (waitPc + 1) || entered (waitPc + 2) then
      return none
    let cmpVal (lhs rhs : Int) : Option Bool := match cmp with
      | .eq => some (lhs == rhs)
      | .ne => some (lhs != rhs)
      | _ => none
    let evalPair : Option (Bool × Bool) := match x, y with
      | .reg r', .imm v => if r'.idx == r.idx then do pure (← cmpVal vT v, ← cmpVal vF v) else none
      | .imm v, .reg r' => if r'.idx == r.idx then do pure (← cmpVal v vT, ← cmpVal v vF) else none
      | _, _ => none
    match evalPair with
    | some (false, true) => return matchBranch (waitPc + 3) q false
    | some (true, false) => return matchBranch (waitPc + 3) q true
    | _ => return none
  | _, _ => return none

def cfg (prog : Program) : CFG := Id.run do
  let n := prog.size
  let mut targets := Array.replicate (n + 1) false
  for gi in prog do
    if let .bra t := gi.instr then if t < n then targets := targets.set! t true
  let mut lead := (Array.replicate (n + 1) false).set! 0 true
  let mut spinOf : Array (Option SpinBlock) := Array.replicate (n + 1) none
  let mut after := 0
  for pc in [0:n] do
    if pc < after then continue
    if let some (sp, e) := spinAt? prog targets pc then
      -- the spin one block, ending where it does
      lead := (lead.set! pc true).set! e true
      spinOf := spinOf.set! pc (some sp)
      after := e
      continue
    match prog[pc]? with
    | some ⟨_, .bra t, _, _, _, _⟩ =>
      if t < n then lead := lead.set! t true
      lead := lead.set! (pc + 1) true
    | some ⟨_, .ret, _, _, _, _⟩ => lead := lead.set! (pc + 1) true
    | _ => pure ()
  let starts := ((List.range n).filter (lead[·]!)).toArray
  let mut blockOf : Array (Option Nat) := Array.replicate (n + 1) none
  for k in [0:starts.size] do blockOf := blockOf.set! starts[k]! (some k)
  let tgt (pc : Nat) : Target := match blockOf[pc]?.join with
    | some k => .blk k
    | none => .finish
  let stops := ((List.range starts.size).map fun k => starts[k + 1]?.getD n).toArray
  let spin := starts.map (spinOf[·]!)
  let term := ((List.range starts.size).map fun k =>
    let e := stops[k]!
    if spin[k]!.isSome then Terminator.jump (tgt e) else
    match (prog[e - 1]? : Option GInstr) with
    | some ⟨none, .bra t, _, _, _, _⟩ => Terminator.jump (tgt t)
    | some ⟨some c, .bra t, _, _, _, _⟩ => .cond c (tgt t) (tgt e)
    | some ⟨none, .ret, _, _, _, _⟩ => .jump (.ret (e - 1))
    | some ⟨some c, .ret, _, _, _, _⟩ => .cond c (.ret (e - 1)) (tgt e)
    | _ => .jump (tgt e)).toArray
  let succ := term.map fun t => t.targets.filterMap Target.blk?
  let mut pred : Array (List Nat) := Array.replicate starts.size []
  for k in [0:starts.size] do
    for s in succ[k]! do pred := pred.modify s (k :: ·)
  return { start := starts, stop := stops, term, succ, pred, spin }

/-- The nodes reachable from `root`, in postorder. -/
def postorder (succ : Array (List Nat)) (root : Nat) : Array Nat := Id.run do
  let n := succ.size
  if n ≤ root then return #[]
  let mut seen := (Array.replicate n false).set! root true
  let mut order := #[]
  let mut stack : List (Nat × List Nat) := [(root, succ[root]!)]
  for _ in [0:4 * n + 4 * succ.foldl (· + ·.length) 0 + 4] do
    match stack with
    | [] => break
    | (v, []) :: rest =>
      order := order.push v
      stack := rest
    | (v, w :: ws) :: rest =>
      if seen[w]! then stack := (v, ws) :: rest
      else
        seen := seen.set! w true
        stack := (w, succ[w]!) :: (v, ws) :: rest
  return order

/-- The nearest common dominator of `a` and `b`: postorder numbers grow towards the root. -/
def meet (idom : Array (Option Nat)) (num : Array Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if a = b then a
    else if num[a]! < num[b]! then meet idom num fuel ((idom[a]!).getD a) b
    else meet idom num fuel a ((idom[b]!).getD b)

/-- Immediate dominators from `root` (Cooper, Harvey and Kennedy); `none` for unreachable nodes. -/
def idoms (succ pred : Array (List Nat)) (root : Nat) : Array (Option Nat) := Id.run do
  let n := succ.size
  let po := postorder succ root
  let mut num := Array.replicate n 0
  for i in [0:po.size] do num := num.set! po[i]! i
  let mut idom : Array (Option Nat) := Array.replicate n none
  if root < n then idom := idom.set! root (some root)
  for _ in [0:n + 2] do
    let mut changed := false
    for b in po.reverse do
      if b != root then
        let mut new : Option Nat := none
        for p in pred[b]! do
          if (idom[p]!).isSome then
            new := match new with
              | none => some p
              | some q => some (meet idom num (2 * n + 2) p q)
        if new != idom[b]! then
          idom := idom.set! b new
          changed := true
    if !changed then break
  return idom

/-- Does `a` dominate `b`? -/
def dominates (idom : Array (Option Nat)) (a : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, b => b == a || match idom[b]! with
    | some p => p != b && dominates idom a fuel p
    | none => false

/-- Immediate post-dominators of the blocks `member` selects: dominators of the reversed graph, from
a virtual end node `g.size` that every edge `leaves` selects goes to. -/
def postDominators (g : CFG) (member : Nat → Bool) (leaves : Target → Bool) : Array (Option Nat) := Id.run do
  let succ := (List.range g.size).toArray.map fun k =>
    if !member k then [] else
      (g.term[k]!.targets.map fun t => if leaves t then g.size else t.blk?.getD g.size).eraseDups
  let mut pred : Array (List Nat) := Array.replicate (g.size + 1) []
  for k in [0:g.size] do
    for s in succ[k]! do pred := pred.modify s (k :: ·)
  return idoms pred (succ.push []) g.size

/-- A loop with one back edge and one exit: its latch (the source of the back edge), the block whose
branch leaves it, the guard under which that branch stays, where it goes then, and where it goes
otherwise. -/
structure Loop where
  latch   : Nat
  exiting : Nat
  stay    : Guard
  next    : Target
  exit    : Target
  /-- a fresh register for the test's value where the code after the test writes its predicate -/
  saved   : Reg .pred

/-- Any other loop: its blocks, the distinct targets of its exits (in block order), the
post-dominators within one iteration (back and exit edges go to the end node), and its fresh
registers: whether to go on, the exit taken, and the dispatch's test. -/
structure FlaggedLoop where
  body    : Array Bool
  exits   : List Target
  postDom : Array (Option Nat)
  goOn    : Reg .pred
  exitId  : Reg B32
  pick    : Reg .pred

inductive LoopForm | singleExit (L : Loop) | flagged (F : FlaggedLoop)

/-- The natural loop of header `h` and latch `u`, as membership. -/
def loopBody (pred : Array (List Nat)) (h u : Nat) : Array Bool := Id.run do
  let mut inL := ((Array.replicate pred.size false).set! h true).set! u true
  let mut work := if u = h then [] else [u]
  for _ in [0:pred.size + 1] do
    match work with
    | [] => break
    | v :: rest =>
      work := rest
      for p in pred[v]! do
        if !inL[p]! then
          inL := inL.set! p true
          work := p :: work
  return inL

/-- The loop headed by block `h`, if it is one; a flagged loop's registers are numbered from `fresh`. -/
def loopAt (g : CFG) (idom : Array (Option Nat)) (fresh : Nat) (h : Nat) : Except String (Option LoopForm) := do
  if (idom[h]!).isNone then return none
  let backs := g.pred[h]!.filter fun p => (idom[p]!).isSome && dominates idom h (g.size + 1) p
  if backs.isEmpty then return none
  let inL := backs.foldl (init := Array.replicate g.size false) fun acc u =>
    (acc.zip (loopBody g.pred h u)).map fun (a, b) => a || b
  let inside (t : Target) : Bool := t.blk?.any (inL[·]!)
  let exits := (List.range g.size).filter fun k => inL[k]! && g.term[k]!.targets.any (!inside ·)
  if exits.isEmpty then throw s!"the loop at instruction {g.start[h]!} never exits"
  -- one back edge, one exit from a block every iteration passes, staying one way
  if let ([u], [x]) := (backs, exits) then
    if dominates idom x (g.size + 1) u then
      if let .cond c t f := g.term[x]! then
        if inside t && !inside f then return some (.singleExit ⟨u, x, c, t, f, ⟨fresh⟩⟩)
        if inside f && !inside t then return some (.singleExit ⟨u, x, neg c, f, t, ⟨fresh⟩⟩)
  let targets := exits.foldl (init := []) fun ts k =>
    ts ++ (g.term[k]!.targets.filter fun t => !inside t && !ts.contains t).eraseDups
  let postDom := postDominators g (inL[·]!) fun t => t == .blk h || !inside t
  return some (.flagged ⟨inL, targets, postDom, ⟨fresh⟩, ⟨fresh + 1⟩, ⟨fresh + 2⟩⟩)

/-- The first block after `h` on its post-dominator chain outside `body` (`none`: the end node). -/
def joinAfter (postDom : Array (Option Nat)) (body : Array Bool) (h : Nat) : Option Nat := Id.run do
  let mut j := h
  for _ in [0:postDom.size] do
    match postDom[j]?.join with
    | some p =>
      if body.size ≤ p then return none
      if !body[p]! then return some p
      j := p
    | none => return none
  return none

/-- The instructions of `s`. -/
def instrsOf : Stmt → List GInstr
  | .skip => []
  | .instr gi => [gi]
  | .seq a b | .ite _ a b => instrsOf a ++ instrsOf b
  | .doWhile b _ => instrsOf b

/-- A register index above every register the program names, in any class. -/
def firstFreeRegister (prog : Program) : Nat :=
  prog.foldl (init := 0) fun n gi =>
    ((gi.guard.map (·.pred.idx)).toList ++ (gi.instr.dsts ++ gi.instr.srcs).map (·.2)).foldl
      (fun n i => max n (i + 1)) n

/-- The non-branch instructions of block `k`, each stamped with its index; a spin's block runs any
loop-invariant setup before its wait (`Loop.spin?`) and any boolean conversion after it. -/
def blockBody (prog : Program) (g : CFG) (k : Nat) : Stmt :=
  let s := g.start[k]!
  match g.spin[k]!.bind fun sp => (prog[sp.waitPc]? : Option GInstr).map (sp, ·) with
  | some (sp, gi) =>
    let pre := (List.range (sp.waitPc - s)).foldr (init := .skip) fun d acc =>
      match (prog[s + d]? : Option GInstr) with
      | some pi => andThen (.instr { pi with site := s + d }) acc
      | none => acc
    let post := (List.range (sp.branchPc - (sp.waitPc + 1))).foldr (init := .skip) fun d acc =>
      let idx := sp.waitPc + 1 + d
      match (prog[idx]? : Option GInstr) with
      | some qi => andThen (.instr { qi with site := idx }) acc
      | none => acc
    andThen pre (andThen (.doWhile (.instr { gi with site := sp.waitPc }) ⟨sp.pred, true⟩) post)
  | none =>
  (List.range (g.stop[k]! - s)).foldr (init := .skip) fun d acc =>
    match (prog[s + d]? : Option GInstr) with
    | some ⟨_, .bra _, _, _, _, _⟩ | some ⟨_, .ret, _, _, _, _⟩ | none => acc
    | some gi => andThen (.instr { gi with site := s + d }) acc

/-- Statement `s` with each instruction's site past `marked` more (a copy's mark: `site % marked` its instruction's, a copy
in a copy marked twice), numbered by `numberCopies` once the program is structured. -/
def relabel (marked : Nat) : Stmt → Stmt
  | .instr gi => .instr { gi with site := gi.site + marked }
  | .seq a b => .seq (relabel marked a) (relabel marked b)
  | .ite c a b => .ite c (relabel marked a) (relabel marked b)
  | .doWhile b c => .doWhile (relabel marked b) c
  | .skip => .skip

/-- The mark of the instructions the translation adds, no instruction of the program's (a flagged loop's flags: `goOn`,
its exit's number `exitId`, the dispatch's `pick`): their sites past every site a program and its copies' marks take
(`relabel`), each numbered at a site of its own after the copies' (`numberSynthetic`). Not the site of the block they
end: a site is one instruction's, the asserts' cuts, assumptions and execution counts keyed by it (DeepGEMM bf16
K-grouped's merged loop, 2026-11-20: its header's `add.s32` and the four flags' `mov`s at one site, 382). -/
def syntheticMark : Nat := 2 ^ 40

/-- Structured program `st` with each instruction a copy marks (its site at least `marked`, `relabel`) at a site of its
own, `base + j` for the `j`-th in program order, and those sites' instructions (`site % marked`): each place an
instruction runs a program point of its own (a rotated loop's part before its test, before the loop and in it; a rotated
loop's inside another's copy, its own copy and its body). The translation's own instructions (`syntheticMark`) left as
they are. -/
def numberCopies (marked base : Nat) (st : Stmt) : Stmt × Array Nat :=
  let rec go : Stmt → StateM (Array Nat) Stmt
    | .instr gi =>
      if gi.site < marked || syntheticMark ≤ gi.site then pure (.instr gi) else do
        let j := (← get).size
        modify (·.push (gi.site % marked))
        pure (.instr { gi with site := base + j })
    | .seq a b => do pure (.seq (← go a) (← go b))
    | .ite c a b => do pure (.ite c (← go a) (← go b))
    | .doWhile b c => do pure (.doWhile (← go b) c)
    | .skip => pure .skip
  (go st).run #[]

/-- Statement `st` with each instruction the translation adds (`syntheticMark`) at a site of its own, `base + j` for the
`j`-th in program order, and those instructions; with `own` false at the site of the block it ends instead (its mark
taken off, a copy's mark too: `% size`), where no site is appended for them (`Kernel.withRotatedCopies`). -/
def numberSynthetic (size base : Nat) (own : Bool) (st : Stmt) : Stmt × Array GInstr :=
  let rec go : Stmt → StateM (Array GInstr) Stmt
    | .instr gi =>
      if gi.site < syntheticMark then pure (.instr gi)
      else if !own then pure (.instr { gi with site := (gi.site - syntheticMark) % size })
      else do
        let gi' := { gi with site := base + (← get).size }
        modify (·.push gi')
        pure (.instr gi')
    | .seq a b => do pure (.seq (← go a) (← go b))
    | .ite c a b => do pure (.ite c (← go a) (← go b))
    | .doWhile b c => do pure (.doWhile (← go b) c)
    | .skip => pure .skip
  (go st).run #[]

/-- What `go` structures: the immediate post-dominators to rejoin at, and the code an edge into a
target runs instead when the edge leaves (ends a flagged loop's iteration). -/
structure Region where
  postDom : Array (Option Nat)
  leave   : Target → Option Stmt

/-- Structured code for the flow from `b` until it reaches `stop` (a block or, for `none`, only the
program's exits and the region's leaving edges). `inside = some h` when `b` is loop header `h` and the
loop is already being built. -/
def go (prog : Program) (g : CFG) (loops : Array (Option LoopForm)) :
    Nat → Region → Target → Option Target → Option Nat → Except String Stmt
  | 0, _, _, _, _ => throw "translation ran out of fuel"
  | fuel + 1, R, b, stop, inside => do
    if some b = stop then return .skip
    if inside.isNone then if let some s := R.leave b then return s
    match b with
    | .finish => return .skip
    | .ret pc => return .instr { instr := .ret, site := pc }
    | .blk k =>
      match loops[k]!, inside with
      | some (.singleExit L), none =>
        -- from the header to the exit test, then the test's block
        let a := andThen (← go prog g loops fuel R (.blk k) (some (.blk L.exiting)) (some k))
          (blockBody prog g L.exiting)
        let loop ←
          if L.exiting = L.latch then pure (Stmt.doWhile a L.stay)
          else do
            -- the test is not at the bottom: the rest of the body after it (none where its blocks are branches only:
            -- nvcc's `@p bra EXIT; bra.uni HEAD`, the back edge a block of its own)
            let rest ← go prog g loops fuel R L.next (some (.blk k)) none
            if !(rest matches .skip) && (instrsOf a).all (registerOnly ·.instr) then
              -- (a `while`'s test: tested once, then the loop over (rest; the test). The part before the test twice:
              -- before the loop a copy, marked (`relabel`, its sites numbered after, `numberCopies`, the kernel's
              -- instructions appended for them, `Kernel.withRotatedCopies`), each program point its own; in the loop,
              -- its own sites. DeepGEMM tf32's wgmma at site 976, before and in its loop, one result `read@976` of two
              -- runs, 2026-11-19)
              pure (andThen (relabel prog.size a) (.ite L.stay (.doWhile (andThen rest a) L.stay) .skip))
            else
              -- one loop, the rest under the test's guard (DeepGEMM sm100: a TMA producer's loop, the cast warps' loop
              -- unrolled with its exit test inside, otherwise a straight copy of their first part before the loop)
              let clobbered := (instrsOf rest).any fun gi => gi.instr.dsts.contains (.pred, L.stay.pred.idx)
              let c : Guard := if clobbered then { L.stay with pred := L.saved } else L.stay
              let save : Stmt := if clobbered then .instr { instr := .mov .pred L.saved (.reg L.stay.pred), site := g.start[L.exiting]! } else .skip
              pure (Stmt.doWhile (andThen a (andThen save (if rest matches .skip then .skip else .ite c rest .skip))) c)
        return andThen loop (← go prog g loops fuel R L.exit stop none)
      | some (.flagged F), none =>
        let at_ := g.start[k]!
        -- (the flags' instructions the translation's own, `syntheticMark`, each at a site of its own once numbered)
        let set (i : Instr) : Stmt := .instr { instr := i, site := syntheticMark + at_ }
        -- each exit target's code, up to where they rejoin after the loop
        let join := (joinAfter R.postDom F.body k).map Target.blk
        let arms ← F.exits.mapM fun t => go prog g loops fuel R t join none
        let numbered := !arms.all (· matches .skip)
        let exitStmt (t : Target) : Stmt :=
          andThen (set (.mov .pred F.goOn (.imm false)))
            (if numbered then set (.mov B32 F.exitId (.imm (F.exits.idxOf t))) else .skip)
        let dispatch := if !numbered then .skip else
          ((List.range arms.length).zip arms).foldr (init := .skip) fun (i, arm) rest =>
            if i + 1 = arms.length then arm
            else andThen (set (.setp .eq ⟨.u, .w32⟩ F.pick (.reg F.exitId) (.imm i))) (.ite ⟨F.pick, false⟩ arm rest)
        let after ← match join with
          | some j => go prog g loops fuel R j stop none
          | none => pure .skip
        -- When the loop header is a pure `while`-style exit test (`a; if (!stay) break`), peel `a; if (stay)`
        -- outside the `doWhile` (just as `singleExit` does above) and re-run `a` on backedges to `k`, so the
        -- loop body's entry path guard records `stay` and excludes dead uninitialized entry paths.
        -- Mark copied occurrences with `relabel prog.size` so every instruction keeps a unique site.
        let hdrBody := blockBody prog g k
        let hdrInstrs := instrsOf hdrBody
        let headerPeel? : Option (Guard × Target × Target) :=
          if g.spin[k]!.isSome || hdrInstrs.length > 16 || !hdrInstrs.all (registerOnly ·.instr) then none
          else match g.term[k]! with
            | .cond c t f =>
              let inBody (x : Target) : Bool := x.blk?.any (F.body[·]!)
              if inBody t && !inBody f && t != .blk k then some (c, t, f)
              else if inBody f && !inBody t && f != .blk k then some (neg c, f, t)
              else none
            | _ => none
        if let some (stay, nextT, exitT) := headerPeel? then
          let backEdges := (List.range g.size).foldl (init := 0) fun acc b =>
            if F.body[b]! then acc + (g.term[b]!.targets.filter (· == .blk k)).length else acc
          let (preHdr, backHdr) :=
            if backEdges ≤ 1 then (relabel prog.size hdrBody, hdrBody)
            else (hdrBody, relabel prog.size hdrBody)
          let backStmt : Stmt :=
            if !numbered then
              andThen backHdr (if stay.neg then set (.pnot F.goOn (.reg stay.pred)) else set (.mov .pred F.goOn (.reg stay.pred)))
            else
              andThen backHdr (.ite stay (set (.mov .pred F.goOn (.imm true))) (exitStmt exitT))
          let leave (t : Target) : Option Stmt :=
            if t = .blk k then some backStmt
            else if t.blk?.any (F.body[·]!) then none
            else some (exitStmt t)
          let body ← go prog g loops fuel ⟨F.postDom, leave⟩ nextT none none
          let onSkip := if numbered then set (.mov B32 F.exitId (.imm (F.exits.idxOf exitT))) else .skip
          return andThen preHdr (andThen (.ite stay (.doWhile body ⟨F.goOn, false⟩) onSkip) (andThen dispatch after))
        let leave (t : Target) : Option Stmt :=
          if t = .blk k then some (set (.mov .pred F.goOn (.imm true)))
          else if t.blk?.any (F.body[·]!) then none
          else some (exitStmt t)
        let body ← go prog g loops fuel ⟨F.postDom, leave⟩ (.blk k) none (some k)
        return andThen (.doWhile body ⟨F.goOn, false⟩) (andThen dispatch after)
      | _, _ =>
        let body := blockBody prog g k
        match g.term[k]! with
        | .jump t => return andThen body (← go prog g loops fuel R t stop none)
        | .cond c t f =>
          -- both arms run to the immediate post-dominator (none: the arms end the program or the region)
          let join : Option Target := (R.postDom[k]!).bind fun j => if j < g.size then some (.blk j) else none
          let s₁ ← go prog g loops fuel R t join none
          let s₂ ← go prog g loops fuel R f join none
          let after ← match join with
            | some j => go prog g loops fuel R j stop none
            | none => pure .skip
          return andThen body (andThen (.ite c s₁ s₂) after)

/-- The structured program of `prog`, each copy's instructions marked (`relabel`), before `numberCopies`. -/
def translateMarked (prog : Program) : Except String Stmt := do
  let g := cfg prog
  if g.size = 0 then return .skip
  let idom := idoms g.succ g.pred 0
  let top : Region := { postDom := postDominators g (idom[·]!.isSome) (·.blk?.isNone), leave := fun _ => none }
  let mut fresh := firstFreeRegister prog
  let mut loops := #[]
  for h in [0:g.size] do
    let l ← loopAt g idom fresh h
    match l with
    | some (.flagged _) => fresh := fresh + 3
    | some (.singleExit L) => if L.exiting != L.latch then fresh := fresh + 1
    | none => pure ()
    loops := loops.push l
  go prog g loops (16 * g.size + 16) top (.blk 0) none none

/-- The structured program of `prog` and its own instructions: each copy's instruction at its own site past the
program's (`numberCopies`), the `j`-th at `prog.size + j`, the instruction `rotatedSites`' `j`-th; then each instruction
the translation adds at its own site after them (`numberSynthetic`, `own`), those instructions (`Kernel.withRotatedCopies`
appends both). -/
def translateWith (prog : Program) (own : Bool) : Except String (Stmt × Array Nat × Array GInstr) := do
  let (st, copies) := numberCopies prog.size prog.size (← translateMarked prog)
  let (st, synthetic) := numberSynthetic prog.size (prog.size + copies.size) own st
  pure (st, copies, synthetic)

/-- The structured program of `prog` (`translateWith`), the translation's own instructions at sites of their own (`own`)
or at those of the blocks they end. -/
def translateE (prog : Program) (own : Bool := true) : Except String Stmt := do
  pure (← translateWith prog own).1

def translate (prog : Program) : Option Stmt := (translateE prog).toOption

/-- The instructions of the copies (`translateE`'s sites past the program's, in their order): the `j`-th copy's
original site. -/
def rotatedSites (prog : Program) : List Nat :=
  match translateWith prog true with
  | .ok (_, copies, _) => copies.toList
  | .error _ => []

/-- The instructions the translation adds (`translateE`'s sites after the copies', in their order). -/
def syntheticInstrs (prog : Program) : List GInstr :=
  match translateWith prog true with
  | .ok (_, _, synthetic) => synthetic.toList
  | .error _ => []

end Frontend.Translate
