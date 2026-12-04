module

public import PtxSem.Symbolic.SymTerm
public import PtxSem.Symbolic.Simplify.Bits

public section

/-! Symbolic registers: a term per register, and one instruction's effect on them. Integer and
predicate instructions on values of the launch give its terms; float instructions give data terms,
and a memory read the variable of what it gets (`Var.memRead`). Timing and what is not modelled
(warp exchanges of data, tensor cores) leave `unknown` in the registers it writes. A guarded
instruction writes `selp g new old`. -/

namespace PtxSem.Symbolic
open PtxSem.Semantics



def tyCode : Ty → Nat
  | .pred => 0 | .bits .w8 => 1 | .bits .w16 => 2 | .bits .w32 => 3 | .bits .w64 => 4 | .bits .w128 => 5

/-- A register, as its class (`tyCode`) and index. -/
abbrev RegKey := Nat × Nat

/-- A term per register; a register never written holds its value before any write (`Var.initReg`).
`base`: the thread's CTA's shared address (`Thread.sharedBase`), what a shared symbol's address is past
(`SymRegs.atLaunch`). -/
structure SymRegs where
  map : Std.HashMap RegKey SymTerm := {}
  base : SymTerm := .const 0

instance : Inhabited SymRegs := ⟨{}⟩

namespace SymRegs

def get (r : SymRegs) (τ : Ty) (i : Nat) : SymTerm := r.map.getD (tyCode τ, i) (.var (.initReg (tyCode τ) i))
def set (r : SymRegs) (τ : Ty) (i : Nat) (v : SymTerm) : SymRegs := { r with map := r.map.insert (tyCode τ, i) v }

/-- A shared symbol's address, `off` past the thread's CTA's shared address (`base`), in `w` bits. -/
def sharedAddr (r : SymRegs) (w : Width) (off : Int) : SymTerm :=
  if let .const b := r.base then .const ((b + off) % 2 ^ w.bits)
  else SymTerm.mk2 (.ibin .add ⟨.b, w⟩) r.base (.const (off % 2 ^ w.bits))

def opnd (r : SymRegs) : {τ : Ty} → Operand τ → SymTerm
  | τ, .reg x => r.get τ x.idx
  | .pred, .imm b => .const (if b then 1 else 0)
  | .bits w, .imm z => .const (z % 2 ^ w.bits)
  | .pred, .shared _ => .unknown
  | .bits w, .shared off => r.sharedAddr w off

def addr (r : SymRegs) : {τ : Ty} → Address τ → SymTerm
  | .bits w, .reg x off =>
    if off = 0 then r.get (.bits w) x.idx else SymTerm.mk2 (.ibin .add ⟨.b, w⟩) (r.get (.bits w) x.idx) (.const off)
  | .bits w, .imm a => .const (a % 2 ^ w.bits)
  | .bits w, .wide x off =>
    let a := if off = 0 then r.get (.bits .w64) x.idx else SymTerm.mk2 (.ibin .add ⟨.b, .w64⟩) (r.get (.bits .w64) x.idx) (.const off)
    SymTerm.mk1 (.cvt false .w64 false w w) a
  | .bits w, .shared off => r.sharedAddr w off
  | .pred, _ => .unknown

/-- A guard as a 0/1 term. -/
def guard (r : SymRegs) (g : Guard) : SymTerm :=
  let p := r.get .pred g.pred.idx
  if g.neg then SymTerm.mk1 .pnot p else p

/-- Where `c` holds, `a`'s registers; elsewhere `b`'s. -/
def merge (c : SymTerm) (a b : SymRegs) : SymRegs :=
  let keys := (a.map.toList.map (·.1)) ++ (b.map.toList.map (·.1))
  { a with map := keys.foldl (init := {}) fun m k =>
    m.insert k (SymTerm.mk3 .selp c (a.map.getD k (.var (.initReg k.1 k.2))) (b.map.getD k (.var (.initReg k.1 k.2)))) }

variable {𝕜 : Type}

/-- The thread's rank in its cluster as a term of its index (`Launch.rankOf`): `tid / ntid` in a
cluster of more than one CTA, else 0. -/
def rankTerm (L : Launch 𝕜) : SymTerm :=
  if L.clustered then SymTerm.mk2 (.ibin .div ⟨.u, .w32⟩) (.var .tid) (.const L.ctaThreads) else .const 0

/-- The thread's index in its CTA as a term (`Launch.localTid`): `tid % ntid` in a cluster of more than
one CTA, else `tid`. -/
def localTidTerm (L : Launch 𝕜) : SymTerm :=
  if L.clustered then SymTerm.mk2 (.ibin .rem ⟨.u, .w32⟩) (.var .tid) (.const L.ctaThreads) else .var .tid

/-- The thread's CTA's shared address as a term of its index (`Launch.sharedBase`): `rank · 2^24` in a
cluster of more than one CTA, else 0. -/
def sharedBaseTerm (L : Launch 𝕜) : SymTerm :=
  if L.clustered then SymTerm.mk2 (.ibin .mulLo ⟨.u, .w32⟩) (rankTerm L) (.const (2 ^ 24)) else .const 0

/-- The registers at launch: none written yet, the CTA's shared address `sharedBaseTerm`. -/
def atLaunch (L : Launch 𝕜) : SymRegs := { base := sharedBaseTerm L }

/-- The first index along one axis of a cluster's CTAs, `v` the variable of the cluster's first CTA's:
a multiple of the cluster's extent `c` along it (`Launch.cta`), as the term shows it, `(v / c) · c` where
`c > 1` (its low bits a mask or a remainder by a power of two reads, `Simplify.Bits`: a CTA's rank by its
index's parity). -/
def clusterBaseTerm (v : SymTerm) (c : Nat) : SymTerm :=
  if c ≤ 1 then v
  else SymTerm.mk2 (.ibin .mulLo ⟨.u, .w32⟩) (SymTerm.mk2 (.ibin .div ⟨.u, .w32⟩) v (.const c)) (.const c)

/-- `mapa a, r` as a term (`Launch.mapa`): `a`'s offset in its CTA's shared memory at rank `r`,
`r · 2^24 + a % 2^24`; in a cluster of one CTA, `a` (a rank other than 0 is UB). -/
def mapaTerm (L : Launch 𝕜) (a r : SymTerm) : SymTerm :=
  if L.clustered then
    let u32 : ITy := ⟨.u, .w32⟩
    SymTerm.mk2 (.ibin .add u32) (SymTerm.mk2 (.ibin .mulLo u32) r (.const (2 ^ 24)))
      (SymTerm.mk2 (.ibin .rem u32) a (.const (2 ^ 24)))
  else a

/-- Special register `s` as a term in the thread's index (`Var.tid`, x fastest), as `Launch.sreg` gives
it: with the CTA's shape `X × Y × Z`, `tid.x = tid % X`, `tid.y = tid / X % Y`, `tid.z = tid / (X Y)`
and the extents constants; without it (a one-dimensional CTA of unknown size), `tid.x = tid`, `tid.y
= tid.z = 0` and the extents variables; `laneid = tid % 32`. The CTA's and the grid's indices and
extents are variables. In a cluster of more than one CTA, the thread's index in its CTA is `tid % ntid`
(`localTidTerm`), its CTA's rank `tid / ntid` (`rankTerm`); `ctaid` the cluster's first CTA's plus the
rank's place in the cluster (the first CTA's a multiple of the cluster's extent, `clusterBaseTerm`), the
cluster's index `ctaid / cluster` and the extents in clusters (`nctaid / cluster`). -/
def sregTerm (L : Launch 𝕜) (s : SReg) : SymTerm :=
  let u32 : ITy := ⟨.u, .w32⟩
  let tid : SymTerm := localTidTerm L
  let byRank (f : Dim3 → Nat) (scale : Dim3 → Nat) : SymTerm :=
    -- the rank's place in the cluster along one axis: `rank / scale % extent`
    SymTerm.mk2 (.ibin .rem u32) (SymTerm.mk2 (.ibin .div u32) (rankTerm L) (.const (scale L.cluster))) (.const (f L.cluster))
  match s, L.ntid with
  | .tidX, some d => if d.y * d.z = 1 then tid else SymTerm.mk2 (.ibin .rem u32) tid (.const d.x)
  | .tidY, some d => if d.y = 1 then .const 0 else SymTerm.mk2 (.ibin .rem u32) (SymTerm.mk2 (.ibin .div u32) tid (.const d.x)) (.const d.y)
  | .tidZ, some d => if d.z = 1 then .const 0 else SymTerm.mk2 (.ibin .div u32) tid (.const (d.x * d.y))
  | .ntidX, some d => .const d.x
  | .ntidY, some d => .const d.y
  | .ntidZ, some d => .const d.z
  | .tidX, none => tid
  | .tidY, none | .tidZ, none => .const 0
  | .laneid, _ => SymTerm.mk2 (.ibin .rem u32) tid (.const 32)
  | .clusterCtarank, _ => rankTerm L
  | .clusterCtaidX, _ => if L.clustered then byRank (·.x) (fun _ => 1) else .const 0
  | .clusterCtaidY, _ => if L.clustered then byRank (·.y) (·.x) else .const 0
  | .clusterCtaidZ, _ => if L.clustered then byRank (·.z) (fun c => c.x * c.y) else .const 0
  | .clusterNctarank, _ => .const L.cluster.size
  | .clusterNctaidX, _ => .const L.cluster.x
  | .clusterNctaidY, _ => .const L.cluster.y
  | .clusterNctaidZ, _ => .const L.cluster.z
  | .ctaidX, _ => if L.clustered then
      SymTerm.mk2 (.ibin .add u32) (clusterBaseTerm (.var (.sreg .ctaidX)) L.cluster.x) (byRank (·.x) (fun _ => 1))
    else .var (.sreg .ctaidX)
  | .ctaidY, _ => if L.clustered then
      SymTerm.mk2 (.ibin .add u32) (clusterBaseTerm (.var (.sreg .ctaidY)) L.cluster.y) (byRank (·.y) (·.x))
    else .var (.sreg .ctaidY)
  | .ctaidZ, _ => if L.clustered then
      SymTerm.mk2 (.ibin .add u32) (clusterBaseTerm (.var (.sreg .ctaidZ)) L.cluster.z) (byRank (·.z) (fun c => c.x * c.y))
    else .var (.sreg .ctaidZ)
  | .clusteridX, _ => SymTerm.mk2 (.ibin .div u32) (.var (.sreg .ctaidX)) (.const L.cluster.x)
  | .clusteridY, _ => SymTerm.mk2 (.ibin .div u32) (.var (.sreg .ctaidY)) (.const L.cluster.y)
  | .clusteridZ, _ => SymTerm.mk2 (.ibin .div u32) (.var (.sreg .ctaidZ)) (.const L.cluster.z)
  | .nclusteridX, _ => SymTerm.mk2 (.ibin .div u32) (.var (.sreg .nctaidX)) (.const L.cluster.x)
  | .nclusteridY, _ => SymTerm.mk2 (.ibin .div u32) (.var (.sreg .nctaidY)) (.const L.cluster.y)
  | .nclusteridZ, _ => SymTerm.mk2 (.ibin .div u32) (.var (.sreg .nctaidZ)) (.const L.cluster.z)
  | s, _ => .var (.sreg s)

/-- What a load from parameter space reads (its `part`-th element, of type `t`, in a `w`-bit
register) at address `a`: the parameter there where `a` is a known offset, read as the load's type
(sign- or zero-extended to the register), else unknown. -/
def paramValue (t : ITy) (w : Width) (a : SymTerm) (part : Nat) : SymTerm :=
  match a with
  | .const p =>
    let x := SymTerm.var (.param (p.toNat + part * t.width.bytes) t.width)
    if w = t.width then x else SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w) x
  | _ => .unknown

/-- The shared window's base (`Launch.sharedWindow`): its high 32 bits' variable shifted into place. -/
def sharedWindowTerm : SymTerm := SymTerm.mk2 (.shl ⟨.b, .w64⟩) (.var .sharedWindowHigh) (.const 32)

/-- A generic access of `n` bytes at `a` is the parameters' (`Launch.spaceAt`): `a` a constant at
which a parameter block of `paramBytes` holds the access. -/
def genericParam (paramBytes : Nat) (a : SymTerm) (n : Nat) : Bool :=
  match a with
  | .const p => decide (0 ≤ p ∧ p.toNat + n ≤ paramBytes)
  | _ => false

/-- Whether address `a` is the same in every thread and iteration: no thread index, iteration, data,
timing or value only a warp agrees on in it. -/
def uniformAddress (a : SymTerm) : Bool :=
  !(a.dependsOnRun || a.mentions (fun v => v.isWarpOnly || v matches .tid | .iter _ | .iterStart .. | .srcIter _))

/-- What a load from global memory at instruction `site` reads (its `part`-th value, of type `t`, in
a `w`-bit register) at address `a`. A weak load (not `strong`) at an address of no thread, data, timing
or value only a warp agrees on (iterations allowed) reads the cell of memory at launch there
(`Fn1.initCell`): a value of the launch named by its address, the same term in every thread,
instruction and iteration that reads the cell (a vector's `part`-th element at its offset); the location is assumed unwritten while the kernel
runs (the race check's obligations: the views' cells apart from the outputs', an unplaced read's cell
from every write). A strong load (it observes other threads' writes: a semaphore's) at an address the
same in every thread and iteration (`uniformAddress`) a variable of its own, assumed so too; else
what the read gets, as data. -/
def globalLoadValue (site part : Nat) (t : ITy) (w : Width) (a : SymTerm) (strong : Bool := false) : SymTerm :=
  let widen (x : SymTerm) : SymTerm := if w = t.width then x else SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w) x
  -- (a vector load's `part`-th element at its offset from the vector's address `a`)
  let cell := if part = 0 then a else SymTerm.mk2 (.ibin .add ⟨.b, .w64⟩) a (.const (part * t.width.bytes))
  if !strong && !(a.dependsOnRun || a.mentions (fun v => v.isWarpOnly || v matches .tid | .srcIter _)) then
    widen (SymTerm.mk1 (.initCell t.width) cell)
  else if strong && uniformAddress a then widen (.var (.globalLoad site part t.width))
  else .var (.memRead site part)

/-- What a load from shared memory at instruction `site` reads (its `part`-th value, of type `t`, in a
`w`-bit register) at address `a`: a variable of its own where `a` is the same in every thread and
iteration (as `globalLoadValue`), the same value in every thread there by an assumption the analysis
reports (`Var.sharedLoad`), else what the read gets, as data. -/
def sharedLoadValue (site part : Nat) (t : ITy) (w : Width) (a : SymTerm) : SymTerm :=
  if a.dependsOnRun || a.mentions (fun v => v.isWarpOnly || v matches .tid | .iter _ | .iterStart .. | .srcIter _) then
    .var (.memRead site part)
  else if w = t.width then .var (.sharedLoad site part t.width)
  else SymTerm.mk1 (.cvt (t.basic = .s) t.width false w w) (.var (.sharedLoad site part t.width))

/-- What a warp collective at `site` with member mask `m` gives every lane of the mask: a variable
of the warp's where the mask is a constant, else unknown. -/
def warpValueOf (site : Nat) (m : SymTerm) : SymTerm :=
  match m with
  | .const mask => .var (.warpValue site 0 mask.toNat)
  | _ => .unknown

/-- The source lane of `shfl.sync.bfly` with lane mask `b`, the same in every lane, clamped at 31
with no segments: `lane ^ b`, always in range (the ISA's pseudocode). -/
def bflySource (b : SymTerm) : SymTerm := SymTerm.mk2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) b

/-- The source lane of `shfl.sync.up` by a delta `b` the same in every lane (`c` 0: one segment):
`lane - b` from lane `b` on, else the lane itself (the ISA's pseudocode). -/
def upSource (b : SymTerm) : SymTerm :=
  let u : ITy := ⟨.u, .w32⟩
  let lane := SymTerm.mk2 (.ibin .and u) (.var .tid) (.const 31)
  SymTerm.mk3 .selp (SymTerm.mk2 (.setp .ge u) lane b) (SymTerm.mk2 (.ibin .sub u) lane b) lane

/-- The source lane of `shfl.sync.down` by a delta `b` the same in every lane (`c` 31: one
segment): `lane + b` up to lane 31, else the lane itself (the ISA's pseudocode). -/
def downSource (b : SymTerm) : SymTerm :=
  let u : ITy := ⟨.u, .w32⟩
  let lane := SymTerm.mk2 (.ibin .and u) (.var .tid) (.const 31)
  let j := SymTerm.mk2 (.ibin .add u) lane b
  SymTerm.mk3 .selp (SymTerm.mk2 (.setp .le u) j (.const 31)) j lane

/-- Whether the source lane of a shift up (`up`) or down by delta `b` is in range: the predicate
`shfl.sync.up` and `.down` give. -/
def shiftInRange (up : Bool) (b : SymTerm) : SymTerm :=
  let u : ITy := ⟨.u, .w32⟩
  let lane := SymTerm.mk2 (.ibin .and u) (.var .tid) (.const 31)
  if up then SymTerm.mk2 (.setp .ge u) lane b else SymTerm.mk2 (.setp .le u) (SymTerm.mk2 (.ibin .add u) lane b) (.const 31)

/-- The lane `shfl.sync.idx` with source `src` reads, in the thread's warp: `(tid / 32) · 32 + src % 32`. -/
def shflLane (src : SymTerm) : SymTerm :=
  let u : ITy := ⟨.u, .w32⟩
  SymTerm.mk2 (.ibin .add u) (SymTerm.mk2 (.shl u) (SymTerm.mk2 (.shr u) (.var .tid) (.const 5)) (.const 5))
    (SymTerm.mk2 (.ibin .and u) src (.const 31))

/-- The lane `shfl.sync.idx` with source `src` and the constant clamp and segment mask `c` reads, in the thread's warp
(PTX ISA §9.7.8.6's pseudocode: `segmask = c[12:8]`, `minLane = lane & segmask`, `maxLane = minLane | (c[4:0] &
~segmask)`, `j = minLane | (src & ~segmask)`, the lane itself where `j > maxLane`): `shflLane` where `c` is 31 (one
segment, the warp); a segment of `32 - segmask` lanes otherwise (`utils.shuffle_sync`'s `width`, FA4's top-k gather's
row pointers, `c = 6175`: segments of 8). -/
def shflSegLane (src : SymTerm) (c : Nat) : SymTerm :=
  if c == 31 then shflLane src else
  let u : ITy := ⟨.u, .w32⟩
  let (seg, clamp) := ((c >>> 8) &&& 31, c &&& 31)
  let notSeg : Nat := 31 - seg
  let lane := SymTerm.mk2 (.ibin .and u) (.var .tid) (.const 31)
  let minLane := SymTerm.mk2 (.ibin .and u) lane (.const seg)
  let j := SymTerm.mk2 (.ibin .or u) minLane (SymTerm.mk2 (.ibin .and u) src (.const notSeg))
  -- (`j ≤ maxLane` where the clamp covers every bit outside the segment mask: `j`'s bits are `maxLane`'s)
  let src' := if clamp &&& notSeg == notSeg then j else
    let maxLane := SymTerm.mk2 (.ibin .or u) minLane (.const (clamp &&& notSeg))
    SymTerm.mk3 .selp (SymTerm.mk2 (.setp .le u) j maxLane) j lane
  SymTerm.mk2 (.ibin .add u) (SymTerm.mk2 (.shl u) (SymTerm.mk2 (.shr u) (.var .tid) (.const 5)) (.const 5)) src'

/-- `shfl.sync.up` (`up`, `c` 0) or `.down` (`c` 31) in the full warp by a delta the same in every
lane: the source lane's value (`upSource`, `downSource`), data a read as `shfl.sync.idx`'s, a term in
the thread its thread index the source lane's; its predicate whether the source is in range. -/
def shiftShfl (r : SymRegs) (up : Bool) (site : Nat) (d : Reg B32) (p : Option (Reg .pred))
    (a b c m : Operand B32) : SymRegs :=
  let (x, delta) := (r.opnd a, r.opnd b)
  let r := match p with | some q => r.set .pred q.idx (shiftInRange up delta) | none => r
  if r.opnd c == .const (if up then 0 else 31) && r.opnd m == .const (2 ^ 32 - 1) && (delta matches .const _) && x != .unknown then
    if x.dependsOnRun then r.set B32 d.idx (.var (.memRead site 0))
    else
      let lane := shflLane (if up then upSource delta else downSource delta)
      r.set B32 d.idx (x.replace fun v => if v = .tid then some lane else none)
  else r.set B32 d.idx .unknown

/-- The first thread of the thread's warp: `(tid / 32) · 32`. -/
def warpBase : SymTerm :=
  let u : ITy := ⟨.u, .w32⟩
  SymTerm.mk2 (.shl u) (SymTerm.mk2 (.shr u) (.var .tid) (.const 5)) (.const 5)

/-- The thread a fold its CTA's threads agree on is carried at (`Fn2.carried`): one for the CTA, `0`,
its value the same in each of them. -/
def ctaBase : SymTerm := .const 0

/-- Lane `i` of the thread's warp, its thread index: `(tid / 32) · 32 + i`. -/
def laneAt (i : Nat) : SymTerm := SymTerm.mk2 (.ibin .add ⟨.u, .w32⟩) warpBase (.const i)

/-- The lanes of member mask `mask`. -/
def lanesOf (mask : Nat) : List Nat := (List.range 32).filter mask.testBit

/-- Whether threads `ts` are whole warps: each thread's warp's 32 lanes among them (a run of them, each
lane running as each other does, its terms each lane's). -/
def wholeWarps (ts : List Nat) : Bool :=
  let counts : Std.HashMap Nat Nat := ts.eraseDups.foldl (init := {}) fun m t => m.insert (t / 32) (m.getD (t / 32) 0 + 1)
  !ts.isEmpty && counts.fold (init := true) fun ok _ n => ok && n == 32

/-- Whether term `x` of the thread reads as a term in any thread of its warp (`atLane`): no value not
modelled, no register's value unknown as a term (at an iteration's start, before its write), no value
only the lanes of a part of the warp agree on, none of a race check's second thread. -/
def laneClosed (x : SymTerm) : Bool :=
  !x.hasUnknown && !x.mentions fun v => match v with
    | .warpValue _ _ m | .warpTrips _ m => m != 2 ^ 32 - 1
    | v => v matches .iterStart .. | .initReg .. | .otherTid | .otherRead .. | .otherInitReg .. | .accessPart | .otherAccessPart
      | .familyInst _

/-- Term `x` of the thread (`laneClosed`) in thread `lane` of its warp, at the same iteration (the lanes
of a collective meet there): its thread index `lane`, each read the read in `lane` (`Fn2.readIn`, at the
iteration a read is called at, `iter 0`, as `Check.Ctx.readCall` calls it). `warpBase` is invariant across
every lane of the warp (`((warpBase + i) >> 5) << 5 = warpBase`), so keeping `warpBase` intact and reusing
unchanged subterm objects prevents exponential blowup when collectives (`redux.sync`, `vote.sync`, `shfl.idx`)
feed back into later collectives across unrolled rounds (e.g. `sm100_bf16_mega_gate` `select_warp_topk`). -/
def atLane (x lane : SymTerm) (laneIdx? : Option SymTerm := none) : SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (SymTerm.Memo SymTerm) SymTerm :=
    if x == warpBase then pure x else
    match x with
    | .app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 5) => pure x
    | .app2 (.ibin .rem ⟨.u, .w32⟩) (.var .tid) (.const 32) =>
      match laneIdx? with | some l => pure l | none => SymTerm.memo x do
        let a' ← go (.var .tid)
        pure (SymTerm.mk2 (.ibin .rem ⟨.u, .w32⟩) a' (.const 32))
    | .app2 (.ibin .and t) (.var .tid) (.const 31) =>
      if t.width == .w32 then
        match laneIdx? with | some l => pure l | none => SymTerm.memo x do
          let a' ← go (.var .tid)
          pure (SymTerm.mk2 (.ibin .and t) a' (.const 31))
      else SymTerm.memo x do
        let a' ← go (.var .tid)
        pure (SymTerm.mk2 (.ibin .and t) a' (.const 31))
    | .var .tid => pure lane
    | .var (.memRead s j) => pure (SymTerm.mk2 (.readIn s j) lane (.var (.iter 0)))
    | .app1 f a => SymTerm.memo x do
      let a' ← go a
      pure (if a'.addr == a.addr then x else SymTerm.mk1 f a')
    | .app2 f a b => SymTerm.memo x do
      let a' ← go a
      let b' ← go b
      pure (if a'.addr == a.addr && b'.addr == b.addr then x else SymTerm.mk2 f a' b')
    | .app3 f a b c => SymTerm.memo x do
      let a' ← go a
      let b' ← go b
      let c' ← go c
      pure (if a'.addr == a.addr && b'.addr == b.addr && c'.addr == c.addr then x else SymTerm.mk3 f a' b' c')
    | _ => pure x

/-- Whether term `x` of the thread is one in every thread of its CTA: no value not modelled, nothing of
the thread's own (its index, its reads, its registers at an iteration's start or before their write),
no warp collective's value (each warp's its own), none of a race check's second thread. -/
def ctaUniform (x : SymTerm) : Bool :=
  !x.hasUnknown && !x.mentions fun v => v.isWarpOnly || v matches .tid | .memRead .. | .iterStart .. | .initReg .. | .otherTid
    | .otherRead .. | .otherInitReg .. | .accessPart | .otherAccessPart | .familyInst _ | .sreg .tidX | .sreg .tidY | .sreg .tidZ
    | .sreg .laneid

/-- Whether term `x` of the thread is one in every lane of its warp: no value not modelled, and of the
thread only its warp's first thread (`warpBase`), values the full warp agrees on and reads in threads of
such terms (`Fn2.readIn`, `Fn2.carried` there); no read's own value (`Var.memRead`), no register's value
at an iteration's start or before its write. -/
def laneUniform (x : SymTerm) : Bool :=
  !x.hasUnknown && !(own x).run' {}
where
  /-- whether variable `v` is a value of the lane's own -/
  ownVar (v : Var) : Bool := match v with
    | .warpValue _ _ m | .warpTrips _ m => m != 2 ^ 32 - 1
    | v => v matches .tid | .memRead .. | .iterStart .. | .initReg .. | .otherTid | .otherRead .. | .otherInitReg ..
      | .accessPart | .otherAccessPart | .familyInst _
  /-- whether a value of the lane's own lies in `x` -/
  own (x : SymTerm) : StateM (SymTerm.Memo Bool) Bool :=
    if x == warpBase then pure false else
    match x with
    | .app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 5) => pure false
    | .var v => pure (ownVar v)
    | .app1 _ a => SymTerm.memo x (own a)
    | .app2 _ a b => SymTerm.memo x do pure ((← own a) || (← own b))
    | .app3 _ a b c => SymTerm.memo x do pure ((← own a) || (← own b) || (← own c))
    | _ => pure false

/-- Whether term `x` evaluates to the same value in every thread of its CTA: no unmodelled `?`, no
thread- or warp-specific variables (`tid`, `isWarpOnly`), and no run-dependent data other than
CTA-uniform carried loop values (`Fn2.carried` at `ctaBase = 0` with a CTA-uniform iteration). -/
def isCtaValue (x : SymTerm) : Bool :=
  !x.mentions (fun v => v.isWarpOnly || v matches .tid) &&
  !(x.anySubterm fun
    | .unknown => some true
    | .var v => some v.isData
    | .app2 (.cutValue _ _) a b =>
      some (a.hasUnknown || a.mentions Var.isData || b.hasUnknown || b.mentions Var.isData)
    | .app2 (.carried _ _ _) th _ =>
      if th == ctaBase then none else some true
    | .app1 (.cvtData ..) _ => none
    | .app1 f _ => if f.isData && !f.ofLaunch then some true else none
    | .app2 f _ _ => if f.isData && !f.ofOperands then some true else none
    | .app3 f _ _ _ => if f.isData then some true else none
    | .const _ => some false)

/-- The thread whose value term `x` is, as an assert's value at it is (`ofThreadOrCta`): the CTA's (`0`) where every
thread of the CTA computes it alike (no thread's index, no value only a warp agrees on, no non-CTA data in it),
the warp's first thread (`warpBase`) where every lane of the warp does (`laneUniform`), else the thread's own (`tid`). -/
def threadBase (x : SymTerm) : SymTerm :=
  if isCtaValue x then .const 0
  else if laneUniform x then warpBase
  else .var .tid

/-- `vote.sync.ballot` of predicate `p` (`laneClosed`) over the lanes of member mask `mask`: bit `i`
whether `p` holds in lane `i` of the thread's warp (`atLane`), a non-member's bit 0 (the ISA's). -/
def ballotOf (p : SymTerm) (mask : Nat) : SymTerm :=
  (lanesOf mask).foldl (init := .const 0) fun acc i =>
    let bit := SymTerm.mk3 .selp (atLane p (laneAt i) (some (.const i))) (.const (2 ^ i)) (.const 0)
    if acc == .const 0 then bit else SymTerm.mk2 (.ibin .add ⟨.u, .w32⟩) acc bit

/-- `redux.sync` `op` of type `t` (an integer's) of `x` (`laneClosed`) over the lanes of member mask
`mask`: the lanes' values (`atLane`) combined in lane order. -/
def reduxOf (op : ReduxOp) (t : ITy) (x : SymTerm) (mask : Nat) : SymTerm :=
  let combine (a b : SymTerm) : SymTerm := match op with
    | .add => SymTerm.mk2 (.ibin .add t) a b
    | .and => SymTerm.mk2 (.ibin .and t) a b
    | .or => SymTerm.mk2 (.ibin .or t) a b
    | .xor => SymTerm.mk2 (.ibin .xor t) a b
    | .min => SymTerm.mk2 (.ibin .min t) a b
    | .max => SymTerm.mk2 (.ibin .max t) a b
  match (lanesOf mask).map fun i => atLane x (laneAt i) (some (.const i)) with
  | [] => .unknown
  | y :: ys => ys.foldl combine y

/-- The address of half `h` of register `k` that the thread gets from `ldmatrix` (`.trans` if `tr`),
`a` the row address the thread gives: row `r` of matrix `k` is at lane `8k + r`'s (the term `a` in
that lane); the lane `l` gets row `l / 4`, column `2 (l % 4) + h` (with `.trans` column `l / 4`, row
`2 (l % 4) + h`), each a 16-bit element. -/
def ldmatrixAddr (tr : Bool) (a : SymTerm) (k h : Nat) : SymTerm :=
  let u : ITy := ⟨.u, .w32⟩
  let add (x y : SymTerm) : SymTerm := SymTerm.mk2 (.ibin .add u) x y
  let quad := SymTerm.mk2 (.shr u) (SymTerm.mk2 (.ibin .and u) (.var .tid) (.const 31)) (.const 2)
  let inQuad := SymTerm.mk2 (.ibin .and u) (.var .tid) (.const 3)
  let pair := add (SymTerm.mk2 (.shl u) inQuad (.const 1)) (.const h)
  let (row, col) := if tr then (pair, quad) else (quad, pair)
  let supplier := add (add warpBase (.const (8 * k))) row
  add (a.replace fun v => if v = .tid then some supplier else none) (SymTerm.mk2 (.shl u) col (.const 1))

/-- Where the `kk`-th product of `mma.sync`'s (`m16n8k16`, f16 or bf16) accumulator `i` takes its
element of A: the lane holding it in the thread's warp, the register and its half
(`MmaShape.aAt`: A's row of the accumulator, column `kk`). -/
def mmaLaneA (i kk : Nat) : SymTerm × Nat × Bool :=
  let u : ITy := ⟨.u, .w32⟩
  let quad := SymTerm.mk2 (.shr u) (SymTerm.mk2 (.ibin .and u) (.var .tid) (.const 31)) (.const 2)
  (SymTerm.mk2 (.ibin .add u) (SymTerm.mk2 (.ibin .add u) warpBase (SymTerm.mk2 (.shl u) quad (.const 2))) (.const (kk % 8 / 2)),
   2 * (kk / 8) + i / 2, kk % 2 == 1)

/-- Where it takes its element of B for an accumulator in column `c` of its pair (a term: a constant,
or an index of the four accumulators, `ReadFamily`), as `mmaLaneB`. -/
def mmaLaneBAt (c : SymTerm) (kk : Nat) : SymTerm × Nat × Bool :=
  let u : ITy := ⟨.u, .w32⟩
  let inQuad := SymTerm.mk2 (.ibin .and u) (.var .tid) (.const 3)
  (SymTerm.mk2 (.ibin .add u) (SymTerm.mk2 (.ibin .add u) warpBase (SymTerm.mk2 (.shl u) inQuad (.const 3)))
     (SymTerm.mk2 (.ibin .add u) (SymTerm.mk2 (.ibin .mulLo u) (.const 4) c) (.const (kk % 8 / 2))),
   kk / 8, kk % 2 == 1)

/-- Where it takes its element of B (`MmaShape.bAt`: row `kk`, B's column of the accumulator). -/
def mmaLaneB (i kk : Nat) : SymTerm × Nat × Bool := mmaLaneBAt (.const (i % 2 : Nat)) kk

/-- The registers an `mbarrier.try_wait` into predicate `p` keeps of what it tested (a ghost pair of `p`, beside it): the
mbarrier's address and the parity; what a branch on `p` later reads of that test, across iterations too (a loop carries
them as any register: CuTe's pipeline `peek`, the next stage tested at an iteration's end, its wait skipped at the
next's start where the test passed). Any other write of `p` drops them. -/
def probeAddrReg (p : Nat) : Nat := 4000000 + p
def probeParityReg (p : Nat) : Nat := 5000000 + p

/-- The probe registers instruction `i` writes (`probeAddrReg`, `probeParityReg`): those of each predicate it writes. -/
def probeGhosts (i : Instr) : List (Ty × Nat) :=
  (i.dsts.filterMap fun (τ, k) => if τ == .pred then some k else none).flatMap fun k =>
    [(.bits .w32, probeAddrReg k), (.bits .w32, probeParityReg k)]

/-- Instruction `i`'s effect, at `site`, on the registers of a thread: the thread index and the
CTA's shape as `sregTerm` gives them, the kernel's parameters, the other special registers and what
loads from global memory read at an address the same in every thread variables (launch `L` also
says which lane `elect` picks). -/
def step (L : Launch 𝕜) (r : SymRegs) (i : Instr) (site : Nat) (lanes : Bool := false) (strong : Bool := false) : SymRegs :=
  match i with
  -- (a lone test: its result timing's, `Var.waitProbe`; what it tested in its probe registers)
  | .mbarTryWaitParity p a q =>
    ((r.set .pred p.idx (.var (.waitProbe site))).set (.bits .w32) (probeAddrReg p.idx) (r.addr a)).set (.bits .w32)
      (probeParityReg p.idx) (r.opnd q)
  | .movSReg d s => r.set B32 d.idx (sregTerm L s)
  | .movSReg64 d s => r.set B64 d.idx (sregTerm L s)
  | .mov τ d s => r.set τ d.idx (r.opnd s)
  | .mapa d a k => r.set B32 d.idx (mapaTerm L (r.opnd a) (r.opnd k))
  | .setp c t d a b => r.set .pred d.idx (SymTerm.mk2 (.setp c t) (r.opnd a) (r.opnd b))
  | .ibin op t d a b => r.set (.bits t.width) d.idx (SymTerm.mk2 (.ibin op t) (r.opnd a) (r.opnd b))
  | .iun op t d a => r.set (.bits t.width) d.idx (SymTerm.mk1 (.iun op t) (r.opnd a))
  | .shl t d a n => r.set (.bits t.width) d.idx (SymTerm.mk2 (.shl t) (r.opnd a) (r.opnd n))
  | .shr t d a n => r.set (.bits t.width) d.idx (SymTerm.mk2 (.shr t) (r.opnd a) (r.opnd n))
  | .bfe t d a p n => r.set (.bits t.width) d.idx (SymTerm.mk3 (.bfe t) (r.opnd a) (r.opnd p) (r.opnd n))
  | .popc t d a => r.set B32 d.idx (SymTerm.mk1 (.popc t) (r.opnd a))
  | .mulWide t d a b => r.set (.bits t.width.dbl) d.idx (SymTerm.mk2 (.mulWide t) (r.opnd a) (r.opnd b))
  | .madLo t d a b c => r.set (.bits t.width) d.idx (SymTerm.mk3 (.madLo t) (r.opnd a) (r.opnd b) (r.opnd c))
  | .madWide t d a b c => r.set (.bits t.width.dbl) d.idx (SymTerm.mk3 (.madWide t) (r.opnd a) (r.opnd b) (r.opnd c))
  | .selp t d a b c => r.set (.bits t.width) d.idx (SymTerm.mk3 .selp (r.opnd c) (r.opnd a) (r.opnd b))
  | .pbin op d a b => r.set .pred d.idx (SymTerm.mk2 (.pbin op) (r.opnd a) (r.opnd b))
  | .pnot d a => r.set .pred d.idx (SymTerm.mk1 .pnot (r.opnd a))
  -- (from a register at least as wide as the source type: PTX allows no narrower one); of data,
  -- with all of its parameters
  | .cvt irnd m (.int sd dt) (.int ss st) dw sw d a =>
    r.set (.bits dw) d.idx <|
      if (r.opnd a).dependsOnRun then SymTerm.mk1 (.cvtData irnd m.recorded (.int sd dt) (.int ss st) dw sw) (r.opnd a)
      else if st.bits ≤ sw.bits then SymTerm.mk1 (.cvt ss st sd dt dw) (r.opnd a) else .unknown
  -- float instructions: data
  | .cvt irnd m dt st dw sw d a => r.set (.bits dw) d.idx (SymTerm.mk1 (.cvtData irnd m.recorded dt st dw sw) (r.opnd a))
  | .fbin op m t d a b => r.set (.bits t.width) d.idx (SymTerm.mk2 (.fbin op m.recorded t) (r.opnd a) (r.opnd b))
  | .ffma m t d a b c => r.set (.bits t.width) d.idx (SymTerm.mk3 (.ffma m.recorded t) (r.opnd a) (r.opnd b) (r.opnd c))
  | .ffmaMix m t s d a b c => r.set (.bits t.width) d.idx (SymTerm.mk3 (.ffmaMix m.recorded t s) (r.opnd a) (r.opnd b) (r.opnd c))
  | .fun1 op m t d a => r.set (.bits t.width) d.idx (SymTerm.mk1 (.fun1 op m.recorded t) (r.opnd a))
  | .fsetp c u _ t p q a b =>
    let lo := SymTerm.mk2 (.fsetp c u t false) (r.opnd a) (r.opnd b)
    let hi := if t.packed then SymTerm.mk2 (.fsetp c u t true) (r.opnd a) (r.opnd b) else SymTerm.mk1 .pnot lo
    let r := r.set .pred p.idx lo
    match q with | some q => r.set .pred q.idx hi | none => r
  | .cvtPack t d a b => r.set B32 d.idx (SymTerm.mk2 (.cvtPack t) (r.opnd a) (r.opnd b))
  | .cvtToF8x2 f d a b => r.set (.bits .w16) d.idx (SymTerm.mk2 (.cvtToF8x2 f) (r.opnd a) (r.opnd b))
  | .cvtFromF8x2 f d a => r.set B32 d.idx (SymTerm.mk1 (.cvtFromF8x2 f) (r.opnd a))
  -- clusterlaunchcontrol.query_cancel: its decodings of the response (`Fn1.clcCanceled`, `clcCtaid`)
  | .clcIsCanceled p h => r.set .pred p.idx (SymTerm.mk1 .clcCanceled (r.opnd h))
  | .clcFirstCtaid dim d h => r.set B32 d.idx (SymTerm.mk1 (.clcCtaid dim) (r.opnd h))
  | .cvtaToGlobal d s | .cvtaParam d s => r.set B64 d.idx (r.opnd s)
  -- the shared window's base added or taken away (`sharedWindowTerm`)
  | .cvtaShared d s => r.set B64 d.idx (SymTerm.mk2 (.ibin .add ⟨.u, .w64⟩) sharedWindowTerm (r.opnd s))
  | .cvtaToShared d s => r.set B64 d.idx (SymTerm.mk2 (.ibin .sub ⟨.u, .w64⟩) (r.opnd s) sharedWindowTerm)
  | .pack p d lo hi => r.set (.bits p.whole) d.idx (SymTerm.mkPack p (r.opnd lo) (r.opnd hi))
  | .prmt d a b c => r.set B32 d.idx (SymTerm.mk3 .prmt (r.opnd a) (r.opnd b) (r.opnd c))
  | .addx2 s d a b => r.set B32 d.idx (SymTerm.mk2 (.addx2 s) (r.opnd a) (r.opnd b))
  | .unpack p lo hi s =>
    let x := r.opnd s
    let r := match lo with | some d => r.set (.bits p.part) d.idx (SymTerm.mk1 (.lo p) x) | none => r
    match hi with | some d => r.set (.bits p.part) d.idx (SymTerm.mk1 (.hi p) x) | none => r
  -- a parameter at a known offset: its variable, read as the load's type; a vector's `j`-th element
  -- the parameter `j` elements on
  | .ld .param t w d a => r.set (.bits w) d.idx (paramValue t w (r.addr a) 0)
  | .ldv .param t w ds a =>
    let A := r.addr a  -- the vector's address, read once
    ds.zipIdx.foldl (fun r (d, j) => r.set (.bits w) d.idx (paramValue t w A j)) r
  -- from global memory: a weak load at an address of the launch the cell of memory at launch there
  -- (`globalLoadValue`)
  | .ld .global t w d a => r.set (.bits w) d.idx (globalLoadValue site 0 t w (r.addr a) strong)
  | .ldv .global t w ds a =>
    let A := r.addr a  -- the vector's address, read once (an element's cell is at its offset from it)
    ds.zipIdx.foldl (fun r (d, j) => r.set (.bits w) d.idx (globalLoadValue site j t w A strong)) r
  -- generic: the parameters' at a constant address their block holds, as from `.param`; else as from
  -- global memory
  | .ld .generic t w d a =>
    let A := r.addr a
    r.set (.bits w) d.idx (if genericParam L.paramBytes A t.width.bytes then paramValue t w A 0 else globalLoadValue site 0 t w A strong)
  | .ldv .generic t w ds a =>
    let A := r.addr a
    if genericParam L.paramBytes A (ds.length * t.width.bytes) then ds.zipIdx.foldl (fun r (d, j) => r.set (.bits w) d.idx (paramValue t w A j)) r
    else ds.zipIdx.foldl (fun r (d, j) => r.set (.bits w) d.idx (globalLoadValue site j t w A strong)) r
  -- an atomic's old values: what its reads get (in an order of the threads' atomics no term follows)
  | .atom _ _ t ds .. => ds.zipIdx.foldl (fun r (d, j) => r.set (.bits t.width) d.idx (.var (.memRead site j))) r
  -- from shared memory: what the read gets; at an address the same in every thread and iteration, a
  -- variable of its own (`sharedLoadValue`)
  | .ld .shared t w d a => r.set (.bits w) d.idx (sharedLoadValue site 0 t w (r.addr a))
  | .ldv .shared t w ds a => ds.zipIdx.foldl (fun r (d, j) => r.set (.bits w) d.idx (sharedLoadValue site j t w (r.addr a))) r
  -- what every lane of a constant member mask gets from a reduction, a vote or a broadcast (from a
  -- lane the same in every thread, across the whole warp): of the full warp, where each lane runs as
  -- the thread does (`lanes`), the lanes' operands combined, each a term in its lane (`atLane`) where the
  -- operand reads as one (`laneClosed`); else the same in each, not from warp to warp (a broadcast of a
  -- term in the thread: that term in the source lane)
  | .redux op abs t d a m => r.set B32 d.idx <| match r.opnd m with
    | .const mask => if lanes && mask = 2 ^ 32 - 1 && !abs && t.basic != .f && laneClosed (r.opnd a) then reduxOf op t (r.opnd a) mask.toNat
      else warpValueOf site (.const mask)
    | m => warpValueOf site m
  | .ballot d p m => r.set B32 d.idx <| match r.opnd m with
    | .const mask => if lanes && mask = 2 ^ 32 - 1 && laneClosed (r.opnd p) then ballotOf (r.opnd p) mask.toNat else warpValueOf site (.const mask)
    | m => warpValueOf site m
  -- (`.all`: every member's predicate holds, `.any`: one's, `.uni`: all or none)
  | .vote mode d p m => r.set .pred d.idx <| match r.opnd m with
    | .const mask =>
      if lanes && mask = 2 ^ 32 - 1 && laneClosed (r.opnd p) then
        let b := ballotOf (r.opnd p) mask.toNat
        let u : ITy := ⟨.u, .w32⟩
        let all := SymTerm.mk2 (.setp .eq u) b (.const mask)
        let any := SymTerm.mk2 (.setp .ne u) b (.const 0)
        match mode with
        | .all => all
        | .any => any
        | .uni => SymTerm.mk2 (.pbin .or) all (SymTerm.mk1 .pnot any)
      else SymTerm.mk2 (.setp .ne ⟨.u, .w32⟩) (warpValueOf site (.const mask)) (.const 0)
    | _ => .unknown
  | .shfl .idx d p a b c m =>
    let (x, src) := (r.opnd a, r.opnd b)
    let r := match p with | some q => r.set .pred q.idx .unknown | none => r
    let perLane (t : SymTerm) : Bool := t.dependsOnRun || t.mentions fun v => v.isWarpOnly || v matches .iterStart ..
    -- the source lane the same in every lane (`laneUniform`), a member of the mask: lane `src`'s `a`, a
    -- term in that lane (`atLane`) where `a` reads as one in the full warp, else exactly where `a` is a
    -- term in the thread (its thread index the source lane's), else the warp's value
    let fromMember : Bool := match src, r.opnd m with
      | .const l, .const mask => mask.toNat.testBit (l.toNat % 32)
      | _, .const mask => mask = 2 ^ 32 - 1
      | _, _ => false
    -- (a constant clamp and segment mask `c`: the source lane `shflSegLane`'s, one segment of the warp at 31; a value
    -- of a lane's own the warp's at 31 (`warpValue`), each segment's otherwise, a read of the thread's own then)
    let cConst : Option Nat := match r.opnd c with | .const k => if 0 ≤ k && k < 2 ^ 13 then some k.toNat else none | _ => none
    let viaLane : Option SymTerm := cConst.bind fun cv =>
      if lanes && r.opnd m == .const (2 ^ 32 - 1) && laneClosed x && laneUniform src then
        let laneIdx? : Option SymTerm :=
          if cv == 31 then some (SymTerm.mk2 (.ibin .and ⟨.u, .w32⟩) src (.const 31)) else none
        some (atLane x (shflSegLane src cv) laneIdx?)
      else if !perLane src && !src.mentions (· == .tid) && fromMember then
        -- (the source lane's value as this thread's term with its thread index the source lane's: where each lane of the
        -- warp computes the term as this thread does (`lanes`: whole warps, or siblings holding the register alike);
        -- else the value the warp's lanes agree on, no lane's term)
        if perLane x || !lanes then some (if cv == 31 then warpValueOf site (r.opnd m) else .var (.memRead site 0))
        else some (x.replace fun v => if v = .tid then some (shflSegLane src cv) else none)
      else none
    match viaLane with
    | some v => r.set B32 d.idx v
    | none =>
      -- data from a lane of the full warp: what that lane offers, a read (`shflLane`), whichever lane its index names (one
      -- the same in every lane or not: a read of the thread's own, in a loop at its iteration, `readIn`). DeepGEMM paged
      -- MQA's KV block `__shfl_sync(kv_block_idx_storage, kv_block_idx_ptr ++)` (`:198`), its lane a loop-carried counter:
      -- `?` before, the KV TMA's coordinates no term, its reads of no view (the race grid's two not checked), 2026-11-19
      if cConst.isSome && r.opnd m == .const (2 ^ 32 - 1) && x.dependsOnRun then
        r.set B32 d.idx (.var (.memRead site 0))
      else r.set B32 d.idx .unknown
  -- a butterfly of data in the full warp, its lane mask the same in every lane: lane `lane ^ b`'s
  -- value, a read as `shfl.sync.idx`'s (a value `unknown` on some paths too, as a register a guarded
  -- load leaves unwritten off its guard: that lane's value there, the guards ruling it out)
  | .shfl .bfly d p a b c m =>
    let (x, mask) := (r.opnd a, r.opnd b)
    let r := match p with | some q => r.set .pred q.idx .unknown | none => r
    if r.opnd c == .const 31 && r.opnd m == .const (2 ^ 32 - 1) && (mask matches .const _) && x.dependsOnRun && x != .unknown then
      r.set B32 d.idx (.var (.memRead site 0))
    -- a value no lane holds its own of but through its index (no data, nothing of the warp alone, no
    -- register at an iteration's start: the thread's index, its cut values): lane `lane ^ b`'s, exactly
    -- (the PTX ISA's `j = lane ^ b`, the lane itself where `j > c`: never for `b` below 32 with `c` 31),
    -- as `shfl.sync.idx` takes a lane's
    else if r.opnd c == .const 31 && r.opnd m == .const (2 ^ 32 - 1) && (match mask with | .const k => decide (0 ≤ k ∧ k < 32) | _ => false) &&
        !x.dependsOnRun && !(x.mentions fun v => v.isWarpOnly || v matches .iterStart ..) then
      r.set B32 d.idx (x.replace fun v => if v = .tid then some (bflySource mask) else none)
    else r.set B32 d.idx .unknown
  -- a shift up (`c` 0) or down (`c` 31) in the full warp by a delta the same in every lane
  | .shfl .up d p a b c m => r.shiftShfl true site d p a b c m
  | .shfl .down d p a b c m => r.shiftShfl false site d p a b c m
  -- each register of `ldmatrix`: two 16-bit reads, of the rows other lanes give (`ldmatrixAddr`)
  | .ldmatrix _ ds _ =>
    ds.zipIdx.foldl (fun r (d, k) => r.set B32 d.idx
      (SymTerm.mkPack .b32 (.var (.memRead site (2 * k))) (.var (.memRead site (2 * k + 1))))) r
  -- `mma.sync` (`m16n8k16`, f16 or bf16): each accumulator its C plus the warp's dot product there,
  -- a read of the site (its definition from the lanes' fragments: `mmaLaneA`, `mmaLaneB`)
  -- (f16 accumulators: their values not followed yet, any value)
  | .mmaSync .m16n8k16 ty d _ _ c f16Acc =>
    if !f16Acc && (ty == .bf16 || ty == .f16) then
      (d.zip c).zipIdx.foldl (fun acc ((dr, cr), j) => acc.set B32 dr.idx
        (SymTerm.mk2 .mmaAcc (r.get B32 cr.idx) (.var (.memRead site j)))) r
    else (i.dsts).foldl (fun r (τ, k) => r.set τ k .unknown) r
  -- `wgmma` (f32 accumulators, float multiplicands): each accumulator the tensor core's accumulation
  -- (`mmaAcc`, as `mma.sync`'s: its result rounded to f32) of its D where scale-d holds, else 0, and the
  -- warpgroup's dot product there, a read of the site (its definition from the multiplicands' shared
  -- memory, where the descriptors put them)
  | .wgmma _ ty d _ _ sd _ _ _ _ =>
    if ty.d == .f32 && !(ty.a matches .s8 | .u8) then
      d.zipIdx.foldl (fun acc (dr, j) =>
        let dot : SymTerm := .var (.memRead site j)
        let summed := SymTerm.mk2 .mmaAcc (r.get B32 dr.idx) dot
        let fresh := SymTerm.mk2 .mmaAcc (.const 0) dot
        acc.set B32 dr.idx (match r.opnd sd with
          | .const 0 => fresh
          | .const _ => summed
          | s => SymTerm.mk3 .selp s summed fresh)) r
    else (i.dsts).foldl (fun r (τ, k) => r.set τ k .unknown) r
  -- `tcgen05.ld`: each destination register a 32-bit read of tensor memory
  | .tcLd _ ds _ _ =>
    ds.zipIdx.foldl (fun acc (d, j) => acc.set B32 d.idx (.var (.memRead site j))) r
  -- the launch fixes which lane a member mask elects
  | .elect d p m =>
    match r.opnd m with
    | .const mask =>
      let leader := L.elect mask.toNat
      let lane := SymTerm.mk2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 31)
      let r := r.set .pred p.idx (SymTerm.mk2 (.setp .eq ⟨.u, .w32⟩) lane (.const leader))
      match d with | some x => r.set B32 x.idx (.const leader) | none => r
    | _ => (i.dsts).foldl (fun r (τ, k) => r.set τ k .unknown) r
  | i => (i.dsts).foldl (fun r (τ, k) => r.set τ k .unknown) r

/-- `step`, and the probe registers of each predicate it writes other than a `try_wait`'s dropped (`probeGhosts`). -/
def stepProbes (L : Launch 𝕜) (r : SymRegs) (i : Instr) (site : Nat) (lanes : Bool := false) (strong : Bool := false) :
    SymRegs :=
  let r' := r.step L i site lanes strong
  if i matches .mbarTryWaitParity .. then r' else
  (probeGhosts i).foldl (fun acc (τ, k) => if r.map.contains (tyCode τ, k) then acc.set τ k .unknown else acc) r'

/-- A guarded instruction: its results where the guard holds, the old values elsewhere (its probe registers too,
`probeGhosts`). -/
def stepGuarded (L : Launch 𝕜) (r : SymRegs) (g : SymTerm) (i : Instr) (site : Nat) (lanes : Bool := false)
    (strong : Bool := false) : SymRegs :=
  let r' := r.stepProbes L i site lanes strong
  let ghosts := (probeGhosts i).filter fun (τ, k) => r'.map.contains (tyCode τ, k) || r.map.contains (tyCode τ, k)
  (i.dsts ++ ghosts).foldl (fun acc (τ, k) => acc.set τ k (SymTerm.mk3 .selp g (r'.get τ k) (r.get τ k))) r

end SymRegs

/-- `x` in thread `t`: the thread index replaced. -/
def inThread (x : SymTerm) (t : Nat) : SymTerm := x.replace fun v => if v = .tid then some (.const t) else none

/-- Single-pass bottom-up DAG summary for `byValue` / `decidedAtThreads` (bitmask in low byte,
`lowZeroBits` in high byte):
- bit 0 (`1`): `dependsOnRun`
- bit 1 (`2`): `hasLowBitsPattern` (`(a + b) & (2^j - 1)` or `(a + b) % 2^j`)
- bit 2 (`4`): `needLowBits` (`lowBitsRead` may drop a data operand or simplify a non-data choice/pred guard)
- bit 3 (`8`): `hasPureGuard` (a `selp` with non-data condition or `pbin` with a non-data operand)
- bit 4 (`16`): `mentions .tid` -/
private def byValueInfo (x : SymTerm) : UInt8 :=
  let r : UInt16 := (go x).run' {}
  (r &&& 0xFF).toUInt8
where
  pack (f : UInt8) (z : Nat) : UInt16 := f.toUInt16 ||| ((min 64 z).toUInt16 <<< 8)
  fl (v : UInt16) : UInt8 := (v &&& 0xFF).toUInt8
  lz (v : UInt16) : Nat := (v >>> 8).toNat
  go (x : SymTerm) : StateM (SymTerm.Memo UInt16) UInt16 := match x with
    | .unknown => pure (pack 1 0)
    | .const c =>
      let n := (c % 2 ^ 64).toNat
      let z := if n == 0 then 64 else (List.range 64).find? (fun k => n.testBit k) |>.getD 64
      pure (pack 0 z)
    | .var v =>
      let b0 : UInt8 := if v.isData then 1 else 0
      let b4 : UInt8 := if v == .tid then 16 else 0
      pure (pack (b0 ||| b4) 0)
    | .app1 f a => SymTerm.memo x do
      let ra ← go a
      let (ia, za) := (fl ra, lz ra)
      let dep : UInt8 := if (f.isData && !f.ofLaunch) || (ia &&& 1) != 0 then 1 else 0
      let z := match f with
        | .cvt _ st _ dt dw => if min st.bits (min dt.bits dw.bits) ≤ za then 64 else za
        | .lo p => if p.part.bits ≤ za then 64 else za
        | .hi p => let h := p.part.bits; if 2 * h ≤ za then 64 else if h < za then za - h else 0
        | _ => 0
      pure (pack ((ia &&& 30) ||| dep) z)
    | .app2 (.cutValue _ _) a b => SymTerm.memo x do
      let ra ← go a
      let rb ← go b
      let (ia, ib) := (fl ra, fl rb)
      let dep : UInt8 :=
        if a.hasUnknown || a.mentions Var.isData || b.hasUnknown || b.mentions Var.isData then 1 else 0
      pure (pack (((ia ||| ib) &&& 30) ||| dep) 0)
    | .app2 f a b => SymTerm.memo x do
      let ra ← go a
      let rb ← go b
      let (ia, za) := (fl ra, lz ra)
      let (ib, zb) := (fl rb, lz rb)
      let depA := (ia &&& 1) != 0
      let depB := (ib &&& 1) != 0
      let dep : UInt8 := if (f.isData && !f.ofOperands) || depA || depB then 1 else 0
      let mut flags : UInt8 := ((ia ||| ib) &&& 30) ||| dep
      match f with
      | .pbin _ =>
        if !depA || !depB then flags := flags ||| 8
        if (!depA && (ia &&& 2) != 0) || (!depB && (ib &&& 2) != 0) then flags := flags ||| 4
      | .ibin op t =>
        if let .const m := b then
          if let some j := Simplify.Bits.lowBitsRead? op t m then
            if j ≤ t.width.bits then
              match a with
              | .app2 (.ibin .add t') x1 x2 =>
                flags := flags ||| 2
                if j ≤ t'.width.bits then
                  let r1 ← match (← get)[x1.addr]? with | some (_, v) => pure v | none => go x1
                  let r2 ← match (← get)[x2.addr]? with | some (_, v) => pure v | none => go x2
                  if ((fl r1 &&& 1) != 0 && j ≤ lz r1) || ((fl r2 &&& 1) != 0 && j ≤ lz r2) then
                    flags := flags ||| 4
              | _ =>
                if 0 < j && depA && j ≤ za then flags := flags ||| 4
      | _ => pure ()
      let z := match f, b with
        | .ibin .mulLo _, _ | .mulWide _, _ => min 64 (za + zb)
        | .shl t, .const s => min t.width.bits (za + s.toNat)
        | .shr t, .const s =>
          let z0 := if t.basic == .s && za < 64 then min za t.width.bits else za
          if 64 ≤ z0 then 64 else if s.toNat < z0 then z0 - s.toNat else 0
        | .ibin .add _, _ | .ibin .sub _, _ | .ibin .or _, _ | .ibin .xor _, _ => min za zb
        | .ibin .and _, _ => max za zb
        | .pack p, _ => let h := p.part.bits; if za < h then za else if h ≤ zb then 64 else h + zb
        | _, _ => 0
      pure (pack flags z)
    | .app3 f a b c => SymTerm.memo x do
      let ra ← go a
      let rb ← go b
      let rc ← go c
      let (ia, ib, ic) := (fl ra, fl rb, fl rc)
      let depA := (ia &&& 1) != 0
      let dep : UInt8 := if f.isData || depA || (ib &&& 1) != 0 || (ic &&& 1) != 0 then 1 else 0
      let mut flags : UInt8 := ((ia ||| ib ||| ic) &&& 30) ||| dep
      if f == .selp then
        if !depA then flags := flags ||| 8
        if !depA && (ia &&& 2) != 0 then flags := flags ||| 4
      let z := if f == .selp then min (lz rb) (lz rc) else 0
      pure (pack flags z)

/-- `x` with its low-bits reads simplified (`Simplify.Bits`), where it has one of a sum: what the threads' values
of it are read from (a cluster's CTA's rank by its index's parity, `(ctaid / 2) · 2 + r` read `& 1`, the rank's
`r & 1`, one constant at each thread). -/
def lowBitsRead (x : SymTerm) : SymTerm :=
  if (byValueInfo x &&& 2) != 0 then x.simplifyByRules Simplify.Bits.bitRules {} else x

private def byValueWith (info : UInt8) (x : SymTerm) (ts : List Nat) (lanes : Bool := false) :
    Option (List (SymTerm × List Nat)) := do
  let dep0 := (info &&& 1) != 0
  let hasLB0 := (info &&& 2) != 0
  let needLB0 := (info &&& 4) != 0
  let hasPureGuard0 := (info &&& 8) != 0
  let agreed0 := lanes && dep0 && SymRegs.laneUniform x
  if dep0 && !agreed0 && !hasPureGuard0 && !needLB0 then none
  let x := if hasLB0 && (!dep0 || agreed0 || needLB0) then x.simplifyByRules Simplify.Bits.bitRules {} else x
  let agreed := if !dep0 then false else if !needLB0 then agreed0 else lanes && x.dependsOnRun && SymRegs.laneUniform x
  let vs ← ts.mapM fun t =>
    let v := inThread x t
    if (v.dependsOnRun && !agreed) || v.mentions (· matches .iterStart ..) then none
    else some (t, v, if v.mentions Var.isWarpOnly || agreed then t / 32 else 0)
  let classes := vs.foldl (init := []) fun acc (t, v, w) =>
    if acc.any (·.1 == (v, w)) then acc.map fun (u, us) => if u == (v, w) then (u, us ++ [t]) else (u, us)
    else acc ++ [((v, w), [t])]
  pure (classes.map fun ((v, _), us) => (v, us))

/-- The threads `ts` by the value of `x` in each (a term in the iterations at most; its low-bits reads
simplified first, `lowBitsRead`), in order of first appearance; `none` if it depends on data or timing in
one of them, but, with `lanes`, data the lanes of each warp agree on (`SymRegs.laneUniform`: a collective's
result of the full warp). A value only the lanes of a warp agree on (`Var.isWarpOnly`, such data) is no two
warps' in common. -/
def byValue (x : SymTerm) (ts : List Nat) (lanes : Bool := false) : Option (List (SymTerm × List Nat)) :=
  byValueWith (byValueInfo x) x ts lanes

/-- Predicate `c` where it is one constant at every thread of `ts` (`byValue`): `1` or `0`, as a branch
on it is decided (`PathRun.split`: `1` true, another constant false); else `c` as it is. -/
def SymRegs.decidedAtThreads (ts : List Nat) (c : SymTerm) : SymTerm :=
  if c matches .const _ then c else
  let info := byValueInfo c
  if (info &&& 16) == 0 then c
  else if (info &&& 1) != 0 && (info &&& 12) == 0 then c
  else match byValueWith info c ts with
  | some [(.const 1, _)] => .const 1
  | some [(.const _, _)] => .const 0
  | _ => c

/-- Instruction `i` with its choice (`selp`) whose condition is one constant at every thread of `ts`
(`decidedAtThreads`) a `mov` of the side it takes. -/
def SymRegs.decidedChoice (r : SymRegs) (ts : List Nat) : Instr → Instr
  | i@(.selp t d a b p) => match SymRegs.decidedAtThreads ts (r.opnd p) with
    | .const 1 => .mov (.bits t.width) d a
    | .const 0 => .mov (.bits t.width) d b
    | _ => i
  | i => i



end PtxSem.Symbolic
