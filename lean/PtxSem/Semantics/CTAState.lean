module

public import PtxSem.Semantics.ThreadState
public import PtxSem.Semantics.MBar
public import PtxSem.Semantics.Tma

@[expose] public section

/-! What a CTA's threads share: global and shared memory, mbarriers, in-flight asynchronous
operations, the barriers' rounds. -/

namespace PtxSem.Semantics

/-- What a `wgmma.mma_async` instruction asks for: shape, types, accumulators (`.b32` registers by
index), negations and transposes. -/
structure WgSpec where
  shape  : WgShape
  ty     : WgTypes
  d      : List Nat
  negA   : Bool
  negB   : Bool
  transA : Bool
  transB : Bool
  /-- A's registers (`.b32`, by index) in each thread of the warpgroup; none: A in shared memory -/
  aRegs  : List Nat := []
  deriving Repr, DecidableEq

/-- One warp's quarter of a wgmma: the warp (its index in the CTA), its descriptors and scale-d, its
wgmma-group (`none` until committed). -/
structure WgPart where
  warp   : Nat
  aDesc  : Nat
  bDesc  : Nat
  scaleD : Bool
  group  : Option Nat
  deriving Repr, DecidableEq

/-- An issued, not yet completed asynchronous operation (performed by an async agent, e.g. TMA). Its
shared-memory addresses are cells of the cluster's shared memory (`Launch.sharedCell`), its tensor
memory its CTA's (`rank`). -/
inductive AsyncOp where
  /-- copy `size` bytes from global `src` to shared `dst`, then complete-tx on mbarrier `mbar` -/
  | bulkCopy (src dst size mbar : Addr)
  /-- TMA load of the box of `m` at coordinates `xs` into shared `dst`, then complete-tx on `mbar`
  (with `gather4`: 4 rows at `[col, r0, r1, r2, r3]`) -/
  | tensorLoad (m : TensorMap) (xs : List Int) (dst mbar : Addr) (gather4 : Bool := false)
  /-- TMA store of the box of `m` at `xs` from shared `src` (with `add`, each element added to the
  global one), issued by thread `tid`; `group` is its bulk async-group (`none` until committed) -/
  | tensorStore (m : TensorMap) (xs : List Int) (src : Addr) (add : Bool) (tid : Nat) (group : Option Nat)
  /-- cp.reduce.async.bulk: each `t` element of the `size` bytes at global `dst` reduced by `op` with the
  one at shared `src`; issued by thread `tid`, `group` its bulk async-group (`none` until committed) -/
  | bulkReduce (op : AtomOp) (t : ITy) (dst src size tid : Nat) (group : Option Nat)
  /-- cp.async.bulk (shared::cta to global): copy the `size` bytes at shared `src` to global `dst`;
  issued by thread `tid`, `group` its bulk async-group (`none` until committed) -/
  | bulkStore (dst src size tid : Nat) (group : Option Nat)
  /-- cp.async: copy `srcSize` bytes from global `src` to shared `dst`, zeros up to `size`; issued
  by thread `tid`, `group` its cp.async-group (`none` until committed) -/
  | asyncCopy (src dst size srcSize tid : Nat) (group : Option Nat)
  /-- the `k`-th wgmma of warpgroup `wg` (threads `128 wg …`), with the quarters its warps issued -/
  | wgmma (wg k : Nat) (spec : WgSpec) (parts : List WgPart)
  /-- tcgen05.mma of thread `tid`: D at tensor-memory address `d`; A at `a`, a tensor-memory address
  if `aTmem`, else a descriptor; B's descriptor; the instruction descriptor; enable-input-d -/
  | tcMma (tid : Nat) (kind : TcKind) (d a : Nat) (aTmem : Bool) (bDesc idesc : Nat) (enableD : Bool)
      (disable : Nat) (pair : Bool) (rank : Nat) (scales : Option (Nat × Nat)) (ws : Bool)
  /-- tcgen05.cp of thread `tid`: the matrix shared-memory descriptor `desc` describes, in the CTA of rank
  `rank`, to tensor-memory address `taddr` (§9.7.18.9.2) -/
  | tcCp (tid : Nat) (shape : TcCpShape) (taddr desc rank : Nat)
  /-- cp.async.mbarrier.arrive of thread `tid`: an arrive-on the mbarrier at `mbar` once the thread's
  earlier cp.async are performed -/
  | cpAsyncArrive (tid mbar : Nat)
  /-- tcgen05.commit of thread `tid`: an arrive-on (count 1) on each mbarrier at `mbars`, once the
  thread's earlier tcgen05.mma are performed -/
  | tcCommit (tid : Nat) (mbars : List Nat)
  /-- tcgen05.ld of warp `warp` (of the cluster) of the CTA of rank `rank`: its lanes' registers `d`
  from tensor-memory address `taddr` -/
  | tcLd (warp : Nat) (shape : TcShape) (taddr split : Nat) (d : List Nat) (rank : Nat)
  /-- tcgen05.st of warp `warp` (of the cluster) of the CTA of rank `rank`: its lanes' registers `s`
  to tensor-memory address `taddr` -/
  | tcSt (warp : Nat) (shape : TcShape) (taddr split : Nat) (s : List Nat) (rank : Nat)
  /-- cp.async.bulk.shared::cluster.shared::cta: copy `size` bytes of shared memory from `src` to
  `dst` (another CTA's), then complete-tx on the mbarrier at `mbar` -/
  | smemCopy (src dst size mbar : Addr)
  /-- clusterlaunchcontrol.try_cancel of the CTA of rank `rank` (§9.7.15.18): a request to cancel the
  launch of a cluster not yet running, its response to the shared-memory cell of each `(dst, mbar)` of
  `targets` (the CTA's own, or with `multicast` each CTA's of the cluster), then complete-tx(16) on its
  mbarrier. Not the CTA's to perform: which clusters have not started is the grid's (`GridStep.clc`) -/
  | clcCancel (rank : Nat) (targets : List (Addr × Addr)) (multicast : Bool)
  deriving Repr, DecidableEq

/-- Instruction `i` of thread `tid` reads a register that a tcgen05.ld of its warp still in flight will
write: it waits for it (the ISA keeps true register dependencies, §9.7.18.6.4.5). -/
def TcState.awaits (g : TcState) (tid : Nat) (i : Instr) (inflight : List AsyncOp) : Bool :=
  i.srcs.any fun (τ, r) => τ = B32 && g.ldRegs.contains r && inflight.any fun
    | .tcLd w _ _ _ ds _ => w = tid / 32 && ds.contains r
    | _ => false

/-- An async agent can perform `op` now, `ops` in flight (in issue order): a wgmma once its
warpgroup's four warps issued their quarters, after the warpgroup's earlier wgmmas (they accumulate
in order); a tcgen05.mma, cp or commit after the thread's earlier tcgen05.mma and cp (one pipeline: a cp's writes
before a later mma's reads, either before a later commit, §9.7.18.6.2); a tcgen05.ld or st after the warp's earlier
ones. -/
def AsyncOp.ready (ops : List AsyncOp) : AsyncOp → Bool
  | .wgmma wg k _ parts =>
    parts.length = 4 && ops.all fun
      | .wgmma wg' k' .. => !(wg' = wg && k' < k)
      | _ => true
  | op@(.tcMma tid ..) | op@(.tcCp tid ..) => (ops.takeWhile (· ≠ op)).all fun
      | .tcMma t .. | .tcCp t .. => t ≠ tid
      | _ => true
  | op@(.cpAsyncArrive tid _) => (ops.takeWhile (· ≠ op)).all fun
      | .asyncCopy _ _ _ _ t _ => t ≠ tid
      | _ => true
  | op@(.tcCommit tid _) => (ops.takeWhile (· ≠ op)).all fun
      | .tcMma t .. | .tcCp t .. => t ≠ tid
      | _ => true
  | op@(.tcLd w ..) => (ops.takeWhile (· ≠ op)).all fun
      | .tcLd w' .. | .tcSt w' .. => w' ≠ w
      | _ => true
  | op@(.tcSt w ..) => (ops.takeWhile (· ≠ op)).all fun
      | .tcLd w' .. | .tcSt w' .. => w' ≠ w
      | _ => true
  -- performed by the grid (`GridStep.clc`), never by the CTA's agents
  | .clcCancel .. => false
  | _ => true

/-- A CTA barrier's current round: the warps' arrivals (a warp once for each barrier instruction it
ran in the round), and the round's thread count (`none`: all threads of the CTA). -/
structure BarRound where
  warps : List Nat := []
  count : Option Nat := none
  deriving Repr, DecidableEq

/-- A pair tensor-memory allocator operation (`.cta_group::2`): allocate `n` columns, their address to
the shared-memory cell `dst`; deallocate the `n` columns at `taddr`; relinquish the permit. -/
inductive PairOp | alloc (dst n : Nat) | dealloc (taddr n : Nat) | relinquish
  deriving Repr, DecidableEq

/-- A warp's half of a pair allocator operation, waiting for the warp of its index in the peer CTA:
its CTA's rank, its index among its CTA's warps, the operation; `early`: the warp went on before its
peer arrived (the ISA's first arriver may return early); `done`: the peer arrived and the operation
took place, the warp still to go on. -/
structure PairHalf where
  rank  : Nat
  warp  : Nat
  op    : PairOp
  early : Bool := false
  done  : Bool := false
  deriving Repr, DecidableEq

/-- What a cluster's threads share among themselves only (a CTA's, in a cluster of one): shared memory,
mbarriers, in-flight async operations, the barriers' rounds, tensor memory. What each CTA has its own
of is by its rank: shared memory and mbarriers by cell (`rank · 2^24 + offset`, `Launch.sharedCell`),
tensor memory by cell (`rank · 2^16 + 512 lane + column`), the rest by rank. -/
structure CTALocal (𝕜 : Type) where
  shared : Mem 𝕜
  /-- Initialized mbarrier objects in `.shared`, keyed by their 8-aligned base address. -/
  mbar   : Addr → Option MBar
  /-- Asynchronous operations issued but not yet completed. -/
  inflight : List AsyncOp := []
  /-- each CTA's barriers' rounds, by its rank and the barrier -/
  bars : Nat × BarId → BarRound := fun _ => {}
  /-- Tensor memory (tcgen05): a 32-bit cell per lane and column, cell `512 lane + column` -/
  tmem : Std.HashMap Nat (Val 𝕜) := {}
  /-- each CTA's live tensor-memory allocations: first column, number of columns -/
  tmemLive : Nat → List (Nat × Nat) := fun _ => []
  /-- a warp gave up the CTA's permit to allocate tensor memory, by its rank -/
  tmemClosed : Nat → Bool := fun _ => false
  /-- the cluster barrier's completed rounds (`barrier.cluster`) -/
  clusterGen : Nat := 0
  /-- the warps (of the cluster) arrived at the cluster barrier in its current round -/
  clusterWarps : List Nat := []
  /-- each thread's arrival at the cluster barrier not yet waited for: the round it arrived in -/
  clusterArrival : Nat → Option Nat := fun _ => none
  /-- the halves of pair allocator operations whose peer warp has not yet arrived, or whose warp has
  not yet gone on -/
  pairHalves : List PairHalf := []
  /-- each CTA, by its rank, has observed a failed `clusterlaunchcontrol.try_cancel` (decoded its
  response with `query_cancel.is_canceled`): issuing another is undefined (§9.7.15.18) -/
  clcFailed : Nat → Bool := fun _ => false

/-- What a step of a CTA's threads acts on: global memory, and what they share among themselves. A
grid keeps one global memory and each CTA's own part (`GridCTA`); a CTA run alone has its global
memory here. -/
structure CTAShared (𝕜 : Type) extends CTALocal 𝕜 where
  global : Mem 𝕜

namespace CTAShared
variable {𝕜 : Type}

/-- Shorthand: load from `.shared`. -/
def load (sh : CTAShared 𝕜) (a : Addr) (w : Width) : Option (Val 𝕜) := sh.shared.load a w

/-- Shorthand: store to `.shared`. -/
def store (sh : CTAShared 𝕜) (a : Addr) (w : Width) (v : Val 𝕜) : CTAShared 𝕜 :=
  { sh with shared := sh.shared.store a w v }

/-- Store to a writable space; `none` for read-only `.param` (a generic store's global once placed,
`Launch.spaceAt`). -/
def write (sh : CTAShared 𝕜) : Space → Addr → Width → Val 𝕜 → Option (CTAShared 𝕜)
  | .global, a, w, v | .generic, a, w, v => some { sh with global := sh.global.store a w v }
  | .shared, a, w, v => some (sh.store a w v)
  | .param, _, _, _ => none

/-- The mbarrier object (if any) whose 8-byte block contains address `a`. -/
def mbarAt (sh : CTAShared 𝕜) (a : Addr) : Option MBar := sh.mbar (a - a % 8)

/-- Does `[a, a + n)` overlap an mbarrier object? (`a` 8-aligned) -/
def mbarIn (sh : CTAShared 𝕜) (a n : Addr) : Bool :=
  (List.range ((n + 7) / 8)).any fun j => (sh.mbar (a + 8 * j)).isSome

end CTAShared

end PtxSem.Semantics
