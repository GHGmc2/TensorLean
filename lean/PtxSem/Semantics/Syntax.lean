module

public import PtxSem.Semantics.Types

@[expose] public section

/-! Instruction syntax. -/

namespace PtxSem.Semantics

/-- Named CTA barrier `a ∈ 0..15`. -/
abbrev BarId := Fin 16

/-- Special registers: the thread index (1-D CTA), the CTA index, the grid size. -/
inductive SReg | tidX | ctaidX | ctaidY | ctaidZ | nctaidX | nctaidY | tidY | tidZ | ntidX | ntidY | ntidZ | nctaidZ
  /-- the thread's lane in its warp: its index in the CTA (x fastest) modulo 32 -/
  | laneid
  /-- the CTA's rank and index in its cluster, the cluster's CTA count and extent -/
  | clusterCtarank | clusterCtaidX | clusterCtaidY | clusterCtaidZ
  | clusterNctarank | clusterNctaidX | clusterNctaidY | clusterNctaidZ
  /-- the cluster's index in the grid, and the grid's extent in clusters -/
  | clusteridX | clusteridY | clusteridZ | nclusteridX | nclusteridY | nclusteridZ
  /-- the grid's identifier (`%gridid`, 64 bits): one a launch, the launches' distinct -/
  | gridid
  deriving Repr, DecidableEq, Hashable

/-- A special register's width: `%gridid`'s 64 bits, the others' 32. -/
def SReg.width : SReg → Width
  | .gridid => .w64
  | _ => .w32

/-- The values a special register takes in any launch, `[lo, hi]`, by the PTX ISA's ranges (§10, special registers) and
CUDA's launch limits: a CTA of at most 1024 threads, 64 along `z`; `%nctaid.x` at most `2^31 - 1`, `.y` and `.z` at most
65535 (the clusters' grid the same); a cluster of at most 16 CTAs; a warp's 32 lanes. None for one of no bound
(`%gridid`, an identifier). -/
def SReg.range : SReg → Option (Nat × Nat)
  | .tidX | .tidY => some (0, 1023)
  | .tidZ => some (0, 63)
  | .ntidX | .ntidY => some (1, 1024)
  | .ntidZ => some (1, 64)
  | .ctaidX | .clusteridX => some (0, 2 ^ 31 - 2)
  | .ctaidY | .ctaidZ | .clusteridY | .clusteridZ => some (0, 65534)
  | .nctaidX | .nclusteridX => some (1, 2 ^ 31 - 1)
  | .nctaidY | .nctaidZ | .nclusteridY | .nclusteridZ => some (1, 65535)
  | .laneid => some (0, 31)
  | .clusterCtarank | .clusterCtaidX | .clusterCtaidY | .clusterCtaidZ => some (0, 15)
  | .clusterNctarank | .clusterNctaidX | .clusterNctaidY | .clusterNctaidZ => some (1, 16)
  | .gridid => none

/-- State spaces supported so far; `generic` an address of either the parameters or global memory, by
where it is (`Launch.spaceAt`; a generic access to the shared window is not modelled yet: UB here). -/
inductive Space | global | shared | param | generic
  deriving Repr, DecidableEq

/-- Address operand width: 64-bit global, param and generic addresses (a parameter's address is taken
with `mov.b64`), 32-bit shared offsets. -/
@[reducible] def Space.addrTy : Space → Ty
  | .global => B64
  | .shared => B32
  | .param  => B64
  | .generic => B64

/-- `setp` comparison operators; a float `setp`'s is ordered or unordered (`fsetp`'s `unordered`: `equ`,
`ltu`, …, true where an operand is a NaN, the ordered ones false). `num` and `nan` are a float `setp`'s only
(PTX ISA, `setp`, floating point: `num` neither operand a NaN, `nan` either one): of two numbers `num` holds
and `nan` does not, and they are `fsetp` ordered and unordered (`setp.num` `(.num, false)`, `setp.nan`
`(.nan, true)`). -/
inductive Cmp | eq | ne | lt | le | gt | ge | num | nan
  deriving Repr, DecidableEq

/-- Binary integer operations; `maxRelu` is `max.relu` (the maximum, at least 0). -/
inductive IBin | add | sub | mulLo | mulHi | div | rem | min | max | maxRelu | and | or | xor
  deriving Repr, DecidableEq

/-- Unary integer operations. -/
inductive IUn | neg | abs | not
  deriving Repr, DecidableEq

/-- Binary predicate operations. -/
inductive PBin | and | or | xor
  deriving Repr, DecidableEq

/-- Binary float operations; `minXorAbs` is `min.xorsign.abs`. -/
inductive FBin | add | sub | mul | div | min | max | minXorAbs
  deriving Repr, DecidableEq

/-- Unary f32 operations; `ex2`, `lg2`, `rcp`, `sqrt`, `rsqrt`, `tanh` are hardware approximations,
read exactly. `exp` and `log` are no PTX instructions: the readings of `ex2` of a value times fp32's
`log2 e` and of `lg2` of a value times fp32's `ln 2` (`SymTerm.readExp`), as the math the kernel
computes. -/
inductive FUn | neg | abs | ex2 | lg2 | rcp | sqrt | rsqrt | tanh | exp | log
  deriving Repr, DecidableEq

/-- A float rounding mode: to nearest even (`.rn`), toward zero, toward -inf, toward +inf. -/
inductive FRnd | rn | rz | rm | rp
  deriving Repr, DecidableEq

/-- A float instruction's modifiers: its rounding mode (none: the default, to nearest even), subnormal
inputs and results flushed to zero (`.ftz`), the result clamped to `[0, 1]` (`.sat`), and a division
or function computed approximately (`.approx`) or over the full range (`.full`). -/
structure FMods where
  rnd    : Option FRnd := none
  ftz    : Bool := false
  sat    : Bool := false
  approx : Bool := false
  full   : Bool := false
  deriving Repr, DecidableEq

/-- Float instruction types: a scalar, or two packed halves (`f32x2` needs sm_100). -/
inductive FTy | f32 | f16 | bf16 | f16x2 | bf16x2 | f32x2 | f64
  deriving Repr, DecidableEq

/-- Whether converting from `st` to `dt` widens a float (exactly). -/
def widensFloat (st dt : FTy) : Bool := (st == .bf16 || st == .f16) && dt == .f32

/-- Register width of a float type. -/
@[reducible] def FTy.width : FTy → Width
  | .f16 | .bf16 => .w16
  | .f32 | .f16x2 | .bf16x2 => .w32
  | .f32x2 | .f64 => .w64

/-- An atomic's element type (§9.7.15.5): an integer type (`.b`, `.u`, `.s`), or a float type. -/
inductive AtomTy | int (t : ITy) | float (t : FTy)
  deriving Repr, DecidableEq

@[reducible] def AtomTy.width : AtomTy → Width
  | .int t => t.width
  | .float t => t.width

/-- An instruction type as an atomic's element type: `.f` the float of its width. -/
def ITy.atomTy (t : ITy) : AtomTy :=
  if t.basic = .f then .float (match t.width with | .w16 => .f16 | .w64 => .f64 | _ => .f32) else .int t

def FTy.packed : FTy → Bool
  | .f16x2 | .bf16x2 | .f32x2 => true
  | _ => false

/-- The wide float types, f32 and f64 (and packed f32): an instruction of one may round in any mode;
fp16 and bf16 instructions round to nearest. (The semantics is exact in every format: the modifiers are the error analysis's, but `.sat`.) -/
def FTy.ideal : FTy → Bool
  | .f32 | .f32x2 | .f64 => true
  | _ => false

/-- The type of one lane of a packed float type (`bf16x2`'s is `bf16`); a scalar type its own. -/
def FTy.lane : FTy → FTy
  | .f16x2 => .f16
  | .bf16x2 => .bf16
  | .f32x2 => .f32
  | t => t

/-- Width of one element. -/
def FTy.part : FTy → Width
  | .f16 | .bf16 | .f16x2 | .bf16x2 => .w16
  | .f32 | .f32x2 => .w32
  | .f64 => .w64

/-- A `cvt` operand type: an integer (`.s` if `signed`, else `.u`/`.b`) or a float type. -/
inductive CTy | int (signed : Bool) (w : Width) | flt (t : FTy)
  deriving Repr, DecidableEq

def CTy.isInt : CTy → Bool
  | .int .. => true
  | .flt _ => false

/-- A `cvt` type as an instruction type: how a wider register is filled. -/
def CTy.ity : CTy → ITy
  | .int s w => ⟨if s then .s else .u, w⟩
  | .flt t => ⟨.f, t.width⟩

@[reducible] def CTy.width : CTy → Width
  | .int _ w => w
  | .flt t => t.width

/-- Integer rounding of a float-to-integer `cvt`: `.rzi`, `.rni`, `.rmi`, `.rpi`. -/
inductive IRnd | rz | rn | rm | rp
  deriving Repr, DecidableEq

/-- `shfl.sync` modes. -/
inductive ShflMode | idx | bfly | up | down
  deriving Repr, DecidableEq

/-- `vote.sync` modes with a predicate result. -/
inductive VoteMode | all | any | uni
  deriving Repr, DecidableEq

/-- `redux.sync` operations. -/
inductive ReduxOp | add | min | max | and | or | xor
  deriving Repr, DecidableEq

/-- fp8 formats. -/
inductive F8 | e4m3 | e5m2
  deriving Repr, DecidableEq

/-- Pack shapes: a `.b32` of two `.b16` halves, a `.b64` of two `.b32` halves, or a `.b128` of two
`.b64` halves. -/
inductive PackTy | b32 | b64 | b128
  deriving Repr, DecidableEq

@[reducible] def PackTy.whole : PackTy → Width
  | .b32 => .w32 | .b64 => .w64 | .b128 => .w128

@[reducible] def PackTy.part : PackTy → Width
  | .b32 => .w16 | .b64 => .w32 | .b128 => .w64

/-- Element types of a wgmma's multiplicands. -/
inductive WgElem | f16 | bf16 | tf32 | e4m3 | e5m2 | s8 | u8
  deriving Repr, DecidableEq

def WgElem.bytes : WgElem → Nat
  | .f16 | .bf16 => 2 | .tf32 => 4 | .e4m3 | .e5m2 | .s8 | .u8 => 1

/-- Accumulator types of a wgmma: floats in `f32`, integers in `s32`. -/
inductive WgAcc | f32 | s32
  deriving Repr, DecidableEq

/-- A wgmma's types: of D, of A, of B. -/
structure WgTypes where
  d : WgAcc
  a : WgElem
  b : WgElem
  deriving Repr, DecidableEq

/-- tcgen05.mma kinds: `tf32`, `f16` (f16 or bf16 inputs), and `mxf8f6f4` (block-scaled, `.block_scale`: fp8, fp6
or fp4 inputs, each block of 32 along K scaled by a UE8M0 factor in tensor memory). -/
inductive TcKind | tf32 | f16 | mxf8f6f4
  deriving Repr, DecidableEq

/-- tcgen05.ld/st data-movement shapes (§9.7.18.2.3): `32x32b`, `16x32bx2`, `16x64b`, `16x128b`, `16x256b`. -/
inductive TcShape | s32x32b | s16x32bx2 | s16x64b | s16x128b | s16x256b
  deriving Repr, DecidableEq

/-- tcgen05.cp shapes (§9.7.18.9.2) modelled: `128x256b` and `128x128b`, row `r` of the source to lane
`r`; `64x128b.warpx2::02_13`, row `r` to lanes `r` and `r + 64` (warps 0 and 2 the rows 0–31, warps 1
and 3 the rows 32–63: each warp of a pair half the data, CUTLASS `SM100_UTCCP_2x64dp128bitlw0213`);
`32x128b.warpx4`, row `r` to lane `r` of each warp's quarter (`32 q + r`, multicast to the four warps). -/
inductive TcCpShape | s128x256b | s128x128b | s64x128bWarpx2_02_13 | s32x128bWarpx4
  deriving Repr, DecidableEq

/-- A tcgen05.cp shape's rows, its 32-bit words a row, and the lanes row `r` goes to from lane `l`. -/
def TcCpShape.rows : TcCpShape → Nat
  | .s128x256b | .s128x128b => 128 | .s64x128bWarpx2_02_13 => 64 | .s32x128bWarpx4 => 32
def TcCpShape.words : TcCpShape → Nat | .s128x256b => 8 | .s128x128b | .s64x128bWarpx2_02_13 | .s32x128bWarpx4 => 4
def TcCpShape.lanes (s : TcCpShape) (l r : Nat) : List Nat :=
  match s with
  | .s64x128bWarpx2_02_13 => [l + r, l + r + 64]
  | .s32x128bWarpx4 => (List.range 4).map fun q => l + 32 * q + r
  | _ => [l + r]

/-- A wgmma's shape `m64nNkK` (M is always 64). -/
structure WgShape where
  n : Nat
  k : Nat
  deriving Repr, DecidableEq

/-- `mma.sync` shapes: `m16n8k16` and `m16n8k8`. -/
inductive MmaShape | m16n8k16 | m16n8k8
  deriving Repr, DecidableEq

/-- tcgen05.mma's A: a shared-memory descriptor, or a tensor-memory address. -/
inductive TcA | desc (d : Operand B64) | tmem (a : Address B32)

/-- An atomic operation (§9.7.15.5): `add`, `inc`, `dec`, `min`, `max`, the bitwise `and`, `or`,
`xor`, `exch` and `cas`. -/
inductive AtomOp | add | inc | dec | min | max | and | or | xor | exch | cas
  deriving Repr, DecidableEq

def AtomOp.name : AtomOp → String
  | .add => "add" | .inc => "inc" | .dec => "dec" | .min => "min" | .max => "max"
  | .and => "and" | .or => "or" | .xor => "xor" | .exch => "exch" | .cas => "cas"

/-- Whether an atomic operation commutes and associates over its domain (all permutations of
concurrent updates leave the exact same final value): `add`, `min`, `max`, `and`, `or`, `xor`. -/
def AtomOp.isCommutative : AtomOp → Bool
  | .add | .min | .max | .and | .or | .xor => true
  | .inc | .dec | .exch | .cas => false

/-- The integer binary operation corresponding to a commutative atomic operation on integer cells. -/
def AtomOp.toIBin? : AtomOp → Option IBin
  | .add => some .add
  | .min => some .min
  | .max => some .max
  | .and => some .and
  | .or  => some .or
  | .xor => some .xor
  | _    => none

/-- A wgmma's multiplicand A (§9.7.17.5.1): in shared memory by a matrix descriptor, or its fragments
in four `.b32` registers of each thread of the warpgroup. -/
inductive WgA | desc (d : Operand B64) | regs (rs : List (Reg B32))

inductive Instr where
  /-- `ld.sp.t dst, [addr]`; the register may be wider than `t` (`w`): an integer is then extended -/
  | ld (sp : Space) (t : ITy) (w : Width) (dst : Reg (.bits w)) (addr : Address sp.addrTy)
  /-- `ld.sp.v2|v4.t {dst…}, [addr]`; the registers may be wider than `t` (`w`), as for `ld` -/
  | ldv (sp : Space) (t : ITy) (w : Width) (dst : List (Reg (.bits w))) (addr : Address sp.addrTy)
  /-- `st.sp.t [addr], src`; the register may be wider than `t` (`w`): its low bits are stored -/
  | st (sp : Space) (t : ITy) (w : Width) (addr : Address sp.addrTy) (src : Operand (.bits w))
  /-- `st.sp.v2|v4.t [addr], {src…}`; the registers may be wider than `t` (`w`), as for `st` -/
  | stv (sp : Space) (t : ITy) (w : Width) (addr : Address sp.addrTy) (src : List (Operand (.bits w)))
  /-- `st.bulk{.weak}.shared::cta [addr], size, 0`: `size` bytes of shared memory from `addr` made zero
  (its `initval`, which the ISA allows only 0), a weak store (§9.7.10.14); `size` a `w`-bit integer -/
  | stBulk (addr : Address B32) (w : Width) (size : Operand (.bits w))
  /-- `cvta.to.global.u64 dst, src` -/
  | cvtaToGlobal (dst : Reg B64) (src : Operand B64)
  /-- `bar.sync a{, b}` / `bar.arrive a, b` (`barrier.….aligned`): the warp arrives at CTA barrier `a`,
  whose round has `b` threads (all of the CTA's if `none`); `sync` then waits for the round to complete -/
  | bar (sync : Bool) (a : Operand B32) (b : Option (Operand B32))
  /-- `mbarrier.init.shared::cta.b64 [addr], count` -/
  | mbarInit (addr : Address B32) (count : Operand B32)
  /-- `mbarrier.arrive{.expect_tx}.shared::cta.b64 state|_, [addr]{, count|txCount}`: an arrive-on
  with `count` (1 with `.expect_tx`) -/
  | mbarArrive (state : Option (Reg B64)) (addr : Address B32) (count : Operand B32)
      (txCount : Option (Operand B32))
  /-- `mbarrier.expect_tx.shared::cta.b64 [addr], txCount` -/
  | mbarExpectTx (addr : Address B32) (txCount : Operand B32)
  /-- `mbarrier.inval.shared::cta.b64 [addr]` -/
  | mbarInval (addr : Address B32)
  /-- `mbarrier.try_wait|test_wait.parity.shared::cta.b64 waitComplete, [addr], phaseParity{, timeHint}`
  (`try_wait` may suspend the thread for a while; that is not observable, so both only test) -/
  | mbarTryWaitParity (waitComplete : Reg .pred) (addr : Address B32) (parity : Operand B32)
  /-- `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [dst], [src], size, [mbar]` -/
  | cpAsyncBulk (dst : Address B32) (src : Address B64) (size : Operand B32) (mbar : Address B32)
  /-- `cp.async.bulk.tensor.Nd.shared::cluster.global{.tile|.tile::gather4}.mbarrier::complete_tx::bytes{.cta_group::2}
  [dst], [tmap, {x…}], [mbar]{, ctaMask}`: with `pair` (`.cta_group::2`), `mbar` in `dst`'s CTA or its peer's;
  with `mask` (`.multicast::cluster`), to each CTA of the 16-bit `ctaMask` (§9.7.9.25.5.1);
  with `gather4` (`.2d.tile::gather4`), `coords` is `[col, r0, r1, r2, r3]` gathering 4 rows -/
  | tmaLoad (dst : Address B32) (tmap : Operand B64) (coords : List (Operand B32)) (mbar : Address B32) (pair : Bool)
      (mask : Option (Operand (.bits .w16)) := none) (gather4 : Bool := false)
  /-- `cp.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes [dst], [src], size, [mbar]`:
  `size` bytes of the CTA's shared memory at `src` to another CTA's of the cluster at `dst`, then
  complete-tx on `mbar` (in `dst`'s CTA) -/
  | cpAsyncBulkCluster (dst src : Address B32) (size : Operand B32) (mbar : Address B32)
  /-- `clusterlaunchcontrol.try_cancel.async{.shared::cta}.mbarrier::complete_tx::bytes{.multicast::cluster::all}.b128
  [addr], [mbar]` (§9.7.15.18): a request to cancel, atomically, the launch of a cluster of the grid
  that has not started running. An async agent writes its 16-byte response to `addr` (with `multicast`,
  to `addr` of each CTA of the cluster), then complete-tx(16) on `mbar` (each CTA's). -/
  | clcTryCancel (addr mbar : Address B32) (multicast : Bool)
  /-- `clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 p, h` (§9.7.15.19): whether response `h`
  is of a request that canceled a cluster -/
  | clcIsCanceled (p : Reg .pred) (h : Operand (.bits .w128))
  /-- `clusterlaunchcontrol.query_cancel.get_first_ctaid::{x,y,z}.b32.b128 d, h` (§9.7.15.19):
  coordinate `dim` (0, 1, 2: x, y, z) of the `ctaid` of the first CTA of the cluster that response `h`
  canceled (undefined if it canceled none) -/
  | clcFirstCtaid (dim : Nat) (d : Reg B32) (h : Operand (.bits .w128))
  /-- `cp.async.bulk.tensor.Nd.global.shared::cta{.tile}.bulk_group [tmap, {x…}], [src]`; with `add`,
  `cp.reduce.async.bulk.tensor.Nd.global.shared::cta.add{.tile}.bulk_group`: each element added to
  the global one -/
  | tmaStore (tmap : Operand B64) (coords : List (Operand B32)) (src : Address B32) (add : Bool)
  /-- `cp.async.ca|cg.shared{::cta}.global [dst], [src], size{, srcSize}`: an asynchronous copy of
  `size` bytes (4, 8 or 16), the first `srcSize` from global, zeros after -/
  | cpAsync (dst : Address B32) (src : Address B64) (size : Nat) (srcSize : Option (Operand B32))
  /-- `cp.async.commit_group` -/
  | cpAsyncCommit
  /-- `cp.async.wait_group n` -/
  | cpAsyncWait (n : Nat)
  /-- `cp.async.mbarrier.arrive{.noinc}.shared{::cta}.b64 [mbar]`: an arrive-on once the thread's
  earlier cp.async are complete; without `.noinc` the pending count is raised by 1 first -/
  | cpAsyncArrive (noinc : Bool) (mbar : Address B32)
  /-- `cp.async.wait_all`: `commit_group` then `wait_group 0` -/
  | cpAsyncWaitAll
  /-- `cp.reduce.async.bulk.global.shared::cta.bulk_group{.L2::cache_hint}.op{.noftz}.t [dst], [src],
  size{, policy}` (§9.7.10.28.4.2): issue, for an async agent, each element of type `t` of the `size`
  bytes at global `dst` reduced with the one at shared `src` by `op` (as an atomic's), uncommitted in
  this thread's bulk async-groups -/
  | bulkReduce (op : AtomOp) (t : ITy) (dst : Address B64) (src : Address B32) (size : Operand B32)
  /-- `cp.async.bulk.global.shared::cta.bulk_group{.L2::cache_hint} [dst], [src], size{, policy}`
  (§9.7.10.28.4.1): issue, for an async agent, the copy of the `size` bytes at shared `src` to global
  `dst`, uncommitted in this thread's bulk async-groups -/
  | bulkStore (dst : Address B64) (src : Address B32) (size : Operand B32)
  /-- `cp.async.bulk.commit_group` -/
  | bulkCommit
  /-- `cp.async.bulk.wait_group{.read} n` -/
  | bulkWait (n : Nat)
  /-- `cvta.param.u64 dst, src` -/
  | cvtaParam (dst : Reg B64) (src : Operand B64)
  /-- `atom{.sem}{.scope}.sp.op{.vN}.t d, [addr], b{, c}` (§9.7.15.5), and `red{.sem}{.scope}.sp.op{.vN}.t
  [addr], b` (§9.7.15.6, `d` none): atomically, each `d` gets the value at its element (one per `b`,
  consecutive from `addr`) and the value there becomes its `op` with its `b` (`cas`: `c` where it
  equals `b`); `t` an integer type, or a float type for `add`. A vector's elements are each atomic on
  their own: here in one step (adds to different cells commute). Its semantics and scope are not
  kept: every access here is sequentially consistent, and the scope includes every thread that can
  reach the location (the grid's for global memory) -/
  | atom (sp : Space) (op : AtomOp) (t : AtomTy) (d : List (Reg (.bits t.width))) (addr : Address sp.addrTy)
      (b : List (Operand (.bits t.width))) (c : Option (Operand (.bits t.width)))
  /-- `cvta.shared{::cta}.u64 dst, src`: a shared address to its generic one -/
  | cvtaShared (dst : Reg B64) (src : Operand B64)
  /-- `cvta.to.shared{::cta}.u64 dst, src`: a generic address to its shared one -/
  | cvtaToShared (dst : Reg B64) (src : Operand B64)
  /-- `fence.proxy.async{.global, .shared::cta, .shared::cluster}`: the thread's generic accesses of
  that state space ordered with the async proxy's, of every state space without one (PTX ISA, `membar`
  / `fence`: `.proxykind` `.async`, `.async.global`, `.async.shared::{cta, cluster}`); `.shared::cluster`
  read as the CTA's shared memory, which it includes -/
  | fenceProxyAsync (space : Option Space)
  /-- `shfl.sync.mode.b32 d[|p], a, b, c, membermask` (a warp collective) -/
  | shfl (mode : ShflMode) (d : Reg B32) (p : Option (Reg .pred)) (a b c : Operand B32) (mask : Operand B32)
  /-- `elect.sync d|p, membermask`; `d` may be `_` (a warp collective) -/
  | elect (d : Option (Reg B32)) (p : Reg .pred) (mask : Operand B32)
  /-- `bar.warp.sync membermask` (a warp collective) -/
  | warpSync (mask : Operand B32)
  /-- `vote.sync.all|any|uni.pred d, a, membermask` (a warp collective) -/
  | vote (mode : VoteMode) (d : Reg .pred) (a : Operand .pred) (mask : Operand B32)
  /-- `vote.sync.ballot.b32 d, a, membermask` (a warp collective) -/
  | ballot (d : Reg B32) (a : Operand .pred) (mask : Operand B32)
  /-- `redux.sync.op{.abs}.t d, a, membermask` for `t = u32|s32|b32|f32` (a warp collective) -/
  | redux (op : ReduxOp) (abs : Bool) (t : ITy) (d : Reg B32) (a : Operand B32) (mask : Operand B32)
  /-- `ldmatrix.sync.aligned.m8n8.x1|x2|x4{.trans}.shared.b16 {d…}, [addr]` (an aligned warp collective) -/
  | ldmatrix (trans : Bool) (d : List (Reg B32)) (addr : Address B32)
  /-- `stmatrix.sync.aligned.m8n8.x1|x2|x4{.trans}.shared.b16 [addr], {src…}` (an aligned warp
  collective; the row address a `w`-bit register's value) -/
  | stmatrix (trans : Bool) (src : List (Reg B32)) (w : Width) (addr : Address (.bits w))
  /-- `mov.u32 dst, %tid.x|%ctaid.x|%ctaid.y|%ctaid.z|%nctaid.x|%nctaid.y` -/
  | movSReg (dst : Reg B32) (src : SReg)
  /-- `mov.u64 dst, %gridid`: a 64-bit special register -/
  | movSReg64 (dst : Reg B64) (src : SReg)
  /-- `mapa.shared::cluster.u32 dst, a, rank`: the shared address of `a`'s location in the cluster's
  CTA `rank` -/
  | mapa (dst : Reg B32) (a : Operand B32) (rank : Operand B32)
  /-- `setp.cmp.t dst, a, b` for an integer type -/
  | setp (cmp : Cmp) (t : ITy) (dst : Reg .pred) (a b : Operand (.bits t.width))
  /-- `setp.cmp{.ftz}.t p[|q], a, b` for a float type: `q = !p`, or for a packed type `p` and `q`
  compare the low and the high halves -/
  | fsetp (cmp : Cmp) (unordered : Bool) (ftz : Bool) (t : FTy) (p : Reg .pred) (q : Option (Reg .pred))
      (a b : Operand (.bits t.width))
  /-- `add|sub|mul.lo|mul.hi|div|rem|min|max{.relu}|and|or|xor.t dst, a, b` for an integer type -/
  | ibin (op : IBin) (t : ITy) (dst : Reg (.bits t.width)) (a b : Operand (.bits t.width))
  /-- `neg|abs|not.t dst, a` -/
  | iun (op : IUn) (t : ITy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width))
  /-- `shl.t dst, a, n` (`n` is `.u32`) -/
  | shl (t : ITy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width)) (n : Operand B32)
  /-- `shr.t dst, a, n`: arithmetic for `.s`, logical otherwise -/
  | shr (t : ITy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width)) (n : Operand B32)
  /-- `bfe.t dst, a, pos, len`: the bit field, sign-extended for `.s` -/
  | bfe (t : ITy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width)) (pos len : Operand B32)
  /-- `popc.t dst, a`: the number of one bits -/
  | popc (t : ITy) (dst : Reg B32) (a : Operand (.bits t.width))
  /-- `mul.wide.t dst, a, b`: the whole product, twice as wide -/
  | mulWide (t : ITy) (dst : Reg (.bits t.width.dbl)) (a b : Operand (.bits t.width))
  /-- `mad.lo.t dst, a, b, c` -/
  | madLo (t : ITy) (dst : Reg (.bits t.width)) (a b c : Operand (.bits t.width))
  /-- `mad.wide.t dst, a, b, c`: `c` and `dst` twice as wide -/
  | madWide (t : ITy) (dst : Reg (.bits t.width.dbl)) (a b : Operand (.bits t.width))
      (c : Operand (.bits t.width.dbl))
  /-- `mov.t dst, src` for any register class (the value is copied as is) -/
  | mov (τ : Ty) (dst : Reg τ) (src : Operand τ)
  /-- `selp.t dst, a, b, c`: `a` if `c`, else `b` (the value is copied as is) -/
  | selp (t : ITy) (dst : Reg (.bits t.width)) (a b : Operand (.bits t.width)) (c : Operand .pred)
  /-- `and|or|xor.pred dst, a, b` -/
  | pbin (op : PBin) (dst : Reg .pred) (a b : Operand .pred)
  /-- `not.pred dst, a` -/
  | pnot (dst : Reg .pred) (a : Operand .pred)
  /-- `add|sub|mul|div|min|max{.rnd|.approx|.full}{.ftz}{.sat}.t dst, a, b`, its modifiers `m`
  (packed types work per half) -/
  | fbin (op : FBin) (m : FMods) (t : FTy) (dst : Reg (.bits t.width)) (a b : Operand (.bits t.width))
  /-- `fma.rnd{.ftz}{.sat}.t dst, a, b, c` -/
  | ffma (m : FMods) (t : FTy) (dst : Reg (.bits t.width)) (a b c : Operand (.bits t.width))
  /-- `fma.rnd{.ftz}{.sat}.t.s dst, a, b, c` (mixed precision, PTX ISA 8.6, sm_100): `a` and `b` of
  format `s` (`.f16`, `.bf16`), `c` and `dst` of `t` (`.f32`) -/
  | ffmaMix (m : FMods) (t s : FTy) (dst : Reg (.bits t.width)) (a b : Operand (.bits s.width)) (c : Operand (.bits t.width))
  /-- `neg|abs|ex2|lg2|rcp|sqrt|rsqrt|tanh{.rnd|.approx}{.ftz}.t dst, a` -/
  | fun1 (op : FUn) (m : FMods) (t : FTy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width))
  /-- `cvt{.irnd|.rnd}{.ftz}{.sat}.dt.st dst, a`: `irnd` is `.rzi|.rni|.rmi|.rpi` (to an integral value),
  `m` the float modifiers (`sat` clamps a float result to [0, 1]). For an integer type the register may
  be wider (`dw`, `sw`): the source's low bits are read, the result is extended (sign-extended if
  signed). -/
  | cvt (irnd : Option IRnd) (m : FMods) (dt st : CTy) (dw sw : Width) (dst : Reg (.bits dw))
      (a : Operand (.bits sw))
  /-- `cvt.rn.t.f32 dst, a, b` for `t = f16x2|bf16x2`: `a` goes to the upper half -/
  | cvtPack (t : FTy) (dst : Reg B32) (a b : Operand B32)
  /-- `cvt.rn.f16x2.f8x2 dst, a`: two fp8 values (`a`'s low and high bytes) to two f16 -/
  | cvtFromF8x2 (f : F8) (dst : Reg B32) (a : Operand (.bits .w16))
  /-- `cvt.rn.satfinite.f8x2.f32 dst, a, b`: two f32 values to fp8, saturating at its largest
  finite value; `a` goes to the upper byte -/
  | cvtToF8x2 (f : F8) (dst : Reg (.bits .w16)) (a b : Operand B32)
  /-- `mov.b32 dst, {lo, hi}` (or `.b64` from two `.b32`): `lo` is the low half -/
  | pack (p : PackTy) (dst : Reg (.bits p.whole)) (lo hi : Operand (.bits p.part))
  /-- `mov.b32 {lo, hi}, src` (or `.b64` into two `.b32`); `none` is the sink `_` -/
  | unpack (p : PackTy) (lo hi : Option (Reg (.bits p.part))) (src : Operand (.bits p.whole))
  /-- `wgmma.mma_async.sync.aligned.shape.dtype.atype.btype {d…}, a-desc|{a…}, b-desc, scale-d,
  imm-scale-a, imm-scale-b{, imm-trans-a}{, imm-trans-b}`: D (64×N) ← A (64×K) · B (K×N) + D (`+ D` if
  `scaleD`), A in shared memory given by a descriptor or in the warpgroup's registers (no
  imm-trans-a), B in shared memory given by a descriptor, D in the warpgroup's registers; `neg` is an
  `imm-scale` of -1, `trans` a 1. Each warp issues its quarter (an aligned warp collective). -/
  | wgmma (shape : WgShape) (ty : WgTypes) (d : List (Reg B32)) (a : WgA) (bDesc : Operand B64)
      (scaleD : Operand .pred) (negA negB transA transB : Bool)
  /-- `wgmma.fence.sync.aligned` -/
  | wgmmaFence
  /-- `wgmma.commit_group.sync.aligned` -/
  | wgmmaCommit
  /-- `wgmma.wait_group.sync.aligned n` -/
  | wgmmaWait (n : Nat)
  /-- `tcgen05.alloc.cta_group::N.sync.aligned.shared::cta.b32 [dst], nCols` (an aligned warp collective;
  `pair`: `N = 2`, with a warp of the peer CTA) -/
  | tcAlloc (pair : Bool) (dst : Address B32) (nCols : Operand B32)
  /-- `tcgen05.dealloc.cta_group::N.sync.aligned.b32 taddr, nCols` (an aligned warp collective; `pair`:
  `N = 2`, with a warp of the peer CTA) -/
  | tcDealloc (pair : Bool) (taddr : Operand B32) (nCols : Operand B32)
  /-- `tcgen05.relinquish_alloc_permit.cta_group::N.sync.aligned` (an aligned warp collective; `pair`:
  `N = 2`, with a warp of the peer CTA) -/
  | tcRelinquish (pair : Bool)
  /-- `tcgen05.mma{.ws}.cta_group::N.kind::k [d], a, b-desc, idesc, {[scale-A], [scale-B],} enable-input-d`: D (in
  tensor memory) ← A·B (+ D); issued by one thread; `pair`: `N = 2`, D in the tensor memory of the CTA and its peer;
  `scales`: a block-scaled kind's scale factors of A and B in tensor memory (`.block_scale`); `ws`: weight-stationary
  (§9.7.18.10.9, `cta_group::1`), D in the datapath layout of `.ws` (Layout E for M 64) -/
  | tcMma (pair : Bool) (kind : TcKind) (d : Address B32) (a : TcA) (bDesc : Operand B64) (idesc : Operand B32)
      (enableD : Operand .pred) (disable : List (Operand B32)) (scales : Option (Address B32 × Address B32)) (ws : Bool)
  /-- `tcgen05.commit.cta_group::N.mbarrier::arrive::one{.shared::cluster}{.multicast::cluster}.b64 [mbar]{,
  ctaMask}` (one thread); `mbar` a shared address (a 64-bit register's low 32 bits); with `mask`, the
  mbarriers at `mbar`'s offset in each CTA whose rank's bit is set -/
  | tcCommit (pair : Bool) (mbar : Address B32) (mask : Option (Operand (.bits .w16)))
  /-- `tcgen05.cp.cta_group::N.shape [taddr], s-desc` (§9.7.18.9.2; one thread): an asynchronous copy of the matrix the
  shared-memory descriptor `desc` describes to tensor memory at `taddr`, its rows to lanes as `shape` gives;
  `pair`: `N = 2` -/
  | tcCp (pair : Bool) (shape : TcCpShape) (taddr : Address B32) (desc : Operand B64)
  /-- `tcgen05.ld.sync.aligned.shape.xN.b32 {d…}, [taddr]{, split}` (an aligned warp collective) -/
  | tcLd (shape : TcShape) (d : List (Reg B32)) (taddr : Address B32) (split : Nat)
  /-- `tcgen05.st.sync.aligned.shape.xN.b32 [taddr]{, split}, {s…}` (an aligned warp collective) -/
  | tcSt (shape : TcShape) (taddr : Address B32) (split : Nat) (s : List (Reg B32))
  /-- `tcgen05.wait::ld|st.sync.aligned` (an aligned warp collective) -/
  | tcWait (ld : Bool)
  /-- `add.cc|addc{.cc}|sub.cc|subc{.cc}.t dst, a, b`: with the carry flag in (`cin`) and out (`cout`) -/
  | addc (sub cin cout : Bool) (t : ITy) (dst : Reg (.bits t.width)) (a b : Operand (.bits t.width))
  /-- `lop3.b32 dst, a, b, c, immLut`: bit `i` is bit `4 a_i + 2 b_i + c_i` of `immLut` -/
  | lop3 (dst : Reg B32) (a b c : Operand B32) (lut : Nat)
  /-- `prmt.b32 dst, a, b, c` (the default mode): byte `i` is byte `c_i & 7` of `b:a`, or that byte's
  sign replicated where `c_i & 8` (`c_i` the `i`-th nibble of `c`) -/
  | prmt (dst : Reg B32) (a b c : Operand B32)
  /-- `add|sub.s16x2|u16x2 dst, a, b`: each 16-bit half on its own, wrapping -/
  | addx2 (sub : Bool) (dst : Reg B32) (a b : Operand B32)
  /-- `shf.l|r.wrap|clamp.b32 dst, a, b, c`: the funnel shift of `b:a` by `c` -/
  | shf (left clamp : Bool) (dst : Reg B32) (a b c : Operand B32)
  /-- `bfi.t dst, a, b, pos, len`: `b` with the bits from `pos` to `pos + len` taken from `a` -/
  | bfi (t : ITy) (dst : Reg (.bits t.width)) (a b : Operand (.bits t.width)) (pos len : Operand B32)
  /-- `brev.t dst, a`: the bits reversed -/
  | brev (t : ITy) (dst : Reg (.bits t.width)) (a : Operand (.bits t.width))
  /-- `clz.t dst, a`: the leading zero bits -/
  | clz (t : ITy) (dst : Reg B32) (a : Operand (.bits t.width))
  /-- `bfind{.shiftamt}.t dst, a`: the most significant non-sign bit (`.shiftamt`: as a left shift) -/
  | bfind (t : ITy) (shiftamt : Bool) (dst : Reg B32) (a : Operand (.bits t.width))
  /-- `mma.sync.aligned.shape.row.col.dt.ty.ty.ct {d…}, {a…}, {b…}, {c…}` (an aligned warp collective):
  accumulators `dt` = `ct` f32 (four registers), or f16 with `f16Acc` (two f16x2 registers, §9.7.16.5.8) -/
  | mmaSync (shape : MmaShape) (ty : WgElem) (d a b c : List (Reg B32)) (f16Acc : Bool)
  /-- `barrier.cluster.arrive{.release|.relaxed}{.aligned}` (a warp collective): the warp arrives at the
  cluster's barrier; `relaxed`: no release of the thread's earlier accesses -/
  | clusterArrive (relaxed : Bool)
  /-- `barrier.cluster.wait{.acquire}{.aligned}` (a warp collective): waits for the cluster's barrier to
  complete the round of the thread's arrival -/
  | clusterWait
  /-- `max{.ftz}{.NaN}.f32 dst, a, b, c` (sm_100): the largest of three -/
  | fmax3 (m : FMods) (t : FTy) (dst : Reg (.bits t.width)) (a b c : Operand (.bits t.width))
  /-- `trap`: the kernel aborts -/
  | trap
  /-- `nanosleep`, `membar`, `prefetch`, `cp.async.bulk.prefetch`, `fence.mbarrier_init`, `griddepcontrol`,
  `setmaxnreg`: no effect on the state modelled -/
  | noEffect (what : String)
  /-- `bra tgt` (label resolved to an instruction index) -/
  | bra (target : Nat)
  /-- `ret` -/
  | ret

/-- Guard `@p` (`neg = false`) or `@!p` (`neg = true`). -/
structure Guard where
  pred : Reg .pred
  neg  : Bool := false

/-- An instruction with an optional guard. -/
structure GInstr where
  guard : Option Guard := none
  instr : Instr
  /-- its index in the flat program (set by `translate`): which `.aligned` collectives pair -/
  site  : Nat := 0
  /-- its place in the structured program, in program order (set by `numberInstrs`): blocks may be laid
  out in another order than they run, so `site` is not program order -/
  order : Nat := 0
  /-- whether it is a strong memory operation of the memory consistency model (`.acquire`, `.relaxed`,
  `.volatile`: Frontend's `memStrength`): run as the plain one (every access is sequentially consistent
  here); a strong load observes other threads' writes, so the analysis takes what it reads as the run's
  data, never the memory at launch (`SymRegs.globalLoadValue`) -/
  strong : Bool := false
  /-- the PTX synchronization scope (`"cta"`, `"cluster"`, `"gpu"`, `"sys"`) where `strong` holds,
  from `Frontend.memStrength`; `none` for `.weak` / plain accesses. -/
  strongScope : Option String := none

/-- One program run by every thread (SPMD). -/
abbrev Program := Array GInstr

end PtxSem.Semantics
