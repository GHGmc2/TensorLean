module

public import PtxSem.Semantics.ThreadStep

public section

/-! Symbolic terms: over variables (the thread index, loop iterations, parameters, what memory
reads get), built from the instructions. The integer and predicate instructions on values of the
launch are its control part, evaluated exactly as the semantics does (each result wrapped to its
width; predicates are 0 or 1). Data is a term too: float instructions and initial memory cells are
the data symbols, and a term with one, or with a memory read, depends on data; its integer value is
none, as `unknown`'s, which stands for what is not modelled (timing). -/

namespace PtxSem.Symbolic
open PtxSem.Semantics

/-- The type of a spec's mathematical integer, its range: `ℤ` (unbounded) or `ℕ` (from 0). -/
inductive ZTy where
  | int | nat
  deriving DecidableEq, Repr, Hashable

/-- The type of a spec's element, its range: a real, a real or `-∞`, an integer of `ℤ` or `ℕ`, a
Boolean (0 or 1). -/
inductive SpecElemTy where
  | real | extReal | int | nat | bool
  /-- a real or `+∞` (`WithTop`) -/
  | upperExtReal
  /-- an index below a literal `n` (`Fin n`, `n ≥ 1`): a natural below `n` -/
  | fin (n : Nat)
  /-- an index below the spec's size named `size` (`Fin N`, `N` a size of the spec, `sz.N`): a natural below its value,
  whatever the facts give of it (GRPO's token ids `Tensor (Fin N) [B, L]`, a row group `Fin P`) -/
  | finOf (size : String)
  deriving DecidableEq, Repr, Hashable

/-- Variables of terms: the thread index; the iteration of the loop at depth `d` (from 0); register
`i` of class `c` at the start of an iteration of the loop at depth `d`; the kernel parameter of
width `w` at offset `off`; a special register other than the thread index (the CTA's index, the
grid's size); the bytes of a box of the tensor map whose descriptor is at parameter offset `a`. -/
inductive Var | tid | iter (d : Nat) | iterStart (d c i : Nat) | param (off : Nat) (w : Width) | sreg (s : SReg)
  | tmapBytes (a : Nat)
  /-- the `w`-bit value a load from global memory at instruction `site` reads (its `part`-th, for a
  vector load), where its address is the same in every thread and iteration: the location is
  assumed unwritten while the kernel runs, so every thread reads the same value there -/
  | globalLoad (site part : Nat) (w : Width)
  /-- the `w`-wide cell of global memory at launch at address `address`: what `Fn1.initCell w` at a
  term of that value reads (`Fn1.evalIn`); a value of the launch, the same for every thread and
  instruction that reads the cell -/
  | initCell (address : ℤ) (w : Width)
  /-- the `w`-bit value a load from shared memory at instruction `site` reads (its `part`-th, for a
  vector load) at the threads' latest run there, where its address is the same in every thread and
  iteration: assumed the same in every thread there (each write to the location before a barrier the
  reads come after, none between: a value one thread broadcasts to the CTA through shared memory; the
  sites reported as assumed); in a loop, from one iteration to the next another (the location written
  again between them, a tile scheduler's next tile) -/
  | sharedLoad (site part : Nat) (w : Width)
  /-- what the warp collective at instruction `site` (a reduction, a vote, a broadcast) gave the
  lanes of member mask `mask` in the thread's warp at their latest run there: the same in each of
  them, but not from warp to warp -/
  | warpValue (site part mask : Nat)
  /-- how many times the lanes of member mask `mask` in the thread's warp run the body of the loop at
  instruction `site`, whose condition they agree on (from `warpValue`s): the same in each of them,
  but not from warp to warp -/
  | warpTrips (site mask : Nat)
  /-- how many times the threads of the CTA that run the loop at instruction `site` run its body,
  whose condition is a value the CTA's threads agree on at every iteration (from `sharedLoad`s, the
  launch's values, folds the CTA agrees on): data of the run, the same in each of them -/
  | ctaTrips (site : Nat)
  /-- the iteration of the loop at depth `d` of a happens-before edge's source (its destination's is
  `iter d`) -/
  | srcIter (d : Nat)
  /-- in the analysis of a loop's body at one place of its period (a loop holding loops), the iteration
  of the loop `d + 1` levels out: the same in every iteration of the body's loops (`iter e` theirs) -/
  | outer (d : Nat)
  /-- what the memory read at instruction `site` (its `part`-th, for a vector load) puts in its
  register, until the read is resolved to the write it sees; what the instruction at `site` gets from
  outside the thread: an atomic's old value, word `part` (0 low, 1 high) of the 16-byte response of a
  `clusterlaunchcontrol.try_cancel` (the hardware's: `Launch.clcResponse`): data -/
  | memRead (site part : Nat)
  /-- what the second thread of a pair reads there, in race checks (never in a kernel's terms): a value
  of its own, data -/
  | otherRead (site part : Nat)
  /-- the value register `idx` of class `code` (`SymRegs.tyCode`) holds before its thread writes it:
  any of its width's, the same until written (PTX ISA: a register not written holds an undefined
  value); read where a path that writes it joins one that does not -/
  | initReg (code idx : Nat)
  /-- what the second thread of a pair holds there, in race checks (never in a kernel's terms) -/
  | otherInitReg (code idx : Nat)
  /-- the element of a TMA box copy: an instance of the copy engine -/
  | boxElem
  /-- the thread of the second access of a pair, in race checks (never in a kernel's terms) -/
  | otherTid
  /-- which of an instruction's several accesses (a `stmatrix`'s halves), in race checks; of the second
  access of a pair (never in a kernel's terms) -/
  | accessPart
  | otherAccessPart
  /-- the base address, the extent of dimension `i` and the byte stride of dimension `i` (from 1) of
  the tensor map whose descriptor is at parameter offset `a`, as the binding gives them -/
  | tmapBase (a : Nat)
  | tmapDim (a i : Nat)
  | tmapStride (a i : Nat)
  /-- that tensor map's box size in dimension `i`, its elements' width (a `Width`'s constructor's
  number), its swizzle (a `Swizzle`'s) and its rank: a lowered spec's statement of it -/
  | tmapBox (a i : Nat)
  | tmapElem (a : Nat)
  | tmapSwizzle (a : Nat)
  | tmapRank (a : Nat)
  /-- index `k` of an arbitrary element of an output tensor: for checks that every element is
  written (never in a kernel's terms) -/
  | outIndex (k : Nat)
  /-- the bits of a value a spec cannot compute yet (an uninterpreted function of the element a
  check is about, there): for checks only -/
  | specValue (k : Nat)
  /-- the `i`-th element of a leaf of a recognized reduction (its exact value), in the transform the
  leaves have in common (for checks only) -/
  | hole (i : Nat)
  /-- the cell the `j`-th read of memory at launch a write's value makes sees (`SymWrite.reads`), its
  read replaced by it in the values' goals (never in a kernel's terms) -/
  | readCell (j : Nat)
  /-- the index a reduction (`Fn3.reduce`) binds, at level `k`: no other reduction on the way to it
  binds `k` (in a spec's terms and the bridge's, never in a kernel's) -/
  | bound (k : Nat)
  /-- whether a spec's optional input `input` is given (its condition, never in a kernel's terms) -/
  | given (input : String)
  /-- a statement's universally quantified variable `k` of type `t` (an arbitrary address, a size):
  never in a kernel's terms -/
  | univ (k : Nat) (t : ZTy)
  /-- the index `d` of one of the copies of claim `g` (the copies the compiler unrolled, alike but for
  their constants), those copies re-rolled into one claim (for checks only) -/
  | copyIndex (g d : Nat)
  /-- the index `d` of the parts of read instruction `site` (an `ldmatrix`'s register, its half): its
  parts one read in their indices (`ReadFamily`); of write instruction `site`'s parts likewise (`WriteFamily`) -/
  | partIndex (site d : Nat)
  /-- an instance of write instruction `site`'s parts as one writer (`WriteFamily`, `Check.Ctx.familyWriters`): its
  thread and its parts' indices in one mixed radix of powers of two, the thread fastest; never in a kernel's
  terms (the resolver's writers' alone) -/
  | familyInst (site : Nat)
  /-- hole `k` of a template the copies of a claim have in common (for checks only) -/
  | copyHole (k : Nat)
  /-- the high 32 bits of the shared window's base (`Launch.sharedWindowHigh`): the base is it times
  `2^32` -/
  | sharedWindowHigh
  /-- whether the `mbarrier.try_wait` at instruction `site` found its phase complete: timing, as data -/
  | waitProbe (site : Nat)
  /-- in a matching goal over a loop holding loops (`HB.nestAbstract`): the sum of the weights `key` names over
  the loop's iterations before `k` (`src`: before the source's `k'`), an uninterpreted function of it whose
  recurrence the goal states (never in a kernel's terms) -/
  | nestStart (key : Nat) (src : Bool)
  /-- in a matching goal over a loop holding loops (`HB.nestAbstract`): such a sum over all of its iterations,
  the `t`-th the goal names (its value the function's at the trip count, a hypothesis of the goal; never in a
  kernel's terms) -/
  | nestTotal (t : Nat)
  /-- the value register `(c, i)` of thread `thread` holds at the start of iteration `iter` of the loop at
  instruction `site`, its fold run exactly (`Fn2.carried`'s value, `Fn2.evalVal`): the error analysis's
  valuation of a fold's run (`ErrorBound.FoldsRun`), never in a kernel's terms -/
  | carriedAt (site c i : Nat) (thread iter : ℤ)
  /-- that value as the hardware runs the fold (the error analysis's hardware reading, `ErrorBound`), never in
  a kernel's terms -/
  | carriedHwAt (site c i : Nat) (thread iter : ℤ)
  /-- the value the instruction of the assert at `site` computes in thread `thread` of the CTA of packed index
  `cta` (`Fn2.cutValue`'s value, `Fn2.evalVal`): the program's integer there, one in both readings; what the
  assert says of it an assumption of its users (the error analysis's `CutsHold`), never in a kernel's terms -/
  | cutAt (site : Nat) (cta thread : ℤ)
  /-- what the read at instruction `site` (its `part`-th) of group `g` gets in thread `thread` at iteration `iter`
  (`Fn2.readOf`'s value, `Fn2.evalVal`), its definition's exact value there: the error analysis's valuation of a
  read kept as a call (`ErrorBound.ReadsRun`), never in a kernel's terms -/
  | readAt (g site part : Nat) (thread iter : ℤ)
  /-- that value as the hardware computes its definition (the error analysis's hardware reading, `ErrorBound`),
  never in a kernel's terms -/
  | readHwAt (g site part : Nat) (thread iter : ℤ)
  /-- element `elem` of multiplicand `which` (0 A, 1 B) of group `g`'s tensor-core instruction at `site` (a wgmma's, an
  `mma.sync`'s A), as thread `thread`
  reads it at iteration `iter` (`Fn3.wgElemOf`'s value, `SymTerm.evalVal`), its definition's exact value there: the
  error analysis's valuation of an element kept as a call (`ErrorBound.ElementRuns`), never in a kernel's terms -/
  | wgElemAt (g site which : Nat) (thread iter elem : ℤ)
  /-- that value as the hardware computes its definition (the error analysis's hardware reading, `ErrorBound`),
  never in a kernel's terms -/
  | wgElemHwAt (g site which : Nat) (thread iter elem : ℤ)
  /-- what read family `f` of the read instruction at `site` of group `g` gets in thread `thread` at iteration `iter`
  at its indices `idx` (`Fn3.familyReadOf`'s value, `SymTerm.evalVal`), its definition's exact value there: the error
  analysis's valuation of a family's call (`ErrorBound.FamilyRuns`), never in a kernel's terms -/
  | familyAt (g site f : Nat) (thread iter : ℤ) (idx : List ℤ)
  /-- that value as the hardware computes its definition (the error analysis's hardware reading, `ErrorBound`),
  never in a kernel's terms -/
  | familyHwAt (g site f : Nat) (thread iter : ℤ) (idx : List ℤ)
  /-- the type of the elements a tensor core's dot product of group `g`'s read at `site` (its `part`-th, an `mma`'s
  site) multiplies, widened to f32 (`0` f16, `1` bf16): the error analysis's valuation of a dot product kept as a call,
  its definition's (`ErrorBound.DotRuns`), never in a kernel's terms -/
  | dotTyAt (g site part : Nat)
  /-- the number of that dot product's products (`ErrorBound.DotRuns`), never in a kernel's terms -/
  | dotLenAt (g site part : Nat)
  /-- the hardware's value of a factor (`right`: the second) of product `i` of that dot product as thread `thread`
  computes it at iteration `iter`: what the tensor core multiplies (`ErrorBound.hwProducts` of the call, `DotRuns`),
  never in a kernel's terms -/
  | dotFactorHwAt (g site part : Nat) (thread iter : ℤ) (i : Nat) (right : Bool)
  /-- the type of the elements a dot product kept as read family `f`'s call (of group `g`'s read instruction at `site`:
  an `mma.sync`'s pair of accumulators, `Check.Ctx.mmaAccumulator`) multiplies, widened to f32 (`0` f16, `1` bf16):
  its definition's (`ErrorBound.FamilyDotRuns`), never in a kernel's terms -/
  | familyDotTyAt (g site f : Nat)
  /-- the number of that dot product's products (`ErrorBound.FamilyDotRuns`), never in a kernel's terms -/
  | familyDotLenAt (g site f : Nat)
  /-- the hardware's value of a factor (`right`: the second) of product `i` of that dot product as thread `thread`
  computes it at iteration `iter` and the family's indices `idx` (`ErrorBound.hwProducts` of the call,
  `FamilyDotRuns`), never in a kernel's terms -/
  | familyDotFactorHwAt (g site f : Nat) (thread iter : ℤ) (idx : List ℤ) (i : Nat) (right : Bool)
  /-- nondeterministic hardware serialization choice for morally-strong unordered accesses (`id`
  distinguishes independent choices; `bound` is the domain size, `2` for a boolean `selp` coin).
  Universally quantified in functional verification (CCA permutation condition). -/
  | raceChoice (id : Nat) (bound : Nat := 2)
  deriving DecidableEq, Repr, Hashable

/-- A variable only the lanes of one warp agree on. -/
def Var.isWarpOnly : Var → Bool
  | .warpValue .. | .warpTrips .. => true
  | _ => false

/-- A value of one thread, not of its CTA: the thread, a box element, a register's value before any write,
a warp's value (`Var.isWarpOnly`). -/
def perThreadVar : Var → Bool
  | .tid | .boxElem | .initReg .. => true
  | v => v.isWarpOnly

/-- A value of a read's or a collective's latest run at its instruction (a warp collective's result, a
broadcast through shared memory, `sharedLoad`), or a count of such runs: in a loop, from one iteration
to the next another. -/
def Var.ofLatestRun : Var → Bool
  | .warpValue .. | .warpTrips .. | .sharedLoad .. | .ctaTrips _ => true
  | _ => false

/-- A variable standing for data. -/
def Var.isData : Var → Bool
  | .memRead .. | .otherRead .. | .readCell _ | .waitProbe _ => true
  | _ => false

/-- A tensor of the binding, read by element indices: the tensor of the tensor map whose descriptor
is at parameter offset `a` (its base, element size and strides the map's), or the tensor at the
pointer parameter at offset `p` whose dimensions have the byte strides of the 32-bit signed
parameters at offsets `ss`. -/
inductive TensorRef where
  | tmap (a : Nat)
  | ptr (p : Nat) (ss : List Nat)
  deriving DecidableEq, Repr, Hashable

deriving instance Repr, Hashable for Spec.Numerics.NonFinite
deriving instance Repr, Hashable for Spec.Numerics.FloatFormat

/-- An exact operation of a spec on its reals, extended by `-∞`: no instruction. -/
inductive RUn where
  | neg | exp | log | sqrt | tanh | abs
  /-- an integer as a real -/
  | ofInt
  /-- the `n`-th power -/
  | pow (n : Nat)
  /-- `-∞`, whatever its operand -/
  | negInf
  /-- `+∞`, whatever its operand -/
  | posInf
  /-- `π`, whatever its operand -/
  | pi
  deriving DecidableEq, Repr, Hashable

/-- An exact binary operation of a spec on its reals, extended by `-∞`: no instruction. -/
inductive RBin where
  | add | sub | mul | div | max | min
  deriving DecidableEq, Repr, Hashable

/-- An operation of a spec on mathematical integers, as Lean has it at the integers' type (`ZTy`):
`ℕ`'s `-` stopping at 0; `/` and `%` (`ediv`, `emod`: by 0, 0 and the dividend); C's (a layout's source
expressions: `tdiv`, `tmod`, truncating; by 0, none); a power by an exponent from 0 (none below). -/
inductive ZBin where
  | add | sub | mul | ediv | emod | tdiv | tmod | min | max | pow
  deriving DecidableEq, Repr, Hashable

/-- The monoid a reduction (`Fn3.reduce`) folds its body's values with over its range: the integers'
sum, product, max and min, the predicates' `and` (`∀`) and `or` (`∃`), and the exact reals' sum,
product, max (from `-∞`) and min; and a tensor core's sum of its products (`msum`: `Fn2.mmaSum`'s from the
range's first on, `((p₀ + p₁) + p₂) + …`, a wgmma's dot product in its symbolic `k`: its f32 additions in the
hardware's reading, its exact sum in the spec's). -/
inductive RedOp where
  | iadd | imul | imax | imin | and | or | radd | rmul | rmax | rmin | msum
  deriving DecidableEq, Repr, Hashable

/-- Unary functions. `cvt ss st sd dt dw`: an integer conversion from `st` (signed if `ss`) to `dt`
(signed if `sd`) in a `dw`-bit register; `lo`/`hi`: the halves of a pair. The data symbols, each its
instruction with all of its parameters: `cvtData` (a `cvt` of data, or to or from a float), `fun1`,
`cvtFromF8x2` (a float instruction's modifiers recorded whole, `FMods`, which its value uses); `initCell w`: the `w`-wide cell of initial global memory at an address; `initShared w`:
the `w`-wide cell of the CTA's initial shared memory at an address (contents nothing sets). -/
inductive Fn1 where
  | iun (op : IUn) (t : ITy)
  | popc (t : ITy)
  | cvt (ss : Bool) (st : Width) (sd : Bool) (dt dw : Width)
  | lo (p : PackTy)
  | hi (p : PackTy)
  | pnot
  | cvtData (irnd : Option IRnd) (m : FMods) (dt st : CTy) (dw sw : Width)
  | fun1 (op : FUn) (m : FMods) (t : FTy)
  | cvtFromF8x2 (f : F8)
  /-- `clusterlaunchcontrol.query_cancel.is_canceled` of a 128-bit response (§9.7.15.19): 1 if it
  canceled a cluster, 0 if it failed; data (the launch's encoding of responses, `Launch.clcResponse`) -/
  | clcCanceled
  /-- `query_cancel.get_first_ctaid` coordinate `dim` (0, 1, 2: x, y, z) of a 128-bit response: the
  canceled cluster's first CTA's; data -/
  | clcCtaid (dim : Nat)
  | initCell (w : Width)
  | initShared (w : Width)
  /-- the `w`-wide cell at its address (the operand) of shared buffer `buffer`, as the barrier its assert
  is at leaves it (`Spec.KernelBufferAssert`): the assert's value where its domain holds, no instruction -/
  | bufferCell (buffer : Nat) (w : Width)
  /-- the exact value of the e2m1 code in the low 4 bits, as fp16: a spec's symbol, no instruction -/
  | e2m1Value
  /-- an exact real operation of a spec (`RUn`), no instruction -/
  | real (op : RUn)
  /-- an exact real's integer by integer rounding `r` (`FP.roundInt`: `rz` toward 0, `rn` to the nearest, even
  on a tie, `rm` `⌊x⌋`, `rp` `⌈x⌉`): a spec's `Int.floor` and `Int.ceil`, and a `cvt`'s integer rounding read
  exactly (`KernelToSpec.exactConversions`), no instruction -/
  | roundInt (r : IRnd)
  /-- the element of a spec's tensor `tensor` (an input's, the state's, a size) of type `ty` at the
  indices its operand lists (`Fn2.idxCons`, ending in `0`), no instruction -/
  | specElem (tensor : String) (ty : SpecElemTy)
  /-- the `w`-wide cell of global memory at exit at an address (a lowered spec's post), no instruction -/
  | finalCell (w : Width)
  /-- the exact real a cell holds as a float of format `F` (a lowered spec's reading of memory,
  `SrcType.decode`): none where it holds another format or an integer; no instruction -/
  | decodeFloat (F : Spec.Numerics.FloatFormat)
  /-- 1 where the cell of global memory starting at an address is the same at exit as at launch (a
  lowered spec's frame), no instruction -/
  | cellUnchanged
  /-- the number of the buffer of the launch the byte at an address is of at launch (a lowered spec's
  buffers apart, `Statement.ownedCells`), no instruction -/
  | byteOwner
  /-- coordinate `level` of the element of output view `view` whose cell holds the byte at an address
  (a lowered spec's outputs' places one to one, `Statement.ownedCells`), no instruction -/
  | byteCoord (view level : Nat)
  /-- the index `blockIdx.x` of a CTA whose values at the asserts' instructions `sites` (each the CTA's,
  `Fn2.cutValue` of its thread 0) are the operand's, a list of them (`Fn2.idxCons`): a scheduler's cover
  of its tiles (`Spec.KernelCover`), any such CTA's, below `2^31`; no instruction -/
  | cover (sites : List Nat)
  /-- the iteration of the loop holding the asserts' instructions `sites` at which the CTA a cover names
  (`Fn1.cover`, at the same operand) computes the operand's values, a cover's values per iteration
  (`Spec.KernelCover.perIteration`: a persistent scheduler's tile loop), not below 0; no instruction -/
  | coverIter (sites : List Nat)
  /-- over a loop holding loops (`HB.nestAbstract`): the sum of function `key`'s weights over the iterations
  before its operand, an uninterpreted function whose recurrence the obligation states; no instruction -/
  | nestSum (key : Nat)
  /-- the value an assert's instruction at `site` computes, its operand itself (`Spec.KernelAssert.exactRange`): the
  same in both readings; what the assert says of its exact value an assumption of the error analysis where it is
  read (`ErrorBound`'s); no instruction -/
  | assumed (site : Nat)
  /-- over a loop holding loops (`HB.roundHit`): the iteration of loop `site` whose rounds hold its operand `x`,
  function `key`'s sums `S` from 0 on: an uninterpreted function, with `0 ≤ x < S n → S k ≤ x < S (k + 1)` (`k`
  it, `DLF.prefixSum_interval`) where the obligation reads it; no instruction -/
  | nestTile (key site : Nat)
  /-- a map the source names (Assert.design.md §3.7, `Spec.swizzle b m s`): CuTe's `Swizzle<B, M, S>::apply`
  (`cute/swizzle.hpp:76–78`), `x ^ ((x & yyy_msk) >> S)`, `yyy_msk` the `B` bits from `M + max(0, S)`, an assert's exact
  cut of the register its line computes. Exact over bit-vectors (its formula); over the integers an uninterpreted
  function with its lemma's instances (one to one on the naturals, the bits it does not touch kept, `swizzleFacts`) -/
  | swizzle (b m : Nat) (s : Int)
  deriving DecidableEq, Repr

/-- The values of `Fn1.swizzle b m s` at the values `[lo, hi]` (`0 ≤ lo`): the bits it changes are below `t = M + B +
max(0, -S)` (the moved field, `[M, M + B)` for `S ≥ 0`, `[M - S, M - S + B)` below 0), those from `t` up kept, so
its value lies in `[⌊lo / 2^t⌋ 2^t, ⌊hi / 2^t⌋ 2^t + 2^t - 1]`; none where `lo` is negative. -/
def swizzleRange (b m : Nat) (s : Int) (lo hi : Int) : Option (Int × Int) :=
  if lo < 0 then none else
    let p : Int := 2 ^ (m + b + (if s < 0 then s.natAbs else 0))
    some (lo / p * p, hi / p * p + p - 1)

/-- Binary functions. The data symbols: `fbin` (its instruction's modifiers recorded whole), `cvtPack`,
and `fsetp c u t hi`, a float comparison of the low halves (or of scalars), or with `hi` of the high
halves, `u` an unordered one (true where an operand is a NaN, `FP.setp`); `mmaAcc`, a tensor-core product's result, and `mmaSum`, an addition inside its accumulation;
`initElem t w`: the `w`-wide initial cell of element `(i, j)` of tensor `t` (of a tensor of more
dimensions, `j` the list of the others, `Fn2.idxCons`). -/
inductive Fn2 where
  | ibin (op : IBin) (t : ITy)
  | shl (t : ITy)
  | shr (t : ITy)
  | mulWide (t : ITy)
  | setp (c : Cmp) (t : ITy)
  | pbin (op : PBin)
  | pack (p : PackTy)
  | addx2 (sub : Bool)
  | fbin (op : FBin) (m : FMods) (t : FTy)
  | fsetp (c : Cmp) (unordered : Bool) (t : FTy) (hi : Bool)
  | cvtPack (t : FTy)
  /-- two f32 values rounded to fp8 `f` and packed (`cvt.rn.satfinite`), the first in the upper byte -/
  | cvtToF8x2 (f : F8)
  /-- `mma.sync`'s result: its C plus its dot product, accumulated together; its value `add.f32`'s -/
  | mmaAcc
  /-- an addition inside `mma.sync`'s dot product (its partial sums): its value `add.f32`'s, no
  instruction of the kernel rounding there -/
  | mmaSum
  | initElem (t : TensorRef) (w : Width)
  /-- what the read at instruction `site` (its `part`-th) of group `g` gets in thread `t` at iteration
  `k`, its operands: the name of its resolution's definition (`Check.ResolveState.defs`), no
  instruction -/
  | readOf (g site part : Nat)
  /-- what the read at instruction `site` (its `part`-th) gets in thread `t` at iteration `k` (of the
  loop at depth 0 holding it), its operands: the read (`Var.memRead`) in another lane of the warp (a
  collective's operand there) or at an iteration a loop's exit names (its last), data, no instruction -/
  | readIn (site part : Nat)
  /-- the value of data register `(c, i)` of thread `t` at the start of iteration `k` of the loop at
  instruction `site` (at its trip count: after the loop), carried from iteration to iteration
  without a closed form: its loop's fold (`LoopFold`), no instruction -/
  | carried (site c i : Nat)
  /-- an exact real operation of a spec (`RBin`), no instruction -/
  | real (op : RBin)
  /-- a comparison of a spec's exact reals, 1 where it holds, no instruction -/
  | realCmp (c : Cmp)
  /-- a list of indices, its first and the rest (`0` the empty list): a spec element's operand -/
  | idxCons
  /-- an operation of a spec on mathematical integers of type `t` (`ZBin`), no instruction -/
  | zbin (op : ZBin) (t : ZTy)
  /-- a comparison of a spec's mathematical integers, 1 where it holds, no instruction -/
  | zcmp (c : Cmp)
  /-- how many times the thread of the operands (its CTA's index packed, its index, `ofThread`) runs
  the body of the loop without synchronization at instruction `site`, whose trip count has no form (it
  stops on data): any number, the thread's own; no instruction -/
  | tripsOf (site : Nat)
  /-- the `w`-bit value the thread of the operands (its CTA's index packed, its index, `ofThread`)
  computes at instruction `site`, an assert's (`Spec.KernelAssert`): any value, the thread's own, what
  the assert says of it stated where it is read (a cut); no instruction -/
  | cutValue (site : Nat) (w : Width)
  deriving DecidableEq, Repr

/-- Ternary functions; `selp c a b` is `a` if `c` holds, else `b`. The data symbol: `ffma` (its
instruction's modifiers recorded whole). -/
inductive Fn3 where
  | bfe (t : ITy)
  | madLo (t : ITy)
  | madWide (t : ITy)
  | selp
  | prmt
  | ffma (m : FMods) (t : FTy)
  /-- a mixed precision fma, `a` and `b` of format `s`, `c` of `t` -/
  | ffmaMix (m : FMods) (t s : FTy)
  /-- element `n` of multiplicand `which` (0 for A, 1 for B) of group `g`'s tensor-core instruction at `site` (a
  wgmma's; an `mma.sync`'s A, `Resolve.mmaOperandA`), in thread `t` at iteration `k` (applied to `t`, `k`, `n`): a
  call of its definition, inside the resolution only -/
  | wgElemOf (g site which : Nat)
  /-- read family `f` of the read instruction at `site` of group `g` (`Check.ReadFamily`: its parts one
  definition in its indices) in thread `t` at iteration `k` at the indices `i` (applied to `t`, `k`, `i`;
  `i` its indices a list, `Fn2.idxCons`, the family's order): a call of the family's definition, its
  indices `i`'s, no instruction -/
  | familyReadOf (g site f : Nat)
  /-- `⨁ lo ≤ j < hi, body` (applied to `lo`, `hi`, `body`), `j` the bound index `Var.bound k` in
  `body` and `⨁` monoid `op`: a spec's sums, maxima and quantifiers over a range, no instruction -/
  | reduce (op : RedOp) (k : Nat)
  /-- `body` with its holes `hx` and `hy` (`Var.hole`) filled by `a` and `b` (applied to `body`, `a`, `b`), the holes
  bound in it: a term built once with two holes and used at many pairs of terms, one node a use (Resolve's order
  between two accesses at their two instances, `resolveByOrder`'s `hb`). Its value is `body`'s where the holes take
  `a`'s and `b`'s values: a script defines `body` once, a function of the two (`SmtBv.shared`). `SymTerm.eval` gives it
  none for now (a query's `Holds` claims nothing where its claim reaches one): its value there and the meta-theory's
  case (`evalVal_of_eval`, an induction over the valuation) later, the user, 2026-11-22. -/
  | substHoles (hx hy : Nat)
  deriving DecidableEq, Repr

deriving instance Hashable for Basic, Width, ITy, IUn, IBin, Cmp, PBin, PackTy, IRnd, FTy, CTy, FBin, FUn, F8, FRnd,
  FMods, Fn1, Fn2, Fn3

/-- Modifiers as a term records them: `.rn` written out is the default, rounding to nearest even. -/
def _root_.PtxSem.Semantics.FMods.recorded (m : FMods) : FMods :=
  if m.rnd = some .rn then { m with rnd := none } else m

def Fn1.isData : Fn1 → Bool
  | .cvtData .. | .fun1 .. | .cvtFromF8x2 _ | .clcCanceled | .clcCtaid _ | .initCell _ | .initShared _ | .bufferCell .. | .e2m1Value | .real _ | .roundInt _
  | .specElem .. | .finalCell _ | .decodeFloat _ | .cellUnchanged | .byteOwner | .byteCoord .. => true
  | _ => false

/-- An uninterpreted function of a goal's statement (`nestSum`, `nestTile`): no value of its own, so an application of
it to a number stays an application (the obligation's facts say what it is there), never a value read as unknown. -/
def Fn1.uninterpreted : Fn1 → Bool
  | .nestSum _ | .nestTile .. | .swizzle .. => true
  | _ => false

def Fn2.isData : Fn2 → Bool
  | .fbin .. | .fsetp .. | .cvtPack _ | .cvtToF8x2 _ | .mmaAcc | .mmaSum | .initElem .. | .readOf .. | .readIn .. | .carried ..
  | .real _ | .realCmp _ | .idxCons | .zbin .. | .zcmp _ => true
  | _ => false

/-- Whether `f` is a mathematical integer operation (`zbin`) or comparison (`zcmp`): a data symbol with an integer
value (`Fn2.eval`, `ZBin.evalInt`, a comparison's `0` or `1`), the integers' of a spec or of the tool's own floor
quotient and remainder. -/
def Fn2.isMathInteger : Fn2 → Bool
  | .zbin .. | .zcmp _ => true
  | _ => false

def Fn3.isData : Fn3 → Bool
  | .ffma .. | .ffmaMix .. | .wgElemOf .. | .familyReadOf .. | .reduce .. => true
  | _ => false

/-- A data symbol whose value is the launch's (`dependsOnRun`): a cell of memory at launch (`initCell`, a load's of a
cell unwritten while the kernel runs) and the spec's element (`specElem`, its inputs' and sizes'). -/
def Fn1.ofLaunch : Fn1 → Bool
  | .initCell _ | .specElem .. => true
  | _ => false

/-- A data symbol whose value is its operands' (`dependsOnRun`): the mathematical integers' operations and
comparisons (`zbin`, `zcmp`), an index's list (`idxCons`). -/
def Fn2.ofOperands : Fn2 → Bool
  | .zbin .. | .zcmp _ | .idxCons => true
  | _ => false

inductive SymTerm where
  | const (z : ℤ)
  | var (v : Var)
  | app1 (f : Fn1) (a : SymTerm)
  | app2 (f : Fn2) (a b : SymTerm)
  | app3 (f : Fn3) (a b c : SymTerm)
  | unknown
with
  /-- `x`'s structural hash, kept in its object (computed once, as it is built): a leaf's `hash`, an
  application's its function's mixed with its operands'. -/
  @[computed_field] structHash : SymTerm → UInt64
    | .const z => mixHash 0 (hash z)
    | .var v => mixHash 1 (hash v)
    | .app1 f a => mixHash (hash f) a.structHash
    | .app2 f a b => mixHash (mixHash (hash f) a.structHash) b.structHash
    | .app3 f a b c => mixHash (mixHash (mixHash (hash f) a.structHash) b.structHash) c.structHash
    | .unknown => 5
deriving Repr, Inhabited, Hashable

/-- A hash of `x`'s structure down to depth `d`, its constants any, a constant added or taken away none, and whatever is
below depth `d` one hash: terms that differ in their constants alone (an offset `0` gone too: `X` beside `X - 6`) or
below depth `d` one hash. An order of a sum's terms that the constants of a family of terms do not change
(`BitForm.sumCanonical`, `Lgg.integersSorted`): FA4 sm90 forward's P·V (2026-11-15), a mask's
`0 - min((X - c) % 8, 2) - ((X - c) / 8) · 2` in an order of its two terms that varied with each key's `c`, and at `c = 0`
(`X` alone). -/
def SymTerm.shapeHashUpTo : Nat → SymTerm → UInt64
  | 0, _ => 3
  | _, .const _ => 7
  | _, .var v => hash v
  | _, .unknown => 11
  | d + 1, .app2 (.ibin .add _) a (.const _) | d + 1, .app2 (.ibin .add _) (.const _) a
  | d + 1, .app2 (.ibin .sub _) a (.const _) | d + 1, .app2 (.zbin .add _) a (.const _)
  | d + 1, .app2 (.zbin .add _) (.const _) a | d + 1, .app2 (.zbin .sub _) a (.const _) => shapeHashUpTo (d + 1) a
  | d + 1, .app1 f a => mixHash (hash f) (shapeHashUpTo d a)
  | d + 1, .app2 f a b => mixHash (mixHash (hash f) (shapeHashUpTo d a)) (shapeHashUpTo d b)
  | d + 1, .app3 f a b c => mixHash (mixHash (mixHash (hash f) (shapeHashUpTo d a)) (shapeHashUpTo d b)) (shapeHashUpTo d c)

/-- `a` before `b` in an order of terms its constants do not change down to depth `6` (`shapeHashUpTo`), terms of one
shape there by their structure (`structHash`). -/
def SymTerm.shapeFirst (a b : SymTerm) : Bool :=
  let (sa, sb) := (a.shapeHashUpTo 6, b.shapeHashUpTo 6)
  sa < sb || (sa == sb && a.structHash < b.structHash)

/-- Structural equality of terms at run time, each pair of objects compared once (a table of the pairs
compared, by address): two terms built apart, each sharing its subterms within itself but not with the
other, are walked as DAGs, not as their exponentially larger trees (FA3 FwdCombine varlen: one store's
value in two groups' traces, compared by `mk3`'s `selp c v v`). The same object is the same term, terms of
different structural hashes differ at once. -/
unsafe def SymTerm.eqByPairs (a b : SymTerm) : Bool :=
  if ptrAddrUnsafe a == ptrAddrUnsafe b then true
  else if a.structHash != b.structHash then false
  else (go a b).run' {}
where
  go (a b : SymTerm) : StateM (Std.HashMap (USize × USize) Bool) Bool := do
    if ptrAddrUnsafe a == ptrAddrUnsafe b then return true
    if a.structHash != b.structHash then return false
    let key := (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if let some r := (← get)[key]? then return r
    let r ← match a, b with
      | .const x, .const y => pure (x == y)
      | .var v, .var w => pure (decide (v = w))
      | .unknown, .unknown => pure true
      | .app1 f x, .app1 g y => if decide (f = g) then go x y else pure false
      | .app2 f x y, .app2 g u v => if decide (f = g) then (do pure ((← go x u) && (← go y v))) else pure false
      | .app3 f x y z, .app3 g u v w =>
        if decide (f = g) then (do pure ((← go x u) && (← go y v) && (← go z w))) else pure false
      | _, _ => pure false
    modify (·.insert key r)
    return r

/-- `decEqShared` at run time: `eqByPairs`, its proofs erased. -/
unsafe def SymTerm.decEqByPairs (a b : SymTerm) : Decidable (a = b) :=
  if SymTerm.eqByPairs a b then .isTrue lcProof else .isFalse lcProof

/-- Structural equality of terms, each pair of subterms compared as objects first (the same object is
the same term): terms share their subterms, which a plain structural comparison walks again and
again. Terms of different structural hashes differ at once; else the operands are compared in turn, up
to the first that differs. Run as `decEqByPairs` (each pair of objects once). -/
@[implemented_by SymTerm.decEqByPairs]
def SymTerm.decEqShared (a b : SymTerm) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ => if hh : a.structHash ≠ b.structHash then isFalse fun e => hh (e ▸ rfl) else
    match a, b with
    | .const x, .const y => if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => h (SymTerm.const.inj e)
    | .var v, .var w => if h : v = w then isTrue (h ▸ rfl) else isFalse fun e => h (SymTerm.var.inj e)
    | .unknown, .unknown => isTrue rfl
    | .app1 f x, .app1 g y =>
      if hf : f = g then
        match SymTerm.decEqShared x y with
        | isTrue hx => isTrue (hf ▸ hx ▸ rfl)
        | isFalse hx => isFalse fun e => hx (SymTerm.app1.inj e).2
      else isFalse fun e => hf (SymTerm.app1.inj e).1
    | .app2 f x y, .app2 g u v =>
      if hf : f = g then
        match SymTerm.decEqShared x u with
        | isFalse hx => isFalse fun e => hx (SymTerm.app2.inj e).2.1
        | isTrue hx => match SymTerm.decEqShared y v with
          | isTrue hy => isTrue (hf ▸ hx ▸ hy ▸ rfl)
          | isFalse hy => isFalse fun e => hy (SymTerm.app2.inj e).2.2
      else isFalse fun e => hf (SymTerm.app2.inj e).1
    | .app3 f x y z, .app3 g u v w =>
      if hf : f = g then
        match SymTerm.decEqShared x u with
        | isFalse hx => isFalse fun e => hx (SymTerm.app3.inj e).2.1
        | isTrue hx => match SymTerm.decEqShared y v with
          | isFalse hy => isFalse fun e => hy (SymTerm.app3.inj e).2.2.1
          | isTrue hy => match SymTerm.decEqShared z w with
            | isTrue hz => isTrue (hf ▸ hx ▸ hy ▸ hz ▸ rfl)
            | isFalse hz => isFalse fun e => hz (SymTerm.app3.inj e).2.2.2
      else isFalse fun e => hf (SymTerm.app3.inj e).1
    | .const _, .var _ | .const _, .unknown | .const _, .app1 .. | .const _, .app2 .. | .const _, .app3 ..
    | .var _, .const _ | .var _, .unknown | .var _, .app1 .. | .var _, .app2 .. | .var _, .app3 ..
    | .unknown, .const _ | .unknown, .var _ | .unknown, .app1 .. | .unknown, .app2 .. | .unknown, .app3 ..
    | .app1 .., .const _ | .app1 .., .var _ | .app1 .., .unknown | .app1 .., .app2 .. | .app1 .., .app3 ..
    | .app2 .., .const _ | .app2 .., .var _ | .app2 .., .unknown | .app2 .., .app1 .. | .app2 .., .app3 ..
    | .app3 .., .const _ | .app3 .., .var _ | .app3 .., .unknown | .app3 .., .app1 .. | .app3 .., .app2 .. =>
      isFalse fun e => by cases e

instance : DecidableEq SymTerm := SymTerm.decEqShared

def Fn1.eval : Fn1 → ℤ → Option ℤ
  | .iun op t, x => some ((match op with | .neg => -x | .abs => |t.read x| | .not => -x - 1) % 2 ^ t.width.bits)
  | .popc t, x => some ((List.range t.width.bits).countP (bitsOf t.width x).testBit)
  | .cvt ss st sd dt dw, x =>
    let z := x % 2 ^ st.bits
    let r := (if ss then toSigned st z else z) % 2 ^ dt.bits
    some ((if sd ∧ dw ≠ dt then toSigned dt r else r) % 2 ^ dw.bits)
  | .lo p, x => some (x % 2 ^ p.part.bits)
  | .hi p, x => some (x / 2 ^ p.part.bits % 2 ^ p.part.bits)
  | .pnot, x => some (1 - x)
  | .cvtData .., _ | .fun1 .., _ | .cvtFromF8x2 _, _ | .clcCanceled, _ | .clcCtaid _, _ | .initCell _, _ | .initShared _, _ | .bufferCell .., _ | .e2m1Value, _
  | .real _, _ | .roundInt _, _ | .specElem .., _ | .finalCell _, _ | .decodeFloat _, _ | .cellUnchanged, _ | .byteOwner, _ | .byteCoord .., _ | .cover _, _ | .coverIter _, _
  | .nestSum _, _ | .nestTile .., _ | .swizzle .., _ => none
  | .assumed _, x => some x

/-- Type `t`'s values: all of `ℤ`, or from 0. -/
def ZTy.holds : ZTy → ℤ → Bool
  | .int, _ => true
  | .nat, z => 0 ≤ z

/-- A spec's operation on mathematical integers of type `t`, as Lean's at `ℤ` or `ℕ`: none on an
operand the type does not hold. -/
def ZBin.evalInt (op : ZBin) (t : ZTy) (a b : ℤ) : Option ℤ :=
  if !(t.holds a && t.holds b) then none else
  match op with
  | .add => some (a + b)
  | .sub => some (match t with | .int => a - b | .nat => Max.max (a - b) 0)
  | .mul => some (a * b)
  | .ediv => some (a / b)
  | .emod => some (a % b)
  | .tdiv => if b = 0 then none else some (a.tdiv b)
  | .tmod => if b = 0 then none else some (a.tmod b)
  | .min => some (Min.min a b)
  | .max => some (Max.max a b)
  | .pow => if b < 0 then none else some (a ^ b.toNat)

/-- `f` at `x` under the variables' values `env`: the cell of memory at launch `initCell w` reads at
address `x` the value `env` gives that cell (`Var.initCell`), the other symbols their value `Fn1.eval`. -/
@[simp] def Fn1.evalIn (env : Var → Option ℤ) : Fn1 → ℤ → Option ℤ
  | .initCell w, x => env (.initCell x w)
  | f, x => f.eval x

def Fn2.eval : Fn2 → ℤ → ℤ → Option ℤ
  | .ibin op t, x, y => (op.eval t (t.read x) (t.read y)).map (· % 2 ^ t.width.bits)
  | .shl t, x, n => some (x * 2 ^ (min n.toNat t.width.bits) % 2 ^ t.width.bits)
  | .shr t, x, n => some (t.read x / 2 ^ (min n.toNat t.width.bits) % 2 ^ t.width.bits)
  | .mulWide t, x, y => if t.width = .w64 then none else some (t.read x * t.read y % 2 ^ t.width.dbl.bits)
  | .setp c t, x, y =>
    let (x, y) := if t.basic = .s then (toSigned t.width x, toSigned t.width y) else (x, y)
    some (if c.eval x y then 1 else 0)
  | .pbin op, x, y =>
    let (a, b) := (x == 1, y == 1)
    some (if (match op with | .and => a && b | .or => a || b | .xor => a != b) then 1 else 0)
  | .pack p, lo, hi => some (lo % 2 ^ p.part.bits + hi % 2 ^ p.part.bits * 2 ^ p.part.bits)
  | .addx2 s, x, y => some ((addHalves s (bitsOf .w32 x) (bitsOf .w32 y) : ℕ) % 2 ^ 32)
  -- (a mathematical integer operation, the tool's own or a spec's: Lean's at `ℤ` or `ℕ`, `ZBin.evalInt`)
  | .zbin op t, x, y => op.evalInt t x y
  -- (a comparison of mathematical integers: an assert's premise at an instance's constants, `128 = 128`, folded)
  | .zcmp c, x, y => some (if c.eval x y then 1 else 0)
  | .fbin .., _, _ | .fsetp .., _, _ | .cvtPack _, _, _ | .cvtToF8x2 _, _, _ | .mmaAcc, _, _ | .mmaSum, _, _
  | .initElem .., _, _ | .readOf .., _, _ | .readIn .., _, _ | .carried .., _, _ | .real _, _, _ | .realCmp _, _, _ | .idxCons, _, _
  | .tripsOf _, _, _ | .cutValue .., _, _ => none

def Fn3.eval : Fn3 → ℤ → ℤ → ℤ → Option ℤ
  | .bfe t, a, p, l => some (Semantics.bfe t (bitsOf t.width a) (p.toNat % 256) (l.toNat % 256) % 2 ^ t.width.bits)
  | .madLo t, a, b, c => some ((a * b + c) % 2 ^ t.width.bits)
  | .madWide t, a, b, c =>
    if t.width = .w64 then none else some ((t.read a * t.read b + c) % 2 ^ t.width.dbl.bits)
  | .selp, c, a, b => some (if c = 1 then a else b)
  | .prmt, a, b, c => some ((prmtBits (bitsOf .w32 a) (bitsOf .w32 b) (bitsOf .w32 c) : ℕ) % 2 ^ 32)
  | .ffma .., _, _, _ | .ffmaMix .., _, _, _ | .wgElemOf .., _, _, _ | .familyReadOf .., _, _, _ | .reduce .., _, _, _
  | .substHoles .., _, _, _ => none

/-- Whether `f` gives every integer a value (`Fn1.eval` defined everywhere: no data symbol, no cell of memory at launch). -/
def Fn1.valued : Fn1 → Bool
  | .iun .. | .popc _ | .cvt .. | .lo _ | .hi _ | .pnot | .assumed _ => true
  | _ => false

/-- Whether `f` gives every two integers a value (no division, no 64-bit wide product, no data symbol). -/
def Fn2.valued : Fn2 → Bool
  | .ibin op _ => match op with | .div | .rem => false | _ => true
  | .mulWide t => match t.width with | .w64 => false | _ => true
  | .shl _ | .shr _ | .setp .. | .pbin _ | .pack _ | .addx2 _ => true
  | _ => false

/-- Whether `f` gives every three integers a value (a choice, by its taken branch's). -/
def Fn3.valued : Fn3 → Bool
  | .bfe _ | .madLo _ | .prmt | .selp => true
  | .madWide t => match t.width with | .w64 => false | _ => true
  | _ => false

/-- An optional value as a computation that may have none (a memoized walk's step that fails). -/
@[inline] def _root_.OptionT.ofOption {α : Type} {m : Type → Type} [Monad m] (o : Option α) : OptionT m α :=
  OptionT.mk (pure o)

namespace SymTerm

unsafe def addrImpl (x : SymTerm) : USize := ptrAddrUnsafe x

/-- A term's address as an object. Terms share their subterms: a table keyed by it handles each
shared subterm once (each table keeps the terms it keys, so no address is reused while a key). -/
@[implemented_by addrImpl] opaque addr (x : SymTerm) : USize

/-- Results by the terms' objects, each term kept with its result. -/
abbrev Memo (α : Type) := Std.HashMap USize (SymTerm × α)

/-- `hashTree`, each shared subterm hashed once (memoized by object): its value `hashTree`'s, its cost
the term's objects, not its tree's. -/
partial def hashShared (x : SymTerm) : UInt64 := (go x).run' {}
where
  go (x : SymTerm) : StateM (Std.HashMap USize (SymTerm × UInt64)) UInt64 := do
    match x with
    | .const z => return mixHash 0 (hash z)
    | .var v => return mixHash 1 (hash v)
    | .unknown => return 5
    | _ => pure ()
    if let some (_, h) := (← get)[x.addr]? then return h
    let h ← match x with
      | .app1 f a => do pure (mixHash (mixHash 2 (hash f)) (← go a))
      | .app2 f a b => do pure (mixHash (mixHash (mixHash 3 (hash f)) (← go a)) (← go b))
      | .app3 f a b c => do pure (mixHash (mixHash (mixHash (mixHash 4 (hash f)) (← go a)) (← go b)) (← go c))
      | _ => pure 0
    modify (·.insert x.addr (x, h))
    return h

/-- A term's structural hash, as `deriving Hashable` writes it (each constructor's index mixed with its
fields' hashes in order: a name made of a hash the same as before), computed with each shared subterm
once (`hashShared`; a tree walk of a shared term is exponential in its depth). -/
@[implemented_by hashShared]
def hashTree : SymTerm → UInt64
  | .const z => mixHash 0 (hash z)
  | .var v => mixHash 1 (hash v)
  | .app1 f a => mixHash (mixHash 2 (hash f)) (hashTree a)
  | .app2 f a b => mixHash (mixHash (mixHash 3 (hash f)) (hashTree a)) (hashTree b)
  | .app3 f a b c => mixHash (mixHash (mixHash (mixHash 4 (hash f)) (hashTree a)) (hashTree b)) (hashTree c)
  | .unknown => 5

instance : Hashable SymTerm := ⟨SymTerm.structHash⟩

/-- `k`'s result for `x`, computed once for its object. -/
@[inline] def memo {α : Type} {m : Type → Type} [Monad m] [MonadStateOf (Memo α) m] (x : SymTerm) (k : m α) :
    m α := do
  if let some (_, r) := (← getThe (Memo α))[x.addr]? then return r
  let r ← k
  modifyThe (Memo α) (·.insert x.addr (x, r))
  pure r

/-- `x`'s structural hash (`structHash`, computed once at allocation in O(1)): the same for terms of one
structure, with zero DAG traversal or heap allocation. -/
@[inline] def fingerprint (x : SymTerm) : UInt64 := x.structHash

/-- Whether binary operations `f` and `g` give the same bits of the same operands: one operation, or
one integer operation of one width but for its type's signedness, which its result does not depend
on (`add`, `sub`, `mul.lo`, the bitwise operations, `shl`). -/
def sameBitsOp (f g : Fn2) : Bool :=
  f == g || match f, g with
    | .ibin o t, .ibin o' t' => o == o' && t.width == t'.width && [IBin.add, .sub, .mulLo, .and, .or, .xor].contains o
    | .shl t, .shl t' => t.width == t'.width
    | _, _ => false

/-- `fingerprint`'s step (`structHash`, O(1)). -/
@[inline] def fingerprintM (x : SymTerm) : StateM (Memo UInt64) UInt64 := pure x.structHash

/-- Terms by their structural hashes (`fingerprint`): a set of terms by structure, a term compared
(`==`) only with those of its hash. -/
abbrev FingerprintSet := Std.HashMap UInt64 (List SymTerm)

/-- Whether `x`, of structural hash `h`, is in `s`. -/
def FingerprintSet.containsAt (s : FingerprintSet) (h : UInt64) (x : SymTerm) : Bool :=
  (s.getD h []).any (· == x)

/-- `ts` as a set by structure. -/
def FingerprintSet.ofList (ts : List SymTerm) : FingerprintSet :=
  ts.foldl (fun s t => let h := fingerprint t; s.insert h (t :: s.getD h [])) {}

/-- `xs` without the later copies of a term (`==`), in order: each compared only with those kept of its
structural hash (`fingerprint`, one memo across them), not with every one kept (`List.eraseDups`). -/
def eraseDupsByFingerprint (xs : List SymTerm) : List SymTerm := Id.run do
  let mut memo : Memo UInt64 := {}
  let mut seen : FingerprintSet := {}
  let mut out : Array SymTerm := #[]
  for x in xs do
    let (h, memo') := (fingerprintM x).run memo
    memo := memo'
    unless seen.containsAt h x do
      seen := seen.insert h (x :: seen.getD h [])
      out := out.push x
  return out.toList

/-- Leaves and unlike heads can be compared without allocating a DAG memo table (with `bits`, binary
operations of the same bits alike, `sameBitsOp`). -/
private def immediateEq? (bits : Bool) : SymTerm → SymTerm → Option Bool
  | .app1 f _, .app1 g _ => if f == g then none else some false
  | .app2 f _ _, .app2 g _ _ => if f == g || bits && sameBitsOp f g then none else some false
  | .app3 f _ _ _, .app3 g _ _ _ => if f == g then none else some false
  | .app1 .., _ | .app2 .., _ | .app3 .., _ => some false
  | _, .app1 .. | _, .app2 .. | _, .app3 .. => some false
  | x, y => some (x == y)

/-- Whether `x` and `y` are one term, structurally, each pair of their objects compared once (one
object at once: a term shared with itself); with `bits`, an integer operation's type's signedness
ignored where its result does not depend on it (`sameBitsOp`). Without `bits`, terms of different
structural hashes differ at once (`structHash`, kept in the object: one structure, one hash), as
`eqByPairs` has it: a comparison of terms of one head that differ deep below is not walked down to
where they differ (FA3 FwdCombine kLogMaxSplits 7: a node's lookup among a write's reads, `readsInfRange`,
at every node of an estimate). -/
partial def sameAsWith (bits : Bool) (x y : SymTerm) : Bool :=
  if x.addr == y.addr then true
  else if !bits && x.structHash != y.structHash then false
  else match immediateEq? bits x y with
    | some r => r
    | none => (go x y).run' {}
where
  go (x y : SymTerm) : StateM (Std.HashMap (USize × USize) Bool) Bool := do
    if x.addr == y.addr then return true
    if !bits && x.structHash != y.structHash then return false
    if let some r := immediateEq? bits x y then return r
    if let some r := (← get)[(x.addr, y.addr)]? then return r
    let r ← match x, y with
      | .app1 f a, .app1 g b => if f == g then go a b else pure false
      | .app2 f a b, .app2 g c d =>
        if f == g || bits && sameBitsOp f g then (do pure ((← go a c) && (← go b d))) else pure false
      | .app3 f a b c, .app3 g d e h => if f == g then (do pure ((← go a d) && (← go b e) && (← go c h))) else pure false
      | .app1 .., _ | .app2 .., _ | .app3 .., _ => pure false
      | _, .app1 .. | _, .app2 .. | _, .app3 .. => pure false
      | x, y => pure (x == y)
    modify (·.insert (x.addr, y.addr) r)
    return r

/-- Whether `x` and `y` are one term, structurally (`sameAsWith`, every operation compared whole). -/
def sameAs (x y : SymTerm) : Bool := sameAsWith false x y

/-- `sameAsWith`'s step, its memo of pairs of objects threaded through a caller's (a pass that compares many terms
sharing their objects: each pair compared once across them all). -/
def sameAsM (bits : Bool) (x y : SymTerm) : StateM (Std.HashMap (USize × USize) Bool) Bool := sameAsWith.go bits x y

/-- Boolean structural equality, implemented by the exact comparison memoized by pairs of nodes.
The logical definition remains ordinary decidable equality; runtime comparisons of two shared
DAGs visit each pair once instead of unfolding their exponentially larger trees. -/
@[implemented_by sameAs]
def beqShared (x y : SymTerm) : Bool := decide (x = y)

instance : BEq SymTerm := ⟨beqShared⟩

instance : LawfulBEq SymTerm where
  rfl := by intro x; change decide (x = x) = true; exact decide_eq_true rfl
  eq_of_beq := by intro x y h; change decide (x = y) = true at h; exact of_decide_eq_true h

/-- `eval`, each shared subterm valued once. -/
def evalShared (env : Var → Option ℤ) (x : SymTerm) : Option ℤ :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo (Option ℤ)) (Option ℤ) := match x with
    | .const z => pure (some z)
    | .var v => pure (env v)
    | .app1 f a => memo x do pure ((← go a).bind (f.evalIn env))
    | .app2 f a b => memo x do
      let some u ← go a | pure none
      let some v ← go b | pure none
      pure (f.eval u v)
    | .app3 .selp c a b => memo x do
      let some cv ← go c | pure none
      if cv = 1 then go a else go b
    | .app3 f a b c => memo x do
      let some u ← go a | pure none
      let some v ← go b | pure none
      let some w ← go c | pure none
      pure (f.eval u v w)
    | .unknown => pure none

/-- The value under an assignment of the variables; `none` if it reaches `unknown` or an unassigned
variable (a `selp` evaluates only the operand it picks). -/
@[implemented_by evalShared]
def eval (env : Var → Option ℤ) : SymTerm → Option ℤ
  | .const z => some z
  | .var v => env v
  | .app1 f a => do f.evalIn env (← a.eval env)
  | .app2 f a b => do f.eval (← a.eval env) (← b.eval env)
  | .app3 .selp c a b => do if (← c.eval env) = 1 then a.eval env else b.eval env
  | .app3 f a b c => do f.eval (← a.eval env) (← b.eval env) (← c.eval env)
  | .unknown => none

/-- The value in thread `t` at iterations `ks` (depth 0 first), the other variables valued by `ρ`. -/
def evalAt (x : SymTerm) (t : Nat) (ks : List Nat := []) (ρ : Var → Option ℤ := fun _ => none) : Option ℤ :=
  x.eval fun | .tid => some t | .iter d => ks[d]?.map Int.ofNat | v => ρ v

/-- `valuesAtThreads` with its table of each subterm's values passed on: one table for several
terms. -/
partial def valuesAtThreadsM (n : Nat) (x : SymTerm) : StateM (Memo (Array (Option ℤ))) (Array (Option ℤ)) :=
  go x
where
  go (x : SymTerm) : StateM (Memo (Array (Option ℤ))) (Array (Option ℤ)) := memo x do
    match x with
    | .const z => pure (Array.replicate n (some z))
    | .var .tid => pure ((Array.range n).map fun (t : Nat) => some (t : ℤ))
    | .var _ | .unknown => pure (Array.replicate n none)
    | .app1 f a => pure ((← go a).map (·.bind f.eval))
    | .app2 f a b => do
      let (u, v) := (← go a, ← go b)
      pure ((u.zip v).map fun (p, q) => do f.eval (← p) (← q))
    | .app3 .selp c a b => do
      let (cs, u, v) := (← go c, ← go a, ← go b)
      pure ((cs.zip (u.zip v)).map fun (k, p, q) => do if (← k) = 1 then p else q)
    | .app3 f a b c => do
      let (u, v, w) := (← go a, ← go b, ← go c)
      pure ((u.zip (v.zip w)).map fun (p, q, r) => do f.eval (← p) (← q) (← r))

/-- `x`'s value at each thread `t < n` (`eval` with the thread index `t`, other variables none), in one
pass: each shared subterm's values once, by thread; a choice's its taken side's at each. -/
def valuesAtThreads (n : Nat) (x : SymTerm) : Array (Option ℤ) :=
  (valuesAtThreadsM n x).run' {}

/-- An object of a term compiled for its values at many points (`rangeOverBox`): its value the same at every point, a
variable of the box (its place), or an operation on the places of its operands, each before it. -/
inductive BoxNode where
  | fixed (v : Option ℤ)
  | var (i : Nat)
  | app1 (f : Fn1) (a : Nat)
  | app2 (f : Fn2) (a b : Nat)
  | app3 (f : Fn3) (a b c : Nat)
  deriving Inhabited

/-- `x`'s least and greatest values at the points of `box` (each variable `v` over `[lo, lo + n)`, the first of a
variable its only one), every other variable none: `eval` at each point, none where it is none at some point or `box`
has no point. `x` is compiled once, each shared object one place: one reading no variable of `box` valued once (a
`selp` whose condition is so, its taken side's), the rest at each point by their places in order, no table. -/
partial def rangeOverBox (box : Array (Var × ℤ × Nat)) (x : SymTerm) : Option (ℤ × ℤ) := Id.run do
  let box := box.foldl (fun acc b => if acc.any (·.1 == b.1) then acc else acc.push b) #[]
  let place (v : Var) : Option Nat := box.findIdx? (·.1 == v)
  -- (an initial cell's value reads the environment at its address: a variable of `box` where it is one)
  let cellInBox := box.any fun | (.initCell .., _) => true | _ => false
  let (root, (_, nodes)) := (compile place cellInBox x).run ({}, #[])
  let fixedAt (i : Nat) : Option (Option ℤ) := match nodes[i]? with | some (.fixed v) => some v | _ => none
  let points := box.foldl (fun n (_, _, c) => n * c) 1
  if points == 0 then return none
  if let some v := fixedAt root then return v.map fun z => (z, z)
  let order := (Array.range nodes.size).filter fun i => (fixedAt i).isNone
  let mut vals : Array (Option ℤ) := nodes.map fun | .fixed v => v | _ => none
  let starts : Array ℤ := box.map (·.2.1)
  let ends : Array ℤ := box.map fun (_, start, count) => start + count
  let mut at_ : Array ℤ := starts
  let mut lo : ℤ := 0
  let mut hi : ℤ := 0
  for p in [0:points] do
    if 0 < p then
      -- (the next point: the last variable fastest, a carry into the one before)
      let mut k := box.size
      let mut carry := true
      while carry && 0 < k do
        k := k - 1
        if at_[k]! + 1 < ends[k]! then
          at_ := at_.set! k (at_[k]! + 1)
          carry := false
        else at_ := at_.set! k starts[k]!
    let here := at_
    let env : Var → Option ℤ := fun v => (place v).map (here[·]!)
    for i in order do
      let r : Option ℤ := match nodes[i]! with
        | .fixed v => v
        | .var j => some here[j]!
        | .app1 f a => vals[a]!.bind (f.evalIn env)
        | .app2 f a b => do f.eval (← vals[a]!) (← vals[b]!)
        | .app3 .selp c a b => do if (← vals[c]!) = 1 then vals[a]! else vals[b]!
        | .app3 f a b c => do f.eval (← vals[a]!) (← vals[b]!) (← vals[c]!)
      vals := vals.set! i r
    let some v := vals[root]! | return none
    if p == 0 then
      lo := v
      hi := v
    else
      lo := min lo v
      hi := max hi v
  return some (lo, hi)
where
  compile (place : Var → Option Nat) (cellInBox : Bool) (x : SymTerm) :
      StateM (Memo Nat × Array BoxNode) Nat := do
    if let some (_, i) := (← get).1[x.addr]? then return i
    let fixedAt (i : Nat) : StateM (Memo Nat × Array BoxNode) (Option (Option ℤ)) := do
      pure (match (← get).2[i]? with | some (.fixed v) => some v | _ => none)
    let push (n : BoxNode) : StateM (Memo Nat × Array BoxNode) Nat := do
      let i := (← get).2.size
      modify fun (m, ns) => (m.insert x.addr (x, i), ns.push n)
      pure i
    match x with
    | .const z => push (.fixed (some z))
    | .unknown => push (.fixed none)
    | .var v => push (match place v with | some j => .var j | none => .fixed none)
    | .app1 f a =>
      let ia ← compile place cellInBox a
      let isCell := match f with | .initCell _ => true | _ => false
      match ← fixedAt ia with
      | some u => if isCell && cellInBox then push (.app1 f ia) else push (.fixed (u.bind (f.evalIn fun _ => none)))
      | none => push (.app1 f ia)
    | .app2 f a b =>
      let ia ← compile place cellInBox a
      let ib ← compile place cellInBox b
      match ← fixedAt ia, ← fixedAt ib with
      | some u, some v => push (.fixed (do f.eval (← u) (← v)))
      | _, _ => push (.app2 f ia ib)
    | .app3 .selp c a b =>
      let ic ← compile place cellInBox c
      match ← fixedAt ic with
      | some k =>
        -- (its condition the same at every point: its taken side, that side alone compiled)
        let i ← match k with
          | some 1 => compile place cellInBox a
          | some _ => compile place cellInBox b
          | none => push (.fixed none)
        modify fun (m, ns) => (m.insert x.addr (x, i), ns)
        pure i
      | none =>
        let ia ← compile place cellInBox a
        let ib ← compile place cellInBox b
        push (.app3 .selp ic ia ib)
    | .app3 f a b c =>
      let ia ← compile place cellInBox a
      let ib ← compile place cellInBox b
      let ic ← compile place cellInBox c
      match ← fixedAt ia, ← fixedAt ib, ← fixedAt ic with
      | some u, some v, some w => push (.fixed (do f.eval (← u) (← v) (← w)))
      | _, _, _ => push (.app3 f ia ib ic)

/-- The low bits of term `x`'s value known 0 (a multiple of `2^k`; 64 where it is 0): of a constant (its
64-bit pattern's), a product, a shift, a sum's least, a mask's most, a choice's sides' least; a packed
pair's low half's, past it its high half's; a half's of its operand's bits there. Each shared subterm
is visited once (`memo`) so deep `selp`/arithmetic DAGs stay linear in DAG size. -/
partial def lowZeroBits (x : SymTerm) : Nat := (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo Nat) Nat := match x with
    | .const z =>
      let n := (z % 2 ^ 64).toNat
      pure (if n == 0 then 64 else (List.range 64).find? (fun k => n.testBit k) |>.getD 64)
    | .app2 (.ibin .mulLo _) a b | .app2 (.mulWide _) a b | .app2 (.zbin .mul _) a b =>
      memo x do pure (min 64 ((← go a) + (← go b)))
    | .app2 (.shl t) a (.const s) => memo x do pure (min t.width.bits ((← go a) + s.toNat))
    -- (a shift right: its operand's bits from `s` on, `x / 2^s`; a signed one reads its operand less `2^w`
    -- where it is at least `2^(w-1)`, a multiple of `2^min(z, w)` only)
    | .app2 (.shr t) a (.const s) => memo x do
      let z ← go a
      let z := if t.basic == .s && z < 64 then min z t.width.bits else z
      pure (if 64 ≤ z then 64 else if s.toNat < z then z - s.toNat else 0)
    | .app2 (.ibin .add _) a b | .app2 (.ibin .sub _) a b | .app2 (.ibin .or _) a b | .app2 (.ibin .xor _) a b
    | .app2 (.zbin .add _) a b | .app2 (.zbin .sub .int) a b =>
      memo x do pure (min (← go a) (← go b))
    | .app2 (.ibin .and _) a b => memo x do pure (max (← go a) (← go b))
    | .app3 .selp _ a b => memo x do pure (min (← go a) (← go b))
    -- (an integer conversion: its operand's low bits, as many as its widths keep; all of them 0, the value 0)
    | .app1 (.cvt _ st _ dt dw) a => memo x do
      let z ← go a
      pure (if min st.bits (min dt.bits dw.bits) ≤ z then 64 else z)
    -- (`Fn1.lo`'s `x % 2^h`, `Fn1.hi`'s `x / 2^h % 2^h`, `Fn2.pack`'s `lo % 2^h + hi % 2^h · 2^h`)
    | .app1 (.lo p) a => memo x do
      let z ← go a
      pure (if p.part.bits ≤ z then 64 else z)
    | .app1 (.hi p) a => memo x do
      let (z, h) := (← go a, p.part.bits)
      pure (if 2 * h ≤ z then 64 else if h < z then z - h else 0)
    | .app2 (.pack p) a b => memo x do
      let (za, h) := (← go a, p.part.bits)
      if za < h then pure za else
      let zb ← go b
      pure (if h ≤ zb then 64 else h + zb)
    | _ => pure 0

/-- Whether every value of `x` is nonnegative: a constant at least 0, an integer instruction's result
(reduced modulo `2^bits`). -/
def nonnegValue : SymTerm → Bool
  | .const z => decide (0 ≤ z)
  | .app2 (.ibin _ _) _ _ | .app2 (.shl _) _ _ | .app2 (.shr _) _ _ | .app2 (.mulWide _) _ _ => true
  | _ => false

/-- The width of an integer value `x` computes where its operation gives it one: a machine operation's (its type's),
a conversion's destination, an assert's cut value's. -/
def intWidth? : SymTerm → Option Width
  | .app2 (.ibin _ t) _ _ | .app2 (.shl t) _ _ | .app2 (.shr t) _ _ | .app1 (.iun _ t) _ => some t.width
  | .app1 (.cvt _ _ _ _ dw) _ => some dw
  | .app2 (.cutValue _ w) _ _ => some w
  | _ => none

/-- Constant folding (a predicate `and` with 0, `or` with 1, decided by that operand); an operand
that is `unknown` otherwise makes the result `unknown`. A data symbol, without an integer value,
stays on its constants. -/
def mk2 (f : Fn2) (a b : SymTerm) : SymTerm :=
  match f, a, b with
  | f, .const x, .const y =>
    match f.eval x y with | some z => .const z | none => if f.isData then .app2 f (.const x) (.const y) else .unknown
  | .pbin .and, .const 0, _ | .pbin .and, _, .const 0 => .const 0
  | .pbin .or, .const 1, _ | .pbin .or, _, .const 1 => .const 1
  | .pbin .and, .const 1, c | .pbin .and, c, .const 1 | .pbin .or, .const 0, c | .pbin .or, c, .const 0 => c
  -- (a pair of one half of no value, a register never written: the other half still its half's, as a
  -- `lo` or `hi` of it reads)
  -- (a pack of one value's two halves: that value, a `q` register's (`mov.b64 {lo, hi}, x` then `mov.b64 d, {lo, hi}`, the
  -- halves moved on their own between: FA4's top-k gather's row pointers, each half shuffled from one lane):
  -- `lo_q x + hi_q x · 2^b = x mod 2^(2b)`, `x` itself where `x` is below `2^(2b)`, which the rule checks: `x` of the
  -- whole width by its operation (`intWidth?`, its value in `[0, 2^(2b))`). Unchecked (main 56d434d4d), a wider `x`
  -- folded to itself and `TermEval.eval_mk2_of_not_pbin` did not prove (the user, 2026-11-23: the premise the rule's)
  | .pack q, .app1 (.lo q₁) x, .app1 (.hi q₂) y =>
    if q₁ == q && q₂ == q && x == y && x.intWidth? == some q.whole then x else .app2 (.pack q) a b
  | .pack q, a, b => if a = .unknown ∧ b = .unknown then .unknown else .app2 (.pack q) a b
  -- (a conjunction or disjunction with one operand not modelled: the other kept, `p ∧ ?` 0 where `p`
  -- is, a value of `p`'s; both not modelled, not modelled)
  | .pbin op, a, b =>
    if a = .unknown ∧ b = .unknown then .unknown
    else if op == .xor ∧ (a = .unknown ∨ b = .unknown) then .unknown
    else .app2 (.pbin op) a b
  -- (a remainder by `c` of a remainder by `c`, one type, `c` positive: the inner one, its own
  -- remainder where its bits read back as it, below `c` in magnitude: signed with `c ≤ 2^(bits-1)`, or
  -- unsigned of a nonnegative operand)
  | .ibin .rem t, .app2 (.ibin .rem t') x (.const c), .const d =>
    if t == t' ∧ 0 < t.read c ∧ t.read c = t.read d ∧ x ≠ .unknown ∧
        (t.basic = .s ∧ t.read c ≤ 2 ^ (t.width.bits - 1) ∨ t.basic ≠ .s ∧ x.nonnegValue = true) then
      .app2 (.ibin .rem t') x (.const c)
    else .app2 (.ibin .rem t) (.app2 (.ibin .rem t') x (.const c)) (.const d)
  -- (`x + 0` and `0 + x` as `x`, a value of the addition's own width: an iteration's index put in at `0`, a lane's
  -- definition `max(0, (n - 2) + 0)` against the thread's own `max(0, n - 2)`, FA2 forward non-even, 2026-11-16)
  | .ibin .add t, x, .const 0 =>
    if x.intWidth? == some t.width then x else if x = .unknown then .unknown else .app2 (.ibin .add t) x (.const 0)
  | .ibin .add t, .const 0, x =>
    if x.intWidth? == some t.width then x else if x = .unknown then .unknown else .app2 (.ibin .add t) (.const 0) x
  | f, a, b => if a = .unknown ∨ b = .unknown then .unknown else .app2 f a b

/-- Whether `x`'s value is a 64-bit register's (in `[0, 2^64)`): a 64-bit integer operation's result
or a conversion to 64 bits, reduced modulo `2^64`. -/
def isWord64 : SymTerm → Bool
  | .app2 (.ibin _ t) _ _ => t.width == .w64
  | .app1 (.cvt _ _ _ _ dw) _ => dw == .w64
  | _ => false

/-- The compiler's signed 64-bit division or remainder of `a` by `b` with a 32-bit fast path, the
choice `c ? x : y`: `((a | b) & 0xFFFFFFFF00000000) = 0 ? zext(lo a op.u32 lo b) : a op.s64 b`, both
operands 64-bit values: the 64-bit operation `y` (where the fast path is taken both are below
`2^32`, its value the same). -/
def fastDivOf? (c x y : SymTerm) : Option SymTerm :=
  match c, x, y with
  | .app2 (.setp .eq { basic := .s, width := .w64 })
      (.app2 (.ibin .and { basic := .b, width := .w64 }) (.app2 (.ibin .or { basic := .b, width := .w64 }) a b)
        (.const 18446744069414584320)) (.const 0),
    .app1 (.cvt false .w32 false .w64 .w64)
      (.app2 (.ibin op { basic := .u, width := .w32 }) (.app1 (.cvt false .w64 false .w32 .w32) a')
        (.app1 (.cvt false .w64 false .w32 .w32) b')),
    .app2 (.ibin op' { basic := .s, width := .w64 }) a'' b'' =>
    if (op = .div ∨ op = .rem) ∧ op' = op ∧ a' = a ∧ b' = b ∧ a'' = a ∧ b'' = b ∧ a.isWord64 ∧ b.isWord64 then some y
    else none
  | _, _, _ => none

/-- The compiler's signed 64-bit remainder of `a` by `b` with a 32-bit fast path, as a division, a
product and a difference, the choice `c ? x : y`: `((a | b) & 0xFFFFFFFF00000000) = 0 ?
zext(lo a - (lo a ÷u32 lo b) · lo b) : a - (a ÷s64 b) · b`, both operands 64-bit values: the 64-bit
one `y` (where the fast path is taken both are below `2^32`, nothing wraps, its value the same). -/
def fastRemOf? (c x y : SymTerm) : Option SymTerm :=
  let lo (z : SymTerm) : SymTerm := .app1 (.cvt false .w64 false .w32 .w32) z
  match c, x, y with
  | .app2 (.setp .eq { basic := .s, width := .w64 })
      (.app2 (.ibin .and { basic := .b, width := .w64 }) (.app2 (.ibin .or { basic := .b, width := .w64 }) a b)
        (.const 18446744069414584320)) (.const 0),
    .app1 (.cvt false .w32 false .w64 .w64)
      (.app2 (.ibin .sub { basic := s₁, width := .w32 }) a₁
        (.app2 (.ibin .mulLo { basic := s₂, width := .w32 })
          (.app2 (.ibin .div { basic := .u, width := .w32 }) a₂ b₁) b₂)),
    .app2 (.ibin .sub { basic := s₃, width := .w64 }) a₃
      (.app2 (.ibin .mulLo { basic := s₄, width := .w64 }) (.app2 (.ibin .div { basic := .s, width := .w64 }) a₄ b₃) b₄) =>
    if a₁ = lo a ∧ a₂ = lo a ∧ b₁ = lo b ∧ b₂ = lo b ∧ a₃ = a ∧ a₄ = a ∧ b₃ = b ∧ b₄ = b ∧ a.isWord64 ∧ b.isWord64 then
      some y
    else none
  | _, _, _ => none

def mk3 (f : Fn3) (a b c : SymTerm) : SymTerm :=
  match f, a, b, c with
  | .selp, .const x, b, c => if x = 1 then b else c
  | .selp, a, b, c => match fastDivOf? a b c <|> fastRemOf? a b c with
    | some d => d
    | none => if b = c then b else .app3 .selp a b c
  | f, .const x, .const y, .const z =>
    match f.eval x y z with | some r => .const r | none => if f.isData then .app3 f (.const x) (.const y) (.const z) else .unknown
  -- a multiply-add of two constants: the product's constant added (a call's instance at a constant
  -- lane: `q · -3 + 4 l` at `q = 1`)
  | .madLo t, .const x, .const y, c =>
    if c = .unknown then .unknown else mk2 (.ibin .add t) (.const ((x * y) % 2 ^ t.width.bits)) c
  | .madWide t, .const x, .const y, c =>
    if c = .unknown then .unknown else if t.width = .w64 then .app3 (.madWide t) (.const x) (.const y) c
    else mk2 (.ibin .add ⟨t.basic, t.width.dbl⟩) (.const ((t.read x * t.read y) % 2 ^ t.width.dbl.bits)) c
  | f, a, b, c => if a = .unknown ∨ b = .unknown ∨ c = .unknown then .unknown else .app3 f a b c

def dataRootShared (x : SymTerm) : Bool := (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo Bool) Bool := match x with
    | .app1 (.initCell _) _ => pure false
    | .app1 f _ => pure f.isData
    | .app2 f _ _ => pure (f.isData && !f.isMathInteger)
    | .app3 .selp _ a b => memo x do if ← go a then go b else pure false
    | .app3 f _ _ _ => pure f.isData
    | _ => pure false

/-- Whether `x` is a data symbol's application, or a choice between two such: a term no integer
reading gives a value (not a cell of memory at launch, `Fn1.initCell`: the variables value it,
`Fn1.evalIn`; nor a mathematical integer operation or comparison, `Fn2.isMathInteger`: `Fn2.eval` gives its integers'). -/
@[implemented_by dataRootShared]
def dataRoot : SymTerm → Bool
  | .app1 (.initCell _) _ => false
  | .app1 f _ => f.isData
  | .app2 f _ _ => f.isData && !f.isMathInteger
  | .app3 .selp _ a b => a.dataRoot && b.dataRoot
  | .app3 f _ _ _ => f.isData
  | _ => false

/-- Whether `f` takes a half (`lo`, `hi`) of a packed float of type `t`: one of its lanes. -/
def laneHalf (f : Fn1) (t : FTy) : Bool :=
  t.packed && match f with
    | .lo p | .hi p => p.whole == t.width
    | _ => false

/-- Whether `f` of `g` truncates to 16 bits what `g` zero-extended from 16 bits (around a 32-bit
shuffle of a half). -/
def truncOfZext (f g : Fn1) : Bool :=
  f == .cvtData none {} (.int false .w16) (.int false .w32) .w16 .w32 &&
    g == .cvtData none {} (.int false .w32) (.int false .w16) .w32 .w16

/-- The terms `x`'s value needs (`neededBy`): `x`, and those of its operands (of a choice, its condition's), each
shared subterm walked once, by their structural hash. -/
def neededTerms (x : SymTerm) : Std.HashMap UInt64 (Array SymTerm) :=
  ((go x).run ({}, {})).2.2
where
  go (x : SymTerm) : StateM (Memo Unit × Std.HashMap UInt64 (Array SymTerm)) Unit := do
    if (← get).1.contains x.addr then return
    modify fun (seen, terms) =>
      (seen.insert x.addr (x, ()), terms.alter x.structHash fun | some xs => some (xs.push x) | none => some #[x])
    match x with
    | .app1 _ a => go a
    | .app2 _ a b => do go a; go b
    | .app3 .selp c _ _ => go c
    | .app3 _ a b c => do go a; go b; go c
    | _ => pure ()

/-- Whether `terms` (`neededTerms`) holds `y`. -/
def neededIn (terms : Std.HashMap UInt64 (Array SymTerm)) (y : SymTerm) : Bool :=
  (terms[y.structHash]?.getD #[]).any (· == y)

def neededByShared (y x : SymTerm) : Bool := neededIn (neededTerms x) y

/-- Whether `x`'s value needs `y`'s (`y` has a value wherever `x` has one): `y` is `x`, or a term an operand of `x`
needs (each operand of an operation, a choice's condition). -/
@[implemented_by neededByShared]
def neededBy (y : SymTerm) : SymTerm → Bool
  | x@(.app1 _ a) => y == x || y.neededBy a
  | x@(.app2 _ a b) => y == x || y.neededBy a || y.neededBy b
  | x@(.app3 .selp c _ _) => y == x || y.neededBy c
  | x@(.app3 _ a b c) => y == x || y.neededBy a || y.neededBy b || y.neededBy c
  | x => y == x

/-- `valuedWhere`'s walk of `y`, `needed` the terms `x`'s value needs, each shared subterm once. -/
def valuedWhereGo (needed : SymTerm → Bool) (y : SymTerm) : StateM (Memo Bool) Bool := do
  if let some (_, r) := (← get)[y.addr]? then return r
  let r ← match y with
    | .app1 f a => if needed y then pure true else if f.valued then valuedWhereGo needed a else pure false
    | .app2 f a b =>
      if needed y then pure true
      else if f.valued then (do if ← valuedWhereGo needed a then valuedWhereGo needed b else pure false)
      else pure false
    | .app3 f a b c =>
      if needed y then pure true
      else if f.valued then
        (do if ← valuedWhereGo needed a then (do if ← valuedWhereGo needed b then valuedWhereGo needed c else pure false)
            else pure false)
      else pure false
    | .const _ => pure true
    | _ => pure (needed y)
  modify (·.insert y.addr (y, r))
  return r

def valuedWhereShared (x y : SymTerm) : Bool :=
  let terms := neededTerms x
  (valuedWhereGo (neededIn terms) y).run' {}

/-- Whether `y` has a value wherever `x` has one: `y` a term `x`'s value needs (`neededBy`), a constant, or an
operation defined on every integer (`Fn1.valued`) of such terms. (Run with each shared subterm of `x` and `y` once,
`valuedWhereShared`: a tree walk of a shared term is exponential in its depth.) -/
@[implemented_by valuedWhereShared]
def valuedWhere (x : SymTerm) : SymTerm → Bool
  | y@(.app1 f a) => y.neededBy x || (f.valued && valuedWhere x a)
  | y@(.app2 f a b) => y.neededBy x || (f.valued && valuedWhere x a && valuedWhere x b)
  | y@(.app3 f a b c) => y.neededBy x || (f.valued && valuedWhere x a && valuedWhere x b && valuedWhere x c)
  | .const _ => true
  | y => y.neededBy x

/-- A half `f` of pack `pack q x y`: the half itself, `lo_q (pack_q x y) = x mod 2^b` and `hi_q (pack_q x y) = y mod 2^b`
(`b` the half's bits, as `eval` reads `pack` and `lo`/`hi`); where it is data, the half as it is (a float's bits), else
its low `b` bits where the other half has a value wherever it has one (`valuedWhere`: then the pack, and so its half,
has a value exactly where that half has): an integer half, a TMA's shared address packed with its coordinates or a
wgmma descriptor's address beside its fixed high word (FA3 FwdSm90's `pack.b64`). -/
def halfOfPack (f : Fn1) (q : PackTy) (x y : SymTerm) : SymTerm :=
  let lowBits (z : SymTerm) : SymTerm :=
    .app2 (.ibin .and ⟨.b, q.part⟩) z (.const ((2 : ℤ) ^ q.part.bits - 1))
  match f with
  | .lo p =>
    if p == q then (if x.dataRoot then x else if x.valuedWhere y then lowBits x else .app1 f (.app2 (.pack q) x y))
    else .app1 f (.app2 (.pack q) x y)
  | .hi p =>
    if p == q then (if y.dataRoot then y else if y.valuedWhere x then lowBits y else .app1 f (.app2 (.pack q) x y))
    else .app1 f (.app2 (.pack q) x y)
  | _ => .app1 f (.app2 (.pack q) x y)

/-- `x` a zero extension of a 32-bit value to 64 bits: that value. -/
def zextOf? : SymTerm → Option SymTerm
  | .app1 (.cvtData none ⟨_, _, false, _, _⟩ (.int false .w64) (.int false .w32) .w64 .w32) a => some a
  | _ => none

/-- `x` a zero extension shifted to the high half (`zext b << 32`): `b`. -/
def shiftedOf? : SymTerm → Option SymTerm
  | .app2 (.shl ⟨_, .w64⟩) b (.const 32) => zextOf? b
  | _ => none

/-- The halves of a 64-bit pair built by integer instructions, `zext x | (zext y << 32)` (either
order of the `or`): `(x, y)`. -/
def pairOfOr (x y : SymTerm) : Option (SymTerm × SymTerm) :=
  match zextOf? x, shiftedOf? y with
  | some a, some b => some (a, b)
  | _, _ => match shiftedOf? x, zextOf? y with
    | some b, some a => some (a, b)
    | _, _ => none

/-- A half `f` of `x | y` (64-bit): of a pair built by integer instructions, the half itself where it
is data. -/
def halfOfOr (f : Fn1) (t : ITy) (x y : SymTerm) : SymTerm :=
  match f, pairOfOr x y with
  | .lo .b64, some (a, _) => if a.dataRoot then a else .app1 f (.app2 (.ibin .or t) x y)
  | .hi .b64, some (_, b) => if b.dataRoot then b else .app1 f (.app2 (.ibin .or t) x y)
  | _, _ => .app1 f (.app2 (.ibin .or t) x y)

/-- `f a`, constants folded. Where the result is data either way (no integer value): a half of a
packed float instruction (binary, `fma` or unary) is that instruction on the operands' halves, a half of a pack is that
half (of one built by integer instructions too, `zext x | (zext y << 32)`), and a 16-bit truncation
of a zero extension from 16 bits is the value extended. So a packed
register whose other lane is undefined (`mov.b32 %r, {%rs, %rs'}`, `%rs'` never written) gives its
defined lane, and a half moved through a 32-bit shuffle is the half. -/
def mk1 (f : Fn1) : SymTerm → SymTerm
  | .const x => match f.eval x with | some z => .const z | none => if f.isData || f.uninterpreted then .app1 f (.const x) else .unknown
  | .unknown => .unknown
  | .app2 (.pack q) x y => halfOfPack f q x y
  | .app2 (.ibin .or t) x y => halfOfOr f t x y
  | .app2 (.fbin op s t) x y =>
    if laneHalf f t then mk2 (.fbin op s t.lane) (mk1 f x) (mk1 f y) else .app1 f (.app2 (.fbin op s t) x y)
  | .app3 (.ffma s t) x y z =>
    if laneHalf f t then mk3 (.ffma s t.lane) (mk1 f x) (mk1 f y) (mk1 f z) else .app1 f (.app3 (.ffma s t) x y z)
  | .app1 (.fun1 op s t) x =>
    if laneHalf f t then
      match mk1 f x with
      | .unknown => .unknown
      | y => .app1 (.fun1 op s t.lane) y
    else .app1 f (.app1 (.fun1 op s t) x)
  | .app1 g x => if truncOfZext f g && x.dataRoot then x else .app1 f (.app1 g x)
  | a => .app1 f a

/-- A pack of halves `lo` and `hi`: an `unknown` half kept (`mk1` reads the other lane on its own),
`unknown` only where both are. -/
def mkPack (p : PackTy) (lo hi : SymTerm) : SymTerm :=
  if lo = .unknown ∧ hi = .unknown then .unknown
  else if lo = .unknown ∨ hi = .unknown then .app2 (.pack p) lo hi
  else mk2 (.pack p) lo hi

/-- `x` with each variable `v` that `f` maps replaced by `f v`, nothing folded: each node as it is but
its operands, each shared subterm once (the members of a family built alike, their constants folded once
in their template, `refold`). -/
partial def replaceRaw (x : SymTerm) (f : Var → Option SymTerm) : SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo SymTerm) SymTerm := match x with
    | .var v => pure ((f v).getD x)
    | .app1 g a => memo x do pure (.app1 g (← go a))
    | .app2 g a b => memo x do pure (.app2 g (← go a) (← go b))
    | .app3 g a b c => memo x do pure (.app3 g (← go a) (← go b) (← go c))
    | x => pure x

/-- `x` with each node rebuilt by the constructors that fold constants (`mk1`, `mk2`, `mk3`), operands
first, each shared subterm once: a term built without folding (`replaceRaw`) folded once. -/
partial def refold (x : SymTerm) : SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo SymTerm) SymTerm := match x with
    | .app1 g a => memo x do pure (mk1 g (← go a))
    | .app2 g a b => memo x do pure (mk2 g (← go a) (← go b))
    | .app3 g a b c => memo x do pure (mk3 g (← go a) (← go b) (← go c))
    | x => pure x

/-- `replaceNoRed`: fast memoized replacement returning `none` if `x` contains any `.reduce`
binder (so `replace` pays zero extra cost on binder-free arithmetic/address terms and switches to
capture-avoiding substitution whenever a `.reduce` is present). -/
private def replaceNoRed (x : SymTerm) (f : Var → Option SymTerm) : Option SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo SymTerm) (Option SymTerm) := match x with
    | .var v => pure (some (match f v with
      | some y@(.var w) => if w == v then x else y
      | some y => y
      | none => x))
    | .app1 g a => do
      if let some (_, y) := (← get)[x.addr]? then return some y
      let some a' ← go a | return none
      let y := if a'.addr == a.addr then x else mk1 g a'
      modify (·.insert x.addr (x, y))
      pure (some y)
    | .app2 g a b => do
      if let some (_, y) := (← get)[x.addr]? then return some y
      let some a' ← go a | return none
      let some b' ← go b | return none
      let y := if a'.addr == a.addr && b'.addr == b.addr then x else mk2 g a' b'
      modify (·.insert x.addr (x, y))
      pure (some y)
    | .app3 (.reduce ..) _ _ _ => pure none
    | .app3 g a b c => do
      if let some (_, y) := (← get)[x.addr]? then return some y
      let some a' ← go a | return none
      let some b' ← go b | return none
      let some c' ← go c | return none
      let y := if a'.addr == a.addr && b'.addr == b.addr && c'.addr == c.addr then x else mk3 g a' b' c'
      modify (·.insert x.addr (x, y))
      pure (some y)
    | x => pure (some x)

/-- Non-binder memoized replacement helper used by `replaceSharedFrom` on binder-free terms. -/
private def replaceSharedGo (f : Var → Option SymTerm) (x : SymTerm) : StateM (Memo SymTerm) SymTerm := match x with
  | .var v => pure (match f v with
    | some y@(.var w) => if w == v then x else y
    | some y => y
    | none => x)
  | .app1 g a => memo x do
    let a' ← replaceSharedGo f a
    pure (if a'.addr == a.addr then x else mk1 g a')
  | .app2 g a b => memo x do
    let (a', b') := (← replaceSharedGo f a, ← replaceSharedGo f b)
    pure (if a'.addr == a.addr && b'.addr == b.addr then x else mk2 g a' b')
  | .app3 g a b c => memo x do
    let (a', b', c') := (← replaceSharedGo f a, ← replaceSharedGo f b, ← replaceSharedGo f c)
    pure (if a'.addr == a.addr && b'.addr == b.addr && c'.addr == c.addr then x else mk3 g a' b' c')
  | x => pure x

/-- `renameVar`, each shared subterm renamed once: the result shares as `x` does, and a subterm `v` does not lie in is
`x`'s own object (a renaming of a large term in which `v` lies in a few places, a second thread's terms, `DRF.raceCheck`'s
`second`, built a copy of every object of it, each call: fp8 1d2d's count-order chains, 56 million objects). -/
def renameVarShared (x : SymTerm) (v w : Var) : SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo SymTerm) SymTerm := match x with
    | .var u => pure (if u = v then .var w else x)
    | .app1 g a => memo x do
      let a' ← go a
      pure (if a'.addr == a.addr then x else .app1 g a')
    | .app2 g a b => memo x do
      let (a', b') := (← go a, ← go b)
      pure (if a'.addr == a.addr && b'.addr == b.addr then x else .app2 g a' b')
    | .app3 g a b c => memo x do
      let (a', b', c') := (← go a, ← go b, ← go c)
      pure (if a'.addr == a.addr && b'.addr == b.addr && c'.addr == c.addr then x else .app3 g a' b' c')
    | x => pure x

/-- `x` with index `k` free in it (`Var.bound k`) named `k'`: a reduction of index `k` inside it its own
(its range's terms renamed, its body not: there `k` is its index, another), each shared subterm once.
`k'` bound by no reduction in `x` (none captured): the caller's. -/
def renameIndex (x : SymTerm) (k k' : Nat) : SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo SymTerm) SymTerm := match x with
    | .var (.bound j) => pure (if j == k then .var (.bound k') else x)
    | .app3 g@(.reduce _ j) lo hi body => memo x do
      let body' ← if j == k then pure body else go body
      pure (.app3 g (← go lo) (← go hi) body')
    | .app1 g a => memo x do pure (.app1 g (← go a))
    | .app2 g a b => memo x do pure (.app2 g (← go a) (← go b))
    | .app3 g a b c => memo x do pure (.app3 g (← go a) (← go b) (← go c))
    | x => pure x

/-- `x` with each index free in it (`Var.bound l`, no reduction around it binding `l`) that `f` maps replaced by `f l`: a
reduction's own index, of the number an index outside it has, its own (as `renameIndex`'s), none captured; each shared
subterm once in each scope. Liger's PolyNorm forward, 2026-11-20: its output `RSTD[r, k]` at `k = 2`, its mean's sum over
an index of `k`'s number, `X[r, j]` read `X[r, 2]` by `replace`. -/
partial def replaceFreeIndices (x : SymTerm) (f : Nat → Option SymTerm) : SymTerm :=
  (go [] x).run' {}
where
  go (st : List Nat) (x : SymTerm) : StateM (Std.HashMap (USize × List Nat) (SymTerm × SymTerm)) SymTerm := do
    if let some (_, y) := (← get)[(x.addr, st)]? then return y
    let y ← match x with
      | .var (.bound l) => pure (if st.contains l then x else (f l).getD x)
      | .app3 g@(.reduce _ k) lo hi body => do pure (mk3 g (← go st lo) (← go st hi) (← go (k :: st) body))
      | .app1 g a => do pure (mk1 g (← go st a))
      | .app2 g a b => do pure (mk2 g (← go st a) (← go st b))
      | .app3 g a b c => do pure (mk3 g (← go st a) (← go st b) (← go st c))
      | x => pure x
    modify (·.insert (x.addr, st) (x, y))
    return y

/-- `x` with every index (`Var.bound k`, a reduction's level `k`) named `σ k`, free and bound alike, each shared subterm
once. `σ` one-to-one on `x`'s indices: `x` with its free indices renamed, none captured. -/
def renameIndices (x : SymTerm) (σ : Nat → Nat) : SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo SymTerm) SymTerm := match x with
    | .var (.bound j) => pure (.var (.bound (σ j)))
    | .app3 (.reduce op j) lo hi body => memo x do pure (.app3 (.reduce op (σ j)) (← go lo) (← go hi) (← go body))
    | .app1 g a => memo x do pure (.app1 g (← go a))
    | .app2 g a b => memo x do pure (.app2 g (← go a) (← go b))
    | .app3 g a b c => memo x do pure (.app3 g (← go a) (← go b) (← go c))
    | x => pure x

/-- `x` with variable `v` renamed `w`, nothing else changed (a variable for a variable makes no
constant to fold). -/
@[implemented_by renameVarShared]
def renameVar (x : SymTerm) (v w : Var) : SymTerm :=
  match x with
  | .var u => .var (if u = v then w else u)
  | .app1 f a => .app1 f (a.renameVar v w)
  | .app2 f a b => .app2 f (a.renameVar v w) (b.renameVar v w)
  | .app3 f a b c => .app3 f (a.renameVar v w) (b.renameVar v w) (c.renameVar v w)
  | x => x

/-- Whether `p` holds at some subterm, `p` deciding at a node (`some`) or leaving it to the node's
operands (`none`, a leaf not holding); each shared subterm looked at once (one seen again did not
hold: else the search would have stopped). -/
def anySubterm (p : SymTerm → Option Bool) (x : SymTerm) : Bool :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo Unit) Bool := do
    if (← get).contains x.addr then return false
    modify (·.insert x.addr (x, ()))
    match p x with
    | some b => pure b
    | none => match x with
      | .app1 _ a => go a
      | .app2 _ a b => do if ← go a then pure true else go b
      | .app3 _ a b c => do if ← go a then pure true else if ← go b then pure true else go c
      | _ => pure false

def mentionsShared (p : Var → Bool) (x : SymTerm) : Bool :=
  x.anySubterm fun | .var v => some (p v) | _ => none

/-- Does it mention a variable satisfying `p`? -/
@[implemented_by mentionsShared]
def mentions (p : Var → Bool) : SymTerm → Bool
  | .var v => p v
  | .app1 _ a => a.mentions p
  | .app2 _ a b => a.mentions p || b.mentions p
  | .app3 _ a b c => a.mentions p || b.mentions p || c.mentions p
  | _ => false

/-- `x` a sum of single bits each at its own place, `c ? 2^i : 0` (a ballot, `SymRegs.ballotOf`): those
bits' places and conditions; `none` if it is not one. -/
partial def bitParts? : SymTerm → Option (List (Nat × SymTerm))
  | .const 0 => some []
  | .app3 .selp c (.const v) (.const 0) =>
    let n := v.toNat
    if 0 < v ∧ n < 2 ^ 32 ∧ n &&& (n - 1) = 0 then some [(Nat.log2 n, c)] else none
  | .app2 (.ibin .add t) a b => do
    if t.width != .w32 then none
    let (pa, pb) := (← bitParts? a, ← bitParts? b)
    if pa.any fun (i, _) => pb.any (·.1 == i) then none else some (pa ++ pb)
  | _ => none

/-- Does it mention the iteration variable of depth `d`? -/
def hasK (d : Nat) (x : SymTerm) : Bool := x.mentions (· == .iter d)

/-- Does it mention a variable? -/
def hasVar (x : SymTerm) : Bool := x.mentions fun _ => true

def hasUnknownShared (x : SymTerm) : Bool :=
  x.anySubterm fun | .unknown => some true | _ => none

/-- Does it reach `unknown`? -/
@[implemented_by hasUnknownShared]
def hasUnknown : SymTerm → Bool
  | .unknown => true
  | .app1 _ a => a.hasUnknown
  | .app2 _ a b => a.hasUnknown || b.hasUnknown
  | .app3 _ a b c => a.hasUnknown || b.hasUnknown || c.hasUnknown
  | _ => false

def dependsOnRunShared (x : SymTerm) : Bool :=
  x.anySubterm fun
    | .unknown => some true
    | .var v => some v.isData
    | .app2 (.cutValue _ _) a b => some (a.hasUnknown || a.mentions Var.isData || b.hasUnknown || b.mentions Var.isData)
    | .app1 f _ => if f.isData && !f.ofLaunch then some true else none
    | .app2 f _ _ => if f.isData && !f.ofOperands then some true else none
    | .app3 f _ _ _ => if f.isData then some true else none
    | .const _ => some false

/-- Does it depend on what the run decides: data (a data symbol, a memory read, an operation on data)
or what is not modelled, but not the values of the launch (`Fn1.ofLaunch`: cells of memory at launch, the
spec's elements) and the operations whose value is their operands' (`Fn2.ofOperands`, the integers'), their
operands in turn? Every decision the analysis makes by values of the launch (its branches,
synchronizations, loop summaries, an integer conversion's form, a shuffle's source value, an address the
same in every thread) asks this. (An exact cut's term, the spec's entries and a line's signed reading: FA2
split-KV's paged `K` pointer, a loop's form of its own, 2026-11-11.) An assert's value (`Fn2.cutValue`)
depends on it as its operands' leaves do: the instance they name (the CTA's index packed, the thread's index
and the loops' iterations, `iterationOperand`'s `tid + 2^64 · k₀ + …`, whose integer arithmetic is the
operands' index, no data), not as the operations building that index (FA3 FwdSm90's `bidh`,
`tile_scheduler.hpp:179`, reading `bidb`'s value at its iteration: one value of the CTA, 2026-11-11). -/
@[implemented_by dependsOnRunShared]
def dependsOnRun : SymTerm → Bool
  | .unknown => true
  | .var v => v.isData
  | .app2 (.cutValue _ _) a b => a.hasUnknown || a.mentions Var.isData || b.hasUnknown || b.mentions Var.isData
  | .app1 f a => (f.isData && !f.ofLaunch) || a.dependsOnRun
  | .app2 f a b => (f.isData && !f.ofOperands) || a.dependsOnRun || b.dependsOnRun
  | .app3 f a b c => f.isData || a.dependsOnRun || b.dependsOnRun || c.dependsOnRun
  | .const _ => false

def mentionsCarriedShared (reg : Nat × Nat) (x : SymTerm) : Bool :=
  x.anySubterm fun | .app2 (.carried _ c i) _ _ => if (c, i) == reg then some true else none | _ => none

/-- Whether it mentions the carried value of register `reg`. -/
@[implemented_by mentionsCarriedShared]
def mentionsCarried (reg : Nat × Nat) : SymTerm → Bool
  | .app2 (.carried _ c i) t k => (c, i) == reg || mentionsCarried reg t || mentionsCarried reg k
  | .app1 _ a => mentionsCarried reg a
  | .app2 _ a b => mentionsCarried reg a || mentionsCarried reg b
  | .app3 _ a b c => mentionsCarried reg a || mentionsCarried reg b || mentionsCarried reg c
  | _ => false

/-- The sites of the loops whose carried values (`Fn2.carried`) it mentions, in the order they first
occur (each shared subterm visited once). -/
def carriedLoops (x : SymTerm) : List Nat :=
  ((go x).run ({}, #[])).2.2.toList
where
  go (x : SymTerm) : StateM (Memo Unit × Array Nat) Unit := do
    if (← get).1.contains x.addr then return
    modify fun (seen, acc) => (seen.insert x.addr (x, ()), acc)
    match x with
    | .app2 (.carried site _ _) t k =>
      modify fun (seen, acc) => (seen, if acc.contains site then acc else acc.push site)
      go t; go k
    | .app1 _ a => go a
    | .app2 _ a b => do go a; go b
    | .app3 _ a b c => do go a; go b; go c
    | _ => pure ()

/-- The subterms `f` picks (`some r`), each once and in the order they first occur (each shared
subterm visited once, a picked one's operands too). -/
def collect {α : Type} (f : SymTerm → Option α) (x : SymTerm) : List α :=
  ((go x).run ({}, #[])).2.2.toList
where
  go (x : SymTerm) : StateM (Memo Unit × Array α) Unit := do
    if (← get).1.contains x.addr then return
    modify fun (seen, acc) => (seen.insert x.addr (x, ()), match f x with | some r => acc.push r | none => acc)
    match x with
    | .app1 _ a => go a
    | .app2 _ a b => do go a; go b
    | .app3 _ a b c => do go a; go b; go c
    | _ => pure ()

/-- The indices `x` holds (`Var.bound k`, a reduction's level `k`), each once, in increasing order. -/
def indexLevels (x : SymTerm) : List Nat :=
  let ks := x.collect fun | .var (.bound k) => some k | .app3 (.reduce _ k) .. => some k | _ => none
  (ks.foldl (fun (s : Std.HashSet Nat) k => s.insert k) {}).toList.mergeSort

/-- The variables it mentions, in the order they first occur (each shared subterm visited once). -/
def vars (x : SymTerm) : List Var :=
  let all := ((go x).run ({}, {}, #[])).2.2.2.toList
  -- (the holes a filled body binds, `Fn3.substHoles`: not its variables)
  let bound := (x.collect fun | .app3 (.substHoles hx hy) .. => some [Var.hole hx, Var.hole hy] | _ => none).flatten
  if bound.isEmpty then all else all.filter (!bound.contains ·)
where
  go (x : SymTerm) : StateM (Memo Unit × Std.HashSet Var × Array Var) Unit := do
    if (← get).1.contains x.addr then return
    modify fun (seen, vs, acc) => (seen.insert x.addr (x, ()), vs, acc)
    match x with
    | .var v => modify fun (seen, vs, acc) => if vs.contains v then (seen, vs, acc) else (seen, vs.insert v, acc.push v)
    | .app1 _ a => go a
    | .app2 _ a b => do go a; go b
    | .app3 _ a b c => do go a; go b; go c
    | _ => pure ()

/-- The reduction indices term `t` reads free: each `Var.bound k` no reduction of `t` around it binds, each once. -/
partial def freeBoundIndicesFast (t : SymTerm) : List Nat :=
  ((go [] t).run ({}, [])).2.2
where
  go (env : List Nat) (x : SymTerm) : StateM (Std.HashSet (USize × UInt64) × List Nat) Unit := do
    let key := (x.addr, hash env)
    if (← get).1.contains key then return
    modify fun (seen, out) => (seen.insert key, out)
    match x with
    | .var (.bound k) => unless env.contains k do modify fun (seen, out) => (seen, if out.contains k then out else out ++ [k])
    | .app3 (.reduce _ k) lo hi body => do go env lo; go env hi; go (if env.contains k then env else k :: env) body
    | .app1 _ a => go env a
    | .app2 _ a b => do go env a; go env b
    | .app3 _ a b c => do go env a; go env b; go env c
    | _ => pure ()

private def freeBoundIndicesPure (env : List Nat) : SymTerm → List Nat
  | .var (.bound k) => if env.contains k then [] else [k]
  | .app3 (.reduce _ k) lo hi body =>
    freeBoundIndicesPure env lo ++ freeBoundIndicesPure env hi ++
    freeBoundIndicesPure (if env.contains k then env else k :: env) body
  | .app1 _ a => freeBoundIndicesPure env a
  | .app2 _ a b => freeBoundIndicesPure env a ++ freeBoundIndicesPure env b
  | .app3 _ a b c => freeBoundIndicesPure env a ++ freeBoundIndicesPure env b ++ freeBoundIndicesPure env c
  | _ => []

/-- The reduction indices term `t` reads free: each `Var.bound k` no reduction of `t` around it binds, each once. -/
@[implemented_by freeBoundIndicesFast]
def freeBoundIndices (t : SymTerm) : List Nat :=
  (freeBoundIndicesPure [] t).eraseDups

/-- Fast memoized capture-avoiding `replace`, using `replaceNoRed` on binder-free terms. -/
partial def replaceFast (x : SymTerm) (f : Var → Option SymTerm) : SymTerm :=
  match replaceNoRed x f with
  | some y => y
  | none =>
    let reps := x.vars.filterMap f
    let bad : List Nat := (reps.flatMap freeBoundIndices).eraseDups
    let levels := (x :: reps).flatMap indexLevels
    let fresh := levels.foldl max 0 + 1
    ((go bad [] [] x).run (fresh, {})).1
where
  go (bad : List Nat) (ren : List (Nat × Nat)) (shadow : List Nat) (x : SymTerm) :
      StateM (Nat × Std.HashMap (USize × UInt64) SymTerm) SymTerm := do
    let key := (x.addr, hash (ren, shadow))
    if let some y := (← get).2[key]? then return y
    let y ← match x with
      | .var (.bound k) => pure (match ren.lookup k with
        | some k' => .var (.bound k')
        | none => if shadow.contains k then x else match f (.bound k) with
          | some y@(.var w) => if w == .bound k then x else y
          | some y => y
          | none => x)
      | .var v => pure (match f v with
        | some y@(.var w) => if w == v then x else y
        | some y => y
        | none => x)
      | .app3 (.reduce op k) lo hi body => do
        let (lo', hi') := (← go bad ren shadow lo, ← go bad ren shadow hi)
        let ren' := ren.filter (·.1 != k)
        if bad.contains k then
          let k' ← modifyGet fun (n, m) => (n, (n + 1, m))
          pure (SymTerm.mk3 (.reduce op k') lo' hi' (← go bad ((k, k') :: ren') (shadow.erase k) body))
        else
          let shadow' := if (f (.bound k)).isSome && !shadow.contains k then k :: shadow else shadow
          let body' ← go bad ren' shadow' body
          pure (if lo'.addr == lo.addr && hi'.addr == hi.addr && body'.addr == body.addr then x
            else SymTerm.mk3 (.reduce op k) lo' hi' body')
      | .app1 g a => do
        let a' ← go bad ren shadow a
        pure (if a'.addr == a.addr then x else mk1 g a')
      | .app2 g a b => do
        let (a', b') := (← go bad ren shadow a, ← go bad ren shadow b)
        pure (if a'.addr == a.addr && b'.addr == b.addr then x else mk2 g a' b')
      | .app3 g a b c => do
        let (a', b', c') := (← go bad ren shadow a, ← go bad ren shadow b, ← go bad ren shadow c)
        pure (if a'.addr == a.addr && b'.addr == b.addr && c'.addr == c.addr then x else mk3 g a' b' c')
      | x => pure x
    modify fun (n, m) => (n, m.insert key y)
    return y

def hasReduce : SymTerm → Bool
  | .app3 (.reduce ..) _ _ _ => true
  | .app1 _ a => hasReduce a
  | .app2 _ a b => hasReduce a || hasReduce b
  | .app3 _ a b c => hasReduce a || hasReduce b || hasReduce c
  | _ => false

private def varsPure : SymTerm → List Var
  | .var v => [v]
  | .app1 _ a => varsPure a
  | .app2 _ a b => varsPure a ++ varsPure b
  | .app3 _ a b c => varsPure a ++ varsPure b ++ varsPure c
  | _ => []

private def maxIndexPure : SymTerm → Nat
  | .var (.bound k) => k
  | .app3 (.reduce _ k) lo hi body => max k (max (maxIndexPure lo) (max (maxIndexPure hi) (maxIndexPure body)))
  | .app1 _ a => maxIndexPure a
  | .app2 _ a b => max (maxIndexPure a) (maxIndexPure b)
  | .app3 _ a b c => max (maxIndexPure a) (max (maxIndexPure b) (maxIndexPure c))
  | _ => 0

def replaceSimple (f : Var → Option SymTerm) : SymTerm → SymTerm
  | .var v => (f v).getD (.var v)
  | .app1 g a => mk1 g (replaceSimple f a)
  | .app2 g a b => mk2 g (replaceSimple f a) (replaceSimple f b)
  | .app3 g a b c => mk3 g (replaceSimple f a) (replaceSimple f b) (replaceSimple f c)
  | x => x

private def replaceAvoidingPure (f : Var → Option SymTerm) (bad : List Nat)
    (ren : List (Nat × Nat)) (shadow : List Nat) : SymTerm → StateM Nat SymTerm
  | .var (.bound k) => pure (match ren.lookup k with
    | some k' => .var (.bound k')
    | none => if shadow.contains k then .var (.bound k) else (f (.bound k)).getD (.var (.bound k)))
  | .var v => pure ((f v).getD (.var v))
  | .app3 (.reduce op k) lo hi body => do
    let lo' ← replaceAvoidingPure f bad ren shadow lo
    let hi' ← replaceAvoidingPure f bad ren shadow hi
    let ren' := ren.filter (·.1 != k)
    if bad.contains k then
      let k' ← modifyGet fun n => (n, n + 1)
      let body' ← replaceAvoidingPure f bad ((k, k') :: ren') (shadow.erase k) body
      pure (mk3 (.reduce op k') lo' hi' body')
    else
      let shadow' := if (f (.bound k)).isSome && !shadow.contains k then k :: shadow else shadow
      let body' ← replaceAvoidingPure f bad ren' shadow' body
      pure (mk3 (.reduce op k) lo' hi' body')
  | .app1 g a => do pure (mk1 g (← replaceAvoidingPure f bad ren shadow a))
  | .app2 g a b => do pure (mk2 g (← replaceAvoidingPure f bad ren shadow a) (← replaceAvoidingPure f bad ren shadow b))
  | .app3 g a b c => do pure (mk3 g (← replaceAvoidingPure f bad ren shadow a) (← replaceAvoidingPure f bad ren shadow b) (← replaceAvoidingPure f bad ren shadow c))
  | x => pure x

/-- `x` with each variable `v` that `f` maps replaced by `f v`, capture-avoiding: a reduction of `x` binding an index
some replacing term reads free (`freeBoundIndices`) is alpha-renamed apart first; a replaced `Var.bound k` is replaced
only where no enclosing reduction binds `k`. Uses the single-pass fast path `replaceNoRed` when `x` contains no
reductions. Each node is rebuilt with constant-folding constructors, keeping unchanged subterms shared. -/
@[implemented_by replaceFast]
def replace (x : SymTerm) (f : Var → Option SymTerm) : SymTerm :=
  if !hasReduce x then replaceSimple f x
  else
    let reps := (varsPure x).filterMap f
    let bad := (reps.flatMap (freeBoundIndicesPure [])).eraseDups
    let fresh := (x :: reps).foldl (fun acc t => max acc (maxIndexPure t)) 0 + 1
    ((replaceAvoidingPure f bad [] [] x).run fresh).1

/-- On a binder-free term (`hasReduce x = false`), `replace x f` unfolds structurally via `mk1`/`mk2`/`mk3`. -/
theorem replace_eq_of_not_hasReduce {f : Var → Option SymTerm} :
    ∀ {x : SymTerm}, hasReduce x = false →
      x.replace f = match x with
        | .var v => (f v).getD (.var v)
        | .app1 g a => mk1 g (a.replace f)
        | .app2 g a b => mk2 g (a.replace f) (b.replace f)
        | .app3 g a b c => mk3 g (a.replace f) (b.replace f) (c.replace f)
        | u => u := by
  intro x hx
  unfold replace
  simp only [hx, Bool.not_false, ↓reduceIte]
  cases x with
  | const _ | unknown | var _ => rfl
  | app1 g a =>
    simp only [hasReduce] at hx
    simp only [replaceSimple, replace, hx, Bool.not_false, ↓reduceIte]
  | app2 g a b =>
    simp only [hasReduce, Bool.or_eq_false_iff] at hx
    simp only [replaceSimple, replace, hx.1, hx.2, Bool.not_false, ↓reduceIte]
  | app3 g a b c =>
    cases g <;> try (simp [hasReduce] at hx; done)
    all_goals
      simp only [hasReduce, Bool.or_eq_false_iff] at hx
      simp only [replaceSimple, replace, hx.1.1, hx.1.2, hx.2, Bool.not_false, ↓reduceIte]

/-- Memoized template-hole plugging (`fillHoles`): instantiates meta-variable holes `.hole j` inside a context
(e.g. an anti-unification template or de Bruijn placeholder) without alpha-renaming enclosing `.reduce` binders,
since the plugged terms legitimately reference those enclosing binders. -/
private def fillHolesFast (x : SymTerm) (f : Nat → Option SymTerm) : SymTerm :=
  (replaceSharedGo (fun | .hole j => f j | _ => none) x).run' {}

/-- Instantiate template / context holes `.hole j` in `x` with `f j` (folding constants, preserving unchanged subterms,
without alpha-renaming enclosing binders). Use `replace` for object-level variable substitution. -/
@[implemented_by fillHolesFast]
def fillHoles (x : SymTerm) (f : Nat → Option SymTerm) : SymTerm :=
  replaceSimple (fun | .hole j => f j | _ => none) x

/-- `replace` reusing memo `m` across terms sharing subterms when binder-free (`LoopInvariants`, `Loop`);
falls back to capture-avoiding `replace` if `x` contains any reduction. -/
def replaceSharedFrom (m : Memo SymTerm) (x : SymTerm) (f : Var → Option SymTerm) : SymTerm × Memo SymTerm :=
  if x.anySubterm (fun | .app3 (.reduce ..) .. => some true | _ => none) then
    (x.replace f, m)
  else
    (replaceSharedGo f x).run m

/-- `x` with the iteration variable of depth `d` replaced by `e`, folding constants (capture-avoiding). -/
def subst (x : SymTerm) (d : Nat) (e : SymTerm) : SymTerm :=
  x.replace fun v => if v = .iter d then some e else none

/-- Whether `x` reads the launch alone: its variables parameters and the grid's and the block's extents,
no cell of memory at launch (`Fn1.initCell`): one value at every thread and element of the launch. -/
def launchOnly (x : SymTerm) : Bool :=
  (x.vars.all fun u => match u with
    | .param .. => true
    | .sreg s => (s matches .nctaidX | .nctaidY | .nctaidZ | .ntidX | .ntidY | .ntidZ)
    | _ => false) &&
  (x.collect fun | .app1 (.initCell _) _ => some () | _ => none).isEmpty

/-- `collect`'s picks under each subterm, kept with it in a memo threaded through a caller's (a pass over many terms
that share subterms: each shared one walked once across them all, not once a term), in the order they first occur (a
picked one's operands walked too). One memo for one `f`. -/
partial def collectM {α : Type} [BEq α] (f : SymTerm → Option α) (x : SymTerm) :
    StateM (Std.HashMap USize (Array α)) (Array α) := do
  if let some r := (← get)[x.addr]? then return r
  let union (xs ys : Array α) : Array α := ys.foldl (init := xs) fun acc v => if acc.contains v then acc else acc.push v
  let own : Array α := (f x).toArray
  let r ← match x with
    | .app1 _ a => pure (union own (← collectM f a))
    | .app2 _ a b => pure (union (union own (← collectM f a)) (← collectM f b))
    | .app3 _ a b c => pure (union (union (union own (← collectM f a)) (← collectM f b)) (← collectM f c))
    | _ => pure own
  if x matches .app1 .. | .app2 .. | .app3 .. then modify (·.insert x.addr r)
  return r

/-- `vars` by `collectM`: a term's variables with a memo threaded through a caller's. -/
def varsM (x : SymTerm) : StateM (Std.HashMap USize (Array Var)) (Array Var) :=
  collectM (fun | .var v => some v | _ => none) x

def cmpName : Cmp → String
  | .eq => "=" | .ne => "≠" | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥" | .num => "num" | .nan => "nan"

def negCmp : Cmp → Cmp
  | .eq => .ne | .ne => .eq | .lt => .ge | .le => .gt | .gt => .le | .ge => .lt | .num => .nan | .nan => .num

/-- A comparison: as an operand of arithmetic (a 0/1 value) it is rendered in parentheses. -/
def isCmp : SymTerm → Bool
  | .app2 (.setp ..) .. => true
  | _ => false

private def paren (p : Bool) (s : String) : String := if p then s!"({s})" else s

/-- A member mask but the full warp's, as `(0x…)`. -/
private def maskSuffix (m : Nat) : String := if m = 2 ^ 32 - 1 then "" else s!"(0x{String.ofList (Nat.toDigits 16 m)})"

def ftyName : FTy → String
  | .f32 => "f32" | .f16 => "f16" | .bf16 => "bf16" | .f16x2 => "f16x2" | .bf16x2 => "bf16x2"
  | .f32x2 => "f32x2" | .f64 => "f64"

def ctyName : CTy → String
  | .int s w => s!"{if s then "s" else "u"}{w.bits}"
  | .flt t => ftyName t

def fbinName : FBin → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .min => "min" | .max => "max"
  | .minXorAbs => "min.xorsign.abs"

def funName : FUn → String
  | .neg => "neg" | .abs => "abs" | .ex2 => "ex2" | .lg2 => "lg2" | .rcp => "rcp" | .sqrt => "sqrt"
  | .rsqrt => "rsqrt" | .tanh => "tanh" | .exp => "exp" | .log => "log"

def cmpWord : Cmp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge" | .num => "num" | .nan => "nan"

/-- How a term is printed: names for variables, tensors and constants, where given. -/
structure RenderNames where
  var    : Var → Option String := fun _ => none
  tensor : TensorRef → Option String := fun _ => none
  const  : ℤ → Option String := fun _ => none

/-- A variable, printed. -/
def _root_.PtxSem.Symbolic.Var.render : Var → String
  | .tid => "tid"
  | (.iter d) => if d = 0 then "k" else s!"k{d}"
  | (.iterStart _ c i) => s!"%{match c with | 0 => "p" | 1 => "rc" | 2 => "rs" | 3 => "r" | _ => "rd"}{i}"
  | (.param off _) => s!"param[{off}]"
  | (.sreg s) => match s with
    | .tidX => "tid" | .ctaidX => "ctaid.x" | .ctaidY => "ctaid.y" | .ctaidZ => "ctaid.z"
    | .nctaidX => "nctaid.x" | .nctaidY => "nctaid.y" | .nctaidZ => "nctaid.z" | .tidY => "tid.y" | .tidZ => "tid.z"
    | .ntidX => "ntid.x" | .ntidY => "ntid.y" | .ntidZ => "ntid.z" | .laneid => "laneid"
    | .clusterCtarank => "cluster_ctarank" | .clusterNctarank => "cluster_nctarank"
    | .clusterCtaidX => "cluster_ctaid.x" | .clusterCtaidY => "cluster_ctaid.y" | .clusterCtaidZ => "cluster_ctaid.z"
    | .clusterNctaidX => "cluster_nctaid.x" | .clusterNctaidY => "cluster_nctaid.y" | .clusterNctaidZ => "cluster_nctaid.z"
    | .clusteridX => "clusterid.x" | .clusteridY => "clusterid.y" | .clusteridZ => "clusterid.z"
    | .nclusteridX => "nclusterid.x" | .nclusteridY => "nclusterid.y" | .nclusteridZ => "nclusterid.z"
    | .gridid => "gridid"
  | (.tmapBytes a) => s!"box[{a}]"
  | (.globalLoad s j _) => if j = 0 then s!"load@{s}" else s!"load@{s}.{j}"
  | (.initCell a w) => s!"M0.b{w.bits}[{a}]"
  | (.sharedLoad s j _) => if j = 0 then s!"sload@{s}" else s!"sload@{s}.{j}"
  | (.warpValue s j m) => s!"warp@{s}{if j = 0 then "" else s!".{j}"}{maskSuffix m}"
  | (.warpTrips s m) => s!"trips@{s}{maskSuffix m}"
  | (.ctaTrips s) => s!"ctrips@{s}"
  | .srcIter d => if d = 0 then "k'" else s!"k'{d}"
  | .outer d => s!"K{d}"
  | (.memRead s j) => if j = 0 then s!"read@{s}" else s!"read@{s}.{j}"
  | (.otherRead s j) => if j = 0 then s!"read'@{s}" else s!"read'@{s}.{j}"
  | (.initReg c i) => s!"reg0@{c}.{i}"
  | (.otherInitReg c i) => s!"reg0'@{c}.{i}"
  | .boxElem => "n"
  | .otherTid => "tid'"
  | .accessPart => "part"
  | .otherAccessPart => "part'"
  | .raceChoice id _ => s!"race#{id}"
  | (.tmapBase a) => s!"base[{a}]"
  | (.tmapDim a i) => s!"dim[{a}].{i}"
  | (.tmapStride a i) => s!"stride[{a}].{i}"
  | (.tmapBox a i) => s!"box[{a}].{i}"
  | (.tmapElem a) => s!"elem[{a}]"
  | (.tmapSwizzle a) => s!"swizzle[{a}]"
  | (.tmapRank a) => s!"rank[{a}]"
  | (.outIndex k) => s!"i{k}"
  | (.specValue k) => s!"specValue{k}"
  | .hole i => if i == 0 then "□" else s!"□{i}"
  | .readCell j => s!"cell{j}"
  | .bound k => s!"j{k}"
  | .given x => s!"given({x})"
  | .univ k _ => s!"u{k}"
  | .copyIndex g d => s!"copy{g}.{d}"
  | .partIndex s d => s!"part{s}.{d}"
  | .familyInst s => s!"inst{s}"
  | .copyHole k => s!"▢{k}"
  | .sharedWindowHigh => "window"
  | .waitProbe s => s!"probe@{s}"
  | .nestStart k s => s!"nS{k}({if s then "k'" else "k"})"
  | .nestTotal t => s!"nT{t}"
  | .carriedAt s c i t k => s!"carried@{s}({c},{i})[{t},{k}]"
  | .carriedHwAt s c i t k => s!"carriedHw@{s}({c},{i})[{t},{k}]"
  | .cutAt s a t => s!"cut@{s}[{a},{t}]"
  | .readAt g s j t k => s!"read@{s}.{j}(g{g})[{t},{k}]"
  | .readHwAt g s j t k => s!"readHw@{s}.{j}(g{g})[{t},{k}]"
  | .wgElemAt g s w t k n => s!"wgmma@{s}.{if w == 0 then "A" else "B"}(g{g})[{t},{k},{n}]"
  | .wgElemHwAt g s w t k n => s!"wgmmaHw@{s}.{if w == 0 then "A" else "B"}(g{g})[{t},{k},{n}]"
  | .familyAt g s f t k is => s!"read@{s}#{f}(g{g})[{t},{k},{is}]"
  | .familyHwAt g s f t k is => s!"readHw@{s}#{f}(g{g})[{t},{k},{is}]"
  | .dotTyAt g s j => s!"dotTy@{s}.{j}(g{g})"
  | .dotLenAt g s j => s!"dotLen@{s}.{j}(g{g})"
  | .dotFactorHwAt g s j t k i r => s!"dotHw@{s}.{j}(g{g})[{t},{k}].{i}.{if r then 1 else 0}"
  | .familyDotTyAt g s f => s!"dotTy@{s}#{f}(g{g})"
  | .familyDotLenAt g s f => s!"dotLen@{s}#{f}(g{g})"
  | .familyDotFactorHwAt g s f t k is i r => s!"dotHw@{s}#{f}(g{g})[{t},{k},{is}].{i}.{if r then 1 else 0}"

def packTyName : PackTy → String
  | .b32 => "b32" | .b64 => "b64" | .b128 => "b128"

def runName : RUn → String
  | .neg => "-" | .exp => "exp" | .log => "log" | .sqrt => "sqrt" | .tanh => "tanh" | .abs => "abs"
  | .ofInt => "real" | .pow n => s!"pow{n}" | .negInf => "-∞" | .posInf => "+∞" | .pi => "π"

def roundName : IRnd → String
  | .rz => "trunc" | .rn => "rint" | .rm => "floor" | .rp => "ceil"

def rbinName : RBin → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .max => "max" | .min => "min"

def zbinName : ZBin → String
  | .add => "+" | .sub => "-" | .mul => "*" | .ediv => "/" | .emod => "%" | .tdiv => "/t" | .tmod => "%t"
  | .min => "min" | .max => "max" | .pow => "^"

def redOpName : RedOp → String
  | .iadd | .radd => "Σ" | .imul | .rmul => "Π" | .imax | .rmax => "max" | .imin | .rmin => "min"
  | .and => "∀" | .or => "∃" | .msum => "Σmma"

/-- The indices a list of them (`Fn2.idxCons`) holds. -/
def idxList : SymTerm → List SymTerm
  | .app2 .idxCons i rest => i :: idxList rest
  | _ => []

/-- An `initElem` cell's coordinates after the first, as one term: the second alone (two in all), else
their list (`Fn2.idxCons`, ending in `0`). -/
def cellCoordsTerm : List SymTerm → SymTerm
  | [c] => c
  | cs => cs.foldr (fun c acc => SymTerm.mk2 .idxCons c acc) (.const 0)

/-- The coordinates `cellCoordsTerm` gives as one term. -/
def cellCoordsAfter (c : SymTerm) : List SymTerm :=
  match c with
  | .app2 .idxCons .. => idxList c
  | c => [c]

mutual
def renderWith (N : RenderNames) : SymTerm → String
  | .const z => (N.const z).getD (toString z)
  | .var v => (N.var v).getD v.render
  | .unknown => "?"
  | .app1 .pnot a => renderNotWith N a
  | .app1 (.cvt ..) a | .app1 (.iun .abs _) a => (renderWith N a)
  | .app1 (.iun .neg _) a => s!"-{(renderWith N a)}"
  | .app1 (.iun .not _) a => s!"~{(renderWith N a)}"
  | .app1 (.cvtData _ _ dt st _ _) a => s!"cvt.{ctyName dt}.{ctyName st}({(renderWith N a)})"
  | .app1 (.fun1 op _ t) a => s!"{funName op}.{ftyName t}({(renderWith N a)})"
  | .app1 (.cvtFromF8x2 f) a => s!"cvt.f16x2.{match f with | .e4m3 => "e4m3" | .e5m2 => "e5m2"}x2({(renderWith N a)})"
  | .app1 .clcCanceled a => s!"clc.is_canceled({(renderWith N a)})"
  | .app1 (.clcCtaid d) a => s!"clc.ctaid.{match d with | 0 => "x" | 1 => "y" | _ => "z"}({(renderWith N a)})"
  | .app1 (.initCell w) a => s!"M0.b{w.bits}[{(renderWith N a)}]"
  | .app1 (.initShared w) a => s!"S0.b{w.bits}[{(renderWith N a)}]"
  | .app1 (.bufferCell b w) a => s!"B{b}.b{w.bits}[{(renderWith N a)}]"
  | .app1 .e2m1Value a => s!"e2m1({(renderWith N a)})"
  | .app1 (.lo p) a => s!"lo.{packTyName p}({(renderWith N a)})"
  | .app1 (.hi p) a => s!"hi.{packTyName p}({(renderWith N a)})"
  | .app1 (.real .negInf) _ => "-∞"
  | .app1 (.real .posInf) _ => "+∞"
  | .app1 (.real .ofInt) a => renderWith N a
  | .app1 (.real op) a => s!"{runName op}({(renderWith N a)})"
  | .app1 (.roundInt r) a => s!"{roundName r}({(renderWith N a)})"
  | .app1 (.specElem t _) a => s!"{t}[{renderIdxWith N a}]"
  | .app1 (.finalCell w) a => s!"M1.b{w.bits}[{(renderWith N a)}]"
  | .app1 (.decodeFloat F) a => s!"decode.e{F.ebits}m{F.mbits}({(renderWith N a)})"
  | .app1 .cellUnchanged a => s!"unchanged({(renderWith N a)})"
  | .app1 .byteOwner a => s!"owner({(renderWith N a)})"
  | .app1 (.byteCoord v l) a => s!"coord{v}.{l}({(renderWith N a)})"
  | .app1 (.cover sites) a => s!"cover@{sites}({renderIdxWith N a})"
  | .app1 (.coverIter sites) a => s!"coverIter@{sites}({renderIdxWith N a})"
  | .app1 (.nestSum key) a => s!"nS{key}({(renderWith N a)})"
  | .app1 (.nestTile key site) a => s!"nK{key}_{site}({(renderWith N a)})"
  | .app1 (.swizzle b m s) a => s!"swizzle<{b},{m},{s}>({(renderWith N a)})"
  | .app1 f a => s!"{reprStr f}({(renderWith N a)})"
  | .app2 (.real op@(.max)) a b | .app2 (.real op@(.min)) a b => s!"{rbinName op}({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.real op) a b => s!"({(renderWith N a)} {rbinName op} {(renderWith N b)})"
  | .app2 (.realCmp c) a b => s!"{(renderWith N a)} {cmpName c} {(renderWith N b)}"
  | .app2 (.zbin op@(.max) _) a b | .app2 (.zbin op@(.min) _) a b => s!"{zbinName op}({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.zbin op _) a b => s!"({(renderWith N a)} {zbinName op} {(renderWith N b)})"
  | .app2 (.zcmp c) a b => s!"{(renderWith N a)} {cmpName c} {(renderWith N b)}"
  | .app2 (.tripsOf s) a b => s!"trips@{s}({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.cutValue s _) a b => s!"cut@{s}({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.carried site c i) t k =>
    s!"%{match c with | 0 => "p" | 1 => "rc" | 2 => "rs" | 3 => "r" | _ => "rd"}{i}@{site}[{(renderWith N k)}]" ++
      (if t == .var .tid then "" else s!" of thread {(renderWith N t)}")
  | .app2 (.setp c _) a b => s!"{(renderWith N a)} {cmpName c} {(renderWith N b)}"
  -- adding a constant in the upper half of the width: subtracting its complement
  | .app2 (.ibin .add t) a (.const c) =>
    if 2 ^ (t.width.bits - 1) ≤ c ∧ c < 2 ^ t.width.bits then s!"({(renderWith N a)} - {2 ^ t.width.bits - c})"
    else s!"({(renderWith N a)} + {c})"
  | .app2 (.ibin .min _) a b => s!"min({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.ibin .max _) a b => s!"max({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.ibin op _) a b =>
    let o := match op with
      | .add => "+" | .sub => "-" | .mulLo => "*" | .div => "/" | .rem => "%" | .and => "&"
      | .or => "|" | .xor => "^" | .min => "min" | .max => "max" | .mulHi => "*hi" | .maxRelu => "maxrelu"
    s!"({paren a.isCmp (renderWith N a)} {o} {paren b.isCmp (renderWith N b)})"
  | .app2 (.shl _) a b => s!"({(renderWith N a)} << {(renderWith N b)})"
  | .app2 (.shr _) a b => s!"({(renderWith N a)} >> {(renderWith N b)})"
  | .app2 (.pbin op) a b =>
    s!"({(renderWith N a)} {match op with | .and => "∧" | .or => "∨" | .xor => "⊕"} {(renderWith N b)})"
  | .app2 (.fbin op _ t) a b => s!"{fbinName op}.{ftyName t}({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.fsetp c u t hi) a b => s!"setp.{cmpWord c}{if u && !(c matches .num | .nan) then "u" else ""}.{ftyName t}{if hi then ".hi" else ""}({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.cvtPack t) a b => s!"cvt.{ftyName t}.f32({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.cvtToF8x2 f) a b =>
    s!"cvt.satfinite.{match f with | .e4m3 => "e4m3x2" | .e5m2 => "e5m2x2"}.f32({(renderWith N a)}, {(renderWith N b)})"
  | .app2 .mmaAcc a b => s!"mma.acc({(renderWith N a)}, {(renderWith N b)})"
  | .app2 .mmaSum a b => s!"mma.add({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.readOf g s j) a b => s!"read@{s}{if j == 0 then "" else s!".{j}"}[g{g}]({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.readIn s j) a b => s!"read@{s}{if j == 0 then "" else s!".{j}"}({(renderWith N a)}, {(renderWith N b)})"
  | .app2 (.initElem (.tmap p) w) a b@(.app2 .idxCons _ _) => s!"T{p}.b{w.bits}[{renderWith N a}, {renderIdxWith N b}]"
  | .app2 (.initElem t w) a b => match N.tensor t, t with
    | some n, .ptr _ [] => s!"{n}[{renderWith N a}]"
    | some n, _ => s!"{n}[{renderWith N a}, {renderWith N b}]"
    | none, _ =>
      s!"{match t with | .tmap a => s!"T{a}" | .ptr p _ => s!"P{p}"}.b{w.bits}[{renderWith N a}, {renderWith N b}]"
  | .app2 (.pack p) a b => s!"pack.{packTyName p}({(renderWith N a)}, {(renderWith N b)})"
  | .app2 f a b => s!"{reprStr f}({(renderWith N a)}, {(renderWith N b)})"
  | .app3 .selp c a b => s!"({(renderWith N c)} ? {(renderWith N a)} : {(renderWith N b)})"
  | .app3 (.madLo _) a b c => s!"({(renderWith N a)} * {(renderWith N b)} + {(renderWith N c)})"
  | .app3 (.ffma _ t) a b c => s!"fma.{ftyName t}({(renderWith N a)}, {(renderWith N b)}, {(renderWith N c)})"
  | .app3 (.wgElemOf g s w) a b c => s!"wgmma@{s}.{if w == 0 then "A" else "B"}[g{g}]({(renderWith N a)}, {(renderWith N b)}, {(renderWith N c)})"
  | .app3 (.familyReadOf g s f) a b c => s!"read@{s}#{f}[g{g}]({(renderWith N a)}, {(renderWith N b)}, {(renderWith N c)})"
  | .app3 (.reduce op k) lo hi body =>
    s!"({redOpName op} {(Var.bound k).render} ∈ [{(renderWith N lo)}, {(renderWith N hi)}), {(renderWith N body)})"
  | .app3 f a b c => s!"{reprStr f}({(renderWith N a)}, {(renderWith N b)}, {(renderWith N c)})"

/-- A list of indices (`Fn2.idxCons`), comma-separated. -/
def renderIdxWith (N : RenderNames) : SymTerm → String
  | .app2 .idxCons i (.const 0) => renderWith N i
  | .app2 .idxCons i rest => s!"{renderWith N i}, {renderIdxWith N rest}"
  | _ => ""

/-- The negation of a predicate: a comparison flips. -/
def renderNotWith (N : RenderNames) : SymTerm → String
  | .app2 (.setp c _) a b => s!"{(renderWith N a)} {cmpName (negCmp c)} {(renderWith N b)}"
  | .app1 .pnot a => (renderWith N a)
  | a => s!"¬({(renderWith N a)})"
end

def render (x : SymTerm) : String := renderWith {} x
def renderNot (x : SymTerm) : String := renderNotWith {} x

/-- `x` to depth `d`, each subterm below it `?`. A term shares its subterms, and its rendering is its
tree, exponentially larger: a message names a term by this head of it, of at most `3 ^ d` operations. -/
def upTo : Nat → SymTerm → SymTerm
  | 0, _ => .unknown
  | d + 1, .app1 f a => .app1 f (upTo d a)
  | d + 1, .app2 f a b => .app2 f (upTo d a) (upTo d b)
  | d + 1, .app3 f a b c => .app3 f (upTo d a) (upTo d b) (upTo d c)
  | _, x => x

/-- A term in a message: its head to depth 6 (`upTo`). -/
def preview (x : SymTerm) : String := (x.upTo 6).render

/-- `x` with each subterm `f` gives a term for replaced by it (at the outermost place `f` gives one;
with `again`, that term rewritten in turn: a choice decided, its side's), the others rebuilt from their
operands' (`fold`: by `mk1`, `mk2`, `mk3`, folded; else as they are), each shared subterm once (a term
is a DAG: a walk of its tree is exponential in the worst case). -/
partial def rewriteSubterms (f : SymTerm → Option SymTerm) (x : SymTerm) (fold : Bool := true) (again : Bool := false) :
    SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo SymTerm) SymTerm := memo x do match f x with
    | some y => if again then go y else pure y
    | none => match x with
      | .app1 g a => do
        let a' ← go a
        pure (if a'.addr == a.addr then x else if fold then mk1 g a' else .app1 g a')
      | .app2 g a b => do
        let (a', b') := (← go a, ← go b)
        pure (if a'.addr == a.addr && b'.addr == b.addr then x else if fold then mk2 g a' b' else .app2 g a' b')
      | .app3 g a b c => do
        let (a', b', c') := (← go a, ← go b, ← go c)
        pure (if a'.addr == a.addr && b'.addr == b.addr && c'.addr == c.addr then x
          else if fold then mk3 g a' b' c' else .app3 g a' b' c')
      | x => pure x

/-- `x` rebuilt bottom up, `g` at each node once its operands are rebuilt (by their constructors), each
shared subterm once. -/
def rebuildShared (g : SymTerm → SymTerm) (x : SymTerm) : SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo SymTerm) SymTerm := match x with
    | .app1 f a => memo x do pure (g (.app1 f (← go a)))
    | .app2 f a b => memo x do pure (g (.app2 f (← go a) (← go b)))
    | .app3 f a b c => memo x do pure (g (.app3 f (← go a) (← go b) (← go c)))
    | x => pure (g x)

/-- `x` with each subterm equal to `old` replaced by `new` (each shared subterm once). -/
def replaceSubterm (x old new : SymTerm) : SymTerm :=
  x.rewriteSubterms fun y => if y == old then some new else none

/-- The indices `x` reads free: `Var.bound j` outside each reduction of index `j` around it, each shared subterm
once (a subterm's free indices its own, whatever is around it). -/
def freeIndices (x : SymTerm) : List Nat :=
  ((go x).run' {}).toList
where
  go (x : SymTerm) : StateM (Memo (Std.HashSet Nat)) (Std.HashSet Nat) := match x with
    | .var (.bound j) => pure (({} : Std.HashSet Nat).insert j)
    | .app3 (.reduce _ j) lo hi body => memo x do
      let b := (← go body).erase j
      pure ((← go lo).fold (·.insert ·) ((← go hi).fold (·.insert ·) b))
    | .app1 _ a => memo x do go a
    | .app2 _ a b => memo x do pure ((← go a).fold (·.insert ·) (← go b))
    | .app3 _ a b c => memo x do pure ((← go a).fold (·.insert ·) ((← go b).fold (·.insert ·) (← go c)))
    | _ => pure {}

/-- The indices `y` reads that no reduction in it binds (`inner` those bound around it), each reduction's index named by
its level (`Var.bound j` in the body of `reduce _ j`): the indices of the reductions around it it reads (DAG-memoized). -/
def reductionFreeIndices (y : SymTerm) (inner : List Nat := []) : List Nat :=
  if inner.isEmpty then y.freeIndices else y.freeIndices.filter (!inner.contains ·)

/-- `f` of each subterm of `x` from its operands' results, bottom up (a leaf's from none), each shared
subterm once. -/
def foldShared {α : Type} [Inhabited α] (f : SymTerm → List α → α) (x : SymTerm) : α :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo α) α := match x with
    | .app1 _ a => memo x do pure (f x [← go a])
    | .app2 _ a b => memo x do pure (f x [← go a, ← go b])
    | .app3 _ a b c => memo x do pure (f x [← go a, ← go b, ← go c])
    | x => pure (f x [])

/-- Whether `x` is a real of the spec's language: a real operation's, an element's, a reduction's, a float's value, a
choice of such; no integer's, no bit form (DAG-memoized across shared `selp` trees). -/
def realValued (x : SymTerm) : Bool :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (Memo Bool) Bool := match x with
    | .app1 (.real _) _ | .app2 (.real _) _ _ | .app1 (.decodeFloat _) _ => pure true
    | .app1 (.specElem _ ty) _ => pure (ty matches .real | .extReal | .upperExtReal)
    | .app3 (.reduce op _) _ _ _ => pure (op matches .radd | .rmul | .rmax | .rmin | .msum)
    | .app3 .selp _ a b => memo x do
      if !(← go a) then pure false else go b
    | _ => pure false

end SymTerm

/-- The values launch `L` gives the variables of its parameters, special registers and tensor maps:
for checking against a run of the launch, never in the analysis. A thread's index differs between
threads, so it has none here (terms give it through `Var.tid`); a launch holds no global memory, so
neither has a load's value. -/
def _root_.PtxSem.Semantics.Launch.valuation {𝕜 : Type} (L : Launch 𝕜) : Var → Option ℤ
  | .param off w => L.param.intAt? off w
  | .sreg s => if s ∈ [.tidX, .tidY, .tidZ, .laneid] then none else (L.sreg 0 s).map (↑·)
  | .tmapBytes a => (L.tmaps a).map fun m => (m.box.foldl (· * ·) 1 * m.elem.bytes : Nat)
  | _ => none

end PtxSem.Symbolic
