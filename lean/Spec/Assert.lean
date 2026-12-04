module

public import Mathlib.Data.Real.Basic
public import Mathlib.Order.WithBot
public import Spec.Numerics.FloatFormat
public import Spec.SpecDefinition

@[expose] public section

/-! An assertion on a kernel's run at a line of its source: the value the instruction compiled from
that line computes, an integer, satisfies `holds`. The checks prove it of that value before they
assume it, where the value is read (a cut: `Γ ⊢ P` and `Γ, P ⊢ G` give `Γ ⊢ G`). A kernel's asserts
are a file of their own beside its lowered statement (`proofs/Asserts/…`), each with why it holds;
a kernel needs none. -/

namespace Spec

/-- The value the instruction compiled from line `line` of the assert's file computes, in the thread
whose value the assert is of (`KernelAssert.holds` may name it: `bidh = valueAt 489 / valueAt 460`).
An assert that states its value equal to a term of such values (`fun v => v = t`) is an exact cut: the
value replaced by `t` where it is computed, once it is proved. -/
opaque valueAt (line : Nat) : Int

/-- The `f32` value the instruction compiled from line `line` of the assert's file computes, in the same thread,
read exactly as `KernelAssert.holdsExact` reads its own line's (each `f32` operation an exact real one, `-∞` the
bottom): a `holdsExact` term may name another line's float (FA3 FwdCombine's `lse_sum` at `:617`, a sum of
`expf(lse - lse_max_cur)` with `:606`'s `lse_max_cur`). -/
opaque exactValueAt (line : Nat) : WithBot ℝ

/-- The value line `line` of file `file` computes where its code is inlined at line `atLine` of
`atFile` (a constructor's member, `seqlen.h:25` at `flash_fwd_combine_kernel.h:458`), in the same thread. -/
opaque valueOf (file : String) (line : Nat) (atFile : String) (atLine : Nat) : Int

/-- The `k`-th integer line `line` of the assert's file writes (from 0, in program order, its instructions'
results, not only its last one's): a value the line computes on the way to its own (`flash_fwd_kernel.h:912`'s
`(n_block - 1) * kBlockN`, written 0, before its quotient by the page size). -/
opaque valueAtWrite (line : Nat) (k : Nat) : Int

/-- `valueAtWrite` of line `line` of file `file` where its code is inlined at line `atLine` of `atFile` (at any
depth of its inlining: `cute`'s `pointer_base.hpp:155` at `flash_fwd_kernel.h:832`'s copy, written 1, the
copy's source pointer after its thread's offset is added, written 0). -/
opaque valueOfWrite (file : String) (line : Nat) (atFile : String) (atLine : Nat) (k : Nat) : Int

/-- The value line `line` of file `file` computes wherever its instructions are, whatever call site the
PTX's line information gives them (a line whose last instruction's `.loc` has no `inlined_at`:
`fast_math.h:372`'s `cvt.u32.u64` after a join), in the same thread; one value for each register its
copies write. -/
opaque valueIn (file : String) (line : Nat) : Int

/-- A map the source names (Assert.design.md §3.7): CuTe's `Swizzle<B, M, S>::apply` (`cute/swizzle.hpp:76–78`),
`x ^ shiftr(x & yyy_msk, S)`, `yyy_msk` the `B` bits from `M + max(0, S)`. An assert names a line's value so (`v =
Spec.swizzle B M S x`, an exact cut once proved: its VC over bit-vectors, where it is the formula); the queries read it
as a function of its operand with its lemma's instances (one to one, the bits it does not touch kept). -/
opaque swizzle (b m : Nat) (s : Int) (x : Int) : Int

/-- The `k`-th of the values line `line` of file `file` computes where its code is inlined at line `atLine` of
`atFile` (its final instructions' registers, in program order), in the same thread: a line the compiler gave
several of its source's values (FA3 ConvertdQ's `seqlen.h:22` at `flash_bwd_postprocess_kernel.h:170`: the
member `offset_padded` times `:177`'s `kHeadDim`, and the member `offset`, `cu_seqlens[bidb]`). -/
opaque finalOf (file : String) (line : Nat) (atFile : String) (atLine : Nat) (k : Nat) : Int
/-- The `k`-th integer operand that line `line` of the assert's file reads in its last instruction that writes
no integer register (a comparison, a store), read there, in the thread whose value the assert is of: a value
the line reads that no line computes of its own (a variable a call returns, one register two paths write:
`:455`'s `maybe_virtual_batch >= params.b` reads `maybe_virtual_batch`, `operandAt 455 0`). -/
opaque operandAt (line : Nat) (k : Nat) : Int
/-- The `k`-th integer operand of the instruction that writes the value line `line` of the assert's file computes
(`valueAt line`'s instruction, each copy's own), read there, in the same thread: a value the line reads as its last
step's input (CuTe's `Swizzle::apply`, `swizzle.hpp:78`, `offset ^ shiftr(…)`: its `xor`'s first operand the
`offset`, its result the line's value; `v = Spec.swizzle 4 0 4 (valueOperandAt 78 0)`). -/
opaque valueOperandAt (line : Nat) (k : Nat) : Int
/-- Field `field` (a CUDA vector type's `x`, `y`, `z`, `w`: `0` to `3`) of the variable line `line` of the assert's file
computes, in the same thread: the value an assert of that field (`(a[0].w)`) is of. One field of a struct the line moves
whole named in another's statement (FA3 prepare_varlen's `:179`, `BlockMergeSort::Sort` of `int4 batch_coords[1]`: each
thread's tuple a batch's, its key, rows and splits the batch's `w`, `x = sortKey input w`). -/
opaque fieldAt (line : Nat) (field : Nat) : Int
/-- The value of the source variable `srcName` at the launch, as the instance's binding gives it
(`Spec.Lowering.Binding`): a compile-time value's (`.compileTime`, the template's `kMaxSplits`, each instance its
own), or a kernel's parameter's at the launch (`.param`, its path among the kernel's parameters, `params.seqused`:
its bits as an integer, a pointer's address, `0` the null pointer). The flags of the launch an assert's cases split
on (Verus' `if params.seqused != nullptr { … } else { … }`): FA3 FwdCombine varlen's `seqused`, `cu_seqlens`,
`num_splits_dynamic_ptr`, `varlen_batch_idx_ptr`, which the kernel's code and the spec's layout choose on alike. -/
opaque src (srcName : String) : Int
/-- `src` of a kernel's parameter. -/
abbrev param (srcName : String) : Int := src srcName
/-- Element `i` of the source array `srcName` (a pointer parameter's) at the launch: the cell at its pointer plus `i`
of its elements, read as its element's type (`params.cu_seqlens[i]`, as `pre`'s lowering reads `a[i]`). For a lemma's
hypotheses that name a launch array at a variable index: FA3 FwdCombine varlen's `:378`, `Σ_b seqlen_q b ≤ total_q` from
`varlen_batch_idx_ptr` one to one and `cu_seqlens`' bounds (`Check.rows_total_le`); approved 2026-11-16. -/
opaque srcAt (srcName : String) (i : Int) : Int
/-- `operandAt line k` in the CTA's thread 0: the CTA's own value, the same in each of its threads (a block's
coordinates its scheduler hands every thread, FA3 FwdCombine's `m_block` at `:463`, `maybe_virtual_batch` at
`:455`); a buffer's assert (`KernelBufferAssert`) may name it. The check takes the term thread 0 computes there and
refuses it where that term reads the thread's index or its paths give it two values. -/
opaque ctaOperandAt (line : Nat) (k : Nat) : Int
/-- The number of times the instructions compiled from line `line` of the assert's file have run in the
thread before the assert's point, from `0`: an execution count, not a loop's index (it is not reset where an
enclosing loop steps; a pipeline's state across tiles, a loop's step where the line runs once a step). -/
opaque executions (line : Nat) : Int

/-- `executions` of line `line` of file `file` where its code is inlined at line `atLine` of `atFile` (a
library's line, `sm90_pipeline_no_cluster.hpp`, at one of its calls), in the same thread. -/
opaque executionsOf (file : String) (line : Nat) (atFile : String) (atLine : Nat) : Int

/-- `executions` of line `line` of file `file` wherever its instructions are, whatever call site the PTX's
line information gives them, in the same thread. -/
opaque executionsIn (file : String) (line : Nat) : Int

/-- The number of completed phases of the mbarrier line `line`'s wait is on (of the assert's file, at its call site
where it has one), when that wait returns, at its run the assert's point is at, in the same thread: the mbarrier's
state (PTX ISA 9.7.13.15: a phase completes when its pending arrivals and bytes reach 0; the count from 0 at its
`mbarrier.init`), a value like `executions`, not a stage or an order. The deadlock check proves it at every run
(loop_vector.md §30.4: its parity, the paper's Parity condition with what other groups told the thread, and NotLapped);
the race and the deadlock check number the wait by it (§30.3). -/
opaque completedPhases (line : Nat) : Int

/-- `completedPhases` of line `line` of file `file` where its code is inlined at line `atLine` of `atFile` (a library's
wait, CUTLASS's `consumer_wait`, at one of its calls). -/
opaque completedPhasesOf (file : String) (line : Nat) (atFile : String) (atLine : Nat) : Int

/-- The phase of the mbarrier line `line`'s contribution (an arrival, an `expect_tx`, a TMA copy's or a `cp.async`'s
completion) is in when it is performed, that is the mbarrier's completed phases then (PTX ISA 9.7.13.15), at its run the
assert's point is at, in the same thread: a value of the machine's state, as `completedPhases` (loop_vector.md §30.8). -/
opaque arrivalPhase (line : Nat) : Int

/-- `arrivalPhase` of line `line` of file `file` where its code is inlined at line `atLine` of `atFile`. -/
opaque arrivalPhaseOf (file : String) (line : Nat) (atFile : String) (atLine : Nat) : Int

/-- The number of times the instructions the PTX's line information gives line `line` of file `file`, where its
code is inlined at line `atLine` of `atFile`, run in one iteration of the loop holding loops they are in (a
persistent kernel's tile loop: one tile; with no such loop, the thread's run), in the thread whose value the assert is of: each instance in that
iteration's body once, each in an inner loop once an iteration of it. Of the PTX's lines: where nvcc unrolls a
loop, the copies it adds may carry another line (FA3's producer loop, `#pragma unroll 2`: its two copies'
synchronizations at `mainloop_fwd_sm90_tma_gmma_ws.hpp:864`, its peeled iteration's at `:871`'s). -/
opaque executionsPerTile (file : String) (line : Nat) (atFile : String) (atLine : Nat) : Int


/-- `src` of a compile-time value of the kernel's instance. -/
abbrev constant (srcName : String) : Int := src srcName

/-- The value line `line` of file `file` computes, inlined at line `atLine` of `atFile`, at the same
iteration of its enclosing loop as the assert's value is at its own loop's (the `k`-th iteration's for
the `k`-th's), in the threads that run that line, which may be other threads than the assert's (a
persistent kernel's producer warp and its consumers, each with its own loop over one tile sequence). -/
opaque valueAtIteration (file : String) (line : Nat) (atFile : String) (atLine : Nat) : Int

/-- `valueAtIteration` of the instruction at PTX line `ptxLine` (parallel to `KernelAssert.ptx` and `registerAtPtx`,
for inlined helper lines shared across warps such as `tile_scheduler.py:110` where `-lineinfo` carries no `inlined_at`). -/
opaque valueAtIterationPtx (ptxLine : Nat) : Int

/-- `valueAtIteration`'s value in the CTA of rank `rank` of the assert's thread's cluster: that line's value at the same
iteration in that CTA's threads that run it. A value every CTA of a cluster computes alike (FA4's CLC responses, each
`try_cancel … .multicast::cluster::all` written to every CTA of the cluster: each CTA's scheduler warp's `work_tile` at
an iteration its rank 0 CTA's). -/
opaque valueAtIterationInCta (file : String) (line : Nat) (atFile : String) (atLine : Nat) (rank : Nat) : Int

/-- The register the `k`-th integer write of line `line` of file `file` (where its code is inlined at line `atLine` of
`atFile`; every instruction of every copy of it, in program order) writes, as it holds at the assert's instruction
(after it), in the same thread: a loop's carried value at the iteration the assert's instruction is in, where that
line wrote the register before the loop (its initial value) and the loop writes it on (DeepGEMM paged MQA's scheduler,
`current_q_atom_idx`, the constructor's `sm90_paged_mqa_logits.cuh:203`, stepped at `:235`). A loop invariant's
statement (`AssertGoal.invariant`) names the loop's state so. -/
opaque registerOf (file : String) (line : Nat) (atFile : String) (atLine : Nat) (k : Nat) : Int

/-- The register written by the `k`-th integer destination of the instruction at PTX line `ptxLine`
(for PTX files without `-lineinfo`, parallel to `KernelAssert.ptx` and `registerOf`), read at the
assert's own point (`atCutSite`) in the same thread. -/
opaque registerAtPtx (ptxLine : Nat) (k : Nat) : Int

/-- The index of the assert's own instruction among the values of its line (its sites: every copy's, from 0 in program
order, as `lineFinalSites` gives them), a constant at each of them: a statement of an unrolled line by which copy it
is (DeepGEMM `sm90_fp8_gemm_1d2d`'s promotion `:341`, `shifted_accum[i * 4] += …` unrolled over 8 K blocks of a flat
iteration and 16 accumulators: the `u`-th block's `i`-th at `16 u + i`, by the PTX's order). -/
opaque ownIndex : Int

/-- The value of the variable line `line` of the assert's file (of its call site's, where it has one, as `valueAt`)
assigns, as it holds at the assert's point, in the same thread: the register the line's one integer write writes, a
loop's carried value at the iteration the assert's instruction is in (DeepGEMM paged MQA's `q_iter_idx`, `:238`'s
`get_q_pipeline(q_iter_idx ++)`, at the math warpgroups' task loop's iteration). A source variable named by the line
that assigns it, not by a write's index (`registerOf`'s): a line whose instructions write more than one integer
register names no one variable, refused. -/
opaque current (line : Nat) : Int

/-- `current` of line `line` of file `file` where its code is inlined at line `atLine` of `atFile` (a kernel's own
line where `atFile`, `atLine` are `file`, `line`). -/
opaque currentOf (file : String) (line : Nat) (atFile : String) (atLine : Nat) : Int

/-- The second event of an order an assert states (`KernelAssert.before`): line `line` of file `file` (where
its code is inlined at `inlinedAt`), a synchronization's instruction, in the threads `threads t t'` relates to
each thread `t` of the assert's own, at the same state of the loops both step (a pipeline state each runs, the
same value at the two: `smem_pipe_read`). -/
structure Before where
  file : String
  line : Nat
  inlinedAt : Option (String × Nat) := none
  /-- the thread `t'` of the second event for the assert's thread `t`: `t / 128 = t' / 128 ∧ t' % 128 = 0` -/
  threads : Nat → Nat → Bool
  /-- the lines the order's proof goes through, in order (a proof hint, Verus' `by`): its path of happens-before edges
  from the first event to the second passes an instruction of each, at the same state of the loops; between two in one
  group of threads program order, between two in different groups one edge ordering every pair of threads (a barrier's
  round, an mbarrier's phase). None: the shortest such path -/
  via : List (String × Nat) := []

/-- The goal an assert's `cases` split (`KernelAssert.goal`): its own `holds`, the final value of the
output its line stores (the spec's goal for that store, Verus' `if c { … } else { … }` in an `ensures`'
proof), the deadlock check's tile programs, or a pipeline's ring. -/
inductive AssertGoal where
  | holds
  | finalValue
  /-- the deadlock check's tile programs, each built in each of the assert's `cases` (of `executionsPerTile`):
  where a case fixes a part of the tiles' parameters their synchronization reads (an unrolled loop's peeled
  iteration, by its trip count's parity), that part its value there -/
  | tiles
  /-- the count functions' order lemma for the deadlock check's VCs of the kernels it is for (Verus' `broadcast use`):
  past an argument at least its weight more, `0 ≤ a < b → nS(a) + w(a) ≤ nS(b)`, instantiated at the arguments each VC
  reads (not at the base point `0` the definition adds); a consequence of the definition and the weights not below 0,
  each of them a VC (`HB.nestFnVCs`). Without it a VC carries the definition alone (`nS(0) = 0`, the next argument its
  weight more, the closed form): its line is the synchronization it is stated for, not read -/
  | countOrder
  /-- the deadlock check's VCs about the object the line's synchronization is on (an mbarrier, a ring, a named barrier)
  split by their iterations (Verus' `by (cases …)`): each loop's iteration at its first, `≤ 0`, and after, `≥ 1`; each
  case a VC of its own, and one that the cases cover the VC's hypotheses. The prover's split: the tool states the cases
  and checks each, it chooses none -/
  | splitIterations
  /-- as `splitIterations`, by the order of the two groups' tiles a VC names (`kk < k`, `kk = k`, `kk > k`: the
  iteration of its other operation's loop against its own's) -/
  | splitTiles
  /-- the line's wait: the object each contribution to the object of `before`'s line, after this wait in its group's
  iteration, goes through for its G1 and G2 witness (a ring of two objects: the contribution's group waits on this
  one, the other side contributes to it after its own wait on the first), in place of its group's nearest; the
  prover's choice, the tool's VCs check it (`before` names the contributions' line here, not an order) -/
  | through
  /-- the structural check's `ReadCells` of the reads compiled from the assert's line (a load of a table a view's place
  reads its cell from, `paged_kv.h:160`'s `mPageTable[…]`): proved in each of the assert's `cases` (each a condition of
  the launch, `Spec.src`, closed: no line's value), and the cases shown to cover every launch (`⋁ cases`). The prover's
  split (Verus' `assert … by { if c { … } else { … } }`): the tool states the cases and checks each, it chooses none.
  Nothing of the line's value assumed (`holds := fun _ => True`, no cut) -/
  | readCells
  /-- a loop invariant (`proofs/Asserts/Assert.design.md`, `loop invariant Inv`): `holds` (its value not read) a
  statement of the registers the loop carries (`registerOf`) at the assert's instruction, the first of the loop's
  body, where the iteration's state is the loop's carried state. Its VCs: at the first iteration (`k = 0`, the
  carried registers their initial values), and from an iteration that runs to the next (`Inv(k)`, the iteration
  running, the loop's step ⊢ `Inv(k + 1)`). Assumed at every iteration of the loop, where a check reads the carried
  registers at it (the design's rule: at iteration `k` the VC assumes it only at `k' < k`). The instruction's value
  kept, no cut (`holds := fun _ => …`) -/
  | invariant
  /-- a use count, at a loop's first instruction (as `invariant`): `holds := fun _ => Spec.executions L = T`, the number
  of times line `L`'s synchronization (its instructions inlined from it too) has run in the thread before the point is
  `T`, a term of the loop's state (`Spec.current`, its counter): the deadlock and race checks count that
  synchronization's uses (its ring's, `ring`) by `T` at each iteration of a loop whose uses are data's, not by their own
  sum over the iterations (the user's count, 2026-11-18: "如果允许自己给assertion 计数的话，那就不自己推"). Its VCs the
  loop invariant's (the first iteration and the step), each line's count its execution counter at the instruction (a
  register of the run, 0 at the start, one more at the first instruction of each run of the line, on the paths that
  reach it, `PtxSem.Symbolic.PathRun.execSites`; carried by the loop as any register) -/
  | count
  /-- an order of two lines' runs in the thread by their numbers, at the first instruction of line `B`'s runs (the
  assert's line): `holds := fun _ => Spec.executions A ≥ Spec.executions B + c` (`c` a constant), so line `A`'s runs
  numbered below `n + c` all come before line `B`'s run numbered `n` (each from 0). The race check's order through
  the group (`DRF` `hbByCounts`): a wait (`A`) that passed at the number a batch has, before a release (`B`) the other
  side waited for, in the group's program order, from the two numbers alone, at no iteration of its loop (DeepGEMM
  paged MQA's math warpgroups: their Q full wait `:239` and the empty release of the stage before, `:235`). Its VC a
  value assert's, each line's count its execution counter at the instruction (`count`'s), the loops' invariants and use
  counts assumed at the iterations it reads -/
  | runOrder
  deriving Inhabited, BEq

/-- How an assert's statement of the spec's inputs (its spec VC, `value F:L spec`) is proved, the prover's declaration
(Verus' `by (…)`): the tool proves it the way declared and reads none of it from how the statement is written. -/
inductive AssertProver where
  /-- the integers' queries of its statement at each value its line computes (`check --goals asserts`) -/
  | integers
  /-- its line's value as a view's final values, proved by rewriting as an output's (`check --goals "assert F:L"`):
  its statement `premise → v = rhs`, the value a term of the spec's -/
  | rewrite
  deriving Inhabited, BEq

/-- The proofs an assert is for: its facts enter only theirs (an assert of the numerics' ranges no DLF or race
query's, a functional cut no other's). -/
inductive AssertUse where
  | dlf
  | race
  | functional
  | numerics
  deriving Inhabited, BEq

structure KernelAssert where
  /-- the source file, by its name (`flash_fwd_combine_kernel.h`) -/
  file  : String
  line  : Nat
  /-- what the value, an integer, satisfies (other lines' values by `valueAt`) -/
  holds : Int → Prop
  /-- the value read signed (a C `int`), or unsigned, at its register's width -/
  signed : Bool := true
  /-- the value the assert is of: none, the line's (the value it stores or computes); `some k`, the `k`-th
  integer operand the line reads in its last instruction that writes no integer register, read there
  (`operandAt line k`'s): a value no line computes of its own (a variable a call returns, one register two
  paths write). FA3 FwdCombine varlen's `maybe_virtual_batch` at `:455`, the scheduler's two paths joined
  (`:452`, `:454` compile to no instruction). Its register opaque from there on, the cut's -/
  operand : Option Nat := none
  /-- of a line the compiler gave several of its source's values (its final instructions' registers): the `k`-th
  of them in program order (`finalOf`'s); none, every one (FA3 ConvertdQ's `seqlen.h:22`, `offset_padded ·
  kHeadDim` and `offset`) -/
  final : Option Nat := none
  /-- the call site the line's code is inlined at (a library's line, `fast_math.h:337`, at one of its
  calls, `flash_fwd_combine_kernel.h:495`): its instances there; `valueAt` then names that file's lines -/
  inlinedAt : Option (String × Nat) := none
  /-- the instructions the assert is of, by their lines in the PTX file (each one's value: the register it writes,
  a store's the value it stores), in place of the line's (`file` and `line` then name it for the reader): where the
  PTX's `.loc` (one holds to the next) puts other instructions under the line, the compiler's moved or rewritten
  ones that keep no location of their own (FA3 BwdSm90 entries 5–7, `block.h:90`'s `ceil_div` followed by a lane's
  `tid & 31` and `num_batch * num_head` hoisted before a loop). One set for every kernel of the file: a line of
  the PTX file is one kernel's. none: the line's instructions, by `.loc` -/
  ptx : List Nat := []
  /-- proved propositions its proof uses, each a theorem applied to the lines' values (Verus'
  `assert … by { lemma(…); }`): `⟨_, Check.fastDivmod_quotient n d s m⟩`. Each one's hypotheses (the
  arrows before its conclusion) are proved of the values first, each on its own; its conclusion is then
  a fact of the assert's query. -/
  facts : List { p : Prop // p } := []
  /-- an order the assert states in place of a value (`holds` not read): its line's synchronization (a wait), in
  each thread `t` that runs it, happens before the second event's (`Before`, a release) in the thread `t'` its
  `threads` relates, at the same state of their loops (`→hb`, the semantics' happens-before):
  `∀ t t' s, threads t t' ∧ state(t) = state(t') = s ⇒ line(t, s) →hb before.line(t', s)` -/
  before : Option Before := none
  /-- the cases its goal's proof is by, of the value as `holds` (Verus' `assert(P) by { if c { … } else
  { … } }`: `[fun _ => c, fun _ => ¬c]`): the goal proved in each case, assuming it, and the cases shown to
  cover every run (`⋁ cases`), each one query; none, no split -/
  cases : List (Int → Prop) := []
  /-- the goal `cases` split: its own `holds` (the default), or the final value of the output its line
  stores (`holds := fun _ => True`: FA3 FwdCombine's O, the remainder loop's `max_valid_split < 3` or not,
  `valueAt 660`) -/
  goal : AssertGoal := .holds
  /-- what the line's `f32` value read exactly satisfies (each `f32` operation an exact real one, as the final
  values read the kernel; `-∞` the bottom): `fun v => v = t`, `t` in the spec's terms (its state's and
  inputs', its sizes, in an assert over the spec, `Asserts`; the lines' values, the spec's tensor operations), a cut: the value `t` from the line on, `t` proved
  of it apart; `fun v => lo ≤ v ∧ v ≤ hi`, `lo` and `hi` rational literals, an assumption of its range (the
  value kept, the numerics' `ErrorBound` reading the range). none: the assert is of an integer, `holds`. Over the
  field it names, `⟨𝕜, fun v => …⟩`: an assert over the spec its spec's own (a source `float` variable's value one of
  the spec's tensors' elements: FA3 FwdSm90's `row_sum(mi)` after `softmax.h:151` its `softmax_lseaccum`), `ℝ` for a
  statement of other lines' floats (`exactValueAt`) -/
  holdsExact : Option ((𝕜 : Type) × (WithBot 𝕜 → Prop)) := none
  /-- its line's value read only where its premises hold (its pins in their ranges, its antecedents): a claim of the
  assert at each write that reads the value, proved with that write's goal; there the value its stated one, no choice
  on the premises (`KernelBufferAssert.readsInDomain`'s, of a line's value: FA3 FwdSm90's `lse` after `softmax.h:151`,
  stored by `epilogue_fwd.hpp:303` only at a row below `seqlen_q`) -/
  readsInDomain : Bool := false
  /-- its VCs read the values its line reads from memory as their writers wrote them (each read resolved and expanded,
  a shuffle's the source lane's): a reveal, as Verus' `reveal`. Without it each value read is any value, the VC's one
  form, an abstraction whose model is no counterexample. One form a VC, chosen here, never both (2026-11-23: the
  expanded form asked after the other, r49's FA3 asserts, held none of 105; FwdCombine's `:602`, `:660` need it) -/
  expandReads : Bool := false
  /-- its VC over bit-vectors (Verus' `assert(P) by (bit_vector)`): a statement of machine bits (a map the source
  names, `Spec.swizzle`, its formula there), proved so; the queries that assume it read it as stated -/
  byBitvector : Bool := false
  /-- the proofs it is for (`AssertUse`): `[]` every proof -/
  proofs : List AssertUse := []
  /-- the line's comparison a branch condition the functional check's rewriting leaves open: an annotation,
  nothing assumed (`holds := fun _ => True`, no cut of the line's value). The conditions the line computes (its
  comparison, its choices' conditions) are not decided by the solver; both sides are kept for the comparison
  after. FA3 FwdCombine's data branches (`lse_max == -INFINITY`, `:606`) and rows in range (`idx < max_idx`,
  `:644`), each asked in every write's every case, open there -/
  openBranch : Bool := false
  /-- an `f32` value's exact reading (the error analysis's exact semantics) in `[lo, hi]`, or an integer's value (read
  as `signed` says): assumed by the error analysis wherever the instruction's value is read, its proof apart (Part A's);
  the value kept as it is, no cut (`holds := fun _ => True`). FA3 BwdSm90: `P = ex2(scale_log2 · S − LSE_log2)`'s
  exponent, at most `ε`, a relation of LSE to the scores interval ranges lose. FA2 `flash_fwd_kernel`: its
  `actual_seqlen_k` (`block_info.h:24`) within `Pre`'s `seqlen_k ≤ 131072`, its key blocks' count (a fold's rounds) read
  from memory -/
  exactRange : Option (Rat × Rat) := none
  /-- an `f32` value the outputs' exact values do not depend on: a shift, every use of it cancelling (FA2's running
  maximum `m`, each score's `exp2((x - m)·s)` rescaled by `exp2((m_prev - m)·s)`, `exp2(u)·exp2(v) = exp2(u + v)`, the
  output `O / l` and the LSE `m·s + log l` the same at any `m`). The error analysis reads it as the hardware's in both
  readings (a value both read the same, error 0: the rescaled sums' rounding alone, no running maximum's error
  compounding over the key blocks); the value kept, no cut (`holds := fun _ => True`). Assumed, its proof apart
  (Part A's, pending) -/
  shift : Bool := false
  /-- an `f32` value that is a weighted average: `O · (1 / L)` (`L == 0 ? 1 : 1 / L`), `O` a sum of products of weights
  at least `0` by values, `L` the sum of the same weights, `0` or at least `1/2` (FA2's `acc_o · inv_sum`, the row's
  probabilities its weights): the error analysis bounds it by the values (`|O / L| ≤ max |v|`) and the weights' errors
  relative to their sum, not by `O`'s absolute error over `L`'s range; the value kept, no cut. Assumed, its proof
  apart (Part A's, pending) -/
  weightedAverage : Bool := false
  /-- an `f32` value whose readings are both `0`, or both at least `c` (FA2's row sum `l` after the quad's reduction,
  `softmax.h:178`'s `sum`: `0` where the row has no key, else at least the row's maximum's key's `exp2(0)`, rounded):
  the error analysis reads a logarithm of it as `-∞` (both readings) or the logarithm of a value at least `c`, and a
  weighted average's companion (`weightedAverage`'s `L`) as `0` or at least `c`; the value kept, no cut. Assumed, its
  proof apart (Part A's, pending) -/
  zeroOrAtLeast : Option Rat := none
  /-- the kernels of the file it is for, each by a part of its name (its template arguments: FA3 BwdSm90's 64×128
  tiles, `NS6_IJNS7_ILi64EEENS7_ILi128EEE`); none, every kernel of the file -/
  kernels : List String := []
  /-- the value it is of: the `k`-th load of global memory (from 0, in program order) the line's value reads
  through the line's instructions, not the line's value (a table's entry a line reads on the way to its own,
  `flash_fwd_kernel.h:914`'s `block_table[block_table_idx_next]` in a pointer's step); none, the line's
  value -/
  load : Option Nat := none
  /-- the value it is of: the `k`-th integer the line writes (from 0, in program order, at its call site:
  `valueAtWrite`), not the line's value (a copy's source pointer `pointer_base.hpp:155` at
  `flash_fwd_kernel.h:916` writes its step's shift, the pointer, then the pointer's next column: the pointer
  `write := some 1`); none, the line's value -/
  write : Option Nat := none
  /-- a ghost assert (Verus' ghost code): its statement a fact of the line's value, the value kept as the
  instruction computes it, not a cut whose value only the statement says (where a query needs the value's
  formula too: FA2 split-KV's page indices, a read's and a candidate write's address computed from one) -/
  ghost : Bool := false
  /-- its statement's conjuncts proved in order, each given those before it (Verus' consecutive asserts of one value,
  `assert(a); assert(b)`): the steps of one proof whose middle values are the value itself (FA3 FwdCombine's FastDivmod
  quotient, `fast_math.h:337`: `q = h / 2^s` and `q < 2^31`, then `q = idx / seqlen`, the shift's and the quotient's one
  `shr`); else its statement asked whole -/
  stepwise : Bool := false
  /-- a library function's contract (`some` the function and where its contract is stated): its statement the
  function's postcondition, assumed and never proved (its VCs not asked, each in the proof record `contract`, an
  axiom of every result that assumes it, as Lean's `#print axioms` lists one). FA3 prepare_varlen's `:179`, cub's
  `BlockMergeSort::Sort`: its merge path's reads at the addresses its keys give, no term of the kernel's -/
  contract : Option String := none
  /-- how its spec VC is proved (`AssertProver`): the integers' queries (the default) or by rewriting, one way each,
  declared. FA3 prepare_varlen, 2026-11-18: `:127`'s spec VC asked both ways, by the integers' queries (not shown) and
  by rewriting (shown), each writing the proof record's one line, the last run's answer standing -/
  proveBy : AssertProver := .integers

/-- A proposition of `n` integers, curried (`Int → ⋯ → Int → Prop`): a cover's domain of its `n` lines' values. -/
def CoverDomain : Nat → Type
  | 0 => Prop
  | n + 1 => Int → CoverDomain n

/-- A cover's witness of its `n` values, curried (`Int → ⋯ → Int → Int × Int`): at a tuple of the domain, the CTA
(`blockIdx.x`) and the iteration of the loop holding the values' lines (`0` where the values are the CTA's alone)
whose values the tuple is. -/
def CoverWitness : Nat → Type
  | 0 => Int × Int
  | n + 1 => Int → CoverWitness n

/-- A cover's proof's lemmas at a tuple of its `n` values, curried (`Int → ⋯ → Int → List {p // p}`): each a proved
proposition of the tuple (Verus' lemma call in the proof of an `exists`, `KernelAssert.facts`' at a tuple). -/
def CoverFacts : Nat → Type
  | 0 => List { p : Prop // p }
  | n + 1 => Int → CoverFacts n

/-- An output element's writers by a cover's tuples, curried in its `n` coordinates (`Int → ⋯ → Int → List (Prop ×
List Int)`): each a condition on the element and the tuple whose CTA (at its iteration) writes it where that holds. -/
def CoverWriters : Nat → Type
  | 0 => List (Prop × List Int)
  | n + 1 => Int → CoverWriters n

/-- The writers of the elements of output `output` (its index in the spec layout's outputs, `Layout.outputs`, the
lowered statement's `output k`; `rank` coordinates) by a cover's tuples, where an
element's address equations hold at several tuples (a box past its group's rows: DeepGEMM K-grouped's D, its map
`[G · M, N]`, a tile's rows from `g · M + 128 · m_block`, `sm90_bf16_gemm.cuh:369`, `:383`, past `M` its next groups'
first rows): `writers e` the tuples whose writes may change the element's value, each where its condition holds;
every other write landing on it changes nothing (a store: there is none; a reduction's add,
`cp.reduce.async.bulk.tensor…add`: it adds 0). Stated with why it holds; assumed (its VC, apart: each listed tuple's
write lands on the element where its condition holds, and each other one there adds 0). -/
structure CoverWriterSet where
  output  : Nat
  rank    : Nat
  writers : CoverWriters rank

/-- Where a cover's value is computed: an assert's line, by its file, line and call site (`KernelAssert`'s `file`,
`line`, `inlinedAt`): the instructions that assert is of. -/
structure CoverAt where
  file      : String
  line      : Nat
  inlinedAt : Option (String × Nat) := none
  /-- the assert's instructions by their PTX lines (`KernelAssert.ptx`), where its line holds several values: FA3
  FwdSm90's `get_block_coord` (`tile_scheduler.hpp:179`), both FastDivmods' remainders at `fast_math.h:343` -/
  ptx       : List Nat := []

/-- A scheduler's cover of its tiles: the values its lines compute (each value at one or more asserts' lines,
`values`; each the CTA's, a function of the CTA's index `blockIdx.x` alone, which the CTA's threads read), take
every tuple `domain` holds of at a CTA of the grid: for each `(v₁, …, vₖ)` with `domain v₁ … vₖ`, a CTA
`x < gridDim.x` whose values are `v₁, …, vₖ`, at every `blockIdx.y` and `blockIdx.z`. The writer of an element
whose address reads the CTA through those values is that CTA. A value is one of the CTA's wherever its
instructions are: each copy of the code holding them (inlined at several call sites, FA3 BwdSm90's
`get_initial_work` at `flash_bwd_kernel_sm90.h:218`, `:232`, `:254`), each instruction the compiler computes it
again by, each arm of a conditional computing it (`tile_scheduler.hpp:450` or `:452` by the section), the same.
`bijective`: besides, every CTA's values are a tuple of `domain` and no two CTAs' the same, the CTAs and the
tuples one to one, so that a sum over the CTAs is a sum over the tuples (an atomic add's final value, its
instances along the grid: FA3 BwdSm90's causal `SingleTileBwdLPTScheduler`, `(block, bidh, bidb)` of
`blockIdx.x`, `tile_scheduler.hpp:441–468`, its grid `num_blocks · num_head · num_batch`, `:412`). Stated with
why it holds; assumed by the checks (its proof, the scheduler's, apart). -/
structure KernelCover where
  /-- its values in order, each where it is computed (one or more asserts' lines) -/
  values : List (List CoverAt)
  /-- the tuples every one of which some CTA's values are (the spec's sizes, the instance's constants by `src`) -/
  domain : CoverDomain values.length
  /-- the CTAs and the tuples one to one (every CTA's values a tuple of `domain`, no two CTAs' the same); a cover per
  iteration (`perIteration`): the CTAs at the iterations their loops run and the tuples -/
  bijective : Bool := false
  /-- the values the CTA's at an iteration of the loop holding their lines, each a function of the CTA and the
  iteration (a persistent scheduler's tile loop, FA3 FwdSm90's `StaticPersistentTileScheduler`: `tile_idx =
  blockIdx.x + k · gridDim.x`, `tile_scheduler.hpp:196`, `:211`): for each tuple of `domain`, a CTA `x <
  gridDim.x` and an iteration `k` of that loop at `x` (below its trip count there) whose values are the tuple.
  Each copy of the loop (the producer's, the consumers') steps the same tiles, the `k`-th iteration of each the
  same values. -/
  perIteration : Bool := false
  /-- the CTA and the iteration at each tuple of the domain, the inverse of the scheduler (a proof hint, the author's,
  Verus' witness of an `exists`): the cover's VC (`cover F:L`) that at each tuple of the domain they are a CTA of the
  grid and an iteration its loop runs, whose values the tuple is; where one to one, that every CTA's values at each
  iteration it runs are a tuple of the domain and the witness at them that CTA and iteration. None: the cover's VC
  not built (not proved) -/
  witness : Option (CoverWitness values.length) := none
  /-- the proved propositions its VC's proof uses at each tuple of the domain (a proof hint, `KernelAssert.facts`' at a
  tuple: `⟨_, lemma …⟩`): each one's hypotheses (the arrows before its conclusion) asked at every tuple of the domain,
  its conclusion then a fact of the VC's claim that the witness's values are the tuple. FA3 FwdSm90's static
  scheduler: the tile's mixed-radix digits (`Check.mixedRadix3`), the witness's tile `(bidb · num_head + bidh) ·
  num_blocks + block` read back as its coordinates -/
  facts : Option (CoverFacts values.length) := none
  /-- the writers of an output's elements by its tuples (`CoverWriterSet`), where an element's address equations hold at
  several: none, the writer the one tuple they solve to -/
  writers : Option CoverWriterSet := none

/-- The CTA's index along dimension `d` (`0`: `blockIdx.x`, `1`: `.y`, `2`: `.z`), the same in each of
its threads. -/
opaque blockIdx (d : Nat) : Int

/-- The grid's extent along dimension `d` (`0`: `gridDim.x`, `1`: `.y`, `2`: `.z`), the launch's, the same in every
thread: a persistent kernel's CTA steps its tiles by it (FA3's `StaticPersistentTileScheduler`, `tile_idx + gridDim.x`,
`tile_scheduler.hpp:211`). -/
opaque gridDim (d : Nat) : Int

/-- The iteration, from `0`, of the loop holding loops the assert's instruction is in (a persistent kernel's tile
loop: the CTA's `k`-th tile), the same in each copy of that loop (the producer's, the consumers'): FA3's
`StaticPersistentTileScheduler`, the tile `tile_idx = blockIdx.x + k · gridDim.x` (`tile_scheduler.hpp:196`, `:211`).
An execution count (`executions`) counts a line's instructions, which the compiler copies and moves (FwdSm90's
`fast_math.h:337` loads again in the consumers' loop, not in the producer's): not the iteration. -/
opaque tileIteration : Int

/-- The iteration, from `0`, of the innermost loop the assert's instruction is in, as the kernel runs it: a loop the
compiler unrolled by `u` runs `u` of the source loop's iterations in one (FA4's `cu_blocks_kernel.py:132`,
`for idx in cutlass.range(warp_idx)`, sixteen warps' totals an iteration). An assert's instruction in no loop names
no iteration: its statement then names a value its path does not compute. -/
opaque loopIteration : Int

/-- The thread's index in its CTA along dimension `d` (`0`: `threadIdx.x`; the kernels' blocks are of one
dimension): a CuTe fragment's coordinate no line computes before an assert's (a copy's thread layout, cited)
is a function of it. -/
opaque threadIdx (d : Nat) : Int

/-- A shared buffer the kernel hands off at a sync point (a store, a barrier, then reads by its
coordinates), as an intermediate tensor of `rank` coordinates: after the barrier at `file:line`, the
`width`-byte element at `base + width · i` (`0 ≤ i < elements`) holds a value `v` with `holds c v` wherever
`domain c` holds, `c = coords i` its coordinates (the inverse of the buffer's layout). The reads of it after the
barrier read that value (a cut, the functional check's); proved by the check (each such read's writes
give it). -/
structure KernelBufferAssert (𝕜 : Type) (rank : Nat) where
  /-- the source file, by its name, and the line of the barrier (`__syncthreads()`) -/
  file     : String
  line     : Nat
  /-- the buffer's source variable (`sLSE`) -/
  buffer   : String
  /-- its byte offset in shared memory, its elements' bytes and its number of elements -/
  base     : Int
  width    : Nat := 4
  elements : Int
  /-- the coordinates of element `i` (the inverse of the source's layout: CuTe's, cited) -/
  coords   : Int → Fin rank → Int
  /-- where its value is stated: the coordinates the writes give (a row of the problem) -/
  domain   : (Fin rank → Int) → Prop
  /-- the value `v` at the coordinates `c`, in the spec's terms: `∀ x₁ … xₖ, ↑x₁ = t₁ → … → ↑xₖ = tₖ → v = e`,
  each index `xⱼ : Fin n` of the spec's tensors pinned to an integer `tⱼ` of the source (`blockIdx`, `src`, the
  coordinates, the CTA's values `ctaOperandAt`), `e` a term of the spec's (its state's and inputs', its sizes, its
  definitions) at them; nothing where an index is out of its range (`0 ≤ tⱼ < n`), there no value stated -/
  holds    : (Fin rank → Int) → 𝕜 → Prop
  /-- its elements' floating-point format, `width` bytes each: `fp32` where none is named; FA3 ConvertdQ's `sdQ`
  of `bf16`s, which `width := 2` alone does not tell from `fp16`s -/
  format   : Numerics.FloatFormat := Numerics.FloatFormat.fp32
  /-- its line's reads read only cells where its premises hold (`holds`' premises, its condition and its pinned
  indices in their ranges): a claim of the assert at each read, proved with each write that reads them (the
  write's obligation, asked once with its goal), each read cell's value then the stated one, no choice on the
  premises where it is used (the user's assert hint, 2026-11-09: a condition an assert gives, not the solver's
  decision; FA3 FwdSm90's `sO`, the TMA store's tile in range, 2026-11-11) -/
  readsInDomain : Bool := false
  /-- the instructions it is read at by their lines in the PTX file, where the PTX has no `.loc` (compiled
  without `-lineinfo`, as `KernelAssert.ptx`); none, `file:line`'s instructions as before -/
  ptx      : List Nat := []

/-! Asserts over a kernel's spec: functions of its state and inputs (`spec`'s `State`, `In`), at its sizes (the
constant's parameters, the spec's at them: `bwd (B Hk …) : Asserts (FlashAttnBwdSm90_spec B Hk …)`), so that
what they say of the spec is the spec's own terms, read as its statement is. -/

/-- The asserts of the kernel of spec `spec`, over its state and inputs. -/
abbrev Asserts {In Out State : Type} (_spec : KernelSpec In Out State) : Type 1 :=
  State → In → List KernelAssert

/-- The covers of the kernel of spec `spec`, over its state and inputs. -/
abbrev Covers {In Out State : Type} (_spec : KernelSpec In Out State) : Type :=
  State → In → List KernelCover

/-- The buffer asserts of the kernel of spec `spec`, over its state and inputs. -/
abbrev BufferAsserts {In Out State : Type} (_spec : KernelSpec In Out State) (𝕜 : Type) (rank : Nat) : Type :=
  State → In → List (KernelBufferAssert 𝕜 rank)

end Spec
