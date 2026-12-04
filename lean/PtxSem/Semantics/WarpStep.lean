module

public import PtxSem.Semantics.ThreadStep

@[expose] public section

/-! Warp collectives. Warp `w` is threads `32w … 32w+31`; a lane is `tid % 32`. A lane at a
collective waits; once all its participants wait, the CTA-level `warp` step performs it for all of
them at once, reading each other's registers. `.sync` collectives (`shfl`, `elect`) pair by
instruction and member mask wherever they are in the code; `.aligned` ones (`ldmatrix`, `bar`) need
the whole warp at the same instruction instance (for `bar`, its non-exited lanes). -/

namespace PtxSem.Semantics

/-- Warp collectives, and whether they are `.aligned`. -/
def Instr.collective? : Instr → Option Bool
  | .shfl .. | .elect .. | .warpSync .. | .vote .. | .ballot .. | .redux .. => some false
  | .ldmatrix .. | .stmatrix .. | .bar .. | .mmaSync .. | .wgmma .. | .wgmmaFence | .wgmmaCommit | .wgmmaWait _ | .tcAlloc .. | .tcDealloc ..
  | .tcRelinquish _ | .tcLd .. | .tcSt .. | .tcWait _ | .clusterArrive _ | .clusterWait => some true
  | _ => none

/-- `.sync` collectives that pair: the same opcode and qualifiers. -/
def Instr.pairs : Instr → Instr → Bool
  | .shfl m₁ .., .shfl m₂ .. => m₁ == m₂
  | .elect .., .elect .. | .warpSync .., .warpSync .. | .ballot .., .ballot .. => true
  | .vote m₁ .., .vote m₂ .. => m₁ == m₂
  | .redux o₁ a₁ t₁ .., .redux o₂ a₂ t₂ .. => o₁ == o₂ && a₁ == a₂ && t₁ == t₂
  | _, _ => false

/-- `mma.sync`'s fragments (§9.7.16.5): lane `l`'s `i`-th element of A is A's element at the row and
column given (for f16 and bf16 the half `i % 2` of register `i / 2`, `half`; for tf32 register `i`),
likewise of B; its accumulator `i` is D's (and C's) element at `cAt l i`. -/
def MmaShape.aAt : MmaShape → Bool → Nat → Nat → Nat × Nat
  | .m16n8k16, _, l, i => (l / 4 + 8 * (i / 2 % 2), 2 * (l % 4) + i % 2 + 8 * (i / 4))
  | .m16n8k8, true, l, i => (l / 4 + 8 * (i / 2), 2 * (l % 4) + i % 2)
  | .m16n8k8, false, l, i => (l / 4 + 8 * (i % 2), l % 4 + 4 * (i / 2))

def MmaShape.bAt : MmaShape → Bool → Nat → Nat → Nat × Nat
  | .m16n8k16, _, l, i => (2 * (l % 4) + i % 2 + 8 * (i / 2), l / 4)
  | .m16n8k8, true, l, i => (2 * (l % 4) + i, l / 4)
  | .m16n8k8, false, l, i => (l % 4 + 4 * i, l / 4)

def MmaShape.cAt (l i : Nat) : Nat × Nat := (l / 4 + 8 * (i / 2), 2 * (l % 4) + i % 2)

/-- A lane waiting at a collective: its thread, the instruction, and the instance (the pc, or the
flat index in structured code). -/
structure Waiting (𝕜 : Type) where
  th    : Thread 𝕜
  instr : Instr
  inst  : Nat

/-- A lane, as warp collectives see it. -/
inductive LaneState (𝕜 : Type) where
  | absent
  | exited
  | busy
  | waiting (w : Waiting 𝕜)

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

/-- The member mask of a `.sync` collective, as its lane evaluates it. -/
def Waiting.mask (w : Waiting 𝕜) : Option Nat :=
  match w.instr with
  | .shfl _ _ _ _ _ _ m | .elect _ _ m | .warpSync m | .vote _ _ _ m | .ballot _ _ m | .redux _ _ _ _ _ m =>
    (w.th.int? m).map Int.toNat
  | _ => none

/-- The lanes that perform `t₀`'s collective with it: `some` once all of them wait at it, `none`
while one has not arrived (it may never: a deadlock); an error is UB. -/
def group (ls : Nat → LaneState 𝕜) (t₀ : Nat) : Except String (Option (List (Nat × Waiting 𝕜))) := do
  let .waiting w₀ := ls t₀ | return none
  let base := t₀ / 32 * 32
  match w₀.instr.collective? with
  | none => return none
  -- aligned: the whole warp at the same instance; an exited lane is UB, except at a barrier (a CTA's or
  -- the cluster's), which waits for the non-exited lanes; lanes waiting at another instance of an
  -- aligned collective are a diverged warp, UB
  | some true =>
    let lanes := ((List.range 32).map (base + ·)).filter fun t => !(ls t matches .absent)
    let lanes ← if w₀.instr matches .bar .. | .clusterArrive _ | .clusterWait then pure (lanes.filter fun t => !(ls t matches .exited))
      else if lanes.any fun t => ls t matches .exited then throw "aligned warp collective with an exited lane"
      else pure lanes
    if lanes.any fun t => match ls t with
        | .waiting w => w.inst ≠ w₀.inst ∧ w.instr.collective? = some true
        | _ => false then
      throw "a diverged warp at an aligned warp collective"
    return lanes.mapM fun t => match ls t with
      | .waiting w => if w.inst = w₀.inst then some (t, w) else none
      | _ => none
  -- sync: the lanes of the mask, the same instruction and mask; exited lanes are skipped (as the
  -- CUDA guide has it for every warp `__sync` intrinsic), except by `elect`, which waits for them
  | some false =>
    let some m := w₀.mask | throw "member mask holds a non-integer value"
    if !m.testBit (t₀ % 32) then throw "warp collective: the lane is not in its member mask"
    let mut ws := []
    for l in List.range 32 do
      if m.testBit l then
        match ls (base + l) with
        | .absent => throw "member mask names a lane beyond the CTA"
        | .exited => if w₀.instr matches .elect .. then return none else continue
        | .busy => return none
        | .waiting w =>
          if !w.instr.pairs w₀.instr then return none
          if w.mask ≠ some m then throw "lanes of a warp collective differ in member mask"
          ws := ws ++ [(base + l, w)]
    return some ws

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] in
/-- A lane that does not wait at a collective forms no group. -/
theorem group_of_not_waiting (ls : Nat → LaneState 𝕜) (t₀ : Nat) (h : ∀ w, ls t₀ ≠ .waiting w) :
    group ls t₀ = .ok none := by
  unfold group
  cases hl : ls t₀ <;> simp_all <;> rfl

/-- The barrier a lane waiting at `bar` arrives at, if its operand names one. -/
def Waiting.barId? (w : Waiting 𝕜) : Option BarId :=
  match w.instr with
  | .bar _ a _ => (w.th.int? a).bind fun z => if h : z.toNat < 16 then some ⟨z.toNat, h⟩ else none
  | _ => none

/-- Perform a collective other than the wgmmas for its lanes: their new threads (not yet advanced)
and the shared state. -/
def performCollective (L : Launch 𝕜) (ws : List (Nat × Waiting 𝕜)) (sh : CTAShared 𝕜) :
    Except String (List (Nat × Thread 𝕜) × CTAShared 𝕜) := do
  let some (t₀, w₀) := ws.head? | return ([], sh)
  match w₀.instr with
  -- shfl.sync: the ISA's pseudocode; lane `j`'s `a`, or this lane's own when `j` is out of range
  | .shfl mode .. =>
    let src : List (Nat × Val 𝕜) := ws.filterMap fun (t, w) => match w.instr with
      | .shfl _ _ _ a _ _ _ => some (t % 32, w.th.eval a)
      | _ => none
    let ths ← ws.mapM fun (t, w) => do
      let .shfl _ d p _ b c _ := w.instr | throw "mixed warp collective"
      let some bv := w.th.int? b | throw "integer operand holds a non-integer value"
      let some cv := w.th.int? c | throw "integer operand holds a non-integer value"
      let lane := t % 32
      let (bval, cval, seg) := (bv.toNat % 32, cv.toNat % 32, cv.toNat / 256 % 32)
      let maxL := (lane &&& seg) ||| (cval &&& (31 ^^^ seg))
      let minL := lane &&& seg
      let (j, pval) : Int × Bool := match mode with
        | .up => (lane - bval, decide ((lane : Int) - bval ≥ maxL))
        | .down => (lane + bval, decide (lane + bval ≤ maxL))
        | .bfly => ((lane ^^^ bval : Nat), decide (lane ^^^ bval ≤ maxL))
        | .idx => ((minL ||| (bval &&& (31 ^^^ seg)) : Nat), decide (minL ||| (bval &&& (31 ^^^ seg)) ≤ maxL))
      let j := if pval then j.toNat else lane
      let some v := src.lookup j | throw "shfl.sync: the source lane does not take part"
      pure (t, (w.th.set d v).setOpt p pval)
    pure (ths, sh)
  -- elect.sync: the launch's leader for this mask; every lane learns its lane id
  | .elect .. =>
    let some m := w₀.mask | throw "member mask holds a non-integer value"
    let leader := L.elect m
    if !(leader < 32 && m.testBit leader) then throw "elect.sync: the elected lane is outside the mask"
    let ths ← ws.mapM fun (t, w) => do
      let .elect d p _ := w.instr | throw "mixed warp collective"
      pure (t, (w.th.setOpt d (.int leader)).set p (decide (t % 32 = leader)))
    pure (ths, sh)
  -- ldmatrix: lane 8k + r gives row r of 8x8 matrix k (16 bytes of b16); lane l receives row l / 4,
  -- columns 2 (l % 4) and +1, of each matrix (with `.trans`, column l / 4, rows 2 (l % 4) and +1)
  | .ldmatrix tr .. =>
    let base := t₀ / 32 * 32
    let row (k r : Nat) : Except String Nat := do
      let some (_, w) := ws.find? (·.1 = base + 8 * k + r) | throw "ldmatrix: a lane is missing"
      let .ldmatrix _ _ a := w.instr | throw "mixed warp collective"
      let some p := w.th.addr? a | throw "address operand holds a non-integer value"
      let some p := L.sharedCell (base + 8 * k + r) false p | throw sharedPast
      if p % 16 ≠ 0 then throw "ldmatrix: misaligned row address"
      if sh.mbarIn p 16 then throw "ldmatrix on mbarrier object"
      pure p
    let elem (k r c : Nat) : Except String (Val 𝕜) := do
      let some v := sh.shared.load ((← row k r) + 2 * c) .w16 | throw "ldmatrix of unwritten or reinterpreted memory"
      pure v
    let ths ← ws.mapM fun (t, w) => do
      let .ldmatrix _ ds _ := w.instr | throw "mixed warp collective"
      let l := t % 32
      let vs ← (List.range ds.length).mapM fun k =>
        if tr then do pure (.pair (← elem k (2 * (l % 4)) (l / 4)) (← elem k (2 * (l % 4) + 1) (l / 4)))
        else do pure (.pair (← elem k (l / 4) (2 * (l % 4))) (← elem k (l / 4) (2 * (l % 4) + 1)))
      pure (t, (ds.zip vs).foldl (fun th (r, v) => th.set r v) w.th)
    pure (ths, sh)
  -- stmatrix: lane 8k + r gives row r of 8x8 matrix k (16 bytes of b16); lane l's register k holds row
  -- l / 4, columns 2 (l % 4) and +1, of matrix k (with `.trans`, column l / 4, rows 2 (l % 4) and +1),
  -- each half stored at its element's place
  | .stmatrix tr .. =>
    let base := t₀ / 32 * 32
    let row (k r : Nat) : Except String Nat := do
      let some (_, w) := ws.find? (·.1 = base + 8 * k + r) | throw "stmatrix: a lane is missing"
      let .stmatrix _ _ _ a := w.instr | throw "mixed warp collective"
      let some p := w.th.addr? a | throw "address operand holds a non-integer value"
      let some p := L.sharedCell (base + 8 * k + r) false p | throw sharedPast
      if p % 16 ≠ 0 then throw "stmatrix: misaligned row address"
      if sh.mbarIn p 16 then throw "stmatrix on mbarrier object"
      pure p
    let mut sh := sh
    for (t, w) in ws do
      let .stmatrix _ src _ _ := w.instr | throw "mixed warp collective"
      let l := t % 32
      for (r, k) in src.zipIdx do
        for h in [0, 1] do
          let some v := (w.th.eval (.reg r)).half .w16 (h == 1) | throw "stmatrix of a single float value"
          let p ← if tr then do pure ((← row k (2 * (l % 4) + h)) + 2 * (l / 4))
            else do pure ((← row k (l / 4)) + 2 * (2 * (l % 4) + h))
          let some sh' := sh.write .shared p .w16 v | throw "stmatrix: a write that fails"
          sh := sh'
    pure (ws.map fun (t, w) => (t, w.th), sh)
  -- bar.warp.sync: the non-exited lanes of the mask meet
  | .warpSync _ => pure (ws.map fun (t, w) => (t, w.th), sh)
  -- vote.sync: the lanes' predicates combined; every lane gets the result
  | .vote mode .. =>
    let ps ← ws.mapM fun (_, w) => do
      let .vote _ _ a _ := w.instr | throw "mixed warp collective"
      pure (w.th.eval a)
    let r := match mode with
      | .all => ps.all id
      | .any => ps.any id
      | .uni => ps.all (· == ps.headD false)
    let ths ← ws.mapM fun (t, w) => do
      let .vote _ d _ _ := w.instr | throw "mixed warp collective"
      pure (t, w.th.set d r)
    pure (ths, sh)
  -- vote.sync.ballot: bit `l` is lane `l`'s predicate (0 for a lane not taking part)
  | .ballot .. =>
    let bits ← ws.foldlM (init := 0) fun acc (t, w) => do
      let .ballot _ a _ := w.instr | throw "mixed warp collective"
      pure (if w.th.eval a then acc ||| 2 ^ (t % 32) else acc)
    let ths ← ws.mapM fun (t, w) => do
      let .ballot d _ _ := w.instr | throw "mixed warp collective"
      pure (t, w.th.set d (.int (bits : ℕ)))
    pure (ths, sh)
  -- redux.sync: the lanes' sources reduced; every lane gets the result. Integers by their bits
  -- (`.s32` signed), `add` modulo 2^32; `.f32` (`min`/`max`) by value, of absolute values with `.abs`
  | .redux op abs t .. =>
    let srcs ← ws.mapM fun (_, w) => do
      let .redux _ _ _ _ a _ := w.instr | throw "mixed warp collective"
      pure (w.th.eval a)
    let r : Val 𝕜 ← if t.basic = .f then do
        let some xs := srcs.mapM (FP.scalar .f32) | throw badFloat
        let some xs := if abs then xs.mapM (FP.un .abs) else some xs | throw badFloat
        let some x := (if op = .min then xs.min? else xs.max?) | throw "redux.sync without lanes"
        pure (.num .fp32 x)
      else do
        let some zs := srcs.mapM (·.bits? .w32) | throw "integer operand holds a float without exact bits"
        let zs := zs.map (t.read <| · % 2 ^ 32)
        let some z := (match op with
          | .add => some zs.sum
          | .min => zs.min?
          | .max => zs.max?
          | .and => zs.foldl (fun a b => (bitsOf .w32 a &&& bitsOf .w32 b : ℕ)) (2 ^ 32 - 1) |> some
          | .or => zs.foldl (fun a b => (bitsOf .w32 a ||| bitsOf .w32 b : ℕ)) 0 |> some
          | .xor => zs.foldl (fun a b => (bitsOf .w32 a ^^^ bitsOf .w32 b : ℕ)) 0 |> some)
          | throw "redux.sync without lanes"
        pure (.int (z % 2 ^ 32))
    let ths ← ws.mapM fun (t, w) => do
      let .redux _ _ _ d _ _ := w.instr | throw "mixed warp collective"
      pure (t, w.th.set d r)
    pure (ths, sh)
  -- bar.sync/arrive: the warp arrives at barrier `a`, in a round of `b` threads (or all); `sync`
  -- lanes then wait for the round to complete. A warp that arrives again before the round completes
  -- counts again (§9.7.15.1: `barrier.arrive` followed by another barrier instruction on the same
  -- barrier before its reset is more arrivals than may be intended; CUTLASS's named barriers count a
  -- warp that arrives and then syncs twice). UB: an id beyond 15, a count that is not a positive
  -- multiple of 32, lanes that disagree, a different count in the round
  | .bar sync .. =>
    let ops ← ws.mapM fun (_, w) => do
      let .bar _ a b := w.instr | throw "mixed warp collective"
      let some x := w.th.int? a | throw "integer operand holds a non-integer value"
      let y ← b.mapM fun b => do
        let some y := w.th.int? b | throw "integer operand holds a non-integer value"
        pure y.toNat
      pure (x.toNat, y)
    let (x, y) := ops.headD (0, none)
    if ops.any (· != (x, y)) then throw "lanes of a barrier differ in barrier or thread count"
    let some a := w₀.barId? | throw s!"barrier {x}: there are 16 barriers"
    if y.any (fun c => c = 0 ∨ c % 32 ≠ 0) then throw "barrier thread count must be a positive multiple of 32"
    let key := (L.rankOf t₀, a)
    let r := sh.bars key
    let warp := t₀ / 32
    if !r.warps.isEmpty && r.count != y then throw s!"barrier {x}: different thread counts in one round"
    let ths := ws.map fun (t, w) => (t, if sync then { w.th with status := .atBar a } else w.th)
    pure (ths, { sh with bars := upd sh.bars key { warps := r.warps ++ [warp], count := y } })
  -- barrier.cluster.arrive: each lane's arrival noted in the cluster barrier's current round (UB: a
  -- lane that arrived and has not waited since), and the warp's
  | .clusterArrive _ =>
    if ws.any fun (t, _) => (sh.clusterArrival t).isSome then
      throw "barrier.cluster.arrive again before barrier.cluster.wait"
    pure (ws.map fun (t, w) => (t, w.th),
      { sh with clusterWarps := sh.clusterWarps ++ [t₀ / 32]
                clusterArrival := fun t => if ws.any (·.1 = t) then some sh.clusterGen else sh.clusterArrival t })
  -- barrier.cluster.wait, once the round of each lane's arrival has completed (`clusterBlocked`): the
  -- arrivals done with (UB: a lane that has not arrived)
  | .clusterWait =>
    if ws.any fun (t, _) => (sh.clusterArrival t).isNone then throw "barrier.cluster.wait without barrier.cluster.arrive"
    pure (ws.map fun (t, w) => (t, w.th),
      { sh with clusterArrival := fun t => if ws.any (·.1 = t) then none else sh.clusterArrival t })
  -- mma.sync (§9.7.16.5): D = A·B + C for the warp (16×8), exactly (f32 and f16 are ideal: rounding
  -- is the error analysis's); lane l holds fragments by the ISA's tables, with g = l / 4, t = l % 4.
  -- A's and B's elements are f16 or bf16 halves of registers, or tf32 registers (their f32 values;
  -- dropping the low 13 bits is the error analysis's). C's and D's element i (`cAt`): f32 register
  -- i, or with f16 accumulators half i % 2 of f16x2 register i / 2 (§9.7.16.5.8, Figure 86)
  | .mmaSync shape ty _ _ _ _ f16Acc =>
    let base := t₀ / 32 * 32
    let K := match shape with | .m16n8k16 => 16 | .m16n8k8 => 8
    let half := ty != .tf32
    let lanes ← (List.range 32).mapM fun l => do
      let some (_, w) := ws.find? (·.1 = base + l) | throw "mma.sync: a lane is missing"
      let .mmaSync _ _ d a b c _ := w.instr | throw "mixed warp collective"
      pure (l, w, d, a, b, c)
    let elemOf (w : Waiting 𝕜) (rs : List (Reg B32)) (i : Nat) : Except String (ExtReal 𝕜) :=
      let (j, hi) := if half then (i / 2, decide (i % 2 = 1)) else (i, false)
      match rs[j]?.bind fun r => Tc.elemOfCell ty hi (w.th.regs.get r) with
      | some x => pure x
      | none => throw "mma.sync: an element holds no value of its type"
    let aAt := shape.aAt half
    let bAt := shape.bAt half
    let cAt := MmaShape.cAt
    let nA := match shape with | .m16n8k16 => 8 | .m16n8k8 => 4
    let nB := match shape with | .m16n8k16 => 4 | .m16n8k8 => 2
    let mut A : Array (Array (ExtReal 𝕜)) := Array.replicate 16 (Array.replicate K ⊥)
    let mut B : Array (Array (ExtReal 𝕜)) := Array.replicate K (Array.replicate 8 ⊥)
    for (l, w, _, a, b, _) in lanes do
      for i in List.range nA do
        let (r, c) := aAt l i
        A := A.modify r (·.set! c (← elemOf w a i))
      for i in List.range nB do
        let (r, c) := bAt l i
        B := B.modify r (·.set! c (← elemOf w b i))
    let ths ← lanes.mapM fun (l, w, d, _, _, c) => do
      let sums ← (List.range 4).mapM fun i => do
        let (r, col) := cAt l i
        let acc? : Option (ExtReal 𝕜) :=
          if f16Acc then (c[i / 2]?).bind fun cr => Tc.elemOfCell .f16 (i % 2 == 1) (w.th.regs.get cr)
          else (c[i]?).bind fun cr => FP.ofVal .fp32 (w.th.regs.get cr)
        let some acc := acc? | throw "mma.sync: an accumulator is missing or holds no value of its type"
        let some s := (List.range K).foldlM (init := acc) fun s k => do FP.add s (← FP.mul (A[r]!)[k]! (B[k]!)[col]!)
          | throw "mma.sync: an infinite or NaN product or sum"
        pure s
      let vs : List (Reg B32 × Val 𝕜) ← if f16Acc then
          (List.range 2).mapM fun j => do
            let some dr := d[j]? | throw "mma.sync: an accumulator is missing"
            pure (dr, Val.pair (.num .fp16 sums[2 * j]!) (.num .fp16 sums[2 * j + 1]!))
        else (List.range 4).mapM fun i => do
            let some dr := d[i]? | throw "mma.sync: an accumulator is missing"
            pure (dr, Val.num .fp32 sums[i]!)
      pure (base + l, vs.foldl (fun th (r, v) => th.set r v) w.th)
    pure (ths, sh)
  | _ => throw "not a warp collective"

/-- The wgmma collectives for a warp's lanes `ws` (§9.7.17.7). `mma_async`: the warp's quarter of
its warpgroup's next wgmma (the warp's `issued`-th), joined to the other warps' quarters; UB without
a `wgmma.fence` before it, on an accumulator accessed since the last fence (by an instruction, or by
a wgmma of another shape) or a register of A accessed since then (by an instruction: no wgmma orders
it), on lanes or warps that differ; A's registers, like the accumulators, pending until a wait. `commit_group`: the warp's uncommitted
quarters become its next wgmma-group. `wait_group n`: the warp's accumulators of all but its `n`
newest groups are free again (it waits until those are performed: `wgWaitBlocked`). `fence`: no
access is pending a fence any more. -/
def execWgmma (ws : List (Nat × Waiting 𝕜)) (sh : CTAShared 𝕜) :
    Except String (List (Nat × Thread 𝕜) × CTAShared 𝕜) := do
  let some (t₀, w₀) := ws.head? | return ([], sh)
  let (warp, wg) := (t₀ / 32, t₀ / 128)
  match w₀.instr with
  | .wgmmaFence =>
    pure (ws.map fun (t, w) => (t, { w.th with wg := { w.th.wg with fenced := true, touched := [], chained := [] } }), sh)
  | .wgmmaCommit =>
    let g := w₀.th.wg.groups
    let ths := ws.map fun (t, w) => (t, { w.th with wg := { w.th.wg with
      groups := w.th.wg.groups + 1
      pending := w.th.wg.pending.map fun (r, x) => (r, x <|> some w.th.wg.groups) } })
    let inflight := sh.inflight.map fun
      | .wgmma wg' k spec parts =>
        .wgmma wg' k spec (if wg' = wg then parts.map fun p =>
          if p.warp = warp ∧ p.group = none then { p with group := some g } else p else parts)
      | op => op
    pure (ths, { sh with inflight })
  | .wgmmaWait n =>
    pure (ws.map fun (t, w) => (t, { w.th with wg := { w.th.wg with
      pending := w.th.wg.pending.filter fun (_, x) => x.all (w.th.wg.groups ≤ · + n) } }), sh)
  | .wgmma shape ty d a b sc negA negB transA transB =>
    let ds := d.map (·.idx)
    let aRegs := match a with | .regs rs => rs.map (·.idx) | .desc _ => []
    let spec : WgSpec := { shape, ty, d := ds, negA, negB, transA, transB, aRegs }
    let vals ← ws.mapM fun (_, w) => do
      let za? : Option ℤ := match a with | .desc a => w.th.int? a | .regs _ => some 0
      let (some za, some zb) := (za?, w.th.int? b)
        | throw "wgmma: a descriptor holds a non-integer value"
      pure (za.toNat, zb.toNat, w.th.eval sc, w.th.wg.issued)
    let (za, zb, s, k) := vals.headD (0, 0, false, 0)
    if vals.any (· ≠ (za, zb, s, k)) then throw "wgmma: the lanes of a warp differ in descriptors or scale-d"
    let ths ← ws.mapM fun (t, w) => do
      let g := w.th.wg
      if !g.fenced then throw "wgmma.mma_async without a wgmma.fence before it"
      if ds.any g.touched.contains then throw "wgmma.mma_async: an accumulator accessed since the last wgmma.fence"
      if aRegs.any g.touched.contains then throw "wgmma.mma_async: a register of A accessed since the last wgmma.fence"
      if g.chained.any fun (r, s') => ds.contains r ∧ s' ≠ shape then
        throw "wgmma.mma_async: an accumulator of a wgmma of another shape since the last wgmma.fence"
      pure (t, { w.th with wg := { g with
        issued := g.issued + 1
        chained := ds.map (·, shape) ++ g.chained
        pending := (ds ++ aRegs).map (·, none) ++ g.pending } })
    let part : WgPart := ⟨warp, za, zb, s, none⟩
    let inflight ← match sh.inflight.findIdx? (fun | .wgmma wg' k' .. => wg' = wg ∧ k' = k | _ => false) with
      | some j => match sh.inflight[j]? with
        | some (.wgmma _ _ spec' parts) =>
          if spec' ≠ spec then throw "wgmma: the warps of a warpgroup issue different wgmmas"
          if parts.any fun p => (p.aDesc, p.bDesc, p.scaleD) ≠ (za, zb, s) then
            throw "wgmma: the warps of a warpgroup differ in descriptors or scale-d"
          pure (sh.inflight.set j (.wgmma wg k spec (parts ++ [part])))
        | _ => pure sh.inflight
      | none => pure (sh.inflight ++ [.wgmma wg k spec [part]])
    pure (ths, { sh with inflight })
  | _ => throw "not a wgmma collective"

/-- The pair allocator operation of a warp's lanes `ws` at a `.cta_group::2` alloc, dealloc or
relinquish, all lanes agreeing on its operands (UB otherwise): the alloc's destination a cell. -/
def pairOpOf (L : Launch 𝕜) (ws : List (Nat × Waiting 𝕜)) : Except String PairOp := do
  let some (t₀, w₀) := ws.head? | throw "tcgen05: no lanes"
  let same (what : String) (f : Waiting 𝕜 → Option Nat) : Except String Nat := do
    let vs ← ws.mapM fun (_, w) => match f w with
      | some v => pure v
      | none => throw s!"tcgen05: {what} holds a non-integer value"
    let v := vs.headD 0
    if vs.any (· ≠ v) then throw s!"tcgen05: the lanes of a warp differ in {what}"
    pure v
  match w₀.instr with
  | .tcAlloc _ .. =>
    let p ← same "the address" fun w => match w.instr with | .tcAlloc _ a _ => w.th.addr? a | _ => none
    let n ← same "the column count" fun w => match w.instr with | .tcAlloc _ _ n => (w.th.int? n).map Int.toNat | _ => none
    let some c := L.sharedCell t₀ false p | throw sharedPast
    pure (.alloc c n)
  | .tcDealloc _ .. =>
    let a ← same "the address" fun w => match w.instr with | .tcDealloc _ a _ => (w.th.int? a).map Int.toNat | _ => none
    let n ← same "the column count" fun w => match w.instr with | .tcDealloc _ _ n => (w.th.int? n).map Int.toNat | _ => none
    pure (.dealloc a n)
  | _ => pure .relinquish

/-- The lanes `ws` wait at a pair allocator operation (`.cta_group::2`). -/
def pairAt (ws : List (Nat × Waiting 𝕜)) : Bool :=
  match ws.head? with
  | some (_, w) => (w.instr matches .tcAlloc true .. | .tcDealloc true .. | .tcRelinquish true)
  | none => false

/-- The index in the pair allocator's waiting halves of the half of warp `warp` (of its CTA) of the
CTA of rank `r`. -/
def pairHalfIdx (sh : CTAShared 𝕜) (r warp : Nat) : Option Nat := sh.pairHalves.findIdx? fun h => h.rank = r ∧ h.warp = warp

/-- The lowest free run of `n` columns at a multiple of `n` in the tensor memory of each CTA of ranks `rs`. -/
def freeRangeIn (sh : CTAShared 𝕜) (rs : List Nat) (n : Nat) : Option Nat := Tc.freeRange (rs.flatMap sh.tmemLive) n

/-- Allocator operation `op` in the CTAs of ranks `rs` (one, or a pair): `alloc` the lowest run of
columns free in each (unwritten), its address written to each destination (`dsts`); `dealloc` a live
allocation of each; `relinquish` each's permit. UB: after `relinquish_alloc_permit`, a count not a power
of 2 in [32, 512], a destination on an mbarrier, a dealloc of no live allocation. -/
def allocOp (op : PairOp) (rs : List Nat) (dsts : List Nat) (sh : CTAShared 𝕜) : Except String (CTAShared 𝕜) := do
  match op with
  | .alloc _ n =>
    if rs.any sh.tmemClosed then throw "tcgen05.alloc after tcgen05.relinquish_alloc_permit"
    if !Tc.validCols n then throw "tcgen05.alloc: a column count not a power of 2 in [32, 512]"
    if dsts.any (sh.mbarIn · 4) then throw "tcgen05.alloc writes an mbarrier object"
    let some c := freeRangeIn sh rs n | throw "tcgen05.alloc: no free columns"
    -- the new columns hold nothing yet
    let tmem := sh.tmem.filter fun i _ => !(rs.contains (i / 2 ^ 16) ∧ c ≤ i % 512 ∧ i % 512 < c + n)
    pure { sh with tmemLive := fun r => if rs.contains r then sh.tmemLive r ++ [(c, n)] else sh.tmemLive r, tmem,
                   shared := dsts.foldl (fun m d => m.store d .w32 (.int c)) sh.shared }
  | .dealloc a n =>
    if !(Tc.lane a = 0 && rs.all fun r => (sh.tmemLive r).contains (Tc.col a, n)) then throw "tcgen05.dealloc of no live allocation"
    pure { sh with tmemLive := fun r => if rs.contains r then (sh.tmemLive r).erase (Tc.col a, n) else sh.tmemLive r }
  | .relinquish => pure { sh with tmemClosed := fun r => rs.contains r || sh.tmemClosed r }

/-- The tcgen05 warp collectives for a warp's lanes `ws` (§9.7.18.7, §9.7.18.8), all lanes agreeing
on their operands (UB otherwise), in their CTA (by its rank). `alloc`, `dealloc`, `relinquish`: the
allocator operation (`allocOp`; an alloc waits while no run of columns is free: `tcBlocked`). With
`.cta_group::2`, with the warp of the same index in the peer CTA (rank differing in the last bit): the
first warp's half waits (`pairHalves`; it goes on when the peer comes, or early, `pairEarly`), the
second performs it in both CTAs (UB: halves of different operations or operands). `ld`/`st`: issued for
the async agent, within the warp's quarter of the lanes; their registers noted until `tcgen05.wait`. -/
def execTc (L : Launch 𝕜) (ws : List (Nat × Waiting 𝕜)) (sh : CTAShared 𝕜) :
    Except String (List (Nat × Thread 𝕜) × CTAShared 𝕜) := do
  let some (t₀, w₀) := ws.head? | return ([], sh)
  let warp := t₀ / 32
  let (rank, ctaWarp) := (L.rankOf t₀, L.localTid t₀ / 32)
  let same (what : String) (f : Waiting 𝕜 → Option Nat) : Except String Nat := do
    let vs ← ws.mapM fun (_, w) => match f w with
      | some v => pure v
      | none => throw s!"tcgen05: {what} holds a non-integer value"
    let v := vs.headD 0
    if vs.any (· ≠ v) then throw s!"tcgen05: the lanes of a warp differ in {what}"
    pure v
  let ths := ws.map fun (t, w) => (t, w.th)
  let hazard := ws.any fun (_, w) => w.th.tc.hazard w.instr
  match w₀.instr with
  | .tcAlloc false .. | .tcDealloc false .. | .tcRelinquish false =>
    let op ← pairOpOf L ws
    let dsts := match op with | .alloc d _ => [d] | _ => []
    pure (ths, ← allocOp op [rank] dsts sh)
  | .tcAlloc true .. | .tcDealloc true .. | .tcRelinquish true =>
    if !(L.clustered ∧ L.cluster.size % 2 = 0) then throw "tcgen05 .cta_group::2 outside a cluster of CTA pairs"
    let op ← pairOpOf L ws
    match pairHalfIdx sh rank ctaWarp with
    -- the warp's own half: the peer has performed it, the warp goes on
    | some j =>
      let some h := sh.pairHalves[j]? | throw "tcgen05: no pair half"
      if !h.done then throw "tcgen05: a pair half performed twice"
      pure (ths, { sh with pairHalves := sh.pairHalves.eraseIdx j })
    | none =>
      match pairHalfIdx sh (rank ^^^ 1) ctaWarp with
      -- the first of the pair: its half waits
      | none => pure ([], { sh with pairHalves := sh.pairHalves ++ [{ rank, warp := ctaWarp, op }] })
      -- the second: the operation in both CTAs; the peer's half done (gone, if its warp went on early)
      | some j =>
        let some h := sh.pairHalves[j]? | throw "tcgen05: no pair half"
        let (dsts, ok) := match op, h.op with
          | .alloc d n, .alloc d' n' => ([d, d'], n == n')
          | .dealloc a n, .dealloc a' n' => ([], a == a' && n == n')
          | .relinquish, .relinquish => ([], true)
          | _, _ => ([], false)
        if !ok then throw "tcgen05 .cta_group::2: the warps of the pair differ in operation or operands"
        let sh ← allocOp op [rank, rank ^^^ 1] dsts sh
        let pairHalves := if h.early then sh.pairHalves.eraseIdx j else sh.pairHalves.set j { h with done := true }
        pure (ths, { sh with pairHalves })
  | .tcLd shape d a split =>
    if hazard then throw "tcgen05.ld writes a register before the tcgen05.wait that covers its tcgen05.ld or st"
    let p ← same "the address" fun w => match w.instr with | .tcLd _ _ a _ => w.th.addr? a | _ => none
    if !Tc.inQuarter shape ctaWarp p then throw "tcgen05.ld: lanes outside the warp's quarter of tensor memory"
    let ds := d.map (·.idx)
    pure (ws.map (fun (t, w) => (t, { w.th with tc := { w.th.tc with ldRegs := ds ++ w.th.tc.ldRegs } })),
      { sh with inflight := sh.inflight ++ [.tcLd warp shape p split ds rank] })
  | .tcSt shape a split s =>
    let p ← same "the address" fun w => match w.instr with | .tcSt _ a _ _ => w.th.addr? a | _ => none
    if !Tc.inQuarter shape ctaWarp p then throw "tcgen05.st: lanes outside the warp's quarter of tensor memory"
    let ss := s.map (·.idx)
    pure (ws.map (fun (t, w) => (t, { w.th with tc := { w.th.tc with stRegs := ss ++ w.th.tc.stRegs } })),
      { sh with inflight := sh.inflight ++ [.tcSt warp shape p split ss rank] })
  | .tcWait ld =>
    pure (ws.map (fun (t, w) => (t, { w.th with tc := if ld then { w.th.tc with ldRegs := [] } else { w.th.tc with stRegs := [] } })), sh)
  | _ => throw "not a tcgen05 collective"

/-- A warp's lanes `ws` whose half of a pair allocator operation waits for the peer go on before it
comes (the ISA's first arriver "could block": it may also return early): the half marked early. -/
def pairEarly (L : Launch 𝕜) (ws : List (Nat × Waiting 𝕜)) (sh : CTAShared 𝕜) : Option (CTAShared 𝕜) := do
  let some (t₀, _) := ws.head? | none
  guard (pairAt ws)
  let j ← pairHalfIdx sh (L.rankOf t₀) (L.localTid t₀ / 32)
  let h ← sh.pairHalves[j]?
  guard (!h.done && !h.early)
  pure { sh with pairHalves := sh.pairHalves.set j { h with early := true } }

/-- Perform a collective for its lanes: their new threads (not yet advanced) and the shared state.
A collective other than the wgmma and tcgen05 ones accesses its registers as an instruction does
(`execAccess`). -/
def execWarp (L : Launch 𝕜) (ws : List (Nat × Waiting 𝕜)) (sh : CTAShared 𝕜) :
    Except String (List (Nat × Thread 𝕜) × CTAShared 𝕜) := do
  let some (_, w₀) := ws.head? | return ([], sh)
  match w₀.instr with
  | .wgmma .. => if L.clustered then throw "wgmma in a cluster of CTAs is not modelled" else execWgmma ws sh
  | .wgmmaFence | .wgmmaCommit | .wgmmaWait _ => execWgmma ws sh
  | .tcAlloc .. | .tcDealloc .. | .tcRelinquish _ | .tcLd .. | .tcSt .. | .tcWait _ => execTc L ws sh
  | _ =>
    if ws.any fun (_, w) => w.th.wg.clash w.instr then
      throw "access to an accumulator of a wgmma that no wgmma.wait_group covered"
    if ws.any fun (_, w) => w.th.tc.hazard w.instr then
      throw "a register written before the tcgen05.wait that covers its tcgen05.ld or st"
    let (ths, sh) ← performCollective L ws sh
    pure (ths.map fun (t, th) => (t, { th with wg := th.wg.note (((ws.lookup t).map (·.instr)).getD .ret) }), sh)

/-- Lanes `ws` at `wgmma.wait_group n` whose warp has a quarter in a wgmma-group older than its `n`
newest, of a wgmma still in flight: they cannot go on yet. -/
def wgWaitBlocked (inflight : List AsyncOp) (ws : List (Nat × Waiting 𝕜)) : Bool :=
  match ws.head? with
  | some (t₀, w) => match w.instr with
    | .wgmmaWait n => inflight.any fun
      | .wgmma wg _ _ parts => wg = t₀ / 128 && parts.any fun p => p.warp = t₀ / 32 && p.group.any (· + n < w.th.wg.groups)
      | _ => false
    | _ => false
  | none => false

/-- Lanes `ws` cannot perform their tcgen05 collective, or a collective reading a register of an
in-flight tcgen05.ld, yet: `tcgen05.wait` while the warp's ld (st) are in flight, `alloc` (of a
valid count, permit kept) while no run of columns is free (in both CTAs of a pair, for the pair's
second warp), a pair operation whose warp's half waits for the peer, a read of a tcgen05.ld's register
while the ld is in flight. -/
def tcBlocked (L : Launch 𝕜) (sh : CTAShared 𝕜) (ws : List (Nat × Waiting 𝕜)) : Bool :=
  match ws.head? with
  | some (t₀, w) =>
    let (rank, ctaWarp) := (L.rankOf t₀, L.localTid t₀ / 32)
    let ownHalf := (pairHalfIdx sh rank ctaWarp).bind (sh.pairHalves[·]?)
    match w.instr with
    | .tcWait ld => sh.inflight.any fun
      | .tcLd w' .. => ld && w' = t₀ / 32
      | .tcSt w' .. => !ld && w' = t₀ / 32
      | _ => false
    | .tcAlloc false _ n => match w.th.int? n with
      | some c => !sh.tmemClosed rank && Tc.validCols c.toNat && (freeRangeIn sh [rank] c.toNat).isNone
      | none => false
    | .tcAlloc true _ n =>
      match ownHalf with
      | some h => !h.done
      | none => (pairHalfIdx sh (rank ^^^ 1) ctaWarp).isSome && match w.th.int? n with
        | some c => !(sh.tmemClosed rank || sh.tmemClosed (rank ^^^ 1)) && Tc.validCols c.toNat &&
            (freeRangeIn sh [rank, rank ^^^ 1] c.toNat).isNone
        | none => false
    | .tcDealloc true .. | .tcRelinquish true => ownHalf.any (!·.done)
    | .wgmma .. | .tcLd .. | .tcSt .. => false
    | _ => ws.any fun (t, w) => w.th.tc.awaits t w.instr sh.inflight
  | none => false

/-- Lanes `ws` at `barrier.cluster.wait` cannot go on yet: a lane's arrival is in the cluster
barrier's current round. -/
def clusterBlocked (sh : CTAShared 𝕜) (ws : List (Nat × Waiting 𝕜)) : Bool :=
  match ws.head? with
  | some (_, w) => (w.instr matches .clusterWait) && ws.any fun (t, _) => (sh.clusterArrival t).any (sh.clusterGen ≤ ·)
  | none => false

end PtxSem.Semantics
