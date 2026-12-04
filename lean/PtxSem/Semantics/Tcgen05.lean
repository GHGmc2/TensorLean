module

public import PtxSem.Semantics.Wgmma

@[expose] public section

/-! tcgen05 (§9.7.18): tensor memory, its allocation, the descriptors, where a matrix sits in tensor
memory, and the operations an async agent performs (mma, cp, commit, ld, st). Dense MMAs of kinds
tf32, f16, and block-scaled mxf8f6f4 (fp8 with UE8M0 scale factors, `scale_vec::1X`) with f32
accumulators (and `.ws` for tf32/f16); cp of shape `32x128b.warpx4`. -/

namespace PtxSem.Semantics
namespace Tc

/-- A tensor-memory address: the lane in bits 16–31, the column in bits 0–15 (§9.7.18.1.1). -/
def lane (a : Nat) : Nat := a / 2 ^ 16 % 2 ^ 16
def col (a : Nat) : Nat := a % 2 ^ 16

/-- The cell of lane `l`, column `c` (128 lanes of 512 columns). -/
def cell (l c : Nat) : Nat := 512 * l + c

/-- The cell of lane `l`, column `c` of the tensor memory of the cluster's CTA of rank `rank`
(`Launch.tmemBase`). -/
def cellOf (rank l c : Nat) : Nat := rank * 2 ^ 16 + cell l c

/-- The lowest free run of `n` columns, at a multiple of `n`, given the live allocations. -/
def freeRange (live : List (Nat × Nat)) (n : Nat) : Option Nat :=
  ((List.range (512 / n)).map (n * ·)).find? fun s => live.all fun (s', n') => s + n ≤ s' || s' + n' ≤ s

/-- A column count `tcgen05.alloc` takes: a power of 2 in [32, 512]. -/
def validCols (n : Nat) : Bool := 32 ≤ n && n ≤ 512 && n &&& (n - 1) == 0

/-- Lane `l`, column `c` lies in a live allocation. -/
def allocated (live : List (Nat × Nat)) (l c : Nat) : Bool := l < 128 && live.any fun (s, n) => s ≤ c && c < s + n

/-- A shared-memory descriptor (§9.7.18.4.1, Table 49), as a wgmma one: the same fields and canonical
layouts (§9.7.18.3.3). Swizzle codes 0, 2, 4, 6: none, 128, 64, 32 bytes. `none`: a mode not modelled
(128-byte swizzle with 32-byte atoms; the absolute leading-dimension address) or invalid. -/
def smemDesc? (z : Nat) : Option WgDesc :=
  let swizzle : Option Swizzle := match z / 2 ^ 61 % 8 with
    | 0 => some .none | 2 => some .b128 | 4 => some .b64 | 6 => some .b32 | _ => none
  if z / 2 ^ 52 % 2 = 1 then none
  else swizzle.map (⟨z % 2 ^ 14 * 16, z / 2 ^ 16 % 2 ^ 14 * 16, z / 2 ^ 32 % 2 ^ 14 * 16, z / 2 ^ 49 % 8, ·⟩)

/-- An instruction descriptor (§9.7.18.4.2, Table 51–52): M, N, A's and B's types, negations,
transposes, and (for `kind::mxf8f6f4`) A's and B's scale-factor byte IDs (0–3). -/
structure IDesc where
  m      : Nat
  n      : Nat
  a      : WgElem
  b      : WgElem
  negA   : Bool
  negB   : Bool
  transA : Bool
  transB : Bool
  sfIdA  : Nat := 0
  sfIdB  : Nat := 0
  deriving Repr, DecidableEq

/-- Decode an instruction descriptor of kind `k`: dense, f32 D, A and B of one of the kind's types,
an M and N of `cta_group::1` (M 64 with N a multiple of 8, or M 128 with N a multiple of 16, up to
256), or with `pair` of `cta_group::2` (M 256, 128 rows in each CTA, with N a multiple of 16 up to 256;
M 128 not modelled), reserved bits and the `.ws` shift 0. -/
def IDesc.decode (k : TcKind) (z : Nat) (pair : Bool := false) (ws : Bool := false) : Except String IDesc := do
  let bit (i : Nat) : Bool := z / 2 ^ i % 2 = 1
  -- (`kind::mxf8f6f4`, Table 52: dense, fp8 A and B (E4M3, E5M2; the fp6 and fp4 types not modelled), UE8M0 scale
  -- factors, N in bits 17–22, M (`M >> 7`) in bits 27–28, K 32 (bit 31 0); scale factors' data ids and A's layout free)
  if k = .mxf8f6f4 then
    if ws then throw "tcgen05.mma.ws: kind::mxf8f6f4 is not modelled"
    if bit 2 then throw "tcgen05.mma: sparse A is not modelled"
    if z % 4 ≠ 0 || bit 3 || bit 6 || z / 2 ^ 24 % 4 ≠ 0 then throw "tcgen05.mma: a reserved field is not 0"
    if !bit 23 then throw "tcgen05.mma: block scale factors not of type UE8M0"
    if bit 31 then throw "tcgen05.mma: kind::mxf8f6f4 with K 64 is not modelled"
    let ty (c : Nat) : Except String WgElem := match c with
      | 0 => pure .e4m3
      | 1 => pure .e5m2
      | _ => throw "tcgen05.mma: an fp6 or fp4 multiplicand is not modelled"
    let (m, n) := (z / 2 ^ 27 % 4 * 128, z / 2 ^ 17 % 64 * 8)
    if pair then
      if !(m = 256 && 16 ≤ n && n ≤ 256 && n % 16 = 0) then
        throw "tcgen05.mma: an M and N of cta_group::2 not modelled"
    else if !(m = 128 && 16 ≤ n && n ≤ 256 && n % 16 = 0) then
      throw "tcgen05.mma: an M and N of cta_group::1 kind::mxf8f6f4 not modelled"
    return ⟨m, n, ← ty (z / 2 ^ 7 % 8), ← ty (z / 2 ^ 10 % 8), bit 13, bit 14, bit 15, bit 16,
      z / 2 ^ 29 % 4, z / 2 ^ 4 % 4⟩
  if bit 2 then throw "tcgen05.mma: sparse A is not modelled"
  if z / 2 ^ 4 % 4 ≠ 1 then throw "tcgen05.mma: only f32 accumulators are modelled"
  if bit 6 || bit 23 || bit 29 || z / 2 ^ 30 % 4 ≠ 0 then throw "tcgen05.mma: a reserved, K or .ws field is not 0"
  let ty (c : Nat) : Except String WgElem := match k, c with
    | .tf32, 2 => pure .tf32
    | .f16, 0 => pure .f16
    | .f16, 1 => pure .bf16
    | _, _ => throw "tcgen05.mma: a type the kind does not have"
  let (a, b) := (← ty (z / 2 ^ 7 % 8), ← ty (z / 2 ^ 10 % 8))
  if a ≠ b then throw "tcgen05.mma: A and B of different types are not modelled"
  let (m, n) := (z / 2 ^ 24 % 32 * 16, z / 2 ^ 17 % 64 * 8)
  if pair then
    if !(m = 256 && 16 ≤ n && n ≤ 256 && n % 16 = 0) then
      throw "tcgen05.mma: an M and N of cta_group::2 not modelled"
  -- (`.ws`: M 32, 64 or 128, N 64, 128 or 256, §9.7.18.10.9)
  else if ws then
    if !((m = 32 || m = 64 || m = 128) && (n = 64 || n = 128 || n = 256)) then
      throw "tcgen05.mma.ws: an M and N that .ws does not have"
  else if !(m = 64 && 8 ≤ n && n ≤ 256 || m = 128 && 16 ≤ n && n ≤ 256 && n % 16 = 0) then
    throw "tcgen05.mma: an M and N that cta_group::1 does not have"
  pure ⟨m, n, a, b, bit 13, bit 14, bit 15, bit 16, 0, 0⟩

/-- A tcgen05.mma's K: 8 elements of tf32, 16 of f16, 32 of a block-scaled fp8 kind. -/
def kOf : TcKind → Nat
  | .tf32 => 8
  | .f16 => 16
  | .mxf8f6f4 => 32

/-- The tensor-memory lane of row `r` of an `M`-row matrix whose address has lane `base`
(§9.7.18.10.5): M = 128, row `r` on lane `r` (Layout D); M = 64, 16 rows on each warp's 32 lanes,
from lane 0 or 16 of them (Layout F). -/
def rowLane (M base r : Nat) : Nat := if M = 128 then base + r else 32 * (r / 16) + base + r % 16

/-- The lane and column lane `l` of a warp accesses for register `j` of a tcgen05.ld/st at `taddr`
(§9.7.18.2.3, Figures 186–190): `32x32b`, its own lane and column `j`; `16x32bx2`, lanes `l % 16`, the
upper half of the warp `split` columns further; the 16-lane shapes of a 64-, 128- and 256-bit row a
repetition, a group of four lanes (`l / 4`) on lanes `l / 4` and `l / 4 + 8`: `16x64b`, one register
a repetition, the even lanes on the first 8 lanes and the odd on the next, columns `2 j + (l / 2) % 2`;
`16x128b`, two, the first on lane `l / 4` and the second 8 lanes further, column `4 (j / 2) + l % 4`;
`16x256b`, four, the first two on lane `l / 4` and the others 8 lanes further, columns
`8 (j / 4) + 2 (l % 4) + j % 2`. -/
def fragAt (shape : TcShape) (taddr split l j : Nat) : Nat × Nat :=
  match shape with
  | .s32x32b => (lane taddr + l, col taddr + j)
  | .s16x32bx2 => (lane taddr + l % 16, col taddr + j + if 16 ≤ l then split else 0)
  | .s16x64b => (lane taddr + l / 4 + 8 * (l % 2), col taddr + 2 * j + l / 2 % 2)
  | .s16x128b => (lane taddr + l / 4 + 8 * (j % 2), col taddr + 4 * (j / 2) + l % 4)
  | .s16x256b => (lane taddr + l / 4 + 8 * (j % 4 / 2), col taddr + 8 * (j / 4) + 2 * (l % 4) + j % 2)

/-- The lanes a warp's tcgen05.ld/st at `taddr` reaches lie in its quarter of tensor memory: warp
`w % 4` of its warpgroup reaches lanes `32 (w % 4)` to `32 (w % 4) + 31` (§9.7.18.8.1). -/
def inQuarter (shape : TcShape) (warp taddr : Nat) : Bool :=
  let span := match shape with | .s32x32b => 32 | _ => 16
  32 * (warp % 4) ≤ lane taddr && lane taddr + span ≤ 32 * (warp % 4) + 32

/-- Tensor memory `m` with the cells `ws` written. -/
def write {𝕜 : Type} (m : Std.HashMap Nat (Val 𝕜)) (ws : List (Nat × Val 𝕜)) : Std.HashMap Nat (Val 𝕜) :=
  ws.foldl (fun m (i, v) => m.insert i v) m

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]

/-- A float element of A held in tensor memory, exactly: `tf32` a cell (its f32 value; dropping its low
13 bits is the error analysis's), `f16` and `bf16` half a cell (§9.7.18.10.4). -/
def elemOfCell (e : WgElem) (hi : Bool) (v : Val 𝕜) : Option (ExtReal 𝕜) :=
  match e with
  | .tf32 => FP.ofVal .fp32 v
  | .f16 => (v.half .w16 hi).bind (FP.ofVal .fp16)
  | .bf16 => (v.half .w16 hi).bind (FP.ofVal .bf16)
  | _ => none

/-- Perform a tcgen05.mma (§9.7.18.10) of kind `k` issued in the CTA of rank `rank`: D at tensor-memory
address `d` gets `D + A·B` (`A·B` without `enableD`), exactly (f32 is ideal), A from shared memory by
descriptor or from tensor memory at `a`, B by descriptor; lanes set in the `disable` mask are not
written. With `pair` (`cta_group::2`, M 256): in each CTA of the pair (ranks `2 ⌊rank / 2⌋` and one
more), its 128 rows of D from its A (at the same descriptor or address) and all of B, whose first `N / 2`
rows are the even CTA's and the others the odd one's (at the same descriptor); the mask's bits
`128 j …` CTA `j`'s of the pair. UB: a descriptor or field not modelled, D or A outside the live
allocations or off the layout's lanes, an element unwritten or not of its type. -/
def performMma (k : TcKind) (d a : Nat) (aTmem : Bool) (bDesc idesc : Nat) (enableD : Bool) (disable : Nat)
    (pair : Bool) (rank : Nat) (sh : CTAShared 𝕜) (scales : Option (Nat × Nat) := none) :
    Except String (CTAShared 𝕜) := do
  let i ← IDesc.decode k idesc pair
  if k = .mxf8f6f4 && pair then
    throw "tcgen05.mma: cta_group::2 block-scaled values (kind::mxf8f6f4) are not modelled"
  if k = .mxf8f6f4 && scales.isNone then
    throw "tcgen05.mma: kind::mxf8f6f4 requires block scale factor addresses"
  if k ≠ .mxf8f6f4 && scales.isSome then
    throw "tcgen05.mma: scale factor addresses are only valid for kind::mxf8f6f4"
  let K := Tc.kOf k
  let e := i.a.bytes
  let unread := "tcgen05.mma: a multiplicand element is unwritten or not of its type"
  let notModelled := "tcgen05.mma: a shared-memory descriptor mode or base offset not modelled"
  let (dl, dc) := (lane d, col d)
  -- each CTA's rows (M), the CTAs (their ranks), and B's rows from each
  let M := if pair then 128 else i.m
  let ranks := if pair then [rank - rank % 2, rank - rank % 2 + 1] else [rank]
  if !(M = 128 && dl = 0 || M = 64 && (dl = 0 || dl = 16)) then throw "tcgen05.mma: D's lane does not fit the layout"
  let some db := smemDesc? bDesc | throw notModelled
  if db.base ≠ 0 then throw notModelled
  let bRows := i.n / ranks.length
  let some Bs := ranks.mapM (fun r => wgMatrix (fun x => wgFloatAt sh.shared (r * 2 ^ 24 + x) i.b) db (!i.transB) e bRows K)
    | throw unread
  let B := Bs.foldl (· ++ ·) #[]
  let neg (b : Bool) (x : ExtReal 𝕜) : Option (ExtReal 𝕜) := if b then FP.sub ((0 : 𝕜) : ExtReal 𝕜) x else some x
  let readSf (live : List (Nat × Nat)) (r l c sfId : Nat) : Except String (ExtReal 𝕜) := do
    if !allocated live l c then throw "tcgen05.mma: scale factor outside the allocated tensor memory"
    let some word := (sh.tmem[cellOf r l c]?).bind (·.bits? .w32)
      | throw "tcgen05.mma: scale factor cell unwritten or not a 32-bit word"
    let byte := word / 2 ^ (8 * sfId) % 256
    if byte = 255 then throw "tcgen05.mma: UE8M0 scale factor is NaN"
    pure (((2 : 𝕜) ^ ((byte : ℤ) - 127) : 𝕜) : ExtReal 𝕜)
  let ws ← ranks.zipIdx.flatMapM fun (r, j) => do
    let live := sh.tmemLive r
    let A ← if aTmem then do
        if lane a ≠ dl then throw "tcgen05.mma: A's lanes differ from D's"
        let read (row kk : Nat) : Option (ExtReal 𝕜) :=
          let (l, c) := (rowLane M dl row, col a + kk * e / 4)
          if allocated live l c then (sh.tmem[cellOf r l c]?).bind (elemOfCell i.a (e = 2 && kk % 2 = 1)) else none
        match (List.range M).toArray.mapM fun row => (List.range K).toArray.mapM (read row) with
        | some A => pure A
        | none => throw unread
      else do
        let some da := smemDesc? a | throw notModelled
        if da.base ≠ 0 then throw notModelled
        match wgMatrix (fun x => wgFloatAt sh.shared (r * 2 ^ 24 + x) i.a) da (!i.transA) e M K with
        | some A => pure A
        | none => throw unread
    -- the disable-output-lane mask: lanes whose bit is set keep their D
    let rows := (List.range M).filter fun row => !disable.testBit (128 * j + rowLane M dl row)
    (rows.flatMap fun row => (List.range i.n).map (row, ·)).mapM fun (row, n) => do
      let (l, c) := (rowLane M dl row, dc + n)
      if !allocated live l c then throw "tcgen05.mma: D outside the allocated tensor memory"
      let acc ← if enableD then match (sh.tmem[cellOf r l c]?).bind (FP.ofVal .fp32) with
          | some x => pure x
          | none => throw "tcgen05.mma: an accumulator cell holds no f32 value"
        else pure ((0 : 𝕜) : ExtReal 𝕜)
      let (scaleA, scaleB) ← match scales with
        | none => pure ((((1 : 𝕜) : ExtReal 𝕜), ((1 : 𝕜) : ExtReal 𝕜)))
        | some (sfa, sfb) => do
          if lane sfa ≠ 0 || lane sfb ≠ 0 then
            throw "tcgen05.mma: scale factor address off lane 0"
          let q := row / 32
          pure (← readSf live r row (col sfa + q) i.sfIdA,
                ← readSf live r (32 * q + n % 32) (col sfb + n / 32) i.sfIdB)
      let some s := (List.range K).foldlM (init := acc) fun s kk => do
          let av ← neg i.negA (A[row]!)[kk]!
          let bv ← neg i.negB (B[n]!)[kk]!
          let av ← if scales.isSome then FP.mul av scaleA else pure av
          let bv ← if scales.isSome then FP.mul bv scaleB else pure bv
          FP.add s (← FP.mul av bv)
        | throw "tcgen05.mma: an infinite or NaN product or sum"
      pure (cellOf r l c, Val.num .fp32 s)
  pure { sh with tmem := write sh.tmem ws }

/-- Where element `(m, n)` of an `M × N` D of a `.ws` MMA sits, from lane 0 (§9.7.18.10.5: `128 / M` datapaths,
each `M` lanes holding `N / (128 / M)` columns of D, the datapath `n / (N / (128 / M))`'s; Layout E for M 64,
Figure 219, as CUTLASS's `tmem_frg_ws`): its lane and column. -/
def wsLaneCol (M N m n : Nat) : Nat × Nat :=
  let w := N / (128 / M)
  (m + M * (n / w), n % w)

/-- Perform a `.ws` tcgen05.mma (§9.7.18.10.9) of kind `k` issued in the CTA of rank `rank`: D at
tensor-memory address `d` (lane 0) gets `D + A·B` (`A·B` without `enableD`), exactly, its element
`(m, n)` at `wsLaneCol`; A from shared memory by descriptor, or from tensor memory at `a` (lane 0), row
`m` of the datapath of D's element read on that element's lane (A on each datapath's lanes); B by
descriptor. UB as `performMma`'s. -/
def performMmaWs (k : TcKind) (d a : Nat) (aTmem : Bool) (bDesc idesc : Nat) (enableD : Bool) (rank : Nat)
    (sh : CTAShared 𝕜) : Except String (CTAShared 𝕜) := do
  let i ← IDesc.decode k idesc false true
  let K := Tc.kOf k
  let e := i.a.bytes
  let unread := "tcgen05.mma.ws: a multiplicand element is unwritten or not of its type"
  let notModelled := "tcgen05.mma.ws: a shared-memory descriptor mode or base offset not modelled"
  if lane d ≠ 0 then throw "tcgen05.mma.ws: D's lane is not 0"
  if aTmem && lane a ≠ 0 then throw "tcgen05.mma.ws: A's lane is not 0"
  let some db := smemDesc? bDesc | throw notModelled
  if db.base ≠ 0 then throw notModelled
  let some B := wgMatrix (fun x => wgFloatAt sh.shared (rank * 2 ^ 24 + x) i.b) db (!i.transB) e i.n K | throw unread
  let As : Option (Array (Array (ExtReal 𝕜))) ← if aTmem then pure none else do
    let some da := smemDesc? a | throw notModelled
    if da.base ≠ 0 then throw notModelled
    match wgMatrix (fun x => wgFloatAt sh.shared (rank * 2 ^ 24 + x) i.a) da (!i.transA) e i.m K with
    | some A => pure (some A)
    | none => throw unread
  let live := sh.tmemLive rank
  let neg (b : Bool) (x : ExtReal 𝕜) : Option (ExtReal 𝕜) := if b then FP.sub ((0 : 𝕜) : ExtReal 𝕜) x else some x
  let ws ← ((List.range i.m).flatMap fun row => (List.range i.n).map (row, ·)).mapM fun (row, n) => do
    let (l, c) := wsLaneCol i.m i.n row n
    let c := col d + c
    if !allocated live l c then throw "tcgen05.mma.ws: D outside the allocated tensor memory"
    let aAt (kk : Nat) : Option (ExtReal 𝕜) := match As with
      | some A => some ((A[row]!)[kk]!)
      | none =>
        let ca := col a + kk * e / 4
        if allocated live l ca then (sh.tmem[cellOf rank l ca]?).bind (elemOfCell i.a (e = 2 && kk % 2 = 1)) else none
    let acc ← if enableD then match (sh.tmem[cellOf rank l c]?).bind (FP.ofVal .fp32) with
        | some x => pure x
        | none => throw "tcgen05.mma.ws: an accumulator cell holds no f32 value"
      else pure ((0 : 𝕜) : ExtReal 𝕜)
    let some s := (List.range K).foldlM (init := acc) fun s kk => do
        FP.add s (← FP.mul (← neg i.negA (← aAt kk)) (← neg i.negB (B[n]!)[kk]!))
      | throw "tcgen05.mma.ws: an A element unwritten, or an infinite or NaN product or sum"
    pure (cellOf rank l c, Val.num .fp32 s)
  pure { sh with tmem := write sh.tmem ws }

/-- Perform a tcgen05.cp (§9.7.18.9.2) in the CTA of rank `rank`: the matrix shared-memory descriptor
`desc` describes (`shape.rows` rows of `shape.words` 32-bit words, its rows as an MMA operand's M rows
and its words its K elements of 4 bytes: `WgDesc.addr`, K-major), row `r` to the lanes
`shape.lanes (lane taddr) r`, word `j` at column `col taddr + j`, the bits as they are. UB: a descriptor
mode not modelled, a word unwritten or not of 32 bits, a cell outside the live allocations. -/
def performCp (shape : TcCpShape) (taddr desc rank : Nat) (sh : CTAShared 𝕜) : Except String (CTAShared 𝕜) := do
  let some d := smemDesc? desc | throw "tcgen05.cp: a shared-memory descriptor mode not modelled"
  if d.base ≠ 0 then throw "tcgen05.cp: a descriptor base offset not modelled"
  -- (`.warpx4`: from lane 0, each warp's quarter; another lane not modelled)
  if shape = .s32x128bWarpx4 && lane taddr ≠ 0 then throw "tcgen05.cp.32x128b.warpx4: a tensor-memory address off lane 0"
  let some M := wgMatrix (fun x => MemRead.load sh.shared (rank * 2 ^ 24 + x) .w32) d true 4 shape.rows shape.words
    | throw "tcgen05.cp: a source word unwritten or not of 32 bits"
  let live := sh.tmemLive rank
  let ws ← (List.range shape.rows).flatMapM fun r => (shape.lanes (lane taddr) r).flatMapM fun l =>
    (List.range shape.words).mapM fun j => do
      let c := col taddr + j
      if !allocated live l c then throw "tcgen05.cp outside the allocated tensor memory"
      match (M[r]?).bind (·[j]?) with
      | some v => pure (cellOf rank l c, v)
      | none => throw "tcgen05.cp: a source word outside the matrix"
  pure { sh with tmem := write sh.tmem ws }

/-- Perform warp `warp`'s (of the cluster) tcgen05.ld in the CTA of rank `rank`: each lane's registers
`ds` get its cells. -/
def performLd (warp : Nat) (shape : TcShape) (taddr split : Nat) (ds : List Nat) (rank : Nat)
    (regs : Nat → Option (RegFile 𝕜)) (sh : CTAShared 𝕜) : Except String (List (Nat × RegFile 𝕜)) :=
  (List.range 32).filterMapM fun l => do
    let t := 32 * warp + l
    let some rf := regs t | pure none
    let vs ← ds.zipIdx.mapM fun (r, j) => do
      let (tl, tc) := fragAt shape taddr split l j
      if !allocated (sh.tmemLive rank) tl tc then throw "tcgen05.ld outside the allocated tensor memory"
      match sh.tmem[cellOf rank tl tc]? with
      | some v => pure (r, v)
      | none => throw "tcgen05.ld of an unwritten tensor-memory cell"
    pure (some (t, vs.foldl (fun rf (r, v) => rf.set (⟨r⟩ : Reg B32) v) rf))

/-- Perform warp `warp`'s (of the cluster) tcgen05.st in the CTA of rank `rank`: each lane's registers
`ss` go to its cells. -/
def performSt (warp : Nat) (shape : TcShape) (taddr split : Nat) (ss : List Nat) (rank : Nat)
    (regs : Nat → Option (RegFile 𝕜)) (sh : CTAShared 𝕜) : Except String (CTAShared 𝕜) := do
  let ws ← (List.range 32).flatMapM fun l => do
    let some rf := regs (32 * warp + l) | pure []
    ss.zipIdx.mapM fun (r, j) => do
      let (tl, tc) := fragAt shape taddr split l j
      if !allocated (sh.tmemLive rank) tl tc then throw "tcgen05.st outside the allocated tensor memory"
      pure (cellOf rank tl tc, rf.b32 r)
  pure { sh with tmem := write sh.tmem ws }

end Tc
end PtxSem.Semantics
