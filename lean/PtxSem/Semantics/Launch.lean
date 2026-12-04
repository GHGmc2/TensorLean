module

public import PtxSem.Semantics.CTAState

@[expose] public section

/-! A launch as a CTA sees it: the kernel parameters, tensor maps, this CTA's index and the grid's
size. -/

namespace PtxSem.Semantics

/-- A 3-D index or extent. -/
structure Dim3 where
  x : Nat
  y : Nat
  z : Nat
  deriving Repr, DecidableEq

/-- Read-only while a CTA runs: the kernel parameters, this CTA's index, the grid size. -/
structure Launch (𝕜 : Type) where
  param  : Mem 𝕜
  /-- tensor maps, by the `.param` address of their descriptor -/
  tmaps  : Addr → Option TensorMap := fun _ => none
  /-- the lane `elect.sync` elects for a member mask: fixed per mask, but the ISA does not say which,
  so proofs hold for every choice in the mask; by default the lowest -/
  elect  : Nat → Nat := fun m => ((List.range 32).find? m.testBit).getD 0
  ctaid  : Dim3 := ⟨0, 0, 0⟩
  nctaid : Dim3 := ⟨1, 1, 1⟩
  /-- the CTA's extent, threads numbered `x` fastest (its `x y z` is the CTA's thread count); `none`:
  one-dimensional (`tid.y = tid.z = 0`), its size not given -/
  ntid   : Option Dim3 := none
  /-- the grid's identifier (`%gridid`): one a launch, the ISA saying only that launches' differ -/
  gridid : Nat := 0
  /-- the bytes of the parameter block: a generic address below it is a parameter's (`cvta.param`
  keeps a parameter's `.param` offset; CUDA places no global allocation there) -/
  paramBytes : Nat := 0
  /-- the high 32 bits of the shared window's base (§6.4.1.1: a generic address in the window less
  the base is a shared address); its low 32 bits are 0, which the ISA does not say: measured
  (`cvta.shared` of 0 on sm_120), and what swizzles of generic addresses (CuTe's `swizzle_ptr`) take.
  Above the parameters' window, which starts at 0, and below `2^32` (a 64-bit address) -/
  sharedWindowHigh : Nat := 1
  /-- the bytes of the CTA's shared memory: the shared window's size (§6.4.1.1) -/
  sharedBytes : Nat := 0
  /-- the cluster's extent in CTAs (`%cluster_nctaid`): its CTAs run as one, thread `t` of the cluster
  its CTA's of rank `t / ntid` (`rankOf`), `ctaid` the cluster's first CTA's; one CTA by default -/
  cluster : Dim3 := ⟨1, 1, 1⟩
  /-- the 16-byte response of a `clusterlaunchcontrol.try_cancel` (§9.7.15.18), as an integer below
  `2^128`: of a failed request (`none`), or of one that canceled the cluster whose first CTA has the
  `ctaid` given. The ISA keeps it opaque (only `query_cancel` reads it), so proofs hold for every
  one-to-one encoding; by default success in bit 0, the coordinates in the next three words -/
  clcResponse : Option Dim3 → Nat := fun
    | none => 0
    | some c => 1 + 2 ^ 32 * c.x + 2 ^ 64 * c.y + 2 ^ 96 * c.z

/-- The base of the shared window in the generic address space. -/
def Launch.sharedWindow {𝕜 : Type} (L : Launch 𝕜) : Nat := L.sharedWindowHigh * 2 ^ 32

/-- The number of positions in an extent. -/
def Dim3.size (d : Dim3) : Nat := d.x * d.y * d.z

/-- The position of the `c`-th CTA in a grid of extent `d`, `x` fastest. -/
def Dim3.pos (d : Dim3) (c : Nat) : Dim3 := ⟨c % d.x, c / d.x % d.y, c / (d.x * d.y)⟩

/-- How many bits the CTA's thread indices take: those of the last one (32 where the CTA's extent is
not given). -/
def Launch.tidBits {𝕜 : Type} (L : Launch 𝕜) : Nat :=
  match L.ntid with
  | some d => if d.size ≤ 1 then 0 else (d.size - 1).log2 + 1
  | none => 32

/-- The grid's extent in clusters (`%nclusterid`). -/
def Launch.nclusterid {𝕜 : Type} (L : Launch 𝕜) : Dim3 :=
  ⟨L.nctaid.x / L.cluster.x, L.nctaid.y / L.cluster.y, L.nctaid.z / L.cluster.z⟩

/-- The launch as its `c`-th cluster sees it: `ctaid` the cluster's first CTA's (with clusters of one
CTA, the `c`-th CTA's). -/
def Launch.cta {𝕜 : Type} (L : Launch 𝕜) (c : Nat) : Launch 𝕜 :=
  if L.cluster.size ≤ 1 then { L with ctaid := L.nctaid.pos c }
  else
    let p := L.nclusterid.pos c
    { L with ctaid := ⟨p.x * L.cluster.x, p.y * L.cluster.y, p.z * L.cluster.z⟩ }

/-- How many units the grid runs (`GridConfig`'s CTAs): its CTAs, or with clusters of more than one
CTA its clusters. -/
def Launch.units {𝕜 : Type} (L : Launch 𝕜) : Nat :=
  if L.cluster.size ≤ 1 then L.nctaid.size else L.nclusterid.size

/-- What response `z` says (§9.7.15.19): `some none`, a failed request's; `some (some c)`, one that
canceled the unit whose first CTA's `ctaid` is `c`; `none`, no response of this launch. -/
def Launch.clcDecode {𝕜 : Type} (L : Launch 𝕜) (z : Nat) : Option (Option Dim3) :=
  if L.clcResponse none = z then some none
  else ((List.range L.units).map fun k => (L.cta k).ctaid).find? (fun c => L.clcResponse (some c) = z) |>.map some

/-- A CTA's thread count: its extent's size (0 where not given). -/
def Launch.ctaThreads {𝕜 : Type} (L : Launch 𝕜) : Nat := (L.ntid.map Dim3.size).getD 0

/-- The launch runs clusters of more than one CTA, of a given extent (`ntid`). -/
def Launch.clustered {𝕜 : Type} (L : Launch 𝕜) : Bool := 1 < L.cluster.size && 0 < L.ctaThreads

/-- The rank in its cluster of thread `t`'s CTA (`%cluster_ctarank`; 0 in a cluster of one CTA). -/
def Launch.rankOf {𝕜 : Type} (L : Launch 𝕜) (t : Nat) : Nat := if L.clustered then t / L.ctaThreads else 0

/-- The shared address of the first byte of thread `t`'s CTA's shared memory (`Thread.sharedBase`): in a
cluster of more than one CTA, its rank above bit 24 (`rank · 2^24`, as the hardware's: a shared
variable's address is its CTA's rank shifted by 24 plus its offset); else 0. -/
def Launch.sharedBase {𝕜 : Type} (L : Launch 𝕜) (t : Nat) : Nat := if L.clustered then L.rankOf t * 2 ^ 24 else 0

/-- Thread 0 is in the cluster's first CTA. -/
@[simp] theorem Launch.rankOf_zero {𝕜 : Type} (L : Launch 𝕜) : L.rankOf 0 = 0 := by
  unfold Launch.rankOf; split <;> simp

@[simp] theorem Dim3.pos_zero (d : Dim3) : d.pos 0 = ⟨0, 0, 0⟩ := by
  simp [Dim3.pos]

/-- Thread `t`'s index in its CTA. -/
def Launch.localTid {𝕜 : Type} (L : Launch 𝕜) (t : Nat) : Nat := if L.clustered then t % L.ctaThreads else t

/-- The shared-memory cell that a `.shared::cta` (`cluster` false) or `.shared::cluster` address `p` of
thread `t` names, cells `rank · 2^24 + offset`. In a cluster of more than one CTA a shared address is its
cell (a CTA's addresses carry its rank above bit 24, `sharedBase`): a `.shared::cta` address one of the
thread's CTA (the ISA: an address outside the `.shared::cta` window is undefined there), a
`.shared::cluster` one of a CTA of the cluster. In a cluster of one CTA, `p` itself. `none`: UB. -/
def Launch.sharedCell {𝕜 : Type} (L : Launch 𝕜) (t : Nat) (cluster : Bool) (p : Nat) : Option Nat :=
  if !L.clustered then some p
  else if (if cluster then p / 2 ^ 24 < L.cluster.size else p / 2 ^ 24 = L.rankOf t) then some p
  else none

/-- Where an access of thread `t` of `n` bytes at address `p` in space `sp` starts: a shared address at
its cell (`sharedCell`, `.shared::cta`: its CTA's), every other at `p`. `none`: a shared access past its
CTA's shared memory (UB). -/
def Launch.placeOf {𝕜 : Type} (L : Launch 𝕜) (t : Nat) (sp : Space) (p n : Nat) : Option Nat :=
  if sp = .shared then (if L.clustered ∧ 2 ^ 24 < p % 2 ^ 24 + n then none else L.sharedCell t false p) else some p

/-- The cell at offset `o` of the shared memory of the cluster's CTA of rank `r` (`sharedCell`). -/
def Launch.cellAt {𝕜 : Type} (L : Launch 𝕜) (r o : Nat) : Nat := if L.clustered then r * 2 ^ 24 + o else o

/-- The rank of a shared-memory cell's CTA (`sharedCell`). -/
def Launch.cellRank {𝕜 : Type} (L : Launch 𝕜) (c : Nat) : Nat := if L.clustered then c / 2 ^ 24 else 0

/-- `mapa a, r` of thread `t`: the `.shared::cluster` address of `a`'s location in the CTA of rank `r`,
`a`'s offset in that CTA's (`sharedCell`, `cellAt`). `none`: a rank outside the cluster, or `a` no
CTA's (UB). -/
def Launch.mapa {𝕜 : Type} (L : Launch 𝕜) (t a r : Nat) : Option Nat :=
  if !L.clustered then (if r = 0 then some a else none)
  else if L.cluster.size ≤ r then none
  else (L.sharedCell t true a).map fun c => r * 2 ^ 24 + c % 2 ^ 24

/-- The shared addresses' extent: the CTA's shared memory's bytes; in a cluster of more than one CTA,
to the end of the last CTA's (`sharedBase`). -/
def Launch.sharedExtent {𝕜 : Type} (L : Launch 𝕜) : Nat :=
  if L.clustered then (L.cluster.size - 1) * 2 ^ 24 + L.sharedBytes else L.sharedBytes

/-- Does a generic access of `n` bytes at `p` reach into the shared window (any CTA's of the cluster)? -/
def Launch.inSharedWindow {𝕜 : Type} (L : Launch 𝕜) (p n : Nat) : Bool :=
  decide (p < L.sharedWindow + L.sharedExtent ∧ L.sharedWindow < p + n)

/-- The first tensor-memory cell of thread `t`'s CTA: cells `rank · 2^16 + 512 lane + column`. -/
def Launch.tmemBase {𝕜 : Type} (L : Launch 𝕜) (t : Nat) : Nat := L.rankOf t * 2 ^ 16

/-- The value of a special register in thread `tid`; `none`: the CTA's extent, not given. -/
def Launch.sreg {𝕜 : Type} (L : Launch 𝕜) (tid : Nat) : SReg → Option Nat
  | .tidX => some (match L.ntid with | some d => L.localTid tid % d.x | none => tid)
  | .tidY => some (match L.ntid with | some d => L.localTid tid / d.x % d.y | none => 0)
  | .tidZ => some (match L.ntid with | some d => L.localTid tid / (d.x * d.y) | none => 0)
  | .laneid => some (L.localTid tid % 32)
  | .ntidX => L.ntid.map (·.x)
  | .ntidY => L.ntid.map (·.y)
  | .ntidZ => L.ntid.map (·.z)
  | .ctaidX => some (L.ctaid.x + (L.cluster.pos (L.rankOf tid)).x)
  | .ctaidY => some (L.ctaid.y + (L.cluster.pos (L.rankOf tid)).y)
  | .ctaidZ => some (L.ctaid.z + (L.cluster.pos (L.rankOf tid)).z)
  | .nctaidX => some L.nctaid.x
  | .nctaidY => some L.nctaid.y
  | .nctaidZ => some L.nctaid.z
  | .clusterCtarank => some (L.rankOf tid)
  | .clusterCtaidX => some (L.cluster.pos (L.rankOf tid)).x
  | .clusterCtaidY => some (L.cluster.pos (L.rankOf tid)).y
  | .clusterCtaidZ => some (L.cluster.pos (L.rankOf tid)).z
  | .clusterNctarank => some L.cluster.size
  | .clusterNctaidX => some L.cluster.x
  | .clusterNctaidY => some L.cluster.y
  | .clusterNctaidZ => some L.cluster.z
  | .clusteridX => some (L.ctaid.x / L.cluster.x)
  | .clusteridY => some (L.ctaid.y / L.cluster.y)
  | .clusteridZ => some (L.ctaid.z / L.cluster.z)
  | .nclusteridX => some L.nclusterid.x
  | .nclusteridY => some L.nclusterid.y
  | .nclusteridZ => some L.nclusterid.z
  | .gridid => some L.gridid

/-- The launch as a cluster sees it (`Launch.cta`), in clusters of more than one CTA: its first CTA's index a
multiple of the cluster's extent along each axis (the symbolic run's `SymRegs.clusterBaseTerm`). -/
theorem Launch.cta_aligned {𝕜 : Type} (L : Launch 𝕜) (c : Nat) (h : (L.cta c).clustered = true) :
    (L.cta c).ctaid.x % (L.cta c).cluster.x = 0 ∧ (L.cta c).ctaid.y % (L.cta c).cluster.y = 0 ∧
      (L.cta c).ctaid.z % (L.cta c).cluster.z = 0 := by
  by_cases hs : L.cluster.size ≤ 1
  · simp only [Launch.cta, hs, if_true, Launch.clustered, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · simp [Launch.cta, hs]

/-! In a cluster of one CTA, a thread's rank is 0, its index in the CTA its index, and a shared address
its own cell. -/

theorem Launch.clustered_of_single {𝕜 : Type} {L : Launch 𝕜} (h : L.cluster = ⟨1, 1, 1⟩) : L.clustered = false := by
  simp [Launch.clustered, h, Dim3.size]

theorem Launch.rankOf_of_single {𝕜 : Type} {L : Launch 𝕜} (h : L.cluster = ⟨1, 1, 1⟩) (t : Nat) : L.rankOf t = 0 := by
  simp [Launch.rankOf, Launch.clustered_of_single h]

theorem Launch.localTid_of_single {𝕜 : Type} {L : Launch 𝕜} (h : L.cluster = ⟨1, 1, 1⟩) (t : Nat) : L.localTid t = t := by
  simp [Launch.localTid, Launch.clustered_of_single h]

theorem Launch.sharedCell_of_single {𝕜 : Type} {L : Launch 𝕜} (h : L.cluster = ⟨1, 1, 1⟩) (t : Nat) (c : Bool)
    (p : Nat) : L.sharedCell t c p = some p := by
  simp [Launch.sharedCell, Launch.clustered_of_single h]

theorem Launch.placeOf_of_single {𝕜 : Type} {L : Launch 𝕜} (h : L.cluster = ⟨1, 1, 1⟩) (t : Nat) (sp : Space)
    (p n : Nat) : L.placeOf t sp p n = some p := by
  unfold Launch.placeOf
  split <;> simp [Launch.clustered_of_single h, Launch.sharedCell_of_single h]

/-- The value of special register `s`'s variable in the analysis of a cluster's threads (one variable
for all of them): thread `tid`'s register (`sreg`), but `%ctaid`'s the cluster's first CTA's index in a
cluster of more than one CTA (each thread's register its rank's place more, `SymRegs.sregTerm`). -/
def Launch.sregVar {𝕜 : Type} (L : Launch 𝕜) (tid : Nat) : SReg → Option Nat
  | .ctaidX => if L.clustered then some L.ctaid.x else L.sreg tid .ctaidX
  | .ctaidY => if L.clustered then some L.ctaid.y else L.sreg tid .ctaidY
  | .ctaidZ => if L.clustered then some L.ctaid.z else L.sreg tid .ctaidZ
  | s => L.sreg tid s

theorem Launch.placeOf_ne_shared {𝕜 : Type} {L : Launch 𝕜} {t : Nat} {sp : Space} (h : sp ≠ .shared) (p n : Nat) :
    L.placeOf t sp p n = some p := by
  simp [Launch.placeOf, h]

/-- The memory an access to space `sp` reads (a generic access's once `spaceAt` placed it: global
memory otherwise). -/
def Launch.read {𝕜 : Type} (L : Launch 𝕜) (sh : CTAShared 𝕜) : Space → Mem 𝕜
  | .global => sh.global
  | .shared => sh.shared
  | .param => L.param
  | .generic => sh.global

/-- The space an access of `n` bytes at `p` in space `sp` is in: a generic one the parameters' where
the parameter block holds it, else global; any other its own. -/
def Launch.spaceAt {𝕜 : Type} (L : Launch 𝕜) : Space → Nat → Nat → Space
  | .generic, p, n => if p + n ≤ L.paramBytes then .param else .global
  | sp, _, _ => sp

end PtxSem.Semantics
