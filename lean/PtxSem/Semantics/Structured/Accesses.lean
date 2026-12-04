import PtxSem.Semantics.Structured.Fairness

/-! What a step of a CTA reads and writes in global and shared memory: each agent's accesses, from
the state before its step, the addresses as the step computes them. A race: two agents that can
both step, their accesses conflicting. Mbarrier objects, tensor memory and `.param` are not memory
accesses here. -/

namespace PtxSem.Semantics

/-- `bytes` bytes from `addr` in `space`, read or written. -/
structure MemAccess where
  space : Space
  addr  : Addr
  bytes : Nat
  write : Bool
  deriving Repr, DecidableEq

/-- Two accesses conflict: the same space, overlapping bytes, at least one a write. -/
def MemAccess.Conflicts (a b : MemAccess) : Prop :=
  a.space = b.space ∧ (a.write = true ∨ b.write = true) ∧ 0 < a.bytes ∧ 0 < b.bytes ∧
    a.addr < b.addr + b.bytes ∧ b.addr < a.addr + a.bytes

instance (a b : MemAccess) : Decidable (a.Conflicts b) := by
  unfold MemAccess.Conflicts; infer_instance

/-- `n` consecutive `w`-wide elements from `p` in `sp`; none in `.param` or at no address. -/
def MemAccess.elems (sp : Space) (p : Option Addr) (w : Width) (n : Nat) (write : Bool) : List MemAccess :=
  match sp, p with
  | .param, _ | _, none => []
  | sp, some p => (List.range n).map fun j => ⟨sp, p + j * w.bytes, w.bytes, write⟩

variable {𝕜 : Type}

/-- The accesses of instruction `i` in thread `tid` of state `th`: a load's or store's elements (a shared
one's at its cells, `Launch.placeOf`). -/
def Instr.memAccesses (L : Launch 𝕜) (tid : Nat) (th : Thread 𝕜) : Instr → List MemAccess
  | .ld sp t _ _ a => MemAccess.elems sp ((th.addrIn? sp a).bind (L.placeOf tid sp · t.width.bytes)) t.width 1 false
  | .ldv sp t _ ds a =>
    MemAccess.elems sp ((th.addrIn? sp a).bind (L.placeOf tid sp · (ds.length * t.width.bytes))) t.width ds.length false
  | .st sp t _ a _ => MemAccess.elems sp ((th.addrIn? sp a).bind (L.placeOf tid sp · t.width.bytes)) t.width 1 true
  | .stv sp t _ a vs =>
    MemAccess.elems sp ((th.addrIn? sp a).bind (L.placeOf tid sp · (vs.length * t.width.bytes))) t.width vs.length true
  | .stBulk a w n => match th.addr? a, th.int? n with
    | some p, some z =>
      let size := (z % 2 ^ w.bits).toNat
      match L.placeOf tid .shared p size with
      | some q => [⟨.shared, q, size, true⟩]
      | none => []
    | _, _ => []
  | _ => []

/-- The shared reads of a multiplicand's elements `(mn, k)`, `mn < rows`, `k < K`, as `wgMatrix`
reads them (`e`-byte elements placed, `bytes` read), from shared-memory cell `base` on. -/
def wgMatrixAccesses (d : WgDesc) (kMajor : Bool) (e rows K bytes : Nat) (base : Nat := 0) : List MemAccess :=
  (List.range rows).flatMap fun mn => (List.range K).map fun k => ⟨.shared, base + d.addr kMajor e mn k, bytes, false⟩

/-- The accesses of an in-flight operation when an async agent performs it. -/
def AsyncOp.memAccesses : AsyncOp → List MemAccess
  -- bulk copy: the source, the destination
  | .bulkCopy src dst size _ => [⟨.global, src, size, false⟩, ⟨.shared, dst, size, true⟩]
  -- TMA load: each element inside the tensor, each of the box's places
  | .tensorLoad m xs dst _ gather4 =>
    (List.range (if gather4 then m.gather4Elems else m.boxElems)).flatMap fun i =>
    let (ga, sa) := if gather4 then m.placeGather4 xs dst i else m.place xs dst i
    (ga.map fun a => [⟨.global, a, m.elem.bytes, false⟩]).getD [] ++ [⟨.shared, sa, m.elem.bytes, true⟩]
  -- TMA store: each element inside the tensor, from its place in the box (a reduction reads it too)
  | .tensorStore m xs src add _ _ => (List.range m.boxElems).flatMap fun i =>
    let (ga, sa) := m.place xs src i
    (ga.map fun a => [⟨.shared, sa, m.elem.bytes, false⟩] ++ (if add then [⟨.global, a, m.elem.bytes, false⟩] else []) ++
      [⟨.global, a, m.elem.bytes, true⟩]).getD []
  -- cp.reduce.async.bulk: each element's source, and its destination read and written
  | .bulkReduce _ t dst src size _ _ => (List.range (size / t.width.bytes)).flatMap fun i =>
    let (a, b, n) := (dst + i * t.width.bytes, src + i * t.width.bytes, t.width.bytes)
    [⟨.shared, b, n, false⟩, ⟨.global, a, n, false⟩, ⟨.global, a, n, true⟩]
  -- cp.async.bulk (shared::cta to global): the source, the destination
  | .bulkStore dst src size _ _ => [⟨.shared, src, size, false⟩, ⟨.global, dst, size, true⟩]
  -- cp.async: the source's first `n` bytes, the whole destination
  | .asyncCopy src dst size n _ _ => [⟨.global, src, n, false⟩, ⟨.shared, dst, size, true⟩]
  -- wgmma: A (unless in registers) and B where the first quarter's descriptors put them
  | .wgmma _ _ spec parts => match parts.head? with
    | some p =>
      (if spec.aRegs.isEmpty then
        wgMatrixAccesses (WgDesc.ofBits p.aDesc) (!spec.transA) spec.ty.a.bytes 64 spec.shape.k spec.ty.a.bytes
      else []) ++
        wgMatrixAccesses (WgDesc.ofBits p.bDesc) (!spec.transB) spec.ty.b.bytes spec.shape.n spec.shape.k spec.ty.b.bytes
    | none => []
  -- tcgen05.mma: A by descriptor (not in tensor memory), B, in its CTA's shared memory (with `pair`,
  -- each CTA of the pair's A, and its half of B)
  -- tcgen05.cp: its source matrix's words in its CTA's shared memory
  | .tcCp _ shape _ desc r => ((Tc.smemDesc? desc).map fun d => wgMatrixAccesses d true 4 shape.rows shape.words 4 (r * 2 ^ 24)).getD []
  | .tcMma _ k _ a aTmem b idesc _ _ pair r _ ws => match Tc.IDesc.decode k idesc pair ws with
    | .ok i =>
      let K := Tc.kOf k
      let e := i.a.bytes
      let ranks := if pair then [r - r % 2, r - r % 2 + 1] else [r]
      let M := if pair then 128 else i.m
      ranks.flatMap fun r' =>
        (if aTmem then [] else ((Tc.smemDesc? a).map fun da => wgMatrixAccesses da (!i.transA) e M K i.a.bytes (r' * 2 ^ 24)).getD []) ++
          ((Tc.smemDesc? b).map fun db => wgMatrixAccesses db (!i.transB) e (i.n / ranks.length) K i.b.bytes (r' * 2 ^ 24)).getD []
    | .error _ => []
  -- a copy between CTAs' shared memory: the source, the destination
  | .smemCopy src dst size _ => [⟨.shared, src, size, false⟩, ⟨.shared, dst, size, true⟩]
  | _ => []

/-- The accesses of a warp collective of lanes `ws`: ldmatrix's and stmatrix's 16-byte rows (lane
`8k + r` giving row `r` of matrix `k`), tcgen05.alloc's column word (at their cells). -/
def warpMemAccesses (L : Launch 𝕜) (ws : List (Nat × Waiting 𝕜)) : List MemAccess :=
  match ws.head? with
  | none => []
  | some (t₀, w₀) =>
    let base := t₀ / 32 * 32
    let rows (n : Nat) (write : Bool) : List MemAccess := (List.range n).flatMap fun k =>
      (List.range 8).filterMap fun r => do
        let (_, w) ← ws.find? (·.1 = base + 8 * k + r)
        let p ← match w.instr with
          | .ldmatrix _ _ a => w.th.addr? a
          | .stmatrix _ _ _ a => w.th.addr? a
          | _ => none
        let p ← L.sharedCell (base + 8 * k + r) false p
        pure ⟨.shared, p, 16, write⟩
    match w₀.instr with
    | .ldmatrix _ ds _ => rows ds.length false
    | .stmatrix _ src _ _ => rows src.length true
    | .tcAlloc _ a _ => (((w₀.th.addr? a).bind (L.sharedCell t₀ false)).map fun p => [⟨.shared, p, 4, true⟩]).getD []
    | _ => []

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜] [Spec.Transcendental 𝕜] {n : Nat}

/-- The accesses agent `g`'s step makes from `s`: a running thread's guarded instruction, an in-flight
operation, a warp's collective. -/
def SCTAAgent.memAccesses (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) : SCTAAgent n → List MemAccess
  | .thread i =>
    let t := s.threads i
    match t.th.status, t.cont with
    | .running, .instr g :: _ => if g.guard.all (·.holds t.th.regs) then g.instr.memAccesses L i.val t.th else []
    | _, _ => []
  | .bar _ | .cluster | .early _ => []
  | .async j => (s.sh.inflight[j]?.map AsyncOp.memAccesses).getD []
  | .warp t₀ =>
    match group s.laneState t₀ with
    | .ok (some ws) => warpMemAccesses L ws
    | _ => []

/-- A race at `s`: two agents can both step, and an access of one conflicts with an access of the
other. -/
def SCTARace (L : Launch 𝕜) (s : SCTAConfig 𝕜 n) : Prop :=
  ∃ g₁ g₂ : SCTAAgent n, g₁ ≠ g₂ ∧ g₁.Enabled L s ∧ g₂.Enabled L s ∧
    ∃ a₁ ∈ g₁.memAccesses L s, ∃ a₂ ∈ g₂.memAccesses L s, a₁.Conflicts a₂

/-- Race freedom from `s₀`: no state the CTA can reach has a race. -/
def SCTARaceFree (L : Launch 𝕜) (s₀ : SCTAConfig 𝕜 n) : Prop :=
  ∀ s, Relation.ReflTransGen (SCTAStep L) s₀ s → ¬ SCTARace L s

end PtxSem.Semantics
