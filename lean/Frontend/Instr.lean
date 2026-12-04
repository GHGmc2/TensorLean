module

public import Frontend.Env

public section

/-! The instruction table: a mnemonic with its modifiers and typed operands becomes an `Instr`.
Modifiers that do not change values under our reading are dropped: float rounding on f32,
`.approx`, `.full`, `.ftz`, `.NaN`, cache hints, `.uni`. Any other modifier, and any other
instruction, is an error: nothing is dropped silently. -/

namespace Frontend
open PtxSem.Semantics

def ityOf : String → Option ITy
  | "b8" => some ⟨.b, .w8⟩ | "u8" => some ⟨.u, .w8⟩ | "s8" => some ⟨.s, .w8⟩
  | "b16" => some ⟨.b, .w16⟩ | "b32" => some ⟨.b, .w32⟩ | "b64" => some ⟨.b, .w64⟩
  | "u16" => some ⟨.u, .w16⟩ | "u32" => some ⟨.u, .w32⟩ | "u64" => some ⟨.u, .w64⟩
  | "s16" => some ⟨.s, .w16⟩ | "s32" => some ⟨.s, .w32⟩ | "s64" => some ⟨.s, .w64⟩
  | "f16" => some ⟨.f, .w16⟩ | "f32" => some ⟨.f, .w32⟩ | "f64" => some ⟨.f, .w64⟩
  | _ => none

def ftyOf : String → Option FTy
  | "f32" => some .f32 | "f16" => some .f16 | "bf16" => some .bf16
  | "f16x2" => some .f16x2 | "bf16x2" => some .bf16x2 | "f32x2" => some .f32x2 | "f64" => some .f64
  | _ => none

/-- A `cvt` type: a scalar float, or an integer (`.s` signed). -/
def ctyOf (s : String) : Option CTy :=
  match ftyOf s, ityOf s with
  | some t, _ => if t.packed then none else some (.flt t)
  | none, some t => some (.int (t.basic == .s) t.width)
  | none, none => none

def spaceOf : String → Option Space
  | "global" => some .global | "shared" | "shared::cta" => some .shared | "param" => some .param
  | _ => none

/-- Comparisons. -/
def cmpOf : String → Option Cmp
  | "eq" => some .eq | "ne" => some .ne | "lt" => some .lt
  | "le" => some .le | "gt" => some .gt | "ge" => some .ge
  | _ => none

/-- A float comparison and whether it is unordered (`equ`, `ltu`, …: true where an operand is a NaN). -/
def fcmpOf (s : String) : Option (Cmp × Bool) :=
  if s == "num" then some (.num, false) else if s == "nan" then some (.nan, true) else
  match cmpOf s with
  | some c => some (c, false)
  | none => if s.endsWith "u" then (cmpOf (s.dropEnd 1).toString).map (·, true) else none

def sregOf : String → Option SReg
  | "%tid.x" => some .tidX | "%ctaid.x" => some .ctaidX | "%ctaid.y" => some .ctaidY
  | "%ctaid.z" => some .ctaidZ | "%nctaid.x" => some .nctaidX | "%nctaid.y" => some .nctaidY
  | "%nctaid.z" => some .nctaidZ | "%tid.y" => some .tidY | "%tid.z" => some .tidZ
  | "%ntid.x" => some .ntidX | "%ntid.y" => some .ntidY | "%ntid.z" => some .ntidZ
  | "%laneid" => some .laneid
  | "%cluster_ctarank" => some .clusterCtarank | "%cluster_nctarank" => some .clusterNctarank
  | "%cluster_ctaid.x" => some .clusterCtaidX | "%cluster_ctaid.y" => some .clusterCtaidY
  | "%cluster_ctaid.z" => some .clusterCtaidZ | "%cluster_nctaid.x" => some .clusterNctaidX
  | "%cluster_nctaid.y" => some .clusterNctaidY | "%cluster_nctaid.z" => some .clusterNctaidZ
  | "%clusterid.x" => some .clusteridX | "%clusterid.y" => some .clusteridY | "%clusterid.z" => some .clusteridZ
  | "%nclusterid.x" => some .nclusteridX | "%nclusterid.y" => some .nclusteridY | "%nclusterid.z" => some .nclusteridZ
  | "%gridid" => some .gridid
  | _ => none

def irndOf : String → Option IRnd
  | "rzi" => some .rz | "rni" => some .rn | "rmi" => some .rm | "rpi" => some .rp
  | _ => none

def frnd : List String := ["rn", "rz", "rm", "rp"]
def cacheOps : List String := ["ca", "cg", "cs", "lu", "cv", "wb", "wt", "nc"]
def ldCacheHints : List String :=
  ["L1::no_allocate", "L1::evict_normal", "L1::evict_first", "L1::evict_last", "L1::evict_unchanged",
   "L2::evict_normal", "L2::evict_first", "L2::evict_last", "L2::64B", "L2::128B", "L2::256B", "L2::cache_hint"]

def nope (m : String) : String := s!"unsupported: {m}"

/-- Fails unless every modifier in `ms` is in `ok`. -/
def only (m : String) (ms ok : List String) : Except String Unit :=
  match ms.find? (· ∉ ok) with
  | some x => throw s!"{m}: unsupported modifier .{x}"
  | none => pure ()

/-- A load's or store's memory-order qualifiers (§9.7.10.8, §9.7.10.11) taken out of `mods`: at most
one of `.weak`, `.volatile`, `.relaxed` and `strong` (`.acquire` for a load, `.release` for a store);
`.relaxed` and `strong` with one scope, `.volatile` and `.weak` without; no cache operator but with
`.weak`; none outside global or shared memory or generic addressing. The access is the plain one:
every access is sequentially consistent here (the PTX model gives a program whose conflicting
accesses are ordered no other behavior), and the race check takes it as a plain one (stricter than
taking a strong access as strong). -/
def memOrder (m : String) (mods : List String) (strong : String) (sp : Space) : Except String (List String) := do
  let orders := ["weak", "volatile", "relaxed", strong]
  let scopes := ["cta", "cluster", "gpu", "sys"]
  let rest := mods.filter (· ∉ orders ++ scopes)
  let (os, ss) := (mods.filter (· ∈ orders), mods.filter (· ∈ scopes))
  let cache := rest.any (· ∈ cacheOps)
  let ok : Bool := match os with
    | [] | ["weak"] => ss.isEmpty
    | ["volatile"] => ss.isEmpty && !cache && sp != .param
    | [_] => ss.length == 1 && !cache && sp != .param
    | _ => false
  if ok then pure rest else throw s!"{m}: unsupported memory-order qualifiers"

/-- The scope of instruction `m` where it is a strong memory operation (the memory consistency model's
strong operations): a load or store `.relaxed`, `.acquire` or `.release` with its scope, a `.volatile`
one as `.relaxed.sys` (§9.7.10.8, §9.7.10.11); an `atom` or a `red`, `.relaxed` by default, with its
scope, `.gpu` where none is given (§9.7.15.5, §9.7.15.6). None for a weak access (`.weak`, or no
qualifier) and any other instruction. -/
def memStrength (m : String) : Option String :=
  let parts := m.splitOn "."
  let scope := parts.find? (· ∈ ["cta", "cluster", "gpu", "sys"])
  match parts.head? with
  | some "ld" | some "st" =>
    if parts.contains "volatile" then some "sys"
    else if parts.any (· ∈ ["relaxed", "acquire", "release"]) then scope
    else none
  | some "atom" | some "red" => some (scope.getD "gpu")
  | _ => none

/-- `atom{.sem}{.scope}{.ss}.op{.L2::cache_hint}{.vN}.t d|_, [a], b{, c}{, policy}` and
`red{.sem}{.scope}{.ss}.op…{.vN}.t [a], b{, policy}` (§9.7.15.5, §9.7.15.6): the integer operations of
Table 41, `add` of `f32` (`.noftz` or not) and `f64`, `add.noftz` of `f16` and `bf16`; vectors
`{d…}`, `{b…}` of an `add` outside shared memory, `.v2`, `.v4` of `f32` and `.v2`, `.v4`, `.v8` of
`f16` and `bf16`; any semantics (every access is sequentially consistent here); a scope that includes
every thread reaching the location: any in shared memory, `.gpu` (the default) or `.sys` otherwise.
Not modelled: `f16x2` and `bf16x2`, `min` and `max` of floats, `.b16` and `.b128`, `.cta` and
`.cluster` scopes outside shared memory, `::cluster`. -/
def atomOf (e : Env) (m : String) (isRed : Bool) (mods : List String) (ty : String) (ops : List POp) :
    Except String Instr := do
  let sems := ["relaxed", "acquire", "release", "acq_rel"]
  let scopes := ["cta", "cluster", "gpu", "sys"]
  let vecs := ["v2", "v4", "v8"]
  let opNames : List (String × AtomOp) :=
    [AtomOp.add, .inc, .dec, .min, .max, .and, .or, .xor, .exch, .cas].map fun op => (op.name, op)
  let sp := (mods.findSome? spaceOf).getD .generic
  if sp = .param then throw (nope m)
  let [(name, op)] := opNames.filter (mods.contains ·.1) | throw (nope m)
  let okAtomMods := sems ++ scopes ++ vecs ++ ["L2::cache_hint", "noftz"] ++
    (if isRed && sp == .global && mods.contains "release" then ["async"] else [])
  only m (mods.filter fun x => (spaceOf x).isNone && x != name) okAtomMods
  if (mods.filter (· ∈ sems)).length > 1 || (mods.filter (· ∈ scopes)).length > 1 || (mods.filter (· ∈ vecs)).length > 1 then
    throw (nope m)
  if isRed && (mods.contains "acquire" || mods.contains "acq_rel") then throw (nope m)
  if sp != .shared && (mods.contains "cta" || mods.contains "cluster") then
    throw s!"{m}: a scope short of the grid outside shared memory is not modelled"
  let t : AtomTy ← match ftyOf ty, ityOf ty with
    | some ft, _ => pure (.float ft)
    | none, some it => pure (.int it)
    | none, none => throw (nope m)
  let w := t.width
  let n : Nat := match mods.filter (· ∈ vecs) with
    | ["v2"] => 2 | ["v4"] => 4 | ["v8"] => 8 | _ => 1
  let noftz := mods.contains "noftz"
  let ok : Bool := match op, t with
    | .add, .float ft =>
      let half := noftz && (ft == .f16 || ft == .bf16)
      if n == 1 then ft == .f32 || ft == .f64 || half else sp != .shared && (ft == .f32 && n ≤ 4 || half)
    | op, .int it => n == 1 && !noftz && match op, it.basic with
      | .add, .u | .min, .u | .max, .u | .min, .s | .max, .s => w = .w32 || w = .w64
      | .add, .s | .inc, .u | .dec, .u => w = .w32
      | .and, .b | .or, .b | .xor, .b | .exch, .b | .cas, .b => w = .w32 || w = .w64
      | _, _ => false
    | _, _ => false
  if !ok then throw (nope m)
  -- (a vector's operands `{x…}`, one per element)
  let elems (x : POp) : Except String (List POp) :=
    if n == 1 then pure [x] else match x with
      | .vec xs => if xs.length == n then pure xs else throw (nope m)
      | _ => throw (nope m)
  let (d, rest) ← if isRed then pure ([], ops) else match ops with
    | .sink :: rest => pure ([], rest)
    | d :: rest => pure (← (← elems d).mapM (e.reg (.bits w)), rest)
    | [] => throw (nope m)
  -- (the cache policy, with `.L2::cache_hint`, a hint only)
  let rest := if mods.contains "L2::cache_hint" then rest.dropLast else rest
  match rest, op with
  | [a, b, c], .cas => pure (.atom sp op t d (← e.addr sp.addrTy a) [← e.opnd (.bits w) b] (some (← e.opnd (.bits w) c)))
  | [a, b], op =>
    if op = .cas then throw (nope m)
    else pure (.atom sp op t d (← e.addr sp.addrTy a) (← (← elems b).mapM (e.opnd (.bits w))) none)
  | _, _ => throw (nope m)

/-- `cp.reduce.async.bulk.global.shared::cta.bulk_group{.L2::cache_hint}.op{.noftz}.t [dst], [src],
size{, policy}` (§9.7.10.28.4.2): the integer operations its table lists for a global destination,
and `add` of `f32` and `f64`; a cache policy a hint only. Not modelled: a shared::cluster destination
(mbarrier completion), 16-bit floats. -/
def bulkReduceOf (e : Env) (m : String) (ms : List String) (ops : List POp) : Except String Instr := do
  let hint := ms.contains "L2::cache_hint"
  let ["reduce", "async", "bulk", "global", "shared::cta", "bulk_group", opName, ty] :=
    ms.filter (· ∉ ["L2::cache_hint", "noftz"]) | throw (nope m)
  let opNames : List (String × AtomOp) := [AtomOp.add, .inc, .dec, .min, .max, .and, .or, .xor].map fun op => (op.name, op)
  let (some op, some t) := (opNames.lookup opName, ityOf ty) | throw (nope m)
  let w := t.width
  let ok : Bool := match op, t.basic with
    | .add, .u | .min, .u | .max, .u | .min, .s | .max, .s | .add, .f => w = .w32 || w = .w64
    | .add, .s | .inc, .u | .dec, .u => w = .w32
    | .and, .b | .or, .b | .xor, .b => w = .w32 || w = .w64
    | _, _ => false
  if !ok || (ms.contains "noftz" && t.basic != .f) then throw (nope m)
  match ops, hint with
  | [d, s, n], false => pure (.bulkReduce op t (← e.addr B64 d) (← e.addr B32 s) (← e.opnd B32 n))
  | [d, s, n, pol], true =>
    let _ ← e.opnd B64 pol
    pure (.bulkReduce op t (← e.addr B64 d) (← e.addr B32 s) (← e.opnd B32 n))
  | _, _ => throw (nope m)

/-- The float modifiers among `mods`: the rounding mode, `.ftz`, `.sat`, `.approx`, `.full`. -/
def fmodsOf (mods : List String) : FMods :=
  { rnd := mods.findSome? fun
      | "rn" => some .rn | "rz" => some .rz | "rm" => some .rm | "rp" => some .rp | _ => none
    ftz := mods.contains "ftz", sat := mods.contains "sat", approx := mods.contains "approx"
    full := mods.contains "full" }

/-- fp16/bf16 results round to nearest; a directed rounding mode is not modelled. -/
def nearest (m : String) (t : FTy) (ms : List String) : Except String Unit :=
  if !t.ideal && ms.any (· ∈ ["rz", "rm", "rp"]) then throw s!"{m}: directed rounding on fp16/bf16"
  else pure ()

/-- Tensor coordinates `{x, …}` of an `Nd` copy. -/
def coordsOf (m nd : String) (cs : List POp) (gather4 : Bool := false) : Except String (List POp) := do
  let es := match cs with
    | [.vec es] => es
    | cs => cs
  if gather4 then
    if nd != "2d" || es.length != 5 then throw s!"{m}: tile::gather4 expects 2d with 5 coordinates"
  else if nd != s!"{es.length}d" then throw s!"{m}: expected {nd} coordinates"
  pure es

/-- The register width of an `ld`/`st`/`cvt` operand of a `t`-wide type: the register's own, which
may be wider for an integer type (`wide`); `t` for an immediate. -/
def opWidth (e : Env) (m : String) (t : Width) (wide : Bool) : POp → Except String Width
  | .name n => match e.reg? n with
    | some (.bits w, _) =>
      if w = t then pure w
      else if w.bits < t.bits then throw s!"{m}: register narrower than the type"
      else if wide then pure w
      else throw s!"{m}: a float type needs a register of its width"
    | _ => pure t
  | _ => pure t

/-- The register width of a vector of `ld`/`st` operands, one for all. -/
def vecWidth (e : Env) (m : String) (t : Width) (es : List POp) : Except String Width := do
  let regs := es.filter fun | .name n => (e.reg? n).isSome | _ => false
  match ← regs.mapM (opWidth e m t true) with
  | [] => pure t
  | w :: ws => if ws.all (· = w) then pure w else throw s!"{m}: registers of different widths"

/-- A CTA barrier `op.ms ops` (`bar` or `barrier`). `bar.*` is `barrier.*.aligned`; `.cta` changes
nothing; `barrier.*` without `.aligned` is read as aligned (stricter: a warp that does not reach it
together is UB). -/
def barrier (e : Env) (m op : String) (ms : List String) (ops : List POp) : Except String Instr := do
  let ms := ms.filter (· != "cta")
  let form := if op == "bar" then ms else ms.filter (· != "aligned")
  let sync ← match form with
    | ["sync"] => pure true
    | ["arrive"] => pure false
    | _ => throw (nope m)
  match ops with
  | [a] => if sync then pure (.bar true (← e.opnd B32 a) none) else throw s!"{m}: needs a thread count"
  | [a, b] => pure (.bar sync (← e.opnd B32 a) (some (← e.opnd B32 b)))
  | _ => throw (nope m)

def wgElemOf : String → Option WgElem
  | "f16" => some .f16 | "bf16" => some .bf16 | "tf32" => some .tf32 | "e4m3" => some .e4m3
  | "e5m2" => some .e5m2 | "s8" => some .s8 | "u8" => some .u8
  | _ => none

/-- `wgmma.mma_async.sync.aligned.m64nNkK.dtype.atype.btype {d…}, a-desc|{a…}, b-desc, scale-d{, imm…}`
with the shapes, types and immediates the ISA lists (A in four registers: no imm-trans-a). Not
modelled: f16 accumulators, `.satfinite`, the sparse and single-bit variants. -/
def wgmmaOf (e : Env) (m : String) (ms : List String) (ops : List POp) : Except String Instr := do
  let ["mma_async", "sync", "aligned", shape, dt, aty, bty] := ms | throw (nope m)
  let (some a, some b) := (wgElemOf aty, wgElemOf bty) | throw (nope m)
  let ints := [WgElem.s8, .u8]
  let fp8 := [WgElem.e4m3, .e5m2]
  let int := ints.contains a
  if !(a == b && !(ints ++ fp8).contains a || fp8.contains a && fp8.contains b || int && ints.contains b) then
    throw (nope m)
  let d ← match dt, int with
    | "f32", false => pure WgAcc.f32
    | "s32", true => pure .s32
    | _, _ => throw (nope m)
  let K := match a with | .f16 | .bf16 => 16 | .tf32 => 8 | _ => 32
  let some (n, k) := (if shape.startsWith "m64n" then
      match ((shape.drop 4).toString).splitOn "k" with
      | [n, k] => (n.toNat?).bind fun n => (k.toNat?).map (n, ·)
      | _ => none
    else none) | throw (nope m)
  if !(k = K && n % 8 = 0 && 8 ≤ n && n ≤ 256 && (!int || n ≤ 24 || n % 16 = 0)) then throw (nope m)
  let .vec ds :: aop :: bop :: sc :: imms := ops | throw (nope m)
  if ds.length ≠ n / 2 then throw s!"{m}: expected {n / 2} accumulators"
  let aOperand ← match aop with
    | .vec rs => do
      if rs.length ≠ 4 then throw s!"{m}: A in registers is four registers"
      pure (WgA.regs (← rs.mapM (e.reg B32)))
    | aop => pure (WgA.desc (← e.opnd B64 aop))
  let inRegs := aop matches .vec _
  let neg : POp → Except String Bool
    | .imm 1 => pure false
    | .imm (-1) => pure true
    | _ => throw s!"{m}: imm-scale is 1 or -1"
  let trans : POp → Except String Bool
    | .imm 0 => pure false
    | .imm 1 => pure true
    | _ => throw s!"{m}: imm-trans is 0 or 1"
  let (negA, negB, transA, transB) ← match a, imms, inRegs with
    | .f16, [sa, sb, ta, tb], false | .bf16, [sa, sb, ta, tb], false => pure (← neg sa, ← neg sb, ← trans ta, ← trans tb)
    | .f16, [sa, sb, tb], true | .bf16, [sa, sb, tb], true => pure (← neg sa, ← neg sb, false, ← trans tb)
    | .tf32, [sa, sb], _ | .e4m3, [sa, sb], _ | .e5m2, [sa, sb], _ => pure (← neg sa, ← neg sb, false, false)
    | .s8, [], _ | .u8, [], _ => pure (false, false, false, false)
    | _, _, _ => throw (nope m)
  pure (.wgmma ⟨n, k⟩ ⟨d, a, b⟩ (← ds.mapM (e.reg B32)) aOperand (← e.opnd B64 bop) (← e.opnd .pred sc)
    negA negB transA transB)

/-- `tcgen05` with `cta_group::1` or `cta_group::2`: alloc, dealloc, relinquish_alloc_permit, mma of
kinds tf32 and f16 (`.collector::a::discard`, the default, allowed), commit to an mbarrier (with
`cta_group::2` also `.multicast::cluster` with a CTA mask), ld and st of shapes `32x32b`, `16x32bx2`,
`16x64b`, `16x128b` and `16x256b` (`.num` repetitions of 1, 1, 1, 2 and 4 registers, Table 59),
wait, fence, block-scaled MMAs of kind `mxf8f6f4` (`.block_scale`, the default scale vector), `.ws` MMAs of kinds
tf32 and f16 (`cta_group::1`, no column mask or its descriptor 0), `cp` of shapes `128x256b`, `128x128b`,
`64x128b.warpx2::02_13` and `32x128b.warpx4`. Not modelled: sparse MMAs, other kinds, other collector usages, other
`cp` shapes and decompression, `shift`, `ld.red`, packing. -/
def tcgen05Of (e : Env) (m : String) (ms : List String) (ops : List POp) : Except String Instr := do
  -- the CTA group (`pair`: `cta_group::2`), and the default collector usage of A dropped
  let pair := ms.contains "cta_group::2"
  -- (`.ws`: weight-stationary, `cta_group::1` only)
  let ws := ms.take 2 == ["mma", "ws"]
  if ws && pair then throw (nope m)
  let ms := (ms.filter (· != "collector::a::discard")).map fun x => if x == "cta_group::2" then "cta_group::1" else x
  let ms := if ws then ms.erase "ws" else ms
  -- the shape and its registers: `.num` repetitions of the shape's (Table 59: at most 128 in all)
  let shapeNum (sh num : String) : Except String (TcShape × Nat) := do
    let (shape, per) ← match sh with
      | "32x32b" => pure (TcShape.s32x32b, 1)
      | "16x32bx2" => pure (.s16x32bx2, 1)
      | "16x64b" => pure (.s16x64b, 1)
      | "16x128b" => pure (.s16x128b, 2)
      | "16x256b" => pure (.s16x256b, 4)
      | _ => throw (nope m)
    let some n := (if num.startsWith "x" then (num.drop 1).toString.toNat? else none) | throw (nope m)
    if n ∉ [1, 2, 4, 8, 16, 32, 64, 128] || n * per > 128 then throw (nope m)
    pure (shape, n * per)
  let regs (n : Nat) : POp → Except String (List (Reg B32))
    | .vec rs => if rs.length = n then rs.mapM (e.reg B32) else throw s!"{m}: expected {n} registers"
    | _ => throw (nope m)
  match ms, ops with
  | ["alloc", "cta_group::1", "sync", "aligned", "shared::cta", "b32"], [d, n] =>
    pure (.tcAlloc pair (← e.addr B32 d) (← e.opnd B32 n))
  | ["dealloc", "cta_group::1", "sync", "aligned", "b32"], [a, n] => pure (.tcDealloc pair (← e.opnd B32 a) (← e.opnd B32 n))
  | ["relinquish_alloc_permit", "cta_group::1", "sync", "aligned"], [] => pure (.tcRelinquish pair)
  | ["mma", "cta_group::1", kind], [d, a, b, idesc, en] =>
    let k ← match kind with
      | "kind::tf32" => pure TcKind.tf32
      | "kind::f16" => pure .f16
      | _ => throw (nope m)
    let a ← match a with
      | .mem .. => TcA.tmem <$> e.addr B32 a
      | _ => TcA.desc <$> e.opnd B64 a
    pure (.tcMma pair k (← e.addr B32 d) a (← e.opnd B64 b) (← e.opnd B32 idesc) (← e.opnd .pred en) [] none ws)
  -- `.ws` with a zero-column mask descriptor of 0 (§9.7.18.4.3: its Non-Zero Mask bit 0, an all-0 mask, every
  -- column of B used; no column shift): the form without it
  | ["mma", "cta_group::1", kind], [d, a, b, idesc, en, .imm 0] =>
    if !ws then throw (nope m)
    let k ← match kind with
      | "kind::tf32" => pure TcKind.tf32
      | "kind::f16" => pure .f16
      | _ => throw (nope m)
    let a ← match a with
      | .mem .. => TcA.tmem <$> e.addr B32 a
      | _ => TcA.desc <$> e.opnd B64 a
    pure (.tcMma pair k (← e.addr B32 d) a (← e.opnd B64 b) (← e.opnd B32 idesc) (← e.opnd .pred en) [] none ws)
  -- block-scaled: the scale factors of A and B in tensor memory (UE8M0, the kind's default `scale_vec::1X`)
  | ["mma", "cta_group::1", "kind::mxf8f6f4", "block_scale"], [d, a, b, idesc, sa, sb, en] =>
    if ws then throw (nope m)
    pure (.tcMma pair .mxf8f6f4 (← e.addr B32 d) (TcA.desc (← e.opnd B64 a)) (← e.opnd B64 b) (← e.opnd B32 idesc)
      (← e.opnd .pred en) [] (some (← e.addr B32 sa, ← e.addr B32 sb)) false)
  -- with the disable-output-lane mask: 4 registers (128 lanes; 8, 256 lanes, with `cta_group::2`)
  | ["mma", "cta_group::1", kind], [d, a, b, idesc, .vec dis, en] =>
    let k ← match kind with
      | "kind::tf32" => pure TcKind.tf32
      | "kind::f16" => pure .f16
      | _ => throw (nope m)
    if ws then throw (nope m)
    if dis.length ≠ (if pair then 8 else 4) then throw s!"{m}: expected {if pair then 8 else 4} disable-output-lane registers"
    let a ← match a with
      | .mem .. => TcA.tmem <$> e.addr B32 a
      | _ => TcA.desc <$> e.opnd B64 a
    pure (.tcMma pair k (← e.addr B32 d) a (← e.opnd B64 b) (← e.opnd B32 idesc) (← e.opnd .pred en) (← dis.mapM (e.opnd B32))
      none false)
  -- tcgen05.cp (no decompression)
  | ["cp", "cta_group::1", sh], [a, d] | ["cp", "cta_group::1", sh, "warpx2::02_13"], [a, d]
  | ["cp", "cta_group::1", sh, "warpx4"], [a, d] =>
    let shape ← match sh, ms.contains "warpx2::02_13", ms.contains "warpx4" with
      | "128x256b", false, false => pure TcCpShape.s128x256b
      | "128x128b", false, false => pure .s128x128b
      | "64x128b", true, false => pure .s64x128bWarpx2_02_13
      | "32x128b", false, true => pure .s32x128bWarpx4
      | _, _, _ => throw (nope m)
    pure (.tcCp pair shape (← e.addr B32 a) (← e.opnd B64 d))
  | ["commit", "cta_group::1", "mbarrier::arrive::one", "b64"], [a]
  | ["commit", "cta_group::1", "mbarrier::arrive::one", "shared::cluster", "b64"], [a] => pure (.tcCommit pair (← e.addr B32 a) none)
  | ["commit", "cta_group::1", "mbarrier::arrive::one", "shared::cluster", "multicast::cluster", "b64"], [a, k] =>
    pure (.tcCommit pair (← e.addr B32 a) (some (← e.opnd (.bits .w16) k)))
  -- orders the thread's tcgen05 operations with its synchronizations: the model's order already
  | ["fence::before_thread_sync"], [] | ["fence::after_thread_sync"], [] => pure (.noEffect "tcgen05.fence")
  | ["ld", "sync", "aligned", sh, num, "b32"], d :: a :: rest =>
    let (shape, n) ← shapeNum sh num
    let split ← match shape, rest with
      | .s16x32bx2, [.imm k] => pure k.toNat
      | .s16x32bx2, _ => throw (nope m)
      | _, [] => pure 0
      | _, _ => throw (nope m)
    pure (.tcLd shape (← regs n d) (← e.addr B32 a) split)
  | ["st", "sync", "aligned", sh, num, "b32"], a :: rest =>
    let (shape, n) ← shapeNum sh num
    let (split, s) ← match shape, rest with
      | .s16x32bx2, [.imm k, s] => pure (k.toNat, s)
      | .s16x32bx2, _ => throw (nope m)
      | _, [s] => pure (0, s)
      | _, _ => throw (nope m)
    pure (.tcSt shape (← e.addr B32 a) split (← regs n s))
  | ["wait::ld", "sync", "aligned"], [] => pure (.tcWait true)
  | ["wait::st", "sync", "aligned"], [] => pure (.tcWait false)
  | _, _ => throw (nope m)

/-- `cp.async.bulk.global.shared::cta.bulk_group{.L2::cache_hint} [dst], [src], size{, policy}`
(§9.7.10.28.4.1): a cache policy a hint only, its operand read and dropped. Not modelled: `.cp_mask`,
the `.b128` form with a scope. -/
def bulkStoreOf (e : Env) (m : String) (ms : List String) (ops : List POp) : Except String Instr := do
  let hint := ms.contains "L2::cache_hint"
  if ms.filter (· != "L2::cache_hint") != ["async", "bulk", "global", "shared::cta", "bulk_group"] then throw (nope m)
  match ops, hint with
  | [d, s, n], false => pure (.bulkStore (← e.addr B64 d) (← e.addr B32 s) (← e.opnd B32 n))
  | [d, s, n, p], true =>
    let _ ← e.opnd B64 p
    pure (.bulkStore (← e.addr B64 d) (← e.addr B32 s) (← e.opnd B32 n))
  | _, _ => throw (nope m)

/-- `clusterlaunchcontrol` (§9.7.15.18–19): `try_cancel.async.shared::cta.mbarrier::complete_tx::bytes`
(with `.multicast::cluster::all`) of a `.b128` response; `query_cancel.is_canceled.pred.b128` and
`query_cancel.get_first_ctaid::{x,y,z}.b32.b128`. Not modelled: generic addresses (no `.shared::cta`),
`get_first_ctaid.v4`. -/
def clcOf (e : Env) (m : String) (ms : List String) (ops : List POp) : Except String Instr := do
  match ms, ops with
  | ["try_cancel", "async", "shared::cta", "mbarrier::complete_tx::bytes", "b128"], [a, b] =>
    pure (.clcTryCancel (← e.addr B32 a) (← e.addr B32 b) false)
  | ["try_cancel", "async", "shared::cta", "mbarrier::complete_tx::bytes", "multicast::cluster::all", "b128"], [a, b] =>
    pure (.clcTryCancel (← e.addr B32 a) (← e.addr B32 b) true)
  | ["query_cancel", "is_canceled", "pred", "b128"], [p, h] =>
    pure (.clcIsCanceled (← e.reg .pred p) (← e.opnd (.bits .w128) h))
  | ["query_cancel", q, "b32", "b128"], [d, h] =>
    let dim ← match q with
      | "get_first_ctaid::x" => pure 0
      | "get_first_ctaid::y" => pure 1
      | "get_first_ctaid::z" => pure 2
      | _ => throw (nope m)
    pure (.clcFirstCtaid dim (← e.reg B32 d) (← e.opnd (.bits .w128) h))
  | _, _ => throw (nope m)

/-- `cp.async.bulk.tensor.Nd.shared::cluster.global{.tile}.mbarrier::complete_tx::bytes.multicast::cluster{.cta_group::N}
{.L2::cache_hint} [dst], [tmap, {x…}], [mbar], ctaMask{, policy}` (§9.7.9.25.5.1): a TMA load to each CTA of the
16-bit `ctaMask` (the `::16b` default; `::32b` not modelled). -/
def tmaMulticastOf (e : Env) (m : String) (ms : List String) (d t : POp) (cs : List POp) (b k : POp) : Except String Instr := do
  let gather4 := ms.contains "tile::gather4"
  if gather4 && ms.contains "tile" then throw (nope m)
  match ms.filter (· ∉ ["tile", "tile::gather4", "L2::cache_hint", "cta_group::1", "cta_group::2", "multicast::cluster"]) with
  | ["async", "bulk", "tensor", nd, "shared::cluster", "global", "mbarrier::complete_tx::bytes"] =>
    let xs ← coordsOf m nd cs gather4
    pure (.tmaLoad (← e.addr B32 d) (← e.opnd B64 t) (← xs.mapM (e.opnd B32)) (← e.addr B32 b) (ms.contains "cta_group::2")
      (some (← e.opnd (.bits .w16) k)) gather4)
  | _ => throw (nope m)

/-- The instruction `m` (mnemonic with modifiers) with operands `ops`. -/
def build (e : Env) (m : String) (ops : List POp) : Except String Instr := do
  let parts := m.splitOn "."
  let op := parts.headD ""
  let ms := parts.drop 1
  let ty := ms.getLastD ""
  let mods := ms.dropLast
  if op == "cp" && ms.take 3 == ["reduce", "async", "bulk"] && !ms.contains "tensor" then return ← bulkReduceOf e m ms ops
  if op == "cp" && ms.take 3 == ["async", "bulk", "global"] then return ← bulkStoreOf e m ms ops
  match op, ops with
  -- integer arithmetic with the carry flag in (and, with .cc, out)
  | "addc", [d, a, b] | "subc", [d, a, b] =>
    let some t := ityOf ty | throw (nope m)
    if !(t.basic ∈ [.u, .s] && (t.width = .w32 || t.width = .w64)) then throw (nope m)
    only m mods ["cc"]
    pure (.addc (op == "subc") true (mods.contains "cc") t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a)
      (← e.opnd (.bits t.width) b))
  -- memory
  -- without a state space, a generic address (`Launch.spaceAt`)
  | "ld", [d, a] | "ld", [d, a, _] =>
    let hasHint := mods.contains "L2::cache_hint"
    if ops.length != (if hasHint then 3 else 2) then throw (nope m)
    if let [_, _, pol] := ops then let _ ← e.opnd B64 pol
    let sp := (mods.findSome? spaceOf).getD Space.generic
    let rest ← memOrder m (mods.filter fun x => (spaceOf x).isNone) "acquire" sp
    only m (rest.filter (· ∉ ["v2", "v4"])) (cacheOps ++ ldCacheHints)
    let some t := ityOf ty | throw (nope m)
    match mods.filter (· ∈ ["v2", "v4"]), d with
    | [], _ =>
      let w ← opWidth e m t.width true d
      pure (.ld sp t w (← e.reg (.bits w) d) (← e.addr sp.addrTy a))
    | [v], .vec es =>
      if es.length != (if v == "v2" then 2 else 4) then throw (nope m)
      let w ← vecWidth e m t.width es
      pure (.ldv sp t w (← es.mapM (e.reg (.bits w))) (← e.addr sp.addrTy a))
    | _, _ => throw (nope m)
  | "st", [a, s] =>
    let sp := (mods.findSome? spaceOf).getD Space.generic
    if sp = .param then throw (nope m)
    let rest ← memOrder m (mods.filter fun x => (spaceOf x).isNone) "release" sp
    only m (rest.filter (· ∉ ["v2", "v4"])) cacheOps
    let some t := ityOf ty | throw (nope m)
    match mods.filter (· ∈ ["v2", "v4"]), s with
    | [], _ =>
      let w ← opWidth e m t.width true s
      pure (.st sp t w (← e.addr sp.addrTy a) (← e.opnd (.bits w) s))
    | [v], .vec es =>
      if es.length != (if v == "v2" then 2 else 4) then throw (nope m)
      let w ← vecWidth e m t.width es
      pure (.stv sp t w (← e.addr sp.addrTy a) (← es.mapM (e.opnd (.bits w))))
    | _, _ => throw (nope m)
  -- st.bulk: its `initval` 0, the only one the ISA allows (§9.7.10.14); a shared address (generic
  -- addressing, without `.shared::cta`, not supported yet); `size` of its register's width (64 bits immediate)
  | "st", [a, n, .imm iv] =>
    if ms.filter (· != "weak") != ["bulk", "shared::cta"] then throw (nope m)
    if iv != 0 then throw s!"{m}: initval {iv}, which the ISA allows only 0"
    let w : Width := match n with
      | .name r => match e.reg? r with | some (.bits .w32, _) => .w32 | _ => .w64
      | _ => .w64
    pure (.stBulk (← e.addr B32 a) w (← e.opnd (.bits w) n))
  | "atom", _ => atomOf e m false mods ty ops
  | "red", _ => atomOf e m true mods ty ops
  | "mapa", [d, a, r] =>
    if ms == ["shared::cluster", "u32"] then pure (.mapa (← e.reg B32 d) (← e.opnd B32 a) (← e.opnd B32 r))
    else throw (nope m)
  | "cvta", [d, s] =>
    if ms == ["to", "global", "u64"] then pure (.cvtaToGlobal (← e.reg B64 d) (← e.opnd B64 s))
    else if ms == ["param", "u64"] then pure (.cvtaParam (← e.reg B64 d) (← e.opnd B64 s))
    else if ms == ["shared", "u64"] || ms == ["shared::cta", "u64"] then pure (.cvtaShared (← e.reg B64 d) (← e.opnd B64 s))
    -- `.shared::cluster`: a generic address in the CTA's own window gives its offset, the cluster's
    -- address of it (`Launch.sharedCell`); the generic window of other CTAs is not modelled
    else if ms == ["to", "shared", "u64"] || ms == ["to", "shared::cta", "u64"] || ms == ["to", "shared::cluster", "u64"] then
      pure (.cvtaToShared (← e.reg B64 d) (← e.opnd B64 s))
    else throw (nope m)
  | "fence", [] =>
    if ms == ["proxy", "async"] then pure (.fenceProxyAsync none)
    else if ms == ["proxy", "async", "global"] then pure (.fenceProxyAsync (some .global))
    else if ms == ["proxy", "async", "shared::cta"] || ms == ["proxy", "async", "shared::cluster"] then
      pure (.fenceProxyAsync (some .shared))
    -- releases the thread's mbarrier inits to the cluster, for a later synchronization: within the
    -- CTA, that synchronization orders them already (an init happens before every other operation
    -- on its object, as the model requires)
    else if ms == ["mbarrier_init", "release", "cluster"] then pure (.noEffect "fence.mbarrier_init")
    -- a thread fence (§9.7.13.4): no effect, every access being sequentially consistent here (the
    -- race check orders no accesses by fences: stricter)
    else if (match ms with
        | [scope] => ["cta", "cluster", "gpu", "sys"].contains scope
        | [sem, scope] => ["sc", "acq_rel", "acquire", "release"].contains sem && ["cta", "cluster", "gpu", "sys"].contains scope
        | _ => false) then pure (.noEffect "fence")
    else throw (nope m)
  -- synchronization and async copies
  -- CTA barriers, and `bar.warp.sync`
  | "bar", [mk] =>
    if ms == ["warp", "sync"] then pure (.warpSync (← e.opnd B32 mk)) else barrier e m "bar" ms ops
  -- the cluster's barrier: `.aligned` or not read as aligned (stricter, as for `barrier`)
  | "barrier", [] =>
    match ms.filter (· != "aligned") with
    | ["cluster", "arrive"] | ["cluster", "arrive", "release"] => pure (.clusterArrive false)
    | ["cluster", "arrive", "relaxed"] => pure (.clusterArrive true)
    | ["cluster", "wait"] | ["cluster", "wait", "acquire"] => pure .clusterWait
    | _ => barrier e m op ms ops
  | "bar", _ | "barrier", _ => barrier e m op ms ops
  | "mbarrier", _ =>
    let shared (s : String) : Bool := s == "shared" || s == "shared::cta"
    -- an arrive releases and a wait acquires by default, as the model assumes; a relaxed one orders
    -- no memory (an expect_tx is always relaxed)
    if ms.contains "relaxed" && ms.head? != some "expect_tx" then
      throw s!"{m}: a relaxed mbarrier operation orders no memory (not supported yet)"
    match ms.filter (· ∉ ["release", "acquire", "relaxed", "cta", "cluster"]), ops with
    | ["init", s, "b64"], [a, c] =>
      if shared s then pure (.mbarInit (← e.addr B32 a) (← e.opnd B32 c)) else throw (nope m)
    -- on a `shared::cluster` address (no state): the CTA's own mbarrier, its cluster one CTA
    | ["arrive", "expect_tx", s, "b64"], [st, a, tx] =>
      if shared s || s == "shared::cluster" && st matches .sink then
        pure (.mbarArrive (← e.regOrSink B64 st) (← e.addr B32 a) (.imm 1) (some (← e.opnd B32 tx)))
      else throw (nope m)
    | ["arrive", s, "b64"], st :: a :: c =>
      if !(shared s || s == "shared::cluster" && st matches .sink) || c.length > 1 then throw (nope m)
      let cnt ← match c with
        | [c] => e.opnd B32 c
        | _ => pure (.imm 1)
      pure (.mbarArrive (← e.regOrSink B64 st) (← e.addr B32 a) cnt none)
    | ["expect_tx", s, "b64"], [a, tx] =>
      if shared s then pure (.mbarExpectTx (← e.addr B32 a) (← e.opnd B32 tx)) else throw (nope m)
    | ["inval", s, "b64"], [a] =>
      if shared s then pure (.mbarInval (← e.addr B32 a)) else throw (nope m)
    -- try_wait's time hint only bounds how long the thread may be suspended
    | [w, "parity", s, "b64"], p :: a :: par :: hint =>
      if !shared s || !(w == "try_wait" && hint.length ≤ 1 || w == "test_wait" && hint.isEmpty) then throw (nope m)
      let _ ← hint.mapM (e.opnd B32)
      pure (.mbarTryWaitParity (← e.reg .pred p) (← e.addr B32 a) (← e.opnd B32 par))
    | _, _ => throw (nope m)
  -- a TMA load with `.multicast::cluster`: its 16-bit `ctaMask` after the mbarrier, then (with an L2 cache hint)
  -- the policy, read and dropped
  | "cp", [d, .coords t cs, b, k, pol] =>
    if !(ms.contains "multicast::cluster" && ms.contains "L2::cache_hint") then throw (nope m)
    let _ ← e.opnd B64 pol
    tmaMulticastOf e m ms d t cs b k
  -- an L2 cache hint changes no value: its operand is read and dropped
  | "cp", [d, .coords t cs, b, pol] =>
    if ms.contains "multicast::cluster" && !ms.contains "L2::cache_hint" then return ← tmaMulticastOf e m ms d t cs b pol
    if !ms.contains "L2::cache_hint" then throw (nope m)
    let _ ← e.opnd B64 pol
    let gather4 := ms.contains "tile::gather4"
    if gather4 && ms.contains "tile" then throw (nope m)
    match ms.filter (· ∉ ["tile", "tile::gather4", "L2::cache_hint", "cta_group::1", "cta_group::2"]) with
    | ["async", "bulk", "tensor", nd, dsp, "global", "mbarrier::complete_tx::bytes"] =>
      if dsp != "shared::cluster" && dsp != "shared::cta" then throw (nope m)
      let xs ← coordsOf m nd cs gather4
      pure (.tmaLoad (← e.addr B32 d) (← e.opnd B64 t) (← xs.mapM (e.opnd B32)) (← e.addr B32 b) (ms.contains "cta_group::2") none gather4)
    | _ => throw (nope m)
  -- a TMA prefetch to L2 changes no state modelled
  | "cp", [.coords t cs] =>
    match ms.filter (· != "tile") with
    | ["async", "bulk", "prefetch", "tensor", nd, "L2", "global"] =>
      let _ ← e.opnd B64 t
      let _ ← (← coordsOf m nd cs).mapM (e.opnd B32)
      pure (.noEffect "cp.async.bulk.prefetch.tensor")
    | _ => throw (nope m)
  | "cp", [d, .coords t cs, b] =>
    let gather4 := ms.contains "tile::gather4"
    if gather4 && ms.contains "tile" then throw (nope m)
    match ms.filter (· ∉ ["tile", "tile::gather4", "cta_group::1", "cta_group::2"]) with
    | ["async", "bulk", "tensor", nd, dsp, "global", "mbarrier::complete_tx::bytes"] =>
      if dsp != "shared::cluster" && dsp != "shared::cta" then throw (nope m)
      let xs ← coordsOf m nd cs gather4
      pure (.tmaLoad (← e.addr B32 d) (← e.opnd B64 t) (← xs.mapM (e.opnd B32)) (← e.addr B32 b) (ms.contains "cta_group::2") none gather4)
    | _ => throw (nope m)
  | "cp", [.coords t cs, s, pol] =>
    if !ms.contains "L2::cache_hint" then throw (nope m)
    let _ ← e.opnd B64 pol
    match ms.filter (· ∉ ["tile", "L2::cache_hint"]) with
    | ["async", "bulk", "tensor", nd, "global", "shared::cta", "bulk_group"] =>
      let xs ← coordsOf m nd cs
      pure (.tmaStore (← e.opnd B64 t) (← xs.mapM (e.opnd B32)) (← e.addr B32 s) false)
    | _ => throw (nope m)
  | "cp", [.coords t cs, s] =>
    match ms.filter (· != "tile") with
    | ["async", "bulk", "tensor", nd, "global", "shared::cta", "bulk_group"] =>
      let xs ← coordsOf m nd cs
      pure (.tmaStore (← e.opnd B64 t) (← xs.mapM (e.opnd B32)) (← e.addr B32 s) false)
    | ["reduce", "async", "bulk", "tensor", nd, "global", "shared::cta", "add", "bulk_group"] =>
      let xs ← coordsOf m nd cs
      pure (.tmaStore (← e.opnd B64 t) (← xs.mapM (e.opnd B32)) (← e.addr B32 s) true)
    | _ => throw (nope m)
  | "cp", [] =>
    if ms == ["async", "bulk", "commit_group"] then pure .bulkCommit
    else if ms == ["async", "commit_group"] then pure .cpAsyncCommit
    else if ms == ["async", "wait_all"] then pure .cpAsyncWaitAll
    else throw (nope m)
  | "cp", [.imm n] =>
    if ms == ["async", "bulk", "wait_group"] || ms == ["async", "bulk", "wait_group", "read"] then
      pure (.bulkWait n.toNat)
    else if ms == ["async", "wait_group"] then pure (.cpAsyncWait n.toNat)
    else throw (nope m)
  -- cp.async (Ampere): ca or cg, into shared from global; cache and prefetch hints do not matter
  | "cp", d :: s :: .imm n :: ss =>
    match ms.filter fun x => !(x.startsWith "L2::" || x.startsWith "L1::") with
    | ["async", ca, sp, "global"] =>
      if !(ca == "ca" || ca == "cg" && n == 16) || !(sp == "shared" || sp == "shared::cta") || ss.length > 1 then
        throw (nope m)
      let srcSize ← ss.mapM (e.opnd B32)
      pure (.cpAsync (← e.addr B32 d) (← e.addr B64 s) n.toNat srcSize.head?)
    | ["async", "bulk", "shared::cluster", "global", "mbarrier::complete_tx::bytes"]
    | ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] =>
      let [b] := ss | throw (nope m)
      pure (.cpAsyncBulk (← e.addr B32 d) (← e.addr B64 s) (.imm n) (← e.addr B32 b))
    | _ => throw (nope m)
  | "cp", [d, s, n, b] =>
    if ms == ["async", "bulk", "shared::cluster", "global", "mbarrier::complete_tx::bytes"] ||
        ms == ["async", "bulk", "shared::cta", "global", "mbarrier::complete_tx::bytes"] then
      pure (.cpAsyncBulk (← e.addr B32 d) (← e.addr B64 s) (← e.opnd B32 n) (← e.addr B32 b))
    else if ms == ["async", "bulk", "shared::cluster", "shared::cta", "mbarrier::complete_tx::bytes"] then
      pure (.cpAsyncBulkCluster (← e.addr B32 d) (← e.addr B32 s) (← e.opnd B32 n) (← e.addr B32 b))
    else throw (nope m)
  -- moves
  | "mov", [d, s] =>
    let plain : Except String Instr := do
      only m mods []
      if ty == "pred" then return .mov .pred (← e.reg .pred d) (← e.opnd .pred s)
      let some t := ityOf ty | throw (nope m)
      pure (.mov (.bits t.width) (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) s))
    match d, s with
    | .vec [lo, hi], src => match ms with
      | ["b32"] => pure (.unpack .b32 (← e.regOrSink (.bits .w16) lo) (← e.regOrSink (.bits .w16) hi) (← e.opnd B32 src))
      | ["b64"] => pure (.unpack .b64 (← e.regOrSink B32 lo) (← e.regOrSink B32 hi) (← e.opnd B64 src))
      | ["b128"] => pure (.unpack .b128 (← e.regOrSink B64 lo) (← e.regOrSink B64 hi) (← e.opnd (.bits .w128) src))
      | _ => throw (nope m)
    | dst, .vec [lo, hi] => match ms with
      | ["b32"] => pure (.pack .b32 (← e.reg B32 dst) (← e.opnd (.bits .w16) lo) (← e.opnd (.bits .w16) hi))
      | ["b64"] => pure (.pack .b64 (← e.reg B64 dst) (← e.opnd B32 lo) (← e.opnd B32 hi))
      | ["b128"] => pure (.pack .b128 (← e.reg (.bits .w128) dst) (← e.opnd B64 lo) (← e.opnd B64 hi))
      | _ => throw (nope m)
    | dst, .name n => match sregOf n with
      | some r =>
        if r.width = .w32 && (ms == ["u32"] || ms == ["b32"]) then pure (.movSReg (← e.reg B32 dst) r)
        else if r.width = .w64 && (ms == ["u64"] || ms == ["b64"]) then pure (.movSReg64 (← e.reg B64 dst) r)
        else throw (nope m)
      | none => plain
    | _, _ => plain
  -- comparisons, selects, predicates
  | "setp", [d, a, b] =>
    only m (mods.drop 1) ["ftz"]
    if let some t := ftyOf ty then
      let some (c, u) := fcmpOf (mods.headD "") | throw (nope m)
      let (p, q) := match d with
        | .pipe p q => (p, some q)
        | p => (p, none)
      pure (.fsetp c u (mods.contains "ftz") t (← e.reg .pred p) (← q.mapM (e.reg .pred)) (← e.opnd (.bits t.width) a)
        (← e.opnd (.bits t.width) b))
    else
      let some c := cmpOf (mods.headD "") | throw (nope m)
      let some t := ityOf ty | throw (nope m)
      pure (.setp c t (← e.reg .pred d) (← e.opnd (.bits t.width) a) (← e.opnd (.bits t.width) b))
  | "selp", [d, a, b, c] =>
    only m mods []
    let some t := ityOf ty | throw (nope m)
    pure (.selp t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a) (← e.opnd (.bits t.width) b)
      (← e.opnd .pred c))
  | "and", [d, a, b] | "or", [d, a, b] | "xor", [d, a, b] =>
    only m mods []
    if ty == "pred" then
      let o : PBin := if op == "and" then .and else if op == "or" then .or else .xor
      return .pbin o (← e.reg .pred d) (← e.opnd .pred a) (← e.opnd .pred b)
    let some t := ityOf ty | throw (nope m)
    let o : IBin := if op == "and" then .and else if op == "or" then .or else .xor
    pure (.ibin o t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a) (← e.opnd (.bits t.width) b))
  | "not", [d, a] =>
    only m mods []
    if ty == "pred" then return .pnot (← e.reg .pred d) (← e.opnd .pred a)
    let some t := ityOf ty | throw (nope m)
    pure (.iun .not t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a))
  -- max of three floats (sm_100)
  | "max", [d, a, b, c] =>
    let some t := ftyOf ty | throw (nope m)
    if t != .f32 then throw (nope m)
    only m mods ["ftz", "NaN"]
    pure (.fmax3 (fmodsOf mods) t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a) (← e.opnd (.bits t.width) b)
      (← e.opnd (.bits t.width) c))
  -- arithmetic
  | "add", [d, a, b] | "sub", [d, a, b] | "mul", [d, a, b] | "div", [d, a, b] | "rem", [d, a, b]
  | "min", [d, a, b] | "max", [d, a, b] =>
    if let some t := ftyOf ty then
      let fop : FBin ← match op with
        | "add" => pure .add | "sub" => pure .sub | "mul" => pure .mul | "div" => pure .div
        | "min" => pure (if mods.contains "xorsign" then .minXorAbs else .min)
        | "max" => if mods.contains "xorsign" then throw s!"{m}: max.xorsign.abs is not modelled" else pure .max
        | _ => throw (nope m)
      let ok := match op with
        | "div" => ["approx", "full", "ftz"] ++ frnd
        | "min" | "max" => ["ftz", "NaN", "xorsign", "abs"]
        | _ => frnd ++ ["ftz", "sat"]
      only m mods ok
      if mods.contains "xorsign" != mods.contains "abs" then throw (nope m)
      nearest m t mods
      return .fbin fop (fmodsOf mods) t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a)
        (← e.opnd (.bits t.width) b)
    if (op == "add" || op == "sub") && (ty == "s16x2" || ty == "u16x2") && mods.isEmpty then
      return .addx2 (op == "sub") (← e.reg B32 d) (← e.opnd B32 a) (← e.opnd B32 b)
    let some t := ityOf ty | throw (nope m)
    let ib (o : IBin) : Except String Instr := do
      pure (.ibin o t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a) (← e.opnd (.bits t.width) b))
    let carryOut (sub : Bool) : Except String Instr := do
      if !(t.basic ∈ [.u, .s] && (t.width = .w32 || t.width = .w64)) then throw (nope m)
      pure (.addc sub false true t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a) (← e.opnd (.bits t.width) b))
    match op, mods with
    | "add", [] => ib .add | "sub", [] => ib .sub | "div", [] => ib .div | "rem", [] => ib .rem
    | "add", ["cc"] => carryOut false | "sub", ["cc"] => carryOut true
    | "min", [] => ib .min | "max", [] => ib .max | "max", ["relu"] => ib .maxRelu
    | "mul", ["lo"] => ib .mulLo | "mul", ["hi"] => ib .mulHi
    | "mul", ["wide"] =>
      pure (.mulWide t (← e.reg (.bits t.width.dbl) d) (← e.opnd (.bits t.width) a) (← e.opnd (.bits t.width) b))
    | _, _ => throw (nope m)
  | "neg", [d, a] | "abs", [d, a] =>
    if let some t := ftyOf ty then
      only m mods ["ftz"]
      return .fun1 (if op == "neg" then .neg else .abs) (fmodsOf mods) t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a)
    only m mods []
    let some t := ityOf ty | throw (nope m)
    pure (.iun (if op == "neg" then .neg else .abs) t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a))
  -- mixed precision: `fma.rnd{.ftz}{.sat}.f32.s`, `a` and `b` of `.f16` or `.bf16`
  | "fma", [d, a, b, c] =>
    let some t := ftyOf ty | throw (nope m)
    if let some t' := mods.findSome? ftyOf then
      unless (t == .f16 || t == .bf16) && t' == .f32 do throw (nope m)
      let mods := mods.filter (ftyOf · |>.isNone)
      only m mods (frnd ++ ["ftz", "sat"])
      nearest m t' mods
      return .ffmaMix (fmodsOf mods) t' t (← e.reg (.bits t'.width) d) (← e.opnd (.bits t.width) a)
        (← e.opnd (.bits t.width) b) (← e.opnd (.bits t'.width) c)
    only m mods (frnd ++ ["ftz", "sat"])
    nearest m t mods
    pure (.ffma (fmodsOf mods) t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a)
      (← e.opnd (.bits t.width) b) (← e.opnd (.bits t.width) c))
  | "mad", [d, a, b, c] =>
    let some t := ityOf ty | throw (nope m)
    match mods with
    | ["lo"] => pure (.madLo t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a)
        (← e.opnd (.bits t.width) b) (← e.opnd (.bits t.width) c))
    | ["wide"] => pure (.madWide t (← e.reg (.bits t.width.dbl) d) (← e.opnd (.bits t.width) a)
        (← e.opnd (.bits t.width) b) (← e.opnd (.bits t.width.dbl) c))
    | _ => throw (nope m)
  | "ex2", [d, a] | "lg2", [d, a] | "rcp", [d, a] | "sqrt", [d, a] | "rsqrt", [d, a] | "tanh", [d, a] =>
    let some t := ftyOf ty | throw (nope m)
    only m mods (["approx", "full", "ftz"] ++ frnd)
    nearest m t mods
    let u : FUn := match op with
      | "ex2" => .ex2 | "lg2" => .lg2 | "rcp" => .rcp | "sqrt" => .sqrt | "rsqrt" => .rsqrt | _ => .tanh
    pure (.fun1 u (fmodsOf mods) t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a))
  -- bits
  | "shl", [d, a, n] | "shr", [d, a, n] =>
    only m mods []
    let some t := ityOf ty | throw (nope m)
    let dr ← e.reg (.bits t.width) d
    let ar ← e.opnd (.bits t.width) a
    let nr ← e.opnd B32 n
    pure (if op == "shl" then .shl t dr ar nr else .shr t dr ar nr)
  | "bfe", [d, a, p, l] =>
    only m mods []
    let some t := ityOf ty | throw (nope m)
    pure (.bfe t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a) (← e.opnd B32 p) (← e.opnd B32 l))
  | "popc", [d, a] =>
    only m mods []
    let some t := ityOf ty | throw (nope m)
    pure (.popc t (← e.reg B32 d) (← e.opnd (.bits t.width) a))
  -- conversions
  | "cvt", [d, a] =>
    if let ["rn", "f16x2", src] := ms then
      let f : F8 ← match src with
        | "e4m3x2" => pure .e4m3
        | "e5m2x2" => pure .e5m2
        | _ => throw (nope m)
      return .cvtFromF8x2 f (← e.reg B32 d) (← e.opnd (.bits .w16) a)
    let n := ms.length
    if n < 2 then throw (nope m)
    let some dt := ctyOf (ms.getD (n - 2) "") | throw (nope m)
    let some st := ctyOf ty | throw (nope m)
    let mods := ms.take (n - 2)
    only m mods (frnd ++ ["rzi", "rni", "rmi", "rpi", "ftz", "sat"])
    if let .flt t := dt then nearest m t mods
    let dw ← opWidth e m dt.width dt.isInt d
    let sw ← opWidth e m st.width st.isInt a
    pure (.cvt (mods.findSome? irndOf) (fmodsOf mods) dt st dw sw (← e.reg (.bits dw) d)
      (← e.opnd (.bits sw) a))
  | "cvt", [d, a, b] =>
    match ms with
    | ["rn", "satfinite", f8, "f32"] =>
      let f : F8 ← match f8 with
        | "e4m3x2" => pure .e4m3
        | "e5m2x2" => pure .e5m2
        | _ => throw (nope m)
      pure (.cvtToF8x2 f (← e.reg (.bits .w16) d) (← e.opnd B32 a) (← e.opnd B32 b))
    | ["rn", tS, "f32"] =>
      let some t := ftyOf tS | throw (nope m)
      if !t.packed || t.ideal then throw (nope m)
      pure (.cvtPack t (← e.reg B32 d) (← e.opnd B32 a) (← e.opnd B32 b))
    | _ => throw (nope m)
  -- warp collectives
  | "vote", [d, a, mk] =>
    match ms with
    | ["sync", "ballot", "b32"] => pure (.ballot (← e.reg B32 d) (← e.opnd .pred a) (← e.opnd B32 mk))
    | ["sync", md, "pred"] =>
      let some mode := (match md with
        | "all" => some VoteMode.all | "any" => some .any | "uni" => some .uni | _ => none) | throw (nope m)
      pure (.vote mode (← e.reg .pred d) (← e.opnd .pred a) (← e.opnd B32 mk))
    | _ => throw (nope m)
  | "redux", [d, a, mk] =>
    let some t := ityOf ty | throw (nope m)
    let some op := (match ms.headD "", ms.getD 1 "" with
      | "sync", "add" => some ReduxOp.add | "sync", "min" => some .min | "sync", "max" => some .max
      | "sync", "and" => some .and | "sync", "or" => some .or | "sync", "xor" => some .xor
      | _, _ => none) | throw (nope m)
    let abs := mods.contains "abs"
    only m (mods.drop 2) ["abs", "NaN"]
    let ok := match op, t.basic with
      | .add, .u | .add, .s | .min, .u | .min, .s | .max, .u | .max, .s => !abs
      | .and, .b | .or, .b | .xor, .b => !abs
      | .min, .f | .max, .f => true
      | _, _ => false
    if !ok || t.width != .w32 then throw (nope m)
    pure (.redux op abs t (← e.reg B32 d) (← e.opnd B32 a) (← e.opnd B32 mk))
  | "shfl", [d, a, b, c, mk] =>
    let some mode := (match ms with
      | ["sync", "idx", "b32"] => some ShflMode.idx | ["sync", "bfly", "b32"] => some .bfly
      | ["sync", "up", "b32"] => some .up | ["sync", "down", "b32"] => some .down
      | _ => none) | throw (nope m)
    let (dr, p) := match d with
      | .pipe x y => (x, some y)
      | x => (x, none)
    pure (.shfl mode (← e.reg B32 dr) (← p.mapM (e.reg .pred)) (← e.opnd B32 a) (← e.opnd B32 b)
      (← e.opnd B32 c) (← e.opnd B32 mk))
  | "elect", [.pipe d p, mk] =>
    if ms != ["sync"] then throw (nope m)
    pure (.elect (← e.regOrSink B32 d) (← e.reg .pred p) (← e.opnd B32 mk))
  | "lop3", [d, a, b, c, .imm lut] =>
    if ms != ["b32"] || lut < 0 || 255 < lut then throw (nope m)
    pure (.lop3 (← e.reg B32 d) (← e.opnd B32 a) (← e.opnd B32 b) (← e.opnd B32 c) lut.toNat)
  | "prmt", [d, a, b, c] =>
    if ms != ["b32"] then throw (nope m)
    pure (.prmt (← e.reg B32 d) (← e.opnd B32 a) (← e.opnd B32 b) (← e.opnd B32 c))
  | "shf", [d, a, b, c] =>
    let (left, clamp) ← match ms with
      | ["l", "wrap", "b32"] => pure (true, false) | ["l", "clamp", "b32"] => pure (true, true)
      | ["r", "wrap", "b32"] => pure (false, false) | ["r", "clamp", "b32"] => pure (false, true)
      | _ => throw (nope m)
    pure (.shf left clamp (← e.reg B32 d) (← e.opnd B32 a) (← e.opnd B32 b) (← e.opnd B32 c))
  | "bfi", [d, a, b, p, l] =>
    let some t := ityOf ty | throw (nope m)
    if !(mods.isEmpty && t.basic = .b && (t.width = .w32 || t.width = .w64)) then throw (nope m)
    pure (.bfi t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a) (← e.opnd (.bits t.width) b)
      (← e.opnd B32 p) (← e.opnd B32 l))
  | "brev", [d, a] =>
    let some t := ityOf ty | throw (nope m)
    if !(mods.isEmpty && t.basic = .b && (t.width = .w32 || t.width = .w64)) then throw (nope m)
    pure (.brev t (← e.reg (.bits t.width) d) (← e.opnd (.bits t.width) a))
  | "clz", [d, a] =>
    let some t := ityOf ty | throw (nope m)
    if !(mods.isEmpty && t.basic = .b && (t.width = .w32 || t.width = .w64)) then throw (nope m)
    pure (.clz t (← e.reg B32 d) (← e.opnd (.bits t.width) a))
  | "bfind", [d, a] =>
    let some t := ityOf ty | throw (nope m)
    only m mods ["shiftamt"]
    if !(t.basic ∈ [.u, .s] && (t.width = .w32 || t.width = .w64)) then throw (nope m)
    pure (.bfind t (mods.contains "shiftamt") (← e.reg B32 d) (← e.opnd (.bits t.width) a))
  | "mma", [d, a, b, c] =>
    -- (f16 accumulators, `.f16.f16.f16.f16`: two f16x2 registers for C and D, §9.7.16.5.8)
    let (shape, ty, f16Acc) ← match ms with
      | ["sync", "aligned", "m16n8k16", "row", "col", "f32", "f16", "f16", "f32"] => pure (MmaShape.m16n8k16, WgElem.f16, false)
      | ["sync", "aligned", "m16n8k16", "row", "col", "f32", "bf16", "bf16", "f32"] => pure (.m16n8k16, .bf16, false)
      | ["sync", "aligned", "m16n8k8", "row", "col", "f32", "f16", "f16", "f32"] => pure (.m16n8k8, .f16, false)
      | ["sync", "aligned", "m16n8k8", "row", "col", "f32", "bf16", "bf16", "f32"] => pure (.m16n8k8, .bf16, false)
      | ["sync", "aligned", "m16n8k8", "row", "col", "f32", "tf32", "tf32", "f32"] => pure (.m16n8k8, .tf32, false)
      | ["sync", "aligned", "m16n8k16", "row", "col", "f16", "f16", "f16", "f16"] => pure (.m16n8k16, .f16, true)
      | ["sync", "aligned", "m16n8k8", "row", "col", "f16", "f16", "f16", "f16"] => pure (.m16n8k8, .f16, true)
      | _ => throw (nope m)
    let (na, nb) := match shape, ty with
      | .m16n8k16, _ => (4, 2)
      | .m16n8k8, .tf32 => (4, 2)
      | .m16n8k8, _ => (2, 1)
    let regs (n : Nat) : POp → Except String (List (Reg B32))
      | .vec rs => if rs.length = n then rs.mapM (e.reg B32) else throw s!"{m}: expected {n} registers"
      | _ => throw (nope m)
    let nCD := if f16Acc then 2 else 4
    pure (.mmaSync shape ty (← regs nCD d) (← regs na a) (← regs nb b) (← regs nCD c) f16Acc)
  | "trap", [] => if ms.isEmpty then pure .trap else throw (nope m)
  | "nanosleep", [t] => if ms == ["u32"] then do let _ ← e.opnd B32 t; pure (.noEffect "nanosleep") else throw (nope m)
  | "membar", [] => if ms == ["gl"] || ms == ["cta"] || ms == ["sys"] then pure (.noEffect "membar") else throw (nope m)
  | "prefetch", [_] => pure (.noEffect "prefetch")
  -- programmatic dependent launch: the kernel's memory is the initial memory, the grid before it
  -- complete (launches not overlapped)
  | "griddepcontrol", [] =>
    if ms == ["wait"] || ms == ["launch_dependents"] then pure (.noEffect "griddepcontrol") else throw (nope m)
  -- the warpgroup's register allocation: no effect on the state modelled
  | "setmaxnreg", [n] =>
    if ms == ["dec", "sync", "aligned", "u32"] || ms == ["inc", "sync", "aligned", "u32"] then do
      let _ ← e.opnd B32 n; pure (.noEffect "setmaxnreg")
    else throw (nope m)
  | "wgmma", [] =>
    match ms with
    | ["fence", "sync", "aligned"] => pure .wgmmaFence
    | ["commit_group", "sync", "aligned"] => pure .wgmmaCommit
    | _ => throw (nope m)
  | "wgmma", [.imm n] =>
    if ms == ["wait_group", "sync", "aligned"] && 0 ≤ n then pure (.wgmmaWait n.toNat) else throw (nope m)
  | "wgmma", ops => wgmmaOf e m ms ops
  | "tcgen05", ops => tcgen05Of e m ms ops
  | "clusterlaunchcontrol", ops => clcOf e m ms ops
  | "cp", [a] =>
    match ms.filter (· ∉ ["shared", "shared::cta"]) with
    | ["async", "mbarrier", "arrive", "b64"] => pure (.cpAsyncArrive false (← e.addr B32 a))
    | ["async", "mbarrier", "arrive", "noinc", "b64"] => pure (.cpAsyncArrive true (← e.addr B32 a))
    | _ => throw (nope m)
  | "ldmatrix", [d, a] =>
    -- the shape and the count come in either order
    let form := match ms.filter (· != "trans") with
      | ["sync", "aligned", num, "m8n8", "shared", "b16"] => ["sync", "aligned", "m8n8", num, "shared", "b16"]
      | f => f
    match form with
    | ["sync", "aligned", "m8n8", num, "shared", "b16"] =>
      let some k := (match num with | "x1" => some 1 | "x2" => some 2 | "x4" => some 4 | _ => none)
        | throw (nope m)
      let ds := match d with
        | .vec es => es
        | x => [x]
      if ds.length != k then throw s!"{m}: expected {k} registers"
      pure (.ldmatrix (ms.contains "trans") (← ds.mapM (e.reg B32)) (← e.addr B32 a))
    | _ => throw (nope m)
  | "stmatrix", [a, s] =>
    let form := match ms.filter (· != "trans") with
      | ["sync", "aligned", num, "m8n8", "shared", "b16"] | ["sync", "aligned", num, "m8n8", "shared::cta", "b16"]
      | ["sync", "aligned", "m8n8", num, "shared::cta", "b16"] => ["sync", "aligned", "m8n8", num, "shared", "b16"]
      | f => f
    match form with
    | ["sync", "aligned", "m8n8", num, "shared", "b16"] =>
      let some k := (match num with | "x1" => some 1 | "x2" => some 2 | "x4" => some 4 | _ => none)
        | throw (nope m)
      let ss := match s with
        | .vec es => es
        | x => [x]
      if ss.length != k then throw s!"{m}: expected {k} registers"
      let src ← ss.mapM (e.reg B32)
      -- the row address in a 32- or 64-bit register (a shared address, zero-extended)
      match (e.addr B32 a : Except String _) with
      | .ok ad => pure (.stmatrix (ms.contains "trans") src .w32 ad)
      | .error _ => pure (.stmatrix (ms.contains "trans") src .w64 (← e.addr B64 a))
    | _ => throw (nope m)
  -- control
  | "bra", [.name l] =>
    only m ms ["uni"]
    pure (.bra (← e.label l))
  | "ret", [] | "exit", [] =>
    only m ms []
    pure .ret
  | _, _ => throw (nope m)

end Frontend
