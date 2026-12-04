module

public import Frontend.Lex
public import Frontend.Instr
public import Frontend.Translate
public import PtxSem.Semantics.Memory
public import PtxSem.Semantics.Launch

public section

/-! A PTX module (sm_80 to sm_120) to its kernels: each `.entry` with its parameter layout, its
performance directives, its shared-memory layout, and its body as a `Program`. Registers, labels,
parameters and shared symbols are resolved; `{ }` blocks (inline assembly) scope registers and
labels. A device function (`.func`) without a return value is inlined at its calls
(`KSt.inlineCalls`); a `call` of any other is an unsupported instruction. A module
variable in `.global` with integer data gets an address and its initial content; other module
variables (`.const`, `.extern`, float data) are only recorded: an instruction that names one is
unsupported. -/

namespace Frontend
open PtxSem.Semantics

/-- A kernel parameter: its byte offset and size in `.param`. -/
structure Param where
  name   : String
  offset : Nat
  size   : Nat
  deriving Repr, BEq

/-- Where module `.global` variables start: an address the loader would choose. Tensors must not
overlap them. -/
def globalBase : Nat := 2 ^ 40

/-- A module variable in `.global`: its address, and its initial content as integers of width `w`
(its alignment, at most 8 bytes) from there on. -/
structure GlobalVar where
  name : String
  addr : Nat
  w    : Width
  init : List Int
  deriving Repr, BEq

structure Kernel where
  name   : String
  params : List Param
  /-- the CTA's thread count: `.reqntid`'s, else `.maxntid`'s (an upper bound, taken as the count),
  every dimension multiplied -/
  ntid   : Option Nat
  /-- the CTA's shape `(x, y, z)`, when `.reqntid` fixes it (missing dimensions 1) -/
  shape  : Option (Nat × Nat × Nat) := none
  /-- performance directives (`.reqntid`, `.maxntid`, `.minnctapersm`, `.maxnreg`,
  `.maxclusterrank`, …) with their numbers, in order -/
  directives : List (String × List Nat)
  /-- shared-memory variables and their addresses in `.shared` -/
  shared : List (String × Nat)
  /-- the module's `.global` variables -/
  globals : List GlobalVar
  prog   : Program
  regs   : List RegDecl
  /-- the strong memory operations (`memStrength`), each by its site with its scope -/
  strong : List (Nat × String) := []
  /-- each instruction's source location, by its site: its file's name and line (`lineLocs`, from
  `-lineinfo`'s `.loc`s; none without them) -/
  srcLoc : Array (Option (String × Nat)) := #[]
  /-- each instruction's source locations, the innermost first, then the call sites it is inlined at
  (`lineChains`) -/
  srcChain : Array (List (String × Nat)) := #[]
  /-- the cluster's extent in CTAs its launches take, where given (`--cluster`, the spec's): else
  `.reqnctapercluster`'s, else one CTA (`clusterDims`) -/
  cluster : Option PtxSem.Semantics.Dim3 := none
  /-- each instruction's line in the PTX file (the first line 1), by its site: the place an assert names by
  its PTX lines (`Spec.KernelAssert.ptx`) -/
  ptxLine : Array Nat := #[]
  /-- the PTX's own instructions, `prog`'s first ones; those after them copies (`withRotatedCopies`) -/
  origSize : Nat := 0
  /-- each copy's instruction (`withRotatedCopies`: the `j`-th copy at site `origSize + j`), its original's site: a rotated
  loop's part before its test run before the loop too, its line and call chain the original's -/
  copyOf : Array Nat := #[]

/-- Whether the kernel's PTX ends in a branch or a `ret` (no fallthrough past it: the sites `withRotatedCopies` appends
after it, reached only by the structured program). -/
def Kernel.endsInBranch (k : Kernel) : Bool :=
  let n := if k.origSize == 0 then k.prog.size else k.origSize
  match k.prog[n - 1]? with
  | some gi => (gi.instr matches .bra _ | .ret)
  | none => false

/-- The kernel's structured program (`Translate.translateE`): its PTX's control flow, each copy of a rotated loop's part
before its test at its own site, past the PTX's instructions (`copyOf`). -/
def Kernel.translatedE (k : Kernel) : Except String PtxSem.Semantics.Stmt :=
  let n := if k.origSize == 0 then k.prog.size else k.origSize
  -- (the translation's own instructions at the sites `withRotatedCopies` appends for them, where it appends them)
  Translate.translateE (k.prog.extract 0 n) (own := k.endsInBranch)

def Kernel.translated (k : Kernel) : Option PtxSem.Semantics.Stmt := k.translatedE.toOption

/-- Kernel `k` with each instruction a rotated loop runs before the loop too (`Translate.rotatedSites`) copied to the
end of its program, its line, call chain and PTX line the original's, and its strength: a program point a site, the
copy's run and the loop's apart (their results, events and cuts each its own). Only where the program ends in a
`ret`/`bra` (no fallthrough into the copies; they are reached only by the structured program). DeepGEMM tf32's
`hc_prenorm_gemm`, 2026-11-19: its wgmma (site 976) before and in its loop, `read@976` of two runs. -/
def Kernel.withRotatedCopies (k : Kernel) : Kernel :=
  let n := k.prog.size
  let ends := k.endsInBranch
  let rot := if ends then Translate.rotatedSites k.prog else []
  -- (and the translation's own instructions after them, a flagged loop's flags (`Translate.syntheticMark`): each at a
  -- site of its own, of no line, no call chain and no PTX line: no instruction of the source's)
  let syn := if ends then Translate.syntheticInstrs k.prog else []
  if rot.isEmpty && syn.isEmpty then { k with origSize := n } else
  { k with prog := k.prog ++ (rot.zipIdx.filterMap fun (s, j) => k.prog[s]?.map fun gi => { gi with site := n + j }).toArray
             ++ syn.toArray
           srcLoc := k.srcLoc ++ (rot.map fun s => (k.srcLoc[s]?).join).toArray ++ (syn.map fun _ => none).toArray
           srcChain := k.srcChain ++ (rot.map fun s => (k.srcChain[s]?).getD []).toArray ++ (syn.map fun _ => []).toArray
           ptxLine := k.ptxLine ++ (rot.map fun s => (k.ptxLine[s]?).getD 0).toArray ++ (syn.map fun _ => 0).toArray
           strong := k.strong ++ (rot.zipIdx.filterMap fun (s, j) => (k.strong.lookup s).map (n + j, ·))
           origSize := n, copyOf := rot.toArray }

/-- Global memory `gm` with the module's `.global` variables in place. -/
def Kernel.initGlobal {𝕜 : Type} (k : Kernel) (gm : Mem 𝕜) : Mem 𝕜 :=
  k.globals.foldl (init := gm) fun m g =>
    g.init.zipIdx.foldl (init := m) fun m (z, i) => m.store (g.addr + i * g.w.bytes) g.w (.int z)

/-- The bytes of the kernel's parameter block: to the end of its last parameter. -/
def Kernel.paramBytes (k : Kernel) : Nat := k.params.foldl (fun m p => max m (p.offset + p.size)) 0

structure Module where
  kernels : List Kernel
  /-- every module variable's name (`.global`, `.const`) -/
  vars    : List String

def Module.kernel? (m : Module) (name : String) : Option Kernel := m.kernels.find? (·.name == name)

/-- A body item, with its open scopes (innermost first). -/
inductive Item where
  | label (scope : Nat) (name : String)
  | instr (scopes : List Nat) (guard : Option (String × Bool)) (mnem : String) (ops : List POp) (line : Nat)

/-- A `.shared` variable: its alignment and size in bytes (`0` for `.extern`). -/
structure SharedVar where
  name  : String
  align : Nat
  size  : Nat

/-- A parsed kernel, its names not yet resolved. -/
structure KSt where
  name       : String
  params     : List Param
  directives : List (String × List Nat)
  shared     : List (String × Nat)
  locals     : List String
  regs       : List RegDecl
  items      : Array Item

structure St where
  toks      : List LTok
  -- the kernel being parsed
  scopes    : List Nat := [0]
  nextScope : Nat := 1
  regs      : List RegDecl := []
  /-- vector variables (`.reg .vN .type name`): their scope, name, and components' suffixes (`x`, `y`, …) -/
  vectors   : List (Nat × String × List String) := []
  /-- the next free index of each register class -/
  next      : Ty → Nat := fun _ => 0
  /-- `.shared` variables declared in the body -/
  statics   : Array SharedVar := #[]
  /-- `.local` and `.param` names declared in the body -/
  locals    : Array String := #[]
  params    : List Param := []
  paramTop  : Nat := 0
  items     : Array Item := #[]
  directives : Array (String × List Nat) := #[]
  name      : String := ""
  -- the module
  modStatics : Array SharedVar := #[]
  externs   : Array SharedVar := #[]
  vars      : Array String := #[]
  globals   : Array GlobalVar := #[]
  globalTop : Nat := globalBase
  kernels   : Array KSt := #[]
  /-- each line's source location (`lineLocs`) -/
  lineLocs  : Array (Option (String × Nat)) := #[]
  /-- each line's source locations through its call sites (`lineChains`) -/
  lineChains : Array (List (String × Nat)) := #[]
  /-- the device functions defined, to inline at their calls -/
  funcs     : Array KSt := #[]

abbrev P := StateT St (Except String)

def lineNo : P Nat := do pure (match (← get).toks with | (_, n) :: _ => n | [] => 0)
def fail {α : Type} (msg : String) : P α := do throw s!"line {← lineNo}: {msg}"
def peek : P (Option Tok) := do pure ((← get).toks.head?.map (·.1))
def next : P Tok := do
  match (← get).toks with
  | (t, _) :: r => modify ({ · with toks := r }); pure t
  | [] => throw "unexpected end of file"
def expect (c : Char) : P Unit := do
  match ← next with
  | .sym d => if d == c then pure () else fail s!"expected '{c}'"
  | _ => fail s!"expected '{c}'"
def word : P String := do
  match ← next with
  | .word w => pure w
  | t => fail s!"expected a name, got {repr t}"
def number : P Int := do
  match ← next with
  | .num n => pure n
  | t => fail s!"expected a number, got {repr t}"
def isSym (c : Char) : P Bool := do pure ((← peek) == some (.sym c))
def isWord (w : String) : P Bool := do pure ((← peek) == some (.word w))

/-- Skip past the next `;`. -/
partial def skipStmt : P Unit := do
  match ← next with
  | .sym ';' => pure ()
  | _ => skipStmt

/-- Skip a `{ … }` block. -/
partial def skipBlock (depth : Nat := 0) : P Unit := do
  match ← next with
  | .sym '{' => skipBlock (depth + 1)
  | .sym '}' => if depth ≤ 1 then pure () else skipBlock (depth - 1)
  | _ => skipBlock depth

def signed : P Int := do if ← isSym '-' then do expect '-'; pure (-(← number)) else number

partial def operand : P POp := do
  match ← next with
  | .sym '[' =>
    let b ← operand
    if ← isSym ',' then
      expect ','
      let cs ← operand
      expect ']'
      return .coords b [cs]
    let off ← if ← isSym '+' then do expect '+'; signed else if ← isSym '-' then signed else pure 0
    expect ']'
    pure (.mem b off)
  | .sym '{' =>
    let mut es := #[← operand]
    while ← isSym ',' do
      expect ','
      es := es.push (← operand)
    expect '}'
    -- `{x}` (inline assembly) is just `x`
    pure (if h : es.size = 1 then es[0] else .vec es.toList)
  | .sym '-' => pure (.imm (-(← number)))
  | .num n => pure (.imm n)
  | .word "_" => if ← isSym '|' then do expect '|'; pure (.pipe .sink (← operand)) else pure .sink
  | .word w => if ← isSym '|' then do expect '|'; pure (.pipe (.name w) (← operand)) else pure (.name w)
  | t => fail s!"bad operand {repr t}"

/-- An instruction `m ops;`, after its guard and mnemonic. A `call`'s operands are not read: it is
unsupported. -/
def instruction (guard : Option (String × Bool)) (mnemonic : String) : P Unit := do
  let n ← lineNo
  -- (a modifier written apart from the mnemonic, `….bulk_group .L2::cache_hint [..]`, is the mnemonic's, as
  -- ptxas reads it: no operand begins with `.`)
  let mut m := mnemonic
  repeat
    match ← peek with
    | some (.word w) => if w.startsWith "." then do let _ ← next; m := m ++ w else break
    | _ => break
  let mut ops := #[]
  -- `call f, (a, …)`: the function and its arguments' names; with a return value
  -- (`call (r), f, …`), keep only the callee name `f` (unsupported, except abort-only `vprintf; trap`)
  if m.startsWith "call" then
    if ← isSym '(' then
      expect '('
      let mut depth := 1
      while depth > 0 do
        match ← next with
        | .sym '(' => depth := depth + 1
        | .sym ')' => depth := depth - 1
        | _ => pure ()
      let callee ← if ← isSym ',' then do
          expect ','
          match ← peek with
          | some (.word f) => let _ ← next; pure (some f)
          | _ => pure none
        else pure none
      skipStmt
      let callOps := match callee with | some f => [.name f] | none => []
      modify fun st => { st with items := st.items.push (.instr st.scopes guard m callOps n) }
      return
    let f ← word
    let mut args : Array POp := #[]
    if ← isSym ',' then
      expect ','
      expect '('
      unless ← isSym ')' do
        args := args.push (.name (← word))
        while ← isSym ',' do
          expect ','
          args := args.push (.name (← word))
      expect ')'
    expect ';'
    modify fun st => { st with items := st.items.push (.instr st.scopes guard m (.name f :: args.toList) n) }
    return
  unless ← isSym ';' do
    ops := ops.push (← operand)
    while ← isSym ',' do
      expect ','
      ops := ops.push (← operand)
  expect ';'
  -- (a vector variable of a scope in view, as an operand: the vector of its components)
  let st ← get
  let asVector : POp → POp
    | .name w => match st.vectors.find? fun (sc, nm, _) => nm == w && st.scopes.contains sc with
      | some (_, _, cs) => .vec (cs.map fun c => .name s!"{w}.{c}")
      | none => .name w
    | o => o
  modify fun st => { st with items := st.items.push (.instr st.scopes guard m (ops.toList.map asVector) n) }

def classOf : String → Option Ty
  | ".pred" => some .pred
  | ".b8" | ".u8" | ".s8" => some (.bits .w8)
  | ".b16" | ".u16" | ".s16" | ".f16" | ".bf16" => some (.bits .w16)
  | ".b32" | ".u32" | ".s32" | ".f32" | ".f16x2" | ".bf16x2" => some (.bits .w32)
  | ".b64" | ".u64" | ".s64" | ".f64" => some (.bits .w64)
  | ".b128" => some (.bits .w128)
  | _ => none

def elemSize : String → Option Nat
  | ".b8" | ".u8" | ".s8" => some 1
  | ".b16" | ".u16" | ".s16" | ".f16" | ".bf16" => some 2
  | ".b32" | ".u32" | ".s32" | ".f32" => some 4
  | ".b64" | ".u64" | ".s64" | ".f64" => some 8
  | _ => none

def alignUp (a k : Nat) : Nat := if k = 0 then a else (a + k - 1) / k * k

/-- Declare register `name` (a family of `count` if `family`) of class `cls` in the current scope. -/
def declare (cls : Ty) (name : String) (family : Bool) (count : Nat) : P Unit := modify fun st =>
  { st with
    regs := { scope := st.scopes.headD 0, name, family, count, cls, base := st.next cls } :: st.regs
    next := fun τ => if τ = cls then st.next τ + count else st.next τ }

/-- After `.reg`: `.type %r<n>;` or `.type a, b;`; a vector variable `.vN .type a` (N = 2 or 4, §5.4.2):
its components `a.x`, `a.y` (`a.z`, `a.w`), each a register of the type. -/
def regDecl : P Unit := do
  let tw ← word
  let (tw, comps) ← match tw with
    | ".v2" => pure ((← word), ["x", "y"])
    | ".v4" => pure ((← word), ["x", "y", "z", "w"])
    | _ => pure (tw, [])
  let some cls := classOf tw | fail s!"unsupported register type {tw}"
  let mut more := true
  while more do
    let nm ← word
    if !comps.isEmpty then
      for c in comps do declare cls s!"{nm}.{c}" false 1
      modify fun st => { st with vectors := (st.scopes.headD 0, nm, comps) :: st.vectors }
    else if ← isSym '<' then
      expect '<'
      let k ← number
      expect '>'
      declare cls nm true k.toNat
    else declare cls nm false 1
    more ← isSym ','
    if more then expect ','
  expect ';'

/-- After `.shared` (or `.extern .shared`): `.align k .type name` with `[n]` or `[]`. -/
def sharedVar : P SharedVar := do
  let mut align := 0
  if ← isWord ".align" then
    let _ ← word
    align := (← number).toNat
  let tw ← word
  let some sz := elemSize tw | fail s!"unsupported type {tw}"
  let nm ← word
  let mut count := 1
  if ← isSym '[' then
    expect '['
    if ← isSym ']' then count := 0 else count := (← number).toNat
    expect ']'
  expect ';'
  pure ⟨nm, if align = 0 then sz else align, sz * count⟩

/-- Shared-memory addresses: the static variables in order from 0, each aligned; then every
`.extern` array at one address, after them (dynamic shared memory follows static). -/
def layout (statics externs : List SharedVar) : List (String × Nat) :=
  let (syms, top) := statics.foldl (init := ([], 0)) fun (syms, top) v =>
    let a := alignUp top v.align
    ((v.name, a) :: syms, a + v.size)
  let base := alignUp top (externs.foldl (fun k v => max k v.align) 1)
  syms.reverse ++ externs.map (·.name, base)

def intSize : String → Option Nat
  | ".b8" | ".u8" | ".s8" => some 1
  | ".b16" | ".u16" | ".s16" => some 2
  | ".b32" | ".u32" | ".s32" => some 4
  | ".b64" | ".u64" | ".s64" => some 8
  | _ => none

/-- An initializer (a number, or `{ … }` of initializers) flattened onto `acc`; `none` for anything
else. -/
partial def initData (acc : Array Int) : P (Option (Array Int)) := do
  match ← peek with
  | some (.sym '{') =>
    expect '{'
    if ← isSym '}' then expect '}'; return some acc
    let some acc ← initData acc | return none
    let mut acc := acc
    while ← isSym ',' do
      expect ','
      let some acc' ← initData acc | return none
      acc := acc'
    if ← isSym '}' then expect '}'; pure (some acc) else pure none
  | some (.sym '-') | some (.num _) => pure (some (acc.push (← signed)))
  | _ => pure none

/-- `bs` (bytes, low first) as integers of `k` bytes each. -/
def groupBytes (k : Nat) (bs : List Nat) : List Int :=
  let a := bs.toArray
  (List.range (a.size / k)).map fun i => Int.ofNat ((List.range k).foldr (fun j acc => acc * 256 + a[i * k + j]!) 0)

/-- After `.global` or `.const` at module level (`ext` after `.extern`): attributes, a type, a
name, maybe `[n]…`, maybe an initializer. -/
def varDecl (global ext : Bool) : P Unit := do
  let mut align := 0
  let mut esz : Option Nat := none
  let mut nm := ""
  while nm == "" do
    let w ← word
    if w == ".align" then align := (← number).toNat
    else if !w.startsWith "." then nm := w
    else esz := intSize w
  let mut count := 1
  while ← isSym '[' do
    expect '['
    if ← isSym ']' then count := 0 else count := count * (← number).toNat
    expect ']'
  let mut data := some #[]
  if ← isSym '=' then
    expect '='
    data ← initData #[]
  skipStmt
  modify fun st => { st with vars := st.vars.push nm }
  -- integer data: its bytes, then zeros; as cells of the alignment's width
  if let (true, false, some sz, some xs) := (global, ext, esz, data) then
    let size := sz * count
    let k := if align = 0 then sz else align
    let bytes := xs.toList.flatMap (fun z => (List.range sz).map fun j => (z / 2 ^ (8 * j) % 256).toNat)
    let bytes := bytes.take size ++ List.replicate (size - bytes.length) 0
    let w : Width := if k % 8 = 0 ∧ size % 8 = 0 then .w64 else if k % 4 = 0 ∧ size % 4 = 0 then .w32
      else if k % 2 = 0 ∧ size % 2 = 0 then .w16 else .w8
    modify fun st =>
      let a := alignUp st.globalTop k
      { st with globals := st.globals.push ⟨nm, a, w, groupBytes w.bytes bytes⟩, globalTop := a + size }

/-- Skip a device function (`.func`): its declaration up to `;`, or its definition up to the end
of its body. -/
partial def skipFunc : P Unit := do
  match ← peek with
  | some (.sym ';') => let _ ← next
  | some (.sym '{') => skipBlock
  | some _ => let _ ← next; skipFunc
  | none => pure ()

/-- After `.param`: attributes, a name, maybe `[n]`; laid out in order, naturally aligned. After
`.ptr`, `.align` is the pointee's alignment, not the parameter's. -/
def param : P Unit := do
  let mut align := 0
  let mut sz := 0
  let mut ptr := false
  let mut nm := ""
  while nm == "" do
    let w ← word
    if !w.startsWith "." then nm := w
    else if w == ".align" then
      let k := (← number).toNat
      if !ptr then align := k
    else if w == ".ptr" then ptr := true
    else if w ∈ [".global", ".shared", ".const", ".local"] then pure ()
    else match elemSize w with
      | some s => sz := s
      | none => fail s!"unsupported parameter type {w}"
  let mut count := 1
  if ← isSym '[' then
    expect '['
    count := (← number).toNat
    expect ']'
  let k := if align = 0 then sz else align
  modify fun st =>
    let o := alignUp st.paramTop k
    { st with params := st.params ++ [⟨nm, o, sz * count⟩], paramTop := o + sz * count }

def pushScope : P Unit := modify fun st =>
  { st with scopes := st.nextScope :: st.scopes, nextScope := st.nextScope + 1 }
def popScope : P Unit := modify fun st => { st with scopes := st.scopes.tail }

/-- After `{`: statements up to the matching `}`, in a new scope. -/
partial def block : P Unit := do
  pushScope
  let mut done := false
  while !done do
    match ← next with
    | .sym '}' => done := true
    | .sym '{' => block
    | .sym '@' =>
      let neg ← isSym '!'
      if neg then expect '!'
      let p ← word
      instruction (some (p, neg)) (← word)
    | .word ".reg" => regDecl
    | .word ".shared" =>
      let v ← sharedVar
      modify fun st => { st with statics := st.statics.push v }
    | .word ".pragma" => skipStmt
    -- the local stack and a call's arguments: the instructions that use them are unsupported
    | .word ".param" | .word ".local" =>
      let mut nm := ""
      while nm == "" do
        let w ← word
        if w == ".align" then let _ ← number
        else if !w.startsWith "." then nm := w
      skipStmt
      modify fun st => { st with locals := st.locals.push nm }
    | .word w =>
      if ← isSym ':' then
        expect ':'
        modify fun st => { st with items := st.items.push (.label (st.scopes.headD 0) w) }
      else instruction none w
    | t => fail s!"unexpected {repr t}"
  popScope

/-- Performance directives with numbers; `.explicitcluster` has none. -/
def perfDirectives : List String :=
  [".reqntid", ".maxntid", ".minnctapersm", ".maxnreg", ".maxclusterrank", ".reqnctapercluster"]

/-- After `.entry`: name, parameters, performance directives, body. The kernel joins the module's
kernels, and the next one starts afresh. -/
def entry : P Unit := do
  let nm ← word
  modify ({ · with name := nm })
  expect '('
  unless ← isSym ')' do
    let _ ← word
    param
    while ← isSym ',' do
      expect ','
      let _ ← word
      param
  expect ')'
  let mut body := false
  while !body do
    match ← next with
    | .sym '{' => body := true
    | .word ".explicitcluster" =>
      modify fun st => { st with directives := st.directives.push (".explicitcluster", []) }
    | .word d =>
      unless d ∈ perfDirectives do fail s!"unexpected {d} before the kernel body"
      let mut ns := #[(← number).toNat]
      while ← isSym ',' do
        expect ','
        ns := ns.push (← number).toNat
      modify fun st => { st with directives := st.directives.push (d, ns.toList) }
    | t => fail s!"unexpected {repr t} before the kernel body"
  block
  modify fun st =>
    let k : KSt := { name := st.name, params := st.params, directives := st.directives.toList,
                     shared := layout (st.modStatics ++ st.statics).toList st.externs.toList,
                     locals := st.locals.toList, regs := st.regs, items := st.items }
    { toks := st.toks, modStatics := st.modStatics, externs := st.externs, vars := st.vars,
      globals := st.globals, globalTop := st.globalTop, kernels := st.kernels.push k, funcs := st.funcs }

/-- After `.func`: a definition without a return value, parsed as a kernel's body is and kept to
inline at its calls; a declaration (to `;`), or one with a return value, skipped. -/
def func : P Unit := do
  if ← isSym '(' then skipFunc; return
  let nm ← word
  expect '('
  unless ← isSym ')' do
    let _ ← word
    param
    while ← isSym ',' do
      expect ','
      let _ ← word
      param
  expect ')'
  let fresh (st : St) (funcs : Array KSt) : St :=
    { toks := st.toks, modStatics := st.modStatics, externs := st.externs, vars := st.vars,
      globals := st.globals, globalTop := st.globalTop, kernels := st.kernels, funcs }
  if ← isSym ';' then
    expect ';'
    modify fun st => fresh st st.funcs
    return
  while !(← isSym '{') do let _ ← next
  expect '{'
  block
  modify fun st =>
    fresh st (st.funcs.push { name := nm, params := st.params, directives := [], shared := [],
                              locals := st.locals.toList, regs := st.regs, items := st.items })

/-- The whole module: kernels, device functions, variables. -/
def module : P Unit := do
  while (← peek).isSome do
    let mut w ← word
    if w ∈ [".visible", ".weak"] then w ← word
    match w with
    | ".extern" =>
      match ← word with
      | ".shared" =>
        let v ← sharedVar
        modify fun st => { st with externs := st.externs.push v }
      | ".func" => skipFunc
      | ".global" => varDecl true true
      | ".const" => varDecl false true
      | x => fail s!"unexpected .extern {x}"
    | ".shared" =>
      let v ← sharedVar
      modify fun st => { st with modStatics := st.modStatics.push v }
    | ".global" => varDecl true false
    | ".const" => varDecl false false
    | ".func" => func
    | ".section" =>
      let _ ← word
      skipBlock
    | ".entry" => entry
    | x => fail s!"unexpected {x}"

/-- An operand with each name `f` renames renamed. -/
partial def POp.mapNames (f : String → String) : POp → POp
  | .name s => .name (f s)
  | .mem b off => .mem (b.mapNames f) off
  | .vec es => .vec (es.map (·.mapNames f))
  | .pipe p q => .pipe (p.mapNames f) (q.mapNames f)
  | .coords b cs => .coords (b.mapNames f) (cs.map (·.mapNames f))
  | op => op

/-- The largest scope `k`'s items and registers are in. -/
def KSt.maxScope (k : KSt) : Nat :=
  let ofItem : Item → Nat
    | .label sc _ => sc
    | .instr scs .. => scs.foldl max 0
  k.regs.foldl (fun m d => max m d.scope) (k.items.foldl (fun m it => max m (ofItem it)) 0)

/-- The next free index of register class `cls` after declarations `regs`. -/
def nextRegIndex (regs : List RegDecl) (cls : Ty) : Nat :=
  regs.foldl (fun m d => if d.cls = cls then max m (d.base + d.count) else m) 0

/-- Device function `fn`'s body for its `n`-th call in scopes `site` (innermost first), each of its
parameters' argument the operand of `args`: its registers renamed apart (`@n_` after their names)
and indexed after `regs`', its labels renamed, its scopes past `shift` and inside the call's; a load
of a parameter a `mov` of its argument, `ret` a branch to the label after the body. -/
def inlineBody (fn : KSt) (n : Nat) (site : List Nat) (shift : Nat) (regs : List RegDecl)
    (args : List (String × POp)) : Except String (List RegDecl × Array Item) := do
  let tag := s!"@{n}_"
  let decls := fn.regs.map fun d =>
    { d with name := d.name ++ tag, scope := d.scope + shift, base := d.base + nextRegIndex regs d.cls }
  let labels := fn.items.toList.filterMap fun | .label _ l => some l | _ => none
  let rename (s : String) : String :=
    match fn.regs.find? fun d => (d.index? s).isSome with
    | some d => if d.family then d.name ++ tag ++ (s.drop d.name.length).toString else d.name ++ tag
    | none => if labels.contains s then s ++ "@" ++ toString n else s
  let scopes (scs : List Nat) : List Nat := (scs.filter (· != 0)).map (· + shift) ++ site
  let ret := s!"$Lret@{n}"
  let body ← fn.items.mapM fun
    | .label sc l => pure (.label (sc + shift) (rename l))
    | .instr scs g m ops ln => do
      let g := g.map fun (p, neg) => (rename p, neg)
      match m.splitOn ".", ops with
      | ["ld", "param", ty], [d, .mem (.name p) 0] =>
        match args.lookup p with
        | some a =>
          unless ty ∈ ["b32", "b64", "u32", "u64", "s32", "s64"] do throw s!"line {ln}: {m} of an argument"
          pure (.instr (scopes scs) g s!"mov.{ty}" [d.mapNames rename, a] ln)
        | none => pure (.instr (scopes scs) g m (ops.map (·.mapNames rename)) ln)
      | ["ret"], [] => pure (.instr (scopes scs) g "bra.uni" [.name ret] ln)
      | _, _ => pure (.instr (scopes scs) g m (ops.map (·.mapNames rename)) ln)
  pure (decls, body.push (.label (site.headD 0) ret))

/-- Kernel `k` with each `call` of a device function of `funcs` replaced by its body (`inlineBody`),
each argument what the call's `st.param` stored to its name; a call of another, a guarded one, or one
whose arguments or body are not read so stays (an unsupported instruction, of its kernel only). -/
def KSt.inlineCalls (funcs : Array KSt) (k : KSt) : KSt := Id.run do
  let mut items : Array Item := #[]
  let mut regs := k.regs
  let mut stored : List (String × POp) := []
  let mut shift := k.maxScope + 1
  let mut n := 0
  for it in k.items do
    match it with
    | .instr sc g m ops _ =>
      match ops with
      | [.mem (.name a) 0, v] =>
        if m.startsWith "st.param" && g.isNone && k.locals.contains a then stored := (a, v) :: stored
        else items := items.push it
      | .name f :: actual =>
        let inlined : Option (List RegDecl × Array Item × Nat) := do
          let fn ← funcs.find? (·.name == f)
          guard (m.startsWith "call" && g.isNone && fn.params.length == actual.length)
          let args ← (fn.params.zip actual).mapM fun (p, a) => match a with
            | .name a => (stored.lookup a).map (p.name, ·)
            | _ => none
          let (decls, body) ← (inlineBody fn n sc shift regs args).toOption
          pure (decls, body, fn.maxScope)
        match inlined with
        | some (decls, body, top) =>
          regs := decls ++ regs
          items := items ++ body
          shift := shift + top + 1
          n := n + 1
          stored := []
        | none => items := items.push it
      | _ => items := items.push it
    | it => items := items.push it
  return { k with items, regs }

/-- Desugar `cvt.rn.relu.{f16x2,bf16x2}.f32 d, a, b` (§9.7.9) into `cvt.rn.{f16x2,bf16x2}.f32 d, a, b`
followed by `max.{f16x2,bf16x2} d, d, 0` (since `+0.0` in both packed lanes is `0x00000000` and rounding
is monotone, clamping negative results to `+0.0` after rounding matches hardware ReLU). -/
def KSt.expandCvtRelu (k : KSt) : KSt :=
  let items := k.items.foldl (init := #[]) fun acc it => match it with
    | .instr sc g m [d@(.name _), a, b] ln =>
      if m == "cvt.rn.relu.bf16x2.f32" then
        acc.push (.instr sc g "cvt.rn.bf16x2.f32" [d, a, b] ln)
           |>.push (.instr sc g "max.bf16x2" [d, d, .imm 0] ln)
      else if m == "cvt.rn.relu.f16x2.f32" then
        acc.push (.instr sc g "cvt.rn.f16x2.f32" [d, a, b] ln)
           |>.push (.instr sc g "max.f16x2" [d, d, .imm 0] ln)
      else acc.push it
    | it => acc.push it
  { k with items }

/-- All identifier names occurring in an operand. -/
def POp.names : POp → List String
  | .name s => [s]
  | .imm _ | .sink => []
  | .mem b _ => b.names
  | .vec es => es.flatMap POp.names
  | .pipe p q => p.names ++ q.names
  | .coords b cs => b.names ++ cs.flatMap POp.names

/-- Strip CUDA assertion-abort `vprintf` sequences immediately followed by unguarded `trap` (e.g.
`DG_DEVICE_ASSERT`): a straight-line basic-block prefix before `trap` containing only register
setup, `.local` stores, call-arg `.param` stores/loads, and `call... vprintf` whose defined
registers are never used outside the abort sequence has no observable effect before the trap.
If all remaining uses of `.local` symbols and pure local-pointer setup (`mov`, `cvta.local`,
`add`) become dead after stripping at least one abort `vprintf`, drop those setup instructions
too; kernels with real `.local` memory or non-abort `vprintf` remain rejected. -/
def KSt.stripAbortPrintf (k : KSt) : KSt := Id.run do
  let items := k.items
  let n := items.size
  let isLocalParam (ops : List POp) : Bool := match ops with
    | [.mem (.name a) _, _] | [_, .mem (.name a) _] => k.locals.contains a
    | _ => false
  let isVprintf (m : String) (ops : List POp) : Bool :=
    m.startsWith "call" && match ops with | [.name "vprintf"] => true | _ => false
  let isPureRegOp (m : String) : Bool :=
    let base := (m.splitOn ".").headD ""
    base ∈ ["mov", "cvta", "add", "sub", "mul", "mad", "cvt", "selp", "setp",
            "and", "or", "xor", "shl", "shr", "neg", "not"]
  let isAbortStep (m : String) (ops : List POp) : Bool :=
    m.startsWith "st.local" ||
    ((m.startsWith "st.param" || m.startsWith "ld.param") && isLocalParam ops) ||
    isVprintf m ops || isPureRegOp m
  let defRegs (m : String) (ops : List POp) : List String :=
    if m.startsWith "st." || m.startsWith "call" then []
    else match ops with
      | .name d :: _ => [d]
      | .vec es :: _ => es.flatMap POp.names
      | .pipe p q :: _ => p.names ++ q.names
      | _ => []
  -- Collect candidate abort ranges `[lo, t)` directly preceding unguarded `trap`.
  let mut drop := Array.replicate n false
  let mut strippedAny := false
  for t in [0:n] do
    let some (Item.instr _ none "trap" [] _) := items[t]? | continue
    let mut lo := t
    let mut sawVprintf := false
    while lo > 0 do
      match items[lo - 1]? with
      | some (Item.instr _ none m ops _) =>
        if isAbortStep m ops then
          if isVprintf m ops then sawVprintf := true
          lo := lo - 1
        else break
      | _ => break
    if !sawVprintf then continue
    -- Verify no register defined in `[lo, t)` is referenced outside `[lo, t)`.
    let mut defs : Std.HashSet String := {}
    for i in [lo:t] do
      if let some (Item.instr _ _ m ops _) := items[i]? then
        for d in defRegs m ops do defs := defs.insert d
    let mut leaked := false
    for i in [0:n] do
      if lo ≤ i && i < t then continue
      if let some (Item.instr _ g _ ops _) := items[i]? then
        let used := (g.map (fun (p, _) => [p])).getD [] ++ ops.flatMap POp.names
        if used.any defs.contains then leaked := true; break
    if !leaked then
      for i in [lo:t] do drop := drop.set! i true
      strippedAny := true
  if !strippedAny then return k
  -- Collect surviving items, then drop dead pure `.local` pointer setup if all `.local` uses vanished.
  let kept0 : Array Item := (List.range n).filterMap (fun i => if drop[i]! then none else items[i]?) |>.toArray
  let mut defCount : Std.HashMap String Nat := {}
  for it in kept0 do
    if let Item.instr _ _ m ops _ := it then
      for d in defRegs m ops do defCount := defCount.insert d ((defCount[d]?.getD 0) + 1)
  let mut localPtrs : Std.HashSet String := {}
  let mut setupIdx : Std.HashSet Nat := {}
  let mut changed := true
  while changed do
    changed := false
    for idx in [0:kept0.size] do
      if setupIdx.contains idx then continue
      let some (Item.instr _ none m ops _) := kept0[idx]? | continue
      let isSetup : Option String := match (m.splitOn ".").headD "", ops with
        | "mov", [.name d, .name s] =>
          if k.locals.contains s || localPtrs.contains s then some d else none
        | "cvta", [.name d, .name s] =>
          if m.startsWith "cvta.local." && localPtrs.contains s then some d else none
        | "add", [.name d, .name s, .imm _] =>
          if localPtrs.contains s then some d else none
        | _, _ => none
      if let some d := isSetup then
        if defCount[d]?.getD 0 == 1 then
          localPtrs := localPtrs.insert d
          setupIdx := setupIdx.insert idx
          changed := true
  if setupIdx.isEmpty then return { k with items := kept0 }
  let mut localStillUsed := false
  for idx in [0:kept0.size] do
    if setupIdx.contains idx then continue
    if let some (Item.instr _ g _ ops _) := kept0[idx]? then
      let used := (g.map (fun (p, _) => [p])).getD [] ++ ops.flatMap POp.names
      if used.any (fun nm => localPtrs.contains nm || k.locals.contains nm) then
        localStillUsed := true; break
  if localStillUsed then return { k with items := kept0 }
  let kept1 := (List.range kept0.size).filterMap (fun i => if setupIdx.contains i then none else kept0[i]?) |>.toArray
  return { k with items := kept1 }

/-- The module's structure: its kernels (device functions inlined at their calls), and its
variables. -/
def front (src : String) : Except String St := do
  let (target, toks) ← tokens src
  unless ["sm_8", "sm_90", "sm_100", "sm_120"].any (fun p => target.startsWith p) do throw s!"unsupported target {target}"
  let ((), st) ← module.run { toks := toks.toList }
  pure { st with kernels := st.kernels.map fun k => ((k.inlineCalls st.funcs).stripAbortPrintf).expandCvtRelu,
                 lineLocs := if (src.splitOn ".loc").length > 1 then lineLocs src else #[]
                 lineChains := if (src.splitOn ".loc").length > 1 then lineChains src else #[] }

/-- A kernel's labels, as instruction indices. -/
def KSt.labels (k : KSt) : List (Nat × String × Nat) :=
  (k.items.foldl (init := ([], 0)) fun (ls, i) it => match it with
    | .label s n => ((s, n, i) :: ls, i)
    | .instr .. => (ls, i + 1)).1

def KSt.instrs (k : KSt) : List (List Nat × Option (String × Bool) × String × List POp × Nat) :=
  k.items.toList.filterMap fun
    | .instr sc g m ops ln => some (sc, g, m, ops, ln)
    | .label .. => none

/-- What a module's kernels see of it: its variables. -/
structure Globals where
  vars    : List String
  globals : List GlobalVar
  /-- each line's source location (`lineLocs`) -/
  lineLocs : Array (Option (String × Nat)) := #[]
  /-- each line's source locations through its call sites (`lineChains`) -/
  lineChains : Array (List (String × Nat)) := #[]

def St.globalsOf (st : St) : Globals := ⟨st.vars.toList, st.globals.toList, st.lineLocs, st.lineChains⟩

/-- Build one instruction item of kernel `k`. -/
def ginstr (k : KSt) (G : Globals) (labels : List (Nat × String × Nat)) (scopes : List Nat)
    (g : Option (String × Bool)) (m : String) (ops : List POp) (ln : Nat) : Except String GInstr :=
  let e : Env := { regs := k.regs, labels, vars := G.vars, locals := k.locals, scopes,
                   syms := k.params.map (fun p => (p.name, p.offset)) ++ G.globals.map (fun v => (v.name, v.addr)),
                   shared := k.shared }
  let r : Except String GInstr := do
    let guard ← g.mapM fun (p, neg) => do pure ({ pred := ← e.reg .pred (.name p), neg } : Guard)
    let ms := memStrength m
    pure { guard, instr := ← build e m ops, strong := ms.isSome, strongScope := ms }
  r.mapError (s!"line {ln}: " ++ ·)

/-- Resolve a kernel; the first problem is an error. -/
def KSt.kernel (k : KSt) (G : Globals) : Except String Kernel := do
  let labels := k.labels
  let prog ← k.instrs.mapM fun (sc, g, m, ops, ln) => ginstr k G labels sc g m ops ln
  let dims (d : String) : Option (Nat × Nat × Nat) := k.directives.findSome? fun (d', ns) =>
    if d' == d then match ns with
      | [x] => some (x, 1, 1) | [x, y] => some (x, y, 1) | [x, y, z] => some (x, y, z) | _ => none
    else none
  let req := dims ".reqntid"
  let ntid := (req <|> dims ".maxntid").map fun (x, y, z) => x * y * z
  let strong := k.instrs.zipIdx.filterMap fun ((_, _, m, _, _), i) => (memStrength m).map (i, ·)
  let srcLoc := (k.instrs.map fun (_, _, _, _, ln) => (G.lineLocs[ln]?).join).toArray
  let srcChain := (k.instrs.map fun (_, _, _, _, ln) => (G.lineChains[ln]?).getD []).toArray
  let ptxLine := (k.instrs.map fun (_, _, _, _, ln) => ln).toArray
  let kn : Kernel := { name := k.name, params := k.params, ntid, shape := req, directives := k.directives, shared := k.shared,
                       globals := G.globals, prog := prog.toArray, regs := k.regs, strong, srcLoc, srcChain, ptxLine }
  pure kn.withRotatedCopies

/-- Each instruction of a kernel that does not build. -/
def KSt.problems (k : KSt) (G : Globals) : List String :=
  let labels := k.labels
  k.instrs.filterMap fun (sc, g, m, ops, ln) =>
    match ginstr k G labels sc g m ops ln with
    | .error e => some e
    | .ok _ => none

/-- Parse a PTX module; the first problem is an error. -/
def parseModule (src : String) : Except String Module := do
  let st ← front src
  pure { kernels := ← st.kernels.toList.mapM (·.kernel st.globalsOf), vars := st.vars.toList }

/-- Kernel `entry` of a module, built alone: an instruction another kernel has that does not build
(FA2 backward's `atom.global.add.f32`) does not keep it. -/
def parseEntry (src entry : String) : Except String Kernel := do
  let st ← front src
  let some k := st.kernels.toList.find? (·.name == entry) | throw s!"no entry {entry}"
  k.kernel st.globalsOf

/-- Parse a module of one kernel. -/
def parse (src : String) : Except String Kernel := do
  match (← parseModule src).kernels with
  | [k] => pure k
  | ks => throw s!"expected one .entry, found {ks.length}"

/-- Each kernel's problems (the instructions that do not build), or the module's structural error. -/
def kernelProblems (src : String) : Except String (List (String × List String)) := do
  let st ← front src
  pure (st.kernels.toList.map fun k => (k.name, k.problems st.globalsOf))

/-- Every problem in a module: a structural error, or each instruction that does not build. -/
def problems (src : String) : List String :=
  match kernelProblems src with
  | .error e => [e]
  | .ok ks => ks.flatMap (·.2)

/-- The register a name in the kernel body denotes. -/
def Kernel.reg? (k : Kernel) (n : String) : Option (Ty × Nat) :=
  ({ regs := k.regs, labels := [], syms := [], scopes := [1, 0] } : Env).reg? n

/-- The cluster's extent the kernel's launches take: `cluster`, else `.reqnctapercluster`'s, else one CTA. -/
def Kernel.clusterDims (kn : Kernel) : PtxSem.Semantics.Dim3 :=
  kn.cluster.getD (match kn.directives.lookup ".reqnctapercluster" with
    | some [x] => ⟨x, 1, 1⟩
    | some [x, y] => ⟨x, y, 1⟩
    | some [x, y, z] => ⟨x, y, z⟩
    | _ => ⟨1, 1, 1⟩)

/-- The cluster's extent kernel `kn`'s launches take, from what gives it: the command's (`--cluster`), the spec's (its
layout's `cluster`, the memory spec file's), the PTX's (`.reqnctapercluster`); where two give it and differ, an error
naming them (a launch the kernel is not written for: the cluster a fact of the kernel, never one source quietly over
another); where none does, none (one CTA). -/
def launchCluster (kn : Kernel) (arg spec : Option PtxSem.Semantics.Dim3) : Except String (Option PtxSem.Semantics.Dim3) :=
  let ptx : Option PtxSem.Semantics.Dim3 := match kn.directives.lookup ".reqnctapercluster" with
    | some [x] => some ⟨x, 1, 1⟩
    | some [x, y] => some ⟨x, y, 1⟩
    | some [x, y, z] => some ⟨x, y, z⟩
    | _ => none
  let given := [("--cluster", arg), ("the spec's `cluster`", spec), ("`.reqnctapercluster`", ptx)].filterMap fun (w, d) => d.map (w, ·)
  let shown (d : PtxSem.Semantics.Dim3) : String := s!"({d.x}, {d.y}, {d.z})"
  match given with
  | [] => .ok none
  | (w, d) :: rest => match rest.find? (·.2 != d) with
    | some (w', d') => .error s!"the cluster's extent: {w} {shown d}, {w'} {shown d'}"
    | none => .ok (some d)

/-- The threads the analysis runs for CTAs of shape `d`: a cluster's (`clusterDims`). -/
def Kernel.threads (kn : Kernel) (d : PtxSem.Semantics.Dim3) : Nat := d.size * kn.clusterDims.size

end Frontend
