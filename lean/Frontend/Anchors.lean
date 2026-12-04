module

public import Frontend.SourceAsserts
public import Frontend.AssertedPtx

public section

/-! Source asserts placed by the compiler (anchoring). The PTX the tool verifies has no record of which register holds a
source variable; the compiler writes it where asked. A copy of the source has each assert replaced, on its own lines,
by its variables' anchors (`tensorlean::anchor::at<A, V>(x)`, `frontend/CUDA/include/tensorlean.h`: an empty inline asm
whose comment names the register holding `x`, `// tensorlean A V %r12`). Compiled with the verified PTX's command, that
copy's PTX is accepted where it is the verified PTX up to register and label names (one bijection a kernel) and the
order of a commutative instruction's two operands; there each anchor gives the verified PTX's register of the variable
and the instruction after the assert's place. An anchor that changes the code (2026-11-22: FA3 FwdSm90's scheduler at
`tile_scheduler.hpp:179`, its remainders computed there instead of at their uses; BwdSm90's register copies) is not
accepted: at that point the optimized code holds no register of the variable; the kernel's first difference is reported
with the anchor before it. -/

namespace Frontend

/-! ## The anchored copy -/

/-- The anchored copy of a source file's text: assert `k`'s lines replaced by its variables' anchors (`variablesOf`) on
its first line, its other lines blank, so that every line keeps its number; an assert of no variable its place's
anchor alone (`here<k>()`). -/
def anchoredSource (text : String) (asserts : List SourceAssert) (variablesOf : SourceAssert → List String) : String :=
  Id.run do
  let mut lines := (text.splitOn "\n").toArray
  for (A, k) in asserts.zipIdx do
    let indent := String.ofList ((lines[A.line - 1]?.getD "").toList.takeWhile Char.isWhitespace)
    let vs := variablesOf A
    -- (an assert of no computed variable, e.g. `TENSORLEAN_ASSERT(true, tensorlean::cases(...))`, is placed by
    -- its source line alone (`anchorSourceAssert` ignores anchors), so emit no `asm volatile` barrier for it)
    let anchors := if vs.isEmpty then ""
      else " ".intercalate (vs.zipIdx.map fun (v, j) => s!"tensorlean::anchor::at<{k}, {j}>({v});")
    lines := lines.set! (A.line - 1) (indent ++ anchors)
    for l in [A.line + 1:(max A.line A.lastLine) + 1] do lines := lines.set! (l - 1) ""
  return "\n".intercalate lines.toList

/-! ## A module's kernels, their instructions and anchors -/

/-- `src` with nvcc's per-compilation module id `M` (`<hash>_<k>_<file>_cu_<hash'>_<pid>`, cicc's process id: its length
varies, 2026-11-22: `_ZN58_INTERNAL_…` in one compilation, `_ZN59_INTERNAL_…` in the next) in its two length-prefixed
name components, `<n>_INTERNAL_M` and `<n>_GLOBAL__N__M`, each written as one fixed name: `M` read from the module's
first `_ZN<n>_INTERNAL_` name, where `n` is the component's length. -/
def canonicalModuleNames (src : String) : String := Id.run do
  let parts := src.splitOn "_INTERNAL_"
  let some after := parts[1]? | return src
  let digits := ((parts.headD "").toList.reverse.takeWhile Char.isDigit).reverse
  let some n := (String.ofList digits).toNat? | return src
  let m := String.ofList (after.toList.take (n - "_INTERNAL_".length))
  let internal := s!"{n}_INTERNAL_{m}"
  let global := s!"{("_GLOBAL__N__" ++ m).length}_GLOBAL__N__{m}"
  return (src.replace internal "N_INTERNAL_M").replace global "N_GLOBAL__N__M"

/-- The kernels of PTX module `src` (each from its `.entry` or `.func` line to the next), its lines before them first
(named ""): each its name and its lines with their numbers (from 1). Debug sections (`.section .debug_…`, the names
of inlined functions; the tool reads `.loc` and `.file` alone) left out. -/
def kernelsOf (src : String) : Array (String × Array (Nat × String)) := Id.run do
  let lines := (src.splitOn "\n").toArray
  let mut out : Array (String × Array (Nat × String)) := #[]
  let mut name := ""
  let mut cur : Array (Nat × String) := #[]
  let mut inDebug := false
  for h : i in [0:lines.size] do
    let l := lines[i]
    let t := l.trimAscii.toString
    if inDebug then
      if t == "}" then inDebug := false
      continue
    if t.startsWith ".section" && (t.splitOn ".debug").length > 1 then
      inDebug := true
      continue
    let head := ((t.splitOn "(").headD t).splitOn " " |>.filter (· != "")
    if head.contains ".entry" || head.contains ".func" then
      out := out.push (name, cur)
      name := head.getLast?.getD ""
      cur := #[]
    cur := cur.push (i + 1, l)
  out := out.push (name, cur)
  return out

/-- Whether line `l` is an instruction or declaration the comparison reads: not blank, a comment, a location
(`.loc`, `.file`) or a register declaration (`.reg`: its counts are the names'). -/
def comparedLine (l : String) : Bool :=
  let t := l.trimAscii.toString
  !(t.isEmpty || t.startsWith "//" || t.startsWith ".loc" || t.startsWith ".file" || t.startsWith ".reg ")

/-- A line's tokens: each a name (a register `%r12`, a label `$L__BB1_3`: renamed by the compiler at will) or a run of
other characters. -/
def nameTokens (l : String) : Array (Bool × String) := Id.run do
  let cs := l.toList.toArray
  let mut out : Array (Bool × String) := #[]
  let mut other : List Char := []
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let regStart := c == '%' && (cs[i + 1]?.getD ' ').isAlpha
    let labelStart := c == '$' && (cs[i + 1]?.getD ' ') == 'L'
    if regStart || labelStart then
      -- (a register: `%` letters digits, the digits required (`%tid.x`, `%ctaid` are no names); a label: `$L` word)
      let mut j := i + 1
      while j < cs.size && (cs[j]!.isAlphanum || cs[j]! == '_') do j := j + 1
      let word := String.ofList (cs.extract i j).toList
      let isName := labelStart || (word.toList.getLast?.map Char.isDigit).getD false
      if isName then
        unless other.isEmpty do out := out.push (false, String.ofList other.reverse)
        other := []
        out := out.push (true, word)
        i := j
        continue
    other := c :: other
    i := i + 1
  unless other.isEmpty do out := out.push (false, String.ofList other.reverse)
  return out

/-- The names' bijection a kernel's alignment builds: each anchored copy's name to the verified PTX's, and back. -/
structure NameMap where
  forth : Std.HashMap String String := {}
  back : Std.HashMap String String := {}

/-- `m` extended by the pairs `ps` (the copy's name, the verified PTX's), or none where one contradicts it. -/
def NameMap.extend (m : NameMap) (ps : List (String × String)) : Option NameMap :=
  ps.foldlM (fun m (a, b) =>
    match m.forth.get? a, m.back.get? b with
    | some b', _ => if b' == b then some m else none
    | none, some _ => none
    | none, none => some { forth := m.forth.insert a b, back := m.back.insert b a }) m

/-- The opcodes whose two source operands commute (`op d, a, b`): `and`, `or`, `xor`, `add`, `mul`, `min`, `max`. -/
def commutes (opcode : String) : Bool :=
  ["and", "or", "xor", "add", "mul", "min", "max"].any fun o => opcode == o || opcode.startsWith (o ++ ".")

/-- Whether line `a` (the copy's) is line `b` (the verified PTX's) under `m`, the pairs of names it adds; a commutative
instruction's two source operands in either order. -/
def matchLines (m : NameMap) (a b : String) : Option NameMap :=
  let direct (ta tb : Array (Bool × String)) : Option NameMap :=
    if ta.size != tb.size then none
    else if (ta.zip tb).any (fun ((na, xa), (nb, xb)) => na != nb || (!na && xa != xb)) then none
    else m.extend ((ta.zip tb).toList.filterMap fun ((na, xa), (_, xb)) => if na then some (xa, xb) else none)
  match direct (nameTokens a) (nameTokens b) with
  | some m' => some m'
  | none =>
    -- (`op d, x, y;` as `op d, y, x;`)
    let t := a.trimAscii.toString
    let opcode := (t.splitOn " ").headD ""
    if !commutes ((opcode.splitOn "\t").headD opcode) then none
    else match (String.ofList t.toList.dropLast).splitOn ", " with
      | [d, x, y] => direct (nameTokens s!"{d}, {y}, {x};") (nameTokens b.trimAscii.toString)
      | _ => none

/-- An anchor of a source assert as the verified PTX has it: the assert's and its variable's numbers, the register
holding the variable there, and the line of the verified PTX's instruction after the assert's place. -/
structure Anchor where
  assertIdx : Nat
  varIdx : Option Nat
  register : String
  ptxLine : Nat
  deriving Repr

/-- The anchors of a kernel of the anchored copy, `lines`: each anchor comment's numbers and register, with the index
of the next compared line (`comparedLine`). -/
def anchorsIn (lines : Array (Nat × String)) : Array (Nat × Option Nat × String × Nat) := Id.run do
  let mut out : Array (Nat × Option Nat × String × Nat) := #[]
  let mut k := 0
  for (_, l) in lines do
    let t := l.trimAscii.toString
    if t.startsWith "// tensorlean " then
      match ((t.drop 14).toString.splitOn " ").filter (· != "") with
      | [a, v, r] => if let (some a, some v) := (a.toNat?, v.toNat?) then out := out.push (a, some v, r, k)
      | [a] => if let some a := a.toNat? then out := out.push (a, none, "", k)
      | _ => pure ()
    else if comparedLine l then k := k + 1
  return out

/-- Kernel `name`'s anchors in the verified PTX: its anchored copy's lines `copy` aligned with the verified PTX's
`verified` line by line (`matchLines`, one bijection of names), each anchor's register through it; or the first line
where they differ and the anchor before it. -/
def kernelAnchors (copy verified : Array (Nat × String)) : Except String (List Anchor) := do
  let ca := (copy.filter (comparedLine ·.2))
  let va := (verified.filter (comparedLine ·.2))
  let anchors := anchorsIn copy
  let before (k : Nat) : String := match (anchors.filter (·.2.2.2 ≤ k)).back? with
    | some (a, v, r, _) => s!"after the anchor of assert {a}{(v.map (s!", variable {·}")).getD ""} ({r})"
    | none => "before any anchor"
  let mut m : NameMap := {}
  for h : k in [0:min ca.size va.size] do
    let (cl, c) := ca[k]!
    let (vl, v) := va[k]!
    match matchLines m c v with
    | some m' => m := m'
    | none => throw s!"differs at the verified PTX's line {vl} (the copy's {cl}), {before k}: `{v.trimAscii}` against `{c.trimAscii}`"
  if ca.size != va.size then throw s!"{ca.size} instructions against {va.size}, {before (min ca.size va.size)}"
  return anchors.toList.map fun (a, v, r, k) =>
    { assertIdx := a, varIdx := v, register := (m.forth.get? r).getD r, ptxLine := (va[k]?.map (·.1)).getD 0 }

/-- Each kernel's anchors (`kernelAnchors`), by name, of the anchored copy's PTX `copy` and the verified PTX `verified`,
each module's per-compilation id written as one name first (`canonicalModuleNames`); a kernel of
one not in the other, a difference. -/
def moduleAnchors (copy verified : String) : List (String × Except String (List Anchor)) :=
  let ck := kernelsOf (canonicalModuleNames copy)
  let vk := kernelsOf (canonicalModuleNames verified)
  vk.toList.map fun (name, vlines) =>
    match ck.find? (·.1 == name) with
    | none => (name, .error "no such kernel in the anchored copy")
    | some (_, clines) => (name, kernelAnchors clines vlines)

/-! ## Compiling the anchored copy -/

/-- The repository, the compiler and its arguments (its `-o` left out) of a recorded command (`cd REPO && nvcc …`). -/
def recordedCommand (text : String) : Except String (String × String × List String) :=
  match text.trimAscii.toString.splitOn " && " with
  | [cd, command] =>
    if command.contains '"' || command.contains '\'' then .error "a quoted argument: not read"
    else
      let words := (command.splitOn " ").filter (· != "")
      let o := words.idxOf "-o"
      let args := words.take o ++ words.drop (o + 2)
      .ok ((cd.drop 3).trimAscii.toString, args.headD "", args.drop 1)
  | _ => .error "not `cd REPO && nvcc …`"

/-- The anchored copy's PTX, compiled into `outdir`: the directory of source file `source` (a copy of the translation
unit's directory, the command's `.cu` file's, with asserts) copied, `source` in it anchored (`anchored`), the command
`cmdSh`'s paths into the unit's directory rewritten to it, `includeDir` (`tensorlean.h`'s) added. The PTX path. -/
def compileAnchored (cmdSh source anchored : String) (includeDir outdir : System.FilePath) : IO System.FilePath := do
  let (repo, nvcc, args) ← IO.ofExcept (recordedCommand (← IO.FS.readFile cmdSh))
  let some unit := args.find? (·.endsWith ".cu") | throw (IO.userError s!"{cmdSh}: no `.cu` file")
  -- (the command's directory `source`'s directory is a copy of: of the unit's and its `-I`s, the one holding a file of
  -- `source`'s name, the longest; FA3's headers in `hopper`, an `-I`, its units in `hopper/instantiations`)
  let srcName := (System.FilePath.mk source).fileName.getD ""
  let dirs := (((System.FilePath.mk unit).parent.getD ".").toString :: args.filterMap fun a =>
    if a.startsWith "-I" then some (a.drop 2).toString else none)
  let mut unitDir := ""
  for d in dirs do
    if (← (System.FilePath.mk repo / d / srcName).pathExists) && d.length > unitDir.length then unitDir := d
  if unitDir.isEmpty then throw (IO.userError s!"{source}: no file of its name in the unit's directories {dirs}")
  let srcDir := (System.FilePath.mk source).parent.getD "."
  let copyDir := outdir / "anchored" / ((System.FilePath.mk unitDir).fileName.getD "src")
  if ← copyDir.pathExists then IO.FS.removeDirAll copyDir
  IO.FS.createDirAll (outdir / "anchored")
  -- (the unit's directory as the command compiles it, then `source`'s directory's files over it: a source of the asserts
  -- alone beside it (one file, FA3 prepare_varlen's `flash_prepare_scheduler.cu` in the asserts' tree) or a copy of the
  -- whole directory, alike)
  let cp ← IO.Process.output { cmd := "cp", args := #["-r", (System.FilePath.mk repo / unitDir).toString, copyDir.toString] }
  if cp.exitCode != 0 then throw (IO.userError s!"copy of {unitDir}: {cp.stderr}")
  let over ← IO.Process.output { cmd := "cp", args := #["-r", s!"{srcDir}/.", copyDir.toString] }
  if over.exitCode != 0 then throw (IO.userError s!"copy of {srcDir}: {over.stderr}")
  IO.FS.writeFile (copyDir / ((System.FilePath.mk source).fileName.getD "")) anchored
  let ptx := outdir / "anchored.ptx"
  let args := args.map fun a => if (a.splitOn unitDir).length > 1 then a.replace unitDir copyDir.toString else a
  let argv : Array String := (("-I" ++ includeDir.toString) :: args ++ ["-o", ptx.toString]).toArray
  let out ← IO.Process.output { cmd := nvcc, args := argv, cwd := some repo }
  IO.FS.writeFile (outdir / "anchored.log") out.stderr
  if out.exitCode != 0 then throw (IO.userError s!"the anchored copy does not compile (exit {out.exitCode}), see {outdir / "anchored.log"}")
  return ptx
