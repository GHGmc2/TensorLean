module

public import Frontend.Lex
public import Frontend.SourceAsserts

public section

/-! Source asserts generate no code: the PTX module compiled from a source with asserts inserted (`TENSORLEAN_*`,
`frontend/CUDA/include/tensorlean.h`) is the unmodified source's to the tool. Each line other than a `.loc` or `.file`
is the same text, and each line's source locations (`lineChains`, what the tool places an instruction by) are the same
once the annotated file's lines are mapped back (an inserted line shifts the lines after it); a location at an
inserted line is code at an assert. nvcc's per-compilation module id is blanked in both first (`moduleIdFree`). -/

namespace Frontend

/-- `src` with nvcc's per-compilation module id written as `x`s of its length. The id is part of each internal-linkage
name, `_ZN<n>_INTERNAL_<hash>_<k>_<file>_cu_<hash'>_<pid>…`, `n` its length from `_INTERNAL_` to the pid's end (the
pid cicc's, `hash'` the source's: 2026-11-22, FA3 FwdCombine compiled twice, `c20f25cd…_485186` and `8d05ae68…_486104`, cicc's processes
485186 and 486104), in the names and in the debug strings' `.b8` bytes. Lengths are kept, so the bytes' lines keep
their layout. -/
def moduleIdFree (src : String) : String := Id.run do
  let parts := src.splitOn "_INTERNAL_"
  let some after := parts[1]? | return src
  let digits := ((parts.headD "").toList.reverse.takeWhile Char.isDigit).reverse
  let some n := (String.ofList digits).toNat? | return src
  let token := String.ofList (after.toList.take (n - "_INTERNAL_".length))
  let fields := token.splitOn "_"
  let hash := String.ofList (token.toList.take 8)
  let pid := fields.getLast?.getD ""
  let hash' := fields.dropLast.getLast?.getD ""
  let blank (s : String) : String := String.ofList (List.replicate s.length 'x')
  let swaps := [(hash, blank hash), (hash' ++ "_" ++ pid, blank hash' ++ "_" ++ blank pid)]
  let swapped (s : String) : String := swaps.foldl (fun s (a, b) => s.replace a b) s
  -- (a `.b8 n,n,…` line's bytes, its prefix kept)
  let bytesOf (l : String) : Option (String × List Nat) :=
    let t := l.trimAscii.toString
    if !t.startsWith ".b8 " then none
    else
      let nums := ((t.drop 4).trimAscii.toString.splitOn ",").map (·.trimAscii.toString.toNat?)
      if nums.all Option.isSome then
        some (String.ofList (l.toList.takeWhile Char.isWhitespace) ++ ".b8 ", nums.filterMap id)
      else none
  let lines := (src.splitOn "\n").toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < lines.size do
    match bytesOf lines[i]! with
    | none => out := out.push (swapped lines[i]!); i := i + 1
    | some first =>
      -- (a run of `.b8` lines: its bytes as one string, the swaps on it, cut back at the lines' counts)
      let mut block : Array (String × List Nat) := #[first]
      i := i + 1
      while i < lines.size do
        let some next := bytesOf lines[i]! | break
        block := block.push next; i := i + 1
      let text := String.ofList ((block.toList.flatMap (·.2)).map Char.ofNat)
      let mut bytes := (swapped text).toList.map Char.toNat
      for (pre, ns) in block do
        out := out.push (pre ++ ",".intercalate ((bytes.take ns.length).map toString))
        bytes := bytes.drop ns.length
  return "\n".intercalate out.toList

/-- Whether `l` is a `.loc` or `.file` line, the lines `lineChains` reads locations from. -/
def isLocationLine (l : String) : Bool :=
  let t := l.trimAscii.toString
  t.startsWith ".loc" || t.startsWith ".file"

/-- How the module `asserted` (compiled from the source with the lines `inserted` of its file `file` inserted) differs
from `plain` (the unmodified source's) to the tool; none: it does not. The file by its name, as `lineChains` gives it. -/
def assertedDifferences (plain asserted file : String) (inserted : List Nat) : List String := Id.run do
  let plain := moduleIdFree plain
  let asserted := moduleIdFree asserted
  let pl := (plain.splitOn "\n").toArray
  let al := (asserted.splitOn "\n").toArray
  let pc := lineChains plain
  let ac := lineChains asserted
  -- (code at an inserted line, read off the asserted module alone: its lines located there, by inserted line)
  let atInserted := inserted.filterMap fun line =>
    let n := (List.range al.size).countP fun i =>
      !isLocationLine al[i]! && (ac[i + 1]!).any (· == (file, line))
    if n == 0 then none else some s!"code at the inserted line {line}: {n} lines located there"
  if pl.size != al.size then return atInserted ++ [s!"{pl.size} lines against {al.size}"]
  let mut out : List String := atInserted
  for i in [0:pl.size] do
    let (p, a) := (pl[i]!, al[i]!)
    if isLocationLine p != isLocationLine a || (!isLocationLine p && p != a) then
      out := out ++ [s!"line {i + 1}: {p.trimAscii} against {a.trimAscii}"]
    let mapped := (ac[i + 1]!).map fun (f, l) =>
      if f == file then (f, unmodifiedLine inserted l) else (f, some l)
    -- (a line located at an inserted line is counted in `atInserted`)
    unless mapped.any (·.2.isNone) do
      let back := mapped.map fun (f, l) => (f, l.getD 0)
      if pc[i + 1]! != back then
        out := out ++ [s!"line {i + 1}: located at {pc[i + 1]!} against {back}"]
  return out
