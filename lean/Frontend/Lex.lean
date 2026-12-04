module

public import Std.Data.HashMap

public section

/-! PTX text to tokens, line by line. Comments, debug locations (`.loc`, `.file`) and the module
header (`.version`, `.target`, `.address_size`) are handled per line first. -/

namespace Frontend

inductive Tok where
  /-- a name: directive, mnemonic with its modifiers, register, label or symbol -/
  | word (s : String)
  /-- an integer literal; a float literal `0fXXXXXXXX` is its bits -/
  | num (n : Int)
  | sym (c : Char)
  deriving Repr, BEq, Inhabited

/-- A token and its line. -/
abbrev LTok := Tok × Nat

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || c == '%' || c == '.'

def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The digits `cs` in base `b`. -/
def natIn (b : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldlM (fun acc c => do let d ← digitVal c; if d < b then pure (acc * b + d) else none) 0

/-- An integer literal: decimal, hex `0x`, octal `0…`, binary `0b` (each maybe with the unsigned
suffix `U`), or float bits `0f`/`0d`. -/
def literal? (s : String) : Option Int :=
  let cs := s.toList
  let cs := if cs.getLast? == some 'U' && !(cs.take 2 == ['0', 'f'] || cs.take 2 == ['0', 'd']) then cs.dropLast else cs
  (match cs with
   | '0' :: c :: rest =>
     if c == 'x' || c == 'X' then natIn 16 rest
     else if (c == 'f' || c == 'F') && rest.length == 8 then natIn 16 rest
     else if (c == 'd' || c == 'D') && rest.length == 16 then natIn 16 rest
     else if c == 'b' || c == 'B' then natIn 2 rest
     else natIn 8 (c :: rest)
   | cs => natIn 10 cs).map Int.ofNat

/-- The longest name at the front; `::` belongs to a name (`shared::cta`), a single `:` does not. -/
partial def takeWord : List Char → List Char → String × List Char
  | ':' :: ':' :: rest, acc => takeWord rest (':' :: ':' :: acc)
  | c :: rest, acc => if isWordChar c then takeWord rest (c :: acc) else (String.ofList acc.reverse, c :: rest)
  | [], acc => (String.ofList acc.reverse, [])

/-- The tokens of line `n`. -/
partial def tokLine (n : Nat) : List Char → List LTok → Except String (List LTok)
  | [], acc => pure acc.reverse
  | c :: rest, acc =>
    if c.isWhitespace then tokLine n rest acc
    else if isWordChar c then
      let (w, rest) := takeWord (c :: rest) []
      if c.isDigit then
        match literal? w with
        | some v => tokLine n rest ((.num v, n) :: acc)
        | none => throw s!"line {n}: bad number {w}"
      else tokLine n rest ((.word w, n) :: acc)
    else tokLine n rest ((.sym c, n) :: acc)

/-- The tokens of a PTX module, and its `.target`. -/
def tokens (src : String) : Except String (String × Array LTok) := do
  let mut target := ""
  let mut toks : Array LTok := #[]
  let mut n := 0
  for raw in src.splitOn "\n" do
    n := n + 1
    let l := ((raw.splitOn "//").headD "").trimAscii.toString
    if (l.takeWhile (!·.isWhitespace)).toString ∈ [".loc", ".file", ".version"] then continue
    if l.startsWith ".address_size" then
      if (l.drop 13).trimAscii.toString != "64" then throw s!"line {n}: only .address_size 64"
      continue
    if l.startsWith ".target" then
      target := (l.drop 7).trimAscii.toString
      continue
    toks := toks ++ (← tokLine n l.toList [])
  pure (target, toks)

/-- Each line's source location (by its number from 1): the latest `.loc f l c` before it (with
`-lineinfo`), its file `f`'s name (the last part of its `.file f "path"`'s path) and line `l`; none
before any `.loc`, or with no `.loc` at all. -/
def lineLocs (src : String) : Array (Option (String × Nat)) := Id.run do
  let lines := src.splitOn "\n"
  -- (the `.file`s first: the module lists them after its kernels)
  let mut files : List (Nat × String) := []
  for raw in lines do
    let l := raw.trimAscii.toString
    unless l.startsWith ".file" do continue
    let rest := (l.drop 5).trimAscii.toString
    let some id := ((rest.splitOn " ").headD "").toNat? | continue
    let some path := (rest.splitOn "\"")[1]? | continue
    files := (id, (path.splitOn "/").getLast?.getD path) :: files
  let mut out : Array (Option (String × Nat)) := #[none]
  let mut cur : Option (String × Nat) := none
  for raw in lines do
    let l := raw.trimAscii.toString
    if l.startsWith ".loc" then
      match ((l.drop 4).trimAscii.toString.splitOn " ").filter (· != "") with
      | f :: ln :: _ =>
        if let (some f, some ln) := (f.toNat?, ((ln.splitOn ",").headD ln).toNat?) then
          cur := (files.lookup f).map (·, ln)
      | _ => pure ()
    out := out.push cur
  return out

/-- Each line's source locations, the innermost first, then each call site its code is inlined at
(`.loc f l c, function_name …, inlined_at f' l' c'`, the call site's own chain its latest `.loc` at
`f' l' c'`): the chain of `lineLocs`' location; empty where `lineLocs` has none. -/
def lineChains (src : String) : Array (List (String × Nat)) := Id.run do
  let lines := src.splitOn "\n"
  let mut files : List (Nat × String) := []
  for raw in lines do
    let l := raw.trimAscii.toString
    unless l.startsWith ".file" do continue
    let rest := (l.drop 5).trimAscii.toString
    let some id := ((rest.splitOn " ").headD "").toNat? | continue
    let some path := (rest.splitOn "\"")[1]? | continue
    files := (id, (path.splitOn "/").getLast?.getD path) :: files
  -- (each `.loc`'s place, file, line and column, with its chain: a call site's chain by its place)
  let mut chainAt : Std.HashMap (Nat × Nat × Nat) (List (String × Nat)) := {}
  let mut out : Array (List (String × Nat)) := #[[]]
  let mut cur : List (String × Nat) := []
  for raw in lines do
    let l := raw.trimAscii.toString
    if l.startsWith ".loc" then
      let parts := ((l.drop 4).trimAscii.toString.splitOn ",").map (·.trimAscii.toString)
      let nums (t : String) : List Nat := ((t.splitOn " ").filter (· != "")).filterMap String.toNat?
      match nums (parts.headD "") with
      | f :: ln :: rest =>
        let col := rest.headD 0
        let callers : List (String × Nat) := match parts.find? (·.startsWith "inlined_at") with
          | some ia => match nums (ia.drop 10).toString with
            | f' :: l' :: rest' => (chainAt.get? (f', l', rest'.headD 0)).getD (((files.lookup f').map (·, l')).toList)
            | _ => []
          | none => []
        cur := (((files.lookup f).map (·, ln)).toList) ++ callers
        chainAt := chainAt.insert (f, ln, col) cur
      | _ => pure ()
    out := out.push cur
  return out

end Frontend
