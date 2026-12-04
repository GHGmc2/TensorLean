module

public section

/-! Source asserts in a CUDA source file: each `TENSORLEAN_ASSERT(claim, hints…)`
(`frontend/CUDA/include/tensorlean.h`), its place, its claim and its hints. A loop invariant is an assert at a loop's
head proved by induction (`by_induction()`): the same claim (it holds each time the head is reached), its VCs the first
iteration and the step. An assert's `cases(…)` splits every VC at its place: its own, and the tool's VCs of the
statement it stands before (`SourceAssert.before`–`beforeLast`); an assert of `true` where that split alone is meant.

The unmodified source is the file without the frontend's lines (each assert's lines and `#include "tensorlean.h"`):
the source the verified PTX is compiled from (`Frontend.AssertedPtx`: the asserted one compiles to the same PTX), whose
line numbers the PTX's `.loc` and the kernels' Lean asserts name. An assert's place is the unmodified line it stands
before. An assert's lines hold nothing else, so that removing them leaves the unmodified source. -/

namespace Frontend

/-- A source expression an assert may use: source variables and their fields, constants, C's arithmetic,
comparisons and logic, and the frontend's ghost terms (`tensorlean.h`). -/
inductive SrcExpr where
  /-- a source variable or a field of one, by its name as written (`m_block`, `params.b`) -/
  | var (name : String)
  | num (value : Int)
  | bool (value : Bool)
  /-- `nullptr` -/
  | null
  /-- a ghost term or a hint (`tensorlean::executions(201)`), by its name without `tensorlean::` -/
  | ghost (name : String) (args : List SrcExpr)
  | unary (op : String) (arg : SrcExpr)
  | binary (op : String) (lhs rhs : SrcExpr)
  | cond (test ifTrue ifFalse : SrcExpr)
  | index (array position : SrcExpr)
  deriving Repr, BEq, Inhabited

/-- A hint: how an assert's VCs are proved (`tensorlean.h`). -/
inductive Hint where
  | byBitvector | byNonlinear | byGf2
  /-- by induction over the loop the assert is at the head of: the first iteration and the step (a loop invariant) -/
  | byInduction
  /-- a case split, the cases covering every run -/
  | cases (conditions : List SrcExpr)
  /-- the assert's VCs' budget, `units` times a VC's -/
  | rlimit (units : Nat)
  /-- its VCs read its line's memory reads as their writers wrote them (`Spec.KernelAssert.expandReads`) -/
  | expandReads
  /-- scope this assert's hints to a specific proof property -/
  | forNoWraps | forStructural | forFunctional
  deriving Repr, BEq

structure SourceAssert where
  /-- the source file, by its name -/
  file : String
  /-- its first line in the file as written -/
  line : Nat
  /-- its last line in the file as written (its first, for an assert on one line) -/
  lastLine : Nat := 0
  /-- its place: the unmodified file's line it stands before -/
  before : Nat
  /-- that line's text, comments blanked: the statement whose instructions place the assert -/
  beforeText : String := ""
  /-- the unmodified file's last line of the statement it stands before (its `;`, or the `{` of a block's head, outside
  brackets): a statement over several lines (a call's arguments) whose instructions' line information names any of them -/
  beforeLast : Nat := 0
  /-- the unmodified file's line it follows (the last before it that is not blank), and that line's text -/
  after : Nat := 0
  afterText : String := ""
  claim : SrcExpr
  hints : List Hint
  deriving Repr

/-- An expression in C's notation, each operation parenthesized. -/
partial def SrcExpr.show : SrcExpr → String
  | .var n => n
  | .num v => toString v
  | .bool b => if b then "true" else "false"
  | .null => "nullptr"
  | .ghost n args => s!"tensorlean::{n}({", ".intercalate (args.map SrcExpr.show)})"
  | .unary o a => s!"{o}{a.show}"
  | .binary o a b => s!"({a.show} {o} {b.show})"
  | .cond c a b => s!"({c.show} ? {a.show} : {b.show})"
  | .index a i => s!"{a.show}[{i.show}]"

def Hint.show : Hint → String
  | .byBitvector => "by_bitvector" | .byNonlinear => "by_nonlinear" | .byGf2 => "by_gf2" | .byInduction => "by_induction"
  | .cases cs => s!"cases({", ".intercalate (cs.map SrcExpr.show)})"
  | .rlimit n => s!"rlimit({n})"
  | .expandReads => "expand_reads"
  | .forNoWraps => "for_no_wraps"
  | .forStructural => "for_structural"
  | .forFunctional => "for_functional"

/-- The unmodified file's line of the written file's `line`, `frontend` the frontend's lines; none for one of them. -/
def unmodifiedLine (frontend : List Nat) (line : Nat) : Option Nat :=
  if frontend.contains line then none else some (line - (frontend.filter (· < line)).length)

/-! ## The tokens of an assert's arguments -/

inductive CTok where
  /-- an identifier, a qualified one's parts joined by `::` (`tensorlean::executions`) -/
  | ident (name : String)
  | num (value : Int)
  | op (text : String)
  deriving Repr, BEq, Inhabited

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- A C integer literal's value: decimal or hexadecimal, its suffixes (`u`, `l`) dropped; none for another
(an octal one, a float). -/
def cIntLiteral? (s : String) : Option Int :=
  let body := String.ofList (s.toList.reverse.dropWhile (fun c => c ∈ ['u', 'U', 'l', 'L'])).reverse
  if body.startsWith "0x" || body.startsWith "0X" then
    (body.drop 2).toString.toList.foldlM (fun n c =>
      if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
      else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
      else if 'A' ≤ c ∧ c ≤ 'F' then some (16 * n + (c.toNat - 'A'.toNat + 10))
      else none) (0 : Int)
  else if body.length > 1 && body.startsWith "0" then none
  else body.toNat?.map Int.ofNat

def longOps : List String := ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||", "->"]
def shortOps : List Char := ['+', '-', '*', '/', '%', '<', '>', '&', '|', '^', '!', '~', '?', ':', '(', ')', '[', ']', ',', '.']

/-- An identifier at the start of `cs` and each `::` part after it (`tensorlean::executions`), and the rest. -/
partial def lexIdent (cs : List Char) (name : String := "") : String × List Char :=
  let name := name ++ String.ofList (cs.takeWhile isIdentChar)
  let rest := cs.dropWhile isIdentChar
  match rest with
  | ':' :: ':' :: d :: _ => if d.isAlpha || d == '_' then lexIdent (rest.drop 2) (name ++ "::") else (name, rest)
  | _ => (name, rest)

/-- The tokens of `cs`, an assert's arguments without comments. -/
partial def lexC (cs : List Char) (acc : Array CTok := #[]) : Except String (Array CTok) :=
  match cs with
  | [] => pure acc
  | c :: rest =>
    if c.isWhitespace then lexC rest acc
    else if c.isAlpha || c == '_' then
      let (name, rest) := lexIdent cs
      lexC rest (acc.push (.ident name))
    else if c.isDigit then
      let word := String.ofList (cs.takeWhile isIdentChar)
      match cIntLiteral? word with
      | some v => lexC (cs.dropWhile isIdentChar) (acc.push (.num v))
      | none => throw s!"`{word}`: not an integer literal an assert may use (decimal or hexadecimal)"
    else
      match longOps.find? (fun o => (String.ofList (cs.take 2)) == o) with
      | some o => lexC (cs.drop 2) (acc.push (.op o))
      | none =>
        if c ∈ shortOps then lexC rest (acc.push (.op (String.singleton c)))
        else throw s!"`{c}`: not a character an assert may use"

/-! ## The parser: C's precedence, the expressions `SrcExpr` holds -/

abbrev ParseM := ReaderT (Array CTok) (StateT Nat (Except String))

def peekTok : ParseM (Option CTok) := do return (← read)[← get]?
def advanceTok : ParseM Unit := modify (· + 1)

def expectOp (o : String) : ParseM Unit := do
  match ← peekTok with
  | some (.op o') => if o' == o then advanceTok else throw s!"expected `{o}`, found `{o'}`"
  | some t => throw s!"expected `{o}`, found {repr t}"
  | none => throw s!"expected `{o}`, found the end"

/-- C's binary operators by precedence, the loosest `||` first. -/
def binaryPrec : String → Option Nat
  | "||" => some 1 | "&&" => some 2 | "|" => some 3 | "^" => some 4 | "&" => some 5
  | "==" => some 6 | "!=" => some 6
  | "<" => some 7 | "<=" => some 7 | ">" => some 7 | ">=" => some 7
  | "<<" => some 8 | ">>" => some 8
  | "+" => some 9 | "-" => some 9
  | "*" => some 10 | "/" => some 10 | "%" => some 10
  | _ => none

mutual
  /-- An expression: a conditional `c ? a : b`, else a binary one. -/
  partial def parseExpr : ParseM SrcExpr := do
    let test ← parseBinary 1
    match ← peekTok with
    | some (.op "?") =>
      advanceTok
      let ifTrue ← parseExpr
      expectOp ":"
      return .cond test ifTrue (← parseExpr)
    | _ => return test

  /-- A binary expression of operators of precedence `minPrec` or tighter, left to right. -/
  partial def parseBinary (minPrec : Nat) : ParseM SrcExpr := do
    let mut lhs ← parseUnary
    repeat
      let some (.op o) ← peekTok | break
      let some p := binaryPrec o | break
      if p < minPrec then break
      advanceTok
      lhs := .binary o lhs (← parseBinary (p + 1))
    return lhs

  partial def parseUnary : ParseM SrcExpr := do
    match ← peekTok with
    | some (.op o) =>
      if o ∈ ["!", "-", "~", "+"] then
        advanceTok
        return .unary o (← parseUnary)
      else parsePostfix
    | _ => parsePostfix

  /-- A primary expression and its subscripts and fields (`a[i]`, `params.b`). -/
  partial def parsePostfix : ParseM SrcExpr := do
    let mut e ← parsePrimary
    repeat
      match ← peekTok with
      | some (.op "[") =>
        advanceTok
        let i ← parseExpr
        expectOp "]"
        e := .index e i
      | some (.op o) =>
        unless o == "." || o == "->" do break
        advanceTok
        let some (.ident field) ← peekTok | throw s!"expected a field after `{o}`"
        advanceTok
        let .var name := e | throw s!"a field `{field}` of an expression that is not a variable"
        e := .var (name ++ o ++ field)
      | _ => break
    return e

  partial def parsePrimary : ParseM SrcExpr := do
    match ← peekTok with
    | some (.num v) => advanceTok; return .num v
    | some (.ident "true") => advanceTok; return .bool true
    | some (.ident "false") => advanceTok; return .bool false
    | some (.ident "nullptr") => advanceTok; return .null
    | some (.ident name) =>
      advanceTok
      match ← peekTok with
      | some (.op "(") =>
        advanceTok
        let args ← parseArgs
        if name.startsWith "tensorlean::" then return .ghost (name.drop 12).toString args
        else throw s!"a call of `{name}`: an assert calls only the frontend's ghost terms (`tensorlean::…`)"
      | _ => return .var name
    | some (.op "(") =>
      advanceTok
      let e ← parseExpr
      expectOp ")"
      return e
    | some t => throw s!"unexpected {repr t}"
    | none => throw "an expression expected, found the end"

  /-- A call's arguments after its `(`, through its `)`. -/
  partial def parseArgs : ParseM (List SrcExpr) := do
    if (← peekTok) == some (.op ")") then advanceTok; return []
    let mut args := #[← parseExpr]
    repeat
      match ← peekTok with
      | some (.op ",") => advanceTok; args := args.push (← parseExpr)
      | _ => break
    expectOp ")"
    return args.toList
end

/-- The hint a hint argument (`tensorlean::by_nonlinear()`, …) is. -/
def hintOf : SrcExpr → Except String Hint
  | .ghost "by_bitvector" [] => pure .byBitvector
  | .ghost "by_nonlinear" [] => pure .byNonlinear
  | .ghost "by_gf2" [] => pure .byGf2
  | .ghost "by_induction" [] => pure .byInduction
  | .ghost "cases" conditions => pure (.cases conditions)
  | .ghost "rlimit" [.num n] => if n > 0 then pure (.rlimit n.toNat) else throw "rlimit: a positive number of units"
  | .ghost "expand_reads" [] => pure .expandReads
  | .ghost "for_no_wraps" [] => pure .forNoWraps
  | .ghost "for_structural" [] => pure .forStructural
  | .ghost "for_functional" [] => pure .forFunctional
  | e => throw s!"not a hint: `{e.show}`"

/-- An assert's claim and hints from its arguments' text. -/
def parseAssertArgs (text : String) : Except String (SrcExpr × List Hint) := do
  let toks ← lexC text.toList
  let (args, n) ← ((do
      let mut args := #[← parseExpr]
      repeat
        match ← peekTok with
        | some (.op ",") => advanceTok; args := args.push (← parseExpr)
        | _ => break
      return args) : ParseM (Array SrcExpr)).run toks |>.run 0
  if n != toks.size then throw s!"unexpected {repr toks[n]!} after the assert's arguments"
  let some claim := args[0]? | throw "an assert with no claim"
  return (claim, ← args.toList.drop 1 |>.mapM hintOf)

/-! ## The asserts of a file -/

/-- `cs` with its comments as spaces, its newlines kept (string and character literals kept as they are). -/
def withoutComments (cs : Array Char) : Array Char := Id.run do
  let mut out : Array Char := Array.mkEmpty cs.size
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let d := cs[i + 1]?.getD ' '
    if c == '/' && d == '/' then
      while i < cs.size && cs[i]! != '\n' do
        out := out.push ' '
        i := i + 1
    else if c == '/' && d == '*' then
      out := (out.push ' ').push ' '
      i := i + 2
      while i < cs.size && !(cs[i]! == '*' && cs[i + 1]?.getD ' ' == '/') do
        out := out.push (if cs[i]! == '\n' then '\n' else ' ')
        i := i + 1
      if i < cs.size then
        out := (out.push ' ').push ' '
        i := i + 2
    else if c == '"' || c == '\'' then
      -- (a literal, its escapes kept, through its closing quote)
      out := out.push c
      i := i + 1
      while i < cs.size && cs[i]! != c && cs[i]! != '\n' do
        if cs[i]! == '\\' then
          out := out.push cs[i]!
          i := i + 1
        if i < cs.size then
          out := out.push cs[i]!
          i := i + 1
      if i < cs.size then
        out := out.push cs[i]!
        i := i + 1
    else
      out := out.push c
      i := i + 1
  return out

/-- The asserts of the source file `file`, its text `text`, and the frontend's lines (each assert's lines and the
`#include "tensorlean.h"`), by their numbers in the file as written. -/
def readSourceAsserts (file text : String) : Except String (List SourceAssert × List Nat) := do
  let cs := withoutComments text.toList.toArray
  -- (each character's line, from 1, and each line's first character)
  let (lineOf, lineStart) : Array Nat × Array Nat := Id.run do
    let mut lineOf : Array Nat := Array.mkEmpty cs.size
    let mut lineStart : Array Nat := #[0, 0]
    let mut n := 1
    for h : k in [0:cs.size] do
      lineOf := lineOf.push n
      if cs[k] == '\n' then
        n := n + 1
        lineStart := lineStart.push (k + 1)
    return (lineOf, lineStart)
  let lineEnd (n : Nat) : Nat := (lineStart[n + 1]?.map (· - 1)).getD cs.size
  let lineText (n : Nat) : String := String.ofList (cs.extract (lineStart[n]?.getD cs.size) (lineEnd n)).toList
  let blank (a b : Nat) : Bool := (cs.extract a b).all Char.isWhitespace
  let at_ (k : Nat) : String := s!"{file}:{lineOf[k]?.getD 0}"
  let lineCount := lineStart.size - 1
  let mut found : Array (Nat × Nat × String) := #[]
  let mut frontend : List Nat := []
  for n in [1:lineCount + 1] do
    let t := (lineText n).trimAscii.toString
    if t == "#include \"tensorlean.h\"" || t == "#include <tensorlean.h>" then
      frontend := frontend ++ [n]
  let mut i := 0
  while i < cs.size do
    -- (an identifier starting at `i`)
    if !(cs[i]!.isAlpha || cs[i]! == '_') || (i > 0 && isIdentChar cs[i - 1]!) then
      i := i + 1
      continue
    let mut j := i
    while j < cs.size && isIdentChar cs[j]! do
      j := j + 1
    let name := String.ofList (cs.extract i j).toList
    -- (not an assert, or on a preprocessor line: `#define TENSORLEAN_ASSERT…` is the header's)
    if name != "TENSORLEAN_ASSERT" || (lineText lineOf[i]!).trimAscii.toString.startsWith "#" then
      i := j
      continue
    -- (its arguments, `(` to the matching `)`, then its `;`)
    let mut k := j
    while k < cs.size && cs[k]!.isWhitespace do
      k := k + 1
    if cs[k]?.getD ' ' != '(' then throw s!"{at_ i}: `{name}` without its arguments"
    let open_ := k
    let mut depth := 0
    while k < cs.size do
      if cs[k]! == '(' then depth := depth + 1
      else if cs[k]! == ')' then
        depth := depth - 1
        if depth == 0 then break
      k := k + 1
    if k ≥ cs.size then throw s!"{at_ i}: `{name}`'s arguments not closed"
    let close := k
    k := k + 1
    while k < cs.size && cs[k]!.isWhitespace && cs[k]! != '\n' do
      k := k + 1
    if cs[k]?.getD ' ' != ';' then throw s!"{at_ i}: `{name}(…)` not followed by `;`"
    -- (its lines hold nothing else, so that removing them leaves the unmodified source)
    let first := lineOf[i]!
    let last := lineOf[k]!
    unless blank lineStart[first]! i && blank (k + 1) (lineEnd last) do
      throw s!"{at_ i}: `{name}` shares its line with other code; an assert's lines hold it alone"
    found := found.push (first, last, String.ofList (cs.extract (open_ + 1) close).toList)
    frontend := frontend ++ (List.range (last - first + 1)).map (first + ·)
    i := k + 1
  let mut asserts : List SourceAssert := []
  for (first, last, args) in found do
    let (claim, hints) ← (parseAssertArgs args).mapError (s!"{file}:{first}: " ++ ·)
    -- (its place: the next line that is not the frontend's, in the unmodified file)
    let mut next := last + 1
    while frontend.contains next do next := next + 1
    let some before := unmodifiedLine frontend next | throw s!"{file}:{first}: no line after it"
    -- (the statement's last line: its `;` or a block's `{` outside brackets, from its first character on)
    let stmtEnd : Nat := Id.run do
      let mut depth : Int := 0
      let mut k := lineStart[next]?.getD cs.size
      while k < cs.size do
        let c := cs[k]!
        if c == '(' || c == '[' then depth := depth + 1
        else if c == ')' || c == ']' then depth := depth - 1
        else if depth == 0 && (c == ';' || c == '{' || c == '}') then return lineOf[k]!
        k := k + 1
      return next
    let beforeLast := (unmodifiedLine frontend stmtEnd).getD before
    -- (the line it follows: the last line before it that is not the frontend's nor blank, in the unmodified file)
    let mut prev := first - 1
    while prev > 0 && (frontend.contains prev || (lineText prev).all Char.isWhitespace) do prev := prev - 1
    let after := (unmodifiedLine frontend prev).getD 0
    asserts := asserts ++ [{ file, line := first, lastLine := last, before, beforeText := (lineText next).trimAscii.toString,
                             beforeLast, after, afterText := (lineText prev).trimAscii.toString, claim, hints }]
  return (asserts, frontend.mergeSort)
