module

public import PtxSem.Symbolic.SymTerm

public section

/-! Rewriting terms by rules. A rule rewrites a term at its root, or does not apply; the engine
rewrites a term bottom up, each shared subterm once, by the rules a caller gives (the rule sets:
`Simplify.Lanes`, …).

A rule is sound under a context when, for every valuation that meets the context (each variable in
its range), wherever the term has a value the rewritten term has that value:
`∀ env, ctx.Holds env → x.eval env = some v → (rule.rewrite ctx x).eval env = some v`. Each rule is
to be proved so, one by one; none is yet.

The engine is sound where its rules are, given four things of its own:
1. a term's value is its root's operation on its operands' values, so an operand rewritten to one of
   the same value keeps the term's (`eval` is compositional; a choice reads only the operand it takes);
2. it rebuilds a term through `mk1`, `mk2`, `mk3`, which keep its value (`eval_mk2`, `eval_mk3`): for a
   predicate operation only where its operands are conditions, so a rule never makes a condition
   (0 or 1) a term of other values;
3. one context for the whole term: a rule assumes only what holds at every subterm (the variables'
   ranges), never a condition of the branch it is in;
4. a subterm's result is reused only for the same object under the same context (the table is one
   term's, keyed by its subterms' objects, never iterated). -/

namespace PtxSem.Symbolic

/-- What every valuation the rewritten terms are read under meets: each variable `ranges` gives within
its interval `[lo, hi]` of naturals. -/
structure SymSimplifyContext where
  ranges : Var → Option (Nat × Nat) := fun _ => none
  /-- the loops' folds (by site and register) whose values the rewriting may take finite reals (shown
  so by their closed forms) -/
  finiteFolds : List (Nat × Nat × Nat) := []
  /-- the loops' folds shown finite from an iteration on: a call at an iteration count at least that finite -/
  finiteFoldsFrom : List ((Nat × Nat × Nat) × Nat) := []
  /-- the loops' folds finite or `-∞` at every iteration -/
  negInfFolds : List (Nat × Nat × Nat) := []
  /-- the variables' ranges `pre` and the case give (parameters): a fold's call's iteration count's lower bound -/
  iterationRanges : Var → Option (Nat × Nat) := fun _ => none
  /-- terms the statement's precondition shows positive (a parameter scale `0 < s`) -/
  positiveTerms : List SymTerm := []
  /-- terms shown finite (a max over a range shown not empty) -/
  finiteTerms : List SymTerm := []
  /-- conditions known true where the term is read (the element's decisions' true ones, `Finites.holds`) -/
  holdTerms : List SymTerm := []
  /-- the cells of memory at launch, decoded (`decodeFloat F (initCell a)`), the rewriting may take
  finite reals: those in input views of reals (an input of `WithBot` or `WithTop` elements may be
  `-∞` or `+∞`) -/
  finiteCells : List SymTerm := []
  /-- whether a cell of memory at launch, decoded, is in an input view of reals (its address lifts to
  one): decided where the cell is met, whatever rewriting made the term around it -/
  finiteCell : SymTerm → Bool := fun _ => false

/-- A rewrite at the root of a term: its name, and the term rewritten where the rule applies. -/
structure SymRewriteRule where
  name    : String
  rewrite : SymSimplifyContext → SymTerm → Option SymTerm

/-- A node by its operation and its operands' objects (or a leaf as it is): how the engine finds a node
it has built already. -/
inductive SymNodeKey where
  | leaf (x : SymTerm)
  | n1 (f : Fn1) (a : USize)
  | n2 (f : Fn2) (a b : USize)
  | n3 (f : Fn3) (a b c : USize)
  deriving BEq, Hashable

/-- `PTXSEM_RULE_TRACE` set to a text: each rewrite whose term or result shows it in their tops (`preview`, six levels)
printed on stderr with its rule, `rule	<engine>	<rule>	<term>	=>	<result>` (a diagnostic: which rule takes a term
where, two rules undoing each other). -/
initialize ruleTraceText : Option String ← IO.getEnv "PTXSEM_RULE_TRACE"

/-- `y`, rule `name`'s rewrite of `x` (`engine`'s), said where `PTXSEM_RULE_TRACE`'s text shows in either (`ruleTraceText`). -/
def ruleTraced (engine name : String) (x y : SymTerm) : SymTerm :=
  match ruleTraceText with
  | some t =>
    let (px, py) := (x.preview, y.preview)
    if (px.splitOn t).length > 1 || (py.splitOn t).length > 1 then
      dbgTrace s!"rule\t{engine}\t{name}\t{px}\t=>\t{py}" fun _ => y
    else y
  | none => y

namespace SymTerm

/-- Exact nodes retained across related transformations. All canonical nodes are owned by `nodes`,
so their operand addresses and `owned` addresses cannot be reused while this pool exists. -/
structure SharedNodes where
  nodes : Std.HashMap SymNodeKey SymTerm := {}
  owned : Std.HashSet USize := {}

/-- Share structurally equal nodes with earlier terms in `pool`, without rewriting or folding.
This restores sharing between separately prepared definitions and different substitutions that
produce equal fragments. Already canonical subtrees need no traversal. No context or semantic
equivalence is used: operation, binder levels and canonical operands must all be identical. -/
partial def shareNodes (x : SymTerm) (pool : SharedNodes := {}) : SymTerm × SharedNodes :=
  let (r, (_, pool)) := (go x).run ({}, pool)
  (r, pool)
where
  go (x : SymTerm) : StateM (Memo SymTerm × SharedNodes) SymTerm := do
    if (← get).2.owned.contains x.addr then return x
    if let some (_, r) := (← get).1[x.addr]? then return r
    let y ← match x with
      | .app1 f a => do
        let a' ← go a
        pure (if a'.addr == a.addr then x else .app1 f a')
      | .app2 f a b => do
        let a' ← go a
        let b' ← go b
        pure (if a'.addr == a.addr && b'.addr == b.addr then x else .app2 f a' b')
      | .app3 f a b c => do
        let a' ← go a
        let b' ← go b
        let c' ← go c
        pure (if a'.addr == a.addr && b'.addr == b.addr && c'.addr == c.addr then x else .app3 f a' b' c')
      | x => pure x
    let key := match y with
      | .app1 f a => SymNodeKey.n1 f a.addr
      | .app2 f a b => SymNodeKey.n2 f a.addr b.addr
      | .app3 f a b c => SymNodeKey.n3 f a.addr b.addr c.addr
      | y => SymNodeKey.leaf y
    let r := ((← get).2.nodes[key]?).getD y
    modify fun (memo, pool) =>
      (memo.insert x.addr (x, r), { nodes := pool.nodes.insert key r, owned := pool.owned.insert r.addr })
    return r

/-- The state of a pass of `simplifyByRules`: each term rewritten (by its object and its context), with the term
(kept, its object's address not reused), and each node built (one object per operation on the same operands). -/
abbrev SimplifyMemo := Std.HashMap (USize × UInt64) (SymTerm × SymTerm) × Std.HashMap SymNodeKey SymTerm

/-- `simplifyByRules` from state `st`, with the state after it: a caller's terms rewritten in one pass, a
subterm they share once, one object (`IntEnc.encodeSym`'s idioms). -/
partial def simplifyByRulesFrom (rules : List SymRewriteRule) (ctx : SymSimplifyContext) (x : SymTerm)
    (st : SimplifyMemo) (fuel : Nat := 8) : SymTerm × SimplifyMemo :=
  (go ctx 0 x).run st
where
  go (ctx : SymSimplifyContext) (ck : UInt64) (x : SymTerm) :
      StateM (Std.HashMap (USize × UInt64) (SymTerm × SymTerm) × Std.HashMap SymNodeKey SymTerm) SymTerm := do
    if let some (_, r) := (← get).1[(x.addr, ck)]? then return r
    let mut y ← rebuild ctx ck x
    for _ in [0:fuel] do
      match rules.findSome? (fun r => (r.rewrite ctx y).map (r.name, ·)) with
      | some (name, z) => y ← rebuild ctx ck (ruleTraced "eq" name y z)
      | none => break
    modify fun (m, s) => (m.insert (x.addr, ck) (x, y), s)
    pure y
  rebuild (ctx : SymSimplifyContext) (ck : UInt64) (x : SymTerm) :
      StateM (Std.HashMap (USize × UInt64) (SymTerm × SymTerm) × Std.HashMap SymNodeKey SymTerm) SymTerm := do
    match x with
    | .app1 f a => shared (mk1 f (← go ctx ck a))
    | .app2 f a b => shared (mk2 f (← go ctx ck a) (← go ctx ck b))
    | .app3 f@(.reduce _ k) lo hi body =>
      let (lo, hi) := (← go ctx ck lo, ← go ctx ck hi)
      -- (its body where its index is in its range: the context's ranges with it, a context of its own)
      let (ctx', ck') := match lo, hi with
        | .const a, .const b =>
          if 0 ≤ a && a < b then
            ({ ctx with ranges := fun v => if v == .bound k then some (a.toNat, (b - 1).toNat) else ctx.ranges v },
              mixHash ck (hash (k, a, b)))
          else (ctx, ck)
        | _, _ => (ctx, ck)
      shared (mk3 f lo hi (← go ctx' ck' body))
    | .app3 f a b c => shared (mk3 f (← go ctx ck a) (← go ctx ck b) (← go ctx ck c))
    | x => shared x
  /-- the node built already of `y`'s operation on its operands, else `y` -/
  shared (y : SymTerm) : StateM (Std.HashMap (USize × UInt64) (SymTerm × SymTerm) × Std.HashMap SymNodeKey SymTerm) SymTerm := do
    let key : SymNodeKey := match y with
      | .app1 f a => .n1 f a.addr
      | .app2 f a b => .n2 f a.addr b.addr
      | .app3 f a b c => .n3 f a.addr b.addr c.addr
      | y => .leaf y
    if let some z := (← get).2[key]? then return z
    modify fun (m, s) => (m, s.insert key y)
    pure y

/-- `x` rewritten by `rules` under `ctx`, bottom up: each node's operands rewritten first and the node
rebuilt from them, then the first rule that applies at the node, at most `fuel` times, the result's
operands rewritten in turn (a rule's result may be a new term); a reduction's body under its index's
range where its bounds are constants (`lo ≤ k < hi`, a rule's ranges then the body's index's too). Each
shared subterm once in each such context; the result shares its equal subterms (a node of one operation
on the same operands is one object), as a term rebuilt along several paths (`replace`) does not. -/
def simplifyByRules (rules : List SymRewriteRule) (ctx : SymSimplifyContext) (x : SymTerm)
    (fuel : Nat := 8) : SymTerm :=
  (x.simplifyByRulesFrom rules ctx ({}, {}) fuel).1

end SymTerm
end PtxSem.Symbolic
