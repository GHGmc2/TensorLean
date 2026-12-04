import Mathlib.Order.Notation

/-!
# Call syntax

As in PyTorch:
* `f(a, b, …)`, with no space before `(`, is the application `f a b …`, and a named argument
  `f(x, neginf := 0)` is `f x (neginf := 0)`;
* `~m` is the complement of a mask `m`, `true` where `m` is `false`.

Both hold where `Spec` is open.
-/

namespace Spec

/-- A named argument `name := v` of a call. -/
syntax callNamedArg := ident " := " term

/-- `f(a, b, name := v)`, with no space before `(`: the application `f a b (name := v)`. -/
scoped syntax:max (name := callStyle) (priority := high)
  ident noWs "(" (atomic(callNamedArg) <|> term),+ ")" : term

scoped macro_rules
  | `($f:ident($args,*)) => do
    let args : Array (Lean.TSyntax `term) ← args.getElems.mapM fun a => match a with
      | `(callNamedArg| $x:ident := $v) => do
        let named ← `(Lean.Parser.Term.namedArgument| ($x := $v))
        pure ⟨named.raw⟩
      | _ => pure ⟨a⟩
    `($f $args*)

/-- `~m`: the complement of a mask `m`. -/
scoped prefix:max "~" => compl

end Spec
