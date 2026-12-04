module

public import PtxSem.Symbolic.SymTerm

@[expose] public section

/-!
# Exact-Math Reading of Compiled PTX Transcendental Idioms (`PtxSem.Symbolic.ReadExp`)

Pure, zero-`Check`, zero-SMT `SymTerm` rewrite that maps compiled PTX base-2 idioms
(`ex2(t · fp32(log₂ e))` → `exp t`, `lg2(t) · fp32(ln 2)` → `log t`,
`fma(lg2(t), fp32(ln 2), d)` → `log t + d`) to their exact mathematical counterparts.
Used by both `ProofCore` Numerics proofs (`SymTerm.exactVal`) and `Check.KernelEvents`.
-/

namespace PtxSem.Symbolic

/-- fp32's `log2 e` (`0f3FB8AA3B`), which a compiler multiplies by before `ex2` for `exp`. -/
def fp32Log2e : ℤ := 0x3FB8AA3B

/-- fp32's `ln 2` (`0f3F317218`), which a compiler multiplies `lg2`'s result by for `log` (`__logf`). -/
def fp32Ln2 : ℤ := 0x3F317218

/-- `readExp`, each shared subterm read once: the result shares as `x` does. -/
def readExpShared (x : SymTerm) : SymTerm :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (SymTerm.Memo SymTerm) SymTerm := match x with
    | .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) t (.const c)) => SymTerm.memo x do
      if c = fp32Log2e then pure (.app1 (.fun1 .exp m .f32) (← go t))
      else pure (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (← go t) (.const c)))
    | .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) t) => SymTerm.memo x do
      if c = fp32Log2e then pure (.app1 (.fun1 .exp m .f32) (← go t))
      else pure (.app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) (← go t)))
    | .app2 (.fbin .mul m .f32) (.app1 (.fun1 .lg2 m' .f32) t) (.const c) => SymTerm.memo x do
      if c = fp32Ln2 then pure (.app1 (.fun1 .log m' .f32) (← go t))
      else pure (.app2 (.fbin .mul m .f32) (.app1 (.fun1 .lg2 m' .f32) (← go t)) (.const c))
    | .app2 (.fbin .mul m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) t) => SymTerm.memo x do
      if c = fp32Ln2 then pure (.app1 (.fun1 .log m' .f32) (← go t))
      else pure (.app2 (.fbin .mul m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) (← go t)))
    | .app3 (.ffma m .f32) (.app1 (.fun1 .lg2 m' .f32) t) (.const c) d => SymTerm.memo x do
      if c = fp32Ln2 then pure (.app2 (.fbin .add m .f32) (.app1 (.fun1 .log m' .f32) (← go t)) (← go d))
      else pure (.app3 (.ffma m .f32) (.app1 (.fun1 .lg2 m' .f32) (← go t)) (.const c) (← go d))
    | .app3 (.ffma m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) t) d => SymTerm.memo x do
      if c = fp32Ln2 then pure (.app2 (.fbin .add m .f32) (.app1 (.fun1 .log m' .f32) (← go t)) (← go d))
      else pure (.app3 (.ffma m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) (← go t)) (← go d))
    | .app1 g a => SymTerm.memo x do
      let fromMultiple ← match g with
        | .fun1 .ex2 m .f32 => do
          match ← log2e a with
          | some (z, true) => pure (some (SymTerm.app1 (.fun1 .exp m .f32) z))
          | _ => pure none
        | _ => pure none
      match fromMultiple with
      | some y => pure y
      | none =>
        let a' ← go a
        pure (if a'.addr == a.addr then x else .app1 g a')
    | .app2 g a b => SymTerm.memo x do
      let a' ← go a
      let b' ← go b
      pure (if a'.addr == a.addr && b'.addr == b.addr then x else .app2 g a' b')
    | .app3 g a b c => SymTerm.memo x do
      let a' ← go a
      let b' ← go b
      let c' ← go c
      pure (if a'.addr == a.addr && b'.addr == b.addr && c'.addr == c.addr then x else .app3 g a' b' c')
    | x => pure x
  /-- `SymTerm.log2eMultiple`, its terms read by `go` -/
  log2e (t : SymTerm) : StateM (SymTerm.Memo SymTerm) (Option (SymTerm × Bool)) := match t with
    | .app2 (.fbin .mul _ .f32) u (.const c) => if c = fp32Log2e then do pure (some (← go u, true)) else pure none
    | .app2 (.fbin .mul _ .f32) (.const c) u => if c = fp32Log2e then do pure (some (← go u, true)) else pure none
    | .app2 (.fbin .sub m .f32) a b => do
      match ← log2e a, ← log2e b with
      | some (a', ka), some (b', kb) => pure (some (.app2 (.fbin .sub m .f32) a' b', ka || kb))
      | _, _ => pure none
    | .app2 (.fbin .add m .f32) a b => do
      match ← log2e a, ← log2e b with
      | some (a', ka), some (b', kb) => pure (some (.app2 (.fbin .add m .f32) a' b', ka || kb))
      | _, _ => pure none
    | .app3 .selp c a b => do
      match ← log2e a, ← log2e b with
      | some (a', ka), some (b', kb) => pure (some (.app3 .selp (← go c) a' b', ka || kb))
      | _, _ => pure none
    | .const 0 => pure (some (.const 0, false))
    | _ => pure none

/-- `readExp` through a table shared by several walks (`readExpShared`'s walk, the table given): each
subterm read once over all of them. -/
def readExpWith (x : SymTerm) : StateM (SymTerm.Memo SymTerm) SymTerm :=
  readExpShared.go x

mutual
/-- A value's term read as the math the kernel computes: `ex2(t · fp32(log2 e))` (either way round) as
`exp t` (`FUn.exp`), `lg2(t) · fp32(ln 2)` as `log t` (`FUn.log`, `__logf`; a fused multiply-add's
product too: `fma(lg2(t), fp32(ln 2), d)` as `log t + d`), the constant the
compiler rounds read as the number it stands for. -/
@[implemented_by readExpShared]
def SymTerm.readExp : SymTerm → SymTerm
  | .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) t (.const c)) =>
    if c = fp32Log2e then .app1 (.fun1 .exp m .f32) t.readExp
    else .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) t.readExp (.const c))
  | .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) t) =>
    if c = fp32Log2e then .app1 (.fun1 .exp m .f32) t.readExp
    else .app1 (.fun1 .ex2 m .f32) (.app2 (.fbin .mul m' .f32) (.const c) t.readExp)
  | .app2 (.fbin .mul m .f32) (.app1 (.fun1 .lg2 m' .f32) t) (.const c) =>
    if c = fp32Ln2 then .app1 (.fun1 .log m' .f32) t.readExp
    else .app2 (.fbin .mul m .f32) (.app1 (.fun1 .lg2 m' .f32) t.readExp) (.const c)
  | .app2 (.fbin .mul m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) t) =>
    if c = fp32Ln2 then .app1 (.fun1 .log m' .f32) t.readExp
    else .app2 (.fbin .mul m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) t.readExp)
  | .app3 (.ffma m .f32) (.app1 (.fun1 .lg2 m' .f32) t) (.const c) d =>
    if c = fp32Ln2 then .app2 (.fbin .add m .f32) (.app1 (.fun1 .log m' .f32) t.readExp) d.readExp
    else .app3 (.ffma m .f32) (.app1 (.fun1 .lg2 m' .f32) t.readExp) (.const c) d.readExp
  | .app3 (.ffma m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) t) d =>
    if c = fp32Ln2 then .app2 (.fbin .add m .f32) (.app1 (.fun1 .log m' .f32) t.readExp) d.readExp
    else .app3 (.ffma m .f32) (.const c) (.app1 (.fun1 .lg2 m' .f32) t.readExp) d.readExp
  | .app1 g a =>
    match g, a.log2eMultiple with
    | .fun1 .ex2 m .f32, some (z, true) => .app1 (.fun1 .exp m .f32) z
    | _, _ => .app1 g a.readExp
  | .app2 g a b => .app2 g a.readExp b.readExp
  | .app3 g a b c => .app3 g a.readExp b.readExp c.readExp
  | x => x

/-- `t` over fp32's `log2 e`, read (`readExp`), where the PTX's `t` is a multiple of it. -/
def SymTerm.log2eMultiple : SymTerm → Option (SymTerm × Bool)
  | .app2 (.fbin .mul _ .f32) t (.const c) => if c = fp32Log2e then some (t.readExp, true) else none
  | .app2 (.fbin .mul _ .f32) (.const c) t => if c = fp32Log2e then some (t.readExp, true) else none
  | .app2 (.fbin .sub m .f32) a b =>
    match a.log2eMultiple, b.log2eMultiple with
    | some (a', ka), some (b', kb) => some (.app2 (.fbin .sub m .f32) a' b', ka || kb)
    | _, _ => none
  | .app2 (.fbin .add m .f32) a b =>
    match a.log2eMultiple, b.log2eMultiple with
    | some (a', ka), some (b', kb) => some (.app2 (.fbin .add m .f32) a' b', ka || kb)
    | _, _ => none
  | .app3 .selp c a b =>
    match a.log2eMultiple, b.log2eMultiple with
    | some (a', ka), some (b', kb) => some (.app3 .selp c.readExp a' b', ka || kb)
    | _, _ => none
  | .const 0 => some (.const 0, false)
  | _ => none
end

end PtxSem.Symbolic
