module

public import PtxSem.Symbolic.SymTerm

@[expose] public section

/-! Terms without a rounding: a symbol whose hardware result can differ from the semantics' (a float
instruction's, a fold's call, a read or a wgmma multiplicand's element kept as a call) rounds; a term none of whose symbols rounds has its
hardware value its exact one (`ErrorBound.hwVal_eq_evalVal`). The error analysis reads its leaves and
conditions by it; the events put in place the reads whose definitions round nothing (`KernelEvents`). -/

namespace PtxSem.Symbolic

/-- Whether a symbol's hardware result can differ from the semantics': a float instruction's. -/
def Fn1.rounds : Fn1 → Bool
  | .cvtData _ _ (.flt _) _ _ _ | .fun1 .. | .cvtFromF8x2 _ => true
  | _ => false

def Fn2.rounds : Fn2 → Bool
  -- (a fold's call too: the hardware's run of the loop rounds at each step, `Fn2.hwEval`'s value its; a read
  -- kept as a call, its definition's hardware value)
  | .fbin .. | .cvtPack _ | .cvtToF8x2 _ | .mmaAcc | .mmaSum | .carried .. | .readOf .. => true
  | _ => false

def Fn3.rounds : Fn3 → Bool
  -- (a wgmma multiplicand's element kept as a call too: its definition's hardware value, `Var.wgElemHwAt`)
  -- (a mixed-precision `fma` too, `fma.rn.f32.bf16`: one rounding to its result's format, `Fn3.hwEval`'s)
  | .ffma .. | .ffmaMix .. | .wgElemOf .. => true
  -- (a read family's call: its definition's hardware value, `Var.familyHwAt`, as a read's call, `Fn2.rounds`)
  | .familyReadOf .. => true
  -- (a tensor core's sum, `RedOp.msum`, or Blackwell `tcgen05.mma` TMEM loop sum, `RedOp.radd`: their f32 tensor-core
  -- accumulations in the hardware's reading; the other reductions fold integers or predicates)
  | .reduce .msum _ | .reduce .radd _ => true
  | _ => false

/-- `noRounding`, each shared subterm visited once (`SymTerm.memo`): a term shares its subterms, and
walked as a tree it may be exponentially larger. -/
def SymTerm.noRoundingShared (x : SymTerm) : Bool :=
  (go x).run' {}
where
  go (x : SymTerm) : StateM (SymTerm.Memo Bool) Bool := match x with
    | .app1 f a => SymTerm.memo x do pure (!f.rounds && (← go a))
    | .app2 f a b => SymTerm.memo x do pure (!f.rounds && (← go a) && (← go b))
    | .app3 f a b c => SymTerm.memo x do pure (!f.rounds && (← go a) && (← go b) && (← go c))
    | _ => pure true

/-- No symbol of the term rounds: its hardware value is its exact one (`hwVal_eq_evalVal`). -/
@[implemented_by SymTerm.noRoundingShared]
def SymTerm.noRounding : SymTerm → Bool
  | .app1 f a => !f.rounds && a.noRounding
  | .app2 f a b => !f.rounds && a.noRounding && b.noRounding
  | .app3 f a b c => !f.rounds && a.noRounding && b.noRounding && c.noRounding
  | _ => true

end PtxSem.Symbolic
