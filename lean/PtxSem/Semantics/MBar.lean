module

@[expose] public section

/-! mbarrier object (`.layout::v0`) and its state transitions. -/

namespace PtxSem.Semantics

/-- `phase` is the full phase number (ghost); hardware exposes only its parity. -/
structure MBar where
  phase    : Nat
  pending  : Nat
  expected : Nat
  tx       : Int
  deriving Repr, DecidableEq

namespace MBar

/-- Bound on arrival counts and on `|tx|` for `.layout::v0` (Table 43): 2^20 − 1. -/
def countMax : Nat := 2 ^ 20 - 1

/-- Fresh object with `count` expected arrivals (§9.7.15.16.12). -/
def init (count : Nat) : MBar := ⟨0, count, count, 0⟩

/-- expect-tx (§9.7.15.16.6.1). -/
def expectTx (m : MBar) (c : Nat) : MBar := { m with tx := m.tx + c }

/-- Phase completion (§9.7.15.16.8). -/
def tryComplete (m : MBar) : MBar :=
  if m.pending = 0 ∧ m.tx = 0 then { m with phase := m.phase + 1, pending := m.expected } else m

/-- arrive-on with count `c` (§9.7.15.16.9); callers require `c ≤ pending`. -/
def arrive (m : MBar) (c : Nat := 1) : MBar := tryComplete { m with pending := m.pending - c }

/-- complete-tx (§9.7.15.16.6.2): `tx −= c`, which may complete the phase. -/
def completeTx (m : MBar) (c : Nat) : MBar := tryComplete { m with tx := m.tx - c }

/-- `waitComplete` of `try_wait.parity` (§9.7.15.16.19). -/
def parityComplete (m : MBar) (parity : Nat) : Bool := m.phase % 2 != parity % 2

theorem arrive_last (m : MBar) (h1 : m.pending = 1) (h2 : m.tx = 0) :
    m.arrive.phase = m.phase + 1 ∧ m.arrive.pending = m.expected := by
  simp [arrive, tryComplete, h1, h2]

theorem arrive_not_last (m : MBar) (h : 1 < m.pending) : m.arrive.phase = m.phase := by
  have : m.pending - 1 ≠ 0 := by omega
  simp [arrive, tryComplete, this]

theorem wait_after_last_arrive (m : MBar) (h1 : m.pending = 1) (h2 : m.tx = 0) :
    m.arrive.parityComplete m.phase = true := by
  simp only [parityComplete, (arrive_last m h1 h2).1, bne_iff_ne, ne_eq]
  omega

theorem wait_before_complete (m : MBar) : m.parityComplete m.phase = false := by
  simp [parityComplete]

end MBar

end PtxSem.Semantics
