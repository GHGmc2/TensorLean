import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Function.Iterate

/-!
# Random numbers

Triton's counter-based generator (`triton.language.random`): Philox-4x32 with a 64-bit seed as
the key. A random stream is a pure function of the seed and the counters.
-/

namespace Spec.Tensor

/-- `philox(seed, c0, c1, c2, c3, n_rounds)` with 32-bit counters: `n_rounds` Philox rounds on the
counters `c`, keyed by the low and high halves of `seed`. -/
def philox (rounds : ℕ) (seed : BitVec 64) (c : Fin 4 → BitVec 32) : Fin 4 → BitVec 32 :=
  let mulhi (a b : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (a.toNat * b.toNat / 2 ^ 32)
  let A : BitVec 32 := 0xD2511F53
  let B : BitVec 32 := 0xCD9E8D57
  let round : (BitVec 32 × BitVec 32) × (Fin 4 → BitVec 32) →
      (BitVec 32 × BitVec 32) × (Fin 4 → BitVec 32) := fun ⟨⟨k0, k1⟩, c⟩ =>
    (⟨k0 + 0x9E3779B9, k1 + 0xBB67AE85⟩,
      ![mulhi B (c 2) ^^^ c 1 ^^^ k0, B * c 2, mulhi A (c 0) ^^^ c 3 ^^^ k1, A * c 0])
  (round^[rounds] (⟨seed.extractLsb' 0 32, seed.extractLsb' 32 32⟩, c)).2

end Spec.Tensor
