import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A sum a loop carries

A loop that adds a contribution to a value at each iteration (a fold of the sum form,
`Check/Loops/FoldInvariant.lean`): exactly `exact (k + 1) = exact k + c(k)`; on the hardware each
step's result is off the exact step from where it is, `hardware k + c(k)`, by at most `stepRel` of
the step's magnitude plus `stepAbs`, the magnitude `|hardware k|` plus `termSum k`, the step's terms'
`Σ |·|` (`|c(k)| ≤ termSum k`). After `n` steps:

```
|hardware n - exact n| ≤ (1 + stepRel)^n · initErr
                         + ((1 + stepRel)^n - 1) · (initSize + Σ_{k < n} termSum k)
                         + n · (1 + stepRel)^n · stepAbs
```

the error carried in from the start grown by each step, and the steps' errors relative to the terms'
magnitudes, not to the sum: a sum that cancels keeps them (a GEMM's `|A| |B|`).
-/

namespace ErrorBound

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The exact sum after `n` steps is at most the start's magnitude and the steps' terms'. -/
theorem abs_sumFold_le (n : ℕ) (exact termSum : ℕ → 𝕜) (initSize : 𝕜) (hinit : |exact 0| ≤ initSize)
    (hterm : ∀ k < n, |exact (k + 1) - exact k| ≤ termSum k) :
    |exact n| ≤ initSize + ∑ k ∈ Finset.range n, termSum k := by
  induction n with
  | zero => simpa using hinit
  | succ n ih =>
    have ih := ih fun k hk => hterm k (by omega)
    have hstep := hterm n (by omega)
    have : |exact (n + 1)| ≤ |exact n| + |exact (n + 1) - exact n| := by
      have := abs_add_le (exact n) (exact (n + 1) - exact n)
      rwa [add_sub_cancel] at this
    rw [Finset.sum_range_succ]
    linarith

/-- A sum carried through `n` steps, each step's error at most `stepRel` of its magnitude plus
`stepAbs`: its error grows from the start's `initErr` by `1 + stepRel` a step, and adds the steps'
errors relative to the terms' magnitudes. -/
theorem sumFold_error (n : ℕ) (exact hardware termSum : ℕ → 𝕜) (initErr initSize stepRel stepAbs : 𝕜)
    (hrel : 0 ≤ stepRel) (habs : 0 ≤ stepAbs)
    (hinitErr : |hardware 0 - exact 0| ≤ initErr) (hinitSize : |exact 0| ≤ initSize)
    (hterm : ∀ k < n, |exact (k + 1) - exact k| ≤ termSum k)
    (hstep : ∀ k < n, |hardware (k + 1) - (hardware k + (exact (k + 1) - exact k))| ≤
      stepRel * (|hardware k| + termSum k) + stepAbs) :
    |hardware n - exact n| ≤ (1 + stepRel) ^ n * initErr
      + ((1 + stepRel) ^ n - 1) * (initSize + ∑ k ∈ Finset.range n, termSum k)
      + n * (1 + stepRel) ^ n * stepAbs := by
  induction n with
  | zero => simpa using hinitErr
  | succ n ih =>
    have ih := ih (fun k hk => hterm k (by omega)) (fun k hk => hstep k (by omega))
    set grow := 1 + stepRel with hgrow
    set size := initSize + ∑ k ∈ Finset.range n, termSum k with hsize
    have hterms : 0 ≤ termSum n := le_trans (abs_nonneg _) (hterm n (by omega))
    -- the hardware's sum at `n` within the exact one's magnitude plus its error
    have hexact := abs_sumFold_le n exact termSum initSize hinitSize fun k hk => hterm k (by omega)
    have hhardware : |hardware n| ≤ size + |hardware n - exact n| := by
      have := abs_add_le (hardware n - exact n) (exact n)
      rw [sub_add_cancel] at this
      linarith
    -- this step's error and the error carried in
    have htri : |hardware (n + 1) - exact (n + 1)| ≤
        |hardware (n + 1) - (hardware n + (exact (n + 1) - exact n))| + |hardware n - exact n| := by
      have := abs_add_le (hardware (n + 1) - (hardware n + (exact (n + 1) - exact n))) (hardware n - exact n)
      rw [show hardware (n + 1) - (hardware n + (exact (n + 1) - exact n)) + (hardware n - exact n) =
        hardware (n + 1) - exact (n + 1) by ring] at this
      exact this
    have hcur := hstep n (by omega)
    have hgrow1 : 1 ≤ grow := by linarith
    have hpow : 1 ≤ grow ^ n := one_le_pow₀ hgrow1
    have hpow1 : grow ≤ grow ^ (n + 1) := by
      rw [pow_succ]; nlinarith
    have hpowSucc : grow ^ (n + 1) = grow ^ n * grow := pow_succ grow n
    rw [Finset.sum_range_succ, ← add_assoc, ← hsize]
    push_cast
    -- `(1 + ρ) E + ρ (size + G) + α ≤ B(n + 1)`, the `size` terms equal
    have herr : |hardware (n + 1) - exact (n + 1)| ≤
        grow * |hardware n - exact n| + stepRel * (size + termSum n) + stepAbs := by
      nlinarith [abs_nonneg (hardware n - exact n)]
    have hE := abs_nonneg (hardware n - exact n)
    have hrelGrow : stepRel * termSum n ≤ (grow ^ (n + 1) - 1) * termSum n := by
      apply mul_le_mul_of_nonneg_right _ hterms; linarith
    have habsGrow : stepAbs ≤ grow ^ (n + 1) * stepAbs := by
      nlinarith [hpow1]
    have hsizeTerm : grow * ((grow ^ n - 1) * size) + stepRel * size = (grow ^ (n + 1) - 1) * size := by
      rw [hpowSucc, hgrow]; ring
    calc |hardware (n + 1) - exact (n + 1)|
        ≤ grow * |hardware n - exact n| + stepRel * (size + termSum n) + stepAbs := herr
      _ ≤ grow * (grow ^ n * initErr + (grow ^ n - 1) * size + n * grow ^ n * stepAbs)
            + stepRel * (size + termSum n) + stepAbs := by
          have := mul_le_mul_of_nonneg_left ih (by linarith : (0 : 𝕜) ≤ grow)
          linarith
      _ ≤ grow ^ (n + 1) * initErr + (grow ^ (n + 1) - 1) * (size + termSum n)
            + (n + 1) * grow ^ (n + 1) * stepAbs := by
          rw [hpowSucc] at hrelGrow habsGrow ⊢
          nlinarith [hsizeTerm]

end ErrorBound
