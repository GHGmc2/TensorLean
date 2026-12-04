module

public import PtxSem.Semantics.WarpStep

@[expose] public section

/-! The fragments of `mma.sync` (`m16n8k16`, f16 and bf16) and of `ldmatrix`, by their tables
(`MmaShape.aAt`, `bAt`, `cAt`; the `ldmatrix` step): finite facts, each over every lane, register and
product (`decide`).

The `kk`-th product of a lane's accumulator `i` takes A's element at the accumulator's row and
column `kk` from lane `4 (l / 4) + kk % 8 / 2` of the warp, its register `2 (kk / 8) + i / 2`, half
`kk % 2` (`SymRegs.mmaLaneA`), and B's at row `kk` and the accumulator's column from lane
`8 (l % 4) + 4 (i % 2) + kk % 8 / 2`, its register `kk / 8`, half `kk % 2` (`SymRegs.mmaLaneB`). A
lane's register `k` from `ldmatrix` (`.x4`, matrix `k` the quadrant `k % 2` down, `k / 2` across) is
A's fragment there: its half `h` A's element `aAt l (2 k + h)`; likewise B's from two matrices. -/

namespace PtxSem.Semantics

/-- A's element of the `kk`-th product of a lane's accumulator `i`, at the lane, register and half
`SymRegs.mmaLaneA` names: the accumulator's row, column `kk`. -/
theorem MmaShape.aAt_mmaLaneA (k16 : Bool) :
    ∀ l, l < 32 → ∀ i, i < 4 → ∀ kk, kk < 16 →
      MmaShape.aAt .m16n8k16 k16 (4 * (l / 4) + kk % 8 / 2) (2 * (2 * (kk / 8) + i / 2) + kk % 2) =
        ((MmaShape.cAt l i).1, kk) := by
  cases k16 <;> decide

/-- B's element of the `kk`-th product of a lane's accumulator `i`, at the lane, register and half
`SymRegs.mmaLaneB` names: row `kk`, the accumulator's column. -/
theorem MmaShape.bAt_mmaLaneB (k16 : Bool) :
    ∀ l, l < 32 → ∀ i, i < 4 → ∀ kk, kk < 16 →
      MmaShape.bAt .m16n8k16 k16 (8 * (l % 4) + 4 * (i % 2) + kk % 8 / 2) (2 * (kk / 8) + kk % 2) =
        (kk, (MmaShape.cAt l i).2) := by
  cases k16 <;> decide

/-- B's element `e = 16 n + kk` as `Check.mmaOperandB` reads it (the lane `4 n + kk % 8 / 2` of the warp, its register
`kk / 8`, half `kk % 2`): row `kk`, column `n`. B's multiplicand as one definition in its element, every column. -/
theorem MmaShape.bAt_operand (k16 : Bool) :
    ∀ e, e < 128 →
      MmaShape.bAt .m16n8k16 k16 (4 * (e / 16) + e % 8 / 2) (2 * (e % 16 / 8) + e % 2) = (e % 16, e / 16) := by
  cases k16 <;> decide

/-- The lanes of the `kk`-th products of a lane's accumulator: A's in the lane's quad, B's in its warp. -/
theorem MmaShape.mmaLanes_quad :
    ∀ l, l < 32 → ∀ i, i < 4 → ∀ kk, kk < 16 →
      (4 * (l / 4) + kk % 8 / 2) / 4 = l / 4 ∧ 8 * (l % 4) + 4 * (i % 2) + kk % 8 / 2 < 32 := by
  decide

/-- `ldmatrix`'s half `h` of register `k` in lane `l` (row `l / 4`, column `2 (l % 4) + h` of matrix
`k`; with `.trans` the column and row swapped), matrix `k` A's quadrant `k % 2` down and `k / 2`
across: A's fragment element `2 k + h`. -/
theorem MmaShape.aAt_ldmatrix (k16 : Bool) :
    ∀ l, l < 32 → ∀ k, k < 4 → ∀ h, h < 2 →
      MmaShape.aAt .m16n8k16 k16 l (2 * k + h) = (8 * (k % 2) + l / 4, 8 * (k / 2) + 2 * (l % 4) + h) := by
  cases k16 <;> decide

/-- `ldmatrix`'s half `h` of register `k` (matrix `k` B's rows `8 k` on, read row by row of B's
transpose): B's fragment element `2 k + h`. -/
theorem MmaShape.bAt_ldmatrix (k16 : Bool) :
    ∀ l, l < 32 → ∀ k, k < 2 → ∀ h, h < 2 →
      MmaShape.bAt .m16n8k16 k16 l (2 * k + h) = (8 * k + 2 * (l % 4) + h, l / 4) := by
  cases k16 <;> decide

/-- The accumulators of a lane: their rows and columns, `i` the row group `i / 2` and the column's
low bit `i % 2`. -/
theorem MmaShape.cAt_spec :
    ∀ l, l < 32 → ∀ i, i < 4 → MmaShape.cAt l i = (l / 4 + 8 * (i / 2), 2 * (l % 4) + i % 2) := by
  decide

end PtxSem.Semantics
