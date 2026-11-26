import Bressan.SpeedTiles

/-! # The slow first refinement

Section 2, Step 1 of the companion paper. Let `n ≥ 8` be a multiple of four. Translating the left
halves of the columns of width `1/n` vertically by `1/4` and the right halves by `-1/4` puts the
boundaries of the blue set at the heights `1/4` and `3/4`, which are lines of the grid of squares of
side `1/n`. In each square exactly one vertical half is then blue, and a quarter turn of each square,
in the direction that moves its blue half to the bottom, gives `A_{1/n}` up to the grid lines. A
smoothing of the step profile of the translations has maximum absolute value `1/4` and total
variation at most `C n`, and all the quarter turns run at the same time. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.Speed
open Bressan.Repair Bressan.Chord

/-- A flow that carries `A_1` to `A_{1/n}` up to area `η`, at cost at most `C n`, whose speed has
integral at most `1/4 + C/n`. -/
theorem first_refinement : ∃ C > (0:ℝ), ∀ n : ℕ, 4 ∣ n → 8 ≤ n → ∀ η > (0:ℝ),
    ∃ R : Realized,
      volume.real ((R.map '' quotientStripes 1) ∆ quotientStripes (1/(n:ℝ))) ≤ η ∧
      cost R.flow ≤ C * n ∧ SpeedIntegralBound R.flow (1/4 + C/n) := by
  sorry

end Bressan.Speed
