import Bressan.SpeedTiles

/-! # The flow of Theorem 1 of the four-page paper has bounded speed

Section 2, Step 2 of the companion paper. The flow of Theorem 1 of the four-page paper can be
chosen with `𝒱 ≤ C (B + J)`, independently of the area error. The shears contribute at most `B`.
At the width `ℓ` the quarter turns of a column run at the same time in all its rows, and so do the
half-turns of rectangles that perform one exchange of strips; this does not change the cost. Every
square and rectangle has sides at most `2ℓ`, so these motions contribute at most `C ℓ` for each
column, and at most `C J` over the `1/ℓ` columns of each of the `J` widths. The translations of the
last two columns at each width contribute `O(1)`. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.Speed
open Bressan.Repair Bressan.Chord

/-- Theorem 1 of the four-page paper with a bound on the integral of the speed. -/
theorem band_speed : ∃ C > (0:ℝ), ∀ B J : ℕ, 8 ≤ B → 4 ∣ B → 1 ≤ J → ∀ η > (0:ℝ),
    ∃ R : Realized,
      volume.real ((R.map '' quotientStripes 1) ∆ quotientStripes (1/((B^J:ℕ):ℝ))) ≤ η ∧
      cost R.flow ≤ C * (B + J) ∧ SpeedIntegralBound R.flow (C * (B + J)) := by
  sorry

end Bressan.Speed
