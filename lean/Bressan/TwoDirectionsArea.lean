import Bressan.TwoDirectionsAreaPlane
import Bressan.TwoDirectionsAreaProfile

/-! # The area estimate for a periodic word of shears -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.TwoDirections

/-- Starting points with witnesses of bounded radius. -/
def boundedShearWitnessSet (ms : List StepShear) (c R : ℝ) : Set Turns.TwoTorus :=
  {z | ∃ d ∈ Ioc 0 R, ∃ e ∈ Ioc 0 R,
    e ≤ c * verticalBand ms z d ∧ d ≤ c * horizontalBand ms z e}

/-- For bounded radii each band mass takes values in a finite set. Enlarging a witness to
the next value of the opposite band mass reduces (4) to finitely many Borel tests. -/
theorem measurableSet_boundedShearWitnessSet (ms : List StepShear) {c R : ℝ} (hc : 0 < c) :
    MeasurableSet (boundedShearWitnessSet ms c R) := by sorry

/-- Truncating outside a margin about `[0,n)²` preserves every band with radius at most `R`.
Only the two exterior jumps of each truncated profile add to its cost. -/
theorem exists_truncated_plane_word (ms : List StepShear) {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ w : PlaneWord,
      w.verticalMass ≤ ((n : ℝ) + 2*m) * verticalVariation ms + C ∧
      w.horizontalMass ≤ ((n : ℝ) + 2*m) * horizontalVariation ms + C ∧
      (n : ℝ≥0∞)^2 * volume (boundedShearWitnessSet ms c R) ≤ volume (w.witnesses c) := by sorry

/-- Lemma 2 of *Mixing by turns and shears in two directions*. -/
theorem shear_area_bound : ShearAreaBound := by sorry

end Bressan.TwoDirections
