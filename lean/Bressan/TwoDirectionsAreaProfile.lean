import Bressan.TwoDirectionsAreaDefs

/-! # Band masses of periodic step profiles -/

noncomputable section
open Set MeasureTheory
namespace Bressan.TwoDirections.StepProfile

/-- Every jump between two points belongs to the closed interval about the first point. -/
theorem abs_value_sub_le_bandMass (g : StepProfile) {x y r : ℝ} (h : |y - x| ≤ r) :
    |g.value y - g.value x| ≤ g.bandMass x r := by sorry

/-- Counting the integer translates of each cut gives a measurable function of the center. -/
theorem measurable_bandMass (g : StepProfile) (r : ℝ) : Measurable (fun x => g.bandMass x r) := by sorry

/-- Each cut in one period contributes its jump size times the length of the interval. -/
theorem integral_bandMass (g : StepProfile) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in Ico (0 : ℝ) 1, g.bandMass x r = 2 * r * g.variation := by sorry

end Bressan.TwoDirections.StepProfile
