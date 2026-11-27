import Bressan.TwoDirectionsBasic
import Bressan.TurnsConstruction
import Bressan.TurnsGeometry
import Bressan.SmallRadii

/-! # The upper bound for each fixed mixing fraction -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.TwoDirections

/-- The one-direction construction has the same cost in the two-direction class. -/
theorem construction_cost : ConstructionCost := by sorry

/-- The disk discrepancy estimate for stripes of reciprocal integer period. -/
theorem stripes_disk_discrepancy {M : ℕ} (hM : 0 < M) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (c : Turns.TwoTorus) :
    |volume.real (Turns.disk c ε ∩ Turns.stripes (1 / (M : ℝ))) / volume.real (Turns.disk c ε) -
      1 / 2| ≤ (1 / (M : ℝ)) / (2 * Real.pi * ε) := by sorry

/-- The sharpness assertion following (1). -/
theorem sharpness : Sharpness := by sorry

end Bressan.TwoDirections
