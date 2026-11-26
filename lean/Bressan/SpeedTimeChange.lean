import Bressan.SpeedFlows

/-! # A change of time that bounds the maximum speed

Section 2, Step 4 of the companion paper. If the speed of a flow is bounded by a smooth nonnegative
function `σ` of time, then `g = σ + δ` is a smooth positive majorant of the speed, and the new time
`s(t) = ∫₀ᵗ g / ∫₀¹ g` gives a field with the same time-one map and the same cost whose speed is at
most `∫₀¹ g` at every time. -/
noncomputable section
open Set MeasureTheory
namespace Bressan.Speed

/-- A change of time turns a bound `V` on the integral of the speed into the bound `V + δ` on the
speed at every time in `[0,1]`. -/
theorem time_change (X : IncompressibleFlow) {V : ℝ} (hX : SpeedIntegralBound X V) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ Y : IncompressibleFlow, Y.trajectory 1 = X.trajectory 1 ∧ cost Y = cost X ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖Y.velocity t p‖ ≤ V + δ := by
  sorry

end Bressan.Speed
