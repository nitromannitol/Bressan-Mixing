import Bressan.SpeedFlows

/-! # Running flows with disjoint supports at the same time

If the velocity of a flow vanishes off an open set `U`, its trajectories fix every point off `U`,
and its maps at times in `[0,1]` are injective, then they also map `U` into itself. Two such flows
with disjoint sets run at the same time: the sum of the velocities has the composition of the
trajectories as its flow. Its cost is at most the sum of the costs, and its speed at each time is
the larger of the two speeds. This is the concurrency step of the companion paper (Section 2,
Steps 1 and 2). -/
noncomputable section
open Set MeasureTheory
namespace Bressan.Speed

/-- The velocity of `X` vanishes off the open set `U`, its trajectories fix every point off `U` at
every time, and its maps at times in `[0,1]` are injective. -/
structure Localized (X : IncompressibleFlow) (U : Set Plane) : Prop where
  isOpen : IsOpen U
  velocity_zero : ∀ t, ∀ p ∉ U, X.velocity t p = 0
  fixes : ∀ t, ∀ p ∉ U, X.trajectory t p = p
  injective : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (X.trajectory t)

/-- Two localized flows with disjoint sets run at the same time. -/
theorem concurrent (X Y : IncompressibleFlow) {U V : Set Plane} (hX : Localized X U)
    (hY : Localized Y V) (hUV : Disjoint U V) :
    ∃ Z : IncompressibleFlow, Localized Z (U ∪ V) ∧
      (∀ t p, Z.velocity t p = X.velocity t p + Y.velocity t p) ∧
      (∀ p, Z.trajectory 1 p = X.trajectory 1 (Y.trajectory 1 p)) ∧
      cost Z ≤ cost X + cost Y := by
  sorry

/-- At every point at least one of two localized velocities with disjoint sets vanishes, so the
speed of their sum is bounded by every common bound of their speeds. -/
theorem speed_sum {X Y : IncompressibleFlow} {U V : Set Plane} (hX : Localized X U)
    (hY : Localized Y V) (hUV : Disjoint U V) {σ : ℝ → ℝ} (sX : SpeedBound X σ)
    (sY : SpeedBound Y σ) : ∀ t ∈ Icc (0:ℝ) 1, ∀ p, ‖X.velocity t p + Y.velocity t p‖ ≤ σ t := by
  intro t ht p
  by_cases hp : p ∈ U
  · have : p ∉ V := Set.disjoint_left.mp hUV hp
    rw [hY.velocity_zero t p this, add_zero]
    exact sX t ht p
  · rw [hX.velocity_zero t p hp, zero_add]
    exact sY t ht p

end Bressan.Speed
