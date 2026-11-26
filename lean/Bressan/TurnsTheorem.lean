import Bressan.TurnsPairs
import Bressan.TurnsGeometry

/-! # Theorem 1 of the paper *Mixing by turns and shears*

Let `μ` have density `(π ε²)⁻¹` on the pairs `(z, w)` with `d(z, w) < ε`, `z ∈ E ∩ Φ(A_1)`,
`Φ⁻¹(z)` in the band of points of `A_1` at distance at least `κ/16` from its complement, and
`w ∉ E ∪ Φ(A_1)`. Its marginals are at most Lebesgue measure, its mass exceeds `κ/8` because `E` is
mixed, and `Φ⁻¹` carries almost every pair at truncated distance `ε` to a pair at distance at least
`κ/16`. Lemma 4 applied to `Φ⁻¹` and `μ` gives the first inequality, and the monotonicity of
`θ ↦ θ (1 + log (1 + θ₀/θ))` gives the second. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.Turns

/-- Theorem 1 follows from Lemma 4. -/
theorem lower_bound_of_pairs (H : PairsBound) : LowerBound := by
  sorry

/-- Theorem 1 of the paper *Mixing by turns and shears*. -/
theorem lower_bound : LowerBound := lower_bound_of_pairs pairs_bound

end Bressan.Turns
