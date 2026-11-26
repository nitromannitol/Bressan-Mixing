import Bressan.TurnsStep1

/-! # Lemma 4 of the paper *Mixing by turns and shears*

For every composition of turns and vertical shears and every measure on pairs of points with
marginals at most Lebesgue measure, the average increase of `log d_ε` is at most
`10 ρ + 2 (1 + ρ) (1 + log (1 + 4 (1 + 3L) σ / (1 + ρ)))`. The turns are handled by Step 1
(`turn_bound`). Between two steps at which a turn moves one of the points, both points move only
vertically, and the growth of their distance is bounded by a maximal function of the variations of
the shears over dyadic arcs and their translates by half their length (Step 2); a stopping-time
argument gives a weak-type bound for this maximal function (Step 3), and integration gives the
lemma (Step 4). -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns

/-- Lemma 4 of the paper *Mixing by turns and shears*. -/
theorem pairs_bound : PairsBound := by
  sorry

end Bressan.Turns
