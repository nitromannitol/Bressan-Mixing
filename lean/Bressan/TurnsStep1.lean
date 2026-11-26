import Bressan.TurnsBasic

/-! # A turn increases the logarithm of the truncated distance little on average

Step 1 of the proof of Lemma 4 of the paper *Mixing by turns and shears*. A turn agrees with an
isometry on its rectangle `Z` and fixes the rest of the torus, so it changes the distance of a pair
only if it moves exactly one of the two points, by at most the diagonal of `Z`. Few points lie close
to the boundary of `Z`, so for every measure with marginals at most Lebesgue measure the average
increase of `log d_ε` is at most `10` times the cost of the turn. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Bressan.Turns

/-- Step 1 of the proof of Lemma 4: a turn with longer side `s` increases `log d_ε` by at most
`10 s²` on average over every measure with marginals at most Lebesgue measure. -/
theorem turn_bound {ε : ℝ} (hε : 0 < ε) {a₁ a₂ s₁ s₂ : ℝ} {k : TurnKind}
    (hv : (Move.turn a₁ a₂ s₁ s₂ k).Valid) {μ : Measure (TwoTorus × TwoTorus)} (hμ : MarginalsLe μ) :
    ∫ p, Real.log (truncDist ε ((Move.turn a₁ a₂ s₁ s₂ k).map p.1)
      ((Move.turn a₁ a₂ s₁ s₂ k).map p.2) / truncDist ε p.1 p.2) ∂μ ≤ 10 * max s₁ s₂ ^ 2 := by
  sorry

end Bressan.Turns
