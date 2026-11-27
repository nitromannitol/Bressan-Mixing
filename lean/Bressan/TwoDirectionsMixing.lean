import Bressan.TwoDirectionsBasic
import Bressan.TurnsTheoremMeasure

/-! # Mixing forces stretch under the inverse

The first endpoint has inverse image in the band of heights $[1/8,3/8]$. The
second endpoint lies outside the image of the lower half. Mixing and the bound
on the symmetric difference give these pairs mass at least $κ/8$. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal symmDiff
namespace Bressan.TwoDirections

/-- The disk coupling in Section 4, stated for the inverse map $Ψ$. -/
theorem exists_separated_pairs {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hε' : ε < 1/8)
    {Ψ : Turns.TwoTorus → Turns.TwoTorus} (hΨ : MeasurePreserving Ψ volume volume)
    {E : Set Turns.TwoTorus} (hE : MeasurableSet E) (hmix : Turns.Mixed E κ ε)
    (hδ : volume.real ((Ψ ⁻¹' Turns.stripes 1) ∆ E) ≤ κ / 8) :
    ∃ μ : Measure (Turns.TwoTorus × Turns.TwoTorus), Turns.MarginalsLe μ ∧ κ / 8 ≤ μ.real univ ∧
      ∀ᵐ p ∂μ, Turns.truncDist ε p.1 p.2 = ε ∧ 1 / 8 ≤ Turns.tdist (Ψ p.1) (Ψ p.2) := by sorry

/-- The logarithmic estimates after (16). -/
theorem lower_bound_of_mass {κ L m A : ℝ} (hκ : 0 < κ) (hL : 16 ≤ L) (hA : 0 ≤ A)
    (hm : κ / 8 ≤ m)
    (h : m * (L - Real.log 8 - Real.log (5 + 2 * L)) ≤ (10 + 220 * Real.log (5 + 2 * L)) * A) :
    κ / 6400 * L / Real.log L ≤ A := by sorry

/-- Inequality (12) applied to the inverse word gives the lower bound (1). -/
theorem lower_bound_of_pairs (hpairs : PairsBound) : LowerBound := by sorry

end Bressan.TwoDirections
