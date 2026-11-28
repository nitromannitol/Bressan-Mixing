import Bressan.TwoDirectionsMixing
import Bressan.TwoDirectionsStretch

/-! # The cost of mixing by turns and shears in two directions -/

open Set Filter MeasureTheory
open scoped symmDiff

namespace Bressan.TwoDirections

/-- Theorem 1 of *Mixing by turns and shears in two directions*. -/
theorem lower_bound : LowerBound := lower_bound_of_pairs pairs_bound


/-- The conclusion of Theorem 1 also holds for a set measurable with respect to completed Lebesgue area.
Passing to a Borel representative preserves both the area error and the mass of every disk. -/
theorem lower_bound_of_nullMeasurableSet {κ ε : ℝ} (hκ : 0 < κ) (hκ' : κ < 1/2)
    (hε : 0 < ε) (hε' : ε ≤ Real.exp (-16)) (ms : List Move) (hv : ∀ m ∈ ms, m.Valid)
    {E : Set Turns.TwoTorus} (hE : NullMeasurableSet E volume) (hmix : Turns.Mixed E κ ε)
    (herr : volume.real ((compose ms '' Turns.stripes 1) ∆ E) ≤ κ/8) :
    κ/6400 * Real.log (1/ε) / Real.log (Real.log (1/ε)) ≤ cost ms := by
  let F := toMeasurable volume E
  have heq : F =ᵐ[volume] E := hE.toMeasurable_ae_eq
  apply lower_bound κ ε hκ hκ' hε hε' ms hv F (measurableSet_toMeasurable ..)
  · intro c
    rw [measureReal_congr ((EventuallyEq.refl _ _).inter heq)]
    exact hmix c
  · rwa [measureReal_congr ((EventuallyEq.refl _ _).symmDiff heq)]

end Bressan.TwoDirections
