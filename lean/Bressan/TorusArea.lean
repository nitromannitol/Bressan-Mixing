import Bressan.ChordMixing
import Bressan.RepairFlowColor

/-! # Areas on the torus and their lifts to the unit cell

The formal statements measure a `ℤ²`-periodic set of the plane by the area of its part in the unit
cell `[0,1)²`. The constructions work with measurable sets of the torus `(ℝ/ℤ)²`. This file
converts between the two descriptions of the stripes and of the blue set at time one. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.TorusArea
open Bressan.Repair Bressan.Chord

/-- If the blue set at time one agrees, up to a set of area zero, with the lift of a measurable set
`A` of the torus, then the area in the unit cell between its image and the lifted stripes of period
`1/M` is the area on the torus between `A` and the stripes, for both descriptions of the stripes. -/
theorem cell_error {M : ℕ} (hM : 0 < M) (X : IncompressibleFlow) (A : Set Torus)
    (hA : MeasurableSet A) (hX : finalColor X =ᵐ[volume] project ⁻¹' A) :
    volume.real (((X.trajectory 1 '' stripes 1) ∆ stripes (1/(M:ℝ))) ∩ unitCell) =
        volume.real (A ∆ quotientStripes (1/(M:ℝ))) ∧
      volume.real (((X.trajectory 1 '' lowerStripes 1) ∆ lowerStripes (1/(M:ℝ))) ∩ unitCell) =
        volume.real (A ∆ quotientStripes (1/(M:ℝ))) := by
  sorry

/-- The open and the half-open lower half of the torus differ by a set of area zero. -/
theorem halfBand_stripes_null :
    volume.real (quotientHalfBand ∆ quotientStripes 1) = 0 := by
  sorry

end Bressan.TorusArea
