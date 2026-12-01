import Superexponential.Smoothing.BandsTorus
import Superexponential.Smoothing.BandsBudget
import Superexponential.Smoothing.Base

/-! Adapted from `lean/Bressan/Bands.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open MeasureTheory
namespace Superexponential.Smoothing.Bands

def planePoint (p : Pt) : Superexponential.Plane := WithLp.toLp 2 ![p.1,p.2]

theorem original_halfBand (p : Pt) : planePoint p ∈ Superexponential.halfBand ↔ p ∈ halfBand := Iff.rfl

/-- The ideal schedule for J widths, in the coordinates and with the open
initial half-band of the project's original conjecture. -/
theorem parallel_bands {B : ℤ} (hB : 8 ≤ B) (mult : 4 ∣ B) (J : ℕ) (hJ : 1 ≤ J) :
    ((fun p => planePoint (physicalSweep B (by omega) (J-1) p)) ⁻¹' Superexponential.halfBand) =ᵐ[volume]
      band (1/(B:ℝ)^J) := by
  have eq : h B (J-1) = 1/(B:ℝ)^J := by
    unfold h r
    rw [show J-1+1=J by omega]; push_cast; rfl
  rw [←eq]
  exact pullback_halfBand_ae hB mult (J-1)

end Superexponential.Smoothing.Bands
