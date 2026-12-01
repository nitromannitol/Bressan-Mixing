import Superexponential.Smoothing.Bands
import Superexponential.Smoothing.ChordMixing
import Superexponential.Smoothing.RepairDescent

/-! Adapted from `lean/Bressan/BandsQuotient.lean`,
in the formalization of the earlier papers in this repository. -/

noncomputable section
open MeasureTheory Set
namespace Superexponential.Smoothing.Bands
open Superexponential.Smoothing.Repair

/-- The actual finite calendar, interpreted on the physical unit torus. -/
def quotientSweep (B : ℤ) (bp : 0 < B) (top : ℕ) (x : Torus) : Torus :=
  wrap (physicalSweep B bp top (representative x))

theorem project_planePoint (p : Pt) : project (planePoint p) = wrap p := rfl

theorem quotientSweep_color {b : ℕ} (hb : 8 ≤ b) (mult : 4 ∣ (b:ℤ))
    (J : ℕ) (hJ : 1 ≤ J) :
    quotientSweep b (by exact_mod_cast (show 0 < b by omega)) (J-1) ⁻¹' quotientHalfBand
      =ᵐ[volume] Chord.quotientStripes (1/((b^J:ℕ):ℝ)) := by
  have large : 8 ≤ (b:ℤ) := by exact_mod_cast hb
  have pos : 0 < b^J := pow_pos (by omega) _
  have ae := parallel_bands large mult J hJ
  have ar := ae_restrict_of_ae (s := unitRoot.region) ae
  have pull := representative_preserving.quasiMeasurePreserving.tendsto_ae ar
  filter_upwards [pull] with z hz
  let p := representative z
  let q := physicalSweep b (by omega) (J-1) p
  have lhs : quotientSweep b (by omega) (J-1) z ∈ quotientHalfBand ↔
      planePoint q ∈ Superexponential.halfBand := by
    change planePoint q ∈ project ⁻¹' quotientHalfBand ↔ _
    rw [project_preimage_halfBand]
  have rhs : z ∈ Chord.quotientStripes (1/((b^J:ℕ):ℝ)) ↔ p ∈ band (1/(b:ℝ)^J) := by
    rw [←wrap_representative z]
    change planePoint p ∈ project ⁻¹' Chord.quotientStripes (1/((b^J:ℕ):ℝ)) ↔ _
    rw [Chord.project_quotientStripes pos]
    change stripe ((1/((b^J:ℕ):ℝ))/2) p.2 ↔ _
    rw [Nat.cast_pow, stripe_fract (by positivity),show 2*((1/(b:ℝ)^J)/2)=1/(b:ℝ)^J by ring]
    rfl
  apply propext
  apply lhs.trans
  apply Iff.trans _ rhs.symm
  change (planePoint q ∈ Superexponential.halfBand) = (p ∈ band (1/((b:ℤ):ℝ)^J)) at hz
  simpa only [Int.cast_natCast] using (eq_iff_iff.mp hz)

end Superexponential.Smoothing.Bands
