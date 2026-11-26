import Bressan.SpeedBandsTickets
import Bressan.BandsTileEndpoint
import Bressan.BandsQuotient
import Bressan.TorusArea

/-! # The flow of Theorem 1 of the paper on Conjecture 1 has bounded speed

Section 2, Step 2 of the paper on Conjecture 2. The flow of Theorem 1 of the paper on Conjecture 1
can be chosen with `𝒱 ≤ C (B + J)`, independently of the area error. The shears contribute at most
`B`. At the width `ℓ` the quarter turns of a column run at the same time in all its rows, and so do
the half-turns of rectangles that perform one exchange of strips; this does not change the cost.
Every square and rectangle has sides at most `2ℓ`, so these motions contribute at most `C ℓ` for
each column, and at most `C J` over the `1/ℓ` columns of each of the `J` widths. The translations of
the last two columns at each width contribute `O(1)`. -/
noncomputable section
open Set MeasureTheory
open scoped symmDiff
namespace Bressan.Speed
open Bressan.Repair Bressan.Chord

/-- Theorem 1 of the paper on Conjecture 1 with a bound on the integral of the speed. -/
theorem band_speed : ∃ C > (0:ℝ), ∀ B J : ℕ, 8 ≤ B → 4 ∣ B → 1 ≤ J → ∀ η > (0:ℝ),
    ∃ R : Realized,
      volume.real ((R.map '' quotientStripes 1) ∆ quotientStripes (1/((B^J:ℕ):ℝ))) ≤ η ∧
      cost R.flow ≤ C * (B + J) ∧ SpeedIntegralBound R.flow (C * (B + J)) := by
  refine ⟨5 + 48*(128*Real.pi), by positivity, ?_⟩
  intro B J hB mB hJ η hη
  have b : 8 ≤ (B:ℤ) := by exact_mod_cast hB
  have m : 4 ∣ (B:ℤ) := by exact_mod_cast mB
  have tj : J - 1 + 1 = J := by omega
  have br : 8 ≤ (B:ℝ) := by exact_mod_cast hB
  have jr : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have K : 0 ≤ 128*Real.pi := by positivity
  obtain ⟨S⟩ := diary_realizable b (J-1) η hη
  refine ⟨⟨S.backward, S.forward.symm, MeasurePreserving.symm _ S.preserves, S.projects⟩,
    ?_, ?_, ?_⟩
  · have pull : (Bands.forwardWord (Bands.Tile.onTorus (Bands.P B (J-1))) (Bands.tileDiary B (J-1)) ⁻¹'
        quotientHalfBand) =ᵐ[volume]
        (Bands.quotientSweep B (by omega) (J-1) ⁻¹' quotientHalfBand) := by
      filter_upwards [Bands.tileDiary_projection hB m (J-1)] with x hx
      exact congrArg quotientHalfBand hx
    have color := pull.trans (Bands.quotientSweep_color hB m J hJ)
    have err := (inverse_color_error _ S.forward quotientHalfBand S.exception
      (fun x h => (S.agrees x h).symm)).trans S.area
    rw [measureReal_congr (color.symmDiff (ae_eq_refl _))] at err
    have null : volume (quotientHalfBand ∆ quotientStripes 1) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp TorusArea.halfBand_stripes_null
    have ae₁ : quotientStripes 1 =ᵐ[volume] quotientHalfBand :=
      (measure_symmDiff_eq_zero_iff.mp null).symm
    have ae₂ : S.forward.symm '' quotientStripes 1 =ᵐ[volume]
        S.forward.symm '' quotientHalfBand := by
      rw [MeasurableEquiv.image_symm, MeasurableEquiv.image_symm]
      exact S.preserves.quasiMeasurePreserving.preimage_ae_eq ae₁
    change volume.real ((S.forward.symm '' quotientStripes 1) ∆ _) ≤ η
    rw [measureReal_congr (ae₂.symmDiff (ae_eq_refl _)), symmDiff_comm]
    exact err
  · have costW := S.paid.trans (Bands.tileDiary_price b (128*Real.pi) K (J-1))
    rw [tj] at costW
    simp only [Int.cast_natCast] at costW
    change cost S.backward ≤ _
    nlinarith [mul_nonneg K (show 0 ≤ (B:ℝ) by positivity)]
  · refine S.speed.mono ?_
    have sp := diary_speed b (J-1)
    rw [tj] at sp
    simp only [Int.cast_natCast] at sp
    nlinarith [Real.pi_gt_three, mul_nonneg K (show 0 ≤ (B:ℝ) by positivity)]

end Bressan.Speed
