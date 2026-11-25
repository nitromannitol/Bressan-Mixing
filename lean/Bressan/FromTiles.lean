import Bressan.BandsQuotient
import Bressan.BandsTileBudget
import Bressan.BandsTileBounds
import Bressan.BandsRealization
import Bressan.ChordConclusion

/-! Smooth witnesses at all finite parameters from the realized normalized letters. -/
noncomputable section
open Set Filter MeasureTheory
open scoped symmDiff
namespace Bressan.Bands
open Bressan.Repair Bressan.Chord

theorem finite_from_tiles (K : ℝ) (hK : 0 ≤ K)
    (tiles : ∀ D : ℤ, 0 < D → ∀ a : Tile, a.valid D → ∀ ε : ℝ, 0 < ε →
      Nonempty (SignedImplementation (Tile.onTorus D a) (Tile.price D K a) ε))
    (word_eq : ∀ (B : ℕ) (_ : 8≤B) (_ : 4 ∣ (B:ℤ)) (top : ℕ),
      forwardWord (Tile.onTorus (P B top)) (tileDiary B top) =ᵐ[volume]
        quotientSweep B (by omega) top) :
    FiniteBandConstruction := by
  refine ⟨5+48*K,by linarith,?_⟩
  intro B J hB mB hJ η hη
  have b : 8 ≤ (B:ℤ) := by exact_mod_cast hB
  have m : 4 ∣ (B:ℤ) := by exact_mod_cast mB
  let top := J-1
  have tj : top+1=J := by dsimp [top]; omega
  let D := P (B:ℤ) top
  let w := tileDiary (B:ℤ) top
  have dpos : 0<D := wpos (by omega) _
  let W := signedWord (Tile.onTorus D) (Tile.price D K) w η hη
    (fun a ha ε hε => tiles D dpos a (actual_tile_valid b top ha) ε hε)
  let A := W.forward.symm '' quotientHalfBand
  refine ⟨W.backward,A,W.forward.symm.measurableSet_image.mpr quotientHalfBand_measurable,
    finalColor_eq_project_ae W.backward W.forward.symm (fun p => W.projects p),?_,?_⟩
  · have pull : (forwardWord (Tile.onTorus D) w ⁻¹' quotientHalfBand) =ᵐ[volume]
        (quotientSweep B (by omega) top ⁻¹' quotientHalfBand) := by
      filter_upwards [word_eq B hB m top] with x hx
      exact congrArg quotientHalfBand hx
    have color := pull.trans (quotientSweep_color hB m J hJ)
    rw [←measureReal_congr (color.symmDiff (ae_eq_refl A))]
    exact (inverse_color_error _ W.forward quotientHalfBand W.exception
      (fun x h => (W.agrees x h).symm)).trans W.area
  · have costW := W.paid.trans (tileDiary_price b K hK top)
    rw [tj] at costW
    have br : 8 ≤ (B:ℝ) := by exact_mod_cast hB
    have jr : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
    simp only [Int.cast_natCast] at costW
    nlinarith [mul_nonneg hK (show 0 ≤ (B:ℝ) by positivity)]

end Bressan.Bands
