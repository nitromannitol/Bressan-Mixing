import Bressan.RepairTerminal
import Bressan.RepairErrors

/-! # Terminal disk mixing for a stagewise approximation of the repair word -/
noncomputable section
namespace Bressan.Repair
open MeasureTheory Set
open scoped ENNReal symmDiff

namespace ApproxStage

theorem idealMap_eq_torusRun (ss : List (ApproxStage (volume : Measure Torus))) :
    idealMap ss = torusRun (ss.map ApproxStage.ideal) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [idealMap, torusRun, ih]

/-- A previously accumulated error in the input color and the exceptions of
the repair word contribute additively to the terminal color discrepancy. -/
theorem total_color_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (st : List (ApproxStage μ)) (C D : Set X) :
    μ ((idealMap st '' C) ∆ (actualMap st '' D)) ≤ μ (C ∆ D) + 2 * budget st := by
  calc
    _ ≤ μ ((idealMap st '' C) ∆ (idealMap st '' D)) +
          μ ((idealMap st '' D) ∆ (actualMap st '' D)) := measure_symmDiff_le _ _ _
    _ ≤ _ := by
      rw [← Set.image_symmDiff (idealMap st).injective,
        measure_image_equiv (preserves_idealMap st)]
      exact add_le_add le_rfl (final_color_error st D)

end ApproxStage

/-- A sparse input coloring admits a finite priced repair word. For any
measure-preserving approximations of the letters, and any approximation of the
input coloring, the explicit combined error budget implies the terminal
disk condition for the actual endpoint in the Euclidean lift. -/
theorem torus_approximate_sparse_word (C : Set Torus) (hC : MeasurableSet C) (n : ℕ)
    (hn : 2*(1/(2:ℝ)^n) ≤ 1/2) (hb : bad (fractions (wrap ⁻¹' C) n unitRoot) ≤ 1/2) :
    ∃ (W : List Stroke) (hw : staysIn W unitRoot.region),
      price W ≤ 24*n*bad (fractions (wrap ⁻¹' C) n unitRoot) ∧
      ∀ (ss : List (ApproxStage (volume : Measure Torus))), ss.map ApproxStage.ideal = quotientWord W hw →
      ∀ D : Set Torus, MeasurableSet D →
        volume (C ∆ D) + 2*ApproxStage.budget ss ≤ ENNReal.ofReal ((1/(2:ℝ)^n)^2/32) →
        mixed (project ⁻¹' (ApproxStage.actualMap ss '' D)) fraction (2*(1/(2:ℝ)^n)) := by
  obtain ⟨W,hw,priceW,hW⟩ := torus_sparse_word C hC n hn hb
  refine ⟨W,hw,priceW,?_⟩
  intro ss ideal D hD err
  apply hW _ ((ApproxStage.actualMap ss).measurableSet_image.mpr hD)
  have h := (ApproxStage.total_color_error ss C D).trans err
  rw [ApproxStage.idealMap_eq_torusRun, ideal] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal (by positivity))

end Bressan.Repair
