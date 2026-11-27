import Mathlib

/-! # Change of variables for Lipschitz maps in finite dimension -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Bressan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {C : ℝ≥0} {s : Set E}

/-- A Lipschitz map in finite dimension maps Haar-null sets to Haar-null sets. -/
theorem addHaar_image_null_of_lipschitz (hf : LipschitzWith C f) (hs : μ s = 0) :
    μ (f '' s) = 0 := by
  let ν : Measure E := hausdorffMeasure (Module.finrank ℝ E)
  haveI : ν.IsAddHaarMeasure := isAddHaarMeasure_hausdorffMeasure
  have hν : ν s = 0 := absolutelyContinuous_isAddHaarMeasure ν μ hs
  apply absolutelyContinuous_isAddHaarMeasure μ ν
  apply le_antisymm _ (bot_le)
  calc ν (f '' s) ≤ (C : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * ν s :=
        hf.hausdorffMeasure_image_le (Nat.cast_nonneg _) s
    _ = 0 := by rw [hν, mul_zero]

private theorem ae_eq_image_inter_differentiable (hf : LipschitzWith C f) :
    f '' s =ᵐ[μ] f '' (s ∩ {x | DifferentiableAt ℝ f x}) := by
  have hnull : μ (f '' {x | ¬DifferentiableAt ℝ f x}) = 0 :=
    addHaar_image_null_of_lipschitz μ hf (ae_iff.mp hf.ae_differentiableAt)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_setOf_eq, not_exists] at hx
  apply propext
  constructor
  · rintro ⟨y, hys, rfl⟩
    refine ⟨y, ⟨hys, ?_⟩, rfl⟩
    by_contra hn
    exact hx y ⟨hn, rfl⟩
  · intro h
    exact Set.image_mono Set.inter_subset_left h

private theorem ae_eq_inter_differentiable (hf : LipschitzWith C f) :
    s =ᵐ[μ] (s ∩ {x | DifferentiableAt ℝ f x} : Set E) := by
  filter_upwards [hf.ae_differentiableAt (μ := μ)] with x hx
  exact propext ⟨fun h => ⟨h, hx⟩, And.left⟩

/-- The area of the image of a measurable set under a Lipschitz map is bounded by the integral of
the absolute Jacobian. -/
theorem addHaar_image_le_lintegral_abs_det_of_lipschitz (hf : LipschitzWith C f)
    (hs : MeasurableSet s) :
    μ (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by
  rw [measure_congr (ae_eq_image_inter_differentiable μ hf),
    setLIntegral_congr (ae_eq_inter_differentiable μ (s := s) hf)]
  exact addHaar_image_le_lintegral_abs_det_fderiv μ (hs.inter (measurableSet_of_differentiableAt ℝ f))
    (fun _ hx => hx.2.hasFDerivAt.hasFDerivWithinAt)

/-- Change of variables on a measurable set where a Lipschitz map is injective. -/
theorem lintegral_image_eq_lintegral_abs_det_mul_of_lipschitz
    (hf : LipschitzWith C f) (hs : MeasurableSet s) (hinj : InjOn f s) (g : E → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μ =
      ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) ∂μ := by
  rw [setLIntegral_congr (ae_eq_image_inter_differentiable μ hf),
    setLIntegral_congr (ae_eq_inter_differentiable μ (s := s) hf)]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    (hs.inter (measurableSet_of_differentiableAt ℝ f))
    (fun _ hx => hx.2.hasFDerivAt.hasFDerivWithinAt) (hinj.mono inter_subset_left) g

end Bressan
