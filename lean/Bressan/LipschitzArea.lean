import Mathlib

/-! # Change of variables for Lipschitz maps in finite dimension -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
open scoped ENNReal

namespace Bressan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {C : ℝ≥0} {s : Set E}

/-- The area of the image of a measurable set under a Lipschitz map is bounded by the integral of
the absolute Jacobian. -/
theorem addHaar_image_le_lintegral_abs_det_of_lipschitz (hf : LipschitzWith C f)
    (hs : MeasurableSet s) :
    μ (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by
  sorry

/-- Change of variables on a measurable set where a Lipschitz map is injective. -/
theorem lintegral_image_eq_lintegral_abs_det_mul_of_lipschitz
    (hf : LipschitzWith C f) (hs : MeasurableSet s) (hinj : InjOn f s) (g : E → ℝ≥0∞) :
    ∫⁻ y in f '' s, g y ∂μ =
      ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) ∂μ := by
  sorry

end Bressan
