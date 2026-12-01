import Superexponential.Ambrosio.Statements

/-!
# Mollification of bounded measurable periodic fields: basic facts

`mollify δ u` is the convolution of the bump `ρ_δ = (bump δ).normed volume` with `u`, so it is smooth
when `u = v ∘ project` is bounded and measurable (`mollifySmooth`), and periodic.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff Convolution

namespace Superexponential.Ambrosio.Mollify

/-- The mollifier. -/
abbrev rho (δ : ℝ) : Plane → ℝ := (bump δ).normed volume

lemma rho_nonneg (δ : ℝ) (x : Plane) : 0 ≤ rho δ x := ContDiffBump.nonneg_normed _ _

lemma rho_integral (δ : ℝ) : ∫ x, rho δ x = 1 := ContDiffBump.integral_normed _

lemma rho_contDiff (δ : ℝ) : ContDiff ℝ ∞ (rho δ) := ContDiffBump.contDiff_normed _

lemma rho_compact (δ : ℝ) : HasCompactSupport (rho δ) := ContDiffBump.hasCompactSupport_normed _

lemma rho_neg (δ : ℝ) (x : Plane) : rho δ (-x) = rho δ x := ContDiffBump.normed_neg _ _

lemma rho_continuous (δ : ℝ) : Continuous (rho δ) := ContDiffBump.continuous_normed _

lemma rho_integrable (δ : ℝ) : Integrable (rho δ) := (rho_continuous δ).integrable_of_hasCompactSupport (rho_compact δ)

/-- The mollification is the convolution with the mollifier. -/
lemma mollify_eq_convolution (δ : ℝ) (u : Plane → Plane) :
    mollify δ u = rho δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] u := by
  funext x
  simp [mollify, convolution_def, rho]

lemma project_continuous : Continuous project := by
  unfold project
  fun_prop

lemma project_measurable : Measurable project := project_continuous.measurable

lemma project_add_lattice (p : Plane) (k : Fin 2 → ℤ) : project (p + lattice k) = project p := by
  have coord (x : ℝ) (n : ℤ) : ((x + (n : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
    rw [AddCircle.coe_add]
    have eq : ((n : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).mpr ⟨n, by simp⟩
    rw [eq, add_zero]
  exact Prod.ext (coord _ _) (coord _ _)

/-- A bounded measurable field `u` on the plane is locally integrable. -/
lemma locallyIntegrable_of_bounded {u : Plane → Plane} (hm : Measurable u) (B : ℝ)
    (hB : ∀ z, ‖u z‖ ≤ B) : LocallyIntegrable u volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_of_bounded (M := B) hK.measure_lt_top.ne hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)

theorem _root_.Superexponential.Ambrosio.mollifySmooth : MollifySmooth := by
  intro v hv ⟨B, hB⟩ δ hδ
  have hm : Measurable (v ∘ project) := hv.comp project_measurable
  refine ⟨?_, ?_⟩
  · rw [mollify_eq_convolution]
    exact (rho_compact δ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (rho_contDiff δ) (locallyIntegrable_of_bounded hm B fun z => hB _)
  · intro p k
    unfold mollify
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply]
    rw [add_sub_right_comm, project_add_lattice]

end Superexponential.Ambrosio.Mollify
