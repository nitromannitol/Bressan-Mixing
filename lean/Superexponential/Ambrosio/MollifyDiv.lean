import Superexponential.Ambrosio.MollifyFubini

/-!
# The mollification of a divergence-free field is divergence-free

For a smooth periodic test function `φ`, Fubini and the translation invariance of the cell integral
give `∫_{cell} Dφ · (u * ρ_δ) = ∫ ρ_δ(y) ∫_{cell} D(φ(· + y)) · u dy = 0`. Integration by parts on the
torus turns this into `∫_{cell} φ · div (u * ρ_δ) = 0`, and the choice `φ = div (u * ρ_δ)` finishes.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace Superexponential.Ambrosio.Mollify

lemma divergence_eq_sum (w : Plane → Plane) (p : Plane) :
    divergence w p = ∑ i, fderiv ℝ w p (EuclideanSpace.single i 1) i := by
  unfold divergence
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

lemma eq_sum_single (v : Plane) : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_two]

lemma clm_apply_eq_sum (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [eq_sum_single v]
  simp

lemma integrableOn_cell_of_bounded {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : Plane → E} (hm : Measurable F) {B : ℝ} (hB : ∀ p, ‖F p‖ ≤ B) :
    IntegrableOn F unitCell :=
  Measure.integrableOn_of_bounded (M := B) volume_unitCell_ne_top hm.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)

lemma fderiv_periodic {w : Plane → Plane} (hw : IsPer w) (p : Plane) (k : Fin 2 → ℤ) :
    fderiv ℝ w (p + lattice k) = fderiv ℝ w p := by
  have : w = fun x => w (x + lattice k) := funext fun x => (hw x k).symm
  conv_rhs => rw [this]
  rw [fderiv_comp_add_right]

lemma fderiv_periodic' {φ : Plane → ℝ} (hφ : IsPer φ) (p : Plane) (k : Fin 2 → ℤ) :
    fderiv ℝ φ (p + lattice k) = fderiv ℝ φ p := by
  have : φ = fun x => φ (x + lattice k) := funext fun x => (hφ x k).symm
  conv_rhs => rw [this]
  rw [fderiv_comp_add_right]

/-- Translates of a periodic test function are periodic test functions. -/
lemma isPeriodicTest_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : Plane → E}
    (hφ : IsPeriodicTest φ) (y : Plane) :
    IsPeriodicTest (fun x => φ (x + y)) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const), fun p k => by
    simp only [add_right_comm p (lattice k) y]; exact hφ.2 _ k⟩

lemma isPeriodicTest_coord {w : Plane → Plane} (hw : IsPeriodicTest w) (i : Fin 2) :
    IsPeriodicTest (fun p => w p i) :=
  ⟨(EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp hw.1, fun p k => by
    show w (p + lattice k) i = w p i
    rw [hw.2 p k]⟩

lemma hasFDerivAt_coord {w : Plane → Plane} (hw : ContDiff ℝ ∞ w) (i : Fin 2) (p : Plane) :
    fderiv ℝ (fun p => w p i) p (EuclideanSpace.single i 1) =
      fderiv ℝ w p (EuclideanSpace.single i 1) i := by
  have := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp p
    (hw.differentiable (by simp) |>.differentiableAt.hasFDerivAt)
  have e : fderiv ℝ (fun p => w p i) p =
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).comp (fderiv ℝ w p) := this.fderiv
  rw [e]; rfl

lemma isPeriodicTest_divergence {w : Plane → Plane} (hw : IsPeriodicTest w) :
    IsPeriodicTest (divergence w) := by
  have h1 : divergence w = fun p => ∑ i, fderiv ℝ w p (EuclideanSpace.single i 1) i :=
    funext (divergence_eq_sum w)
  refine ⟨?_, fun p k => ?_⟩
  · rw [h1]
    refine ContDiff.sum fun i _ => ?_
    have hd : ContDiff ℝ ∞ (fderiv ℝ w) := hw.1.fderiv_right (by simp)
    exact (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp (hd.clm_apply contDiff_const)
  · rw [h1]; simp only [fderiv_periodic hw.2]

/-- Integration by parts for the pairing of a periodic test function with a periodic field. -/
lemma cell_ibp_field {φ : Plane → ℝ} {w : Plane → Plane} (hφ : IsPeriodicTest φ)
    (hw : IsPeriodicTest w) :
    ∫ p in unitCell, fderiv ℝ φ p (w p) = -∫ p in unitCell, φ p * divergence w p := by
  have e1 : ∀ p, fderiv ℝ φ p (w p) =
      ∑ i, fderiv ℝ φ p (EuclideanSpace.single i 1) * w p i := fun p => by
    rw [clm_apply_eq_sum]; simp [mul_comm]
  have hdφ : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  have c1 : ∀ i, Continuous fun p => fderiv ℝ φ p (EuclideanSpace.single i 1) * w p i :=
    fun i => ((hdφ.clm_apply contDiff_const).continuous).mul
      ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp hw.1.continuous)
  have hdw : ContDiff ℝ ∞ (fderiv ℝ w) := hw.1.fderiv_right (by simp)
  have c2 : ∀ i, Continuous fun p => φ p * fderiv ℝ w p (EuclideanSpace.single i 1) i :=
    fun i => hφ.1.continuous.mul
      ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp
        (hdw.clm_apply contDiff_const).continuous)
  simp_rw [e1, divergence_eq_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => integrableOn_cell_of_continuous (c1 i),
    integral_finsetSum _ fun i _ => integrableOn_cell_of_continuous (c2 i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell_ibp hφ (isPeriodicTest_coord hw i) i]
  simp_rw [hasFDerivAt_coord hw.1 i]

/-- A smooth periodic field with `∫_{cell} Dφ · w = 0` for all periodic test functions `φ` is
divergence-free. -/
lemma divergence_eq_zero_of_weak {w : Plane → Plane} (hw : IsPeriodicTest w)
    (h : ∀ φ : Plane → ℝ, IsPeriodicTest φ → ∫ p in unitCell, fderiv ℝ φ p (w p) = 0)
    (p : Plane) : divergence w p = 0 := by
  set d := divergence w with hd
  have hdt : IsPeriodicTest d := isPeriodicTest_divergence hw
  have hzero : ∫ x in unitCell, d x * d x = 0 := by
    have := h d hdt
    rw [cell_ibp_field hdt hw] at this
    linarith
  -- the translated square is also integrated to zero
  obtain ⟨B, hB⟩ := periodic_bounded (F := fun x => d x * d x)
    (fun p k => by simp only [hdt.2 p k]) (hdt.1.continuous.mul hdt.1.continuous)
  set c : Plane := WithLp.toLp 2 ![1/2, 1/2] with hc
  set a := p - c with ha
  have hper : IsPer (fun x => d x * d x) := fun p k => by simp only [hdt.2 p k]
  have hshift := cell_shift hper (hdt.1.continuous.mul hdt.1.continuous).measurable hB a
  rw [hzero] at hshift
  have hnn : 0 ≤ᵐ[volume.restrict unitCell] fun x => d (x + a) * d (x + a) :=
    Filter.Eventually.of_forall fun x => mul_self_nonneg _
  have hcont : Continuous fun x => d (x + a) * d (x + a) :=
    (hdt.1.continuous.comp (continuous_id.add continuous_const)).mul
      (hdt.1.continuous.comp (continuous_id.add continuous_const))
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
    (integrableOn_cell_of_continuous hcont)).1 hshift
  have hball : Metric.ball c (1/2) ⊆ unitCell := by
    intro x hx i
    have h1 := PiLp.norm_apply_le (x - c) i
    have h2 : ‖x - c‖ < 1 / 2 := by rwa [← dist_eq_norm, ← Metric.mem_ball]
    have h3 : |x i - c i| < 1 / 2 := by simpa using lt_of_le_of_lt h1 h2
    rw [abs_lt] at h3
    have hc0 : c i = 1 / 2 := by fin_cases i <;> simp [hc]
    rw [hc0] at h3
    constructor <;> linarith [h3.1, h3.2]
  have hae' : (fun x => d (x + a) * d (x + a)) =ᵐ[volume.restrict (Metric.ball c (1/2))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hball hae
  have heq := Measure.eqOn_open_of_ae_eq hae' Metric.isOpen_ball hcont.continuousOn
    continuousOn_const (x := c) (Metric.mem_ball_self (by norm_num))
  have : c + a = p := by simp [ha]
  simp only [this, Pi.zero_apply] at heq
  exact mul_self_eq_zero.1 heq

theorem _root_.Superexponential.Ambrosio.mollifyDivergenceFree : MollifyDivergenceFree := by
  intro v hv hbd hdiv δ hδ p
  obtain ⟨B, hB⟩ := hbd
  have hm : Measurable (v ∘ project) := hv.comp project_measurable
  have hper : IsPer (v ∘ project) := fun p k => by simp [Function.comp, project_add_lattice]
  obtain ⟨hsm, hpers⟩ := mollifySmooth v hv ⟨B, hB⟩ δ hδ
  have hw : IsPeriodicTest (mollify δ (v ∘ project)) := ⟨hsm, hpers⟩
  refine divergence_eq_zero_of_weak hw (fun φ hφ => ?_) p
  set u := v ∘ project with hu
  have hdφ : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  have hΨc : ∀ i : Fin 2, Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    fun i => (hdφ.clm_apply contDiff_const).continuous
  have hΨp : ∀ i : Fin 2, IsPer fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    fun i p k => by simp only [fderiv_periodic' hφ.2]
  have e1 : ∀ x, fderiv ℝ φ x (mollify δ u x) = ∑ i, mollify δ u x i *
      fderiv ℝ φ x (EuclideanSpace.single i 1) := fun x => clm_apply_eq_sum _ _
  have hwc : Continuous (mollify δ u) := hw.1.continuous
  have hBu : ∀ p, ‖u p‖ ≤ B := fun p => hB _
  simp_rw [e1]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 2)), IntegrableOn (fun x => mollify δ u x i *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) unitCell := fun i _ =>
    integrableOn_cell_of_continuous
      (((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp hwc).mul (hΨc i))
  rw [integral_finsetSum _ hint]
  have e2 : ∀ i : Fin 2, ∫ x in unitCell, mollify δ u x i *
      fderiv ℝ φ x (EuclideanSpace.single i 1) = ∫ y, rho δ y * ∫ x in unitCell,
        u x i * fderiv ℝ φ (x + y) (EuclideanSpace.single i 1) := fun i =>
    mollify_pair_cell hm hBu hper (hΨc i) (hΨp i) δ i
  rw [Finset.sum_congr rfl fun i _ => e2 i]
  rw [← integral_finsetSum _ fun i _ => mollify_pair_cell_integrable hm hBu hper (hΨc i) (hΨp i) δ i]
  have e3 : ∀ y, ∑ i : Fin 2, rho δ y * ∫ x in unitCell,
      u x i * fderiv ℝ φ (x + y) (EuclideanSpace.single i 1) = 0 := by
    intro y
    rw [← Finset.mul_sum, ← integral_finsetSum]
    · have h0 := hdiv (fun x => φ (x + y)) (isPeriodicTest_add hφ y)
      have e4 : ∀ x, fderiv ℝ (fun x => φ (x + y)) x = fderiv ℝ φ (x + y) :=
        fun x => fderiv_comp_add_right y
      simp only [e4] at h0
      have e5 : ∀ x, ∑ i : Fin 2, u x i * fderiv ℝ φ (x + y) (EuclideanSpace.single i 1) =
          fderiv ℝ φ (x + y) (v (project x)) := fun x => (clm_apply_eq_sum _ _).symm
      simp_rw [e5]
      rw [h0, mul_zero]
    · intro i _
      obtain ⟨C, hC⟩ := periodic_bounded (hΨp i) (hΨc i)
      refine integrableOn_cell_of_bounded (B := B * C) ?_ fun x => ?_
      · exact ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.measurable.comp hm).mul
          ((hΨc i).comp (continuous_id.add continuous_const)).measurable
      · rw [norm_mul]
        have h1 : ‖u x i‖ ≤ B := (PiLp.norm_apply_le (u x) i).trans (hB _)
        exact mul_le_mul h1 (hC (x + y)) (norm_nonneg _) ((norm_nonneg _).trans h1)
  simp_rw [e3]
  simp

end Superexponential.Ambrosio.Mollify
