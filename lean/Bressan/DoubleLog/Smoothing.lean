import Bressan.DoubleLog.Steps
import Bressan.DoubleLog.Mixing
import Bressan.DoubleLog.UniformCost
import Bressan.FlowDivergence
import Bressan.DoubleLog.Theorem

/-! # Step 1 of Section 6: smoothing and the alignment bound

This file proves `smoothing_step : SmoothingStep`: Step 1 of Section 6 of the paper (the choice of
the scale `j` by the pigeonhole principle on `𝓜_i`, the smoothed velocity `b₁ = b ⋆ μ_{j+1}`, the
`L¹` estimate (`e:b1`)) and the construction of `U` and the alignment bound (9) (`e:nu`).

The constants differ from the paper's, which only changes the error terms: `η₀ = max 0 (min 1
(2 - 2|y|))`, `η = η₀ / ∫ η₀`, `η_s = s⁻² η(s⁻¹ ·)` (`etaS`), with `η_s ≤ (4/π) s⁻²`,
`η_s ≥ (1/π) s⁻²` on `B_{s/2}` and `η_s` is `(8/π) s⁻³`-Lipschitz. The alignment bound uses
the arithmetic-geometric mean inequality with the parameter `l = 1/√J` instead of the
Cauchy-Schwarz inequality, and gives `(3/2) π σ² M / √J ≤ 10⁶ ρ² M / √J`.

Outline.
* `IsKernel`, `cv`: continuous probability densities with compact support and the convolution
  `(μ ⋆ f)(z) = ∫ μ(y) f(z - y) dy` of functions with values in a normed space. `continuous_cv`,
  `continuous_cv_param` (joint continuity), `cv_periodic`, `hasFDerivAt_cv` and `fderiv_cv`
  (`D(μ ⋆ f) = μ ⋆ Df`), `contDiff_cv`, `cv_cv` (associativity), `map_cv` (convolution commutes
  with continuous linear maps, used for the trace and the Frobenius norm).
* `lintegral_cell_cv_le`, `integral_cell_gradientSize_cv_le`: `‖μ ⋆ f‖_{L¹(𝕋²)} ≤ ‖f‖_{L¹(𝕋²)}`.
  `integral_cell_cv_eq`: equality for `f ≥ 0`.
* `mu`, `isKernel_mu`: the kernels `μ_i`; `sigma`: the scales `σ_i = 160 ρ_i`; `calM`,
  `calM_cv_le`, `exists_small_increment`: the numbers `𝓜_i` and the pigeonhole.
* `lintegral_cell_sub_cv_le`: `‖b - b ⋆ μ‖_{L¹} ≤ r ‖Db‖_{L¹}` if `μ` vanishes outside `B_r`.
* `frobMap`: the Frobenius norm and inner product are those of a Euclidean space, so that
  `offPart_sq_le` is the inequality `|V - max(⟨V,U⟩,0) U|² ≤ 2|V|(|V| - ⟨V,U⟩)`; `unitDir` is
  `U = F̄ / |F̄|`.
* `alignment_fixed`: the alignment bound at one time.
* `gradientSize_cv_etaS_le`, `norm_fderiv_cv_etaS_le`: the bounds (`e:Finfty`) of `F = G ⋆ η_{σ'}`
  and its derivative by local `L¹` norms of `G`.
-/

noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal ContDiff Convolution

namespace Bressan.DoubleLog

open Bressan

/-! ## The kernels `η_s` -/

/-- The tent function `max 0 (min 1 (2 - 2‖y‖))`. -/
def eta0 (y : Plane) : ℝ := max 0 (min 1 (2 - 2 * ‖y‖))

theorem eta0_nonneg (y : Plane) : 0 ≤ eta0 y := le_max_left _ _

theorem eta0_le_one (y : Plane) : eta0 y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem eta0_eq_zero {y : Plane} (h : 1 ≤ ‖y‖) : eta0 y = 0 := by
  unfold eta0
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem eta0_eq_one {y : Plane} (h : ‖y‖ ≤ 1 / 2) : eta0 y = 1 := by
  unfold eta0
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem continuous_eta0 : Continuous eta0 := by
  unfold eta0; fun_prop

theorem lipschitzWith_eta0 : LipschitzWith 2 eta0 := by
  have h1 : LipschitzWith 2 (fun y : Plane => 2 - 2 * ‖y‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_ofNat, dist_eq_norm, Real.norm_eq_abs]
    have := abs_norm_sub_norm_le x y
    rw [show 2 - 2 * ‖x‖ - (2 - 2 * ‖y‖) = -(2 * (‖x‖ - ‖y‖)) by ring, abs_neg, abs_mul]
    norm_num
    linarith
  have h2 : LipschitzWith 1 (fun r : ℝ => max 0 (min 1 r)) := by
    have := (LipschitzWith.id (α := ℝ)).const_min 1
    simpa using this.const_max 0
  have := h2.comp h1
  rw [one_mul] at this
  exact this

theorem hasCompactSupport_eta0 : HasCompactSupport eta0 := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 1) ?_
  intro y hy
  by_contra h
  exact hy (eta0_eq_zero (le_of_lt (by simpa using h)))

theorem integrable_eta0 : Integrable eta0 :=
  continuous_eta0.integrable_of_hasCompactSupport hasCompactSupport_eta0

theorem volume_real_ball (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, volume_ball_plane x hr, ENNReal.toReal_ofReal (by positivity)]

/-- The normalizing constant `c_η = ∫ η₀`. -/
def etaC : ℝ := ∫ y, eta0 y

theorem pi_div_four_le_etaC : Real.pi / 4 ≤ etaC := by
  have h1 : ∫ y in Metric.ball (0 : Plane) (1 / 2), eta0 y = Real.pi / 4 := by
    rw [setIntegral_congr_fun measurableSet_ball (fun y hy => eta0_eq_one
      (by simpa using (mem_ball_zero_iff.1 hy).le)), setIntegral_const, smul_eq_mul, mul_one,
      volume_real_ball _ (by norm_num)]
    ring
  rw [← h1]
  exact setIntegral_le_integral integrable_eta0 (Filter.Eventually.of_forall eta0_nonneg)

theorem etaC_le_pi : etaC ≤ Real.pi := by
  have h0 : etaC = ∫ y in Metric.ball (0 : Plane) 1, eta0 y := by
    unfold etaC
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => eta0_eq_zero ?_
    simpa using hy
  rw [h0]
  calc ∫ y in Metric.ball (0 : Plane) 1, eta0 y ≤ ∫ y in Metric.ball (0 : Plane) 1, (1 : ℝ) :=
        setIntegral_mono_on integrable_eta0.integrableOn (integrableOn_const (by simp))
          measurableSet_ball fun y _ => eta0_le_one y
    _ = Real.pi := by
        rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_ball _ (by norm_num)]; ring

theorem etaC_pos : 0 < etaC := lt_of_lt_of_le (by positivity [Real.pi_pos]) pi_div_four_le_etaC

/-- The kernel `η_s(y) = s⁻² η(s⁻¹ y)`, with `η = η₀ / c_η`. -/
def etaS (s : ℝ) (y : Plane) : ℝ := (etaC * s ^ 2)⁻¹ * eta0 (s⁻¹ • y)

theorem etaS_nonneg (s : ℝ) (y : Plane) : 0 ≤ etaS s y :=
  mul_nonneg (inv_nonneg.2 (mul_nonneg etaC_pos.le (sq_nonneg s))) (eta0_nonneg _)

theorem continuous_etaS (s : ℝ) : Continuous (etaS s) := by
  unfold etaS
  exact continuous_const.mul (continuous_eta0.comp (continuous_const_smul _))

theorem etaS_eq_zero {s : ℝ} (hs : 0 < s) {y : Plane} (h : s ≤ ‖y‖) : etaS s y = 0 := by
  unfold etaS
  rw [eta0_eq_zero, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
  rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith

theorem integral_etaS {s : ℝ} (hs : 0 < s) : ∫ y, etaS s y = 1 := by
  unfold etaS
  rw [integral_const_mul]
  have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Plane) eta0 hs.le
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at this
  rw [this]
  change (etaC * s ^ 2)⁻¹ * (s ^ 2 * etaC) = 1
  have := etaC_pos
  field_simp

theorem etaS_le {s : ℝ} (hs : 0 < s) (y : Plane) : etaS s y ≤ 4 / (Real.pi * s ^ 2) := by
  unfold etaS
  have hc := pi_div_four_le_etaC
  have hp := Real.pi_pos
  have hcp := etaC_pos
  have h1 : (etaC * s ^ 2)⁻¹ ≤ 4 / (Real.pi * s ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg s]
  calc (etaC * s ^ 2)⁻¹ * eta0 (s⁻¹ • y) ≤ (etaC * s ^ 2)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (eta0_le_one _) (inv_nonneg.2 (mul_nonneg etaC_pos.le (sq_nonneg s)))
    _ ≤ _ := by rw [mul_one]; exact h1

theorem etaS_ge {s : ℝ} (hs : 0 < s) {y : Plane} (hy : ‖y‖ ≤ s / 2) :
    1 / (Real.pi * s ^ 2) ≤ etaS s y := by
  unfold etaS
  rw [eta0_eq_one, mul_one]
  · have hc := etaC_le_pi
    have hcp := etaC_pos
    have hp := Real.pi_pos
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg s]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div, div_le_iff₀ hs]
    linarith

theorem abs_etaS_sub_le {s : ℝ} (hs : 0 < s) (x y : Plane) :
    |etaS s x - etaS s y| ≤ 8 / (Real.pi * s ^ 3) * ‖x - y‖ := by
  unfold etaS
  have hcp := etaC_pos
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have h2 := lipschitzWith_eta0.dist_le_mul (s⁻¹ • x) (s⁻¹ • y)
  rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hs.le] at h2
  have hc := pi_div_four_le_etaC
  have hp := Real.pi_pos
  have h1 : (etaC * s ^ 2)⁻¹ ≤ 4 / (Real.pi * s ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg s]
  calc (etaC * s ^ 2)⁻¹ * |eta0 (s⁻¹ • x) - eta0 (s⁻¹ • y)|
      ≤ (4 / (Real.pi * s ^ 2)) * (2 * (s⁻¹ * ‖x - y‖)) := by
        refine mul_le_mul h1 (by simpa using h2) (abs_nonneg _) (by positivity)
    _ = 8 / (Real.pi * s ^ 3) * ‖x - y‖ := by field_simp; ring

/-! ## Kernels and convolution -/

/-- A continuous probability density on the plane that vanishes outside the disk `B_r`. -/
structure IsKernel (μ : Plane → ℝ) (r : ℝ) : Prop where
  continuous : Continuous μ
  nonneg : ∀ y, 0 ≤ μ y
  integral_eq : ∫ y, μ y = 1
  zero_of_le : ∀ y, r ≤ ‖y‖ → μ y = 0

/-- The convolution `(μ ⋆ f)(z) = ∫ μ(y) f(z - y) dy`. -/
def cv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Plane → ℝ) (f : Plane → E) :
    Plane → E :=
  fun z => ∫ y, μ y • f (z - y)

theorem cv_eq_convolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Plane → ℝ)
    (f : Plane → E) : cv μ f = μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f := by
  ext z
  simp [cv, convolution_def]

namespace IsKernel

variable {μ : Plane → ℝ} {r : ℝ}

theorem hasCompactSupport (h : IsKernel μ r) : HasCompactSupport μ := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) r) ?_
  intro y hy
  by_contra hy'
  exact hy (h.zero_of_le y (le_of_lt (by simpa using hy')))

theorem integrable (h : IsKernel μ r) : Integrable μ :=
  h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport

theorem mono (h : IsKernel μ r) {r' : ℝ} (hr : r ≤ r') : IsKernel μ r' :=
  { h with zero_of_le := fun y hy => h.zero_of_le y (hr.trans hy) }

theorem radius_nonneg (h : IsKernel μ r) : 0 ≤ r := by
  by_contra hr
  rw [not_le] at hr
  have h0 : ∀ y, μ y = 0 := fun y => h.zero_of_le y ((norm_nonneg y).trans' hr.le)
  have := h.integral_eq
  simp [h0] at this

theorem etaS {s : ℝ} (hs : 0 < s) : IsKernel (etaS s) s :=
  { continuous := continuous_etaS s
    nonneg := etaS_nonneg s
    integral_eq := integral_etaS hs
    zero_of_le := fun _ hy => etaS_eq_zero hs hy }

theorem cv {ν : Plane → ℝ} {r' : ℝ} (hμ : IsKernel μ r) (hν : IsKernel ν r') :
    IsKernel (Bressan.DoubleLog.cv μ ν) (r + r') := by
  have hc : Bressan.DoubleLog.cv μ ν = μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ν :=
    cv_eq_convolution μ ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc]
    exact hμ.hasCompactSupport.continuous_convolution_left _ hμ.continuous
      (hν.continuous.locallyIntegrable)
  · intro z
    exact integral_nonneg fun y => mul_nonneg (hμ.nonneg y) (hν.nonneg _)
  · rw [hc]
    have := integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane)) hμ.integrable hν.integrable
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at this
    rw [this, hμ.integral_eq, hν.integral_eq, one_mul]
  · intro z hz
    unfold Bressan.DoubleLog.cv
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : r ≤ ‖y‖
    · simp [hμ.zero_of_le y hy]
    · rw [not_le] at hy
      have : r' ≤ ‖z - y‖ := by
        have := norm_sub_norm_le z y
        linarith
      simp [hν.zero_of_le _ this]

end IsKernel

theorem cv_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Plane → ℝ} {r : ℝ}
    (hμ : IsKernel μ r) {f : Plane → E} (hf : Continuous f) (z : Plane) :
    Integrable (fun y => μ y • f (z - y)) := by
  refine Continuous.integrable_of_hasCompactSupport (hμ.continuous.smul (hf.comp
    (continuous_const.sub continuous_id))) ?_
  exact hμ.hasCompactSupport.smul_right

theorem continuous_cv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {f : Plane → E} (hf : Continuous f) :
    Continuous (cv μ f) := by
  rw [cv_eq_convolution]
  exact hμ.hasCompactSupport.continuous_convolution_left _ hμ.continuous hf.locallyIntegrable

theorem cv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Plane → ℝ)
    {f : Plane → E} (hper : ∀ p k, f (p + lattice k) = f p) (z : Plane) (k : Fin 2 → ℤ) :
    cv μ f (z + lattice k) = cv μ f z := by
  unfold cv
  congr 1; ext y
  rw [add_sub_right_comm, hper]

/-- Joint continuity of a convolution that depends on a parameter. -/
theorem continuous_cv_param {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {f : X → Plane → E}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun q : X × Plane => cv μ (f q.1) q.2) := by
  have h1 : ∀ q : X × Plane, cv μ (f q.1) q.2 = ∫ y in closedBall (0 : Plane) r,
      μ y • f q.1 (q.2 - y) := by
    intro q
    unfold cv
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [hμ.zero_of_le y (le_of_lt (by simpa using hy)), zero_smul]
  simp_rw [h1]
  refine continuous_parametric_integral_of_continuous (f := fun (q : X × Plane) (y : Plane) =>
    μ y • f q.1 (q.2 - y)) ?_ (isCompact_closedBall (0 : Plane) r)
  refine (hμ.continuous.comp continuous_snd).smul ?_
  exact hf.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).sub continuous_snd))

theorem norm_cv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Plane → ℝ} {r : ℝ}
    (hμ : IsKernel μ r) (f : Plane → E) (z : Plane) :
    ‖cv μ f z‖ ≤ ∫ y, μ y * ‖f (z - y)‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext y
  rw [norm_smul, Real.norm_of_nonneg (hμ.nonneg y)]

/-! ## Contraction in `L¹` of the unit cell -/

theorem lintegral_cell_sub {φ : Plane → ℝ≥0∞} (hφ : Measurable φ)
    (hper : ∀ p k, φ (p + lattice k) = φ p) (y : Plane) :
    ∫⁻ z in unitCell, φ (z - y) = ∫⁻ z in unitCell, φ z :=
  lintegral_cell_comp (F := fun z => z - y) (measurePreserving_sub_right volume y)
    (fun p k => by show p + lattice k - y = p - y + lattice k; abel) hφ hper

theorem lintegral_cell_cv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {f : Plane → E} (hf : Continuous f)
    (hper : ∀ p k, f (p + lattice k) = f p) :
    ∫⁻ z in unitCell, ‖cv μ f z‖ₑ ≤ ∫⁻ z in unitCell, ‖f z‖ₑ := by
  have hfm : Measurable fun z => ‖f z‖ₑ := hf.enorm.measurable
  calc ∫⁻ z in unitCell, ‖cv μ f z‖ₑ
      ≤ ∫⁻ z in unitCell, ∫⁻ y, ENNReal.ofReal (μ y) * ‖f (z - y)‖ₑ := by
        refine lintegral_mono fun z => (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        refine lintegral_congr fun y => ?_
        rw [enorm_smul, Real.enorm_of_nonneg (hμ.nonneg y)]
    _ = ∫⁻ y, ∫⁻ z in unitCell, ENNReal.ofReal (μ y) * ‖f (z - y)‖ₑ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (ENNReal.measurable_ofReal.comp (hμ.continuous.measurable.comp measurable_snd)).mul
          (hf.comp (continuous_fst.sub continuous_snd)).enorm.measurable
    _ = ∫⁻ y, ENNReal.ofReal (μ y) * ∫⁻ z in unitCell, ‖f z‖ₑ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_cell_sub hfm (fun p k => by simp [hper]) y]
    _ = (∫⁻ y, ENNReal.ofReal (μ y)) * ∫⁻ z in unitCell, ‖f z‖ₑ :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hμ.continuous.measurable)
    _ = ∫⁻ z in unitCell, ‖f z‖ₑ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hμ.integrable
          (Filter.Eventually.of_forall hμ.nonneg), hμ.integral_eq, ENNReal.ofReal_one, one_mul]

theorem integral_cell_norm_cv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {f : Plane → E}
    (hf : Continuous f) (hper : ∀ p k, f (p + lattice k) = f p) :
    ∫ z in unitCell, ‖cv μ f z‖ ≤ ∫ z in unitCell, ‖f z‖ := by
  have h1 := integrableOn_cell (continuous_cv hμ hf).norm
  have h2 := integrableOn_cell hf.norm
  have := lintegral_cell_cv_le hμ hf hper
  simp only [← ofReal_norm] at this
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (Filter.Eventually.of_forall fun _ => norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal h2 (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    at this
  rw [ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg TorusArea.unitCell_measurable
    fun _ _ => norm_nonneg _)] at this
  exact this

/-! ## Differentiation of a convolution -/

theorem hasFDerivAt_cv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {f : Plane → E} (hf : ContDiff ℝ 1 f)
    (z : Plane) : HasFDerivAt (cv μ f) (cv μ (fun w => fderiv ℝ f w) z) z := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) (‖z‖ + 1 + r)).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  have hr := hμ.radius_nonneg
  have hC0 : ∀ w ∈ closedBall (0 : Plane) (‖z‖ + 1 + r), ‖fderiv ℝ f w‖ ≤ max C 0 :=
    fun w hw => (hC w hw).trans (le_max_left _ _)
  have hcont : Continuous fun w => fderiv ℝ f w := hf.continuous_fderiv one_ne_zero
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure Plane))
    (F := fun x y => μ y • f (x - y)) (F' := fun x y => μ y • fderiv ℝ f (x - y)) (x₀ := z)
    (bound := fun y => μ y * max C 0) (s := ball z 1) (ball_mem_nhds z one_pos)
    (Filter.Eventually.of_forall fun x => (hμ.continuous.smul (hf.continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (cv_integrable hμ hf.continuous z)
    (hμ.continuous.smul (hcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y x hx => ?_)
    (hμ.integrable.mul_const _)
    (Filter.Eventually.of_forall fun y x hx => ?_)
  · exact key
  · by_cases hy : r ≤ ‖y‖
    · simp [hμ.zero_of_le y hy]
    · rw [not_le] at hy
      rw [norm_smul, Real.norm_of_nonneg (hμ.nonneg y)]
      refine mul_le_mul_of_nonneg_left (hC0 _ ?_) (hμ.nonneg y)
      rw [mem_closedBall_zero_iff]
      have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      have h2 : ‖x‖ ≤ ‖z‖ + 1 := by
        have := mem_ball_iff_norm.1 hx
        have := norm_le_insert' x z
        linarith
      linarith
  · have h1 : HasFDerivAt (fun x => f (x - y)) (fderiv ℝ f (x - y)) x := by
      have h := ((hf.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    exact h1.const_smul (μ y)

theorem fderiv_cv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {f : Plane → E} (hf : ContDiff ℝ 1 f) :
    fderiv ℝ (cv μ f) = cv μ (fun w => fderiv ℝ f w) := by
  ext z : 1
  exact (hasFDerivAt_cv hμ hf z).fderiv

universe u in
theorem contDiff_cv_nat {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : Plane → E),
      ContDiff ℝ ∞ f → ContDiff ℝ n (cv μ f) := by
  induction n with
  | zero =>
    intro E _ _ _ f hf
    exact contDiff_zero.2 (continuous_cv hμ hf.continuous)
  | succ n ih =>
    intro E _ _ _ f hf
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hasFDerivAt_cv hμ hf1 z).differentiableAt, fun h => by simp at h, ?_⟩
    rw [fderiv_cv hμ hf1]
    exact ih (Plane →L[ℝ] E) _ (hf.fderiv_right (m := ∞) (by simp))

theorem contDiff_cv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {f : Plane → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cv μ f) :=
  contDiff_infty.2 fun n => contDiff_cv_nat hμ n E f hf

/-! ## Convolution and continuous linear maps, associativity -/

theorem map_cv {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) (Φ : E →L[ℝ] E') {f : Plane → E}
    (hf : Continuous f) (z : Plane) : Φ (cv μ f z) = cv μ (fun w => Φ (f w)) z := by
  unfold cv
  rw [← ContinuousLinearMap.integral_comp_comm Φ (cv_integrable hμ hf z)]
  simp

theorem cv_cv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {η μ : Plane → ℝ} {r r' : ℝ} (hη : IsKernel η r) (hμ : IsKernel μ r') {f : Plane → E}
    (hf : Continuous f) : cv (cv η μ) f = cv η (cv μ f) := by
  ext z
  have hL : ∀ (x : ℝ) (y : ℝ) (w : E), (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) x y) w =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) x
      ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) y w) := by
    intro x y w
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact mul_smul x y w
  have := convolution_assoc (μ := (volume : Measure Plane)) (ν := (volume : Measure Plane))
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hL (x₀ := z)
    (f := η) (g := μ) (k := f)
    hη.continuous.aestronglyMeasurable hμ.continuous.aestronglyMeasurable
    hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hη.hasCompactSupport.convolutionExists_left_of_continuous_right
      _ hη.continuous.locallyIntegrable hμ.continuous y)
    (Filter.Eventually.of_forall fun y => hμ.hasCompactSupport.norm.convolutionExists_left_of_continuous_right
      _ hμ.continuous.norm.locallyIntegrable hf.norm y)
    (hη.hasCompactSupport.norm.convolutionExists_left_of_continuous_right _
      hη.continuous.norm.locallyIntegrable
      (hμ.hasCompactSupport.norm.continuous_convolution_left _ hμ.continuous.norm
        hf.norm.locallyIntegrable) z)
  rw [cv_eq_convolution, cv_eq_convolution, cv_eq_convolution, cv_eq_convolution]
  exact this

/-! ## Frobenius coordinates of matrices -/

/-- The columns `(L e₀, L e₁)` of a matrix `L`, with the Euclidean norm of the pair. -/
def frobMap : (Plane →L[ℝ] Plane) →L[ℝ] PiLp 2 (fun _ : Fin 2 => Plane) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => Plane)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 =>
      ContinuousLinearMap.apply ℝ Plane (EuclideanSpace.single i (1 : ℝ)))

theorem frobMap_apply (L : Plane →L[ℝ] Plane) (i : Fin 2) :
    frobMap L i = L (EuclideanSpace.single i (1 : ℝ)) := rfl

theorem gradientSize_eq_norm (L : Plane →L[ℝ] Plane) : gradientSize L = ‖frobMap L‖ := by
  rw [PiLp.norm_eq_of_L2]; rfl

theorem frobInner_eq (A B : Plane →L[ℝ] Plane) :
    frobInner A B = inner ℝ (frobMap A) (frobMap B) := by
  rw [PiLp.inner_apply]
  rfl

theorem gradientSize_smul' (c : ℝ) (L : Plane →L[ℝ] Plane) :
    gradientSize (c • L) = |c| * gradientSize L := by
  rw [gradientSize_eq_norm, gradientSize_eq_norm, map_smul, norm_smul, Real.norm_eq_abs]

theorem gradientSize_sub_le (A B : Plane →L[ℝ] Plane) :
    gradientSize (A - B) ≤ gradientSize A + gradientSize B := by
  rw [gradientSize_eq_norm, gradientSize_eq_norm, gradientSize_eq_norm, map_sub]
  exact norm_sub_le _ _

theorem gradientSize_zero : gradientSize 0 = 0 := by
  rw [gradientSize_eq_norm, map_zero, norm_zero]

theorem continuous_gradientSize' : Continuous gradientSize := by
  have : gradientSize = fun L => ‖frobMap L‖ := funext gradientSize_eq_norm
  rw [this]
  exact frobMap.continuous.norm

theorem frobInner_self (A : Plane →L[ℝ] Plane) : frobInner A A = gradientSize A ^ 2 := by
  rw [frobInner_eq, gradientSize_eq_norm, real_inner_self_eq_norm_sq]

theorem norm_le_gradientSize (L : Plane →L[ℝ] Plane) : ‖L‖ ≤ gradientSize L := by
  refine L.opNorm_le_bound (gradientSize_nonneg L) fun v => ?_
  set a := ‖L (EuclideanSpace.single 0 (1 : ℝ))‖ with ha
  set b := ‖L (EuclideanSpace.single 1 (1 : ℝ))‖ with hb
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have h1 : ‖L v‖ ≤ |v 0| * a + |v 1| * b := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hg : gradientSize L = Real.sqrt (a ^ 2 + b ^ 2) := by
    unfold gradientSize; rw [Fin.sum_univ_two]
  have hn : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have h2 : (|v 0| * a + |v 1| * b) ^ 2 ≤ (a ^ 2 + b ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    have := sq_abs (v 0); have := sq_abs (v 1)
    nlinarith [sq_nonneg (|v 0| * b - |v 1| * a)]
  refine h1.trans ?_
  rw [hg, hn, ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le h2

/-- The trace as a continuous linear map on matrices. -/
def traceCLM : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => LinearMap.trace ℝ Plane L.toLinearMap
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp }

theorem traceCLM_apply (L : Plane →L[ℝ] Plane) :
    traceCLM L = LinearMap.trace ℝ Plane L.toLinearMap := rfl

/-! ## The alignment inequality -/

theorem offPart_sq_le (V U : Plane →L[ℝ] Plane) (hU : gradientSize U = 1) :
    gradientSize (offPart U V) ^ 2 ≤
      2 * gradientSize V * (gradientSize V - frobInner V U) := by
  have hu : ‖frobMap U‖ = 1 := by rw [← gradientSize_eq_norm, hU]
  have hoff : frobMap (offPart U V) = frobMap V - max (inner ℝ (frobMap V) (frobMap U)) 0 •
      frobMap U := by
    unfold offPart
    rw [map_sub, map_smul, frobInner_eq]
  rw [gradientSize_eq_norm (offPart U V), hoff, gradientSize_eq_norm V, frobInner_eq]
  set v := frobMap V
  set u := frobMap U
  set a := inner ℝ v u with ha
  have hcs : |a| ≤ ‖v‖ := by
    have := abs_real_inner_le_norm v u
    rwa [hu, mul_one] at this
  have hv0 := norm_nonneg v
  rcases le_or_gt a 0 with h | h
  · rw [max_eq_right h, zero_smul, sub_zero]
    nlinarith [abs_nonneg a, neg_abs_le a]
  · rw [max_eq_left h.le, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos h, hu, ← ha]
    have : a ≤ ‖v‖ := (le_abs_self a).trans hcs
    nlinarith

theorem le_half_of_sq_le {a c d l : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hl : 0 < l) (hcd : a ^ 2 ≤ c * d) :
    a ≤ (l * c + d / l) / 2 := by
  have h1 : 0 ≤ (l * c + d / l) / 2 := by positivity
  have h2 : ((l * c + d / l) / 2) ^ 2 ≥ c * d := by
    have : (l * c) * (d / l) = c * d := by field_simp
    nlinarith [sq_nonneg (l * c - d / l)]
  by_contra h
  push Not at h
  nlinarith

/-! ## The kernels `μ_i` -/

/-- `muAux σ J n` is `μ_{J-n}`: `μ_J = η_{σ_J}` and `μ_i = η_{σ_i} ⋆ μ_{i+1}`. -/
def muAux (σ : ℕ → ℝ) (J : ℕ) : ℕ → Plane → ℝ
  | 0 => etaS (σ J)
  | n + 1 => cv (etaS (σ (J - (n + 1)))) (muAux σ J n)

/-- The kernel `μ_i` of Step 1 of Section 6. -/
def mu (σ : ℕ → ℝ) (J i : ℕ) : Plane → ℝ := muAux σ J (J - i)

theorem mu_self (σ : ℕ → ℝ) (J : ℕ) : mu σ J J = etaS (σ J) := by
  simp [mu, muAux]

theorem mu_succ (σ : ℕ → ℝ) {J i : ℕ} (hi : i < J) :
    mu σ J i = cv (etaS (σ i)) (mu σ J (i + 1)) := by
  have h1 : J - i = (J - (i + 1)) + 1 := by omega
  have h2 : J - (J - (i + 1) + 1) = i := by omega
  unfold mu
  rw [h1, muAux, h2]

theorem isKernel_muAux {σ : ℕ → ℝ} (hσ : ∀ i, 0 < σ i) (hσ2 : ∀ i, σ (i + 1) ≤ σ i / 2) (J : ℕ) :
    ∀ n, n ≤ J → IsKernel (muAux σ J n) (2 * σ (J - n)) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact (IsKernel.etaS (hσ J)).mono (by rw [Nat.sub_zero]; linarith [hσ J])
  | succ n ih =>
    intro hn
    have h := (IsKernel.etaS (hσ (J - (n + 1)))).cv (ih (by omega))
    refine h.mono ?_
    have h1 : J - n = J - (n + 1) + 1 := by omega
    rw [h1]
    have := hσ2 (J - (n + 1))
    linarith

theorem isKernel_mu {σ : ℕ → ℝ} (hσ : ∀ i, 0 < σ i) (hσ2 : ∀ i, σ (i + 1) ≤ σ i / 2) {J i : ℕ}
    (hi : i ≤ J) : IsKernel (mu σ J i) (2 * σ i) := by
  have := isKernel_muAux hσ hσ2 J (J - i) (by omega)
  have h : J - (J - i) = i := by omega
  rw [h] at this
  exact this

/-- The scales `σ_i = 160 ρ_i`. -/
def sigma (Λ : ℝ) (i : ℕ) : ℝ := 160 * scaleρ Λ i

theorem sigma_pos {Λ : ℝ} (hΛ : 1 < Λ) (i : ℕ) : 0 < sigma Λ i :=
  mul_pos (by norm_num) (scaleρ_pos hΛ i)

theorem scaleρ_succ {Λ : ℝ} (hΛ : 1 < Λ) (i : ℕ) :
    scaleρ Λ (i + 1) = scaleρ Λ i / (⌈16000 * Λ⌉₊ : ℝ) := by
  have h1 : (0 : ℝ) < ⌈16000 * Λ⌉₊ := by
    have : (16000 * Λ) ≤ ⌈16000 * Λ⌉₊ := Nat.le_ceil _
    linarith
  unfold scaleρ gridN
  push_cast
  rw [pow_succ]
  have : (0 : ℝ) < 1000 * (⌈16000 * Λ⌉₊ : ℝ) ^ i := by positivity
  field_simp

theorem sigma_succ_le {Λ : ℝ} (hΛ : 1 < Λ) (i : ℕ) :
    sigma Λ (i + 1) ≤ sigma Λ i / (16000 * Λ) := by
  unfold sigma
  rw [scaleρ_succ hΛ i]
  have h1 : 16000 * Λ ≤ (⌈16000 * Λ⌉₊ : ℝ) := Nat.le_ceil _
  have hρ := scaleρ_pos hΛ i
  have hΛ0 : 0 < Λ := by linarith
  rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

theorem sigma_succ_le_half {Λ : ℝ} (hΛ : 1 < Λ) (i : ℕ) :
    sigma Λ (i + 1) ≤ sigma Λ i / 2 := by
  refine (sigma_succ_le hΛ i).trans ?_
  have := sigma_pos hΛ i
  gcongr
  nlinarith

theorem sigma_succ_le_delta {Λ : ℝ} (hΛ : 1 < Λ) (i : ℕ) :
    sigma Λ (i + 1) ≤ scaleδ Λ i / 100 := by
  refine (sigma_succ_le hΛ i).trans (le_of_eq ?_)
  have hΛ0 : 0 < Λ := by linarith
  unfold sigma scaleδ
  field_simp
  ring

/-! ## The quantities `𝓜_i` and the pigeonhole -/

theorem integral_cell_gradientSize_cv_le {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r)
    {f : Plane → Plane →L[ℝ] Plane} (hf : Continuous f)
    (hper : ∀ p k, f (p + lattice k) = f p) :
    ∫ z in unitCell, gradientSize (cv μ f z) ≤ ∫ z in unitCell, gradientSize (f z) := by
  have h := integral_cell_norm_cv_le hμ (frobMap.continuous.comp hf)
    (fun p k => by simp only [Function.comp, hper])
  simp only [gradientSize_eq_norm]
  convert h using 3
  · rename_i z
    exact congrArg norm (map_cv hμ frobMap hf z)
  · rfl

theorem continuous_cellIntegral {h : ℝ → Plane → ℝ} (hh : Continuous (Function.uncurry h)) :
    Continuous fun t => ∫ z in unitCell, h t z := by
  simp_rw [integral_cell]
  refine continuous_parametric_integral_of_continuous (f := fun t (q : ℝ × ℝ) => h t (pt q.1 q.2))
    ?_ (isCompact_Icc.prod isCompact_Icc)
  exact hh.comp (continuous_fst.prodMk (continuous_pt.comp continuous_snd))

/-- `𝓘 μ D t = ∫_{𝕋²} |D(t) ⋆ μ|`. -/
def cellNorm (μ : Plane → ℝ) (D : ℝ → Plane → Plane →L[ℝ] Plane) (t : ℝ) : ℝ :=
  ∫ z in unitCell, gradientSize (cv μ (D t) z)

/-- `𝓜 μ D = ∫₀¹ ∫_{𝕋²} |D(t) ⋆ μ|`. -/
def calM (μ : Plane → ℝ) (D : ℝ → Plane → Plane →L[ℝ] Plane) : ℝ :=
  ∫ t in (0 : ℝ)..1, cellNorm μ D t

theorem continuous_cellNorm {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r)
    {D : ℝ → Plane → Plane →L[ℝ] Plane} (hD : Continuous (Function.uncurry D)) :
    Continuous (cellNorm μ D) := by
  refine continuous_cellIntegral (h := fun t z => gradientSize (cv μ (D t) z)) ?_
  exact continuous_gradientSize'.comp (continuous_cv_param hμ hD)

theorem cellNorm_nonneg (μ : Plane → ℝ) (D : ℝ → Plane → Plane →L[ℝ] Plane) (t : ℝ) :
    0 ≤ cellNorm μ D t :=
  setIntegral_nonneg TorusArea.unitCell_measurable fun _ _ => gradientSize_nonneg _

theorem cellNorm_cv_le {η μ : Plane → ℝ} {r r' : ℝ} (hη : IsKernel η r) (hμ : IsKernel μ r')
    {D : ℝ → Plane → Plane →L[ℝ] Plane} (hD : Continuous (Function.uncurry D))
    (hper : ∀ t p k, D t (p + lattice k) = D t p) (t : ℝ) :
    cellNorm (cv η μ) D t ≤ cellNorm μ D t := by
  unfold cellNorm
  have hDt : Continuous (D t) := hD.comp (continuous_const.prodMk continuous_id)
  have h1 : ∀ z, cv (cv η μ) (D t) z = cv η (cv μ (D t)) z := fun z => by rw [cv_cv hη hμ hDt]
  simp_rw [h1]
  exact integral_cell_gradientSize_cv_le hη (continuous_cv hμ hDt) (cv_periodic μ (hper t))

theorem cellNorm_le {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r)
    {D : ℝ → Plane → Plane →L[ℝ] Plane} (hD : Continuous (Function.uncurry D))
    (hper : ∀ t p k, D t (p + lattice k) = D t p) (t : ℝ) :
    cellNorm μ D t ≤ ∫ z in unitCell, gradientSize (D t z) := by
  have hDt : Continuous (D t) := hD.comp (continuous_const.prodMk continuous_id)
  exact integral_cell_gradientSize_cv_le hμ hDt (hper t)

theorem calM_cv_le {η μ : Plane → ℝ} {r r' : ℝ} (hη : IsKernel η r) (hμ : IsKernel μ r')
    {D : ℝ → Plane → Plane →L[ℝ] Plane} (hD : Continuous (Function.uncurry D))
    (hper : ∀ t p k, D t (p + lattice k) = D t p) :
    calM (cv η μ) D ≤ calM μ D := by
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_cellNorm (hη.cv hμ) hD).intervalIntegrable _ _)
    ((continuous_cellNorm hμ hD).intervalIntegrable _ _) fun t _ => ?_
  exact cellNorm_cv_le hη hμ hD hper t

theorem exists_small_increment {m : ℕ → ℝ} {J : ℕ} (hJ : 1 ≤ J) {M : ℝ}
    (hM : m J ≤ M) (h0 : 0 ≤ m 0) :
    ∃ j < J, m (j + 1) - m j ≤ M / J := by
  by_contra h
  push Not at h
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hsum : ∑ j ∈ Finset.range J, (m (j + 1) - m j) = m J - m 0 := Finset.sum_range_sub m J
  have hlt : ∑ j ∈ Finset.range J, M / (J : ℝ) < ∑ j ∈ Finset.range J, (m (j + 1) - m j) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩
      fun j hj => h j (Finset.mem_range.1 hj)
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hJ'.ne'] at hlt
  linarith

/-! ## The alignment bound at a fixed time -/

theorem cv_eq_integral_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Plane → ℝ)
    (f : Plane → E) (y : Plane) : cv μ f y = ∫ z, μ (y - z) • f z := by
  unfold cv
  rw [← integral_sub_left_eq_self (fun z => μ (y - z) • f z) volume y]
  simp

theorem hasCompactSupport_shift {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) (y : Plane) :
    HasCompactSupport fun z => μ (y - z) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r) ?_
  intro z hz
  by_contra hz'
  refine hz (hμ.zero_of_le _ ?_)
  rw [mem_closedBall, dist_eq_norm] at hz'
  rw [norm_sub_rev]
  exact le_of_lt (not_le.1 hz')

theorem integrable_shift_mul {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {g : Plane → ℝ}
    (hg : Continuous g) (y : Plane) : Integrable fun z => μ (y - z) * g z :=
  Continuous.integrable_of_hasCompactSupport
    ((hμ.continuous.comp (continuous_const.sub continuous_id)).mul hg)
    ((hasCompactSupport_shift hμ y).mul_right)

theorem integral_kernel_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) (Λ : E →L[ℝ] ℝ) {f : Plane → E}
    (hf : Continuous f) (y : Plane) :
    ∫ z, μ (y - z) * Λ (f z) = Λ (cv μ f y) := by
  rw [cv_eq_integral_left, ← ContinuousLinearMap.integral_comp_comm Λ]
  · simp
  · exact (hμ.continuous.comp (continuous_const.sub continuous_id)).smul hf |>.integrable_of_hasCompactSupport
      ((hasCompactSupport_shift hμ y).smul_right)

theorem lintegral_cell_kernel_mul {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {φ : Plane → ℝ≥0∞}
    (hφ : Measurable φ) (hper : ∀ p k, φ (p + lattice k) = φ p) :
    ∫⁻ z in unitCell, ∫⁻ y, ENNReal.ofReal (μ y) * φ (z - y) = ∫⁻ z in unitCell, φ z := by
  calc ∫⁻ z in unitCell, ∫⁻ y, ENNReal.ofReal (μ y) * φ (z - y)
      = ∫⁻ y, ∫⁻ z in unitCell, ENNReal.ofReal (μ y) * φ (z - y) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (ENNReal.measurable_ofReal.comp (hμ.continuous.measurable.comp measurable_snd)).mul
          (hφ.comp (measurable_fst.sub measurable_snd))
    _ = ∫⁻ y, ENNReal.ofReal (μ y) * ∫⁻ z in unitCell, φ z := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_cell_sub hφ hper y]
    _ = (∫⁻ y, ENNReal.ofReal (μ y)) * ∫⁻ z in unitCell, φ z :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp hμ.continuous.measurable)
    _ = ∫⁻ z in unitCell, φ z := by
        rw [← ofReal_integral_eq_lintegral_ofReal hμ.integrable
          (Filter.Eventually.of_forall hμ.nonneg), hμ.integral_eq, ENNReal.ofReal_one, one_mul]

theorem integral_cell_cv_eq {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {g : Plane → ℝ}
    (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (hper : ∀ p k, g (p + lattice k) = g p) :
    ∫ z in unitCell, cv μ g z = ∫ z in unitCell, g z := by
  have h0 : ∀ z, 0 ≤ cv μ g z := fun z =>
    integral_nonneg fun y => mul_nonneg (hμ.nonneg y) (hg0 _)
  have h1 := integrableOn_cell (continuous_cv hμ hg)
  have h2 := integrableOn_cell hg
  have key : ∀ z, ENNReal.ofReal (cv μ g z) =
      ∫⁻ y, ENNReal.ofReal (μ y) * ENNReal.ofReal (g (z - y)) := by
    intro z
    unfold cv
    rw [ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun y => ?_
      rw [smul_eq_mul, ENNReal.ofReal_mul (hμ.nonneg y)]
    · simpa using cv_integrable hμ hg z
    · exact Filter.Eventually.of_forall fun y => mul_nonneg (hμ.nonneg y) (hg0 _)
  have hgm : Measurable fun z => ENNReal.ofReal (g z) := ENNReal.measurable_ofReal.comp hg.measurable
  have := lintegral_cell_kernel_mul hμ hgm (fun p k => by simp only [hper])
  simp_rw [← key] at this
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (Filter.Eventually.of_forall h0),
    ← ofReal_integral_eq_lintegral_ofReal h2 (Filter.Eventually.of_forall hg0)] at this
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg TorusArea.unitCell_measurable
    fun _ _ => h0 _) (setIntegral_nonneg TorusArea.unitCell_measurable fun _ _ => hg0 _)).1 this

theorem frobInner_le_gradientSize (A B : Plane →L[ℝ] Plane) (hB : gradientSize B = 1) :
    frobInner A B ≤ gradientSize A := by
  rw [frobInner_eq, gradientSize_eq_norm]
  have hB' : ‖frobMap B‖ = 1 := by rw [← gradientSize_eq_norm, hB]
  have := real_inner_le_norm (frobMap A) (frobMap B)
  rwa [hB', mul_one] at this

/-- The inner product with a fixed matrix, as a continuous linear form. -/
def frobInnerCLM (B : Plane →L[ℝ] Plane) : (Plane →L[ℝ] Plane) →L[ℝ] ℝ :=
  (innerSL ℝ (frobMap B)).comp frobMap

theorem frobInnerCLM_apply (A B : Plane →L[ℝ] Plane) : frobInnerCLM B A = frobInner A B := by
  rw [frobInner_eq, real_inner_comm]
  rfl

theorem gradientSize_cv_le {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r)
    {f : Plane → Plane →L[ℝ] Plane} (hf : Continuous f) (z : Plane) :
    gradientSize (cv μ f z) ≤ cv μ (fun w => gradientSize (f w)) z := by
  have := norm_cv_le hμ (fun w => frobMap (f w)) z
  rw [gradientSize_eq_norm, map_cv hμ frobMap hf]
  refine this.trans (le_of_eq ?_)
  unfold cv
  congr 1; ext y
  simp only [smul_eq_mul, gradientSize_eq_norm]

/-- The alignment bound (9) for one time: the integral over `𝕋²` of the integral over the disk
`B_{σ/2}(y)` of `|E_y|` is at most `πσ²` times the arithmetic-geometric mean bound
`l I + (I - Ī)/(2l)`, where `I = ∫ |F|` and `Ī = ∫ |F ⋆ η_σ|`. -/
theorem alignment_fixed {F : Plane → Plane →L[ℝ] Plane} (hF : Continuous F)
    (hFper : ∀ p k, F (p + lattice k) = F p) {σ : ℝ} (hσ : 0 < σ)
    {U : Plane → Plane →L[ℝ] Plane} (hU1 : ∀ y, gradientSize (U y) = 1)
    (hUF : ∀ y, frobInner (cv (etaS σ) F y) (U y) = gradientSize (cv (etaS σ) F y))
    {l : ℝ} (hl : 0 < l) :
    ∫⁻ y in unitCell, ∫⁻ z in ball y (σ / 2), ENNReal.ofReal (gradientSize (offPart (U y) (F z))) ≤
      ENNReal.ofReal (Real.pi * σ ^ 2 *
        (l * (∫ y in unitCell, gradientSize (F y)) +
          ((∫ y in unitCell, gradientSize (F y)) -
            ∫ y in unitCell, gradientSize (cv (etaS σ) F y)) / (2 * l))) := by
  have hη := IsKernel.etaS hσ
  have hp := Real.pi_pos
  set η := etaS σ with hηdef
  set g : Plane → ℝ := fun z => gradientSize (F z) with hgdef
  have hg : Continuous g := continuous_gradientSize'.comp hF
  have hg0 : ∀ z, 0 ≤ g z := fun z => gradientSize_nonneg _
  have hgper : ∀ p k, g (p + lattice k) = g p := fun p k => by simp only [hgdef, hFper]
  set A : Plane → ℝ := cv η g with hAdef
  have hA : Continuous A := continuous_cv hη hg
  have hFb : Continuous (cv η F) := continuous_cv hη hF
  have hFb' : Continuous fun y => gradientSize (cv η F y) := continuous_gradientSize'.comp hFb
  set Θ : Plane → ℝ := fun y => Real.pi * σ ^ 2 * (l * A y + (A y - gradientSize (cv η F y)) / (2 * l))
    with hΘdef
  have hAnn : ∀ y, 0 ≤ A y := fun y => integral_nonneg fun z => mul_nonneg (hη.nonneg z) (hg0 _)
  have hAge : ∀ y, gradientSize (cv η F y) ≤ A y := fun y => gradientSize_cv_le hη hF y
  have hΘnn : ∀ y, 0 ≤ Θ y := fun y => by
    have := hAge y; have := hAnn y
    simp only [hΘdef]
    have : 0 ≤ A y - gradientSize (cv η F y) := by linarith
    positivity
  -- Step 1: the inner integral at a fixed point `y`
  have step1 : ∀ y, ∫⁻ z in ball y (σ / 2), ENNReal.ofReal (gradientSize (offPart (U y) (F z))) ≤
      ENNReal.ofReal (Θ y) := by
    intro y
    set Λ := frobInnerCLM (U y) with hΛ
    set h : Plane → ℝ := fun z => Real.pi * σ ^ 2 * (l * (η (y - z) * g z) +
      ((η (y - z) * g z) - η (y - z) * Λ (F z)) / (2 * l)) with hh
    have hΛg : ∀ z, Λ (F z) ≤ g z := fun z => by
      rw [hΛ, frobInnerCLM_apply]; exact frobInner_le_gradientSize _ _ (hU1 y)
    have hhφ : ∀ z, h z = Real.pi * σ ^ 2 * η (y - z) *
        (l * g z + (g z - Λ (F z)) / (2 * l)) := fun z => by simp only [hh]; ring
    have hh0 : ∀ z, 0 ≤ h z := fun z => by
      rw [hhφ]
      have := hΛg z; have := hg0 z
      have := hη.nonneg (y - z)
      positivity
    have hpint := integrable_shift_mul hη hg y
    have hqint : Integrable fun z => η (y - z) * Λ (F z) :=
      integrable_shift_mul hη (Λ.continuous.comp hF) y
    have hhint : Integrable h := by
      refine ((hpint.const_mul l).add (((hpint.sub hqint)).div_const (2 * l))).const_mul
        (Real.pi * σ ^ 2) |>.congr (Filter.Eventually.of_forall fun z => ?_)
      simp [hh]
    have hint : ∫ z, h z = Θ y := by
      have e1 : ∫ z, η (y - z) * g z = A y := by
        rw [hAdef, cv_eq_integral_left]; simp
      have e2 : ∫ z, η (y - z) * Λ (F z) = gradientSize (cv η F y) := by
        rw [integral_kernel_clm hη Λ hF y, hΛ, frobInnerCLM_apply, hUF]
      have i3 : Integrable fun z => (η (y - z) * g z - η (y - z) * Λ (F z)) / (2 * l) :=
        (hpint.sub hqint).div_const _
      simp only [hh]
      rw [integral_const_mul, integral_add (hpint.const_mul l) i3,
        integral_const_mul, integral_div, integral_sub hpint hqint, e1, e2]
    calc ∫⁻ z in ball y (σ / 2), ENNReal.ofReal (gradientSize (offPart (U y) (F z)))
        ≤ ∫⁻ z in ball y (σ / 2), ENNReal.ofReal (h z) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hw : 1 / (Real.pi * σ ^ 2) ≤ η (y - z) := by
            refine etaS_ge hσ ?_
            rw [mem_ball, dist_eq_norm] at hz
            rw [norm_sub_rev]; exact hz.le
          have hw' : 1 ≤ Real.pi * σ ^ 2 * η (y - z) := by
            rw [div_le_iff₀ (by positivity)] at hw
            nlinarith
          have hsq := offPart_sq_le (F z) (U y) (hU1 y)
          have hip : frobInner (F z) (U y) = Λ (F z) := by rw [hΛ, frobInnerCLM_apply]
          rw [hip] at hsq
          have hφ0 : 0 ≤ g z - Λ (F z) := by linarith [hΛg z]
          have hle := le_half_of_sq_le (c := 2 * g z) (d := g z - Λ (F z)) (l := l)
            (by linarith [hg0 z]) hφ0 hl hsq
          have hφ : 0 ≤ l * g z + (g z - Λ (F z)) / (2 * l) := by
            have := hg0 z
            positivity
          rw [hhφ]
          have : gradientSize (offPart (U y) (F z)) ≤ l * g z + (g z - Λ (F z)) / (2 * l) := by
            refine hle.trans (le_of_eq ?_)
            field_simp
          calc gradientSize (offPart (U y) (F z)) ≤ l * g z + (g z - Λ (F z)) / (2 * l) := this
            _ = 1 * (l * g z + (g z - Λ (F z)) / (2 * l)) := (one_mul _).symm
            _ ≤ (Real.pi * σ ^ 2 * η (y - z)) * (l * g z + (g z - Λ (F z)) / (2 * l)) :=
              mul_le_mul_of_nonneg_right hw' hφ
      _ ≤ ∫⁻ z, ENNReal.ofReal (h z) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Θ y) := by
          rw [← hint, ofReal_integral_eq_lintegral_ofReal hhint (Filter.Eventually.of_forall hh0)]
  -- Step 2: integrate over the unit cell
  have hΘc : Continuous Θ := by
    simp only [hΘdef]
    fun_prop
  calc ∫⁻ y in unitCell, ∫⁻ z in ball y (σ / 2), ENNReal.ofReal (gradientSize (offPart (U y) (F z)))
      ≤ ∫⁻ y in unitCell, ENNReal.ofReal (Θ y) := lintegral_mono step1
    _ = ENNReal.ofReal (∫ y in unitCell, Θ y) :=
        (ofReal_integral_eq_lintegral_ofReal (integrableOn_cell hΘc)
          (Filter.Eventually.of_forall hΘnn)).symm
    _ = _ := by
        congr 1
        have hAI : ∫ y in unitCell, A y = ∫ y in unitCell, gradientSize (F y) :=
          integral_cell_cv_eq hη hg hg0 hgper
        have i1 := integrableOn_cell hA
        have i2 := integrableOn_cell hFb'
        have i3 : IntegrableOn (fun y => (A y - gradientSize (cv η F y)) / (2 * l)) unitCell :=
          (i1.sub i2).div_const _
        simp only [hΘdef]
        rw [integral_const_mul, integral_add (i1.const_mul l) i3,
          integral_const_mul, integral_div, integral_sub i1 i2, hAI]

/-! ## Pointwise bounds for `F = G ⋆ η_s` -/

theorem integrableOn_ball_of_continuous {E : Type*} [NormedAddCommGroup E] {g : Plane → E}
    (hg : Continuous g) (z : Plane) (r : ℝ) : IntegrableOn g (ball z r) :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

theorem gradientSize_cv_etaS_le {s : ℝ} (hs : 0 < s) {G : Plane → Plane →L[ℝ] Plane}
    (hG : Continuous G) (z : Plane) :
    gradientSize (cv (etaS s) G z) ≤ 10 / s ^ 2 * ∫ y in ball z (2 * s), gradientSize (G y) := by
  have hη := IsKernel.etaS hs
  have hg : Continuous fun y => gradientSize (G y) := continuous_gradientSize'.comp hG
  have hg0 : ∀ y, 0 ≤ gradientSize (G y) := fun y => gradientSize_nonneg _
  have hp := Real.pi_pos
  have hpi : Real.pi ≥ 3 := Real.pi_gt_three.le
  refine (gradientSize_cv_le hη hG z).trans ?_
  rw [cv_eq_integral_left]
  simp only [smul_eq_mul]
  have h1 : ∫ y, etaS s (z - y) * gradientSize (G y) =
      ∫ y in ball z s, etaS s (z - y) * gradientSize (G y) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [etaS_eq_zero hs, zero_mul]
    rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hy
    exact hy
  rw [h1]
  have hc : 4 / (Real.pi * s ^ 2) ≤ 10 / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg s]
  calc ∫ y in ball z s, etaS s (z - y) * gradientSize (G y)
      ≤ ∫ y in ball z s, 4 / (Real.pi * s ^ 2) * gradientSize (G y) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun y _ => ?_
        · exact (integrable_shift_mul hη hg z).integrableOn
        · exact (integrableOn_ball_of_continuous hg z s).const_mul _
        · exact mul_le_mul_of_nonneg_right (etaS_le hs _) (hg0 y)
    _ = 4 / (Real.pi * s ^ 2) * ∫ y in ball z s, gradientSize (G y) := integral_const_mul _ _
    _ ≤ 4 / (Real.pi * s ^ 2) * ∫ y in ball z (2 * s), gradientSize (G y) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set (integrableOn_ball_of_continuous hg z _)
          (Filter.Eventually.of_forall hg0)
          (Filter.Eventually.of_forall (ball_subset_ball (by linarith)))
    _ ≤ 10 / s ^ 2 * ∫ y in ball z (2 * s), gradientSize (G y) :=
        mul_le_mul_of_nonneg_right hc (setIntegral_nonneg measurableSet_ball fun y _ => hg0 y)

theorem norm_fderiv_cv_etaS_le {s : ℝ} (hs : 0 < s) {G : Plane → Plane →L[ℝ] Plane}
    (hG : Continuous G) {F : Plane → Plane →L[ℝ] Plane} (hFeq : F = cv (etaS s) G)
    (hFd : Differentiable ℝ F) (z : Plane) :
    ‖fderiv ℝ F z‖ ≤ 10 / s ^ 3 * ∫ y in ball z (2 * s), gradientSize (G y) := by
  have hη := IsKernel.etaS hs
  have hg : Continuous fun y => gradientSize (G y) := continuous_gradientSize'.comp hG
  have hg0 : ∀ y, 0 ≤ gradientSize (G y) := fun y => gradientSize_nonneg _
  have hp := Real.pi_pos
  have hpi : Real.pi ≥ 3 := Real.pi_gt_three.le
  set K := ∫ y in ball z (2 * s), gradientSize (G y) with hK
  have hK0 : 0 ≤ K := setIntegral_nonneg measurableSet_ball fun y _ => hg0 y
  set ℓ := 8 / (Real.pi * s ^ 3) * K with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hℓle : ℓ ≤ 10 / s ^ 3 * K := by
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hs 3]
  refine le_trans ?_ hℓle
  refine (hFd z).hasFDerivAt.le_of_lip' hℓ0 ?_
  filter_upwards [ball_mem_nhds z hs] with x hx
  have hxz : ‖x - z‖ < s := by rwa [mem_ball, dist_eq_norm] at hx
  refine (norm_le_gradientSize _).trans ?_
  -- the difference as an integral
  have hint : ∀ w, Integrable fun y => etaS s (w - y) • frobMap (G y) := fun w =>
    ((hη.continuous.comp (continuous_const.sub continuous_id)).smul
      (frobMap.continuous.comp hG)).integrable_of_hasCompactSupport
      ((hasCompactSupport_shift hη w).smul_right)
  have hdiff : frobMap (F x - F z) = ∫ y, (etaS s (x - y) - etaS s (z - y)) • frobMap (G y) := by
    rw [map_sub, hFeq, map_cv hη frobMap hG, map_cv hη frobMap hG, cv_eq_integral_left,
      cv_eq_integral_left, ← integral_sub (hint x) (hint z)]
    simp only [sub_smul]
  rw [gradientSize_eq_norm, hdiff]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm : ∀ y, ‖(etaS s (x - y) - etaS s (z - y)) • frobMap (G y)‖ =
      |etaS s (x - y) - etaS s (z - y)| * gradientSize (G y) := fun y => by
    rw [norm_smul, Real.norm_eq_abs, gradientSize_eq_norm]
  simp_rw [hnorm]
  have hvan : ∫ y, |etaS s (x - y) - etaS s (z - y)| * gradientSize (G y) =
      ∫ y in ball z (2 * s), |etaS s (x - y) - etaS s (z - y)| * gradientSize (G y) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [mem_ball, dist_eq_norm, not_lt] at hy
    have h1' : 2 * s ≤ ‖z - y‖ := by rw [norm_sub_rev]; exact hy
    have h2 : s ≤ ‖x - y‖ := by
      have : ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub z x y
      rw [norm_sub_rev z x] at this
      linarith
    rw [etaS_eq_zero hs (y := z - y) (by linarith), etaS_eq_zero hs h2]; simp
  rw [hvan]
  calc ∫ y in ball z (2 * s), |etaS s (x - y) - etaS s (z - y)| * gradientSize (G y)
      ≤ ∫ y in ball z (2 * s), 8 / (Real.pi * s ^ 3) * ‖x - z‖ * gradientSize (G y) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun y _ => ?_
        · refine Integrable.integrableOn ?_
          have := (hη.continuous.comp (continuous_const.sub continuous_id) : Continuous fun y => etaS s (x - y))
          exact ((this.sub (hη.continuous.comp (continuous_const.sub continuous_id))).abs.mul hg
            ).integrable_of_hasCompactSupport (by
              refine HasCompactSupport.of_support_subset_isCompact
                (isCompact_closedBall x s |>.union (isCompact_closedBall z s)) ?_
              intro y hy
              by_contra hy'
              simp only [mem_union, not_or, mem_closedBall, dist_eq_norm] at hy'
              refine hy ?_
              have a1 := etaS_eq_zero hs (y := x - y) (by rw [norm_sub_rev]; linarith [not_le.1 hy'.1])
              have a2 := etaS_eq_zero hs (y := z - y) (by rw [norm_sub_rev]; linarith [not_le.1 hy'.2])
              simp [a1, a2])
        · exact (integrableOn_ball_of_continuous hg z _).const_mul _
        · refine mul_le_mul_of_nonneg_right ?_ (hg0 y)
          have := abs_etaS_sub_le hs (x - y) (z - y)
          rwa [sub_sub_sub_cancel_right] at this
    _ = 8 / (Real.pi * s ^ 3) * ‖x - z‖ * K := by
        rw [integral_const_mul]
    _ = ℓ * ‖x - z‖ := by rw [hℓ]; ring

/-! ## The `L¹` distance between `b` and `b ⋆ μ` -/

theorem enorm_sub_shift_le {b : Plane → Plane} (hb : ContDiff ℝ 1 b) (z y : Plane) :
    ‖b z - b (z - y)‖ₑ ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (gradientSize (fderiv ℝ b (z - y + s • y)) * ‖y‖) := by
  have hc : Continuous fun s : ℝ => gradientSize (fderiv ℝ b (z - y + s • y)) * ‖y‖ :=
    (continuous_gradientSize'.comp ((hb.continuous_fderiv one_ne_zero).comp (by fun_prop))).mul
      continuous_const
  have h1 := norm_sub_le_integral_line hb (z - y) y (a := 0) (b := 1) (by simp) (by simp)
  simp only [one_smul, zero_smul, add_zero, sub_add_cancel] at h1
  have h2 : ∫ s in (0 : ℝ)..1, ‖fderiv ℝ b (z - y + s • y) y‖ ≤
      ∫ s in (0 : ℝ)..1, gradientSize (fderiv ℝ b (z - y + s • y)) * ‖y‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ (hc.intervalIntegrable _ _) fun s _ => ?_
    · exact ((((hb.continuous_fderiv one_ne_zero).comp (by fun_prop :
        Continuous fun s : ℝ => z - y + s • y)).clm_apply continuous_const).norm).intervalIntegrable _ _
    · exact ((fderiv ℝ b _).le_opNorm y).trans (mul_le_mul_of_nonneg_right
        (norm_le_gradientSize _) (norm_nonneg _))
  rw [← ofReal_norm, ← ofReal_integral_eq_lintegral_ofReal]
  · refine ENNReal.ofReal_le_ofReal (h1.trans h2) |>.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
    · exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall fun s => mul_nonneg (gradientSize_nonneg _) (norm_nonneg _)
  · exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall fun s => mul_nonneg (gradientSize_nonneg _) (norm_nonneg _)

theorem sub_cv_eq {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {b : Plane → Plane}
    (hb : Continuous b) (z : Plane) :
    b z - cv μ b z = ∫ y, μ y • (b z - b (z - y)) := by
  have h1 : Integrable fun y => μ y • b z := hμ.integrable.smul_const _
  have h2 := cv_integrable hμ hb z
  simp only [smul_sub]
  rw [integral_sub h1 h2, integral_smul_const, hμ.integral_eq, one_smul]
  rfl

theorem lintegral_cell_sub_cv_le {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) {b : Plane → Plane}
    (hb : ContDiff ℝ 1 b) (hper : ∀ p k, b (p + lattice k) = b p) :
    ∫⁻ z in unitCell, ‖b z - cv μ b z‖ₑ ≤
      ENNReal.ofReal (r * ∫ z in unitCell, gradientSize (fderiv ℝ b z)) := by
  have hDb : Continuous fun w => gradientSize (fderiv ℝ b w) :=
    continuous_gradientSize'.comp (hb.continuous_fderiv one_ne_zero)
  have hDper : ∀ p k, fderiv ℝ b (p + lattice k) = fderiv ℝ b p := fun p k => by
    have h : fderiv ℝ (fun x => b (x + lattice k)) p = fderiv ℝ b (p + lattice k) :=
      fderiv_comp_add_right _
    rw [← h]
    congr 1; funext x; exact hper x k
  have hT : ∀ y : Plane, Measurable fun q : Plane × ℝ =>
      ENNReal.ofReal (gradientSize (fderiv ℝ b (q.1 - y + q.2 • y)) * ‖y‖) := fun y =>
    ENNReal.measurable_ofReal.comp ((hDb.comp (by fun_prop)).mul continuous_const).measurable
  have hT3 : Measurable fun q : (Plane × Plane) × ℝ =>
      ENNReal.ofReal (gradientSize (fderiv ℝ b (q.1.1 - q.1.2 + q.2 • q.1.2)) * ‖q.1.2‖) :=
    ENNReal.measurable_ofReal.comp ((hDb.comp (by fun_prop)).mul (by fun_prop)).measurable
  -- pointwise bound
  have hpt : ∀ z, ‖b z - cv μ b z‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (μ y) *
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (gradientSize (fderiv ℝ b (z - y + s • y)) * ‖y‖) := by
    intro z
    rw [sub_cv_eq hμ hb.continuous]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_smul, Real.enorm_of_nonneg (hμ.nonneg y)]
    exact mul_le_mul' le_rfl (enorm_sub_shift_le hb z y)
  have hmeas : Measurable fun q : Plane × Plane => ENNReal.ofReal (μ q.2) *
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (gradientSize (fderiv ℝ b (q.1 - q.2 + s • q.2)) * ‖q.2‖) :=
    (ENNReal.measurable_ofReal.comp (hμ.continuous.measurable.comp measurable_snd)).mul
      (hT3.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1)))
  -- the cell integral of the shifted gradient
  have hshift : ∀ (y : Plane) (s : ℝ), ∫⁻ z in unitCell,
      ENNReal.ofReal (gradientSize (fderiv ℝ b (z - y + s • y)) * ‖y‖) =
      ∫⁻ z in unitCell, ENNReal.ofReal (gradientSize (fderiv ℝ b z) * ‖y‖) := by
    intro y s
    have := lintegral_cell_sub (φ := fun w => ENNReal.ofReal (gradientSize (fderiv ℝ b w) * ‖y‖))
      (ENNReal.measurable_ofReal.comp ((hDb.mul continuous_const).measurable))
      (fun p k => by simp only [hDper]) ((1 - s) • y)
    rw [← this]
    refine lintegral_congr fun z => ?_
    congr 3
    rw [sub_smul, one_smul]; abel_nf
  calc ∫⁻ z in unitCell, ‖b z - cv μ b z‖ₑ
      ≤ ∫⁻ z in unitCell, ∫⁻ y, ENNReal.ofReal (μ y) *
          ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (gradientSize (fderiv ℝ b (z - y + s • y)) * ‖y‖) :=
        lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ z in unitCell, ENNReal.ofReal (μ y) *
          ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (gradientSize (fderiv ℝ b (z - y + s • y)) * ‖y‖) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (μ y) *
          ∫⁻ z in unitCell, ENNReal.ofReal (gradientSize (fderiv ℝ b z) * ‖y‖) := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [lintegral_lintegral_swap (hT y).aemeasurable]
        simp_rw [hshift y]
        simp
    _ ≤ ∫⁻ y, ENNReal.ofReal (μ y) *
          ∫⁻ z in unitCell, ENNReal.ofReal (gradientSize (fderiv ℝ b z) * r) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : r ≤ ‖y‖
        · simp [hμ.zero_of_le y hy]
        · rw [not_le] at hy
          refine mul_le_mul' le_rfl (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_left hy.le (gradientSize_nonneg _)
    _ = ∫⁻ y, ENNReal.ofReal (μ y) * ENNReal.ofReal (r * ∫ z in unitCell, gradientSize (fderiv ℝ b z)) := by
        refine lintegral_congr fun y => ?_
        congr 1
        have hr := hμ.radius_nonneg
        have hint := integrableOn_cell hDb
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.mul_const r)
          (Filter.Eventually.of_forall fun z => mul_nonneg (gradientSize_nonneg _) hr),
          integral_mul_const, mul_comm]
    _ = ENNReal.ofReal (r * ∫ z in unitCell, gradientSize (fderiv ℝ b z)) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal hμ.integrable
            (Filter.Eventually.of_forall hμ.nonneg), hμ.integral_eq, ENNReal.ofReal_one, one_mul]

/-! ## The direction field `U` -/

theorem exists_traceless_unit :
    ∃ U₀ : Plane →L[ℝ] Plane, traceCLM U₀ = 0 ∧ gradientSize U₀ = 1 := by
  refine ⟨ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)
    (EuclideanSpace.single 0 (1 : ℝ)), ?_, ?_⟩
  · rw [traceCLM_apply, Bressan.FlowDivergence.trace_columns]
    simp [Bressan.FlowDivergence.e₀, Bressan.FlowDivergence.e₁]
  · unfold gradientSize
    rw [Fin.sum_univ_two]
    simp

/-- The unit matrix `A / |A|`, or `U₀` if `A = 0`. -/
def unitDir (U₀ A : Plane →L[ℝ] Plane) : Plane →L[ℝ] Plane :=
  if gradientSize A = 0 then U₀ else (gradientSize A)⁻¹ • A

theorem gradientSize_unitDir {U₀ : Plane →L[ℝ] Plane} (hU₀ : gradientSize U₀ = 1)
    (A : Plane →L[ℝ] Plane) : gradientSize (unitDir U₀ A) = 1 := by
  unfold unitDir
  split_ifs with h
  · exact hU₀
  · have := lt_of_le_of_ne (gradientSize_nonneg A) (Ne.symm h)
    rw [gradientSize_smul', abs_of_pos (inv_pos.2 this), inv_mul_cancel₀ h]

theorem frobInner_unitDir (U₀ A : Plane →L[ℝ] Plane) : frobInner A (unitDir U₀ A) = gradientSize A := by
  unfold unitDir
  split_ifs with h
  · rw [h]
    have := abs_real_inner_le_norm (frobMap A) (frobMap U₀)
    rw [← gradientSize_eq_norm, ← gradientSize_eq_norm, h, zero_mul, abs_nonpos_iff] at this
    rw [frobInner_eq]; exact this
  · rw [frobInner_eq, map_smul, inner_smul_right, ← frobInner_eq, frobInner_self]
    field_simp

theorem traceCLM_unitDir {U₀ : Plane →L[ℝ] Plane} (hU₀ : traceCLM U₀ = 0)
    {A : Plane →L[ℝ] Plane} (hA : traceCLM A = 0) : traceCLM (unitDir U₀ A) = 0 := by
  unfold unitDir
  split_ifs
  · exact hU₀
  · rw [map_smul, hA, smul_zero]

theorem measurable_unitDir (U₀ : Plane →L[ℝ] Plane) : Measurable (unitDir U₀) := by
  unfold unitDir
  refine Measurable.ite (continuous_gradientSize'.measurable (measurableSet_singleton 0))
    measurable_const ?_
  exact (continuous_gradientSize'.measurable.inv).smul measurable_id

theorem traceCLM_cv_eq_zero {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r)
    {f : Plane → Plane →L[ℝ] Plane} (hf : Continuous f) (h0 : ∀ w, traceCLM (f w) = 0)
    (z : Plane) : traceCLM (cv μ f z) = 0 := by
  rw [map_cv hμ traceCLM hf]
  simp [cv, h0]

/-! ## The flow -/

theorem continuous_fderiv_velocity (X : IncompressibleFlow) :
    Continuous (fun q : ℝ × Plane => fderiv ℝ (X.velocity q.1) q.2) := by
  have h : ContDiff ℝ ∞ (fun q : (ℝ × Plane) × Plane => X.velocity q.1.1 q.2) :=
    X.smoothVelocity.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact (h.fderiv (n := 0) contDiff_snd (by decide)).continuous

theorem fderiv_velocity_periodic (X : IncompressibleFlow) (t : ℝ) (p : Plane) (k : Fin 2 → ℤ) :
    fderiv ℝ (X.velocity t) (p + lattice k) = fderiv ℝ (X.velocity t) p := by
  have h : fderiv ℝ (fun x => X.velocity t (x + lattice k)) p =
      fderiv ℝ (X.velocity t) (p + lattice k) := fderiv_comp_add_right _
  rw [← h]
  congr 1; funext x; exact X.periodic t x k

theorem calM_nonneg (μ : Plane → ℝ) (D : ℝ → Plane → Plane →L[ℝ] Plane) : 0 ≤ calM μ D :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ => cellNorm_nonneg μ D t

theorem calM_le_cost {μ : Plane → ℝ} {r : ℝ} (hμ : IsKernel μ r) (X : IncompressibleFlow) :
    calM μ (fun t z => fderiv ℝ (X.velocity t) z) ≤ cost X := by
  have hD : Continuous (Function.uncurry fun t z => fderiv ℝ (X.velocity t) z) :=
    continuous_fderiv_velocity X
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_cellNorm hμ hD).intervalIntegrable _ _) ?_ fun t _ =>
    cellNorm_le hμ hD (fderiv_velocity_periodic X) t
  exact (continuous_cellIntegral (h := fun t z => gradientSize (fderiv ℝ (X.velocity t) z))
    (continuous_gradientSize'.comp hD)).intervalIntegrable _ _

/-! ## Step 1 of Section 6 -/

/-- Step 1 of Section 6 of the paper and the alignment bound (9). -/
theorem smoothing_step : SmoothingStep := by
  intro X M Λ J hcost hM hΛ hJ
  have hσ : ∀ i, 0 < sigma Λ i := sigma_pos hΛ
  have hσ2 : ∀ i, sigma Λ (i + 1) ≤ sigma Λ i / 2 := sigma_succ_le_half hΛ
  set D : ℝ → Plane → Plane →L[ℝ] Plane := fun t z => fderiv ℝ (X.velocity t) z with hDdef
  have hDc : Continuous (Function.uncurry D) := continuous_fderiv_velocity X
  have hDp : ∀ t p k, D t (p + lattice k) = D t p := fderiv_velocity_periodic X
  have hDt : ∀ t, Continuous (D t) := fun t => hDc.comp (continuous_const.prodMk continuous_id)
  have hK : ∀ i, i ≤ J → IsKernel (mu (sigma Λ) J i) (2 * sigma Λ i) :=
    fun i hi => isKernel_mu hσ hσ2 hi
  -- the pigeonhole
  have hmono : ∀ i, i < J → calM (mu (sigma Λ) J i) D ≤ calM (mu (sigma Λ) J (i + 1)) D := by
    intro i hi
    rw [mu_succ (sigma Λ) hi]
    exact calM_cv_le (IsKernel.etaS (hσ i)) (hK (i + 1) hi) hDc hDp
  have hmono' : ∀ i k, i ≤ k → k ≤ J →
      calM (mu (sigma Λ) J i) D ≤ calM (mu (sigma Λ) J k) D := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hik ih => intro hk; exact (ih (by omega)).trans (hmono k (by omega))
  have hmJ : calM (mu (sigma Λ) J J) D ≤ M := (calM_le_cost (hK J le_rfl) X).trans hcost
  obtain ⟨j, hjJ, hj⟩ := exists_small_increment (m := fun i => calM (mu (sigma Λ) J i) D) hJ hmJ
    (calM_nonneg _ _)
  have hj1 : calM (mu (sigma Λ) J (j + 1)) D ≤ M := (hmono' (j + 1) J hjJ le_rfl).trans hmJ
  -- the kernels
  have hμ1 := hK (j + 1) hjJ
  have hη := IsKernel.etaS (hσ j)
  have hμj : mu (sigma Λ) J j = cv (etaS (sigma Λ j)) (mu (sigma Λ) J (j + 1)) :=
    mu_succ (sigma Λ) hjJ
  -- the field `G`
  obtain ⟨G, hGc, hGp, hGle, hFG⟩ : ∃ G : ℝ → Plane → Plane →L[ℝ] Plane,
      Continuous (fun q : ℝ × Plane => G q.1 q.2) ∧ (∀ t z k, G t (z + lattice k) = G t z) ∧
      (∀ t, ∫ z in unitCell, gradientSize (G t z) ≤ ∫ z in unitCell, gradientSize (D t z)) ∧
      (∀ t, cv (mu (sigma Λ) J (j + 1)) (D t) = cv (etaS (sigma Λ (j + 1))) (G t)) := by
    by_cases h : j + 1 < J
    · refine ⟨fun t => cv (mu (sigma Λ) J (j + 1 + 1)) (D t),
        continuous_cv_param (hK (j + 1 + 1) (by omega)) hDc,
        fun t z k => cv_periodic _ (hDp t) z k,
        fun t => cellNorm_le (hK (j + 1 + 1) (by omega)) hDc hDp t, fun t => ?_⟩
      rw [mu_succ (sigma Λ) h, cv_cv (IsKernel.etaS (hσ (j + 1))) (hK (j + 1 + 1) (by omega))
        (hDt t)]
    · have hJ' : J = j + 1 := by omega
      refine ⟨D, hDc, hDp, fun t => le_rfl, fun t => ?_⟩
      subst hJ'
      rw [mu_self]
  -- the smoothed field and its derivative
  have hVs : ∀ t, ContDiff ℝ ∞ (X.velocity t) := fun t =>
    X.smoothVelocity.comp (contDiff_const.prodMk contDiff_id)
  have hFd : ∀ t z, fderiv ℝ (cv (mu (sigma Λ) J (j + 1)) (X.velocity t)) z =
      cv (mu (sigma Λ) J (j + 1)) (D t) z := fun t z =>
    congrFun (fderiv_cv hμ1 (contDiff_velocity X t)) z
  have hF : ∀ t, Continuous (cv (mu (sigma Λ) J (j + 1)) (D t)) := fun t =>
    continuous_cv hμ1 (hDt t)
  have hFp : ∀ t p k, cv (mu (sigma Λ) J (j + 1)) (D t) (p + lattice k) =
      cv (mu (sigma Λ) J (j + 1)) (D t) p := fun t p k => cv_periodic _ (hDp t) p k
  have hFj : Continuous (fun q : ℝ × Plane => cv (mu (sigma Λ) J (j + 1)) (D q.1) q.2) :=
    continuous_cv_param hμ1 hDc
  have hFbj : Continuous (fun q : ℝ × Plane =>
      cv (etaS (sigma Λ j)) (cv (mu (sigma Λ) J (j + 1)) (D q.1)) q.2) :=
    continuous_cv_param hη (f := fun t => cv (mu (sigma Λ) J (j + 1)) (D t)) hFj
  have hb1 : ∀ t, ContDiff ℝ ∞ (cv (mu (sigma Λ) J (j + 1)) (X.velocity t)) := fun t =>
    contDiff_cv hμ1 (hVs t)
  obtain ⟨U₀, hU₀t, hU₀g⟩ := exists_traceless_unit
  refine ⟨j, hjJ, fun t => cv (mu (sigma Λ) J (j + 1)) (X.velocity t),
    fun t y => unitDir U₀ (cv (etaS (sigma Λ j)) (cv (mu (sigma Λ) J (j + 1)) (D t)) y), G,
    hb1, fun t p k => cv_periodic _ (X.periodic t) p k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hGc, hGp, fun t _ => hGle t, ?_, ?_⟩
  · -- divergence
    intro t ht x
    have := traceCLM_cv_eq_zero hμ1 (hDt t) (fun w => X.divergence_free t ht w) x
    rw [← hFd] at this
    exact this
  · -- continuity of the derivative
    have : (fun q : ℝ × Plane => fderiv ℝ (cv (mu (sigma Λ) J (j + 1)) (X.velocity q.1)) q.2) =
        fun q => cv (mu (sigma Λ) J (j + 1)) (D q.1) q.2 := funext fun q => hFd q.1 q.2
    rw [this]; exact hFj
  · -- distance between `b` and `b₁`
    intro t _
    refine (lintegral_cell_sub_cv_le hμ1 (contDiff_velocity X t) (X.periodic t)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ?_)
    · have := sigma_succ_le_delta hΛ j
      linarith
    · exact setIntegral_nonneg TorusArea.unitCell_measurable fun _ _ => gradientSize_nonneg _
  · -- `L¹` bound of the derivative
    intro t _
    have : (fun x => gradientSize (fderiv ℝ (cv (mu (sigma Λ) J (j + 1)) (X.velocity t)) x)) =
        fun x => gradientSize (cv (mu (sigma Λ) J (j + 1)) (D t) x) := by
      funext x; rw [hFd]
    rw [this]
    exact cellNorm_le hμ1 hDc hDp t
  · -- the matrices `U`
    intro t ht y
    have hA : traceCLM (cv (etaS (sigma Λ j)) (cv (mu (sigma Λ) J (j + 1)) (D t)) y) = 0 :=
      traceCLM_cv_eq_zero hη (hF t) (fun w => traceCLM_cv_eq_zero hμ1 (hDt t)
        (fun w' => X.divergence_free t ht w') w) y
    exact ⟨traceCLM_unitDir hU₀t hA, gradientSize_unitDir hU₀g _⟩
  · -- periodicity of `U`
    intro t y k
    simp only [cv_periodic (etaS (sigma Λ j)) (hFp t)]
  · -- measurability of `U`
    exact (measurable_unitDir U₀).comp hFbj.measurable
  · -- the alignment bound
    beta_reduce
    have hρ : 0 < scaleρ Λ j := scaleρ_pos hΛ j
    have hs80 : 80 * scaleρ Λ j = sigma Λ j / 2 := by unfold sigma; ring
    have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
    obtain ⟨sJ, hsJdef⟩ : ∃ sJ : ℝ, sJ = Real.sqrt J := ⟨_, rfl⟩
    have hsJ : 0 < sJ := by rw [hsJdef]; exact Real.sqrt_pos.2 hJpos
    have hsJ2 : sJ ^ 2 = J := by rw [hsJdef]; exact Real.sq_sqrt hJpos.le
    have hl : 0 < 1 / sJ := by positivity
    obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, ∀ t, a t = cellNorm (mu (sigma Λ) J (j + 1)) D t :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, ∀ t, c t = cellNorm (mu (sigma Λ) J j) D t :=
      ⟨_, fun _ => rfl⟩
    have hac : Continuous a := by
      have : a = cellNorm (mu (sigma Λ) J (j + 1)) D := funext ha
      rw [this]; exact continuous_cellNorm hμ1 hDc
    have hcc : Continuous c := by
      have : c = cellNorm (mu (sigma Λ) J j) D := funext hc
      rw [this]; exact continuous_cellNorm (hK j hjJ.le) hDc
    have hca : ∀ t, c t ≤ a t := fun t => by
      rw [ha, hc, hμj]; exact cellNorm_cv_le hη hμ1 hDc hDp t
    have hc0 : ∀ t, 0 ≤ c t := fun t => by rw [hc]; exact cellNorm_nonneg _ _ t
    obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℝ → ℝ, ∀ t, Ξ t = Real.pi * sigma Λ j ^ 2 *
        (1 / sJ * a t + (a t - c t) / (2 * (1 / sJ))) := ⟨_, fun _ => rfl⟩
    have hΞc : Continuous Ξ := by
      have : Ξ = fun t => Real.pi * sigma Λ j ^ 2 * (1 / sJ * a t + (a t - c t) / (2 * (1 / sJ))) :=
        funext hΞ
      rw [this]; fun_prop
    have hΞnn : ∀ t, 0 ≤ Ξ t := fun t => by
      rw [hΞ]
      have := hca t; have := hc0 t
      have : 0 ≤ a t - c t := by linarith
      have : 0 ≤ a t := by linarith
      positivity
    have hal : ∀ t ∈ Icc (0 : ℝ) 1, ∫⁻ y in unitCell, ∫⁻ z in ball y (80 * scaleρ Λ j),
        ENNReal.ofReal (gradientSize (offPart (unitDir U₀ (cv (etaS (sigma Λ j))
          (cv (mu (sigma Λ) J (j + 1)) (D t)) y))
          (fderiv ℝ (cv (mu (sigma Λ) J (j + 1)) (X.velocity t)) z))) ≤ ENNReal.ofReal (Ξ t) := by
      intro t _
      have := alignment_fixed (hF t) (hFp t) (hσ j)
        (U := fun y => unitDir U₀ (cv (etaS (sigma Λ j)) (cv (mu (sigma Λ) J (j + 1)) (D t)) y))
        (fun y => gradientSize_unitDir hU₀g _) (fun y => frobInner_unitDir U₀ _) hl
      have hIb : ∫ y in unitCell, gradientSize
          (cv (etaS (sigma Λ j)) (cv (mu (sigma Λ) J (j + 1)) (D t)) y) = c t := by
        rw [hc]; unfold cellNorm; rw [hμj]
        simp_rw [cv_cv hη hμ1 (hDt t)]
      rw [hIb] at this
      rw [hs80]
      simp only [hFd]
      rw [hΞ, ha]
      exact this
    calc ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y in unitCell, ∫⁻ z in ball y (80 * scaleρ Λ j),
          ENNReal.ofReal (gradientSize (offPart (unitDir U₀ (cv (etaS (sigma Λ j))
            (cv (mu (sigma Λ) J (j + 1)) (D t)) y))
            (fderiv ℝ (cv (mu (sigma Λ) J (j + 1)) (X.velocity t)) z)))
        ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Ξ t) :=
          setLIntegral_mono' measurableSet_Icc hal
      _ = ENNReal.ofReal (∫ t in Icc (0 : ℝ) 1, Ξ t) :=
          (ofReal_integral_eq_lintegral_ofReal (hΞc.integrableOn_Icc)
            (Filter.Eventually.of_forall hΞnn)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← hsJdef]
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          have e1 : ∫ t in (0 : ℝ)..1, Ξ t = Real.pi * sigma Λ j ^ 2 *
              (1 / sJ * calM (mu (sigma Λ) J (j + 1)) D +
                (calM (mu (sigma Λ) J (j + 1)) D - calM (mu (sigma Λ) J j) D) / (2 * (1 / sJ))) := by
            simp_rw [hΞ]
            have ia : IntervalIntegrable a MeasureTheory.volume 0 1 := hac.intervalIntegrable _ _
            have ic : IntervalIntegrable c MeasureTheory.volume 0 1 := hcc.intervalIntegrable _ _
            have i3 : IntervalIntegrable (fun t => (a t - c t) / (2 * (1 / sJ)))
                MeasureTheory.volume 0 1 := (ia.sub ic).div_const _
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (ia.const_mul _) i3,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
              intervalIntegral.integral_sub ia ic]
            simp only [calM, ha, hc]
          rw [e1]
          have h3 : (calM (mu (sigma Λ) J (j + 1)) D - calM (mu (sigma Λ) J j) D) * sJ ≤ M / sJ := by
            calc _ ≤ M / J * sJ := mul_le_mul_of_nonneg_right hj hsJ.le
              _ = M / sJ := by rw [← hsJ2]; field_simp
          have h4 : 1 / sJ * calM (mu (sigma Λ) J (j + 1)) D +
              (calM (mu (sigma Λ) J (j + 1)) D - calM (mu (sigma Λ) J j) D) / (2 * (1 / sJ)) ≤
              3 / 2 * (M / sJ) := by
            have h5 : 1 / sJ * calM (mu (sigma Λ) J (j + 1)) D ≤ 1 / sJ * M :=
              mul_le_mul_of_nonneg_left hj1 hl.le
            have h6 : (calM (mu (sigma Λ) J (j + 1)) D - calM (mu (sigma Λ) J j) D) /
                (2 * (1 / sJ)) = (calM (mu (sigma Λ) J (j + 1)) D -
                  calM (mu (sigma Λ) J j) D) * sJ / 2 := by field_simp
            rw [h6]
            have : 1 / sJ * M = M / sJ := by ring
            linarith
          have hsig : sigma Λ j ^ 2 = 25600 * scaleρ Λ j ^ 2 := by unfold sigma; ring
          have hpi := Real.pi_lt_d2
          have hMs : 0 ≤ M / sJ := by positivity
          rw [hsig]
          calc Real.pi * (25600 * scaleρ Λ j ^ 2) * (1 / sJ * calM (mu (sigma Λ) J (j + 1)) D +
                (calM (mu (sigma Λ) J (j + 1)) D - calM (mu (sigma Λ) J j) D) / (2 * (1 / sJ)))
              ≤ Real.pi * (25600 * scaleρ Λ j ^ 2) * (3 / 2 * (M / sJ)) :=
                mul_le_mul_of_nonneg_left h4 (by positivity)
            _ ≤ 10 ^ 6 * scaleρ Λ j ^ 2 * M / sJ := by
                have hX : 0 ≤ scaleρ Λ j ^ 2 * (M / sJ) := by positivity
                have e : 10 ^ 6 * scaleρ Λ j ^ 2 * M / sJ =
                    10 ^ 6 * (scaleρ Λ j ^ 2 * (M / sJ)) := by ring
                have e2 : Real.pi * (25600 * scaleρ Λ j ^ 2) * (3 / 2 * (M / sJ)) =
                    38400 * Real.pi * (scaleρ Λ j ^ 2 * (M / sJ)) := by ring
                rw [e, e2]
                have := mul_le_mul_of_nonneg_right hpi.le hX
                nlinarith
  · -- the bound for `F` in terms of `G`
    intro t z
    beta_reduce
    have hGt : Continuous (G t) := hGc.comp (continuous_const.prodMk continuous_id)
    rw [hFd, hFG t]
    have := gradientSize_cv_etaS_le (hσ (j + 1)) hGt z
    have e : 2 * sigma Λ (j + 1) = 320 * scaleρ Λ (j + 1) := by unfold sigma; ring
    have e' : sigma Λ (j + 1) = 160 * scaleρ Λ (j + 1) := rfl
    rw [e, e'] at this
    exact this
  · -- the bound for the second derivative
    intro t z
    beta_reduce
    have hGt : Continuous (G t) := hGc.comp (continuous_const.prodMk continuous_id)
    have hfun : fderiv ℝ (cv (mu (sigma Λ) J (j + 1)) (X.velocity t)) =
        cv (etaS (sigma Λ (j + 1))) (G t) :=
      funext fun w => (hFd t w).trans (congrFun (hFG t) w)
    have hdiff : Differentiable ℝ (fderiv ℝ (cv (mu (sigma Λ) J (j + 1)) (X.velocity t))) :=
      ((hb1 t).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    have := norm_fderiv_cv_etaS_le (hσ (j + 1)) hGt hfun hdiff z
    have e : 2 * sigma Λ (j + 1) = 320 * scaleρ Λ (j + 1) := by unfold sigma; ring
    have e' : sigma Λ (j + 1) = 160 * scaleρ Λ (j + 1) := rfl
    rw [e, e'] at this
    exact this

end Bressan.DoubleLog
