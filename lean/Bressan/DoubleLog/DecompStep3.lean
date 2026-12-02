import Bressan.DoubleLog.DecompConv
import Bressan.DoubleLog.Poincare

/-! # Step 3 of the proof of Proposition 8

Write `V₂` as a function `V₂ᵇᵈ` with bounded derivatives plus `Re W`, where `∂̄ W = h` and
`h = ϑ (∂̄V₂ − (ι/2) φ₂)` is the function of the paper. Everything is in the frame centred at `0`.
`step3` collects the constructions and bounds of Step 3: the Cauchy–Pompeiu formula for
`ϑ (V₂ − V̄₂)`, the bounds (V2bd) on `B_{r/4}`, and the `L¹` and `L∞` bounds of `W` on `B_{r/4}`
in terms of `h`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal Convolution ContDiff

namespace Bressan.DoubleLog

/-- A `C¹` function vanishing outside `B_ρ(0)` has derivative vanishing outside `B_ρ(0)`. -/
theorem fderiv_eq_zero_of_notMem_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Plane → F} {ρ : ℝ} (hρ : 0 < ρ) (hg : Continuous (fderiv ℝ g))
    (h0 : ∀ y ∉ Metric.ball (0 : Plane) ρ, g y = 0) :
    ∀ y ∉ Metric.ball (0 : Plane) ρ, fderiv ℝ g y = 0 := by
  have hcl : IsClosed {y | fderiv ℝ g y = 0} := isClosed_eq hg continuous_const
  have hsub : (Metric.closedBall (0 : Plane) ρ)ᶜ ⊆ {y | fderiv ℝ g y = 0} := by
    intro y hy
    have : g =ᶠ[𝓝 y] fun _ => 0 := by
      have hopen : IsOpen (Metric.closedBall (0 : Plane) ρ)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact h0 z (fun hz' => hz (Metric.ball_subset_closedBall hz'))
    simpa using this.fderiv_eq
  have := closure_minimal hsub hcl
  intro y hy
  apply this
  rw [closure_compl, interior_closedBall _ hρ.ne']
  exact hy

theorem hasCompactSupport_of_notMem_ball {F : Type*} [Zero F] {g : Plane → F} {ρ : ℝ}
    (h0 : ∀ y ∉ Metric.ball (0 : Plane) ρ, g y = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) ρ) fun y hy => by
    by_contra h
    exact hy (h0 y fun h' => h (Metric.ball_subset_closedBall h'))

/-- Second derivative of a product of two `C²` functions at a point. -/
theorem norm_fderiv_fderiv_mul_le {f g : Plane → ℝ} {x : Plane} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (fderiv ℝ (fun y => f y * g y)) x‖ ≤
      (|f x| * ‖fderiv ℝ (fderiv ℝ g) x‖ + ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖) +
      (|g x| * ‖fderiv ℝ (fderiv ℝ f) x‖ + ‖fderiv ℝ g x‖ * ‖fderiv ℝ f x‖) := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y ∧ ContDiffAt ℝ 2 g y :=
    (hf.eventually (by simp)).and (hg.eventually (by simp))
  have heq : fderiv ℝ (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    filter_upwards [hev] with y hy
    exact fderiv_fun_mul (hy.1.differentiableAt (by norm_num)) (hy.2.differentiableAt (by norm_num))
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have h1 := (hf1.hasFDerivAt.smul hDg.hasFDerivAt).add (hg1.hasFDerivAt.smul hDf.hasFDerivAt)
  rw [heq.fderiv_eq]
  erw [h1.fderiv]
  have key : ∀ A B C D : (Plane →L[ℝ] Plane →L[ℝ] ℝ),
      ‖A + B + (C + D)‖ ≤ ‖A‖ + ‖B‖ + (‖C‖ + ‖D‖) := fun A B C D =>
    (norm_add_le (A + B) (C + D)).trans (add_le_add (norm_add_le A B) (norm_add_le C D))
  refine (key _ _ _ _).trans (add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_))
  · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by rw [Real.norm_eq_abs])
  · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le
  · exact (ContinuousLinearMap.opNorm_smul_le _ _).trans_eq (by rw [Real.norm_eq_abs])
  · exact (ContinuousLinearMap.norm_smulRight_apply _ _).le

theorem contDiff_cutoff_mul {r : ℝ} {ϑ φ₂ : Plane → ℝ} (hϑ : ContDiff ℝ ∞ ϑ)
    (hϑ0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), ϑ x = 0)
    (hφ : ContDiffOn ℝ ∞ φ₂ (Metric.ball (0 : Plane) r)) (hr : 0 < r) :
    ContDiff ℝ ∞ (fun x => ϑ x * φ₂ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Metric.closedBall (0 : Plane) (r / 2)
  · have hxr : x ∈ Metric.ball (0 : Plane) r :=
      Metric.closedBall_subset_ball (by linarith) hx
    exact hϑ.contDiffAt.mul (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hxr))
  · have hopen : IsOpen (Metric.closedBall (0 : Plane) (r / 2))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have : (fun x => ϑ x * φ₂ x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      rw [hϑ0 z (fun hz' => hz (Metric.ball_subset_closedBall hz')), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem cutoff_mul_bounds {r m : ℝ} (hr : 0 < r) {ϑ φ₂ : Plane → ℝ} (hϑ : ContDiff ℝ ∞ ϑ)
    (hϑ01 : ∀ x, 0 ≤ ϑ x ∧ ϑ x ≤ 1)
    (hϑ0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), ϑ x = 0) (hϑd : ∀ x, ‖fderiv ℝ ϑ x‖ ≤ 40 / r)
    (hϑdd : ∀ x, ‖fderiv ℝ (fderiv ℝ ϑ) x‖ ≤ 1600 / r ^ 2)
    (hφ : ContDiffOn ℝ ∞ φ₂ (Metric.ball (0 : Plane) r))
    (hφ0 : ∀ x ∈ Metric.ball (0 : Plane) r, |φ₂ x| ≤ 2 * m / r ^ 2)
    (hφ1 : ∀ x ∈ Metric.ball (0 : Plane) r, ‖fderiv ℝ φ₂ x‖ ≤ 4 * m / r ^ 3)
    (hφ2 : ∀ x ∈ Metric.ball (0 : Plane) r, ‖fderiv ℝ (fderiv ℝ φ₂) x‖ ≤ 16 * m / r ^ 4) :
    (∀ y, ‖fderiv ℝ (fun x => ϑ x * φ₂ x) y‖ ≤ 84 * m / r ^ 3) ∧
    (∀ y, ‖fderiv ℝ (fderiv ℝ (fun x => ϑ x * φ₂ x)) y‖ ≤ 3536 * m / r ^ 4) := by
  have hΨ := contDiff_cutoff_mul hϑ hϑ0 hφ hr
  have hΨ0 : ∀ y ∉ Metric.ball (0 : Plane) (r / 2), ϑ y * φ₂ y = 0 := fun y hy => by
    rw [hϑ0 y hy, zero_mul]
  have hD0 := fderiv_eq_zero_of_notMem_ball (by linarith : 0 < r / 2)
    (hΨ.continuous_fderiv (by simp)) hΨ0
  have hDD0 := fderiv_eq_zero_of_notMem_ball (by linarith : 0 < r / 2)
    ((hΨ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)) hD0
  have hrr : Metric.ball (0 : Plane) (r / 2) ⊆ Metric.ball (0 : Plane) r :=
    Metric.ball_subset_ball (by linarith)
  have h4 : 0 ≤ m := by
    have h := (norm_nonneg _).trans (hφ1 0 (Metric.mem_ball_self hr))
    by_contra h'
    push Not at h'
    have : 4 * m / r ^ 3 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  have hr3 : 0 ≤ 84 * m / r ^ 3 := by positivity
  have hr4 : 0 ≤ 3536 * m / r ^ 4 := by positivity
  constructor
  · intro y
    by_cases hy : y ∈ Metric.ball (0 : Plane) r
    · have h1 := hϑ.differentiable (by simp) y
      have h2 := (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
      rw [fderiv_fun_mul h1 h2]
      have a1 : ‖ϑ y • fderiv ℝ φ₂ y‖ ≤ 4 * m / r ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hϑ01 y).1]
        calc ϑ y * ‖fderiv ℝ φ₂ y‖ ≤ 1 * (4 * m / r ^ 3) :=
              mul_le_mul (hϑ01 y).2 (hφ1 y hy) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have a2 : ‖φ₂ y • fderiv ℝ ϑ y‖ ≤ 2 * m / r ^ 2 * (40 / r) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hφ0 y hy) (hϑd y) (norm_nonneg _) ((abs_nonneg _).trans (hφ0 y hy))
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ 4 * m / r ^ 3 + 2 * m / r ^ 2 * (40 / r) := add_le_add a1 a2
        _ = 84 * m / r ^ 3 := by field_simp; ring
    · rw [hD0 y (fun h => hy (hrr h))]
      simpa using hr3
  · intro y
    by_cases hy : y ∈ Metric.ball (0 : Plane) r
    · have h1 : ContDiffAt ℝ 2 ϑ y := hϑ.contDiffAt.of_le (by exact WithTop.coe_le_coe.2 le_top)
      have h2 : ContDiffAt ℝ 2 φ₂ y :=
        (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by exact WithTop.coe_le_coe.2 le_top)
      refine (norm_fderiv_fderiv_mul_le h1 h2).trans ?_
      have b1 : |ϑ y| * ‖fderiv ℝ (fderiv ℝ φ₂) y‖ ≤ 16 * m / r ^ 4 := by
        rw [abs_of_nonneg (hϑ01 y).1]
        calc ϑ y * ‖fderiv ℝ (fderiv ℝ φ₂) y‖ ≤ 1 * (16 * m / r ^ 4) :=
              mul_le_mul (hϑ01 y).2 (hφ2 y hy) (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have b2 : ‖fderiv ℝ ϑ y‖ * ‖fderiv ℝ φ₂ y‖ ≤ 40 / r * (4 * m / r ^ 3) :=
        mul_le_mul (hϑd y) (hφ1 y hy) (norm_nonneg _) (by positivity)
      have b3 : |φ₂ y| * ‖fderiv ℝ (fderiv ℝ ϑ) y‖ ≤ 2 * m / r ^ 2 * (1600 / r ^ 2) :=
        mul_le_mul (hφ0 y hy) (hϑdd y) (ContinuousLinearMap.opNorm_nonneg _) ((abs_nonneg _).trans (hφ0 y hy))
      have b4 : ‖fderiv ℝ φ₂ y‖ * ‖fderiv ℝ ϑ y‖ ≤ 4 * m / r ^ 3 * (40 / r) :=
        mul_le_mul (hφ1 y hy) (hϑd y) (norm_nonneg _) ((norm_nonneg _).trans (hφ1 y hy))
      have : 16 * m / r ^ 4 + 40 / r * (4 * m / r ^ 3) +
          (2 * m / r ^ 2 * (1600 / r ^ 2) + 4 * m / r ^ 3 * (40 / r)) = 3536 * m / r ^ 4 := by
        field_simp; ring
      linarith
    · have hy' : y ∉ Metric.ball (0 : Plane) (r / 2) := fun h => hy (hrr h)
      rw [hDD0 y hy']
      exact (ContinuousLinearMap.opNorm_zero (𝕜 := ℝ) (𝕜₂ := ℝ)).trans_le hr4
  
theorem fderiv_re_apply {F : Plane → ℂ} (hF : Differentiable ℝ F) (z u : Plane) :
    fderiv ℝ (fun z => (F z).re) z u = (fderiv ℝ F z u).re := by
  have := (Complex.reCLM.hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv
  have h2 := congrArg (fun L => L u) this
  exact h2

theorem fderiv_apply_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Plane → Plane →L[ℝ] E} {z : Plane} (hG : DifferentiableAt ℝ G z) (u v : Plane) :
    fderiv ℝ (fun y => G y u) z v = fderiv ℝ G z v u := by
  have := hG.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  rw [this.fderiv]
  simp

/-- The real part of `K̄ * Φ` has derivatives bounded by `2 (ρ + ρ')` times those of `Φ`. -/
theorem reCauchyConv_bounds {Φ : Plane → ℂ} (hΦ : ContDiff ℝ ∞ Φ) {ρ ρ' C₁ C₂ : ℝ} (hρ : 0 < ρ)
    (hρ' : 0 ≤ ρ') (hsupp : ∀ y ∉ Metric.ball (0 : Plane) ρ, Φ y = 0)
    (h1 : ∀ y, ‖fderiv ℝ Φ y‖ ≤ C₁) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ Φ) y‖ ≤ C₂) :
    ContDiff ℝ ∞ (fun z => (cauchyConv Φ z).re) ∧
    ∀ z ∈ Metric.ball (0 : Plane) ρ',
      ‖fderiv ℝ (fun z => (cauchyConv Φ z).re) z‖ ≤ 2 * (ρ + ρ') * C₁ ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => (cauchyConv Φ z).re)) z‖ ≤ 2 * (ρ + ρ') * C₂ := by
  have hc : HasCompactSupport Φ := hasCompactSupport_of_notMem_ball hsupp
  have hW := contDiff_cauchyConv hΦ hc
  have hre : ContDiff ℝ ∞ (fun z => (cauchyConv Φ z).re) := Complex.reCLM.contDiff.comp hW
  refine ⟨hre, fun z hz => ?_⟩
  have hDΦ : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (m := ∞) (by simp)
  have hDDΦ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ Φ)) := hDΦ.fderiv_right (m := ∞) (by simp)
  have hD0 := fderiv_eq_zero_of_notMem_ball hρ (hΦ.continuous_fderiv (by simp)) hsupp
  have hDD0 := fderiv_eq_zero_of_notMem_ball hρ (hDΦ.continuous_fderiv (by simp)) hD0
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h1 0)
  have hC₂ : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (h2 0)
  have hK : 0 ≤ 2 * (ρ + ρ') := by linarith
  -- the first derivatives
  have hΨ : ∀ u : Plane, ContDiff ℝ ∞ (fun y => fderiv ℝ Φ y u) := fun u =>
    hDΦ.clm_apply contDiff_const
  have hΨ0 : ∀ u : Plane, ∀ y ∉ Metric.ball (0 : Plane) ρ, fderiv ℝ Φ y u = 0 := fun u y hy => by
    rw [hD0 y hy]; rfl
  have hΨc : ∀ u : Plane, HasCompactSupport (fun y => fderiv ℝ Φ y u) := fun u =>
    hasCompactSupport_of_notMem_ball (hΨ0 u)
  have hDre : ∀ u z, fderiv ℝ (fun z => (cauchyConv Φ z).re) z u = (cauchyConv (fun y => fderiv ℝ Φ y u) z).re := by
    intro u z
    rw [fderiv_re_apply (hW.differentiable (by simp)), fderiv_cauchyConv_apply hΦ hc]
  have hf' : Differentiable ℝ (fderiv ℝ (fun z => (cauchyConv Φ z).re)) :=
    (hre.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hsecond : ∀ u v z, fderiv ℝ (fderiv ℝ (fun z => (cauchyConv Φ z).re)) z v u =
      (cauchyConv (fun y => fderiv ℝ (fderiv ℝ Φ) y v u) z).re := by
    intro u v z
    rw [← fderiv_apply_const (hf' z) u v]
    have e : (fun y => fderiv ℝ (fun z => (cauchyConv Φ z).re) y u) =
        fun y => (cauchyConv (fun y => fderiv ℝ Φ y u) y).re := funext (hDre u)
    rw [e, fderiv_re_apply ((contDiff_cauchyConv (hΨ u) (hΨc u)).differentiable (by simp)),
      fderiv_cauchyConv_apply (hΨ u) (hΨc u)]
    congr 2
    funext y
    exact fderiv_apply_const (hDΦ.differentiable (by simp) y) u v
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [hDre, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hB : ∀ y, ‖fderiv ℝ Φ y u‖ ≤ C₁ * ‖u‖ := fun y =>
      ((fderiv ℝ Φ y).le_opNorm u).trans (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _))
    have := norm_cauchyConv_le (Φ := fun y => fderiv ℝ Φ y u) (hΨ u).continuous hρ.le
      (fun y hy => hΨ0 u y hy) hB hz
    linarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [hsecond, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hB : ∀ y, ‖fderiv ℝ (fderiv ℝ Φ) y v u‖ ≤ C₂ * ‖v‖ * ‖u‖ := fun y =>
      (((fderiv ℝ (fderiv ℝ Φ) y).le_opNorm₂ v u)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _))
          (norm_nonneg _))
    have hcont : Continuous fun y => fderiv ℝ (fderiv ℝ Φ) y v u :=
      ((hDDΦ.continuous).clm_apply continuous_const).clm_apply continuous_const
    have := norm_cauchyConv_le (Φ := fun y => fderiv ℝ (fderiv ℝ Φ) y v u) hcont hρ.le
      (fun y hy => by simp [hDD0 y hy]) hB hz
    nlinarith

theorem cauchyConv_add3 {Φ₁ Φ₂ Φ₃ : Plane → ℂ} (h₁ : Continuous Φ₁) (c₁ : HasCompactSupport Φ₁)
    (h₂ : Continuous Φ₂) (c₂ : HasCompactSupport Φ₂) (h₃ : Continuous Φ₃)
    (c₃ : HasCompactSupport Φ₃) (z : Plane) :
    cauchyConv (fun x => Φ₁ x + Φ₂ x + Φ₃ x) z = cauchyConv Φ₁ z + cauchyConv Φ₂ z +
      cauchyConv Φ₃ z := by
  simp only [cauchyConv_eq, mul_add]
  have i1 := integrable_cauchyKernel_mul h₁ c₁ z
  have i2 := integrable_cauchyKernel_mul h₂ c₂ z
  have i3 := integrable_cauchyKernel_mul h₃ c₃ z
  refine (integral_add (i1.add i2) i3).trans ?_
  congr 1
  exact integral_add i1 i2

/-- Bounds for the derivatives of `ofReal ∘ ψ` from those of `ψ`. -/
theorem ofReal_deriv_bounds {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) {C₁ C₂ : ℝ}
    (h1 : ∀ y, ‖fderiv ℝ ψ y‖ ≤ C₁) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ ψ) y‖ ≤ C₂) :
    (∀ y, ‖fderiv ℝ (fun x => (ψ x : ℂ)) y‖ ≤ C₁) ∧
    (∀ y, ‖fderiv ℝ (fderiv ℝ (fun x => (ψ x : ℂ))) y‖ ≤ C₂) := by
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hDψ : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h1 0)
  have hC₂ : 0 ≤ C₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (h2 0)
  have e1 : ∀ y u, fderiv ℝ (fun x => (ψ x : ℂ)) y u = ((fderiv ℝ ψ y u : ℝ) : ℂ) :=
    fun y u => fderiv_ofReal_apply (hψ1 y) u
  have hψC : ContDiff ℝ ∞ (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hD : Differentiable ℝ (fderiv ℝ (fun x => (ψ x : ℂ))) :=
    (hψC.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  constructor
  · intro y
    refine ContinuousLinearMap.opNorm_le_bound _ hC₁ fun u => ?_
    rw [e1, Complex.norm_real, Real.norm_eq_abs]
    exact ((fderiv ℝ ψ y).le_opNorm u).trans (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _))
  · intro y
    refine ContinuousLinearMap.opNorm_le_bound _ hC₂ fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have e2 : fderiv ℝ (fderiv ℝ (fun x => (ψ x : ℂ))) y v u =
        ((fderiv ℝ (fderiv ℝ ψ) y v u : ℝ) : ℂ) := by
      rw [← fderiv_apply_const (hD y) u v]
      have : (fun y => fderiv ℝ (fun x => (ψ x : ℂ)) y u) =
          fun y => ((fderiv ℝ ψ y u : ℝ) : ℂ) := funext fun y => e1 y u
      rw [this, fderiv_ofReal_apply ((hDψ y).clm_apply (differentiableAt_const u)) v,
        fderiv_apply_const (hDψ y) u v]
    rw [e2, Complex.norm_real, Real.norm_eq_abs]
    exact ((fderiv ℝ (fderiv ℝ ψ) y).le_opNorm₂ v u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _))
        (norm_nonneg _))

/-- The function `h = ϑ (∂̄V₂ − (ι/2) φ₂)` of Step 3. -/
def stepH (ϑ V₂ φ₂ : Plane → ℝ) (ι : ℝ) (x : Plane) : ℂ :=
  (ϑ x : ℂ) * (dbar (fun y => (V₂ y : ℂ)) x - ((ι / 2 : ℝ) : ℂ) * (φ₂ x : ℂ))

theorem step3 {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) {ϑ : Plane → ℝ} (hϑ : ContDiff ℝ ∞ ϑ)
    (hϑ01 : ∀ x, 0 ≤ ϑ x ∧ ϑ x ≤ 1) (hϑ1 : ∀ x ∈ Metric.ball (0 : Plane) (3 / 8 * r), ϑ x = 1)
    (hϑ0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), ϑ x = 0) (hϑd : ∀ x, ‖fderiv ℝ ϑ x‖ ≤ 40 / r)
    (hϑdd : ∀ x, ‖fderiv ℝ (fderiv ℝ ϑ) x‖ ≤ 1600 / r ^ 2)
    {V₂ φ₂ : Plane → ℝ} (hV₂ : ContDiff ℝ ∞ V₂)
    (hVm : ∫ x in Metric.ball (0 : Plane) (r / 2), ‖fderiv ℝ V₂ x‖ ≤ m)
    (hφ : ContDiffOn ℝ ∞ φ₂ (Metric.ball (0 : Plane) r))
    (hφ0 : ∀ x ∈ Metric.ball (0 : Plane) r, |φ₂ x| ≤ 2 * m / r ^ 2)
    (hφ1 : ∀ x ∈ Metric.ball (0 : Plane) r, ‖fderiv ℝ φ₂ x‖ ≤ 4 * m / r ^ 3)
    (hφ2 : ∀ x ∈ Metric.ball (0 : Plane) r, ‖fderiv ℝ (fderiv ℝ φ₂) x‖ ≤ 16 * m / r ^ 4)
    {ι : ℝ} (hι : |ι| = 1) :
    Continuous (stepH ϑ V₂ φ₂ ι) ∧
    ∃ (V₂bd : Plane → ℝ) (W : Plane → ℂ), ContDiff ℝ ∞ V₂bd ∧ ContDiff ℝ ∞ W ∧
      (∀ x ∈ Metric.ball (0 : Plane) (3 / 8 * r), V₂ x = V₂bd x + (W x).re) ∧
      (∀ x, dbar W x = stepH ϑ V₂ φ₂ ι x) ∧
      (∀ x ∈ Metric.ball (0 : Plane) (r / 4), ‖fderiv ℝ V₂bd x‖ ≤ 900 * m / r ^ 2 ∧
        ‖fderiv ℝ (fderiv ℝ V₂bd) x‖ ≤ 15800 * m / r ^ 3) ∧
      (∀ B : ℝ, (∀ y, ‖stepH ϑ V₂ φ₂ ι y‖ ≤ B) →
        ∀ x ∈ Metric.ball (0 : Plane) (r / 4), ‖W x‖ ≤ 3 / 2 * r * B) ∧
      ∫⁻ x in Metric.ball (0 : Plane) (r / 4), ‖W x‖ₑ ≤
        ENNReal.ofReal (3 / 2 * r) * ∫⁻ y, ‖stepH ϑ V₂ φ₂ ι y‖ₑ := by
  have hr2 : 0 < r / 2 := by positivity
  have hϑ1' : Differentiable ℝ ϑ := hϑ.differentiable (by simp)
  have hDϑ0 : ∀ y ∉ Metric.ball (0 : Plane) (r / 2), fderiv ℝ ϑ y = 0 :=
    fderiv_eq_zero_of_notMem_ball hr2 (hϑ.continuous_fderiv (by simp)) hϑ0
  have hDϑ1 : ∀ y ∈ Metric.ball (0 : Plane) (3 / 8 * r), fderiv ℝ ϑ y = 0 := by
    intro y hy
    have : ϑ =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz using hϑ1 z hz
    simpa using this.fderiv_eq
  -- the functions of the proof
  obtain ⟨c, hcdef⟩ : ∃ c : Plane → ℂ, c = fun y => (ϑ y : ℂ) := ⟨_, rfl⟩
  obtain ⟨Vbar, hVbar⟩ : ∃ V : ℝ, V = ⨍ x in Metric.ball (0 : Plane) (r / 2), V₂ x := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a : Plane → ℂ, a = fun x => (V₂ x : ℂ) - (Vbar : ℂ) := ⟨_, rfl⟩
  obtain ⟨Φ₁, hΦ₁def⟩ : ∃ f : Plane → ℂ, f = fun x => dbar c x * a x := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨdef⟩ : ∃ f : Plane → ℝ, f = fun x => ϑ x * φ₂ x := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ f : Plane → ℝ, f = fun x => ι / 2 * Ψ x := ⟨_, rfl⟩
  obtain ⟨Φ₂, hΦ₂def⟩ : ∃ f : Plane → ℂ, f = fun x => (ψ x : ℂ) := ⟨_, rfl⟩
  have hcC : ContDiff ℝ ∞ c := by rw [hcdef]; exact Complex.ofRealCLM.contDiff.comp hϑ
  have hVC : ContDiff ℝ ∞ (fun y => (V₂ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hV₂
  have haC : ContDiff ℝ ∞ a := by rw [hadef]; exact hVC.sub contDiff_const
  have hΦ₁s : ContDiff ℝ ∞ Φ₁ := by rw [hΦ₁def]; exact (contDiff_dbar hcC).mul haC
  have hdbarc : ∀ x, fderiv ℝ ϑ x = 0 → dbar c x = 0 := by
    intro x hx
    have := norm_dbar_ofReal_le (hϑ1' x)
    rw [hx] at this
    rw [hcdef]
    exact norm_le_zero_iff.1 (by simpa using this)
  have hΦ₁0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), Φ₁ x = 0 := by
    intro x hx; rw [hΦ₁def]; simp [hdbarc x (hDϑ0 x hx)]
  have hΦ₁c : HasCompactSupport Φ₁ := hasCompactSupport_of_notMem_ball hΦ₁0
  have hΨs : ContDiff ℝ ∞ Ψ := by rw [hΨdef]; exact contDiff_cutoff_mul hϑ hϑ0 hφ hr
  have hψs : ContDiff ℝ ∞ ψ := by rw [hψdef]; exact contDiff_const.mul hΨs
  have hΦ₂s : ContDiff ℝ ∞ Φ₂ := by
    rw [hΦ₂def]; exact Complex.ofRealCLM.contDiff.comp hψs
  have hΦ₂0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), Φ₂ x = 0 := by
    intro x hx; rw [hΦ₂def, hψdef, hΨdef]; simp [hϑ0 x hx]
  have hΦ₂c : HasCompactSupport Φ₂ := hasCompactSupport_of_notMem_ball hΦ₂0
  have hhe : ∀ x, stepH ϑ V₂ φ₂ ι x = c x * dbar (fun y => (V₂ y : ℂ)) x - Φ₂ x := by
    intro x
    rw [hΦ₂def, hψdef, hΨdef, hcdef]
    simp only [stepH]
    push_cast
    ring
  have hhs : ContDiff ℝ ∞ (stepH ϑ V₂ φ₂ ι) := by
    have : stepH ϑ V₂ φ₂ ι = fun x => c x * dbar (fun y => (V₂ y : ℂ)) x - Φ₂ x := funext hhe
    rw [this]; exact (hcC.mul (contDiff_dbar hVC)).sub hΦ₂s
  have hh0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), stepH ϑ V₂ φ₂ ι x = 0 := by
    intro x hx; simp [stepH, hϑ0 x hx]
  have hhc : HasCompactSupport (stepH ϑ V₂ φ₂ ι) := hasCompactSupport_of_notMem_ball hh0
  refine ⟨hhs.continuous, ?_⟩
  -- Cauchy-Pompeiu
  have hgs : ContDiff ℝ ∞ (fun x => c x * a x) := hcC.mul haC
  have hg0 : ∀ x ∉ Metric.ball (0 : Plane) (r / 2), c x * a x = 0 := by
    intro x hx; rw [hcdef]; simp [hϑ0 x hx]
  have hgc : HasCompactSupport (fun x => c x * a x) := hasCompactSupport_of_notMem_ball hg0
  have hdg : ∀ x, dbar (fun x => c x * a x) x = Φ₁ x + Φ₂ x + stepH ϑ V₂ φ₂ ι x := by
    intro x
    rw [dbar_mul (hcC.differentiable (by simp) x) (haC.differentiable (by simp) x)]
    have : dbar a x = dbar (fun y => (V₂ y : ℂ)) x := by
      simp only [dbar, hadef, fderiv_sub_const]
    rw [this, hΦ₁def, hhe x]
    ring
  have hCP : ∀ z, c z * a z = cauchyConv Φ₁ z + cauchyConv Φ₂ z + cauchyConv (stepH ϑ V₂ φ₂ ι) z := by
    intro z
    rw [← cauchyConv_add3 hΦ₁s.continuous hΦ₁c hΦ₂s.continuous hΦ₂c hhs.continuous hhc,
      cauchyConv_eq, ← cauchy_pompeiu (hgs.of_le (by exact WithTop.coe_le_coe.2 le_top)) hgc z]
    simp only [hdg]
  have hV2 : ∀ z ∈ Metric.ball (0 : Plane) (3 / 8 * r), V₂ z = Vbar + (cauchyConv Φ₁ z).re +
      (cauchyConv Φ₂ z).re + (cauchyConv (stepH ϑ V₂ φ₂ ι) z).re := by
    intro z hz
    have h1 : c z * a z = ((V₂ z - Vbar : ℝ) : ℂ) := by
      rw [hcdef, hadef]; simp [hϑ1 z hz]
    have h2 := congrArg Complex.re (hCP z)
    rw [h1, Complex.ofReal_re, Complex.add_re, Complex.add_re] at h2
    linarith
  -- the `L¹` bound of `Φ₁`
  have hnormΦ₁ : ∀ t, ‖Φ₁ t‖ ≤ 20 / r * |V₂ t - Vbar| := by
    intro t
    rw [hΦ₁def]
    simp only
    rw [norm_mul]
    have h1 : ‖dbar c t‖ ≤ 20 / r := by
      have := norm_dbar_ofReal_le (hϑ1' t)
      rw [hcdef]
      refine this.trans ?_
      have h40 := hϑd t
      have : 40 / r / 2 = 20 / r := by ring
      linarith
    have h2 : ‖a t‖ = |V₂ t - Vbar| := by
      rw [hadef]; simp only; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Plane) (r / 2))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmean : ∫ x in Metric.ball (0 : Plane) (r / 2), (V₂ x - Vbar) = 0 := by
    rw [hVbar]; exact integral_sub_average _ _
  have hqC : ContDiff ℝ ∞ (fun x => V₂ x - Vbar) := hV₂.sub contDiff_const
  have hP := poincare_ball (q := fun x => V₂ x - Vbar) (U := univ) (y := (0 : Plane)) hr2
    isOpen_univ (subset_univ _) (hqC.contDiffOn.of_le (by exact WithTop.coe_le_coe.2 le_top)) hmean
  simp only [fderiv_sub_const] at hP
  have hN : ∫ t, ‖(starRingEnd ℂ) (Φ₁ t)‖ ≤ 40 * m := by
    simp only [Complex.norm_conj]
    have hint : Integrable (fun t => 20 / r * |V₂ t - Vbar|)
        (volume.restrict (Metric.ball (0 : Plane) (r / 2))) :=
      ((continuous_const.mul (hqC.continuous.abs)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Plane) (r / 2))).mono_set Metric.ball_subset_closedBall
    calc ∫ t, ‖Φ₁ t‖ = ∫ t in Metric.ball (0 : Plane) (r / 2), ‖Φ₁ t‖ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero
            (fun t ht => by simp [hΦ₁0 t ht])).symm
      _ ≤ ∫ t in Metric.ball (0 : Plane) (r / 2), 20 / r * |V₂ t - Vbar| :=
          integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hint
            (Eventually.of_forall hnormΦ₁)
      _ = 20 / r * ∫ t in Metric.ball (0 : Plane) (r / 2), |V₂ t - Vbar| := integral_const_mul _ _
      _ ≤ 20 / r * (2 * (2 * (r / 2)) * ∫ x in Metric.ball (0 : Plane) (r / 2), ‖fderiv ℝ V₂ x‖) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ 20 / r * (2 * (2 * (r / 2)) * m) := by gcongr
      _ = 40 * m := by field_simp; ring
  -- the potential `φ` standing for `Re W₁` on `B_{r/4}`
  obtain ⟨G, hGdef⟩ : ∃ G : Plane → ℂ, G = fun t => (starRingEnd ℂ) (Φ₁ t) := ⟨_, rfl⟩
  have hGc : Continuous G := by rw [hGdef]; exact Complex.continuous_conj.comp hΦ₁s.continuous
  have hGcs : HasCompactSupport G := by
    rw [hGdef]; exact hΦ₁c.comp_left (g := (starRingEnd ℂ)) (map_zero _)
  have hGs : ∀ t, G t ≠ 0 → 3 / 2 * (r / 4) ≤ ‖t - 0‖ ∧ ‖t - 0‖ < 2 * (r / 4) := by
    intro t ht
    have hΦ : Φ₁ t ≠ 0 := fun h => ht (by rw [hGdef]; simp [h])
    rw [sub_zero]
    constructor
    · by_contra hlt
      push Not at hlt
      apply hΦ
      rw [hΦ₁def]
      simp [hdbarc t (hDϑ1 t (mem_ball_zero_iff.2 (by linarith)))]
    · by_contra hge
      push Not at hge
      exact hΦ (hΦ₁0 t (fun h => by rw [mem_ball_zero_iff] at h; linarith))
  obtain ⟨φ, hφs, hφeq, hφb⟩ := exists_potential_bounds (r := r / 4) (y₀ := (0 : Plane)) (G := G)
    (by positivity) hGc hGcs hGs (N := 40 * m) (by rw [hGdef]; exact hN)
  have hφW : ∀ z ∈ Metric.ball (0 : Plane) (r / 4), φ z = (cauchyConv Φ₁ z).re := by
    intro z hz
    rw [hφeq z hz, cauchyConv_eq]
    have : (fun ζ => cauchyKernel (z - ζ) * Φ₁ ζ) =
        fun ζ => (starRingEnd ℂ) (conjCauchyKernel (z - ζ) * G ζ) := by
      funext ζ; simp [hGdef, cauchyKernel_eq_conj]
    rw [this, integral_conj, Complex.conj_re]
  -- the bounds for `Re W₂`
  obtain ⟨hΨ1, hΨ2⟩ := cutoff_mul_bounds hr hϑ hϑ01 hϑ0 hϑd hϑdd hφ hφ0 hφ1 hφ2
  rw [← hΨdef] at hΨ1 hΨ2
  have hΨd : Differentiable ℝ Ψ := hΨs.differentiable (by simp)
  have hDΨd : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hιn : ‖ι / 2‖ = 1 / 2 := by
    rw [Real.norm_eq_abs, abs_div, hι]; norm_num
  have hDψ : ∀ y, fderiv ℝ ψ y = (ι / 2) • fderiv ℝ Ψ y := by
    intro y; rw [hψdef]; exact fderiv_const_mul (hΨd y) _
  have hψ1 : ∀ y, ‖fderiv ℝ ψ y‖ ≤ 42 * m / r ^ 3 := by
    intro y
    rw [hDψ y]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [hιn]
    have := hΨ1 y
    calc 1 / 2 * ‖fderiv ℝ Ψ y‖ ≤ 1 / 2 * (84 * m / r ^ 3) := by gcongr
      _ = 42 * m / r ^ 3 := by ring
  have hψ2 : ∀ y, ‖fderiv ℝ (fderiv ℝ ψ) y‖ ≤ 1768 * m / r ^ 4 := by
    intro y
    have e : fderiv ℝ ψ = fun y => (ι / 2) • fderiv ℝ Ψ y := funext hDψ
    rw [e, fderiv_fun_const_smul (hDΨd y)]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [hιn]
    have := hΨ2 y
    calc 1 / 2 * ‖fderiv ℝ (fderiv ℝ Ψ) y‖ ≤ 1 / 2 * (3536 * m / r ^ 4) := by gcongr
      _ = 1768 * m / r ^ 4 := by ring
  obtain ⟨hΦ₂1, hΦ₂2⟩ := ofReal_deriv_bounds hψs hψ1 hψ2
  rw [← hΦ₂def] at hΦ₂1 hΦ₂2
  obtain ⟨hReS, hReB⟩ := reCauchyConv_bounds (ρ' := r / 4) hΦ₂s hr2 (by positivity) hΦ₂0
    hΦ₂1 hΦ₂2
  have hW : ContDiff ℝ ∞ (cauchyConv (stepH ϑ V₂ φ₂ ι)) := contDiff_cauchyConv hhs hhc
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hm_r2 : 0 ≤ m / r ^ 2 := by positivity
  have hm_r3 : 0 ≤ m / r ^ 3 := by positivity
  have c1 : 4 / (Real.pi * (r / 4) ^ 2) * (40 * m) ≤ 815 * m / r ^ 2 := by
    have e : 4 / (Real.pi * (r / 4) ^ 2) * (40 * m) = (2560 / Real.pi) * (m / r ^ 2) := by
      field_simp; ring
    have e2 : 815 * m / r ^ 2 = 815 * (m / r ^ 2) := by ring
    have : 2560 / Real.pi ≤ 815 := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [e, e2]; exact mul_le_mul_of_nonneg_right this hm_r2
  have c2 : 16 / (Real.pi * (r / 4) ^ 3) * (40 * m) ≤ 13040 * m / r ^ 3 := by
    have e : 16 / (Real.pi * (r / 4) ^ 3) * (40 * m) = (40960 / Real.pi) * (m / r ^ 3) := by
      field_simp; ring
    have e2 : 13040 * m / r ^ 3 = 13040 * (m / r ^ 3) := by ring
    have : 40960 / Real.pi ≤ 13040 := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [e, e2]; exact mul_le_mul_of_nonneg_right this hm_r3
  refine ⟨fun x => V₂ x - (cauchyConv (stepH ϑ V₂ φ₂ ι) x).re, cauchyConv (stepH ϑ V₂ φ₂ ι),
    hV₂.sub (Complex.reCLM.contDiff.comp hW), hW, fun x _ => by ring,
    fun x => dbar_cauchyConv hhs hhc x, ?_, ?_, ?_⟩
  · intro x hx
    have hxb : Metric.ball x (r / 4 - ‖x‖) ⊆ Metric.ball (0 : Plane) (r / 4) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hx ⊢
      calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ < r / 4 := by linarith
    have hev : (fun x => V₂ x - (cauchyConv (stepH ϑ V₂ φ₂ ι) x).re) =ᶠ[𝓝 x]
        fun z => Vbar + φ z + (cauchyConv Φ₂ z).re := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
      have := hV2 z (Metric.ball_subset_ball (by linarith) hz)
      rw [hφW z hz]
      linarith
    have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
    have hRd : Differentiable ℝ (fun z => (cauchyConv Φ₂ z).re) := hReS.differentiable (by simp)
    have hDφ : Differentiable ℝ (fderiv ℝ φ) :=
      (hφs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    have hDR : Differentiable ℝ (fderiv ℝ (fun z => (cauchyConv Φ₂ z).re)) :=
      (hReS.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    have hDF : ∀ z, fderiv ℝ (fun z => Vbar + φ z + (cauchyConv Φ₂ z).re) z =
        fderiv ℝ φ z + fderiv ℝ (fun z => (cauchyConv Φ₂ z).re) z := fun z =>
      (((hφd z).hasFDerivAt.const_add Vbar).add (hRd z).hasFDerivAt).fderiv
    obtain ⟨hφ1, hφ2'⟩ := (hφb x hx).2
    obtain ⟨hR1, hR2⟩ := hReB x hx
    constructor
    · rw [hev.fderiv_eq, hDF]
      refine (norm_add_le (fderiv ℝ φ x) _).trans ?_
      have : 2 * (r / 2 + r / 4) * (42 * m / r ^ 3) = 63 * m / r ^ 2 := by field_simp; ring
      have h900 : 815 * m / r ^ 2 + 63 * m / r ^ 2 ≤ 900 * m / r ^ 2 := by
        rw [← add_div]; gcongr; linarith
      linarith
    · have e : fderiv ℝ (fderiv ℝ (fun x => V₂ x - (cauchyConv (stepH ϑ V₂ φ₂ ι) x).re)) x =
          fderiv ℝ (fderiv ℝ (fun z => Vbar + φ z + (cauchyConv Φ₂ z).re)) x :=
        hev.fderiv.fderiv_eq
      have e' : fderiv ℝ (fun z => Vbar + φ z + (cauchyConv Φ₂ z).re) =
          fun z => fderiv ℝ φ z + fderiv ℝ (fun z => (cauchyConv Φ₂ z).re) z := funext hDF
      have hs : fderiv ℝ (fun z => fderiv ℝ φ z + fderiv ℝ (fun z => (cauchyConv Φ₂ z).re) z) x =
          fderiv ℝ (fderiv ℝ φ) x + fderiv ℝ (fderiv ℝ (fun z => (cauchyConv Φ₂ z).re)) x :=
        ((hDφ x).hasFDerivAt.add (hDR x).hasFDerivAt).fderiv
      rw [e, e', hs]
      refine (norm_add_le (fderiv ℝ (fderiv ℝ φ) x) _).trans ?_
      have : 2 * (r / 2 + r / 4) * (1768 * m / r ^ 4) = 2652 * m / r ^ 3 := by field_simp; ring
      have h : 13040 * m / r ^ 3 + 2652 * m / r ^ 3 ≤ 15800 * m / r ^ 3 := by
        rw [← add_div]; gcongr; linarith
      linarith
  · intro B hB x hx
    have := norm_cauchyConv_le (Φ := stepH ϑ V₂ φ₂ ι) hhs.continuous (ρ := r / 2) hr2.le
      (ρ' := r / 4) hh0 hB hx
    have e : 2 * (r / 2 + r / 4) * B = 3 / 2 * r * B := by ring
    rwa [e] at this
  · have := lintegral_cauchyConv_le (Φ := stepH ϑ V₂ φ₂ ι) hhs.continuous (ρ := r / 2)
      (ρ' := r / 4) hh0
    have e : 2 * (r / 2 + r / 4) = 3 / 2 * r := by ring
    rwa [e] at this

end Bressan.DoubleLog
