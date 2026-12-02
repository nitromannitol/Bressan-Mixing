import Bressan.DoubleLog.BeurlingL2
import Bressan.DoubleLog.Cutoffs

/-! # Lemma 7 (i)–(ii): the rank-two part of `∂̄ψ`

Let `ψ` be smooth with `∂̄ψ = f + E₁` on `B_{2r}(y₀)`, where `f ≥ 0`, and let `χ` be a cutoff with
`χ = 1` on `B_{3r/2}`, `χ = 0` off `B_{2r}`, `‖Dχ‖ ≤ 3/r`. On the plane,
`∂(χ ∂̄ψ) = ∂̄(χ ∂ψ) + G₀`, where `G₀ = (∂χ) ∂̄ψ − (∂̄χ) ∂ψ` is supported in the annulus
`B_{2r} ∖ B_{3r/2}`. Applying `K *` and the Cauchy–Pompeiu formula gives
`χ ∂̄ψ = T(χ ∂ψ) + Ψ`, with `Ψ = K * G₀`. On `B_r` the kernel is smooth on the support of `G₀`
(`|z − ζ| ≥ r/2`), so `Ψ` is smooth there, with the bounds of `rank_two`. Take `φ = Re Ψ`.

The kernel is `K(w) = 1/(π w̄)`, with `‖DK(w)‖ = 1/(π|w|²)` and `‖D²K(w)‖ = 2/(π|w|³)`.
To differentiate under the integral sign, we replace `K` by a smooth compactly supported kernel
`K̃` which agrees with `K` on the shell `r/4 < |w| < 4r`, and use the convolution lemmas of Mathlib.

Main result: `rank_two`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal Convolution ContDiff

namespace Bressan.DoubleLog

/-! ### Derivatives of the kernel `K(w) = 1/(π w̄)` -/

/-- `x ↦ x₁ + i x₂`, as a continuous linear map. -/
def toCL : Plane →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := toC
      map_add' := fun x y => by apply Complex.ext <;> simp [toC]
      map_smul' := fun c x => by apply Complex.ext <;> simp [toC] }

theorem toCL_apply (x : Plane) : toCL x = toC x := rfl

/-- `x ↦ x₁ - i x₂`, as a continuous linear map. -/
def conjToCL : Plane →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp toCL

theorem conjToCL_apply (x : Plane) : conjToCL x = (starRingEnd ℂ) (toC x) := rfl

theorem norm_conjToCL (x : Plane) : ‖conjToCL x‖ = ‖x‖ := by
  rw [conjToCL_apply, Complex.norm_conj, norm_toC]

theorem conjCauchyKernel_eq (w : Plane) :
    conjCauchyKernel w = (Real.pi : ℂ)⁻¹ * (conjToCL w)⁻¹ := by
  simp [conjCauchyKernel, conjToCL_apply, one_div, mul_comm]

theorem conjToCL_ne_zero {w : Plane} (hw : w ≠ 0) : conjToCL w ≠ 0 := by
  intro h
  have := norm_conjToCL w
  rw [h, norm_zero] at this
  exact hw (norm_eq_zero.1 this.symm)

theorem hasFDerivAt_kernel {w : Plane} (hw : w ≠ 0) :
    HasFDerivAt conjCauchyKernel
      ((Real.pi : ℂ)⁻¹ • ((-((conjToCL w) ^ 2)⁻¹) • conjToCL)) w := by
  have h1 : HasFDerivAt (fun y => (conjToCL y)⁻¹) ((-((conjToCL w) ^ 2)⁻¹) • conjToCL) w :=
    (hasDerivAt_inv (conjToCL_ne_zero hw)).comp_hasFDerivAt w conjToCL.hasFDerivAt
  have h2 := h1.const_mul (Real.pi : ℂ)⁻¹
  have e : conjCauchyKernel = fun y => (Real.pi : ℂ)⁻¹ * (conjToCL y)⁻¹ :=
    funext conjCauchyKernel_eq
  rw [e]; exact h2

theorem fderiv_kernel_apply {w : Plane} (hw : w ≠ 0) (v : Plane) :
    fderiv ℝ conjCauchyKernel w v = -((Real.pi : ℂ)⁻¹ * ((conjToCL w) ^ 2)⁻¹ * conjToCL v) := by
  rw [(hasFDerivAt_kernel hw).fderiv]
  simp [mul_assoc]

theorem fderiv_fderiv_kernel_apply {w : Plane} (hw : w ≠ 0) (v u : Plane) :
    fderiv ℝ (fun y => fderiv ℝ conjCauchyKernel y v) w u =
      (Real.pi : ℂ)⁻¹ * (2 * conjToCL w / ((conjToCL w) ^ 2) ^ 2) * conjToCL u * conjToCL v := by
  have hne := conjToCL_ne_zero hw
  have h1 : HasFDerivAt (fun y => ((conjToCL y) ^ 2)⁻¹)
      ((-(2 * (conjToCL w) ^ (2 - 1)) / ((conjToCL w) ^ 2) ^ 2) • conjToCL) w :=
    (((hasDerivAt_pow 2 (conjToCL w)).inv (pow_ne_zero 2 hne)).comp_hasFDerivAt w
      conjToCL.hasFDerivAt)
  have h2 := ((h1.const_mul (Real.pi : ℂ)⁻¹).mul_const (conjToCL v)).neg
  have hev : (fun y => fderiv ℝ conjCauchyKernel y v) =ᶠ[𝓝 w]
      fun y => -((Real.pi : ℂ)⁻¹ * ((conjToCL y) ^ 2)⁻¹ * conjToCL v) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with y hy
    exact fderiv_kernel_apply hy v
  rw [hev.fderiv_eq]
  have h3 : HasFDerivAt (fun y => -((Real.pi : ℂ)⁻¹ * ((conjToCL y) ^ 2)⁻¹ * conjToCL v)) _ w := h2
  rw [h3.fderiv]
  simp
  ring

theorem norm_pi_inv : ‖(Real.pi : ℂ)⁻¹‖ = Real.pi⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

theorem norm_fderiv_kernel_apply_le {w : Plane} (hw : w ≠ 0) (v : Plane) :
    ‖fderiv ℝ conjCauchyKernel w v‖ = ‖v‖ / (Real.pi * ‖w‖ ^ 2) := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [fderiv_kernel_apply hw, norm_neg, norm_mul, norm_mul, norm_pi_inv, norm_inv, norm_pow,
    norm_conjToCL, norm_conjToCL]
  field_simp

theorem norm_fderiv_fderiv_kernel_apply {w : Plane} (hw : w ≠ 0) (v u : Plane) :
    ‖fderiv ℝ (fun y => fderiv ℝ conjCauchyKernel y v) w u‖ =
      2 * ‖u‖ * ‖v‖ / (Real.pi * ‖w‖ ^ 3) := by
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [fderiv_fderiv_kernel_apply hw, norm_mul, norm_mul, norm_mul, norm_pi_inv, norm_div,
    norm_pow, norm_pow, norm_mul, norm_conjToCL, norm_conjToCL, norm_conjToCL]
  simp only [Complex.norm_ofNat]
  field_simp

theorem contDiffAt_kernel {w : Plane} (hw : w ≠ 0) : ContDiffAt ℝ ∞ conjCauchyKernel w := by
  have h : ContDiffAt ℝ ∞ (fun y => (conjToCL y)⁻¹) w :=
    (contDiffAt_inv ℝ (conjToCL_ne_zero hw)).comp w conjToCL.contDiff.contDiffAt
  have e : conjCauchyKernel = fun y => (Real.pi : ℂ)⁻¹ * (conjToCL y)⁻¹ :=
    funext conjCauchyKernel_eq
  rw [e]
  exact contDiffAt_const.mul h

/-- A smooth compactly supported kernel which agrees with `K` on the shell `r/4 < |w| < 4r`. -/
theorem exists_smooth_kernel {r : ℝ} (hr : 0 < r) :
    ∃ k : Plane → ℂ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
      ∀ w : Plane, r / 4 < ‖w‖ → ‖w‖ < 4 * r → k w = conjCauchyKernel w := by
  let θ₁ : ContDiffBump (0 : Plane) := ⟨r / 8, r / 4, by positivity, by linarith⟩
  let θ₂ : ContDiffBump (0 : Plane) := ⟨4 * r, 5 * r, by positivity, by linarith⟩
  refine ⟨fun w => (((1 - θ₁ w) * θ₂ w : ℝ) : ℂ) * conjCauchyKernel w, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      have : (fun w => (((1 - θ₁ w) * θ₂ w : ℝ) : ℂ) * conjCauchyKernel w) =ᶠ[𝓝 0]
          fun _ => 0 := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : Plane) θ₁.rIn_pos] with y hy
        rw [θ₁.one_of_mem_closedBall hy]; simp
      exact (contDiffAt_const).congr_of_eventuallyEq this
    · have h1 : ContDiffAt ℝ ∞ (fun w => ((1 - θ₁ w) * θ₂ w : ℝ)) w :=
        (contDiffAt_const.sub (θ₁.contDiff.contDiffAt)).mul θ₂.contDiff.contDiffAt
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w h1).mul (contDiffAt_kernel hw)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (5 * r)) ?_
    intro w hw
    rw [mem_closedBall_zero_iff]
    by_contra h
    apply hw
    have : θ₂ w = 0 := θ₂.zero_of_le_dist (by rw [dist_zero_right]; show 5 * r ≤ ‖w‖; linarith [not_le.1 h])
    simp [this]
  · intro w h1 h2
    have e1 : θ₁ w = 0 := θ₁.zero_of_le_dist (by rw [dist_zero_right]; show r / 4 ≤ ‖w‖; linarith)
    have e2 : θ₂ w = 1 := θ₂.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; show ‖w‖ ≤ 4 * r; linarith)
    simp [e1, e2]

/-! ### Convolution with a smooth compactly supported kernel -/

/-- `z ↦ ∫ G(t) u(z - t) dt`. -/
def convK (G u : Plane → ℂ) (z : Plane) : ℂ := ∫ t, G t * u (z - t)

theorem convK_eq (G u : Plane → ℂ) :
    convK G u = G ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] u := rfl

theorem contDiff_convK {G u : Plane → ℂ} (hG : Continuous G) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : ContDiff ℝ ∞ (convK G u) := by
  rw [convK_eq]
  exact hc.contDiff_convolution_right _ (hG.locallyIntegrable (μ := (volume : Measure Plane))) hu

theorem fderiv_convK_apply {G u : Plane → ℂ} (hG : Continuous G) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (z e : Plane) :
    fderiv ℝ (convK G u) z e = convK G (fun y => fderiv ℝ u y e) z := by
  have h := (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    (hG.locallyIntegrable (μ := (volume : Measure Plane))) hu z).fderiv
  have hex := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℂ).precompR Plane) (hG.locallyIntegrable (μ := (volume : Measure Plane)))
    (hu.continuous_fderiv one_ne_zero) z
  rw [convK_eq, h, convolution_def, ContinuousLinearMap.integral_apply hex]
  rfl

theorem norm_convK_le {G k : Plane → ℂ} (hGc : HasCompactSupport G) (hG : Continuous G) {z : Plane}
    {B : ℝ} (hbd : ∀ t, G t ≠ 0 → ‖k (z - t)‖ ≤ B) :
    ‖convK G k z‖ ≤ B * ∫ t, ‖G t‖ := by
  have hi : Integrable fun t => ‖G t‖ := (hG.integrable_of_hasCompactSupport hGc).norm
  unfold convK
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul B) (Eventually.of_forall fun t => ?_)
  rw [norm_mul]
  by_cases ht : G t = 0
  · simp [ht]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd t ht) (norm_nonneg _)

theorem fderiv_fderiv_apply_eq {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (z v w : Plane) :
    fderiv ℝ (fderiv ℝ u) z v w = fderiv ℝ (fun y => fderiv ℝ u y w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  have h : HasFDerivAt (fun y => fderiv ℝ u y w) _ z :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z hd.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem isOpen_shell (r : ℝ) : IsOpen {w : Plane | r / 4 < ‖w‖ ∧ ‖w‖ < 4 * r} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem eventuallyEq_kernel {r : ℝ} {k : Plane → ℂ}
    (hk : ∀ w : Plane, r / 4 < ‖w‖ → ‖w‖ < 4 * r → k w = conjCauchyKernel w) {y : Plane}
    (h1 : r / 4 < ‖y‖) (h2 : ‖y‖ < 4 * r) : k =ᶠ[𝓝 y] conjCauchyKernel := by
  filter_upwards [(isOpen_shell r).mem_nhds ⟨h1, h2⟩] with w hw using hk w hw.1 hw.2

theorem aux_kernel_bound {r ρ : ℝ} (hr : 0 < r) (hρ : r / 2 ≤ ρ) (n : ℕ) :
    1 / (Real.pi * ρ ^ (n + 1)) ≤ 2 ^ (n + 1) / (Real.pi * r ^ (n + 1)) := by
  have h0 : 0 < r / 2 := by positivity
  have h1 : (r / 2) ^ (n + 1) ≤ ρ ^ (n + 1) := pow_le_pow_left₀ h0.le hρ _
  have h2 : 0 < (r / 2) ^ (n + 1) := by positivity
  calc 1 / (Real.pi * ρ ^ (n + 1)) ≤ 1 / (Real.pi * (r / 2) ^ (n + 1)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le)
    _ = 2 ^ (n + 1) / (Real.pi * r ^ (n + 1)) := by
        rw [div_pow]; field_simp

theorem exists_potential_bounds {r : ℝ} (hr : 0 < r) {y₀ : Plane} {G : Plane → ℂ}
    (hG : Continuous G) (hGc : HasCompactSupport G)
    (hsupp : ∀ t, G t ≠ 0 → 3 / 2 * r ≤ ‖t - y₀‖ ∧ ‖t - y₀‖ < 2 * r) {N : ℝ}
    (hN : ∫ t, ‖G t‖ ≤ N) :
    ∃ φ : Plane → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ z ∈ Metric.ball y₀ r, φ z = (∫ ζ, conjCauchyKernel (z - ζ) * G ζ).re) ∧
      ∀ z ∈ Metric.ball y₀ r, |φ z| ≤ 2 / (Real.pi * r) * N ∧
        ‖fderiv ℝ φ z‖ ≤ 4 / (Real.pi * r ^ 2) * N ∧
        ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ 16 / (Real.pi * r ^ 3) * N := by
  obtain ⟨k, hk, hkc, hkK⟩ := exists_smooth_kernel hr
  have hΨ : ContDiff ℝ ∞ (convK G k) := contDiff_convK hG hk hkc
  have hN0 : 0 ≤ N := (integral_nonneg fun _ => norm_nonneg _).trans hN
  have hshell : ∀ z ∈ Metric.ball y₀ r, ∀ t, G t ≠ 0 → r / 2 ≤ ‖z - t‖ ∧ r / 4 < ‖z - t‖ ∧
      ‖z - t‖ < 4 * r := by
    intro z hz t ht
    obtain ⟨h1, h2⟩ := hsupp t ht
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have e : z - t = (z - y₀) - (t - y₀) := by abel
    have a1 := norm_sub_norm_le (t - y₀) (z - y₀)
    have a2 := norm_sub_le (z - y₀) (t - y₀)
    rw [e, norm_sub_rev (z - y₀) (t - y₀)] at *
    refine ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun z => (convK G k z).re, Complex.reCLM.contDiff.comp hΨ, ?_, ?_⟩
  · intro z hz
    have : convK G k z = ∫ ζ, conjCauchyKernel (z - ζ) * G ζ := by
      unfold convK
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : G t = 0
      · simp [ht]
      · obtain ⟨_, h1, h2⟩ := hshell z hz t ht
        simp only [hkK _ h1 h2, mul_comm]
    show (convK G k z).re = _
    rw [this]
  intro z hz
  have hΨd : DifferentiableAt ℝ (convK G k) z := (hΨ.differentiable (by simp)) z
  have hI0 : 0 ≤ ∫ t, ‖G t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_convK_le hGc hG (B := 2 / (Real.pi * r)) fun t ht => ?_).trans ?_
    · obtain ⟨h1, h2, h3⟩ := hshell z hz t ht
      rw [hkK _ h2 h3, norm_conjCauchyKernel]
      have := aux_kernel_bound hr h1 0
      simpa using this
    · exact mul_le_mul_of_nonneg_left hN (by positivity)
  · have hd : HasFDerivAt (fun z => (convK G k z).re)
        (Complex.reCLM.comp (fderiv ℝ (convK G k) z)) z :=
      Complex.reCLM.hasFDerivAt.comp z hΨd.hasFDerivAt
    rw [hd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Real.norm_eq_abs]
    rw [fderiv_convK_apply hG (hk.of_le (by simp)) hkc]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_convK_le hGc hG (B := 4 / (Real.pi * r ^ 2) * ‖v‖) fun t ht => ?_).trans ?_
    · obtain ⟨h1, h2, h3⟩ := hshell z hz t ht
      have h0 : z - t ≠ 0 := norm_pos_iff.1 (by linarith)
      rw [(eventuallyEq_kernel hkK h2 h3).fderiv_eq, norm_fderiv_kernel_apply_le h0]
      have := aux_kernel_bound hr h1 1
      calc ‖v‖ / (Real.pi * ‖z - t‖ ^ 2) = 1 / (Real.pi * ‖z - t‖ ^ (1 + 1)) * ‖v‖ := by
            ring
        _ ≤ 2 ^ (1 + 1) / (Real.pi * r ^ (1 + 1)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = 4 / (Real.pi * r ^ 2) * ‖v‖ := by norm_num
    · calc 4 / (Real.pi * r ^ 2) * ‖v‖ * ∫ t, ‖G t‖ ≤ 4 / (Real.pi * r ^ 2) * ‖v‖ * N :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ = 4 / (Real.pi * r ^ 2) * N * ‖v‖ := by ring
  · have hφ : ContDiff ℝ ∞ (fun z => (convK G k z).re) := (Complex.reCLM.contDiff).comp hΨ
    have hφ2 : ContDiff ℝ 2 (fun z => (convK G k z).re) := hφ.of_le (by exact WithTop.coe_le_coe.2 le_top)
    have hk1 : ContDiff ℝ 1 k := hk.of_le (by simp)
    have hre : ∀ (Φ : Plane → ℂ) (y : Plane), ContDiff ℝ ∞ Φ →
        HasFDerivAt (fun z => (Φ z).re) (Complex.reCLM.comp (fderiv ℝ Φ y)) y := fun Φ y hΦ =>
      Complex.reCLM.hasFDerivAt.comp y ((hΦ.differentiable (by simp)) y).hasFDerivAt
    have hfd : ∀ y w, fderiv ℝ (fun z => (convK G k z).re) y w =
        (convK G (fun y' => fderiv ℝ k y' w) y).re := by
      intro y w
      rw [(hre _ y hΨ).fderiv]
      simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
      rw [fderiv_convK_apply hG hk1 hkc]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [fderiv_fderiv_apply_eq hφ2, show (fun y => fderiv ℝ (fun z => (convK G k z).re) y w) =
      fun y => (convK G (fun y' => fderiv ℝ k y' w) y).re from funext fun y => hfd y w]
    have hkw : ContDiff ℝ ∞ (fun y => fderiv ℝ k y w) :=
      (hk.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hkwc : HasCompactSupport (fun y => fderiv ℝ k y w) := hkc.fderiv_apply ℝ w
    have hΨw : ContDiff ℝ ∞ (convK G (fun y' => fderiv ℝ k y' w)) := contDiff_convK hG hkw hkwc
    rw [(hre _ z hΨw).fderiv]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Real.norm_eq_abs]
    rw [fderiv_convK_apply hG (hkw.of_le (by simp)) hkwc]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_convK_le hGc hG (B := 16 / (Real.pi * r ^ 3) * ‖v‖ * ‖w‖) fun t ht => ?_).trans ?_
    · obtain ⟨h1, h2, h3⟩ := hshell z hz t ht
      have h0 : z - t ≠ 0 := norm_pos_iff.1 (by linarith)
      have hev : (fun y => fderiv ℝ k y w) =ᶠ[𝓝 (z - t)] fun y => fderiv ℝ conjCauchyKernel y w := by
        filter_upwards [(eventuallyEq_kernel hkK h2 h3).fderiv (𝕜 := ℝ)] with y hy
        rw [hy]
      rw [hev.fderiv_eq, norm_fderiv_fderiv_kernel_apply h0 w v]
      have := aux_kernel_bound hr h1 2
      calc 2 * ‖v‖ * ‖w‖ / (Real.pi * ‖z - t‖ ^ 3) =
            2 * (1 / (Real.pi * ‖z - t‖ ^ (2 + 1))) * ‖v‖ * ‖w‖ := by ring
        _ ≤ 2 * (2 ^ (2 + 1) / (Real.pi * r ^ (2 + 1))) * ‖v‖ * ‖w‖ := by gcongr
        _ = 16 / (Real.pi * r ^ 3) * ‖v‖ * ‖w‖ := by
            rw [show (2 : ℝ) ^ (2 + 1) = 8 by norm_num]; ring
    · calc 16 / (Real.pi * r ^ 3) * ‖v‖ * ‖w‖ * ∫ t, ‖G t‖
          ≤ 16 / (Real.pi * r ^ 3) * ‖v‖ * ‖w‖ * N :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ = 16 / (Real.pi * r ^ 3) * N * ‖v‖ * ‖w‖ := by ring

/-! ### Wirtinger derivatives -/

theorem fderiv_mul_apply' {c a : Plane → ℂ} {y : Plane} (hc : DifferentiableAt ℝ c y)
    (ha : DifferentiableAt ℝ a y) (v : Plane) :
    fderiv ℝ (fun x => c x * a x) y v = c y * fderiv ℝ a y v + fderiv ℝ c y v * a y := by
  have h : HasFDerivAt (fun x => c x * a x) _ y := hc.hasFDerivAt.mul' ha.hasFDerivAt
  rw [h.fderiv]
  simp [mul_comm]

theorem dz_mul {c a : Plane → ℂ} {y : Plane} (hc : DifferentiableAt ℝ c y)
    (ha : DifferentiableAt ℝ a y) :
    dz (fun x => c x * a x) y = c y * dz a y + dz c y * a y := by
  simp only [dz, fderiv_mul_apply' hc ha]
  ring

theorem dbar_mul {c a : Plane → ℂ} {y : Plane} (hc : DifferentiableAt ℝ c y)
    (ha : DifferentiableAt ℝ a y) :
    dbar (fun x => c x * a x) y = c y * dbar a y + dbar c y * a y := by
  simp only [dbar, fderiv_mul_apply' hc ha]
  ring

/-- `∂̄ ∂ u = ∂ ∂̄ u` for `u` of class `C²`. -/
theorem dz_dbar_comm {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) (z : Plane) :
    dz (dbar u) z = dbar (dz u) z := by
  have h1 := hasFDerivAt_fderiv_apply hu z e₁
  have h2 := hasFDerivAt_fderiv_apply hu z e₂
  have hsymm := (hu.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) e₁ e₂
  have hb : HasFDerivAt (fun y => (1 / 2 : ℂ) * (fderiv ℝ u y e₁ + Complex.I * fderiv ℝ u y e₂)) _ z :=
    (h1.add (h2.const_mul Complex.I)).const_mul (1 / 2)
  have hz : HasFDerivAt (fun y => (1 / 2 : ℂ) * (fderiv ℝ u y e₁ - Complex.I * fderiv ℝ u y e₂)) _ z :=
    (h1.sub (h2.const_mul Complex.I)).const_mul (1 / 2)
  have e : dbar u = fun y => (1 / 2 : ℂ) * (fderiv ℝ u y e₁ + Complex.I * fderiv ℝ u y e₂) := by
    funext y; simp only [dbar]; ring
  have e' : dz u = fun y => (1 / 2 : ℂ) * (fderiv ℝ u y e₁ - Complex.I * fderiv ℝ u y e₂) := by
    funext y; simp only [dz]; ring
  have f1 : ∀ v, fderiv ℝ (dbar u) z v = 1 / 2 * (fderiv ℝ (fderiv ℝ u) z v e₁ +
      Complex.I * fderiv ℝ (fderiv ℝ u) z v e₂) := by
    intro v; rw [e, hb.fderiv]; simp; ring
  have f2 : ∀ v, fderiv ℝ (dz u) z v = 1 / 2 * (fderiv ℝ (fderiv ℝ u) z v e₁ -
      Complex.I * fderiv ℝ (fderiv ℝ u) z v e₂) := by
    intro v; rw [e', hz.fderiv]; simp
  show (fderiv ℝ (dbar u) z e₁ - Complex.I * fderiv ℝ (dbar u) z e₂) / 2 =
    (fderiv ℝ (dz u) z e₁ + Complex.I * fderiv ℝ (dz u) z e₂) / 2
  rw [f1, f1, f2, f2, hsymm]
  ring

theorem toC_e₁ : toC e₁ = 1 := by
  apply Complex.ext <;> simp [toC, e₁]

theorem toC_e₂ : toC e₂ = Complex.I := by
  apply Complex.ext <;> simp [toC, e₂]

theorem toC_add (x y : Plane) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

/-- For a real linear form `ℓ`, `|ℓ(e₁) + i ℓ(e₂)| ≤ ‖ℓ‖`. -/
theorem norm_form_le (ℓ : Plane →L[ℝ] ℝ) : ‖((ℓ e₁ : ℝ) : ℂ) + Complex.I * (ℓ e₂ : ℝ)‖ ≤ ‖ℓ‖ := by
  set a := ℓ e₁ with ha
  set b := ℓ e₂ with hb
  set ρ := ‖((a : ℝ) : ℂ) + Complex.I * (b : ℝ)‖ with hρ
  let vec : Plane := a • e₁ + b • e₂
  have h1 : toC vec = (a : ℂ) + Complex.I * b := by
    simp only [vec, toC_add, toC_smul, toC_e₁, toC_e₂]
    simp [mul_comm]
  have h2 : ‖vec‖ = ρ := by rw [← norm_toC, h1]
  have h3 : ℓ vec = a * a + b * b := by
    simp only [vec, map_add, map_smul, smul_eq_mul]
    rw [← ha, ← hb]
  have h4 : ρ ^ 2 = a * a + b * b := by
    rw [hρ, Complex.sq_norm, Complex.normSq_apply]
    simp
  have h5 : ρ ^ 2 ≤ ‖ℓ‖ * ρ := by
    rw [h4, ← h3, ← h2]
    exact (le_abs_self _).trans (ℓ.le_opNorm vec)
  have h6 : 0 ≤ ρ := norm_nonneg _
  by_contra h
  push Not at h
  nlinarith [norm_nonneg ℓ]

theorem fderiv_ofReal_apply {χ : Plane → ℝ} {y : Plane} (hχ : DifferentiableAt ℝ χ y) (v : Plane) :
    fderiv ℝ (fun x => (χ x : ℂ)) y v = (fderiv ℝ χ y v : ℝ) := by
  have h : HasFDerivAt (fun x => (χ x : ℂ)) _ y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hχ.hasFDerivAt
  rw [h.fderiv]
  simp

theorem norm_dbar_ofReal_le {χ : Plane → ℝ} {y : Plane} (hχ : DifferentiableAt ℝ χ y) :
    ‖dbar (fun x => (χ x : ℂ)) y‖ ≤ ‖fderiv ℝ χ y‖ / 2 := by
  simp only [dbar, fderiv_ofReal_apply hχ]
  rw [norm_div]
  simp only [Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (norm_form_le _) (by norm_num)

theorem norm_dz_ofReal_le {χ : Plane → ℝ} {y : Plane} (hχ : DifferentiableAt ℝ χ y) :
    ‖dz (fun x => (χ x : ℂ)) y‖ ≤ ‖fderiv ℝ χ y‖ / 2 := by
  have h := norm_form_le (fderiv ℝ χ y)
  have h' : ‖((fderiv ℝ χ y e₁ : ℝ) : ℂ) - Complex.I * (fderiv ℝ χ y e₂ : ℝ)‖ =
      ‖((fderiv ℝ χ y e₁ : ℝ) : ℂ) + Complex.I * (fderiv ℝ χ y e₂ : ℝ)‖ := by
    rw [← Complex.norm_conj]
    congr 1
    simp
  simp only [dz, fderiv_ofReal_apply hχ]
  rw [norm_div]
  simp only [Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (h'.le.trans h) (by norm_num)

/-! ### Regularity of the Wirtinger derivatives -/

theorem contDiff_dbar {ψ : Plane → ℂ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (dbar ψ) := by
  have h : ∀ e, ContDiff ℝ ∞ fun y => fderiv ℝ ψ y e := fun e =>
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((h e₁).add (contDiff_const.mul (h e₂))).div_const 2

theorem contDiff_dz {ψ : Plane → ℂ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (dz ψ) := by
  have h : ∀ e, ContDiff ℝ ∞ fun y => fderiv ℝ ψ y e := fun e =>
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((h e₁).sub (contDiff_const.mul (h e₂))).div_const 2

theorem continuous_dbar {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) : Continuous (dbar g) :=
  ((continuous_fderiv_apply hg e₁).add (continuous_const.mul (continuous_fderiv_apply hg e₂))).div_const _

theorem continuous_dz {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) : Continuous (dz g) :=
  ((continuous_fderiv_apply hg e₁).sub (continuous_const.mul (continuous_fderiv_apply hg e₂))).div_const _

theorem support_dbar_subset (g : Plane → ℂ) : Function.support (dbar g) ⊆ tsupport g := by
  intro y hy
  by_contra h
  apply hy
  have := fderiv_of_notMem_tsupport ℝ h
  simp [dbar, this]

theorem support_dz_subset (g : Plane → ℂ) : Function.support (dz g) ⊆ tsupport g := by
  intro y hy
  by_contra h
  apply hy
  have := fderiv_of_notMem_tsupport ℝ h
  simp [dz, this]

theorem HasCompactSupport.dbar {g : Plane → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (dbar g) :=
  HasCompactSupport.of_support_subset_isCompact hg (support_dbar_subset g)

theorem HasCompactSupport.dz {g : Plane → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (dz g) :=
  HasCompactSupport.of_support_subset_isCompact hg (support_dz_subset g)

/-! ### The cutoff -/

theorem fderiv_cutoff_eq_zero_inner {χ : Plane → ℝ} {y₀ y : Plane} {r : ℝ}
    (hχ1 : ∀ x ∈ Metric.ball y₀ (3 / 2 * r), χ x = 1) (hy : y ∈ Metric.ball y₀ (3 / 2 * r)) :
    fderiv ℝ χ y = 0 := by
  have : χ =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx using hχ1 x hx
  rw [this.fderiv_eq]; simp

theorem fderiv_cutoff_eq_zero_outer {χ : Plane → ℝ} {y₀ y : Plane} {r : ℝ} (hr : 0 < r)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ x ∉ Metric.ball y₀ (2 * r), χ x = 0)
    (hy : y ∉ Metric.ball y₀ (2 * r)) : fderiv ℝ χ y = 0 := by
  have hcont : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hS : IsClosed {x | fderiv ℝ χ x = 0} := isClosed_eq hcont continuous_const
  have hU : (Metric.closedBall y₀ (2 * r))ᶜ ⊆ {x | fderiv ℝ χ x = 0} := by
    intro x hx
    have hx' : x ∈ (Metric.closedBall y₀ (2 * r))ᶜ := hx
    have : χ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx'] with w hw
      exact hχ0 w (fun h => hw (Metric.ball_subset_closedBall h))
    show fderiv ℝ χ x = 0
    rw [this.fderiv_eq]; simp
  have hcl : closure (Metric.closedBall y₀ (2 * r))ᶜ = (Metric.ball y₀ (2 * r))ᶜ := by
    rw [closure_compl, interior_closedBall _ (by positivity)]
  have : y ∈ closure (Metric.closedBall y₀ (2 * r))ᶜ := by rw [hcl]; exact hy
  exact (closure_minimal hU hS) this

/-! ### Lemma 7 (i)–(ii) -/

theorem integrableOn_ball_of_continuous_real {F : Plane → ℝ} (hF : Continuous F) (y₀ : Plane) (ρ : ℝ) :
    IntegrableOn F (Metric.ball y₀ ρ) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall y₀ ρ)).mono_set
    Metric.ball_subset_closedBall

/-- Lemma 7 (i)–(ii) of the paper, at radius `r` and centre `y₀`: `f − φ` is
`Re T(χ ∂ψ) − Re E₁` on `B_r(y₀)`, where `φ` is smooth with `|φ| ≤ (m+ν)/r²`,
`‖Dφ‖ ≤ 2(m+ν)/r³` and `‖D²φ‖ ≤ 8(m+ν)/r⁴`.
In `hν` the first integral is parenthesized, so that `ν` bounds `‖E₁‖₁ + ‖∂ψ‖₁`. -/
theorem rank_two {ψ : Plane → ℂ} (hψ : ContDiff ℝ ∞ ψ) {f : Plane → ℝ} (hfc : Continuous f)
    {E₁ : Plane → ℂ} (hE₁ : Continuous E₁) {χ : Plane → ℝ} {y₀ : Plane} {r m ν : ℝ} (hr : 0 < r)
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ Metric.ball y₀ (3 / 2 * r), χ x = 1)
    (hχ0 : ∀ x ∉ Metric.ball y₀ (2 * r), χ x = 0) (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ 3 / r)
    (hf : ∀ x ∈ Metric.ball y₀ (2 * r), 0 ≤ f x)
    (hdbar : ∀ x ∈ Metric.ball y₀ (2 * r), dbar ψ x = f x + E₁ x)
    (hm : ∫ x in Metric.ball y₀ (2 * r), f x ≤ m)
    (hν : (∫ x in Metric.ball y₀ (2 * r), ‖E₁ x‖) + ∫ x in Metric.ball y₀ (2 * r), ‖dz ψ x‖ ≤ ν) :
    ∃ φ : Plane → ℝ, ContDiffOn ℝ ∞ φ (Metric.ball y₀ r) ∧
      (∀ x ∈ Metric.ball y₀ r, |φ x| ≤ (m + ν) / r ^ 2) ∧
      (∀ x ∈ Metric.ball y₀ r, ‖fderiv ℝ φ x‖ ≤ 2 * (m + ν) / r ^ 3) ∧
      (∀ x ∈ Metric.ball y₀ r, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ 8 * (m + ν) / r ^ 4) ∧
      ∀ x ∈ Metric.ball y₀ r,
        f x - φ x = (beurling (fun y => (χ y : ℂ) * dz ψ y) x).re - (E₁ x).re := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hcχ : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (2 * r)) fun x hx => by
      by_contra h
      exact hx (hχ0 x fun h' => h (Metric.ball_subset_closedBall h'))
  set c : Plane → ℂ := fun y => (χ y : ℂ) with hc_def
  have hc : ContDiff ℝ ∞ c := (Complex.ofRealCLM.contDiff).comp hχ
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by simp)
  have hcc : HasCompactSupport c := hcχ.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have ha : ContDiff ℝ ∞ (dbar ψ) := contDiff_dbar hψ
  have hb : ContDiff ℝ ∞ (dz ψ) := contDiff_dz hψ
  have hχdiff : ∀ y, DifferentiableAt ℝ χ y := fun y => (hχ.differentiable (by simp)) y
  -- the right-hand side of the identity
  set G₀ : Plane → ℂ := fun y => dz c y * dbar ψ y - dbar c y * dz ψ y with hG₀
  have hG₀c : Continuous G₀ :=
    ((continuous_dz hc1).mul ha.continuous).sub ((continuous_dbar hc1).mul hb.continuous)
  have hzero : ∀ y, fderiv ℝ χ y = 0 → G₀ y = 0 := by
    intro y hy
    have h1 := norm_dz_ofReal_le (hχdiff y)
    have h2 := norm_dbar_ofReal_le (hχdiff y)
    rw [hy] at h1 h2
    have e1 : dz c y = 0 := norm_le_zero_iff.1 (by simpa using h1)
    have e2 : dbar c y = 0 := norm_le_zero_iff.1 (by simpa using h2)
    simp [hG₀, e1, e2]
  have hG₀supp : ∀ y, G₀ y ≠ 0 → 3 / 2 * r ≤ ‖y - y₀‖ ∧ ‖y - y₀‖ < 2 * r := by
    intro y hy
    constructor
    · by_contra h
      apply hy
      refine hzero y (fderiv_cutoff_eq_zero_inner hχ1 ?_)
      rw [Metric.mem_ball, dist_eq_norm]; linarith [not_le.1 h]
    · by_contra h
      apply hy
      refine hzero y (fderiv_cutoff_eq_zero_outer hr hχ hχ0 ?_)
      rw [Metric.mem_ball, dist_eq_norm]; exact h
  have hG₀cs : HasCompactSupport G₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (2 * r)) fun y hy => by
      rw [mem_closedBall_iff_norm]
      exact (hG₀supp y hy).2.le
  have hmν : 0 ≤ m + ν := by
    have h1 : 0 ≤ ∫ x in Metric.ball y₀ (2 * r), f x :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet hf
    have h2 : 0 ≤ ∫ x in Metric.ball y₀ (2 * r), ‖E₁ x‖ :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => norm_nonneg _
    have h3 : 0 ≤ ∫ x in Metric.ball y₀ (2 * r), ‖dz ψ x‖ :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => norm_nonneg _
    linarith
  -- the `L¹` norm of `G₀`
  have hN : ∫ t, ‖G₀ t‖ ≤ 3 / (2 * r) * (m + ν) := by
    have hout : ∀ t, t ∉ Metric.ball y₀ (2 * r) → ‖G₀ t‖ = 0 := fun t ht => by
      by_contra h
      have := hG₀supp t (fun h0 => h (by simp [h0]))
      exact ht (by rw [Metric.mem_ball, dist_eq_norm]; exact this.2)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have hpt : ∀ y ∈ Metric.ball y₀ (2 * r),
        ‖G₀ y‖ ≤ 3 / (2 * r) * (f y + ‖E₁ y‖ + ‖dz ψ y‖) := by
      intro y hy
      have h1 := norm_dz_ofReal_le (hχdiff y)
      have h2 := norm_dbar_ofReal_le (hχdiff y)
      have h3 := hχd y
      have h4 : ‖dbar ψ y‖ ≤ f y + ‖E₁ y‖ := by
        rw [hdbar y hy]
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (hf y hy)]
      have h5 : 3 / (2 * r) = 3 / r / 2 := by field_simp
      calc ‖G₀ y‖ ≤ ‖dz c y * dbar ψ y‖ + ‖dbar c y * dz ψ y‖ := norm_sub_le _ _
        _ = ‖dz c y‖ * ‖dbar ψ y‖ + ‖dbar c y‖ * ‖dz ψ y‖ := by rw [norm_mul, norm_mul]
        _ ≤ 3 / (2 * r) * (f y + ‖E₁ y‖) + 3 / (2 * r) * ‖dz ψ y‖ := by
            rw [h5]
            refine add_le_add (mul_le_mul ?_ h4 (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            · linarith
            · linarith
        _ = 3 / (2 * r) * (f y + ‖E₁ y‖ + ‖dz ψ y‖) := by ring
    have hfi := integrableOn_ball_of_continuous_real hfc y₀ (2 * r)
    have hEi := integrableOn_ball_of_continuous_real hE₁.norm y₀ (2 * r)
    have hbi := integrableOn_ball_of_continuous_real (continuous_dz (hψ.of_le (by simp))).norm y₀ (2 * r)
    have hfE : IntegrableOn (fun t => f t + ‖E₁ t‖) (Metric.ball y₀ (2 * r)) := hfi.add hEi
    calc ∫ t in Metric.ball y₀ (2 * r), ‖G₀ t‖
        ≤ ∫ t in Metric.ball y₀ (2 * r), 3 / (2 * r) * (f t + ‖E₁ t‖ + ‖dz ψ t‖) :=
          setIntegral_mono_on (integrableOn_ball_of_continuous_real hG₀c.norm y₀ (2 * r))
            ((hfE.add hbi).const_mul _)
            Metric.isOpen_ball.measurableSet hpt
      _ = 3 / (2 * r) * ((∫ t in Metric.ball y₀ (2 * r), f t) +
            (∫ t in Metric.ball y₀ (2 * r), ‖E₁ t‖) + ∫ t in Metric.ball y₀ (2 * r), ‖dz ψ t‖) := by
          rw [integral_const_mul, integral_add hfE hbi, integral_add hfi hEi]
      _ ≤ 3 / (2 * r) * (m + ν) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  obtain ⟨φ, hφ, hφeq, hφb⟩ := exists_potential_bounds hr hG₀c hG₀cs hG₀supp hN
  -- the identity `∂̄ (χ ∂ψ) = ∂ (χ ∂̄ψ) − G₀`
  have hA : ContDiff ℝ ∞ (fun y => c y * dbar ψ y) := hc.mul ha
  have hAc : HasCompactSupport (fun y => c y * dbar ψ y) := hcc.mul_right
  have hdiff : ∀ y, dbar (fun y => c y * dz ψ y) y = dz (fun y => c y * dbar ψ y) y - G₀ y := by
    intro y
    have hcd : DifferentiableAt ℝ c y := (hc.differentiable (by simp)) y
    have had : DifferentiableAt ℝ (dbar ψ) y := (ha.differentiable (by simp)) y
    have hbd : DifferentiableAt ℝ (dz ψ) y := (hb.differentiable (by simp)) y
    rw [dbar_mul hcd hbd, dz_mul hcd had, ← dz_dbar_comm hψ2 y]
    simp only [hG₀]
    ring
  have hAc1 : ContDiff ℝ 1 (fun y => c y * dbar ψ y) := hA.of_le (by simp)
  have hbeur : ∀ z, beurling (fun y => c y * dz ψ y) z =
      c z * dbar ψ z - ∫ ζ, conjCauchyKernel (z - ζ) * G₀ ζ := by
    intro z
    have hKA := integrable_conjCauchyKernel_mul (continuous_dz hAc1) (HasCompactSupport.dz hAc) z
    have hKG := integrable_conjCauchyKernel_mul hG₀c hG₀cs z
    unfold beurling
    have : (fun ζ => conjCauchyKernel (z - ζ) * dbar (fun y => c y * dz ψ y) ζ) =
        fun ζ => conjCauchyKernel (z - ζ) * dz (fun y => c y * dbar ψ y) ζ -
          conjCauchyKernel (z - ζ) * G₀ ζ := by
      funext ζ; rw [hdiff ζ]; ring
    rw [this, integral_sub hKA hKG, cauchy_pompeiu_conj hAc1 hAc z]
  refine ⟨φ, hφ.contDiffOn, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine (hφb z hz).1.trans ?_
    have hpi := Real.pi_gt_three
    have hM : 0 ≤ (m + ν) / r ^ 2 := by positivity
    calc 2 / (Real.pi * r) * (3 / (2 * r) * (m + ν)) = (3 / Real.pi) * ((m + ν) / r ^ 2) := by
          field_simp
      _ ≤ 1 * ((m + ν) / r ^ 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 hpi.le) hM
      _ = _ := one_mul _
  · refine (hφb z hz).2.1.trans ?_
    have hpi := Real.pi_gt_three
    have hM : 0 ≤ (m + ν) / r ^ 3 := by positivity
    calc 4 / (Real.pi * r ^ 2) * (3 / (2 * r) * (m + ν)) = (6 / Real.pi) * ((m + ν) / r ^ 3) := by
          field_simp; ring
      _ ≤ 2 * ((m + ν) / r ^ 3) :=
          mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; linarith) hM
      _ = _ := by ring
  · refine (hφb z hz).2.2.trans ?_
    have hpi := Real.pi_gt_three
    have hM : 0 ≤ (m + ν) / r ^ 4 := by positivity
    calc 16 / (Real.pi * r ^ 3) * (3 / (2 * r) * (m + ν)) = (24 / Real.pi) * ((m + ν) / r ^ 4) := by
          field_simp; ring
      _ ≤ 8 * ((m + ν) / r ^ 4) :=
          mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ (by positivity)]; linarith) hM
      _ = _ := by ring
  · have hz2 : z ∈ Metric.ball y₀ (2 * r) :=
      Metric.ball_subset_ball (by linarith) hz
    have hz32 : z ∈ Metric.ball y₀ (3 / 2 * r) := Metric.ball_subset_ball (by linarith) hz
    have h1 : c z = 1 := by simp [hc_def, hχ1 z hz32]
    rw [hφeq z hz, hbeur z, h1, one_mul, hdbar z hz2]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring

end Bressan.DoubleLog
