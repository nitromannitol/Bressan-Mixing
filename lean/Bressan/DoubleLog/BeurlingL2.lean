import Bressan.DoubleLog.Interp

/-! # The conjugate Beurling transform is an isometry of `L²`

For `g` of class `C²` with compact support we prove `‖T g‖_{L²} = ‖g‖_{L²}` (Section 4 of the paper,
used through Lemma 5(i)), where `T g = K * ∂_{z̄} g` is `beurling g`.

The proof has no Fourier transform. Let `u = K * g`. Then `u` is `C²`, `∂_z u = g` (Cauchy–Pompeiu)
and `∂_{z̄} u = T g`. Pointwise, `|∂_z u|² − |∂_{z̄} u|² = Im (conj (∂₁u) ∂₂u)`, and the right
side is `½ Im (∂₁(ū ∂₂u) − ∂₂(ū ∂₁u))`, by the symmetry of second derivatives. We integrate against
a cutoff `η_L = η(·/L)`: by integration by parts the integral is `O(1/L)`, because `u` and `∇u` are
`O(1/|z|)` outside the support of `g`. Then `L → ∞`.

Main results:
* `lintegral_norm_beurling_sq`: `∫ |T g|² = ∫ |g|²`;
* `lintegral_ball_norm_beurling_le`: `∫_{B_R(y)} |T g| ≤ √π R ‖g‖_{L²}`.
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal Convolution ContDiff

namespace Bressan.DoubleLog

/-! ### The potential `u = K * g` -/

theorem locallyIntegrable_conjCauchyKernel :
    LocallyIntegrable conjCauchyKernel (volume : Measure Plane) := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_ball (0 : Plane)
  have h : IntegrableOn (fun x => ‖conjCauchyKernel x‖) (Metric.ball (0 : Plane) R) := by
    simpa only [norm_conjCauchyKernel, norm_cauchyKernel] using integrableOn_norm_cauchyKernel_ball R
  have h' : IntegrableOn conjCauchyKernel (Metric.ball (0 : Plane) R) :=
    (integrable_norm_iff measurable_conjCauchyKernel.aestronglyMeasurable).1 h
  exact h'.mono_set hR

/-- The potential `u = K * g`, as a convolution. -/
def potential (g : Plane → ℂ) : Plane → ℂ :=
  conjCauchyKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g

theorem potential_apply (g : Plane → ℂ) (z : Plane) :
    potential g z = ∫ ζ, conjCauchyKernel (z - ζ) * g ζ := by
  rw [potential, convolution_def]
  show ∫ t, conjCauchyKernel t * g (z - t) = _
  rw [← integral_sub_left_eq_self (fun ζ => conjCauchyKernel ζ * g (z - ζ)) volume z]
  simp

theorem contDiff_potential {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ContDiff ℝ 2 (potential g) :=
  hc.contDiff_convolution_right _ locallyIntegrable_conjCauchyKernel hg

theorem fderiv_potential_apply {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (z e : Plane) :
    fderiv ℝ (potential g) z e = ∫ ζ, conjCauchyKernel (z - ζ) * fderiv ℝ g ζ e := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have h := (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_conjCauchyKernel hg1 z).fderiv
  have hex := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℂ).precompR Plane) locallyIntegrable_conjCauchyKernel
    (hg1.continuous_fderiv one_ne_zero) z
  rw [potential, h, convolution_def, ContinuousLinearMap.integral_apply hex]
  have : ∀ x, (((ContinuousLinearMap.mul ℝ ℂ).precompR Plane (conjCauchyKernel x))
      (fderiv ℝ g (z - x))) e = conjCauchyKernel x * fderiv ℝ g (z - x) e := fun x => rfl
  simp only [this]
  rw [← integral_sub_left_eq_self (fun ζ => conjCauchyKernel ζ * fderiv ℝ g (z - ζ) e) volume z]
  simp

theorem continuous_fderiv_apply {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (e : Plane) :
    Continuous fun ζ => fderiv ℝ g ζ e :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem integrable_kernel_fderiv {g : Plane → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (z e : Plane) : Integrable fun ζ => conjCauchyKernel (z - ζ) * fderiv ℝ g ζ e :=
  integrable_conjCauchyKernel_mul (continuous_fderiv_apply hg e) (hc.fderiv_apply ℝ e) z

theorem dbar_potential {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (z : Plane) : dbar (potential g) z = beurling g z := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  simp only [dbar, fderiv_potential_apply hg hc, beurling]
  rw [← integral_const_mul, ← integral_add (integrable_kernel_fderiv hg1 hc z e₁)
    ((integrable_kernel_fderiv hg1 hc z e₂).const_mul _), ← integral_div]
  congr 1; ext ζ; ring


theorem dz_potential {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g)
    (z : Plane) : dz (potential g) z = g z := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  rw [← cauchy_pompeiu_conj hg1 hc z]
  simp only [dz, fderiv_potential_apply hg hc]
  rw [← integral_const_mul, ← integral_sub (integrable_kernel_fderiv hg1 hc z e₁)
    ((integrable_kernel_fderiv hg1 hc z e₂).const_mul _), ← integral_div]
  congr 1; ext ζ
  ring

/-! ### Decay of potentials -/

/-- Away from the support of `h`, the potential of `h` decays like `1/|z|`. -/
theorem norm_kernel_conv_le {h : Plane → ℂ} (hc : Continuous h) (hs : HasCompactSupport h)
    {R : ℝ} (hR : tsupport h ⊆ Metric.closedBall 0 R) {z : Plane} (hz : 2 * R ≤ ‖z‖)
    (hz0 : 0 < ‖z‖) :
    ‖∫ ζ, conjCauchyKernel (z - ζ) * h ζ‖ ≤ 2 / (Real.pi * ‖z‖) * ∫ ζ, ‖h ζ‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_conjCauchyKernel_mul hc hs z).norm
    ((hc.integrable_of_hasCompactSupport hs).norm.const_mul _) fun ζ => ?_
  simp only [norm_mul, norm_conjCauchyKernel]
  by_cases hζ : h ζ = 0
  · simp [hζ]
  · have h1 : ‖ζ‖ ≤ R := by
      have := hR (subset_tsupport _ hζ)
      simpa using this
    have h2 : ‖z‖ / 2 ≤ ‖z - ζ‖ := by
      have := norm_sub_norm_le z ζ
      linarith
    have h3 : 0 < ‖z - ζ‖ := by linarith
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]

/-- The pointwise identity `|∂u|² − |∂̄u|² = Im (conj (∂₁u) ∂₂u)`, in terms of `x = ∂₁u`,
`y = ∂₂u`. -/
theorem norm_sq_sub_norm_sq (x y : ℂ) :
    ‖(x - Complex.I * y) / 2‖ ^ 2 - ‖(x + Complex.I * y) / 2‖ ^ 2 = ((starRingEnd ℂ) x * y).im := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

/-! ### The divergence structure of `det Du` -/

/-- `ū ∂₂u`. -/
def Fa (u : Plane → ℂ) (z : Plane) : ℂ := (starRingEnd ℂ) (u z) * fderiv ℝ u z e₂

/-- `ū ∂₁u`. -/
def Ga (u : Plane → ℂ) (z : Plane) : ℂ := (starRingEnd ℂ) (u z) * fderiv ℝ u z e₁

theorem hasFDerivAt_fderiv_apply {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) (z e : Plane) :
    HasFDerivAt (fun y => fderiv ℝ u y e)
      ((ContinuousLinearMap.apply ℝ ℂ e).comp (fderiv ℝ (fderiv ℝ u) z)) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  exact (ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp z hd.hasFDerivAt

theorem hasFDerivAt_conj_comp {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) (z : Plane) :
    HasFDerivAt (fun y => (starRingEnd ℂ) (u y)) (Complex.conjCLE.toContinuousLinearMap.comp
      (fderiv ℝ u z)) z :=
  Complex.conjCLE.hasFDerivAt.comp z (((hu.differentiable (by norm_num)) z).hasFDerivAt)

theorem contDiff_fderiv_apply {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) (e : Plane) :
    ContDiff ℝ 1 fun y => fderiv ℝ u y e :=
  (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem contDiff_Fa {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (Fa u) :=
  ((Complex.conjCLE.contDiff.comp hu).of_le (by norm_num)).mul (contDiff_fderiv_apply hu e₂)

theorem contDiff_Ga {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (Ga u) :=
  ((Complex.conjCLE.contDiff.comp hu).of_le (by norm_num)).mul (contDiff_fderiv_apply hu e₁)

theorem fderiv_Fa_sub_Ga {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) (z : Plane) :
    fderiv ℝ (Fa u) z e₁ - fderiv ℝ (Ga u) z e₂ =
      (starRingEnd ℂ) (fderiv ℝ u z e₁) * fderiv ℝ u z e₂ -
        (starRingEnd ℂ) (fderiv ℝ u z e₂) * fderiv ℝ u z e₁ := by
  have hF := (hasFDerivAt_conj_comp hu z).mul' (hasFDerivAt_fderiv_apply hu z e₂)
  have hG := (hasFDerivAt_conj_comp hu z).mul' (hasFDerivAt_fderiv_apply hu z e₁)
  have hsymm := (hu.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) e₁ e₂
  have hF' : fderiv ℝ (Fa u) z e₁ = (starRingEnd ℂ) (u z) * fderiv ℝ (fderiv ℝ u) z e₁ e₂ +
      (starRingEnd ℂ) (fderiv ℝ u z e₁) * fderiv ℝ u z e₂ := by
    change (fderiv ℝ ((fun y => (starRingEnd ℂ) (u y)) * fun y => fderiv ℝ u y e₂) z) e₁ = _
    rw [hF.fderiv]
    simp [mul_comm]
  have hG' : fderiv ℝ (Ga u) z e₂ = (starRingEnd ℂ) (u z) * fderiv ℝ (fderiv ℝ u) z e₂ e₁ +
      (starRingEnd ℂ) (fderiv ℝ u z e₂) * fderiv ℝ u z e₁ := by
    change (fderiv ℝ ((fun y => (starRingEnd ℂ) (u y)) * fun y => fderiv ℝ u y e₁) z) e₂ = _
    rw [hG.fderiv]
    simp [mul_comm]
  rw [hF', hG', hsymm]
  ring

theorem integrable_smul_of_cutoff {η : Plane → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    {F : Plane → ℂ} (hF : Continuous F) : Integrable fun z => η z • F z :=
  (hη.smul hF).integrable_of_hasCompactSupport (hηc.smul_right)

theorem integral_cutoff_det {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) {η : Plane → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    ∫ z, η z * (‖dz u z‖ ^ 2 - ‖dbar u z‖ ^ 2) =
      -(1 / 2) * ((∫ z, fderiv ℝ η z e₁ • Fa u z) - ∫ z, fderiv ℝ η z e₂ • Ga u z).im := by
  have hFa := contDiff_Fa hu
  have hGa := contDiff_Ga hu
  have hA := continuous_fderiv_apply hFa e₁
  have hB := continuous_fderiv_apply hGa e₂
  have hdη₁ : Continuous fun z => fderiv ℝ η z e₁ := by
    simpa using (hη.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := e₁))
  have hdη₂ : Continuous fun z => fderiv ℝ η z e₂ := by
    simpa using (hη.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := e₂))
  have h1 : ∫ z, η z • fderiv ℝ (Fa u) z e₁ = -∫ z, fderiv ℝ η z e₁ • Fa u z :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (integrable_smul_of_cutoff hdη₁ (hηc.fderiv_apply ℝ e₁) (hFa.continuous))
      (integrable_smul_of_cutoff hη.continuous hηc hA)
      (integrable_smul_of_cutoff hη.continuous hηc hFa.continuous)
      (fun x _ => hη.differentiable one_ne_zero x)
      (fun x _ => hFa.differentiable one_ne_zero x)
  have h2 : ∫ z, η z • fderiv ℝ (Ga u) z e₂ = -∫ z, fderiv ℝ η z e₂ • Ga u z :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (integrable_smul_of_cutoff hdη₂ (hηc.fderiv_apply ℝ e₂) (hGa.continuous))
      (integrable_smul_of_cutoff hη.continuous hηc hB)
      (integrable_smul_of_cutoff hη.continuous hηc hGa.continuous)
      (fun x _ => hη.differentiable one_ne_zero x)
      (fun x _ => hGa.differentiable one_ne_zero x)
  have h3 : ∀ z, η z * (‖dz u z‖ ^ 2 - ‖dbar u z‖ ^ 2) =
      1 / 2 * ((η z • fderiv ℝ (Fa u) z e₁ - η z • fderiv ℝ (Ga u) z e₂).im) := by
    intro z
    have := norm_sq_sub_norm_sq (fderiv ℝ u z e₁) (fderiv ℝ u z e₂)
    simp only [dz, dbar]
    have hw : (starRingEnd ℂ) (fderiv ℝ u z e₂) * fderiv ℝ u z e₁ =
        (starRingEnd ℂ) ((starRingEnd ℂ) (fderiv ℝ u z e₁) * fderiv ℝ u z e₂) := by
      simp [mul_comm]
    rw [this, ← smul_sub, Complex.smul_im, fderiv_Fa_sub_Ga hu z, hw, Complex.sub_conj]
    simp
    ring
  simp only [h3]
  have hi1 := integrable_smul_of_cutoff hη.continuous hηc hA
  have hi2 := integrable_smul_of_cutoff hη.continuous hηc hB
  have hi3 : Integrable fun z => η z • fderiv ℝ (Fa u) z e₁ - η z • fderiv ℝ (Ga u) z e₂ :=
    hi1.sub hi2
  have hi4 := integral_im hi3
  simp only [RCLike.im_to_complex] at hi4
  rw [integral_const_mul, hi4, integral_sub hi1 hi2, h1, h2]
  simp only [Complex.sub_im, Complex.neg_im]
  ring

/-! ### The cutoffs `η_L` -/

/-- A smooth bump, equal to one on the unit disk and zero outside the disk of radius two. -/
def bump1 : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff `η_L(z) = η(z/L)`. -/
def cutoffL (L : ℝ) (z : Plane) : ℝ := bump1 (L⁻¹ • z)

theorem contDiff_cutoffL (L : ℝ) : ContDiff ℝ ∞ (cutoffL L) :=
  bump1.contDiff.comp (contDiff_const_smul _)

theorem cutoffL_nonneg (L : ℝ) (z : Plane) : 0 ≤ cutoffL L z := bump1.nonneg

theorem cutoffL_le_one (L : ℝ) (z : Plane) : cutoffL L z ≤ 1 := bump1.le_one

theorem cutoffL_eq_one {L : ℝ} (hL : 0 < L) {z : Plane} (hz : ‖z‖ ≤ L) : cutoffL L z = 1 := by
  apply bump1.one_of_mem_closedBall
  show _ ∈ Metric.closedBall (0 : Plane) 1
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hL.le,
    inv_mul_le_iff₀ hL]
  simpa using hz

theorem cutoffL_eq_zero {L : ℝ} (hL : 0 < L) {z : Plane} (hz : 2 * L ≤ ‖z‖) : cutoffL L z = 0 := by
  apply bump1.zero_of_le_dist (c := 0)
  show 2 ≤ dist (L⁻¹ • z) 0
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, le_inv_mul_iff₀ hL]
  linarith

theorem support_cutoffL_subset {L : ℝ} (hL : 0 < L) :
    Function.support (cutoffL L) ⊆ Metric.closedBall 0 (2 * L) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hz (cutoffL_eq_zero hL (by linarith [not_le.1 h]))

theorem hasCompactSupport_cutoffL {L : ℝ} (hL : 0 < L) : HasCompactSupport (cutoffL L) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * L))
    (support_cutoffL_subset hL)

theorem hasFDerivAt_cutoffL (L : ℝ) (z : Plane) :
    HasFDerivAt (cutoffL L) ((fderiv ℝ bump1 (L⁻¹ • z)).comp (L⁻¹ • ContinuousLinearMap.id ℝ Plane))
      z :=
  ((((bump1.contDiff (n := 1)).differentiable one_ne_zero) _).hasFDerivAt).comp z
    ((hasFDerivAt_id z).const_smul L⁻¹)

/-- The constant `C` with `‖Dη‖ ≤ C`. -/
theorem exists_bound_fderiv_bump1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ bump1 y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((bump1.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (bump1.hasCompactSupport.fderiv ℝ)
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

theorem fderiv_cutoffL_apply_le {C : ℝ} (hC : ∀ y, ‖fderiv ℝ bump1 y‖ ≤ C) {L : ℝ} (hL : 0 < L)
    (z v : Plane) : ‖fderiv ℝ (cutoffL L) z v‖ ≤ C / L * ‖v‖ := by
  rw [(hasFDerivAt_cutoffL L z).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.id_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hL.le]
  have := hC (L⁻¹ • z)
  have h0 := norm_nonneg v
  calc ‖fderiv ℝ bump1 (L⁻¹ • z)‖ * (L⁻¹ * ‖v‖) ≤ C * (L⁻¹ * ‖v‖) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = C / L * ‖v‖ := by ring

theorem fderiv_cutoffL_eq_zero {L : ℝ} (hL : 0 < L) {z : Plane} (hz : ‖z‖ < L) :
    fderiv ℝ (cutoffL L) z = 0 := by
  have : (cutoffL L) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with y hy
    exact cutoffL_eq_one hL (mem_ball_zero_iff.1 hy).le
  rw [this.fderiv_eq]; simp

theorem fderiv_cutoffL_eq_zero_of_two_lt {L : ℝ} (hL : 0 < L) {z : Plane} (hz : 2 * L < ‖z‖) :
    fderiv ℝ (cutoffL L) z = 0 := by
  refine fderiv_of_notMem_tsupport ℝ fun h => ?_
  have : tsupport (cutoffL L) ⊆ Metric.closedBall 0 (2 * L) :=
    closure_minimal (support_cutoffL_subset hL) Metric.isClosed_closedBall
  have := mem_closedBall_zero_iff.1 (this h)
  linarith

theorem volume_real_closedBall_plane (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure Plane).real (Metric.closedBall 0 R) =
      R ^ 2 * (volume (Metric.closedBall (0 : Plane) 1)).toReal := by
  rw [Measure.real, Measure.addHaar_closedBall' _ _ hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [finrank_euclideanSpace]

/-- The integral of `∂_v η_L · H` is `O(1/L)` if `H` is `O(L⁻²)` on `|z| ≥ L`. -/
theorem norm_integral_cutoff_smul_le {C : ℝ} (hC : ∀ y, ‖fderiv ℝ bump1 y‖ ≤ C) {L : ℝ}
    (hL : 0 < L) {v : Plane} (hv : ‖v‖ = 1) {H : Plane → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hH : ∀ z, L ≤ ‖z‖ → ‖H z‖ ≤ D) :
    ‖∫ z, fderiv ℝ (cutoffL L) z v • H z‖ ≤
      C / L * D * ((2 * L) ^ 2 * (volume (Metric.closedBall (0 : Plane) 1)).toReal) := by
  have hzero : ∀ z, z ∉ Metric.closedBall (0 : Plane) (2 * L) →
      fderiv ℝ (cutoffL L) z v • H z = 0 := by
    intro z hz
    rw [mem_closedBall_zero_iff, not_le] at hz
    simp [fderiv_cutoffL_eq_zero_of_two_lt hL hz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← volume_real_closedBall_plane _
    (by positivity)]
  refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z _ => ?_
  rw [norm_smul]
  by_cases hz : ‖z‖ < L
  · have := fderiv_cutoffL_eq_zero hL hz
    simp only [this, zero_apply, norm_zero, zero_mul]
    have : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    positivity
  · have h1 := fderiv_cutoffL_apply_le hC hL z v
    rw [hv, mul_one, Real.norm_eq_abs, ← Real.norm_eq_abs] at h1
    exact mul_le_mul h1 (hH z (not_lt.1 hz)) (norm_nonneg _) (by
      have : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      positivity)

/-! ### The cutoff error is `O(1/L)` -/

theorem norm_Fa_le {u : Plane → ℂ} {A B : ℝ} {z : Plane} (hA : ‖u z‖ ≤ A / ‖z‖)
    (hB : ‖fderiv ℝ u z e₂‖ ≤ B / ‖z‖) : ‖Fa u z‖ ≤ A / ‖z‖ * (B / ‖z‖) := by
  unfold Fa
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)

theorem norm_Ga_le {u : Plane → ℂ} {A B : ℝ} {z : Plane} (hA : ‖u z‖ ≤ A / ‖z‖)
    (hB : ‖fderiv ℝ u z e₁‖ ≤ B / ‖z‖) : ‖Ga u z‖ ≤ A / ‖z‖ * (B / ‖z‖) := by
  unfold Ga
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA)

theorem norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

theorem norm_e₂ : ‖e₂‖ = 1 := by simp [e₂]

/-- The error term of the cutoff identity is `O(1/L)`, given the decay of `u` and `∇u`. -/
theorem cutoff_det_bound {u : Plane → ℂ} (hu : ContDiff ℝ 2 u) {R A B : ℝ} (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hu0 : ∀ z, 2 * R ≤ ‖z‖ → 0 < ‖z‖ → ‖u z‖ ≤ A / ‖z‖)
    (hx : ∀ z, 2 * R ≤ ‖z‖ → 0 < ‖z‖ → ‖fderiv ℝ u z e₁‖ ≤ B / ‖z‖)
    (hy : ∀ z, 2 * R ≤ ‖z‖ → 0 < ‖z‖ → ‖fderiv ℝ u z e₂‖ ≤ B / ‖z‖) :
    ∃ M : ℝ, ∀ L, 0 < L → 2 * R ≤ L →
      |∫ z, cutoffL L z * (‖dz u z‖ ^ 2 - ‖dbar u z‖ ^ 2)| ≤ M / L := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_bump1
  set V := (volume (Metric.closedBall (0 : Plane) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨4 * C * (A * B) * V, fun L hL hRL => ?_⟩
  have hη : ContDiff ℝ 1 (cutoffL L) := (contDiff_cutoffL L).of_le (by simp)
  rw [integral_cutoff_det hu hη (hasCompactSupport_cutoffL hL)]
  have hD : 0 ≤ A * B / L ^ 2 := by positivity
  have hbd : ∀ z : Plane, L ≤ ‖z‖ → A / ‖z‖ * (B / ‖z‖) ≤ A * B / L ^ 2 := by
    intro z hz
    have hz0 : 0 < ‖z‖ := hL.trans_le hz
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : L ^ 2 ≤ ‖z‖ * ‖z‖ := by nlinarith
    nlinarith [mul_nonneg hA0 hB0]
  have I1 := norm_integral_cutoff_smul_le hC hL norm_e₁ (H := Fa u) hD
    (fun z hz => (norm_Fa_le (hu0 z (by linarith) (hL.trans_le hz))
      (hy z (by linarith) (hL.trans_le hz))).trans (hbd z hz))
  have I2 := norm_integral_cutoff_smul_le hC hL norm_e₂ (H := Ga u) hD
    (fun z hz => (norm_Ga_le (hu0 z (by linarith) (hL.trans_le hz))
      (hx z (by linarith) (hL.trans_le hz))).trans (hbd z hz))
  have hI : C / L * (A * B / L ^ 2) * ((2 * L) ^ 2 * V) = 4 * C * (A * B) * V / L := by
    field_simp
    ring
  rw [hI] at I1 I2
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  set X := ∫ z, fderiv ℝ (cutoffL L) z e₁ • Fa u z
  set Y := ∫ z, fderiv ℝ (cutoffL L) z e₂ • Ga u z
  have h1 : |(X - Y).im| ≤ ‖X‖ + ‖Y‖ := (Complex.abs_im_le_norm (X - Y)).trans (norm_sub_le X Y)
  have h8 : 1 / 2 * (4 * C * (A * B) * V / L + 4 * C * (A * B) * V / L) =
      4 * C * (A * B) * V / L := by ring
  rw [← h8]
  exact mul_le_mul_of_nonneg_left (h1.trans (add_le_add I1 I2)) (by norm_num)

/-- For `L` large, `∫ η_L (|g|² − |T g|²) = O(1/L)` and `η_L = 1` on the support of `g`. -/
theorem exists_cutoff_error {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∃ L₀ M : ℝ, 0 < L₀ ∧ ∀ L, L₀ ≤ L →
      |∫ z, cutoffL L z * (‖g z‖ ^ 2 - ‖beurling g z‖ ^ 2)| ≤ M / L ∧
      ∫ z, cutoffL L z * ‖g z‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  obtain ⟨R₁, hR₁⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Plane)
  set R : ℝ := max R₁ 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have hRs : tsupport g ⊆ Metric.closedBall 0 R :=
    hR₁.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  set I₀ : ℝ := ∫ ζ, ‖g ζ‖ with hI₀
  set I₁ : ℝ := ∫ ζ, ‖fderiv ℝ g ζ e₁‖ with hI₁
  set I₂ : ℝ := ∫ ζ, ‖fderiv ℝ g ζ e₂‖ with hI₂
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun _ => norm_nonneg _
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun _ => norm_nonneg _
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun _ => norm_nonneg _
  have hdec : ∀ (h : Plane → ℂ), Continuous h → HasCompactSupport h → tsupport h ⊆ tsupport g →
      ∀ z : Plane, 2 * R ≤ ‖z‖ → 0 < ‖z‖ →
      ‖∫ ζ, conjCauchyKernel (z - ζ) * h ζ‖ ≤ 2 / Real.pi * (∫ ζ, ‖h ζ‖) / ‖z‖ := by
    intro h hh hhc hhs z hz hz0
    refine (norm_kernel_conv_le hh hhc (hhs.trans hRs) hz hz0).trans (le_of_eq ?_)
    field_simp
  obtain ⟨M, hM⟩ := cutoff_det_bound (contDiff_potential hg hc) (R := R)
    (A := 2 / Real.pi * I₀) (B := 2 / Real.pi * (I₁ + I₂)) (by positivity) (by positivity)
    (fun z hz hz0 => by
      rw [potential_apply]
      exact hdec g hg.continuous hc subset_rfl z hz hz0)
    (fun z hz hz0 => by
      rw [fderiv_potential_apply hg hc]
      refine (hdec _ (continuous_fderiv_apply hg1 e₁) (hc.fderiv_apply ℝ e₁)
        (tsupport_fderiv_apply_subset ℝ e₁) z hz hz0).trans ?_
      gcongr
      linarith)
    (fun z hz hz0 => by
      rw [fderiv_potential_apply hg hc]
      refine (hdec _ (continuous_fderiv_apply hg1 e₂) (hc.fderiv_apply ℝ e₂)
        (tsupport_fderiv_apply_subset ℝ e₂) z hz hz0).trans ?_
      gcongr
      linarith)
  refine ⟨2 * R + 1, M, by linarith, fun L hL => ⟨?_, ?_⟩⟩
  · have hL0 : 0 < L := by linarith
    have := hM L hL0 (by linarith)
    simpa only [dz_potential hg hc, dbar_potential hg hc] using this
  · have hL0 : 0 < L := by linarith
    congr 1; ext z
    by_cases hz : g z = 0
    · simp [hz]
    · rw [cutoffL_eq_one hL0, one_mul]
      have := hRs (subset_tsupport _ hz)
      rw [mem_closedBall_zero_iff] at this
      linarith

/-! ### The isometry -/

theorem enorm_sq_eq (x : ℂ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem continuous_beurling {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    Continuous (beurling g) := by
  have : beurling g = fun z => dbar (potential g) z := by
    funext z; rw [dbar_potential hg hc]
  rw [this]
  have h := contDiff_fderiv_apply (contDiff_potential hg hc)
  unfold dbar
  exact (((h e₁).continuous).add (continuous_const.mul (h e₂).continuous)).div_const _

/-- `T` is an isometry of `L²`: `∫ |T g|² = ∫ |g|²` for `g` of class `C²` with compact support. -/
theorem lintegral_norm_beurling_sq {g : Plane → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    ∫⁻ z, ‖beurling g z‖ₑ ^ 2 = ∫⁻ z, ‖g z‖ₑ ^ 2 := by
  obtain ⟨L₀, M, hL₀, hLM⟩ := exists_cutoff_error hg hc
  have hTc := continuous_beurling hg hc
  set I : ℝ := ∫ z, ‖g z‖ ^ 2 with hI
  have hgi : Integrable fun z => ‖g z‖ ^ 2 :=
    ((hg.continuous.norm.pow 2)).integrable_of_hasCompactSupport (by
      simpa [pow_two] using (hc.norm.mul_right (f' := fun z => ‖g z‖)))
  have hlg : ∫⁻ z, ‖g z‖ₑ ^ 2 = ENNReal.ofReal I := by
    simp only [enorm_sq_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun z => by positivity)).symm
  -- the cutoff integrals
  set f : ℕ → Plane → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal (cutoffL n z) * ‖beurling g z‖ₑ ^ 2 with hf
  have hfm : ∀ n, Measurable (f n) := fun n => by
    simp only [hf]
    exact ((contDiff_cutoffL n).continuous.measurable.ennreal_ofReal).mul
      (hTc.measurable.enorm.pow_const 2)
  have hfint : ∀ n : ℕ, 0 < (n : ℝ) → ∫⁻ z, f n z =
      ENNReal.ofReal (∫ z, cutoffL n z * ‖beurling g z‖ ^ 2) := by
    intro n hn
    have hcn := hasCompactSupport_cutoffL hn
    have hint : Integrable fun z => cutoffL n z * ‖beurling g z‖ ^ 2 :=
      ((contDiff_cutoffL n).continuous.mul (hTc.norm.pow 2)).integrable_of_hasCompactSupport
        (hcn.mul_right)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z =>
      mul_nonneg (cutoffL_nonneg _ _) (by positivity))]
    congr 1; ext z
    simp only [hf, enorm_sq_eq]
    rw [ENNReal.ofReal_mul (cutoffL_nonneg _ _)]
  have hreal : ∀ n : ℕ, L₀ ≤ n → |(∫ z, cutoffL n z * ‖beurling g z‖ ^ 2) - I| ≤ M / n := by
    intro n hn
    have hn0 : 0 < (n : ℝ) := hL₀.trans_le hn
    obtain ⟨h1, h2⟩ := hLM n hn
    have hcn := hasCompactSupport_cutoffL hn0
    have i1 : Integrable fun z => cutoffL n z * ‖g z‖ ^ 2 :=
      ((contDiff_cutoffL n).continuous.mul (hg.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        hcn.mul_right
    have i2 : Integrable fun z => cutoffL n z * ‖beurling g z‖ ^ 2 :=
      ((contDiff_cutoffL n).continuous.mul (hTc.norm.pow 2)).integrable_of_hasCompactSupport
        hcn.mul_right
    have : ∫ z, cutoffL n z * (‖g z‖ ^ 2 - ‖beurling g z‖ ^ 2) =
        I - ∫ z, cutoffL n z * ‖beurling g z‖ ^ 2 := by
      simp only [mul_sub]
      rw [integral_sub i1 i2, h2]
    rw [this] at h1
    rwa [abs_sub_comm]
  have hup : ∀ n : ℕ, L₀ ≤ n → ∫⁻ z, f n z ≤ ENNReal.ofReal (I + M / n) := by
    intro n hn
    have hn0 : 0 < (n : ℝ) := hL₀.trans_le hn
    rw [hfint n hn0]
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.1 (hreal n hn)).2]
  have hlow : ∀ n : ℕ, L₀ ≤ n → ENNReal.ofReal (I - M / n) ≤ ∫⁻ z, f n z := by
    intro n hn
    have hn0 : 0 < (n : ℝ) := hL₀.trans_le hn
    rw [hfint n hn0]
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.1 (hreal n hn)).1]
  have hle : ∀ n, ∫⁻ z, f n z ≤ ∫⁻ z, ‖beurling g z‖ₑ ^ 2 := fun n =>
    lintegral_mono fun z => by
      simp only [hf]
      calc ENNReal.ofReal (cutoffL n z) * ‖beurling g z‖ₑ ^ 2 ≤ 1 * ‖beurling g z‖ₑ ^ 2 :=
            mul_le_mul_left (by simpa using cutoffL_le_one (n : ℝ) z) _
        _ = _ := one_mul _
  have hev : ∀ᶠ n : ℕ in atTop, L₀ ≤ n := by
    filter_upwards [eventually_ge_atTop ⌈L₀⌉₊] with n hn
    exact (Nat.le_ceil L₀).trans (by exact_mod_cast hn)
  have hMn : Tendsto (fun n : ℕ => M / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat M
  have hT1 : Tendsto (fun n : ℕ => ENNReal.ofReal (I + M / n)) atTop (𝓝 (ENNReal.ofReal I)) := by
    have := (tendsto_const_nhds (x := I)).add hMn
    rw [add_zero] at this
    exact ENNReal.tendsto_ofReal this
  have hT2 : Tendsto (fun n : ℕ => ENNReal.ofReal (I - M / n)) atTop (𝓝 (ENNReal.ofReal I)) := by
    have := (tendsto_const_nhds (x := I)).sub hMn
    rw [sub_zero] at this
    exact ENNReal.tendsto_ofReal this
  apply le_antisymm
  · -- Fatou
    have hpt : ∀ z, liminf (fun n => f n z) atTop = ‖beurling g z‖ₑ ^ 2 := by
      intro z
      have : Tendsto (fun n => f n z) atTop (𝓝 (‖beurling g z‖ₑ ^ 2)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊, eventually_gt_atTop 0] with n hn hn0
        have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
        have hzn : ‖z‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
        simp [hf, cutoffL_eq_one hn0' hzn]
      exact this.liminf_eq
    calc ∫⁻ z, ‖beurling g z‖ₑ ^ 2 = ∫⁻ z, liminf (fun n => f n z) atTop := by simp only [hpt]
      _ ≤ liminf (fun n => ∫⁻ z, f n z) atTop := lintegral_liminf_le hfm
      _ ≤ liminf (fun n : ℕ => ENNReal.ofReal (I + M / n)) atTop :=
          liminf_le_liminf (hev.mono hup)
      _ = ENNReal.ofReal I := hT1.liminf_eq
      _ = _ := hlg.symm
  · rw [hlg]
    exact le_of_tendsto hT2 ((hev.mono fun n hn => (hlow n hn).trans (hle n)))

/-- Cauchy–Schwarz on a disk: `∫_{B_R(y)} |T g| ≤ √π R ‖g‖_{L²}`. -/
theorem lintegral_ball_norm_beurling_le {g : Plane → ℂ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) (y : Plane) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z in Metric.ball y R, ‖beurling g z‖ₑ ≤
      ENNReal.ofReal (Real.sqrt Real.pi * R) * (∫⁻ z, ‖g z‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hTm : Measurable fun z => ‖beurling g z‖ₑ :=
    (continuous_beurling hg hc).measurable.enorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball y R))
    (Real.HolderConjugate.two_two) (f := fun z => ‖beurling g z‖ₑ) (g := fun _ => 1)
    hTm.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
    one_mul] at h
  have hA : (∫⁻ a in Metric.ball y R, ‖beurling g a‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (∫⁻ z, ‖g z‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← lintegral_norm_beurling_sq hg hc]
    simp only [ENNReal.rpow_two]
    exact setLIntegral_le_lintegral _ _
  have hV : (volume (Metric.ball y R)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt Real.pi * R) := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hR,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hR]
    rw [mul_comm]
  rw [hV] at h
  rw [mul_comm (ENNReal.ofReal _)]
  exact h.trans (mul_le_mul_left hA _)

end Bressan.DoubleLog
